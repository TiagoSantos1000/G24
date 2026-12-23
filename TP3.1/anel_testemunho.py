# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.24.2"
app = marimo.App(width="medium")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1
    ## Exclusão mútua num anel com testemunho

    ### Problema

    $N$ processos estão dispostos em anel e partilham um único **testemunho**. Cada
    processo $i$ tem três variáveis booleanas: $w_i$ (à espera), $c_i$ (na secção crítica)
    e $t_i$ (tem o testemunho). Só quem tem o testemunho pode entrar na secção crítica e,
    ao sair, passa-o ao vizinho $i+1 \bmod N$. O estado de erro é haver dois processos na
    secção crítica ao mesmo tempo.

    Pretende-se:

    1. construir o **SFOTS** do sistema em Z3, parametrizado por $N$;
    2. mostrar que a **k-indução** falha para $k$ pequeno e explicar o contra-exemplo;
    3. provar a segurança com o **PDR** e com o algoritmo de **interpolantes e invariantes**,
       verificando os invariantes obtidos de forma independente;
    4. mostrar que a variante com **regeneração** do testemunho é insegura: o PDR e os interpolantes detetam-no e o **BMC** dá um traço de erro;
    5. comparar o PDR, os interpolantes e o **Spacer** para $N$ crescente.

    ### Abordagem

    O sistema é modelado como um SFOTS $\langle \mathsf{X}, \mathsf{I}, \mathsf{T}, \mathsf{E}\rangle$
    (como na ficha 9), com o estado representado por variáveis do **Z3** e os predicados
    `init`, `trans` e `erro`. Intuitivamente o sistema é seguro porque só há um testemunho,
    mas nenhuma regra o diz diretamente: cada algoritmo tem de descobrir um **invariante**
    que o justifique.
    """)
    return


@app.cell
def _():
    import marimo as mo
    import z3
    import time

    return mo, time, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 1. O SFOTS

    ### Estado: variáveis

    Para cada processo $i$ há três variáveis: $w_i$, $c_i$ e $t_i$. São $3N$ variáveis no total.

    **Inteiros 0/1 em vez de booleanos.** O PDR de `pdr_lia.py` (alínea 3) só aceita variáveis
    inteiras. Para usarmos o **mesmo modelo** em todos os algoritmos, cada booleano é
    representado por um inteiro que só pode valer $0$ ou $1$.

    Tal como na ficha 7 e no TP2, para descrever uma execução com vários passos precisamos de
    várias **cópias** das variáveis de estado: a função `declare(N, k)` cria a $k$-ésima cópia,
    como um dicionário nome → variável do Z3.
    """)
    return


@app.cell
def _(z3):
    def nomes(N):
        # para cada processo cria o nome das suas variáveis, lista com os nomes das 3N variáveis: w0, c0, t0, w1, c1, t1, ...
        lista = []
        for i in range(N):               
            for v in ["w", "c", "t"]:    
                lista.append(f"{v}{i}")   #junta o nome, ex: "w0"
        return lista

    def declare(N, k): #(cria um estado inteiro) no instante k
        # N->numeros de processos que existem num dado estado(cada processo 3 vars); k-> que nos indica a instância de um dado estado 
        # cria a k-ésima cópia do estado: um dicionário com (nome : variável inteira do Z3)
        # (k pode ser um número, como no TP2, ou um texto como "'" para X')
        s = {}                               # dicionário vazio
        for n in nomes(N):                   # para cada nome "w0", "c0", ...
            s[n] = z3.Int(f"{n}_{k}")        # cria a variável Z3 "w0_k", ...   z3.Int->cria incógnita, cujo valor é o solver que decide
        return s

    return declare, nomes


@app.cell
def _(declare, nomes):
    _s0 = declare(2, 0)
    _s1 = declare(2, 1)
    print("nomes:", nomes(2))
    print("cópia 0:", _s0)
    print("cópia 1:", _s1)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Domínio, estado inicial e estado de erro

    **Domínio.** Como as variáveis são inteiras, é preciso impor que só tomam os valores $0$ e $1$:

    $$dominio(s) \equiv \bigwedge_{v} \big(0 \le s_v \le 1\big)$$

    Esta restrição vai fazer parte da relação de transição, para que todo o estado gerado por uma transição seja válido.

    **Estado inicial.** Todos os processos estão inativos e só o processo $0$ tem o testemunho:

    $$init(s) \equiv \bigwedge_{i} \big(w_i = 0 \land c_i = 0\big) \;\land\; t_0 = 1 \;\land\; \bigwedge_{i \neq 0} t_i = 0$$

    **Estado de erro.** Dois processos estão na secção crítica ao mesmo tempo:

    $$erro(s) \equiv \bigvee_{i<j} \big(c_i = 1 \land c_j = 1\big)$$

    Os três são predicados sobre um estado $s$ que devolvem uma fórmula do Z3, tal como o `init` da ficha 7, e por isso podem ser aplicados a qualquer cópia das variáveis.
    """)
    return


@app.cell
def _(nomes, z3):
    def dominio(N, s):
        # todas as variáveis do estado s valem 0 ou 1
        condicoes = []
        for n in nomes(N):
            condicoes.append(s[n] >= 0)
            condicoes.append(s[n] <= 1)
        return z3.And(condicoes)

    def init(N, s):
        # todos inativos (w = 0, c = 0) e só o processo 0 tem o testemunho
        condicoes = []
        for i in range(N):
            condicoes.append(s[f"w{i}"] == 0)
            condicoes.append(s[f"c{i}"] == 0)
            if i == 0:
                condicoes.append(s[f"t{i}"] == 1)   # o processo 0 tem o testemunho
            else:
                condicoes.append(s[f"t{i}"] == 0)   # os outros não
        return z3.And(condicoes)

    def erro(N, s):
        # existe um par de processos i < j ambos na secção crítica
        pares = []
        for i in range(N):
            for j in range(i + 1, N):
                pares.append(z3.And(s[f"c{i}"] == 1, s[f"c{j}"] == 1))
        return z3.Or(pares)    # Or: "algum par está em erro"

    return dominio, erro, init


@app.cell
def _(declare, erro, init, nomes, z3):
    _N = 3               #numero de processos
    _s = declare(_N, 0)  #cria o estado com N processos e no instante 0

    # 1) init é satisfazível e mostra o estado inicial
    _solver = z3.Solver()
    _solver.add(init(_N, _s))                               #dizemos ao solver que este é o estado inicial
    print("init é satisfazível:", _solver.check())          # esperado: sat
    _m = _solver.model()
    print("estado inicial:", {n: _m.eval(_s[n]) for n in nomes(_N)}) #atrubui os valores a cada variável dos processos do estado

    # 2) a fórmula do erro, para ver os pares
    print("erro:", erro(_N, _s))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Relação de transição

    Em cada transição move-se **um único** processo $i$ (com $j = (i+1) \bmod N$ o seu vizinho), segundo uma das regras:

    | regra | condição (antes) | efeito (depois) |
    |---|---|---|
    | **pedir** | $w_i = 0 \land c_i = 0$ | $w_i' = 1$ |
    | **entrar** | $w_i = 1 \land t_i = 1$ | $w_i' = 0,\ c_i' = 1$ |
    | **sair** | $c_i = 1$ | $c_i' = 0,\ t_i' = 0,\ t_j' = 1$ |
    | **passar** | $w_i = 0 \land c_i = 0 \land t_i = 1$ | $t_i' = 0,\ t_j' = 1$ |
    | **regenerar** (variante, alínea 4) | $w_i = 1 \land t_i = 0$ | $t_i' = 1$ |

    As variáveis que a regra não menciona **mantêm o seu valor** (função `mantem`). Cada regra é a conjunção da condição, do efeito e desta igualdade das restantes variáveis. A relação de transição é a disjunção de todas as regras, para todos os processos, mais o domínio do estado seguinte:

    $$trans(s, t) \equiv dominio(t) \;\land \bigvee_{i,\ regra} regra_i(s, t)$$

    As regras são guardadas numa lista de triplos `(nome, processo, fórmula)`, para que mais tarde o BMC consiga indicar, em cada passo de um traço, que regra e que processo se moveram.
    """)
    return


@app.cell
def _(dominio, nomes, z3):
    def mantem(N, s, t, alteradas): #todas as variáveis que não foram alteradas, pela função regra, ficam iguais
        condicoes = []
        for n in nomes(N):   #percorre as 3 variáveis de cada processo
            if n not in alteradas:
                condicoes.append(t[n] == s[n])
        return z3.And(condicoes)

    def regras(N, s, t, regenera=False):
        # constroi a lista de (nome da regra, processo, fórmula) de todas as transições possiveis: cada regra para cada processo
        # não escolhe nenhuma, é um menu
        lista = []
        for i in range(N):
            j = (i + 1) % N                       # vizinho seguinte no anel
            w, c, tk, tj = f"w{i}", f"c{i}", f"t{i}", f"t{j}"

            inativo = z3.And(s[w] == 0, s[c] == 0)

            # pedir: inativo passa a estar à espera
            pedir = z3.And(inativo,
                           t[w] == 1,
                           mantem(N, s, t, [w]))
            lista.append(("pedir", i, pedir))

            # entrar: à espera e com testemunho entra na secção crítica
            entrar = z3.And(s[w] == 1, s[tk] == 1,
                            t[w] == 0, t[c] == 1,
                            mantem(N, s, t, [w, c]))
            lista.append(("entrar", i, entrar))

            # sair: sai da secção crítica e passa o testemunho ao vizinho
            sair = z3.And(s[c] == 1,
                          t[c] == 0, t[tk] == 0, t[tj] == 1,
                          mantem(N, s, t, [c, tk, tj]))
            lista.append(("sair", i, sair))

            # passar: inativo com testemunho entrega-o ao vizinho
            passar = z3.And(inativo, s[tk] == 1,
                            t[tk] == 0, t[tj] == 1,
                            mantem(N, s, t, [tk, tj]))
            lista.append(("passar", i, passar))

            # regenerar (só na variante): à espera e sem testemunho cria um testemunho
            if regenera:
                regenerar = z3.And(s[w] == 1, s[tk] == 0,
                                   t[tk] == 1,
                                   mantem(N, s, t, [tk]))
                lista.append(("regenerar", i, regenerar))
        return lista

    def trans(N, s, t, regenera=False): # Diz se é possivel ir do estado s para o estado t numa transição, é o T do SFOTS
        formulas = []
        for nome, i, f in regras(N, s, t, regenera): #percorre os triplos (nome, processo, fórmula)
            formulas.append(f)                       #guarda só a formula
        return z3.And(dominio(N, t),                 #o estado depois só tem 0s e 1s
                      z3.Or(formulas))               #e UMA das regras acontece. Solver escolhe uma que seja verdadeira no estado s

    return regras, trans


@app.cell
def _(regras, z3):
    def mostra_estado(N, m, s): #imprime o estado de forma compacta com os valores que o solver encontrou para cada processo
        # cada processo aparece como 3 bits "wct", ex: P0:001 = só tem o testemunho
        partes = []
        for i in range(N):
            bits = ""
            for v in ["w", "c", "t"]:
                bits += str(m.eval(s[f"{v}{i}"], model_completion=True)) #valor que o solver atribui a cada variável
            partes.append(f"P{i}:{bits}")
        return "  ".join(partes)

    def regra_usada(N, m, s, t, regenera=False): #descobre que regra e que processo levaram do estado s ao estado t
        # descobre que regra e que processo levaram de s a t no modelo m
        for nome, i, f in regras(N, s, t, regenera):
            if z3.is_true(m.eval(f, model_completion=True)):
                return f"{nome}({i})"
        return "?"

    return mostra_estado, regra_usada


@app.cell
def _(declare, init, mostra_estado, nomes, regra_usada, trans, z3):
    _N = 3               #3 processos
    _s = declare(_N, 0)  #cria o estado s com N processos e no instante 0
    _t = declare(_N, 1)  #cria o estado t com N processos e no instante 1

    _solver = z3.Solver()
    _solver.add(init(_N, _s), trans(_N, _s, _t))   # s é inicial e há uma transição s -> t


    #todos os estados que são possiveis chegar a partir do estado inicial

    print("sucessores do estado inicial (P0:001  P1:000  P2:000):\n") 
    while _solver.check() == z3.sat:
        _m = _solver.model()  #solução que o modelo encontra para cada variável
        print(f"  {regra_usada(_N, _m, _s, _t):10}  {mostra_estado(_N, _m, _t)}")
        # bloqueia este t para o solver procurar outro diferente
        _solver.add(z3.Or([_t[n] != _m.eval(_t[n]) for n in nomes(_N)]))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### O SFOTS completo: `anel(N, regenera)`

    A função `anel(N, regenera)` junta todos os elementos do SFOTS $\Sigma = \langle \mathsf{X}, \mathsf{I}, \mathsf{T}, \mathsf{E}\rangle$ do anel com $N$ processos num dicionário:

    | chave | conteúdo |
    |---|---|
    | `"N"`, `"regenera"` | os parâmetros do sistema |
    | `"declare"` | cria uma cópia das variáveis: $\mathsf{X}_k$ |
    | `"dominio"` | o predicado $dominio$ (variáveis em $\{0,1\}$) |
    | `"X"`, `"Xp"` | as variáveis base $\mathsf{X}$ e os seus clones $\mathsf{X}'$ |
    | `"init"` | o predicado $\mathsf{I}$ |
    | `"trans"` | a relação de transição $\mathsf{T}$ (com a regra **regenerar** se `regenera=True`) |
    | `"erro"` | o predicado $\mathsf{E}$ |
    | `"regras"` | a lista das regras, usada para identificar a regra e o processo de cada passo |

    Os predicados continuam a ser funções de estados, por isso podem ser instanciados em qualquer cópia das variáveis. Os algoritmos das alíneas seguintes recebem apenas este dicionário, o que permite aplicá-los a qualquer $N$ e às duas variantes do sistema.
    """)
    return


@app.cell
def _(declare, dominio, erro, init, regras, trans):
    def anel(N, regenera=False): #O anel constrói um dicionário S em que cada chave é uma peça do SFOTS
        # devolve o SFOTS do anel com N processos, como um dicionário
        S = {}
        S["N"] = N
        S["regenera"] = regenera
        S["dominio"] = lambda s: dominio(N, s)                    # dominio(s)
        S["declare"] = lambda k: declare(N, k)                    # cria a cópia k das variáveis
        S["init"]    = lambda s: init(N, s)                       # I(s)
        S["erro"]    = lambda s: erro(N, s)                       # E(s)
        S["trans"]   = lambda s, t: trans(N, s, t, regenera)      # T(s, t)
        S["regras"]  = lambda s, t: regras(N, s, t, regenera)     # lista (nome, processo, fórmula)
        S["X"]  = declare(N, "X")                                 # variáveis base X
        S["Xp"] = declare(N, "X'")                                # clones X'
        return S

    return (anel,)


@app.cell
def _(mostra_estado, regra_usada, z3):
    #Por exemplo ao correr gera traço duas vezes , o traço pode sair dferente, o solver pode escolher outros valores
    def gera_traco(S, k, final=None):
        # gera um traço com k transições a partir do estado inicial;
        N = S["N"]
        estados = [S["declare"](i) for i in range(k + 1)]   # k+1 estados: 0, 1, ..., k

        solver = z3.Solver()
        solver.add(S["init"](estados[0]))                    # (1)começa no estado inicial(estado 0)
        for i in range(k):
            solver.add(S["trans"](estados[i], estados[i + 1]))   # (2)liga os estados por transições
        if final is not None:
            solver.add(final(estados[k]))                    # (3) se 'final' for dado, o último estado tem de o satisfazer.

        #solver perante as regras(1),(2),(3): escolhe os valores para todas as variaveis de todos os estados, que cumpram
        if solver.check() != z3.sat:   
            print("nenhum traço encontrado")
            return
        m = solver.model()    #devolve os valores encontrados para as variáveis
        print(f"estado 0: {mostra_estado(N, m, estados[0])}")
        for i in range(1, k + 1):
            regra = regra_usada(N, m, estados[i - 1], estados[i], S["regenera"]) #regra_usada-> descobre a regra usada entre estados
            print(f"estado {i}: {mostra_estado(N, m, estados[i])}   <- {regra}")

    return (gera_traco,)


@app.cell
def _(anel, gera_traco):
    _S = anel(3)

    print("variáveis base X:", _S["X"])
    print("número de regras (sem regenerar):", len(_S["regras"](_S["X"], _S["Xp"])))
    print("número de regras (com regenerar):", len(anel(3, True)["regras"](_S["X"], _S["Xp"]))) #1 regra a mais por cada um dos 3processos

    print("\nUm traço qualquer de 6 transições:")
    gera_traco(_S, 6)

    print("\nUm traço de 6 transições que acaba com o processo 2 na secção crítica:")
    gera_traco(_S, 6, final=lambda s: s["c2"] == 1) #Dado um estado s a condição é essa. Obrigamos o traço a acabar dessa forma
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Em cada passo move-se **um só processo**: só os seus bits `wct` mudam, e a regra aplicada aparece à direita. Um processo só **entra** na secção crítica quando está à espera e tem o testemunho (`101` → `011`) e, ao **sair**, o testemunho passa para o vizinho $i+1 \bmod N$.

    No segundo traço impusemos que o processo $2$ termina na secção crítica: o solver tem de escolher regras que levem o testemunho até ele e o façam entrar.

    Como o solver pode escolher qualquer execução que cumpra as condições, os traços podem variar de uma execução para outra, mas estas propriedades verificam-se sempre. Com a regra **regenerar** passam a existir $15$ regras ($5$ por processo) em vez de $12$.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 2. k-indução

    **Objetivo.** Mostrar que a $k$-indução usada no TP2 falha para valores pequenos de $k$, mesmo com traços simples, apresentar o contra-exemplo ao passo indutivo e explicar por que não é acessível.

    Queremos provar $\mathsf{P} \equiv \neg\,\mathsf{E}$ por $k$-indução (ficha 8), verificando duas condições:

    - **caso base:** $\mathsf{SAT}(\mathsf{I} \land \mathsf{T}^{k-1} \land \neg\mathsf{P}^k) = \emptyset$
    - **passo indutivo:** $\mathsf{SAT}(\mathsf{P}^k \land \mathsf{T}^k \land \neg\mathsf{P}^{k+1}) = \emptyset$

    No passo indutivo o primeiro estado pode ser um **qualquer**, mesmo um que nunca seja alcançado a partir de $\mathsf{I}$. Se a partir dele se chegar a um erro, o passo falha mesmo com o sistema seguro: é um **contra-exemplo ao passo indutivo**.

    A opção `simples=True` obriga os estados a serem todos diferentes (**traços simples**). Como as variáveis são inteiras, impõe-se $dominio$ ao primeiro estado do passo.
    """)
    return


@app.cell
def _(mostra_estado, nomes, regra_usada, z3):
    def todos_diferentes(estados):
        # todos os estados da lista são diferentes dois a dois (traço simples)
        condicoes = []
        for a in range(len(estados)):
            for b in range(a + 1, len(estados)):
                # o estado a e o estado b diferem em pelo menos uma variável
                condicoes.append(z3.Or([estados[a][n] != estados[b][n] for n in estados[a]]))
        return z3.And(condicoes)

    def k_inducao(S, k, simples=False):
        N = S["N"]
        P = lambda s: z3.Not(S["erro"](s))      # a propriedade: o estado não é de erro
        resultado = {"k": k, "base": None, "passo": None, "contraexemplo": None, "valores": None}

        # ---- caso base: k estados a partir do inicial, e P falha em algum deles ----
        #caso base passa sempre, porque a partir do estado inicial é impossivel chegar a um estado de erro
        estados = [S["declare"](f"b{i}") for i in range(k)]
        solver = z3.Solver()
        solver.add(S["init"](estados[0]))
        for i in range(k - 1):
            solver.add(S["trans"](estados[i], estados[i + 1]))
        solver.add(z3.Or([z3.Not(P(e)) for e in estados])) #verifica se existe algum de erro
        if solver.check() == z3.sat:
            resultado["base"] = False            # há um erro alcançável: a propriedade é falsa
            return resultado
        resultado["base"] = True

        # ---- passo indutivo: k+1 estados quaisquer, P vale(não é de erro) nos k primeiros e falha no último ----
        estados = [S["declare"](f"p{i}") for i in range(k + 1)]
        solver = z3.Solver()
        solver.add(S["dominio"](estados[0]))                   #(1) o primeiro estado também só tem 0s e 1s
        for i in range(k):                                     #(2) liga os estados pelas transições
            solver.add(S["trans"](estados[i], estados[i + 1])) 
        for i in range(k):                                     #(3) assumimos que os k primeiros estados não são de erro
            solver.add(P(estados[i]))
        solver.add(z3.Not(P(estados[k])))                      #(4) o ultimo estado é de erro
        if simples:
            solver.add(todos_diferentes(estados))              #(5) todos os estados são diferentes

        #o solver procura valores para todas as variáveis que cumpram as regras que lhe foram passadas
        if solver.check() == z3.sat: #se encontrar, a indução falha e retorna o false
            m = solver.model()
            resultado["passo"] = False

            # contra-exemplo: lista de (estado, regra que levou a ele)
            ce = [(mostra_estado(N, m, estados[0]), "")]
            for i in range(1, k + 1):
                regra = regra_usada(N, m, estados[i - 1], estados[i], S["regenera"])
                ce.append((mostra_estado(N, m, estados[i]), regra))
            resultado["contraexemplo"] = ce

            # os valores (0/1) de cada estado do contra-exemplo, pela ordem de nomes(N)
            valores = []
            for e in estados:
                valores.append(tuple(m.eval(e[n], model_completion=True).as_long() for n in nomes(N)))
            resultado["valores"] = valores
        else:
            resultado["passo"] = True
        return resultado

    return (k_inducao,)


@app.cell
def _(anel, k_inducao):
    _r = k_inducao(anel(3), 1) #chega ao erro em apenas um passo, k = 1
    print("caso base:", _r["base"], "| passo indutivo:", _r["passo"])
    print("contra-exemplo ao passo indutivo:")
    for _estado, _regra in _r["contraexemplo"]:
        print(f"   {_estado}   {'<- ' + _regra if _regra else ''}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    O caso base passa (a partir de $\mathsf{I}$ nunca se chega a um erro), mas o passo indutivo falha logo com $k = 1$: no último passo um processo à espera e com testemunho **entra** na secção crítica, onde já está outro processo.

    O primeiro estado do contra-exemplo **não é acessível** a partir de $\mathsf{I}$: a partir do estado inicial há sempre **um só testemunho** (as regras só o passam de um processo para o vizinho) e **quem está na secção crítica tem-no** (a regra *entrar* não lho tira).

    O contra-exemplo viola uma destas duas propriedades. A falha do passo indutivo não mostra, por isso, que o sistema seja inseguro: mostra apenas que a $k$-indução **não permite concluir**, porque $\neg\mathsf{E}$ não é forte o suficiente para ser provada por indução.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    a k-indução precisa que lhe deem um invariante forte o suficiente; sozinha, com só "não há erro", falha (alínea 2);

    o PDR e os interpolantes descobrem o invariante automaticamente (alínea 3), sem ninguém lho dizer;

    depois comparamos o invariante que eles encontram com este, escrito à mão (bónus)
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### k-indução para vários valores de k

    Corremos a $k$-indução com $N = 3$ para $k = 1, \dots, 5$, sem e com traços simples.
    """)
    return


@app.cell
def _(anel, k_inducao):
    for _simples in [False, True]:
        for _k in range(1, 6):
            _r = k_inducao(anel(3), _k, _simples)
            print(f"traços simples = {_simples}, k = {_k}:  caso base = {_r['base']},  passo indutivo = {_r['passo']}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    O caso base passa sempre, mas o passo indutivo falha para todos estes valores de $k$, mesmo com traços simples: há sempre uma sequência de estados inacessíveis que termina num erro.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. PDR e interpolantes

    Usamos dois algoritmos para provar a segurança. Ambos devolvem um **invariante indutivo**, que verificamos de forma independente com as três condições do princípio de indução:

    - $\mathsf{I} \land \neg inv$ é insatisfazível (os estados iniciais cumprem $inv$);
    - $inv \land \mathsf{T} \land \neg inv'$ é insatisfazível ($inv$ mantém-se após cada transição);
    - $inv \land \mathsf{E}$ é insatisfazível ($inv$ exclui os estados de erro).

    Se as três se verificarem, todos os estados acessíveis cumprem $inv$ e nenhum é de erro: o sistema é seguro.
    """)
    return


@app.cell
def _(z3):
    def e_invariante(S, inv):
        # verifica, só com o solver, se inv é um invariante indutivo que separa I de E
        # inv é uma função de um estado, como init e erro
        X, Xp = S["X"], S["Xp"]

        s1 = z3.Solver()
        s1.add(S["init"](X), z3.Not(inv(X)))                            # I ∧ ¬inv
        inicializacao = (s1.check() == z3.unsat)

        s2 = z3.Solver()
        s2.add(S["dominio"](X), inv(X), S["trans"](X, Xp), z3.Not(inv(Xp)))   # inv ∧ T ∧ ¬inv'
        inducao = (s2.check() == z3.unsat)

        s3 = z3.Solver()
        s3.add(S["dominio"](X), inv(X), S["erro"](X))                   # inv ∧ E
        seguranca = (s3.check() == z3.unsat)

        return {"inicialização": inicializacao, "indução": inducao, "segurança": seguranca,
                "é invariante": inicializacao and inducao and seguranca}

    return (e_invariante,)


@app.cell
def _(anel, e_invariante, z3):
    _S = anel(3)
    print(e_invariante(_S, lambda s: z3.Not(_S["erro"](s))))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Ainda não temos invariantes dos algoritmos, por isso testamos a função com $inv \equiv \neg\mathsf{E}$, de que já sabemos a resposta. A **indução falha**: como vimos na alínea 2, há estados sem erro (inacessíveis) que chegam a um erro numa transição. A função rejeita, como devia, um predicado que não é invariante. Nas secções seguintes aplicamo-la aos invariantes devolvidos pelo PDR e pelo algoritmo de interpolantes.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.1 PDR

    Usamos o `PDR` de `pdr_lia.py` sem o alterar. Esse código trabalha com **CFAs** sobre variáveis inteiras, por isso traduzimos o SFOTS para um CFA com um só local de trabalho, `do`, e três ramos:

    | ramo | relação $\tau(\mathsf{X},\mathsf{X}')$ |
    |---|---|
    | `system → do` | $\mathsf{I}(\mathsf{X}')$: o estado de partida é o inicial |
    | `do → do` | $\mathsf{T}(\mathsf{X},\mathsf{X}')$: uma transição do sistema |
    | `do → error` | $\mathsf{E}(\mathsf{X}) \land \mathsf{X}' = \mathsf{X}$: chegou-se a um erro |

    As restrições de domínio ($0/1$) estão em todos os ramos que escrevem em $\mathsf{X}'$: em `system → do` através de $\mathsf{I}$, em `do → do` através de $\mathsf{T}$ (que inclui $dominio$), e `do → error` não altera o estado.

    Se o PDR responder `sat`, o predicado obtido para o local `do` é um **invariante indutivo** do sistema; convertemo-lo para as nossas variáveis e verificamo-lo com `e_invariante`.
    """)
    return


@app.cell
def _():
    import pdr_lia
    _saidas, _defs = pdr_lia.app.run()   # executa o notebook do professor e devolve o que ele define
    CFA = _defs["CFA"]
    PDR = _defs["PDR"]
    spacer = _defs["spacer"]             # o mesmo sistema de CHCs entregue ao Spacer
    return CFA, PDR, spacer


@app.cell
def _(CFA, PDR, nomes, time, z3):
    def anel_para_cfa(S):
        # traduz o SFOTS do anel para o CFA usado pelo pdr_lia.py
        N = S["N"]
        X  = {n: z3.Int(n) for n in nomes(N)}           # as variáveis do CFA: w0, c0, ...
        Xp = {n: z3.Int(n + "'") for n in nomes(N)}     # e os seus clones: w0', c0', ...
        fica_igual = z3.And([Xp[n] == X[n] for n in nomes(N)])
        ramos = {
            ("system", "do"): S["init"](Xp),                       # o primeiro estado em do é o estado inicial
            ("do", "do"):     S["trans"](X, Xp),                   # cada volta ao do é uma transição do sistema
            ("do", "error"):  z3.And(S["erro"](X), fica_igual),    # chegou-se a um erro
        }
        return CFA(nomes(N), ramos, f"anel com N = {N}")

    def pdr_anel(S):
        # corre o PDR do professor sobre o anel e devolve o resultado e as estatísticas
        p = PDR(anel_para_cfa(S), max_N=20, max_passos=3000)
        inicio = time.time()
        resultado, testemunha = p.resolve()
        tempo = time.time() - inicio
        return {"resultado": resultado, "testemunha": testemunha, "pdr": p,
                "frames": p.N, "lemas": sum(len(l) for l in p.lemas.values()), "tempo": tempo}

    def invariante_pdr(S, F):
        # converte a fórmula F (nas variáveis do CFA: w0, c0, ...) numa função de um estado nosso
        N = S["N"]
        return lambda s: z3.substitute(F, *[(z3.Int(n), s[n]) for n in nomes(N)])

    return anel_para_cfa, invariante_pdr, pdr_anel


@app.cell
def _(anel, e_invariante, invariante_pdr, pdr_anel):
    _S = anel(2)
    _r = pdr_anel(_S)
    print("resultado:", _r["resultado"], "| frames:", _r["frames"], "| lemas:", _r["lemas"],
          "| tempo:", round(_r["tempo"], 2), "s")

    _inv = invariante_pdr(_S, _r["testemunha"]["do"])     # o invariante do local 'do'
    print("verificação independente:", e_invariante(_S, _inv))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    O PDR responde `sat`: existe um modelo das CHCs, por isso o sistema é **seguro**. O invariante obtido para o local `do` passa nas três condições de `e_invariante`. O PDR não usou nenhuma informação dada por nós: aprendeu sozinho os lemas que excluem os estados inacessíveis que faziam falhar a $k$-indução. O invariante é porém **grande** (uma conjunção de dezenas de lemas sobre estados concretos), muito menos legível do que o argumento informal "há um só testemunho e quem está na secção crítica tem-no".
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3.2 Algoritmo de interpolantes e invariantes

    O objetivo é o mesmo do PDR: encontrar um **invariante indutivo** que contenha todos os estados alcançáveis e nenhum estado de erro. O método é diferente.

    O algoritmo olha para dois conjuntos de estados:

    - $R_n$: estados alcançáveis a partir de $I$ em até $n$ transições (os estados "bons");
    - $U_m$: estados que chegam a $E$ em até $m$ transições (os estados "maus").

    Em cada iteração:

    1. Se $R_n$ e $U_m$ se intersetam, existe um caminho de $I$ até $E$ e o sistema é **inseguro**.
    2. Caso contrário, calcula-se um **interpolante** $C$ ("fronteira") tal que $R_n \to C$ e $C \land U_m \to \bot$.
    3. Se $C \land T \land \lnot C'$ é insatisfazível, $C$ é invariante e o sistema é **seguro**.
    4. Se não, tenta-se um **majorante**: alarga-se $C$ com os estados para onde ele "foge", até ficar fechado sem tocar em $U_m$.
    5. Se nada disto resulta, aumenta-se $n$ ou $m$ (alternadamente) e repete-se.

    O interpolante é calculado **via CHCs**, tal como na aula de 23 de novembro. O predicado $Itp$ é a incógnita e as duas condições

    $$A \to Itp \qquad\qquad Itp \land B \to \bot$$

    são cláusulas de Horn, que o Spacer (`SolverFor("HORN")`) resolve. O modelo devolvido pode conter quantificadores, que eliminamos com a tática `qe`.
    """)
    return


@app.cell
def _(z3):
    def variaveis_livres(f): #devolve o conjunto de todas as variáveis que aparecem numa fórmula
        # devolve todas as variáveis (constantes não interpretadas) que aparecem em f
        vistos, vs = set(), set()
        def visita(g):
            if g in vistos: return
            vistos.add(g)
            if z3.is_app(g):
                # uma variável é uma aplicação sem argumentos e não interpretada (ex.: w0_x1)
                if g.num_args() == 0 and g.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    vs.add(g)
                for h in g.children(): visita(h)
            elif z3.is_quantifier(g):
                visita(g.body())
        visita(f)
        return vs

    def tem_quantificadores(f):
        #diz True se a fórmula tem algum ForAll ou Exists em qualquer sítio.
        if z3.is_quantifier(f): return True
        return z3.is_app(f) and any(tem_quantificadores(h) for h in f.children())

    def sem_quantificadores(f):
        #recebe uma fórmula que pode ter quantificadores e devolve uma equivalente sem quantificadores.
        if not tem_quantificadores(f):
            return z3.simplify(f)
        g = z3.Goal(); g.add(f)
        t = z3.Then(z3.Tactic("qe"), z3.Tactic("ctx-solver-simplify"))
        return z3.simplify(z3.Or([z3.And(*sg) for sg in t(g)]))

    def interpolante(A, B): # procura C (a "fronteira") tal que  A -> C  e  C ∧ B -> False

        As, Bs = variaveis_livres(A), variaveis_livres(B) # calcula as variáveis de A e de B
        comuns = sorted(As & Bs, key=str)                 # C só pode falar das variáveis comuns a A e B
        # Itp é o predicado desconhecido (a incógnita das CHCs)
        Itp = z3.Function("Itp", *([v.sort() for v in comuns] + [z3.BoolSort()]))
        C = Itp(*comuns)
        s = z3.SolverFor("HORN")                   # solver de CHCs (Spacer)
        s.add(z3.ForAll(list(As), z3.Implies(A, C)),                            # A -> C : tudo o que é bom está em C(dentro da fronteira)
              z3.ForAll(list(Bs), z3.Implies(z3.And(C, B), z3.BoolVal(False)))) # C ∧ B -> False:nada do que é mau está em C
        if s.check() != z3.sat:   # sem solução: A e B intersetam-se
            return None
        return sem_quantificadores(s.model().eval(C))   # Spacer encontrou um formula para Itp

    def unsat(*fs):
        # True se a conjunção das fórmulas é impossível
        s = z3.Solver(); s.add(*fs)
        return s.check() == z3.unsat

    def renomeia(f, de, para):
        # troca as variáveis de um estado pelas de outro (ex.: estado y_m -> estado X)
        return z3.substitute(f, *[(de[n], para[n]) for n in de])
        # procura C (a "fronteira") tal que  A -> C  e  C ∧ B -> False

    def iguais(a, b):
        # os dois estados têm os mesmos valores em todas as variáveis
        return z3.And([a[n] == b[n] for n in a])

    return iguais, interpolante, renomeia, unsat


@app.cell
def _(iguais, interpolante, renomeia, time, unsat, z3):
    def itp_mc(S, max_iter=30, max_maj=10):
        X = lambda i: S["declare"](f"x{i}")   # estados do lado "bom" (para a frente a partir de I)
        Y = lambda j: S["declare"](f"y{j}")   # estados do lado "mau" (para trás a partir de E)
        base = S["X"]                         # estado genérico onde escrevemos o invariante final
        inicio = time.time()
        res = lambda r, inv, n, m, it: {"resultado": r, "invariante": inv, "n": n, "m": m,
                                        "iteracoes": it, "tempo": time.time() - inicio}

        # caso trivial: o próprio estado inicial já é erro
        if not unsat(S["init"](base), S["erro"](base)):
            return res("unsafe", None, 0, 0, 0)

        n = m = 0
        R = S["init"](X(0))                                   # R_0: só o estado inicial
        U = z3.And(S["erro"](Y(0)), S["dominio"](Y(0)))       # U_0: só os estados de erro

        for it in range(1, max_iter + 1): #cada iteração tem 5 passos

            # passo 1: R_n e U_m tocam-se? (o último estado de R é igual ao primeiro de U)
            A = z3.And(R, iguais(X(n), Y(m)))
            if not unsat(A, U):
                return res("unsafe", None, n, m, it)          # há caminho de I até ao E(logo estado inseguro)

            # passo 2: fronteira C entre R_n e U_m, calcula o interpolante e passa-o para o estado genérico.
            C = renomeia(interpolante(A, U), Y(m), base)

            # passo 3: C(fronteira) é invariante? (é verdade: se de dentro de C, uma transição nunca sai de C)
            # Se não existe, C está fechada
            Xa, Xb = X(n), X(n + 1)
            if unsat(S["dominio"](Xa), renomeia(C, base, Xa),
                     S["trans"](Xa, Xb), z3.Not(renomeia(C, base, Xb))):
                return res("safe", C, n, m, it)

            # passo 4: majorante, alargar C até ficar fechado
            Smaj = C
            for k in range(max_maj):
                # estados para onde se vai a partir de Smaj com uma transição
                A5 = z3.And(S["dominio"](X(n)), renomeia(Smaj, base, X(n)), S["trans"](X(n), Y(m)))
                if not unsat(A5, U):
                    break                                      # se alargar tocaria no erro: desiste
                Cs = renomeia(interpolante(A5, U), Y(m), base) # se não nova fronteira para esses estados
                if unsat(S["dominio"](base), Cs, z3.Not(Smaj)):
                    return res("safe", Smaj, n, m, it)        # não acrescenta nada: Smaj está fechado
                Smaj = z3.simplify(z3.Or(Smaj, Cs))           # junta os estados para onde "fugia"

            # passo 5: se isso falhar, aumentam-se os conjuntos (n ou m, alternadamente) e repete-se tudo com pedaços maiores
            if it % 2 == 1:
                R = z3.And(R, S["trans"](X(n), X(n + 1))); n += 1                          # mais um passo para a frente(n+=1)
            else:
                U = z3.And(U, S["trans"](Y(m + 1), Y(m)), S["dominio"](Y(m + 1))); m += 1  # mais um passo para trás(m+=1)

        return res("unknown", None, n, m, max_iter)           # esgotou as iterações sem concluir

    return (itp_mc,)


@app.cell
def _(anel, e_invariante, itp_mc, renomeia):
    _S = anel(2)
    _r = itp_mc(_S)
    print(_r["resultado"], "| (n, m) =", (_r["n"], _r["m"]), "| iterações:", _r["iteracoes"],
          "| tempo:", round(_r["tempo"], 2), "s")
    # verificação independente do invariante encontrado
    e_invariante(_S, lambda s: renomeia(_r["invariante"], _S["X"], s))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    O algoritmo responde **seguro** logo na primeira iteração, com $n = m = 0$: não foi preciso aumentar $R_n$ nem $U_m$. O invariante devolvido passa nas três condições de `e_invariante`, o que confirma de forma independente que o sistema é seguro para $N = 2$.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Variante com regeneração

    Acrescenta-se a regra **regenerar**: um processo à espera e sem testemunho cria um testemunho novo ($w_i \land \lnot t_i \to t_i' = 1$). A ideia é recuperar um testemunho perdido, mas no nosso sistema o testemunho nunca se perde, por isso a regra pode criar um **segundo** testemunho. Com dois testemunhos, dois processos podem entrar na secção crítica ao mesmo tempo, e o sistema deixa de ser seguro.

    Usamos `anel(N, regenera=True)`, já definido na alínea 1, e aplicamos os dois algoritmos da alínea 3, que devem agora detetar a insegurança:

    - o **PDR** responde `unsat` e devolve o caminho de locais do CFA até `error`;
    - o **`itp_mc`** responde `unsafe` e devolve o par $(n, m)$ em que $R_n$ e $U_m$ se intersetaram.
    """)
    return


@app.cell
def _(anel, itp_mc, pdr_anel):
    _S = anel(2, regenera=True)

    # PDR: com unsat, a testemunha é o caminho de locais do CFA até ao erro
    _r = pdr_anel(_S)
    print("PDR:", _r["resultado"], "| frames:", _r["frames"], "| tempo:", round(_r["tempo"], 2), "s")
    print("     caminho:", " → ".join(_r["testemunha"]))

    # interpolantes: com unsafe, (n, m) diz onde os pedaços bom e mau se tocaram
    _r2 = itp_mc(_S)
    print("ITP:", _r2["resultado"], "| (n, m) =", (_r2["n"], _r2["m"]), "| iterações:", _r2["iteracoes"],
          "| tempo:", round(_r2["tempo"], 2), "s")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Os dois algoritmos detetam a insegurança. O caminho do PDR entra em `do` pelo estado inicial e faz depois 5 transições `do → do` antes de chegar a `error`.

    O `itp_mc` deteta o encontro com $(n, m) = (3, 2)$, ou seja, $3$ passos a partir de $I$ mais $2$ passos até $E$, também $5$ transições.

    Os dois concordam no comprimento do caminho, mas nenhum mostra que regras foram usadas. Para isso usamos o BMC.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Traço de erro com BMC

    A função `bmc(S, K)` procura o traço mais curto de $I$ até $E$: para $k = 0, 1, \dots, K$ testa se existe um caminho de $k$ transições cujo último estado é erro. O primeiro $k$ que dá `sat` é o comprimento mínimo. Se nenhum der, devolve `None`.
    """)
    return


@app.cell
def _(mostra_estado, regra_usada, z3):
    def bmc(S, K):
        # devolve o traço mais curto (<= K transições) de I até E, ou None
        N = S["N"]
        estados = [S["declare"](0)]
        s = z3.Solver()
        s.add(S["init"](estados[0]))                  # o traço começa no estado inicial
        for k in range(K + 1):
            s.push()                                  # guarda o solver antes de testar o erro
            s.add(S["erro"](estados[k]))              # o último estado (k) é erro?
            if s.check() == z3.sat:
                m = s.model()
                traco = [(mostra_estado(N, m, estados[0]), None)]
                for i in range(1, k + 1):             # em cada passo, o estado e a regra usada
                    traco.append((mostra_estado(N, m, estados[i]),
                                  regra_usada(N, m, estados[i - 1], estados[i], S["regenera"])))
                return traco
            s.pop()                                   # tira a condição de erro
            estados.append(S["declare"](k + 1))       # acrescenta mais um estado
            s.add(S["trans"](estados[k], estados[k + 1]))   # ligado ao anterior por uma transição
        return None

    return (bmc,)


@app.cell
def _(anel, bmc):
    _traco = bmc(anel(2, regenera=True), 10)
    for _i, (_estado, _regra) in enumerate(_traco):
        print(f"estado {_i}: {_estado}" + (f"   <- {_regra}" if _regra else ""))

    print("\nsem regenerar:", bmc(anel(2), 10)) #sem a regra regenerar não chega a estado de erro
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    O traço mais curto tem $5$ transições, o mesmo comprimento dado pelo PDR e pelo `itp_mc`. Os dois processos pedem para entrar. O processo 1, à espera e sem testemunho, **regenera** um testemunho, e a partir daí há dois testemunhos no anel. Cada processo entra na secção crítica com o seu, e chega-se ao erro $c_0 \land c_1$.

    Sem a regra regenerar, `bmc` devolve `None` até $K = 10$, o que está de acordo com a segurança provada na alínea 3.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. Comparação: PDR, interpolantes e Spacer

    Para $N$ crescente, corremos os três algoritmos na versão segura e na variante com regeneração e registamos:

    - o **resultado**;
    - o **tempo** de execução;
    - o número de **iterações**: frames do PDR, par $(n, m)$ e número de iterações do `itp_mc`. O Spacer não expõe este valor;
    - a **dimensão do invariante**, medida como o número de átomos distintos (comparações como $t_0 = 1$) da fórmula. Para o PDR mostramos também o número de lemas.

    O **Spacer** é usado através da função `spacer` de `pdr_lia.py`, que entrega ao Z3 o mesmo sistema de CHCs construído a partir do CFA da alínea 3.
    """)
    return


@app.cell
def _(
    anel,
    anel_para_cfa,
    e_invariante,
    invariante_pdr,
    itp_mc,
    pdr_anel,
    renomeia,
    spacer,
    time,
    z3,
):
    def dimensao(f):
        # número de átomos distintos (comparações como t0 == 1) na fórmula
        atomos, vistos = set(), set()
        def visita(g):
            if g.get_id() in vistos: return
            vistos.add(g.get_id())
            if z3.is_and(g) or z3.is_or(g) or z3.is_not(g):
                for h in g.children(): visita(h)       # desce pelos And/Or/Not
            elif not (z3.is_true(g) or z3.is_false(g)):
                atomos.add(g.get_id())                 # chegou a um átomo
        visita(f)
        return len(atomos)

    def spacer_anel(S):
        # corre o Spacer sobre as CHCs do CFA do anel
        inicio = time.time()
        r, inv = spacer(anel_para_cfa(S), timeout_ms=120_000)
        return {"resultado": r, "invariante": None if inv is None else inv["do"],
                "tempo": time.time() - inicio}

    def compara(Ns):
        # uma linha da tabela por cada N e cada versão (segura / regeneração)
        tabela = []
        for N in Ns:
            for regenera in (False, True):
                S = anel(N, regenera)
                p = pdr_anel(S)
                i = itp_mc(S)
                s = spacer_anel(S)
                tabela.append({
                    "N": N, "regenera": regenera,
                    "PDR": p["resultado"], "PDR tempo": round(p["tempo"], 2),
                    "PDR frames": p["frames"], "PDR lemas": p["lemas"],
                    "PDR dim": dimensao(p["testemunha"]["do"]) if p["resultado"] == "sat" else "-",
                    "ITP": i["resultado"], "ITP tempo": round(i["tempo"], 2),
                    "ITP (n,m)": str((i["n"], i["m"])), "ITP iterações": i["iteracoes"],
                    "ITP dim": dimensao(i["invariante"]) if i["invariante"] is not None else "-",
                    "Spacer": s["resultado"], "Spacer tempo": round(s["tempo"], 2),
                    "Spacer dim": dimensao(s["invariante"]) if s["invariante"] is not None else "-",
                    # verificação independente de cada invariante devolvido
                    "PDR inv ok": e_invariante(S, invariante_pdr(S, p["testemunha"]["do"]))["é invariante"]
                                  if p["resultado"] == "sat" else "-",
                    "ITP inv ok": e_invariante(S, lambda e: renomeia(i["invariante"], S["X"], e))["é invariante"]
                                  if i["invariante"] is not None else "-",
                    "Spacer inv ok": e_invariante(S, invariante_pdr(S, s["invariante"]))["é invariante"]
                                     if s["invariante"] is not None else "-",
                })
        return tabela

    return (compara,)


@app.cell
def _(compara, mo):
    tabela5 = compara([2, 3])
    mo.ui.table(tabela5, selection=None)
    return (tabela5,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Os três algoritmos dão sempre o mesmo veredicto: seguro na versão normal e inseguro com regeneração. Os tempos, o número de lemas e a dimensão dos invariantes variam um pouco de execução para execução (dependem dos modelos que o Z3 escolhe), mas as tendências mantêm-se:

    - **Spacer**: é de longe o mais rápido (menos de 1 s) e o que dá o invariante mais pequeno. A sua generalização produz invariantes próximos do argumento informal (não há dois testemunhos e quem está na secção crítica tem-no).
    - **PDR**: é o que mais cresce com $N$: de $N = 2$ para $N = 3$ o tempo e o número de lemas aumentam várias vezes. Cada lema exclui um conjunto de estados, e o número de estados cresce exponencialmente com $N$ ($3N$ variáveis).
    - **Interpolantes** (`itp_mc`): conclui sempre em $(n, m) = (0, 0)$, numa iteração, porque é o majorante que faz o trabalho. O tempo também cresce com $N$ e o invariante é o maior dos três, porque o majorante acumula disjunções de fronteiras.

    Na variante com regeneração, o PDR e o `itp_mc` detetam a insegurança à mesma profundidade para $N = 2$ e $N = 3$ (7 frames; $(n, m) = (3, 2)$). Isto está de acordo com o BMC: o traço de erro só envolve dois processos, por isso o seu comprimento (5 transições) não depende de $N$.

    A tabela pára em $N = 3$. De $N = 2$ para $N = 3$ o tempo do PDR e do `itp_mc` já aumenta várias vezes (o PDR passa para dezenas de segundos), para um espaço de estados 8 vezes maior. Com $N = 4$ ($4096$ estados) os tempos deixam de ser razoáveis para correr a tabela completa no notebook, e o próprio enunciado aponta para tempos da ordem dos minutos a partir de $N = 5$.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Testes

    Verificamos automaticamente que:

    - para $N \le 3$, a resposta dos três algoritmos coincide com uma **pesquisa em largura (BFS)** dos estados acessíveis, feita em Python sem usar as fórmulas do Z3, o que a torna uma referência independente;
    - todos os invariantes devolvidos passam em `e_invariante` (colunas "inv ok" da tabela);
    - o traço devolvido por `bmc` é de facto um traço do SFOTS: começa em $\mathsf{I}$, cada passo satisfaz $\mathsf{T}$ e acaba em $\mathsf{E}$.
    """)
    return


@app.cell
def _(nomes):
    #Código (BFS)

    def muda(e, alteracoes):
        # cópia do estado e com algumas variáveis alteradas
        novo = dict(e)
        novo.update(alteracoes)
        return novo

    def sucessores(N, e, regenera=False):
        # aplica as regras diretamente em Python (sem Z3) e devolve os estados seguintes
        res = []
        for i in range(N):
            j = (i + 1) % N
            w, c, t, tj = f"w{i}", f"c{i}", f"t{i}", f"t{j}"
            inativo = e[w] == 0 and e[c] == 0
            if inativo:                              res.append(muda(e, {w: 1}))                 # pedir
            if e[w] == 1 and e[t] == 1:              res.append(muda(e, {w: 0, c: 1}))           # entrar
            if e[c] == 1:                            res.append(muda(e, {c: 0, t: 0, tj: 1}))    # sair
            if inativo and e[t] == 1:                res.append(muda(e, {t: 0, tj: 1}))          # passar
            if regenera and e[w] == 1 and e[t] == 0: res.append(muda(e, {t: 1}))                 # regenerar
        return res

    def bfs(N, regenera=False):
        # explora todos os estados acessíveis; devolve (seguro?, nº de estados visitados)
        inicial = {n: 0 for n in nomes(N)}
        inicial["t0"] = 1
        chave = lambda e: tuple(e[n] for n in nomes(N))     # o estado como tuplo, para o guardar em vistos
        vistos = {chave(inicial)}
        fila = [inicial]
        while fila:
            e = fila.pop(0)
            if any(e[f"c{i}"] == 1 and e[f"c{j}"] == 1 for i in range(N) for j in range(i + 1, N)):
                return False, len(vistos)                    # encontrou um erro acessível
            for f in sucessores(N, e, regenera):
                if chave(f) not in vistos:
                    vistos.add(chave(f))
                    fila.append(f)
        return True, len(vistos)                             # explorou tudo sem erros

    return (bfs,)


@app.cell
def _(z3):
    #Código (validar o traço do BMC)

    def valida_traco(S, traco):
        # confirma que o traço é do SFOTS: fixa os valores de cada estado e testa I, T e E
        estados = [S["declare"](f"v{k}") for k in range(len(traco))]
        s = z3.Solver()
        for e, (texto, _) in zip(estados, traco):
            for parte in texto.split():                      # ex.: "P0:101"
                i, bits = parte[1:].split(":")
                for v, b in zip("wct", bits):
                    s.add(e[f"{v}{i}"] == int(b))
        s.add(S["init"](estados[0]))                         # começa no estado inicial
        for a, b in zip(estados, estados[1:]):
            s.add(S["trans"](a, b))                          # cada passo é uma transição
        s.add(S["erro"](estados[-1]))                        # acaba num erro
        return s.check() == z3.sat

    return (valida_traco,)


@app.cell
def _(anel, bfs, bmc, tabela5, valida_traco):
    #Código (correr os testes)

    _seguro = lambda r: r in ("sat", "safe")     # PDR/Spacer dizem sat, o itp_mc diz safe

    for _l in tabela5:
        _ref, _n = bfs(_l["N"], _l["regenera"])
        _concordam = _seguro(_l["PDR"]) == _seguro(_l["ITP"]) == _seguro(_l["Spacer"]) == _ref
        _invs = all(_l[_c] in (True, "-") for _c in ["PDR inv ok", "ITP inv ok", "Spacer inv ok"])
        print(f"N = {_l['N']}, regenera = {_l['regenera']}: BFS -> {'seguro' if _ref else 'inseguro'} "
              f"({_n} estados) | algoritmos concordam com a BFS: {_concordam} | invariantes válidos: {_invs}")

    for _N in [2, 3]:
        _S = anel(_N, regenera=True)
        print(f"N = {_N}: traço do bmc é válido: {valida_traco(_S, bmc(_S, 10))}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Bónus: invariante à mão

    O argumento informal da secção "Contexto" é: *há exatamente um testemunho e quem está na secção crítica tem-no*. Em fórmula:

    $$\mathsf{inv} \;\equiv\; \Big(\sum_i t_i = 1\Big) \;\land\; \bigwedge_i \big(c_i \to t_i\big)$$

    Implica a segurança: se $c_i$ e $c_j$ com $i \neq j$, então $t_i$ e $t_j$, e a soma dos testemunhos seria pelo menos 2. Verificamos com `e_invariante` que é indutivo, para a versão normal e para a variante com regeneração.
    """)
    return


@app.cell
def _(anel, e_invariante, z3):
    def invariante_manual(N, s):
        um  = z3.Sum([s[f"t{i}"] for i in range(N)]) == 1                                # há exatamente um testemunho
        tem = z3.And([z3.Implies(s[f"c{i}"] == 1, s[f"t{i}"] == 1) for i in range(N)])   # quem esta na secção crítica tem o testemunho
        return z3.And(um, tem)

    for _N in [2, 3, 4, 5, 6]:
        print(f"N = {_N}:",
              "normal", e_invariante(anel(_N), lambda s: invariante_manual(_N, s)),
              "| regenera", e_invariante(anel(_N, True), lambda s: invariante_manual(_N, s)))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    - **O invariante à mão** diz o argumento informal: há um só testemunho, e quem está na secção crítica tem-no.
    - **É indutivo** para todos os $N$ testados e muito mais pequeno do que os invariantes dos algoritmos ($N + 1$ condições). Na variante com regeneração **falha a indução**, porque aí pode haver dois testemunhos.
    - **$k$-indução reforçada:** com a propriedade $\mathsf{inv} \land \lnot\mathsf{E}$, a indução passa logo com $k = 1$ (é a condição de indução de `e_invariante`), porque $\mathsf{inv}$ exclui os estados inacessíveis que faziam a $k$-indução da alínea 2 falhar.
    -  Isto é uma justificação a partir de `e_invariante`; não corremos a `k_inducao` com esta propriedade.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Diálogo com ferramentas LLM

    https://claude.ai/share/f8a96c5e-20a6-4880-987d-73baca1004f6
    """)
    return


if __name__ == "__main__":
    app.run()
