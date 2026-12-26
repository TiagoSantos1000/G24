# /// script
# dependencies = ["marimo", "pysmt", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.24.2"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import time
    from fractions import Fraction
    from pysmt.shortcuts import And, Or, Not, Implies, Equals, Int, Real, Symbol, Solver
    from pysmt.typing import INT, REAL


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 4 — Exercício 1
    ## Pâncreas artificial

    **Problema.** Uma bomba de insulina lê a glicose $G$ de $\Delta = 10$ em $\Delta$ minutos e escolhe a
    taxa de infusão $u$. Como a insulina ativa $I$ continua a atuar depois de a infusão parar, o
    controlador usa a **glicose prevista** $G_p \equiv G - \frac{a}{b} I$. Queremos provar que nunca há
    hipoglicemia ($G \ge 70$) e que o modo ALARME é inalcançável.

    **Abordagem.** Modelamos o controlador como um autómato híbrido (Capítulo 5), convertemo-lo num
    FOTS em pySMT e verificamo-lo com BMC, $k$-indução e invariantes indutivos.

    ## Pretende-se

    1. Desenhar o autómato híbrido: modos, invariantes, fluxos, guardas e
       resets.
    2. Codificar o autómato como FOTS em pySMT. A relação de transição tem
       dois tipos de transições: **não temporizadas** (mudança de modo) e
       **temporizadas** (um passo de Euler). A codificação tem de garantir a
       urgência das transições discretas.
    3. Usar BMC para mostrar que, em todos os traços com até 20 transições,
       nunca há hipoglicemia ($G \ge 70$) e o modo ALARME é inalcançável.
    4. Tentar provar $G \ge 70$ por $k$-indução e explicar porque falha.
       Encontrar depois um **invariante indutivo** mais forte que prove as
       duas propriedades da alínea 3 para qualquer número de passos.
    5. Após uma refeição, o doente está em BOLUS com $G = 210$, $I = 0$ e
       $t = 0$, e a partir daí $r \le 0{,}5$. Determinar durante quanto
       tempo, no pior caso, se mantém $G > 180$.
    6. Repetir a verificação com $L_s = 72$. Apresentar e interpretar o
       contraexemplo. Deduzir uma relação entre $L_s$, $\Delta$, $a$, $b$ e
       $u_B$ que garanta a segurança.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. O autómato híbrido

    **Variáveis:** $G$ (glicose), $I$ (insulina ativa) e $t$ (relógio do modo). A entrada
    $r \in [0, r_{max}]$ é não determinista.

    **Fluxo** (igual em BASAL, BOLUS e SUSP, só muda $u$):

    $$\dot G = r - a\,I \qquad \dot I = u - b\,I \qquad \dot t = 1$$

    | modo | $u$ | invariante | sai para | guarda | reset |
    |:---|:---:|:---|:---|:---|:---|
    | **BASAL** | $u_b$ | $G_p \ge L_s \land 50 \le G \le 180$ | SUSP <br> BOLUS | $G_p < L_s$ <br> $G > 180 \land G_p \ge L_s$ | $t := 0$ <br> $t := 0$ |
    | **BOLUS** | $u_B$ | $G_p \ge L_s \land 140 < G \le 300 \land t < T_B$ | SUSP <br> BASAL | $G_p < L_s$ <br> $t \ge T_B \lor G \le 140$ | $t := 0$ <br> — |
    | **SUSP** | $0$ | $50 \le G \le 300 \land (G \le 100 \lor t < T_S)$ | BASAL | $G > 100 \land t \ge T_S$ | — |
    | **ALARME** | — | — | — | absorvente | — |

    De BASAL, BOLUS e SUSP passa-se a ALARME se $G < 50 \lor G > 300$, sem reset.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.mermaid("""
    flowchart LR
        ini(( )) -- "G ∈ [100,180], I ∈ [0,20], t = 0" --> BASAL
        BASAL["<b>BASAL</b><br/>Ġ = r − a·I<br/>İ = u_b − b·I<br/>ṫ = 1<br/>Gp ≥ Ls<br/>50 ≤ G ≤ 180"]
        BOLUS["<b>BOLUS</b><br/>Ġ = r − a·I<br/>İ = u_B − b·I<br/>ṫ = 1<br/>Gp ≥ Ls<br/>140 < G ≤ 300<br/>t < T_B"]
        SUSP["<b>SUSP</b><br/>Ġ = r − a·I<br/>İ = −b·I<br/>ṫ = 1<br/>50 ≤ G ≤ 300<br/>G ≤ 100 ∨ t < T_S"]
        ALARME["<b>ALARME</b><br/>absorvente"]
        BASAL -- "Gp < Ls<br/>t' = 0" --> SUSP
        BASAL -- "G > 180 ∧ Gp ≥ Ls<br/>t' = 0" --> BOLUS
        BOLUS -- "Gp < Ls<br/>t' = 0" --> SUSP
        BOLUS -- "t ≥ T_B ∨ G ≤ 140" --> BASAL
        SUSP -- "G > 100 ∧ t ≥ T_S" --> BASAL
        BASAL -- "G < 50 ∨ G > 300" --> ALARME
        BOLUS -- "G < 50 ∨ G > 300" --> ALARME
        SUSP -- "G < 50 ∨ G > 300" --> ALARME
        ALARME --> ALARME
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Invariantes e urgência.** As transições são urgentes: em cada leitura do sensor, se alguma guarda
    estiver ativa, o controlador muda logo de modo, sem o tempo avançar.

    O tempo só avança quando
    nenhuma guarda está ativa, por isso o invariante de cada modo é a **negação das suas guardas de
    saída**. Por exemplo, em BASAL:

    | sai se | logo, só fica se |
    |---|---|
    | $G_p < L_s$ | $G_p \ge L_s$ |
    | $G > 180 \land G_p \ge L_s$ | $G \le 180$ |
    | $G < 50 \lor G > 300$ | $50 \le G \le 300$ |

    O que dá $G_p \ge L_s \land 50 \le G \le 180$. O invariante só é exigido no início de cada passo: um
    limite pode ser ultrapassado durante os $\Delta$ minutos, e o controlador só reage na leitura
    seguinte.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. O FOTS em pySMT

    ### Modos e parâmetros

    Os modos são representados por inteiros, como na ficha 12: o pySMT não tem tipos enumerados e um
    inteiro garante que só há um modo ativo de cada vez. Os parâmetros são racionais exatos
    (`Fraction`), para o solver não trabalhar com os arredondamentos dos *floats*.
    """)
    return


@app.cell
def _():
    BASAL, BOLUS, SUSP, ALARME = Int(0), Int(1), Int(2), Int(3)
    NOMES = {0: "BASAL", 1: "BOLUS", 2: "SUSP", 3: "ALARME"}

    PARAMS = {
        "Delta": Fraction("10"),
        "a": Fraction("0.02"),
        "b": Fraction("0.05"),
        "ub": Fraction("1"),       # infusão em BASAL
        "uB": Fraction("3"),       # infusão em BOLUS
        "rmax": Fraction("1.2"),
        "Ls": Fraction("90"),      # limiar de suspensão
        "TB": Fraction("30"),
        "TS": Fraction("30"),
    }
    return ALARME, BASAL, BOLUS, NOMES, PARAMS, SUSP


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Estado e estado inicial

    O estado é $\mathsf{X} \equiv (m, G, I, t, r)$: o modo, as variáveis contínuas e a entrada $r$ do
    passo. O sistema começa em BASAL, com $t = 0$, $G \in [100, 180]$ e $I \in [0, 20]$.
    """)
    return


@app.cell
def _(BASAL):
    def declare(i): #cria as variáveis do instante i. São incógnitas e é o Solver que lhes dá valor
        s = {}
        s["m"] = Symbol("m" + str(i), INT)     # modo
        s["G"] = Symbol("G" + str(i), REAL)    # glicose
        s["I"] = Symbol("I" + str(i), REAL)    # insulina ativa
        s["t"] = Symbol("t" + str(i), REAL)    # relógio do modo
        s["r"] = Symbol("r" + str(i), REAL)    # entrada de glicose no passo
        return s

    def init(s): #estado inicial
        return And(
            Equals(s["m"], BASAL),
            Equals(s["t"], Real(0)),
            s["G"] >= Real(100), s["G"] <= Real(180),
            s["I"] >= Real(0), s["I"] <= Real(20)
        )

    def Gp(P, s):
        # glicose prevista: G - (a/b) I
        return s["G"] - Real(P["a"] / P["b"]) * s["I"]

    return Gp, declare, init


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Transições não temporizadas (mudança de modo)

    Há uma transição *untimed* por cada seta do autómato: verifica-se a guarda, muda-se de modo e
    aplica-se o reset. O tempo não passa, por isso $G$ e $I$ não mudam.
    """)
    return


@app.cell
def _(ALARME, BASAL, BOLUS, Gp, SUSP):
    def untimed(P, s, p): #realiza uma mudança de modo 
    
        # mudanças de modo: G e I ficam iguais
        iguais = And(Equals(p["G"], s["G"]), Equals(p["I"], s["I"]))

        #todas as transições possiveis (s-antes, p-depois)
        basal_susp = And(
            Equals(s["m"], BASAL),            # antes estava em BASAL
            Equals(p["m"], SUSP),             # depois está em SUSP
            Gp(P, s) < Real(P["Ls"]),         # guarda: a glicose prevista está abaixo de 90
            Equals(p["t"], Real(0)),          # reset: o relógio do modo volta a 0
            iguais                            # G e I não mudam, porque não passou tempo
        )
        basal_bolus = And(
            Equals(s["m"], BASAL), Equals(p["m"], BOLUS),
            s["G"] > Real(180), Gp(P, s) >= Real(P["Ls"]),
            Equals(p["t"], Real(0)), iguais
        )
        bolus_susp = And(
            Equals(s["m"], BOLUS), Equals(p["m"], SUSP),
            Gp(P, s) < Real(P["Ls"]),
            Equals(p["t"], Real(0)), iguais
        )
        bolus_basal = And(
            Equals(s["m"], BOLUS), Equals(p["m"], BASAL),
            Or(s["t"] >= Real(P["TB"]), s["G"] <= Real(140)),
            Equals(p["t"], s["t"]), iguais
        )
        susp_basal = And(
            Equals(s["m"], SUSP), Equals(p["m"], BASAL),
            s["G"] > Real(100), s["t"] >= Real(P["TS"]),
            Equals(p["t"], s["t"]), iguais
        )
        alarme = And(
            Not(Equals(s["m"], ALARME)), Equals(p["m"], ALARME),
            Or(s["G"] < Real(50), s["G"] > Real(300)),
            Equals(p["t"], s["t"]), iguais
        )
        return Or(basal_susp, basal_bolus, bolus_susp, bolus_basal, susp_basal, alarme)

    return (untimed,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Transições temporizadas (um passo de Euler)

    O tempo avança $\Delta$ minutos no mesmo modo, com um passo de Euler:

    $$G' = G + \Delta(r - a I) \qquad I' = I + \Delta(u - b I) \qquad t' = t + \Delta$$

    **Urgência.** Em cada transição exige-se o invariante do modo no estado de partida. Como o invariante
    é a negação das guardas de saída, isto equivale a exigir que nenhuma guarda esteja ativa.
    """)
    return


@app.cell
def _(BASAL, BOLUS, Gp, SUSP):
    def euler(P, s, p, u):
        # passam Delta minutos no mesmo modo, com infusão u
        D = Real(P["Delta"])
        return And(
            Equals(p["m"], s["m"]),                                          # modo não muda
            s["r"] >= Real(0), s["r"] <= Real(P["rmax"]),                    # entrada de glicose, escolhida pelo solver
            Equals(p["G"], s["G"] + D * (s["r"] - Real(P["a"]) * s["I"])),   # sobe com r, desce com a insulina
            Equals(p["I"], s["I"] + D * (Real(u) - Real(P["b"]) * s["I"])),  # sobe com u, desce com a eliminação
            Equals(p["t"], s["t"] + D)
        )

    def timed(P, s, p):
        # um caso por modo: "estou neste modo" + "estou dentro dos limites" + "passam 10 minutos"

        timed_basal = And(
            Equals(s["m"], BASAL),                            # estou em BASAL
            Gp(P, s) >= Real(P["Ls"]),                        # não preciso de suspender
            s["G"] >= Real(50), s["G"] <= Real(180),          # nem de alarme, nem de reforçar
            euler(P, s, p, P["ub"])                           # 10 minutos com infusão 1
        )
        timed_bolus = And(
            Equals(s["m"], BOLUS),                            # estou em BOLUS
            Gp(P, s) >= Real(P["Ls"]),                        # não preciso de suspender
            s["G"] > Real(140), s["G"] <= Real(300),          # ainda está alta, mas sem alarme
            s["t"] < Real(P["TB"]),                           # ainda não passaram os 30 minutos
            euler(P, s, p, P["uB"])                           # 10 minutos com infusão 3
        )
        timed_susp = And(
            Equals(s["m"], SUSP),                             # estou em SUSP
            s["G"] >= Real(50), s["G"] <= Real(300),          # sem alarme
            # continuo suspenso se a glicose está baixa OU se ainda não passaram os 30 minutos
            Or(s["G"] <= Real(100), s["t"] < Real(P["TS"])),
            euler(P, s, p, 0)                                 # 10 minutos sem infusão
        )
        # só um deles pode ser verdadeiro, porque s só está num modo
        return Or(timed_basal, timed_bolus, timed_susp)

    return (timed,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Relação de transição e modelo

    A relação de transição é a disjunção das transições anteriores e de um laço em ALARME, que é
    absorvente.

    A função `cria_modelo(P)` junta as peças do FOTS para os parâmetros `P`.
    """)
    return


@app.cell
def _(ALARME, Gp, declare, init, timed, untimed):
    def trans(P, s, p):
        # em ALARME nada muda
        laco = And(
            Equals(s["m"], ALARME), Equals(p["m"], ALARME),
            Equals(p["G"], s["G"]), Equals(p["I"], s["I"]), Equals(p["t"], s["t"])
        )
        # em cada passo: ou muda de modo, ou passa tempo, ou está em ALARME
        return Or(untimed(P, s, p), timed(P, s, p), laco)

    def cria_modelo(P):
        # junta as peças do FOTS num dicionário, para os parâmetros P
        S = {}
        S["P"] = P
        S["declare"] = declare
        S["init"] = init
        S["Gp"] = lambda s: Gp(P, s)
        S["untimed"] = lambda s, p: untimed(P, s, p)
        S["timed"] = lambda s, p: timed(P, s, p)
        S["trans"] = lambda s, p: trans(P, s, p)
        return S

    return (cria_modelo,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Exemplo e teste da urgência

    Geramos um traço com 8 transições. Verificamos depois que não existe nenhum estado em que seja
    possível mudar de modo e, ao mesmo tempo, deixar o tempo avançar.
    """)
    return


@app.cell
def _(NOMES, PARAMS):
    def mostra_estado(i, model, s):
        # vai buscar os valores que o solver escolheu e imprime-os numa linha
        modo = NOMES[int(model.get_py_value(s["m"]))]          # 0 -> "BASAL", 1 -> "BOLUS", ...
        G, I, t, r = [float(model.get_py_value(s[v])) for v in ["G", "I", "t", "r"]]
        prev = G - float(PARAMS["a"] / PARAMS["b"]) * I        # glicose prevista
        print(f"Estado {i}: {modo:6}  G = {G:.1f}  Gp = {prev:.1f}  I = {I:.1f}  t = {t:.0f}  r = {r:.2f}")

    def gera_traco(S, k):
        with Solver(name="z3") as s:
            estados = [S["declare"](i) for i in range(k + 1)]  # k passos precisam de k+1 estados
            s.add_assertion(S["init"](estados[0]))             # o primeiro é um estado inicial
            for i in range(k):                                 # cada um liga-se ao seguinte por trans
                s.add_assertion(S["trans"](estados[i], estados[i + 1]))
            if not s.solve():                                  # há valores que cumpram tudo isto?
                print("Não foi possível gerar um traço")
                return
            model = s.get_model()                              # os valores encontrados
            for i, estado in enumerate(estados):
                mostra_estado(i, model, estado)

    return (gera_traco,)


@app.cell
def _(PARAMS, cria_modelo, gera_traco):
    modelo = cria_modelo(PARAMS)
    gera_traco(modelo, 8)

    # urgência: existe um estado s em que se pode mudar de modo mas o tempo também pode avançar?
    _s, _p, _q = modelo["declare"](0), modelo["declare"](1), modelo["declare"](2)
    with Solver(name="z3") as _solver:
        _solver.add_assertion(And(modelo["untimed"](_s, _p), modelo["timed"](_s, _q)))
        print("tempo avança com uma guarda ativa?", _solver.solve())
    return (modelo,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Verificação limitada (BMC)

    Queremos verificar duas propriedades de segurança: $G \ge 70$ (não há hipoglicemia) e $m \ne$ ALARME (modo ALARME é inalcançável)

    Para $k = 0, 1, \dots, K$, o BMC pergunta ao solver se existe um traço com $k$ transições cujo último
    estado viola a propriedade. O primeiro $k$ com resposta `sat` dá o contra-exemplo mais curto. Usamos
    um solver incremental (`push`/`pop`), para não repetir as transições já acrescentadas.
    """)
    return


@app.cell
def _(ALARME):
    def sem_hipo(s):
        # propriedade 1: nunca há hipoglicemia
        return s["G"] >= Real(70)

    def sem_alarme(s):
        # propriedade 2: o modo ALARME nunca é alcançado
        return Not(Equals(s["m"], ALARME))

    return sem_alarme, sem_hipo


@app.cell
def _(NOMES):
    def bmc(S, prop, K):
        # devolve (k, traço) para o primeiro k <= K em que prop falha, ou None
        with Solver(name="z3") as s:
            estados = [S["declare"](0)]
            s.add_assertion(S["init"](estados[0]))               # começa num estado inicial
            for k in range(K + 1):
                s.push()                                         # guarda o solver como está
                s.add_assertion(Not(prop(estados[k])))           # o estado k viola a propriedade?
                if s.solve():
                    model = s.get_model()
                    return k, [valores(model, e) for e in estados]
                s.pop()                                          # não viola: tira essa condição
                estados.append(S["declare"](k + 1))              # e acrescenta mais uma transição
                s.add_assertion(S["trans"](estados[k], estados[k + 1]))
        return None

    def valores(model, s):
        # os valores de um estado, tirados do modelo do solver (exatos, como frações)
        v = {n: Fraction(str(model.get_py_value(s[n]))) for n in ["G", "I", "t", "r"]}
        v["m"] = int(model.get_py_value(s["m"]))
        return v

    def mostra_traco(S, traco):
        for i, v in enumerate(traco):
            prev = v["G"] - S["P"]["a"] / S["P"]["b"] * v["I"]   # glicose prevista
            print(f"Estado {i}: {NOMES[v['m']]:6}  G = {float(v['G']):.1f}  Gp = {float(prev):.1f}  "
                  f"I = {float(v['I']):.1f}  t = {float(v['t']):.0f}  r = {float(v['r']):.2f}")

    return bmc, mostra_traco, valores


@app.cell
def _(bmc, modelo, sem_alarme, sem_hipo):
    for _nome, _prop in [("G >= 70", sem_hipo), ("ALARME inalcançável", sem_alarme)]:
        _inicio = time.time()
        _res = bmc(modelo, _prop, 20)
        print(f"{_nome}: contra-exemplo até 20 transições = {_res}  ({time.time() - _inicio:.1f} s)")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O resultado é `None` nas duas propriedades: nenhum traço com até 20 transições tem hipoglicemia ou
    chega a ALARME. Isto não prova nada para traços mais longos; essa prova é feita na alínea 4.

    ### Validação dos traços

    A função `valida_traco` confirma que um traço começa num estado inicial, que cada passo satisfaz
    $\mathsf{T}$ e que nunca passa tempo com uma guarda ativa. É aplicada ao contra-exemplo da alínea 6.
    """)
    return


@app.function
def valida_traco(S, traco):
    # confirma, só com o solver, que o traço é do FOTS e que respeita a urgência
    estados = [S["declare"](i) for i in range(len(traco))]
    outro = S["declare"]("x")                                # um estado seguinte qualquer
    fixos = []                                               # cada variável com o valor do traço
    for e, v in zip(estados, traco):
        fixos.append(Equals(e["m"], Int(v["m"])))
        for n in ["G", "I", "t", "r"]:
            fixos.append(Equals(e[n], Real(v[n])))

    def possivel(f):
        # a fórmula f é verdadeira com os valores do traço?
        with Solver(name="z3") as s:
            s.add_assertion(And(And(fixos), f))
            return s.solve()

    if not possivel(S["init"](estados[0])):                  # começa num estado inicial?
        return False
    for i in range(len(traco) - 1):
        if not possivel(S["trans"](estados[i], estados[i + 1])):   # cada passo satisfaz trans?
            return False
        if possivel(S["timed"](estados[i], estados[i + 1])) and possivel(S["untimed"](estados[i], outro)):
            return False                                     # passou tempo com uma guarda ativa
    return True


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Custo do BMC

    Medimos o tempo para $K$ crescente, com a propriedade $G \ge 70$.
    """)
    return


@app.cell
def _(bmc, modelo, sem_hipo):
    for _K in [5, 10, 15, 20]:
        _inicio = time.time()
        bmc(modelo, sem_hipo, _K)
        print(f"K = {_K:2}: {time.time() - _inicio:.2f} s")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O tempo cresce muito mais depressa do que $K$: de $K = 10$ para $K = 20$ aumenta mais de 10 vezes. Por
    isso o BMC não serve para traços longos, e por maior que seja $K$ nunca prova a propriedade para
    qualquer número de passos. É o que motiva a prova indutiva da alínea 4.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. k-indução e invariante indutivo

    ### k-indução

    Para provar $\mathsf{P} \equiv G \ge 70$ por $k$-indução (ficha 8) verifica-se:

    - **caso base:** $\mathsf{P}$ vale nos $k$ primeiros estados de qualquer traço que começa em $\mathsf{I}$;
    - **passo indutivo:** se $\mathsf{P}$ vale em $k$ estados seguidos **quaisquer**, vale no seguinte.
    """)
    return


@app.cell
def _(bmc, valores):
    def k_inducao(S, prop, k):
        # devolve (caso base, passo indutivo, contra-exemplo ao passo)
        # ---- caso base: a propriedade vale nos k primeiros estados a partir de init ----
        if bmc(S, prop, k - 1) is not None:
            return False, None, None

        # ---- passo: k+1 estados QUAISQUER, prop vale nos k primeiros e falha no último ----
        with Solver(name="z3") as s:
            estados = [S["declare"](i) for i in range(k + 1)]
            for i in range(k):
                s.add_assertion(prop(estados[i]))                      # prop vale antes
                s.add_assertion(S["trans"](estados[i], estados[i + 1]))
            s.add_assertion(Not(prop(estados[k])))                     # e falha no fim
            if s.solve():
                model = s.get_model()
                return True, False, [valores(model, e) for e in estados]
        return True, True, None

    return (k_inducao,)


@app.cell
def _(k_inducao, modelo, mostra_traco, sem_hipo):
    for _k in [1, 2, 3, 4, 5]:
        _base, _passo, _ce = k_inducao(modelo, sem_hipo, _k)
        print(f"k = {_k}: caso base = {_base}, passo indutivo = {_passo}")
        if _k in [1, 5]:                     # mostra o contra-exemplo mais curto e o mais longo
            mostra_traco(modelo, _ce)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O caso base passa, mas o passo indutivo falha.

    O contra-exemplo começa num estado com $G \ge 70$ mas
    com $G_p < 70$: a insulina que já está no corpo ainda vai baixar a glicose. O passo indutivo pode
    partir de um estado qualquer (até com $t < 0$), e este **não é alcançável**, como se mostra a seguir.
    A falha não mostra que o sistema seja inseguro, só que $G \ge 70$ é fraca demais para ser provada por
    indução.

    Aumentar $k$ não resolve: em SUSP, com $r = 0$, $G$ aproxima-se de $G_p$ cada vez mais devagar. Se
    $G_p$ estiver muito pouco abaixo de $70$, $G$ demora tantos passos quantos quisermos a descer de $70$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Um invariante mais forte

    Num passo de tempo, a partir das equações de $G'$ e $I'$, obtém-se

    $$G_p' = G_p + \Delta\left(r - \tfrac{a}{b}\,u\right)$$

    O tempo só passa em BASAL e BOLUS se $G_p \ge L_s = 90$. No pior caso ($r = 0$), $G_p$ desce
    $4$ em BASAL e $12$ em BOLUS, e em SUSP nunca desce. Logo $G_p \ge 90 - 12 = 78$. O invariante é
    a conjunção de:

    1. $m \in \{$BASAL, BOLUS, SUSP$\}$: (não está em ALARME)
    2. $0 \le I \le u_B / b = 60$: (como $I' = 0{,}5\,I + 10\,u$, mesmo com $I = 60$ e $u = 3$ dá $60$)
    3. $78 \le G_p \le 200$, com $78 = L_s - \Delta\frac{a}{b}u_B$: o $78$ garante $G \ge 70$ e o $200$ é uma
       folga que garante que $G$ não chega a $300$)
    4. em SUSP, $G_p \le L_s + r_{max}\, t$: (entra-se com $G_p < 90$ e $t = 0$, e $G_p$ sobe no máximo $12$
       por passo. Sem esta condição, $G_p$ podia passar de $200$ em SUSP e a indução falhava.)

    Como $G = G_p + \frac{a}{b} I$, resulta $78 \le G \le 224$: não há hipoglicemia e nenhuma guarda de
    ALARME ($G < 50$ ou $G > 300$) fica ativa.
    """)
    return


@app.cell
def _(BASAL, BOLUS, SUSP, sem_alarme, sem_hipo):
    def invariante(S, s):
        P = S["P"]
        ab = P["a"] / P["b"]                                           # a/b = 0.4
        gp_min = P["Ls"] - P["Delta"] * ab * P["uB"]                   # 90 - 12 = 78
        return And(
            Or(Equals(s["m"], BASAL), Equals(s["m"], BOLUS), Equals(s["m"], SUSP)),
            s["I"] >= Real(0), s["I"] <= Real(P["uB"] / P["b"]),       # 0 <= I <= 60
            S["Gp"](s) >= Real(gp_min), S["Gp"](s) <= Real(200),       # 78 <= Gp <= 200
            # em SUSP, Gp começa abaixo de Ls e sobe no máximo rmax por minuto
            Implies(Equals(s["m"], SUSP),
                    S["Gp"](s) <= Real(P["Ls"]) + Real(P["rmax"]) * s["t"])
        )

    def e_invariante(S, inv):
        # verifica as condições; cada uma é válida se a negação for impossível
        s, p = S["declare"](0), S["declare"](1)
        def valida(f):
            with Solver(name="z3") as solver:
                solver.add_assertion(Not(f))
                return not solver.solve()
        return {
            "init -> inv":         valida(Implies(S["init"](s), inv(s))),
            "inv e trans -> inv'": valida(Implies(And(inv(s), S["trans"](s, p)), inv(p))),
            "inv -> G >= 70":      valida(Implies(inv(s), sem_hipo(s))),
            "inv -> sem ALARME":   valida(Implies(inv(s), sem_alarme(s))),
        }

    return e_invariante, invariante


@app.cell
def _(e_invariante, invariante, modelo):
    for _condicao, _valida in e_invariante(modelo, lambda s: invariante(modelo, s)).items():
        print(f"{_condicao:20} {_valida}")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Todas as condições são válidas. Logo, todos os estados alcançáveis satisfazem o invariante, e
    $G \ge 70$ e a inacessibilidade de ALARME ficam provadas para **qualquer número de passos**.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Tempo acima de 180 após uma refeição

    Partimos de BOLUS com $G = 210$, $I = 0$ e $t = 0$, com $r \le 0{,}5$.

    Procuramos o traço **mais longo**
    em que $G > 180$ em todos os estados: acrescentamos uma transição de cada vez até deixar de existir um
    traço. Só os passos temporizados contam para o tempo, com $\Delta = 10$ minutos cada.
    """)
    return


@app.cell
def _(BOLUS, valores):
    def pos_refeicao(s):
        # o doente está em BOLUS com G = 210, I = 0 e t = 0
        return And(Equals(s["m"], BOLUS), Equals(s["G"], Real(210)),
                   Equals(s["I"], Real(0)), Equals(s["t"], Real(0)))

    def traco_mais_longo(S, inicio, prop):
        # devolve o traço mais longo a partir de 'inicio' em que prop vale em TODOS os estados
        with Solver(name="z3") as s:
            estados = [S["declare"](0)]
            s.add_assertion(And(inicio(estados[0]), prop(estados[0])))
            melhor = None
            while s.solve():                                           # ainda existe um traço deste tamanho?
                model = s.get_model()
                melhor = [valores(model, e) for e in estados]          # guarda-o
                k = len(estados)
                estados.append(S["declare"](k))                        # e tenta com mais uma transição
                s.add_assertion(S["trans"](estados[k - 1], estados[k]))
                s.add_assertion(prop(estados[k]))
            return melhor

    def conta_timed(traco):
        # uma transição que não muda de modo é um passo de tempo (não há ALARME neste traço)
        return sum(1 for a, b in zip(traco, traco[1:]) if a["m"] == b["m"])

    return conta_timed, pos_refeicao, traco_mais_longo


@app.cell
def _(
    PARAMS,
    conta_timed,
    cria_modelo,
    mostra_traco,
    pos_refeicao,
    traco_mais_longo,
):
    modelo_ref = cria_modelo({**PARAMS, "rmax": Fraction("0.5")})      # depois da refeição, r <= 0.5
    _traco = traco_mais_longo(modelo_ref, pos_refeicao, lambda s: s["G"] > Real(180))
    _n = conta_timed(_traco)
    mostra_traco(modelo_ref, _traco)
    print("transições:", len(_traco) - 1, "| temporizadas:", _n, "| minutos:", _n * PARAMS["Delta"])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    No pior caso, $G > 180$ mantém-se durante **70 minutos**: o traço mais longo tem 11 transições, das quais
    7 são temporizadas. Ao fim de 80 minutos a glicose já não está acima de 180.

    O resultado é exato, e não limitado como no BMC: como não existe nenhum traço com 12 transições, também
    não existe nenhum mais longo. O controlador precisa de vários períodos de BOLUS, porque a insulina
    demora a acumular-se: no início $I = 0$ e a glicose ainda sobe.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 6. Limiar de suspensão $L_s = 72$

    Repetimos a verificação com um limiar mais baixo. Basta criar um novo modelo com outro $L_s$.
    """)
    return


@app.cell
def _(PARAMS, bmc, cria_modelo, mostra_traco, sem_alarme, sem_hipo):
    modelo72 = cria_modelo({**PARAMS, "Ls": Fraction("72")})

    _res = bmc(modelo72, sem_hipo, 20)
    if _res is None:
        print("nenhum contra-exemplo")
    else:
        _k, _traco = _res
        print("G >= 70 falha com", _k, "transições:")
        mostra_traco(modelo72, _traco)
        print(f"G no último estado: {float(_traco[-1]['G']):.4f}")
        print("traço válido?", valida_traco(modelo72, _traco))

    print("ALARME alcançável até 20 transições?", bmc(modelo72, sem_alarme, 20) is not None)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Interpretação.** Com um limiar mais baixo, a bomba deixa de infundir insulina mais tarde. Sem entrada
    de glicose, $G_p$ vai descendo em BASAL, e a bomba só suspende depois de $G_p$ passar abaixo de $72$.
    Entre duas leituras $G_p$ ainda desce, e quando a bomba suspende já está abaixo de $70$. A partir daí já
    é tarde: a insulina que está no corpo continua a atuar, $G$ aproxima-se de $G_p$ e desce abaixo de $70$.

    A propriedade $G \ge 70$ deixa, portanto, de ser válida. O ALARME continua a não ser alcançado até 20
    transições.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Condição de segurança

    O limiar tem de ter folga para o que $G_p$ pode descer entre duas leituras. No pior caso ($r = 0$ e a
    maior infusão $u_B$), num passo $G_p$ desce $\Delta\frac{a}{b}u_B$, e em SUSP não desce. Como
    $G \ge G_p$, garante-se $G \ge 70$ se

    $$L_s - \Delta\,\frac{a}{b}\,u_B \;\ge\; 70$$

    Com os nossos parâmetros a descida é no máximo $12$, logo $L_s \ge 82$: verifica-se para $L_s = 90$ e
    falha para $L_s = 72$.
    """)
    return


@app.cell
def _(PARAMS, cria_modelo, e_invariante, invariante):
    def condicao(P):
        # condição de segurança: Ls - Delta * (a/b) * uB >= 70
        return P["Ls"] - P["Delta"] * P["a"] / P["b"] * P["uB"] >= 70

    for _Ls in [72, 82, 90]:
        _P = {**PARAMS, "Ls": Fraction(_Ls)}
        _S = cria_modelo(_P)
        print(f"Ls = {_Ls}: condição = {condicao(_P)}, "
              f"invariante válido = {all(e_invariante(_S, lambda s: invariante(_S, s)).values())}")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Para $L_s = 72$ a condição falha e o invariante deixa de garantir $G \ge 70$. Para $L_s = 82$ e
    $L_s = 90$ a condição verifica-se e o invariante prova a segurança.

    O valor $82$ vem da condição deduzida acima: no pior caso, $G_p$ desce $12$ entre duas leituras, logo
    $L_s \ge 70 + 12 = 82$. É uma condição suficiente: foi obtida com a maior descida possível de $G_p$, por
    isso garante a segurança para qualquer $L_s \ge 82$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Diálogo com ferramentas LLM

    https://claude.ai/share/f466394a-37c7-4573-99e6-e81e8d517775
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Conclusão

    Com $L_s = 90$, a bomba nunca causa hipoglicemia ($G \ge 70$) nem chega a ALARME, para qualquer número de
    passos. O BMC só o mostra até 20 transições e a $k$-indução com $G \ge 70$ falha para qualquer $k$; a
    prova vem do invariante.

    O que decide a segurança é a glicose prevista $G_p$, e não a atual, porque a insulina atua com atraso. Com
    $L_s = 72$ a bomba suspende com $G$ ainda acima de $70$, mas já é tarde. A condição
    $L_s - \Delta\frac{a}{b}u_B \ge 70$, ou seja, $L_s \ge 82$, garante a segurança. Após uma refeição,
    $G > 180$ mantém-se no máximo 70 minutos.

    **Limites.** A prova é sobre o modelo e não sobre um doente real: os passos de Euler de 10 minutos são
    uma aproximação, o sensor é considerado perfeito e $a$ e $b$ são fixos, mas variam de pessoa para pessoa.

    **Testes automáticos.** A urgência é verificada na secção 2; o invariante para as duas propriedades, na
    secção 4; a validação do traço do BMC e a falha do invariante com $L_s = 72$, na secção 6.
    """)
    return


if __name__ == "__main__":
    app.run()
