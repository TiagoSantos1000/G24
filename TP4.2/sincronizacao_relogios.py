# /// script
# dependencies = ["marimo", "pysmt", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    from fractions import Fraction
    from pysmt.shortcuts import (
        And, Equals, Iff, Implies, Int, Ite, Not, Or, Real, Solver, Symbol, ToReal,
    )
    from pysmt.typing import INT, REAL


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 4, Exercício 2: sincronização de relógios numa rede de sensores

    ## O problema

    Um nó mestre envia a sua hora de $P$ em $P$ unidades de tempo e dois sensores acertam os relógios por ela. Entre mensagens, os relógios dos sensores **derivam**: cada um anda a uma taxa entre $1-\rho$ e $1+\rho$. O canal também não é perfeito:

    - a mensagem demora entre $d_{min}$ e $d_{max}$ a chegar, e o sensor não sabe quanto. Acerta o relógio para a hora da mensagem mais $d_{min}$, por isso pode ficar atrasado;
    - cada sensor pode perder a mensagem. Ao fim de $K$ perdas seguidas passa a DESSINC, até voltar a receber.

    A pergunta é: **enquanto os dois sensores estão em SINC, quanto podem diferir os seus relógios?**

    | $P$ | $\rho$ | $d_{min}$ | $d_{max}$ | $K$ |
    |---|---|---|---|---|
    | 10 | 0,01 | 0,1 | 0,5 | 3 |

    ## O que fizemos, em resumo

    | Alínea | Pergunta | Técnica | Resposta |
    |---|---|---|---|
    | 1 | Como descrever o sistema? | autómatos híbridos | Mestre, Canal e dois Sensores, compostos por três rótulos |
    | 2 | Como o passar para o solver? | FOTS em pySMT | uma relação local por componente e um rótulo por passo |
    | 3 | O desvio passa de 0,5? E de 1? | BMC | passa de 0,5 em 4 transições; não passa de 1 até 16 |
    | 4 | Qual é o maior desvio? | pesquisa binária e majorante à mão | 0,905, pelos dois caminhos |
    | 5 | Esse limite vale para sempre? | invariante indutivo | sim, para qualquer número de passos |
    | 6 | Um sensor em DESSINC recupera? | relógio auxiliar $w$ | sim, em no máximo $P + d_{max} = 10{,}5$; o limite $P$ não chega |
    | 7 | E se $P = 12$? | BMC e invariante | $\delta = 1$ é violado; só é seguro até $P = 11{,}9$ |

    ## Ferramentas e correspondência com o enunciado

    Usámos o pySMT com o Z3. Partimos do código das fichas 7, 8 e 12 e mudámos só o que este problema exigia. O enunciado sugere alguns nomes; os nossos são estes:

    | Enunciado | Neste notebook | Parte de |
    |---|---|---|
    | cópias $\mathsf{X}_0,\dots,\mathsf{X}_k$ | `declare(i)` | ficha 12 |
    | `mestre`, `canal`, `sensor(i)` | `mestre(par)`, `canal(par)`, `sensor(i, par)`; devolvem `(variáveis, rel)`, e é `rel(s, p)` que dá o dicionário rótulo → relação | ramos do `trans` da ficha 12 |
    | `compoe(componentes)` | igual | substitui o `trans3` da ficha 12 |
    | `cria_sistema(P)` | `cria_sistema(par)`; devolve `declare, init, trans` | ficha 12 |
    | `bmc(S, prop, K)` | igual | `bmc_always` das fichas 7 e 12 |
    | `maior_desvio(S, k)` | devolve `hi` (o $\delta$ pedido), `lo` e o pior traço | novo |
    | `e_invariante(S, inv, prop)` | igual | `induction_always` da ficha 8 |
    | recuperação com $w$ | `cria_recuperacao`, `recupera`, `invariante_rec` | ideia do exercício 4 da ficha 12 |

    ## Alínea 1: os autómatos híbridos

    Seguimos o exemplo do termostato e do contador. Cada caixa é um modo, com o seu fluxo e o seu invariante, e cada seta é um salto, com o rótulo, a guarda e o efeito.

    **A guarda e o invariante não fazem o mesmo.** A guarda *permite* o salto; o invariante *obriga* a que ele aconteça. No termostato, pode-se ligar abaixo de 19 graus, mas tem de se ligar até aos 18. Aqui acontece o mesmo no Canal: a mensagem pode chegar a partir de $d_{min}$ e tem de chegar até $d_{max}$.

    ### Mestre

    O $x$ conta o tempo desde o último envio. O invariante não o deixa passar de $P$ e a guarda não o deixa enviar antes, por isso o envio acontece exatamente de $P$ em $P$.
    """)
    return


@app.cell
def _():
    mo.mermaid(r"""
    flowchart LR
        i(( )) -->|"x = 0"| M["<b>MESTRE</b><br/>fluxo: ẋ = 1<br/>invariante: x ≤ P"]
        M -->|"<b>envia</b><br/>guarda: x = P<br/>efeito: x := 0"| M
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Canal

    Está LIVRE quando não há mensagem a caminho e em TRÂNSITO quando há. O $y$ conta o tempo desde o envio.

    **Porque é que o atraso está no Canal e não no Sensor.** Quem demora é a viagem. O sensor só vê a mensagem chegar e não sabe quanto tempo passou; se soubesse, acertava o relógio sem erro.
    """)
    return


@app.cell
def _():
    mo.mermaid(r"""
    flowchart LR
        i(( )) -->|"y = 0"| L["<b>LIVRE</b><br/>fluxo: ẏ = 1"]
        L -->|"<b>envia</b><br/>efeito: y := 0"| T["<b>TRÂNSITO</b><br/>fluxo: ẏ = 1<br/>invariante: y ≤ d_max"]
        T -->|"<b>entrega</b><br/>guarda: y ≥ d_min"| L
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Sensor $i$

    O $c$ é o relógio do sensor e o $f$ conta as perdas seguidas. Em cada `entrega`, o sensor ou recebe ou perde.

    - **Se recebe**, deita fora a hora que tinha e fica com a da mensagem mais $d_{min}$. Como o valor antigo não conta, uma única mensagem basta para corrigir qualquer desvio acumulado.
    - **Se perde**, fica com o relógio que tinha e o $f$ aumenta. Quando chega a $K$, passa a DESSINC.

    O relógio também deriva em DESSINC, por isso o fluxo é igual nos dois modos.
    """)
    return


@app.cell
def _():
    mo.mermaid(r"""
    flowchart LR
        i(( )) -->|"c = 0, f = 0"| S["<b>SINC</b><br/>fluxo: 1−ρ ≤ ċ ≤ 1+ρ<br/>invariante: f < K"]
        S --- R1["<b>entrega</b> (recebe)<br/>c := carimbo + d_min<br/>f := 0"] --> S
        S --- P1["<b>entrega</b> (perde)<br/>guarda: f + 1 < K<br/>f := f + 1"] --> S
        S --- P2["<b>entrega</b> (perde)<br/>guarda: f + 1 = K<br/>f := K"] --> D["<b>DESSINC</b><br/>fluxo: 1−ρ ≤ ċ ≤ 1+ρ<br/>invariante: f = K"]
        D --- R2["<b>entrega</b> (recebe)<br/>c := carimbo + d_min<br/>f := 0"] --> S
        D --- P3["<b>entrega</b> (perde)<br/>f := K"] --> D
        classDef salto fill:none,stroke:none
        class R1,P1,P2,R2,P3 salto
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Quem partilha cada rótulo

    As linhas cheias são os rótulos discretos e as tracejadas são a passagem do tempo, comum a todos.
    """)
    return


@app.cell
def _():
    mo.mermaid(r"""
    flowchart LR
        M["Mestre<br/>x"]
        C["Canal<br/>modo, y"]
        S1["Sensor 1<br/>modo, c1, f1"]
        S2["Sensor 2<br/>modo, c2, f2"]
        envia(["envia"])
        entrega(["entrega"])
        tempo(["tempo(τ), τ > 0"])
        M --- envia
        envia --- C
        C --- entrega
        entrega --- S1
        entrega --- S2
        M -.- tempo
        C -.- tempo
        tempo -.- S1
        tempo -.- S2
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Composição por rótulos

    O sistema é Mestre ∥ Canal ∥ Sensor₁ ∥ Sensor₂. Em cada passo ocorre um único rótulo: os componentes que o têm no alfabeto transitam em simultâneo e os restantes ficam iguais.

    | rótulo | Mestre | Canal | Sensor₁ | Sensor₂ |
    |---|---|---|---|---|
    | `envia` | salta | salta | igual | igual |
    | `entrega` | igual | salta | salta | salta |
    | `tempo(τ)`, τ > 0 | avança τ | avança τ | avança τ | avança τ |

    Em fórmula, sendo $\mathcal{A}(A)$ o alfabeto do componente $A$:

    $$
    \mathsf{T}\;\equiv\;\bigvee_{r}\Big(\mathit{rot}=r\;\wedge\bigwedge_{A\,:\,r\in\mathcal{A}(A)}\mathsf{T}_A^{r}\;\wedge\bigwedge_{A\,:\,r\notin\mathcal{A}(A)}\mathsf{X}_A'=\mathsf{X}_A\Big)
    $$

    **Porque é que receber e perder não são rótulos.** Um rótulo obriga todos os participantes a fazer o mesmo, e assim os dois sensores recebiam ou perdiam sempre juntos. Decidimos que a escolha é local a cada sensor, dentro da `entrega`, o que dá as 4 combinações possíveis.

    ### O que o enunciado não diz e nós decidimos

    - **O $y$ em LIVRE.** Continua a contar, com $\dot y = 1$. Como o $x$ e o $y$ começam em 0 e voltam a 0 no mesmo `envia`, temos sempre $x = y$, o que simplifica o invariante da alínea 5.
    - **O $f_i$ em DESSINC.** Fica parado em $K$ quando se continua a perder. Assim o contador é limitado e estar em DESSINC é o mesmo que ter $f_i = K$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2: codificação como FOTS

    ### As variáveis do estado

    | variável | tipo | significado |
    |---|---|---|
    | `rot`, `tau` | INT, REAL | rótulo e duração do passo que sai deste estado |
    | `x` | REAL | relógio do Mestre |
    | `mc`, `y` | INT, REAL | modo do Canal e tempo desde o último `envia` |
    | `mi`, `ei`, `fi` | INT, REAL, INT | modo, desvio e perdas seguidas do Sensor $i$ |

    **Porque é que usamos o desvio e não o relógio.** O relógio $c_i$ e o tempo real $T$ crescem para sempre, o que impede as provas por indução. Usamos $e_i = c_i - T$, que é positivo quando o sensor está adiantado e negativo quando está atrasado. As duas operações ficam simples:

    - ao passar o tempo, $e_i - \rho\tau \le e_i' \le e_i + \rho\tau$. É linear, porque $\rho$ é uma constante;
    - ao receber, o carimbo é a hora do envio, $T - y$, logo $c_i = T - y + d_{min}$ e o desvio fica $d_{min} - y$.

    **O que mudou em relação à ficha 12.** Lá, o termostato e o contador juntavam-se com `And(trans, trans2)`, que não garante que os dois fazem o mesmo evento nem que passam o mesmo tempo. Aqui, o `rot` resolve a primeira parte e o `tau`, único para todos, resolve a segunda.

    **Constantes exatas.** Escrevemos os parâmetros com `Fraction("0.01")`, que é exatamente $1/100$. Na alínea 7 a violação acontece por uma margem de 0,005, por isso não queremos erros de arredondamento.
    """)
    return


@app.cell
def _():
    # parâmetros do enunciado, como racionais exatos
    PARAM = {
        'P': Fraction(10),
        'rho': Fraction("0.01"),
        'dmin': Fraction("0.1"),
        'dmax': Fraction("0.5"),
        'K': 3,
    }

    # rótulos e modos representados por inteiros, como INIT/OFF/ON na ficha 12
    ROTULOS = {'envia': Int(0), 'entrega': Int(1), 'tempo': Int(2)}
    LIVRE, TRANSITO = Int(0), Int(1)
    SINC, DESSINC = Int(0), Int(1)
    return DESSINC, LIVRE, PARAM, ROTULOS, SINC, TRANSITO


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### `declare` e `init`

    São os da ficha 12, com mais variáveis. No `init` tudo começa a 0, com o Canal LIVRE e os sensores em SINC. O `rot` e o `tau` ficam livres, porque fixá-los era escolher o primeiro passo.
    """)
    return


@app.function
def declare(i):
    s = {}
    s['rot'] = Symbol('rot' + str(i), INT)
    s['tau'] = Symbol('tau' + str(i), REAL)
    s['x'] = Symbol('x' + str(i), REAL)
    s['mc'] = Symbol('mc' + str(i), INT)
    s['y'] = Symbol('y' + str(i), REAL)
    for j in ['1', '2']:
        s['m' + j] = Symbol('m' + j + '_' + str(i), INT)
        s['e' + j] = Symbol('e' + j + '_' + str(i), REAL)
        s['f' + j] = Symbol('f' + j + '_' + str(i), INT)
    return s


@app.cell
def _(LIVRE, SINC):
    def init(s):
        return And(
            Equals(s['x'], Real(0)),
            Equals(s['mc'], LIVRE),
            Equals(s['y'], Real(0)),
            Equals(s['m1'], SINC), Equals(s['e1'], Real(0)), Equals(s['f1'], Int(0)),
            Equals(s['m2'], SINC), Equals(s['e2'], Real(0)), Equals(s['f2'], Int(0)),
        )

    return (init,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Os componentes

    Cada seta do desenho passa a um `And` com a guarda (sobre `s`, o estado antes), o efeito (sobre `p`, o estado depois) e o que não muda. Em vez de um `Or` com tudo, separamos os casos por rótulo, num dicionário.

    **Porque é que se escreve também o que não muda.** Se uma variável não aparecer, fica livre e o solver dá-lhe o valor que quiser.

    No sensor, a `entrega` é um `Or` de quatro casos: `recebe`, `perde_sinc` (ainda não chegou a $K$), `perde_ultima` (chegou a $K$) e `perde_dessinc` (já lá estava). É este `Or` que deixa o solver escolher quem recebe.
    """)
    return


@app.function
def mestre(par):
    P = Real(par['P'])

    def rel(s, p):
        return {
            'envia': And(Equals(s['x'], P), Equals(p['x'], Real(0))),
            'tempo': And(Equals(p['x'], s['x'] + s['tau']), p['x'] <= P),
        }

    return ['x'], rel


@app.cell
def _(LIVRE, TRANSITO):
    def canal(par):
        dmin, dmax = Real(par['dmin']), Real(par['dmax'])

        def rel(s, p):
            return {
                'envia': And(
                    Equals(s['mc'], LIVRE), Equals(p['mc'], TRANSITO),
                    Equals(p['y'], Real(0)),
                ),
                'entrega': And(
                    Equals(s['mc'], TRANSITO), Equals(p['mc'], LIVRE),
                    s['y'] >= dmin,
                    Equals(p['y'], s['y']),
                ),
                'tempo': And(
                    Equals(p['mc'], s['mc']),
                    Equals(p['y'], s['y'] + s['tau']),
                    Implies(Equals(s['mc'], TRANSITO), p['y'] <= dmax),
                ),
            }

        return ['mc', 'y'], rel

    return (canal,)


@app.cell
def _(DESSINC, SINC):
    def sensor(i, par):
        m, e, f = 'm' + str(i), 'e' + str(i), 'f' + str(i)
        rho, dmin, K = Real(par['rho']), Real(par['dmin']), Int(par['K'])

        def rel(s, p):
            recebe = And(
                Equals(p[m], SINC),
                Equals(p[e], dmin - s['y']),
                Equals(p[f], Int(0)),
            )
            perde_sinc = And(
                Equals(s[m], SINC), s[f] + Int(1) < K,
                Equals(p[m], SINC), Equals(p[f], s[f] + Int(1)), Equals(p[e], s[e]),
            )
            perde_ultima = And(
                Equals(s[m], SINC), Equals(s[f] + Int(1), K),
                Equals(p[m], DESSINC), Equals(p[f], K), Equals(p[e], s[e]),
            )
            perde_dessinc = And(
                Equals(s[m], DESSINC),
                Equals(p[m], DESSINC), Equals(p[f], s[f]), Equals(p[e], s[e]),
            )
            return {
                'entrega': Or(recebe, perde_sinc, perde_ultima, perde_dessinc),
                'tempo': And(
                    Equals(p[m], s[m]), Equals(p[f], s[f]),
                    p[e] >= s[e] - rho * s['tau'],
                    p[e] <= s[e] + rho * s['tau'],
                ),
            }

        return [m, e, f], rel

    return (sensor,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### `compoe` e `cria_sistema`

    O `compoe` é a fórmula da alínea 1 em código. Para cada rótulo, vai a cada componente: se o rótulo está no dicionário, junta a relação local; se não está, junta a igualdade das suas variáveis. O alfabeto são as chaves do dicionário, por isso não precisa de lista própria.

    O `cria_sistema` devolve `declare, init, trans`, a mesma forma que as funções das fichas já recebiam. É por isso que o BMC e a indução servem quase sem mudanças.
    """)
    return


@app.cell
def _(ROTULOS):
    def compoe(componentes):
        def trans(s, p):
            casos = []
            for r in ROTULOS:
                partes = [Equals(s['rot'], ROTULOS[r])]
                # só o tempo tem duração
                partes.append(s['tau'] > Real(0) if r == 'tempo' else Equals(s['tau'], Real(0)))
                for variaveis, rel in componentes:
                    locais = rel(s, p)
                    if r in locais:         # tem o rótulo no alfabeto: transita
                        partes.append(locais[r])
                    else:                   # não tem: preserva as suas variáveis
                        partes.extend([Equals(p[v], s[v]) for v in variaveis])
                casos.append(And(partes))
            return Or(casos)

        return trans

    return (compoe,)


@app.cell
def _(canal, compoe, init, sensor):
    def cria_sistema(par):
        componentes = [mestre(par), canal(par), sensor(1, par), sensor(2, par)]
        return declare, init, compoe(componentes)

    return (cria_sistema,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Gerar um traço

    O `gera_traco` é o da ficha 12, com um objetivo opcional para o último estado. Pedimos uma execução em que o sensor 1 acaba em DESSINC e o sensor 2 em SINC.

    **Como ler o traço.** `T` é o tempo real, `c` o relógio do sensor e `e` o desvio; `T` e `c` só são calculados para imprimir. O `e` muda aos poucos nos passos `tempo` e dá um salto quando o sensor recebe. Perder não muda o `e`, só o `f`.
    """)
    return


@app.cell
def _(ROTULOS):
    def valores(model, estados):
        # valores exatos (Fraction) de todas as variáveis em cada estado
        return [{n: model.get_py_value(s[n]) for n in s} for s in estados]

    def mostra_traco(traco):
        nomes = {ROTULOS[r].constant_value(): r for r in ROTULOS}
        T = Fraction(0)
        for i, v in enumerate(traco):
            print(f"Estado {i}: T={float(T):.3f} x={float(v['x']):.3f} "
                  f"canal={['LIVRE', 'TRANSITO'][v['mc']]} y={float(v['y']):.3f} | "
                  + " | ".join(f"S{j}: {['SINC', 'DESSINC'][v['m' + j]]} "
                               f"c={float(T + v['e' + j]):.3f} e={float(v['e' + j]):.3f} f={v['f' + j]}" for j in ['1', '2'])
                  + (f" | w={float(v['w']):.3f}" if v.get('sp') == 1 else ""))
            if i + 1 < len(traco):
                r = nomes[v['rot']]
                extra = ''
                if r == 'tempo':
                    extra = f"({float(v['tau']):.3f})"
                elif r == 'entrega':        # quem recebe fica com f = 0
                    extra = ' [' + ', '.join(
                        f"S{j} " + ('recebe' if traco[i + 1]['f' + j] == 0 else 'perde')
                        for j in ['1', '2']) + ']'
                print(f"   --{r}{extra}-->")
                T += v['tau']

    def gera_traco(declare, init, trans, k, objetivo=None):
        with Solver(name="z3") as solver:
            estados = [declare(i) for i in range(k + 1)]
            solver.add_assertion(init(estados[0]))
            for i in range(k):
                solver.add_assertion(trans(estados[i], estados[i + 1]))
            if objetivo is not None:        # condição pedida para o último estado
                solver.add_assertion(objetivo(estados[k]))
            if not solver.solve():
                print("Não existe traço")
                return None
            traco = valores(solver.get_model(), estados)
            mostra_traco(traco)
            return traco

    return gera_traco, mostra_traco, valores


@app.cell
def _(DESSINC, PARAM, SINC, cria_sistema, gera_traco):
    # sensor 1 perde 3 mensagens seguidas e o sensor 2 continua sincronizado
    _t = gera_traco(*cria_sistema(PARAM), 12,
                    lambda s: And(Equals(s['m1'], DESSINC), Equals(s['m2'], SINC)))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Verificar a composição

    O enunciado pede para confirmar que só mudam os componentes que têm o rótulo. Em vez de olhar para um traço, perguntamos ao solver se existe **algum** passo em que mude uma variável que não devia. Se não existir, fica provado para todos os passos.

    **Porque é que testamos primeiro se o rótulo é possível.** Se um erro tornasse a `entrega` impossível, a resposta "o `x` não muda" era verdadeira na mesma, mas não provava nada.
    """)
    return


@app.cell
def _(PARAM, ROTULOS, cria_sistema):
    def verifica_composicao(par):
        # variáveis dos componentes que não têm o rótulo no alfabeto
        fora = {
            'envia': ['m1', 'e1', 'f1', 'm2', 'e2', 'f2'],   # sensores
            'entrega': ['x'],                                # Mestre
            'tempo': [],                                     # participam todos
        }
        _declare, _, _trans = cria_sistema(par)
        s, p = _declare(0), _declare(1)
        ok = True
        for r in fora:
            with Solver(name="z3") as solver:
                solver.add_assertion(And(_trans(s, p), Equals(s['rot'], ROTULOS[r])))
                # 1. o rótulo tem de ser possível, senão o teste 2 não provava nada
                possivel = solver.solve()
                print(f"{r}: {'possível' if possivel else 'IMPOSSÍVEL (erro)'}")
                ok = ok and possivel
                # 2. quem não tem o rótulo não muda de estado
                for v in fora[r]:
                    solver.push()
                    solver.add_assertion(Not(Equals(p[v], s[v])))
                    muda = solver.solve()
                    solver.pop()
                    print(f"   {v} {'MUDA (erro)' if muda else 'não muda'}")
                    ok = ok and not muda
        return ok

    verifica_composicao(PARAM)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3: BMC de $\varphi_\delta$

    $$\varphi_\delta \;\equiv\; (\text{Sensor}_1 \text{ e Sensor}_2 \text{ em SINC}) \rightarrow |e_1 - e_2| \le \delta$$

    O enunciado escreve a propriedade com os relógios, mas o tempo real cancela-se: $c_1 - c_2 = e_1 - e_2$. O módulo escreve-se com duas desigualdades.

    **Como está no código.** O `bmc` é o `bmc_always` das fichas, com duas diferenças: começa em $k = 0$ transições e devolve o traço em vez de só o imprimir.

    **Porque é que basta testar o último estado.** Se a violação fosse num estado $j$ antes do fim, o traço até $j$ já a mostrava, e tinha sido encontrada na volta $j$. Por isso o primeiro $k$ encontrado é também o mais pequeno.

    O `verifica_traco` confirma o resultado sem o solver: substitui os valores exatos do traço em `init` e em cada `trans` e vê se dá tudo verdadeiro.
    """)
    return


@app.cell
def _(SINC):
    def phi(delta):
        # os dois em SINC -> |e1 - e2| <= delta   (c1 - c2 = e1 - e2)
        d = Real(delta)
        return lambda s: Implies(
            And(Equals(s['m1'], SINC), Equals(s['m2'], SINC)),
            And(s['e1'] - s['e2'] <= d, s['e2'] - s['e1'] <= d),
        )

    return (phi,)


@app.cell
def _(valores):
    def bmc(S, prop, K):
        declare, init, trans = S
        for k in range(K + 1):
            with Solver(name="z3") as solver:
                estados = [declare(i) for i in range(k + 1)]
                solver.add_assertion(init(estados[0]))
                for i in range(k):
                    solver.add_assertion(trans(estados[i], estados[i + 1]))
                # os estados anteriores já foram testados com k menor
                solver.add_assertion(Not(prop(estados[k])))
                if solver.solve():
                    return k, valores(solver.get_model(), estados)
        return None

    return (bmc,)


@app.cell
def _(ROTULOS):
    def verifica_traco(S, traco, prop):
        declare, init, trans = S
        estados = [declare(i) for i in range(len(traco))]
        valor = {}                          # variável -> valor exato no traço
        for s, v in zip(estados, traco):
            for n in s:
                valor[s[n]] = Real(v[n]) if s[n].symbol_type().is_real_type() else Int(v[n])

        def verdade(formula):
            return formula.substitute(valor).simplify().is_true()

        fora = {'envia': ['m1', 'e1', 'f1', 'm2', 'e2', 'f2'], 'entrega': ['x'], 'tempo': []}
        nomes = {ROTULOS[r].constant_value(): r for r in ROTULOS}
        passos = range(len(traco) - 1)
        return (
            verdade(init(estados[0]))
            and all(verdade(trans(estados[i], estados[i + 1])) for i in passos)
            and all(traco[i][n] == traco[i + 1][n] for i in passos for n in fora[nomes[traco[i]['rot']]])
            and verdade(Not(prop(estados[-1])))
        )

    return (verifica_traco,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultados

    | $\delta$ | Resultado até 16 transições |
    |---|---|
    | 0,5 | violação em $k = 4$ |
    | 1 | sem violação |

    **O contraexemplo de $\delta = 0{,}5$.** Os passos são `tempo`, `envia`, `tempo`, `entrega`. A mensagem demora quase $d_{max}$ e só um dos sensores a recebe:

    - o que **recebe** supõe que ela demorou $d_{min} = 0{,}1$ e fica com um desvio próximo de $-0{,}4$;
    - o que **perde** fica com a deriva que tinha, no máximo $\rho \times 10{,}5 = 0{,}105$.

    A diferença pode chegar a 0,505. O curioso é que foi o acerto que afastou os relógios: antes da entrega estavam mais perto. A causa principal é o atraso desconhecido, não a deriva.

    **O contraexemplo é real.** Na ficha 12 apareciam falsos contraexemplos, porque o fluxo do termostato era aproximado. Aqui as desigualdades da deriva são exatas, por isso este traço pode mesmo acontecer.

    **O que se conclui de $\delta = 1$.** Nenhuma execução com até 16 transições, ou seja, até à quarta entrega, passa de 1. Mas podia haver uma violação mais tarde. A prova sem limite fica para a alínea 5.
    """)
    return


@app.cell
def _(PARAM, bmc, cria_sistema, mostra_traco, phi, verifica_traco):
    _S = cria_sistema(PARAM)
    for _delta in [Fraction("0.5"), Fraction(1)]:
        _res = bmc(_S, phi(_delta), 16)
        if _res is None:
            print(f"delta = {float(_delta)}: sem violação até 16 transições")
        else:
            _k, _traco = _res
            print(f"delta = {float(_delta)}: violação em k = {_k}")
            mostra_traco(_traco)
            print("|e1 - e2| =", float(abs(_traco[-1]['e1'] - _traco[-1]['e2'])))
            print("traço válido:", verifica_traco(_S, _traco, phi(_delta)))
        print()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Dois testes às nossas ferramentas

    1. Estragámos um traço de propósito, para confirmar que o `verifica_traco` o rejeita.
    2. Confirmámos que existem traços com 16 transições. Se o sistema bloqueasse antes, o "sem violação" de $\delta = 1$ não queria dizer nada.
    """)
    return


@app.cell
def _(PARAM, bmc, cria_sistema, phi, verifica_traco):
    _S = cria_sistema(PARAM)
    _phi = phi(Fraction("0.5"))
    _k, _traco = bmc(_S, _phi, 4)

    # 1. o verificador tem de rejeitar um traço estragado de propósito
    _estragado = [dict(v) for v in _traco]
    _estragado[3]['x'] += 1
    print("traço do BMC aceite:", verifica_traco(_S, _traco, _phi))
    print("traço estragado aceite:", verifica_traco(_S, _estragado, _phi))

    # 2. há traços com 16 transições, por isso o None de delta = 1 não é por bloqueio
    _declare, _init, _trans = _S
    _estados = [_declare(i) for i in range(17)]
    with Solver(name="z3") as _solver:
        _solver.add_assertion(_init(_estados[0]))
        for _i in range(16):
            _solver.add_assertion(_trans(_estados[_i], _estados[_i + 1]))
        print("há traços com 16 transições:", _solver.solve())
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4: o maior desvio

    ### O majorante, à mão

    Queremos um sensor o mais adiantado possível e o outro o mais atrasado possível, com os dois ainda em SINC.

    **Quanto tempo pode um sensor estar sem receber?** À $K$-ésima perda passa a DESSINC. A terceira mensagem sai aos 30 e demora no máximo 0,5, por isso são no máximo $KP + d_{max} = 30{,}5$.

    **O pior caso, passo a passo:**

    | | Sensor adiantado | Sensor atrasado |
    |---|---|---|
    | 1.ª mensagem, com atraso 0,5 | perde | recebe e fica em $-0{,}4$ |
    | 2.ª mensagem | perde | perde |
    | antes da 3.ª entrega | $+0{,}01 \times 30{,}5 = +0{,}305$ | $-0{,}4 - 0{,}01 \times 20 = -0{,}6$ |

    A diferença é $0{,}305 + 0{,}6 = 0{,}905$. Com os parâmetros em vez dos números:

    $$
    \underbrace{(d_{max}-d_{min})}_{0{,}4}
    +\underbrace{\rho\,(KP+d_{max})}_{0{,}305}
    +\underbrace{\rho\,(K-1)P}_{0{,}2} = 0{,}905
    $$

    **Porque é que os dois não podem estar no pior caso ao mesmo tempo.** Se ambos estivessem há 30,5 sem receber, a última mensagem que receberam era a mesma. Tinham sido acertados com o mesmo erro e só a deriva os separava: $2\rho\,(KP+d_{max}) = 0{,}61$. Para um deles ter o erro do acerto e o outro não, tem de ter recebido mais tarde, e então teve pelo menos um período a menos para derivar. O majorante é o maior dos dois casos.

    Calculámos também um majorante mais simples, que ignora isto e dá 1,01. Está certo, mas passa de 1, por isso não servia para provar $\varphi_1$.
    """)
    return


@app.function
def majorantes(par):
    P, rho, dmin, dmax, K = (par[n] for n in ['P', 'rho', 'dmin', 'dmax', 'K'])
    # simples: os dois no pior caso ao mesmo tempo
    simples = (dmax - dmin) + 2 * rho * (K * P + dmax)
    # os dois receberam a mesma mensagem: só a deriva os separa
    mesma = 2 * rho * (K * P + dmax)
    # um deles recebeu pelo menos uma mensagem mais tarde do que o outro
    diferentes = (dmax - dmin) + rho * (K * P + dmax) + rho * (K - 1) * P
    return simples, max(mesma, diferentes)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### A pesquisa binária

    O `bmc` não diz qual é o máximo, só responde se um certo $\delta$ é ultrapassado. Por isso vamos apertando um intervalo:

    - `lo` é um desvio que acontece mesmo, porque temos um traço que o mostra;
    - `hi` é um valor que nenhum traço até $k$ transições ultrapassa.

    Em cada volta testamos o meio. Se há violação, sobe o `lo`; se não há, desce o `hi`. A diferença entre os dois é só a nossa incerteza sobre o máximo, e paramos quando é menor do que 0,001.

    **Aproveitar o traço.** Quando há violação, em vez de `lo = meio` usamos o desvio do traço encontrado, que é maior. Assim o `lo` é sempre um desvio atingido.

    **Porque é que usámos $k = 12$.** O pior caso é antes da terceira entrega, na transição 11.
    """)
    return


@app.cell
def _(bmc, phi):
    def maior_desvio(S, k, precisao=Fraction(1, 1000), hi=Fraction(2)):
        # lo: desvio que se atinge mesmo (tem traço); hi: delta sem violação até k
        lo, traco = Fraction(0), None
        assert bmc(S, phi(hi), k) is None, "hi inicial demasiado pequeno"
        while hi - lo > precisao:
            meio = (lo + hi) / 2
            res = bmc(S, phi(meio), k)
            if res is None:
                hi = meio
            else:
                traco = res[1]
                lo = abs(traco[-1]['e1'] - traco[-1]['e2'])     # desvio atingido, > meio
        return hi, lo, traco

    return (maior_desvio,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Comparação

    O 0,905 calculado à mão fica entre o `lo` e o `hi`: os dois caminhos dão o mesmo, a menos da precisão. O teste que interessa é `lo <= majorante`, porque o `lo` é um desvio real. O `hi` pode ficar um pouco acima só por causa da precisão.

    **O papel do $K$.** O pior momento é imediatamente antes da terceira entrega. Nela, o sensor que nunca recebeu ou recebe e se acerta, ou perde e passa a DESSINC, onde a propriedade já não se aplica. Sem o DESSINC, o desvio crescia sem limite.

    Falta uma coisa: o solver só viu até 12 transições e o majorante foi deduzido por nós. A alínea 5 confirma-o para sempre.
    """)
    return


@app.cell
def _(PARAM, cria_sistema, maior_desvio, mostra_traco, phi, verifica_traco):
    _S = cria_sistema(PARAM)
    _hi, _lo, _traco = maior_desvio(_S, 12)
    _simples, _apertado = majorantes(PARAM)

    print(f"menor delta sem violação até 12 transições: {float(_hi):.5f}")
    print(f"maior desvio atingido por um traço:         {float(_lo):.5f}")
    print(f"majorante simples:  {float(_simples):.5f}")
    print(f"majorante apertado: {float(_apertado):.5f}")
    print("desvio atingido <= majorante apertado <= majorante simples:", _lo <= _apertado <= _simples)
    print("majorante e pesquisa concordam:", abs(_hi - _apertado) <= Fraction(1, 1000))
    print("traço válido:", verifica_traco(_S, _traco, phi(_lo - Fraction(1, 10**6))))
    print()
    mostra_traco(_traco)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5: a prova para qualquer número de passos

    Para uma propriedade valer em todas as execuções procuramos um invariante, como na ficha 8. O `e_invariante` é o `induction_always`, com uma terceira pergunta:

    | Condição | O que diz | O que se pergunta ao solver |
    |---|---|---|
    | início | $\mathsf{I} \to \mathsf{inv}$ | há um estado inicial fora do invariante? |
    | passo | $\mathsf{inv} \land \mathsf{T} \to \mathsf{inv}'$ | há um passo que sai do invariante? |
    | utilidade | $\mathsf{inv} \to \mathsf{prop}$ | há um estado do invariante que viola a propriedade? |

    A resposta certa às três é "não".
    """)
    return


@app.function
def e_invariante(S, inv, prop):
    declare, init, trans = S
    s, p = declare(0), declare(1)
    # cada condição A -> B é válida sse A e não B for insatisfazível
    condicoes = [
        ("início: I -> inv", And(init(s), Not(inv(s)))),
        ("passo: inv e T -> inv'", And(inv(s), trans(s, p), Not(inv(p)))),
        ("utilidade: inv -> prop", And(inv(s), Not(prop(s)))),
    ]
    ok = True
    for nome, negacao in condicoes:
        with Solver(name="z3") as solver:
            solver.add_assertion(negacao)
            falha = solver.solve()
        print(f"   {nome}: {'FALHA' if falha else 'válida'}")
        ok = ok and not falha
    return ok


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Como chegámos ao invariante

    Começámos com a propriedade e fomos acrescentando o que faltava.

    **1. Só $\varphi$: falha no passo.** O solver parte de estados que nunca acontecem. Por exemplo, dois sensores sem perdas com desvios 1,405 e 0,5: a diferença é 0,905 e $\varphi$ aceita, mas se o segundo recebe com atraso 0,1 fica em 0, e a diferença passa a 1,405. É o mesmo problema do $x \ge 0$ da ficha 8. Falta limitar o desvio de cada sensor.

    **2. Com o limite de cada sensor: o passo já é válido, mas a utilidade falha.** O desvio possível depende de há quanto tempo o sensor não recebe. Como o solver não se lembra do passado, escrevemos esse tempo com as variáveis do estado. Chamamos $h_i$ ao tempo desde o envio da última mensagem que o sensor $i$ recebeu:

    $$
    h_i = \begin{cases} f_i\,P + x & \text{em LIVRE}\\ (f_i+1)\,P + x & \text{em TRÂNSITO}\end{cases}
    $$

    Cada perda conta um período, e em TRÂNSITO há mais um, o da mensagem que ainda vem a caminho. Em SINC, o desvio fica entre

    $$
    -(d_{max}-d_{min}) - \rho\,(h_i - d_{max}) \;\le\; e_i \;\le\; \rho\,h_i
    $$

    O limite de cima é partir de 0 e adiantar-se sempre. O de baixo é receber com atraso máximo e atrasar-se sempre; desconta-se $d_{max}$ porque esse tempo já tinha passado quando a mensagem chegou.

    Isto ainda aceita dois sensores com as mesmas perdas em que um está no limite de cima e o outro no de baixo. É impossível, porque foram acertados pela mesma mensagem.

    **3. Com a relação entre os dois: passa tudo.** Se ambos estão em SINC com $f_1 = f_2$, só a deriva os separa: $|e_1 - e_2| \le 2\rho\,h_1$.

    ### Porque é que nenhum passo estraga o invariante

    Partindo de um estado que o cumpre e da guarda de cada rótulo:

    | rótulo | o que acontece ao $h_i$ | o que acontece ao $e_i$ |
    |---|---|---|
    | `tempo(τ)` | aumenta $\tau$ | muda no máximo $\rho\tau$, que é o que o limite alarga |
    | `envia` | fica igual: o $x$ perde $P$, mas passa a haver mensagem a caminho | fica igual |
    | `entrega`, perde | fica igual: há mais uma perda, mas menos uma mensagem a caminho | fica igual |
    | `entrega`, recebe | passa a ser só $x = y$ | passa a $d_{min} - y$, entre $-0{,}4$ e $0$ |

    Se o sensor passa a DESSINC, os limites deixam de se aplicar.
    """)
    return


@app.cell
def _(LIVRE, SINC, TRANSITO):
    def invariante(par):
        P, rho, dmax = Real(par['P']), Real(par['rho']), Real(par['dmax'])
        erro = Real(par['dmax'] - par['dmin'])      # pior erro de um acerto
        K = Int(par['K'])

        def inv(s):
            # 1. relógio e canal
            base = And(
                Equals(s['x'], s['y']), s['x'] >= Real(0), s['x'] <= P,
                Or(Equals(s['mc'], LIVRE), Equals(s['mc'], TRANSITO)),
                Implies(Equals(s['mc'], TRANSITO), s['y'] <= dmax),
            )

            # h: tempo desde o envio da última mensagem que o sensor recebeu
            transito = Ite(Equals(s['mc'], TRANSITO), Real(1), Real(0))
            h = {j: s['x'] + P * (ToReal(s['f' + j]) + transito) for j in ['1', '2']}

            # 2. cada sensor
            locais = []
            for j in ['1', '2']:
                m, e, f = s['m' + j], s['e' + j], s['f' + j]
                locais += [
                    f >= Int(0), f <= K, Iff(Equals(m, SINC), f < K),
                    Implies(Equals(m, SINC), And(
                        e <= rho * h[j],
                        e >= -erro - rho * (h[j] - dmax),
                    )),
                ]

            # 3. mesmas perdas: receberam a mesma mensagem, só a deriva os separa
            mesma = Implies(
                And(Equals(s['m1'], SINC), Equals(s['m2'], SINC), Equals(s['f1'], s['f2'])),
                And(s['e1'] - s['e2'] <= Real(2) * rho * h['1'],
                    s['e2'] - s['e1'] <= Real(2) * rho * h['1']),
            )
            return And(base, And(locais), mesma)

        return inv

    return (invariante,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultado

    Com $\delta = 0{,}905$, o invariante passa nas três condições. Fica provado que, com os dois sensores em SINC, **os relógios nunca diferem mais de 0,905**, seja qual for o número de passos. Como $0{,}905 < 1$, $\varphi_1$ também fica provada, o que o BMC só garantia até 16 transições.

    **Um "não" aqui não quer dizer que a propriedade é falsa.** A propriedade sozinha não é indutiva e, mesmo assim, é verdadeira: só não tem informação suficiente para se provar a si própria.
    """)
    return


@app.cell
def _(PARAM, cria_sistema, invariante, phi):
    _S = cria_sistema(PARAM)
    _M = majorantes(PARAM)[1]

    print("a propriedade sozinha:")
    print("é indutiva?", e_invariante(_S, phi(_M), phi(_M)))
    print()
    print(f"o invariante, com delta = {float(_M)}:")
    print("prova a propriedade?", e_invariante(_S, invariante(PARAM), phi(_M)))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **E com um pouco menos?** Com $\delta = 0{,}9049$ o início e o passo continuam válidos, e só falha a utilidade. O `False` é o que esperávamos: a alínea 4 mostra desvios colados a 0,905, por isso não se pode prometer menos.
    """)
    return


@app.cell
def _(PARAM, cria_sistema, invariante, phi):
    print("com delta = 0.9049:",
          e_invariante(cria_sistema(PARAM), invariante(PARAM), phi(Fraction("0.9049"))))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 6: a recuperação

    "O sensor acaba por voltar a SINC" é uma propriedade de animação. No exercício 4 da ficha 12 vimos como a tornar numa propriedade de segurança: juntar um limite de tempo. Aqui usamos o relógio auxiliar $w$ e perguntamos se, passado o limite, o sensor ainda pode estar em DESSINC.

    **Porque é que se mede em tempo e não em passos.** Um passo `tempo` pode ser tão pequeno quanto se queira, por isso não há limite para o número de passos até à recuperação.

    **Como está no código.** O `cria_recuperacao` usa o sistema da alínea 2 sem o alterar e junta duas variáveis:

    - `sp` ("sem perdas") começa em 0 e pode passar a 1 em qualquer passo. A partir daí o canal não perde mensagens. Como é o solver que escolhe o momento, ficam cobertos todos;
    - `w` conta o tempo desde esse momento.
    """)
    return


@app.cell
def _(ROTULOS, SINC, cria_sistema):
    def cria_recuperacao(par):
        _declare, _init, _trans = cria_sistema(par)

        def declare_w(i):
            s = _declare(i)
            s['sp'] = Symbol('sp' + str(i), INT)    # 1 quando o canal já não perde mensagens
            s['w'] = Symbol('w' + str(i), REAL)     # tempo desde esse momento
            return s

        def init_w(s):
            return And(_init(s), Equals(s['sp'], Int(0)), Equals(s['w'], Real(0)))

        def trans_w(s, p):
            sem_perdas = Equals(s['sp'], Int(1))
            return And(
                _trans(s, p),
                # sp pode passar de 0 a 1 em qualquer passo e nunca volta atrás
                Or(Equals(p['sp'], s['sp']), Equals(p['sp'], Int(1))),
                # sem perdas, na entrega os dois sensores recebem
                Implies(And(sem_perdas, Equals(s['rot'], ROTULOS['entrega'])),
                        And(Equals(p['m1'], SINC), Equals(p['f1'], Int(0)),
                            Equals(p['m2'], SINC), Equals(p['f2'], Int(0)))),
                # w só conta depois de o canal deixar de perder
                Equals(p['w'], Ite(sem_perdas, s['w'] + s['tau'], Real(0))),
            )

        return declare_w, init_w, trans_w

    return (cria_recuperacao,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### A propriedade e o invariante

    Propriedade: com `sp = 1`, um sensor que ainda está em DESSINC tem $w \le$ limite.

    O invariante da alínea 5 não diz nada sobre o $w$, por isso acrescentámos uma parte que o liga aos outros relógios. Enquanto o sensor está em DESSINC com `sp = 1`:

    - **em LIVRE, $w \le x$:** o canal deixou de perder depois do último envio;
    - **em TRÂNSITO, $w \le P + y$:** quando muito, foi um período antes do último envio.

    Se tivesse sido mais cedo, já tinha havido uma entrega sem perdas e o sensor estava em SINC. Como em TRÂNSITO $y \le d_{max}$, sai $w \le P + d_{max}$.
    """)
    return


@app.cell
def _(DESSINC):
    def recupera(limite):
        # sem perdas, quem ainda está em DESSINC está à espera há no máximo `limite`
        return lambda s: And([
            Implies(And(Equals(s['sp'], Int(1)), Equals(s['m' + j], DESSINC)),
                    s['w'] <= Real(limite))
            for j in ['1', '2']])

    return (recupera,)


@app.cell
def _(DESSINC, LIVRE, invariante):
    def invariante_rec(par):
        P = Real(par['P'])
        inv = invariante(par)                       # o da alínea 5

        def inv_w(s):
            partes = [inv(s), Or(Equals(s['sp'], Int(0)), Equals(s['sp'], Int(1)))]
            for j in ['1', '2']:
                partes.append(Implies(
                    And(Equals(s['sp'], Int(1)), Equals(s['m' + j], DESSINC)),
                    Ite(Equals(s['mc'], LIVRE),
                        s['w'] <= s['x'],           # ainda à espera do próximo envio
                        s['w'] <= P + s['y'])))     # já houve envio, falta a entrega
            return And(partes)

        return inv_w

    return (invariante_rec,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultados

    | Limite | Resultado |
    |---|---|
    | $P + d_{max} = 10{,}5$ | provado, para qualquer número de passos |
    | $P = 10$ | falso: há um traço com 15 transições |

    **O contraexemplo do limite $P$.** O sensor 1 perde a terceira mensagem e fica em DESSINC, e é logo a seguir que o canal deixa de perder. O sensor espera quase um período inteiro pelo próximo envio e depois ainda pela viagem da mensagem. O limite $P$ esquece essa viagem.

    **Porque é que precisamos do traço.** Se o invariante não provasse o limite $P$, isso só mostrava que aquele invariante não chega. É o traço que mostra que o limite é mesmo falso.
    """)
    return


@app.cell
def _(
    PARAM,
    bmc,
    cria_recuperacao,
    invariante_rec,
    mostra_traco,
    recupera,
    verifica_traco,
):
    _S = cria_recuperacao(PARAM)
    _limite = PARAM['P'] + PARAM['dmax']

    print(f"limite P + dmax = {float(_limite)}:")
    print("provado?", e_invariante(_S, invariante_rec(PARAM), recupera(_limite)))
    print()

    _k, _traco = bmc(_S, recupera(PARAM['P']), 16)
    print(f"limite P = {float(PARAM['P'])}: violação em k = {_k}")
    print("traço válido:", verifica_traco(_S, _traco, recupera(PARAM['P'])))
    mostra_traco(_traco)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 7: $P = 12$ com $\delta = 1$

    Só mudámos o $P$ nos parâmetros; o resto do código é o mesmo. O BMC encontra uma violação em 11 transições, no mesmo ponto do pior caso da alínea 4:

    | Parcela | $P = 10$ | $P = 12$ |
    |---|---|---|
    | erro do acerto, $d_{max} - d_{min}$ | 0,4 | 0,4 |
    | deriva do sensor adiantado, $\rho\,(KP + d_{max})$ | 0,305 | 0,365 |
    | deriva do sensor atrasado, $\rho\,(K-1)P$ | 0,2 | 0,24 |
    | **total** | **0,905** | **1,005** |

    **Porque é que falha.** O erro do acerto só depende do canal, por isso não muda. O que cresce é a deriva: com envios mais espaçados, os relógios têm mais tempo para se afastarem.

    **Até que $P$ é seguro?** Com os outros parâmetros fixos, o majorante é $0{,}405 + 0{,}05\,P$, que chega a 1 com $P = 11{,}9$. A célula confirma-o com o invariante: prova $\delta = 1$ com $P = 11{,}9$ e já não com $P = 12$, onde o traço mostra que é mesmo falso.
    """)
    return


@app.cell
def _(PARAM, bmc, cria_sistema, invariante, mostra_traco, phi, verifica_traco):
    _par12 = {**PARAM, 'P': Fraction(12)}
    _S = cria_sistema(_par12)
    _um = phi(Fraction(1))

    _k, _traco = bmc(_S, _um, 16)
    print(f"P = 12, delta = 1: violação em k = {_k}")
    print("traço válido:", verifica_traco(_S, _traco, _um))
    print("|e1 - e2| =", float(abs(_traco[-1]['e1'] - _traco[-1]['e2'])))
    mostra_traco(_traco)
    print()

    # majorante = 0.405 + 0.05 P, por isso delta = 1 só é seguro até P = 11.9
    for _P in ["10", "11.9", "12"]:
        _par = {**PARAM, 'P': Fraction(_P)}
        print(f"P = {_P}: majorante = {float(majorantes(_par)[1])}")
        print("   delta = 1 provado?", e_invariante(cria_sistema(_par), invariante(_par), _um))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Conclusão

    - O sistema fica descrito por uma relação local por componente, e o rótulo e o `tau` tratam da sincronização. O mesmo modelo serve todas as alíneas.
    - Com os dois sensores em SINC, os relógios nunca diferem mais de 0,905. Encontrámos esse valor por pesquisa binária, deduzimo-lo à mão e provámo-lo com um invariante.
    - Um sensor em DESSINC recupera em no máximo $P + d_{max}$ se o canal deixar de perder mensagens.
    - A especificação $\delta = 1$ é cumprida com $P = 10$, mas com pouca folga: falha quando $P > 11{,}9$.

    O BMC e o invariante completam-se. O BMC mostra o que pode correr mal, mas só até um certo número de transições; o invariante garante o que nunca corre mal, mas não dá exemplos.

    **O que ficou de fora:** as extensões opcionais ($N$ sensores, mestre com deriva e compensação do atraso).

    ## Utilização de ferramentas de IA

    Neste trabalho usámos modelos de linguagem (Claude, da Anthropic) para esclarecer dúvidas, para escrever e rever partes do código do relatório. Corremos o notebook completo e os resultados apresentados são os que ele dá.

    Conversa que serviu de apoio:

    - https://claude.ai/share/43a7bda3-7f13-44ef-b218-c644cea4e4ce
    """)
    return


if __name__ == "__main__":
    app.run()
