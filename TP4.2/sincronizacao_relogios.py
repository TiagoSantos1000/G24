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


@app.cell
def _():
    mo.mermaid(r"""
    flowchart LR
        i(( )) -->|"x = 0"| M["<b>MESTRE</b><br/>fluxo: ẋ = 1<br/>invariante: x ≤ P"]
        M -->|"<b>envia</b><br/>guarda: x = P<br/>efeito: x := 0"| M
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

    O sistema é Mestre ∥ Canal ∥ Sensor₁ ∥ Sensor₂. Em cada passo ocorre um único
    rótulo: os componentes que o têm no alfabeto transitam em simultâneo e os
    restantes preservam as suas variáveis.

    | rótulo | Mestre | Canal | Sensor₁ | Sensor₂ |
    |---|---|---|---|---|
    | `envia` | salta | salta | preserva | preserva |
    | `entrega` | preserva | salta | salta | salta |
    | `tempo(τ)`, τ > 0 | avança τ | avança τ | avança τ | avança τ |

    $$
    \mathsf{T}\;\equiv\;\bigvee_{r}\Big(\mathit{rot}=r\;\wedge\bigwedge_{A\,:\,r\in\mathcal{A}(A)}\mathsf{T}_A^{r}\;\wedge\bigwedge_{A\,:\,r\notin\mathcal{A}(A)}\mathsf{X}_A'=\mathsf{X}_A\Big)
    $$

    ### Decisões de modelação

    - **$y$ em LIVRE:** o enunciado não o especifica. Usamos $\dot y = 1$ também
      aí. Como $x$ e $y$ começam em 0 e são repostos no mesmo `envia`, tem-se
      sempre $x = y$.
    - **$f_i$ em DESSINC:** o contador fica em $K$, para ser limitado e para
      DESSINC ser equivalente a $f_i = K$.
    - **Receber ou perder:** é uma escolha local de cada sensor dentro do rótulo
      `entrega`, o que dá 4 combinações possíveis.
    - **Carimbo:** é a hora do envio, $T - y$. Ao receber, $c_i := T - y + d_{min}$,
      logo o desvio $e_i = c_i - T$ fica $d_{min} - y$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2: codificação como FOTS

    O estado junta as variáveis dos quatro componentes, o rótulo do passo que sai
    desse estado (`rot`) e a sua duração (`tau`):

    | variável | tipo | significado |
    |---|---|---|
    | `rot`, `tau` | INT, REAL | rótulo e duração do passo seguinte |
    | `x` | REAL | relógio do Mestre |
    | `mc`, `y` | INT, REAL | modo do Canal e tempo desde o último `envia` (em TRÂNSITO, a idade da mensagem) |
    | `mi`, `ei`, `fi` | INT, REAL, INT | modo, desvio e perdas do Sensor $i$ |

    Usamos o desvio $e_i = c_i - T$ em vez de $c_i$, porque $c_i$ e $T$ crescem sem
    limite. A deriva passa a $e_i - \rho\tau \le e_i' \le e_i + \rho\tau$, que é linear
    porque $\rho$ é constante.

    As funções seguem o `declare`, `init` e `trans` da ficha 12. A diferença está na
    composição: em vez de `And(trans, trans2)`, o rótulo garante que o evento é o
    mesmo em todos os componentes e o `tau` único garante a mesma duração.

    **Correspondência com o enunciado.** `mestre(par)`, `canal(par)` e `sensor(i, par)`
    recebem os parâmetros e devolvem o par `(variáveis, rel)`: é `rel(s, p)` que, dados
    $\mathsf{X}$ e $\mathsf{X}'$, devolve o dicionário rótulo → relação local. As
    variáveis servem para o `compoe` saber o que preservar. `cria_sistema(par)` devolve
    `declare, init, trans`, em que `declare(i)` cria a cópia $\mathsf{X}_i$.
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
                               f"c={float(T + v['e' + j]):.3f} e={float(v['e' + j]):.3f} f={v['f' + j]}" for j in ['1', '2']))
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


@app.cell
def _(PARAM, cria_sistema, invariante, phi):
    print("com delta = 0.9049:",
          e_invariante(cria_sistema(PARAM), invariante(PARAM), phi(Fraction("0.9049"))))
    return


if __name__ == "__main__":
    app.run()
