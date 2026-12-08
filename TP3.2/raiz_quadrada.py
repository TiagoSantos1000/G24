import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    import z3
    import time
    import math

    return math, mo, time, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3, Exercício 2: raiz quadrada inteira

    ## O problema

    O programa que vamos analisar calcula a raiz quadrada inteira $\lfloor\sqrt{n}\rfloor$ só com somas:

    ```
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    A ideia é que os quadrados $1, 4, 9, 16, \dots$ se obtêm somando os ímpares $1, 3, 5, 7, \dots$ O `t` vai percorrendo os ímpares, o `s` vai acumulando a soma, e o `r` conta quantas voltas o ciclo já deu. Quando `s` passa de `n`, o `r` é a raiz.

    As variáveis são inteiros sem sinal de $w$ bits, com $w$ par, por isso só guardam valores entre $0$ e $L = 2^w - 1$. O estado de erro é o *overflow* na soma `s + t`, ou seja, quando o resultado passa de $L$.

    ## O que fizemos, em resumo

    | Alínea | Pergunta | Técnica | Resposta |
    |---|---|---|---|
    | 1 | Como descrever o programa para o verificar? | CFA e *weakest pre-condition* | 5 locais, 5 ramos; a wp mostra que $B = 9$ é seguro e $B = 10$ não, com $w = 4$ |
    | 2 | Dá para provar a segurança automaticamente? | CHCs e Spacer | sim; os dois sistemas concordam; o `BitVec` só prova a segurança com $w = 4$, o `Int` até $w = 10$ |
    | 3 | Qual é o maior $B$ seguro? | invariante do ciclo | $B_{max}(w) = (2^{w/2} - 1)^2$, seguro para $B_{max}$ e inseguro para $B_{max} + 1$ |
    | 4 | O programa termina sempre? | função de *ranking* em CHCs | $\rho = n - s + 1$, provado com o Spacer |

    ## Ferramentas e correspondência com o enunciado

    Usámos o Z3 pela API de Python (`z3py`). Como no Marimo não dá para fazer `from z3 import *`, escrevemos sempre o prefixo `z3.`.

    O enunciado sugere alguns nomes. Os nossos são estes:

    | Enunciado | Neste notebook |
    |---|---|
    | estrutura `CFA` | classe `RaizQuadrada(W, B, tipo)` |
    | ramos com guarda $\mathsf{sw}_{\ell,\ell'}$ | método `ramos()` |
    | transição $\mathsf{T}_\ell$ | método `T(local, s, p)` |
    | `wp(l, Q)` | método `wp(local, Q, st)`; o `st` é o estado sobre o qual `Q` está escrito |
    | `chcs_pre(cfa)`, `chcs_pos(cfa)` | iguais, com um argumento opcional `com_pos` |
    | `spacer(chcs, timeout)` | `spacer(sistema, timeout_ms)` |
    | `B_max(w)` | igual |
    | função de *ranking* $\rho$ | `rho(st)` |

    ## Alínea 1: o CFA

    O desenho em baixo é o *control flow automaton* do programa. Seguimos a notação das aulas teóricas (o exemplo da multiplicação com overflow): um local `system` onde tudo começa, os locais finais `stop` e `error`, e os locais intermédios ligados por ramos com guardas.
    """)
    return


@app.cell
def _(mo):
    mo.mermaid("""
    graph TD
        system(["system: havoc n"]) -- "0 ≤ n < B ∧ r = 0 ∧ s = 1 ∧ t = 1" --> loop
        loop{"loop"} -- "s ≤ n" --> body
        loop -- "s > n" --> stop(["stop"])
        body["body: r, t = r+1, t+2 ; s = s+t"] -- "¬overflow" --> loop
        body -- "overflow" --> error(["error"])
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Locais, ramos e transições

    | Local | O que faz ao estado ($\mathsf{T}_\ell$) |
    |---|---|
    | `system` | *havoc* de $n$: o input pode ser qualquer valor; $r, s, t$ ficam iguais |
    | `loop` | nada (é o teste do `while`) |
    | `body` | $r' = r + 1$, $t' = t + 2$, $s' = s + t + 2$, $n' = n$ |
    | `stop` | nada |
    | `error` | nada |

    | Ramo | Guarda $\mathsf{sw}$ |
    |---|---|
    | `system` → `loop` | $0 \le n < B \land r = 0 \land s = 1 \land t = 1$ (o `assume` e a inicialização) |
    | `loop` → `body` | $s \le n$ |
    | `loop` → `stop` | $s > n$ |
    | `body` → `loop` | $\neg\,\mathsf{overflow}$ |
    | `body` → `error` | $\mathsf{overflow}$ |

    **Porque é que o `s'` é $s + t + 2$.** No corpo do ciclo, `t = t + 2` vem antes de `s = s + t`, por isso a soma usa o `t` já atualizado: $s' = s + t' = s + (t + 2)$. É a ordem das atribuições que o enunciado pede para respeitar.

    **Porque é que o corpo é um só local.** As duas atribuições do corpo ficam juntas no local `body`, como o `even` e o `odd` do exemplo da multiplicação. O teste de overflow fica nas guardas dos ramos que saem do `body`, e essas guardas são avaliadas no estado depois da soma. Também se podia partir o corpo em dois locais e testar o overflow entre as duas atribuições; com um local só, o CFA fica mais pequeno e as CHCs têm menos cláusulas.


    ### A classe `RaizQuadrada`

    O CFA está escrito uma única vez, numa classe, e é usado em todas as alíneas. Seguimos o estilo do nosso trabalho da multiplicação: cada método numa célula, e no fim uma célula que os junta com `type(...)`.

    A classe recebe três parâmetros:

    - `W`, o número de bits; daqui sai $L = 2^W - 1$;
    - `B`, o limite do input;
    - `tipo`, que diz se as variáveis são `Int` (inteiros matemáticos) ou `BitVec` de $W$ bits.

    Os métodos `le`, `lt` e `entrada` escolhem sozinhos a comparação certa: sem sinal (`ULE`, `ULT`) em `BitVec`, normal em `Int`. Assim o resto do código não precisa de saber qual dos tipos está a usar.

    O `entrada` também trata um caso que pode enganar: se $B > L$, o número $B$ não cabe em $W$ bits e `ULT(n, B)` passaria a comparar com um valor que deu a volta. Nesse caso a condição $n < B$ é sempre verdadeira para um $n$ de $W$ bits, e o método devolve `True`.
    """)
    return


@app.function
# --- construtor ---------------------------------------------------
def construtor(self, W, B, tipo='int'):
    self.W = W                  # número de bits
    self.B = B                  # limite do input: 0 <= n < B
    self.tipo = tipo            # 'int' (inteiros sem limite) ou 'bv' (BitVec de W bits)
    self.L = 2**W - 1           # maior valor sem sinal em W bits
    self.locais = ['system', 'loop', 'body', 'stop', 'error']


@app.cell
def _(z3):
    # --- variáveis: uma cópia do estado ------------------------------
    def declare(self, sufixo):
        # sufixo '' = estado antes, '_' = estado depois
        nomes = ['n', 'r', 's', 't']
        if self.tipo == 'bv':
            return {v: z3.BitVec(v + sufixo, self.W) for v in nomes}
        return {v: z3.Int(v + sufixo) for v in nomes}

    return (declare,)


@app.cell
def _(z3):
    # --- comparações: sem sinal em BitVec, normais em Int ------------
    def le(self, a, b):                     # a <= b
        return z3.ULE(a, b) if self.tipo == 'bv' else a <= b

    def lt(self, a, b):                     # a < b
        return z3.ULT(a, b) if self.tipo == 'bv' else a < b

    # --- condição do input: 0 <= n < B --------------------------------
    def entrada(self, n):
        if self.tipo == 'bv':
            # sem sinal, 0 <= n é sempre verdade
            # se B > L, então n < B é sempre verdade (e B nem cabe em W bits)
            if self.B > self.L:
                return z3.BoolVal(True)
            return z3.ULT(n, z3.BitVecVal(self.B, self.W))
        return z3.And(0 <= n, n < self.B)

    return entrada, le, lt


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### O overflow em `Int` e em `BitVec`

    **Em `Int`** as contas são exatas e o overflow é a condição explícita $s > L$, avaliada no estado depois do `body` (onde $s$ já é a soma).

    **Em `BitVec`** a soma dá a volta sozinha: com 4 bits, $9 + 7 = 16$ fica guardado como $0$. Por isso $s > L$ nunca seria verdade. Usamos outra forma de detetar: depois de $s' = s + t'$, a soma deu a volta se e só se o resultado ficou **menor do que a parcela** $t'$, ou seja, $s' <_u t'$. No exemplo, $0 < 7$. É o mesmo truque que usámos no trabalho da multiplicação.

    Este teste só é fiável se nenhuma outra operação der a volta antes:

    - **$t + 2$ e $r + 1$.** O `body` só é executado a partir de estados alcançáveis com $s \le n \le L$, onde pelo invariante da alínea 3 temos $t = 2r + 1$ e $s = (r+1)^2$. Para $r \ge 2$, $t + 2 = 2r + 3 \le (r+1)^2 = s \le L$; para $r = 0$ ou $1$, $t + 2$ vale 3 ou 5 e cabe (com $w = 2$ o caso $r = 1$ nem acontece, porque exigia $4 \le n \le 3$). Logo $t + 2$ nunca dá a volta, e $r + 1 \le t + 2$ também não. O único valor que pode passar de $L$ é a soma.
    - **$r^2$ na pós-condição.** Calculamos $r^2$ e $(r+1)^2$ com $2W + 1$ bits (`ZeroExt`). Como $r < 2^W$, temos $(r+1)^2 \le 2^{2W} < 2^{2W+1}$, por isso não há volta.

    **Porque é que usar `Int` é legítimo.** O CFA vai para `error` na primeira vez que a soma passa de $L$. Até lá, todos os valores cabem em $W$ bits e a aritmética exata coincide com a de $W$ bits. Por isso o modelo `Int` descreve exatamente os mesmos traços, até ao erro. É ele que usamos para $W$ grandes.
    """)
    return


@app.cell
def _(z3):
    # --- predicado de erro, avaliado no estado DEPOIS do body ---------
    def overflow(self, st):
        if self.tipo == 'bv':
            # depois do body, s já é (s + t) mod 2^W com o t novo;
            # a soma deu a volta sse o resultado ficou menor que a parcela t
            return z3.ULT(st['s'], st['t'])
        return st['s'] > self.L

    # --- pós-condição do programa: r^2 <= n < (r+1)^2 -------------------
    def pos_condicao(self, st):
        n, r = st['n'], st['r']
        if self.tipo == 'bv':
            # r*r pode dar a volta em W bits: calcula-se com W+1 bits a mais
            # ((r+1)^2 < 2^(2W+1), por isso 2W+1 bits chegam)
            e = lambda x: z3.ZeroExt(self.W + 1, x)
            return z3.And(z3.ULE(e(r) * e(r), e(n)), z3.ULT(e(n), (e(r) + 1) * (e(r) + 1)))
        return z3.And(r * r <= n, n < (r + 1) * (r + 1))

    return overflow, pos_condicao


@app.cell
def _(z3):
    # --- variáveis que não mudam ---------------------------------------
    def iguais(self, s, p, mudam=()):
        return z3.And([p[v] == s[v] for v in s if v not in mudam])

    # --- transição de cada local: T_l(s, p) ----------------------------
    def T(self, local, s, p):
        if local == 'system':
            # havoc(n): o n fica livre, o resto igual
            return self.iguais(s, p, ('n',))
        if local == 'body':
            # r, t = r+1, t+2 ; s = s + t  (com o t novo)
            return z3.And(p['r'] == s['r'] + 1,
                          p['t'] == s['t'] + 2,
                          p['s'] == s['s'] + s['t'] + 2,
                          self.iguais(s, p, ('r', 't', 's')))
        return self.iguais(s, p)            # loop, stop e error não mudam nada

    return T, iguais


@app.cell
def _(z3):
    # --- ramos do CFA: (origem, destino, guarda) ------------------------
    # a guarda é uma função que recebe um estado e devolve a fórmula;
    # as guardas que saem do body recebem o estado DEPOIS do body
    def ramos(self):
        return [
            ('system', 'loop',  lambda st: z3.And(self.entrada(st['n']),
                                                  st['r'] == 0, st['s'] == 1, st['t'] == 1)),
            ('loop',   'body',  lambda st: self.le(st['s'], st['n'])),
            ('loop',   'stop',  lambda st: self.lt(st['n'], st['s'])),
            ('body',   'loop',  lambda st: z3.Not(self.overflow(st))),
            ('body',   'error', lambda st: self.overflow(st)),
        ]

    return (ramos,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### A *weakest pre-condition* de cada local

    Cada local fica associado a um predicado que diz "a partir daqui, com estes valores, nunca chego ao erro". Cada predicado é definido a partir dos locais para onde saem os seus ramos: uma guarda vira uma implicação, e uma atribuição vira uma substituição (axioma da atribuição).

    $$
    \begin{aligned}
    \mathsf{system} &= (0 \le n < B) \land (r = 0) \land (s = 1) \land (t = 1) \;\to\; \mathsf{loop} \\
    \mathsf{loop} &= (s \le n \to \mathsf{body}) \land (s > n \to \mathsf{stop}) \\
    \mathsf{body} &= \mathsf{wp}_\mathsf{body}\big((\mathsf{overflow} \to \mathsf{error}) \land (\neg\,\mathsf{overflow} \to \mathsf{loop})\big)
    \end{aligned}
    $$

    com
    $$\mathsf{wp}_\mathsf{body}(Q) \equiv Q[\,r/r+1,\ t/t+2,\ s/s+t+2\,]$$

    e $\mathsf{wp}(Q) = Q$ nos locais que não mudam o estado (`loop`, `stop`, `error`).

    Os locais `stop` e `error` não têm ramos a sair, por isso são constantes, escolhidas conforme a pergunta:

    | Pergunta | `stop` | `error` | O programa está certo se |
    |---|---|---|---|
    | segurança | `True` | `False` | `system` é tautologia |
    | correção parcial | $r^2 \le n < (r+1)^2$ | `False` | `system` é tautologia |

    **Como está no código.** O método `wp` faz a substituição com `z3.substitute`. As substituições são simultâneas, por isso o $s + t + 2$ usa o $t$ antigo, como deve ser. O método `equacoes(N, stop, error)` aplica as equações $N$ vezes, como na ficha 11: começa com $\mathsf{loop}_0 = \mathtt{True}$ e, em cada passo, junta mais uma volta do ciclo. No fim devolve o `system`.

    O `tautologia(f)` testa se `f` é sempre verdadeira, vendo se a negação é insatisfazível. Com `error = False`, se o `system` não é tautologia, o solver encontra um $n$ que chega ao erro. O `seguro_ate(K)` usa isto para encontrar a primeira volta em que a segurança falha.

    **Limitação.** Como $\mathsf{loop}_0 = \mathtt{True}$, a fórmula só cobre execuções com no máximo $N$ voltas: é uma prova limitada, como o BMC. Para uma prova sem limite usamos as CHCs da alínea 2.
    """)
    return


@app.cell
def _(z3):
    # --- weakest pre-condition de cada local ----------------------------
    def wp(self, local, Q, st):
        if local == 'body':
            # atribuição como substituição simultânea (ficha 11)
            return z3.substitute(Q, (st['r'], st['r'] + 1),
                                    (st['t'], st['t'] + 2),
                                    (st['s'], st['s'] + st['t'] + 2))
        # loop, stop e error: identidade. system: o havoc de n é tratado
        # deixando n livre e perguntando se a fórmula é tautologia (para todo o n)
        return Q

    # --- equações wp, desdobradas N vezes ---------------------------------
    def equacoes(self, N, stop, error):
        st = self.declare('')
        pred = {'stop': stop, 'error': error, 'loop': z3.BoolVal(True), 'body': z3.BoolVal(True)}

        def lado_direito(origem):
            # conjunção de (guarda -> destino) para os ramos que saem de `origem`
            return z3.And([z3.Implies(g(st), pred[d]) for o, d, g in self.ramos() if o == origem])

        for _ in range(N):
            pred['body'] = z3.simplify(self.wp('body', lado_direito('body'), st))
            pred['loop'] = z3.simplify(self.wp('loop', lado_direito('loop'), st))
        return self.wp('system', lado_direito('system'), st)

    # --- "é tautologia" ---------------------------------------------------
    def tautologia(self, f):
        s = z3.Solver()
        s.add(z3.Not(f))
        return s.check() == z3.unsat

    # --- procura o primeiro N em que a segurança falha, e um n que falha -----
    def seguro_ate(self, K):
        n = self.declare('')['n']
        for N in range(1, K + 1):
            s = z3.Solver()
            s.add(z3.Not(self.equacoes(N, z3.BoolVal(True), z3.BoolVal(False))))
            if s.check() == z3.sat:
                return N, s.model()[n]
        return None

    return equacoes, seguro_ate, tautologia, wp


@app.cell
def _(
    T,
    declare,
    entrada,
    equacoes,
    iguais,
    le,
    lt,
    overflow,
    pos_condicao,
    ramos,
    seguro_ate,
    tautologia,
    wp,
):
    # --- a classe: junta os métodos -------------------------------------
    RaizQuadrada = type("RaizQuadrada", (), {
        "__init__": construtor,
        "declare": declare,
        "le": le, "lt": lt, "entrada": entrada,
        "overflow": overflow, "pos_condicao": pos_condicao,
        "iguais": iguais, "T": T,
        "ramos": ramos,
        "wp": wp, "equacoes": equacoes, "tautologia": tautologia, "seguro_ate": seguro_ate,
    })
    return (RaizQuadrada,)


@app.cell
def _(RaizQuadrada):
    # teste: os ramos, com as guardas aplicadas ao estado
    _cfa = RaizQuadrada(4, 10)
    _st = _cfa.declare('')
    for _o, _d, _g in _cfa.ramos():
        print(_o, '->', _d, ':', _g(_st))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Resultados da alínea 1

    Com $w = 4$ ($L = 15$), o `system` é tautologia com $B = 9$ e deixa de ser com $B = 10$. Nesse caso o solver encontra $n = 9$, que rebenta na 3.ª volta: as somas são $4$, $9$ e $16 > 15$. O resultado é igual em `Int` e em `BitVec`.
    """)
    return


@app.cell
def _(RaizQuadrada, z3):
    # alínea 1: a wp em código (segurança: stop = True, error = False)
    for _tipo in ['int', 'bv']:
        for _B in [9, 10]:
            _cfa = RaizQuadrada(4, _B, _tipo)
            _ok = _cfa.tautologia(_cfa.equacoes(6, z3.BoolVal(True), z3.BoolVal(False)))
            _falha = _cfa.seguro_ate(6)
            print(f"{_tipo:3} W=4 B={_B}: tautologia = {_ok}, "
                  + ("seguro até 6 voltas" if _falha is None
                     else f"INSEGURO na volta {_falha[0]} com n = {_falha[1]}"))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 2: os dois sistemas de CHCs

    Uma CHC (*Constrained Horn Clause*) é uma regra "se isto, então aquilo", válida para todos os valores das variáveis, com predicados desconhecidos. O Spacer procura predicados que tornem todas as regras verdadeiras. É a mesma ideia do `vc_gen` da aula de 23 de novembro, mas com um predicado por local em vez de um único `Inv`.

    | | Pré-condições ($P_\ell$) | Pós-condições ($Q_\ell$) |
    |---|---|---|
    | o predicado descreve | os estados **ao entrar** em $\ell$ | os estados **ao sair** de $\ell$ |
    | facto | $\mathtt{True} \to P_\mathsf{system}(X)$ | $\mathsf{T}_\mathsf{system}(X,X') \to Q_\mathsf{system}(X')$ |
    | um por ramo $\ell \to \ell'$ | $P_\ell(X) \land \mathsf{T}_\ell(X,X') \land \mathsf{sw}(X') \to P_{\ell'}(X')$ | $Q_\ell(X) \land \mathsf{sw}(X) \land \mathsf{T}_{\ell'}(X,X') \to Q_{\ell'}(X')$ |
    | pós-condição | $P_\mathsf{stop}(X) \land \neg\varphi(X) \to \bot$ | $Q_\mathsf{stop}(X) \land \neg\varphi(X) \to \bot$ |
    | segurança | $P_\mathsf{error}(X) \to \bot$ | $Q_\mathsf{error}(X) \to \bot$ |

    com $\varphi \equiv r^2 \le n < (r+1)^2$.

    A diferença está no sítio onde entram as transições. No sistema pré, cada ramo leva a transição do local **de onde sai**, e a guarda vê o estado depois dela. No sistema pós, cada ramo leva a transição do local **para onde vai**, e a guarda vê o estado antes. No nosso CFA as duas leituras batem certo: a guarda de overflow vê sempre o estado depois da soma.

    **Como está no código.** `chcs_pre(cfa)` e `chcs_pos(cfa)` criam um `z3.Function` por local e escrevem as cláusulas a partir dos `ramos()` e do `T()` da alínea 1. Devolvem as cláusulas **sem** quantificadores; o argumento `com_pos=False` deixa de fora a cláusula da pós-condição, para estudarmos só a segurança.

    O `spacer(sistema, timeout_ms)` põe os `ForAll`, dá tudo ao `SolverFor('HORN')` e devolve o resultado, o tempo e o modelo. As respostas leem-se assim:

    - `sat`: o Spacer encontrou uma asserção para cada local que satisfaz todas as cláusulas, por isso o `error` é inalcançável (e, com a pós-condição, o programa é parcialmente correto);
    - `unsat`: não existe tal asserção, por isso há um caminho até ao `error`. O contra-exemplo concreto obtém-se com o `traco_cfa` da alínea 3;
    - `unknown`: o Spacer desistiu dentro do tempo dado; não se conclui nada.

    O `verifica_modelo` confirma o `sat` de forma independente: substitui cada incógnita pela asserção que o Spacer devolveu e verifica, com um `Solver` normal, que cada cláusula fica uma fórmula válida.
    """)
    return


@app.cell
def _(z3):
    # alínea 2: sistema de CHCs orientado às pré-condições
    # devolve as cláusulas SEM quantificadores, para se poderem verificar depois com o modelo
    def chcs_pre(cfa, com_pos=True):
        X, X_ = cfa.declare(''), cfa.declare('_')
        V, V_ = list(X.values()), list(X_.values())
        P = {l: z3.Function('P_' + l, *[v.sort() for v in V], z3.BoolSort()) for l in cfa.locais}

        cl = [('facto: True -> P_system', P['system'](*V))]
        for a, b, g in cfa.ramos():                      # T_a ∧ sw(X') ∧ P_a -> P_b'
            cl.append((f'{a} -> {b}', z3.Implies(z3.And(P[a](*V), cfa.T(a, X, X_), g(X_)), P[b](*V_))))
        if com_pos:                                      # P_stop ∧ ¬φ -> False
            cl.append(('objetivo: stop', z3.Implies(z3.And(P['stop'](*V), z3.Not(cfa.pos_condicao(X))), False)))
        cl.append(('objetivo: error', z3.Implies(P['error'](*V), False)))   # P_error -> False
        return {'clausulas': cl, 'vars': V + V_, 'pred': P, 'V': V}

    # alínea 2: sistema de CHCs orientado às pós-condições
    def chcs_pos(cfa, com_pos=True):
        X, X_ = cfa.declare(''), cfa.declare('_')
        V, V_ = list(X.values()), list(X_.values())
        Q = {l: z3.Function('Q_' + l, *[v.sort() for v in V], z3.BoolSort()) for l in cfa.locais}

        cl = [('facto: T_system -> Q_system', z3.Implies(cfa.T('system', X, X_), Q['system'](*V_)))]
        for a, b, g in cfa.ramos():                      # T_b ∧ sw(X) ∧ Q_a -> Q_b'
            cl.append((f'{a} -> {b}', z3.Implies(z3.And(Q[a](*V), g(X), cfa.T(b, X, X_)), Q[b](*V_))))
        if com_pos:                                      # Q_stop ∧ ¬φ -> False
            cl.append(('objetivo: stop', z3.Implies(z3.And(Q['stop'](*V), z3.Not(cfa.pos_condicao(X))), False)))
        cl.append(('objetivo: error', z3.Implies(Q['error'](*V), False)))   # Q_error -> False
        return {'clausulas': cl, 'vars': V + V_, 'pred': Q, 'V': V}

    return chcs_pos, chcs_pre


@app.cell
def _(time, z3):
    # dá o sistema ao Spacer: põe os ForAll e resolve
    # devolve (resultado, segundos, modelo); o modelo é um dicionário local -> asserção
    def spacer(sistema, timeout_ms=20000):
        s = z3.SolverFor('HORN')
        s.set('timeout', timeout_ms)
        for _nome, c in sistema['clausulas']:
            s.add(z3.ForAll(sistema['vars'], c))
        t0 = time.time()
        r = s.check()
        dt = round(time.time() - t0, 2)
        if r == z3.sat:
            return r, dt, s.model()   # o modelo: modelo.eval(P_l(...)) dá a asserção de cada local
        return r, dt, None

    # verifica que o modelo do Spacer satisfaz cada CHC:
    # substitui as incógnitas pelo modelo e confirma que a cláusula é válida
    def verifica_modelo(sistema, m):
        ok = True
        for nome, c in sistema['clausulas']:
            s = z3.Solver()
            s.add(z3.Not(m.eval(c)))
            valida = s.check() == z3.unsat
            ok = ok and valida
        return ok

    return spacer, verifica_modelo


@app.cell
def _(RaizQuadrada, chcs_pos, chcs_pre, spacer, verifica_modelo):
    # alínea 2: Int contra BitVec, só segurança e segurança + pós-condição
    for _W, _B in [(4, 9), (4, 10), (6, 49), (6, 50)]:
        for _tipo in ['int', 'bv']:
            for _com_pos in [False, True]:
                _linha = []
                for _nome, _gen in [('pre', chcs_pre), ('pos', chcs_pos)]:
                    _sis = _gen(RaizQuadrada(_W, _B, _tipo), _com_pos)
                    _r, _dt, _m = spacer(_sis, timeout_ms=10000)
                    _v = '' if _m is None else (' modelo ok' if verifica_modelo(_sis, _m) else ' MODELO FALHA')
                    _linha.append(f"{_nome}: {_r} {_dt}s{_v}")
                print(f"{_tipo:3} W={_W} B={_B} {'seg+pos' if _com_pos else 'seg    '}  " + "  |  ".join(_linha))
    return


@app.cell
def _(RaizQuadrada, chcs_pos, chcs_pre, spacer):
    # alínea 2: até onde aguenta o Int
    for _W in [8, 10, 12]:
        _B = (2**(_W // 2) - 1)**2
        for _com_pos in [False, True]:
            _pre = spacer(chcs_pre(RaizQuadrada(_W, _B, 'int'), _com_pos), timeout_ms=60000)[:2]
            _pos = spacer(chcs_pos(RaizQuadrada(_W, _B, 'int'), _com_pos), timeout_ms=60000)[:2]
            print(f"int W={_W} B={_B} {'seg+pos' if _com_pos else 'seg    '}  pre: {_pre}  pos: {_pos}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Resultados e limites

    Resultados obtidos (o tempo varia de corrida para corrida; o limite foi de 10 s nas primeiras linhas e de 60 s nas últimas):

    | tipo | $w$ | $B$ | só segurança | segurança + pós-condição |
    |---|---|---|---|---|
    | Int | 4 | 9 | sat, < 0,2 s | unknown |
    | Int | 4 | 10 | unsat, < 0,1 s | unknown |
    | BitVec | 4 | 9 | sat, < 0,5 s | sat, < 0,5 s |
    | BitVec | 4 | 10 | unsat, < 0,5 s | unsat, < 0,5 s |
    | Int | 6 | 49 / 50 | sat / unsat, < 2 s | unknown |
    | BitVec | 6 | 49 / 50 | unknown / unknown | unknown / unsat, 6 a 10 s |
    | Int | 8 | 225 | sat, cerca de 2 s | unknown |
    | Int | 10 | 961 | sat, 6 a 35 s | unknown |
    | Int | 12 | 3969 | unknown | unknown |

    Sempre que o Spacer responde, os dois sistemas e os dois tipos dão o mesmo resultado, e todos os modelos passam no `verifica_modelo`. As diferenças são só de tempo.

    **`BitVec` só prova a segurança com $w = 4$.** O domínio é finito, por isso o problema é decidível, mas com 4 variáveis de $w$ bits há $2^{4w}$ estados por local: $2^{16}$ com $w = 4$ e $2^{24}$ com $w = 6$. Em `BitVec` o Spacer não consegue generalizar bem o que aprende (as contas dão a volta) e acaba por percorrer uma grande parte do espaço. As aulas teóricas relatam o mesmo para a multiplicação com 6 bits. Com $w = 6$ ainda encontrou o contra-exemplo numa das versões ($B = 50$ com a pós-condição, `unsat` em 6 a 10 s, perto do limite de 10 s, por isso noutra corrida pode dar `unknown`), mas não consegue provar nenhum caso seguro: encontrar um caminho até ao erro é mais fácil do que encontrar um invariante.

    **`Int`, só segurança, responde até $w = 10$.** Em aritmética linear o Spacer aprende desigualdades que excluem muitos estados de uma vez. Mas o invariante exato do ciclo tem um quadrado ($s = (r+1)^2$, ver a alínea 3), que não é linear. O Spacer substitui-o por várias desigualdades lineares, mais ou menos uma por volta do ciclo, e o número de voltas cresce com $2^{w/2}$. Com $w = 12$ já não consegue no tempo dado.

    **`Int` com a pós-condição dá sempre `unknown`, logo a partir de $w = 4$.** A pós-condição tem $r^2$, que é aritmética não linear, e o Spacer não é completo nesse caso, como o enunciado já avisava. Em `BitVec` com $w = 4$ funciona, porque o domínio é finito. A correção parcial fica provada de outra forma na alínea 3: pelo invariante do ciclo (condição "à saída") e pelo teste com `math.isqrt`.

    **O pré e o pós têm tempos diferentes** porque procuram predicados diferentes (à entrada ou à saída de cada local), e o Spacer segue caminhos diferentes em cada um. Nenhuma das orientações é sempre mais rápida.

    ### O que o Spacer encontrou

    A célula seguinte mostra a asserção de cada local no sistema pré, com $w = 4$ e $B = 9$. Por exemplo, a do `body` contém a regra `Or(Not(s + t >= 13), Not(n + -1*s >= 0))` (a forma exata muda de corrida para corrida, por exemplo `Not(s + -1*n <= 0)` na última parte, mas o significado é o mesmo), que, junta com $s \le n$, dá $s + t \le 12$. Então a soma do programa, $s + t + 2$, fica no máximo $14$ e cabe em $15$: é esta regra que exclui o erro. Todas as regras são lineares (não há produtos de variáveis), e o `r` nem aparece, porque não interessa para o overflow.

    A asserção do `error` aparece como um `Exists` comprido, mas é equivalente a `False`: lá dentro há igualdades impossíveis como `k!3 == 2 + k!3`. O `Exists` no `loop` é a pós-condição mais forte do `body`: "existe um estado anterior, no `body`, que levou a este".
    """)
    return


@app.cell
def _(RaizQuadrada, chcs_pre, spacer):
    # o que o Spacer encontrou: a asserção de cada local (sistema pré, só segurança, Int)
    for _W, _B in [(4, 9)]:
        _sis = chcs_pre(RaizQuadrada(_W, _B, 'int'), com_pos=False)
        _r, _dt, _m = spacer(_sis)
        if _m is not None:
            for _l, _f in _sis['pred'].items():
                print(f"{_l:6}:", _m.eval(_f(*_sis['V'])))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Contraste.** Com `BitVec` e $w = 6$, o Spacer dá `unknown`, mas o `seguro_ate` da alínea 1 encontra a falha em menos de um décimo de segundo: na volta 7, com $n = 49$. Encontrar um contra-exemplo é só desenrolar o ciclo; provar a segurança precisa de um invariante, e é aí que o `BitVec` falha. O limite é da ferramenta, não do problema.
    """)
    return


@app.cell
def _(RaizQuadrada, time):
    # contraste: o seguro_ate (alínea 1) encontra a falha em BitVec onde o Spacer dá unknown
    _t0 = time.time()
    _res = RaizQuadrada(6, 50, 'bv').seguro_ate(8)
    print(f"seguro_ate em bv W=6 B=50: {_res}, {round(time.time() - _t0, 2)} s")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 3: o maior $B$ seguro

    ### O invariante do ciclo

    Para encontrar o invariante corremos o programa à mão e registámos os valores no início de cada volta (com $n = 10$):

    | volta | $r$ | $t$ | $s$ |
    |---|---|---|---|
    | 0 | 0 | 1 | 1 |
    | 1 | 1 | 3 | 4 |
    | 2 | 2 | 5 | 9 |
    | 3 | 3 | 7 | 16 |

    Daqui saem duas relações: o $t$ percorre os ímpares, por isso $t = 2r + 1$; o $s$ percorre os quadrados, por isso $s = (r+1)^2$. A terceira parte vem do `assert`: à saída do ciclo a guarda é falsa, $s > n$, o que com $s = (r+1)^2$ dá $n < (r+1)^2$. Falta $r^2 \le n$, que juntamos ao invariante. Vale sempre porque $r$ só aumenta quando a guarda $s \le n$ é verdadeira, e esse $s$ passa a ser o $r^2$ da volta seguinte. Por fim, juntamos $r \ge 0$: no programa é óbvio, mas em `Int` as variáveis podem ser negativas, e assim o invariante diz explicitamente que $r$ é um contador.

    $$I \;\equiv\; r \ge 0 \;\land\; t = 2r + 1 \;\land\; s = (r+1)^2 \;\land\; r^2 \le n$$

    O Spacer da alínea 2 já encontra invariantes sozinho, mas só para um $w$ concreto (aparecem números como 13 ou 15) e só com desigualdades lineares. Para obter $B$ em função de $w$ precisamos de um invariante que não dependa de $w$, e por isso escrevemo-lo nós.

    **Verificação.** Testamos as três condições de um invariante com o `tautologia`:

    1. **início:** com $r = 0$, $s = 1$, $t = 1$ e $n \ge 0$, vale $I$;
    2. **preservação:** pelo axioma da atribuição,
       $$\mathsf{wp}_\mathsf{body}(I) \equiv r+1 \ge 0 \;\land\; t+2 = 2(r+1)+1 \;\land\; s+t+2 = (r+2)^2 \;\land\; (r+1)^2 \le n$$
       e $I \land s \le n$ implica isto: $r + 1 \ge 0$ porque $r \ge 0$; $t + 2 = 2r + 3$ porque $t = 2r + 1$; $s + t + 2 = (r+1)^2 + 2r + 3 = (r+2)^2$; e $(r+1)^2 = s \le n$ pela guarda;
    3. **saída:** $I \land s > n$ implica $r^2 \le n < (r+1)^2$, que é a pós-condição do programa.

    As três dão `True`. A terceira prova a correção parcial que o Spacer não conseguiu em `Int`. Como $I$ não depende de $w$ nem de $B$, vale para qualquer tamanho.

    A verificação é feita em `Int`. Em `BitVec`, a preservação só vale quando a soma não dá a volta, mas é exatamente isso que acontece no CFA: só se volta ao `loop` pelo ramo com guarda $\neg\mathsf{overflow}$.
    """)
    return


@app.cell
def _(RaizQuadrada, z3):
    # o invariante do ciclo
    _cfa = RaizQuadrada(4, 9, 'int')
    _st = _cfa.declare('')
    _n, _r, _s, _t = _st['n'], _st['r'], _st['s'], _st['t']

    _I = z3.And(_r >= 0, _t == 2*_r + 1, _s == (_r + 1)*(_r + 1), _r*_r <= _n)

    print('início   :', _cfa.tautologia(z3.Implies(z3.And(0 <= _n, _r == 0, _s == 1, _t == 1), _I)))
    print('mantém-se:', _cfa.tautologia(z3.Implies(z3.And(_I, _s <= _n), _cfa.wp('body', _I, _st))))
    print('à saída  :', _cfa.tautologia(z3.Implies(z3.And(_I, _s > _n), _cfa.pos_condicao(_st))))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### A fórmula de $B_{max}$

    Seja $m = 2^{w/2}$. Como $w$ é par, $2^w = m^2$ é um quadrado perfeito; é aqui que o enunciado precisa de $w$ par.

    1. Pelo invariante, entra-se no `body` quando $s \le n$, ou seja, quando $(r+1)^2 \le n$.
    2. Pela preservação, a soma calculada no `body` é $(r+2)^2$.
    3. Há overflow quando $(r+2)^2 > L = m^2 - 1$, ou seja, $(r+2)^2 \ge m^2$, ou seja, $r + 1 \ge m - 1$.
    4. O $r$ sobe de 1 em 1, por isso o ciclo chega a entrar no `body` com $r + 1 = m - 1$ exatamente quando $(m-1)^2 \le n$.
    5. Logo, todos os $n < B$ são seguros se e só se $B - 1 < (m-1)^2$, ou seja, $B \le (m-1)^2$.

    O passo 5 é um "se e só se", por isso justificamos os dois sentidos. Pelo passo 3, a volta perigosa é a que entra no `body` com $r \ge m - 2$.

    **Seguro se $n < (m-1)^2$.** Para entrar no `body` com $r \ge m - 2$ era preciso $(r+1)^2 \le n$. Mas $(r+1)^2 \ge (m-1)^2 > n$, por isso o ciclo nunca chega a essa volta. Nas voltas com $r < m - 2$, a soma é $(r+2)^2 \le (m-1)^2 < m^2$, e cabe em $L$.

    **Inseguro se $n \ge (m-1)^2$.** Para todo o $r \le m - 2$ temos $(r+1)^2 \le (m-1)^2 \le n$, por isso a guarda $s \le n$ é verdadeira em $r = 0, 1, \dots, m-2$, e o ciclo não pode parar antes. As voltas com $r < m - 2$ não dão overflow (parágrafo anterior). Logo o ciclo chega ao `body` com $r = m - 2$, onde a soma é $m^2 > L$: overflow.

    $$B_{max}(w) = \left(2^{w/2} - 1\right)^2$$

    | $w$ | 2 | 4 | 6 | 8 | 10 | 12 |
    |---|---|---|---|---|---|---|
    | $B_{max}$ | 1 | 9 | 49 | 225 | 961 | 3969 |
    """)
    return


@app.function
# alínea 3, passo 2: o maior B seguro, em função de w (w par)
def B_max(w):
    assert w % 2 == 0, "w tem de ser par"
    return (2**(w // 2) - 1)**2


@app.function
# o programa original em Python: devolve ('stop', r) ou ('error', None)
def simula(n, W):
    L = 2**W - 1
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        if s + t > L:
            return ('error', None)          # overflow na soma s + t
        s = s + t
    return ('stop', r)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Teste por execução direta

    A função `simula(n, W)` corre o programa em Python e, antes de cada soma, verifica se o resultado passa de $L$ (é o que uma máquina de $W$ bits faria). A célula seguinte corre-a para **todos** os $0 \le n < 2^w$, com $w$ de 2 a 12, e confirma duas coisas:

    - sempre que o programa termina sem overflow, o resultado é igual a `math.isqrt(n)`;
    - o menor $n$ que provoca overflow é exatamente $B_{max}(w)$.

    Isto não é uma prova (só experimenta valores), mas confirma a fórmula.
    """)
    return


@app.cell
def _(math):
    # teste por execução direta: para todos os 0 <= n < 2^w
    for _W in [2, 4, 6, 8, 10, 12]:
        _erros_isqrt = 0
        _primeiro = None
        for _n in range(2**_W):
            _fim, _r = simula(_n, _W)
            if _fim == 'stop' and _r != math.isqrt(_n):
                _erros_isqrt += 1
            if _fim == 'error' and _primeiro is None:
                _primeiro = _n
        print(f"W = {_W:2}: r == isqrt(n) em todos os que terminam: {_erros_isqrt == 0}, "
              f"primeiro n com overflow = {_primeiro}, B_max = {B_max(_W)}, iguais: {_primeiro == B_max(_W)}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Seguro para $B_{max}$, inseguro para $B_{max} + 1$

    As duas metades provam-se de maneira diferente. Para provar que é **seguro** é preciso dizer algo sobre **todos** os $n$ permitidos; para provar que é **inseguro** basta **um** exemplo.

    - **Seguro com $B_{max}$.** Para qualquer $w$ par, é o raciocínio de cima: com $n \le B_{max} - 1 < (m-1)^2$, o ciclo nunca entra no `body` com o $r$ que faz rebentar. Para $w = 4, 6, 8$ confirmamos também com o sistema de CHCs: o Spacer dá `sat` e o modelo passa no `verifica_modelo`.
    - **Inseguro com $B_{max} + 1$.** O sistema de CHCs dá `unsat`, e mostramos um traço concreto até ao `error` com $n = B_{max}$, que passa a ser permitido.

    Por CHCs, a segurança com $B_{max}$ está provada até $w = 8$ (o modelo passa no `verifica_modelo`), e com $w = 10$ o Spacer dá `sat` (alínea 2); a insegurança com $B_{max}+1$ está provada até $w = 8$. Com $w = 12$ o Spacer dá `unknown`; aí ficam a prova à mão (os dois sentidos) e o teste com o simulador, que dá `True` com $w = 12$.
    """)
    return


@app.cell
def _(RaizQuadrada, chcs_pre, spacer, verifica_modelo):
    # alínea 3, passo 3: seguro com B_max (sat), inseguro com B_max + 1 (unsat)
    for _W in [4, 6, 8]:
        _B = B_max(_W)
        _s1 = chcs_pre(RaizQuadrada(_W, _B, 'int'), com_pos=False)
        _r1, _t1, _m1 = spacer(_s1, timeout_ms=60000)
        _r2, _t2, _ = spacer(chcs_pre(RaizQuadrada(_W, _B + 1, 'int'), com_pos=False), timeout_ms=60000)
        _ok = '' if _m1 is None else f", modelo verificado: {verifica_modelo(_s1, _m1)}"
        print(f"W = {_W}:  B = {_B} -> {_r1} ({_t1}s{_ok})   B + 1 = {_B + 1} -> {_r2} ({_t2}s)")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### O traço até ao erro

    O traço é obtido com BMC sobre o próprio CFA, como o `gera_traco` da ficha 7: o `traco_cfa` procura uma sequência de $k$ passos que começa em `system`, acaba em `error`, e em que cada passo é um ramo $(a, b, g)$ com $\mathsf{T}_a(X_i, X_{i+1}) \land g(X_{i+1})$. Vai aumentando $k$ até encontrar uma.

    O `valida_traco` confirma, com os valores concretos, que o traço é mesmo um traço do CFA: começa em `system`, acaba em `error`, e cada passo respeita a transição e a guarda de um ramo.

    Repara no último estado do traço em `BitVec`: aparece $s = 0$. Não é um engano: em 4 bits, $9 + 7 = 16$ dá a volta para $0$. É exatamente o overflow que o teste $s' <_u t'$ deteta ($0 < 7$). Em `Int` o mesmo estado aparece com $s = 16$. No estado `system` o $n$ aparece com um valor qualquer, porque é antes do *havoc*.
    """)
    return


@app.cell
def _(z3):
    # alínea 3, passo 3: traço do CFA até error (BMC sobre o CFA, como o gera_traco da ficha 7)
    # cada passo é um ramo (a, b, g): T_a(X_i, X_{i+1}) ∧ g(X_{i+1}), e o local passa de a para b
    def traco_cfa(cfa, K):
        locais = cfa.locais
        for k in range(1, K + 1):
            X = [cfa.declare(f'_{i}') for i in range(k + 1)]
            loc = [z3.Int(f'loc_{i}') for i in range(k + 1)]
            s = z3.Solver()
            s.add(loc[0] == locais.index('system'))
            for i in range(k):
                s.add(z3.Or([z3.And(loc[i] == locais.index(a), loc[i + 1] == locais.index(b),
                                    cfa.T(a, X[i], X[i + 1]), g(X[i + 1]))
                             for a, b, g in cfa.ramos()]))
            s.add(loc[k] == locais.index('error'))
            if s.check() == z3.sat:
                m = s.model()
                return [(locais[m.eval(loc[i]).as_long()],
                         {v: m.eval(X[i][v], model_completion=True) for v in X[i]})
                        for i in range(k + 1)]
        return None

    # confirma que o traço é um traço do CFA: começa em system, acaba em error,
    # e cada passo respeita a guarda e a transição de um ramo
    def valida_traco(cfa, traco):
        if traco[0][0] != 'system' or traco[-1][0] != 'error':
            return False
        for (a, x), (b, y) in zip(traco, traco[1:]):
            passos = [cfa.T(a, x, y) for o, d, g in cfa.ramos() if o == a and d == b]
            guardas = [g(y) for o, d, g in cfa.ramos() if o == a and d == b]
            if not passos or not z3.is_true(z3.simplify(z3.And(passos[0], guardas[0]))):
                return False
        return True

    return traco_cfa, valida_traco


@app.cell
def _(RaizQuadrada, traco_cfa, valida_traco):
    # traço do contra-exemplo com B_max + 1, nos dois tipos
    for _W, _tipo in [(4, 'int'), (4, 'bv'), (6, 'int')]:
        _cfa = RaizQuadrada(_W, B_max(_W) + 1, _tipo)
        _tr = traco_cfa(_cfa, 20)
        print(f"{_tipo} W = {_W}, B = {B_max(_W) + 1}: traço válido = {valida_traco(_cfa, _tr)}")
        for _l, _x in _tr:
            print(f"   {_l:6}  n={_x['n']}  r={_x['r']}  s={_x['s']}  t={_x['t']}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 4: terminação

    Usamos a função de *ranking*
    $$\rho(X) = n - s + 1$$

    e provamos que, em todo o estado alcançável do `loop` em que a guarda $s \le n$ é verdadeira:

    1. $\rho(X) \ge 0$: com $s \le n$ temos $\rho \ge 1$;
    2. depois de uma volta, $\rho(X') < \rho(X)$: o $s$ passa a $s + t + 2$ e, como $t = 2r + 1 \ge 1$, o $s$ sobe e o $\rho$ desce.

    **Como está codificado em CHCs.** Reaproveitamos o sistema pré da alínea 2, tiramos-lhe o objetivo de segurança $P_\mathsf{error} \to \bot$ e juntamos-lhe duas cláusulas objetivo:

    $$P_\mathsf{loop}(X) \land s \le n \;\to\; \rho(X) \ge 0$$
    $$P_\mathsf{loop}(X) \land s \le n \land \mathsf{T}_\mathsf{body}(X,X') \land \neg\,\mathsf{overflow}(X') \;\to\; \rho(X') < \rho(X)$$

    O $P_\mathsf{loop}$ representa os estados alcançáveis do `loop`, por isso não é preciso escrever o invariante à mão: o Spacer encontra um que torne as duas condições verdadeiras. A guarda, a transição e o overflow vêm dos mesmos `ramos()` e `T()` da alínea 1.

    Corremos com $B = 2^w$, ou seja, todos os inputs de $w$ bits, e sem o objetivo de segurança, porque acabar em `error` também é terminar. Se o deixássemos, o sistema só teria modelo com $B \le B_{max}$, e só provaríamos a terminação para os inputs seguros. Usamos `Int`: em `BitVec` a condição $\rho \ge 0$ não faz sentido, porque a subtração $n - s$ dá a volta. Para $w = 4, 6, 8$ o Spacer dá `sat` e o modelo passa no `verifica_modelo`.

    O modelo do Spacer para $P_\mathsf{loop}$ é equivalente a $t \ge 1$ (aparece como `Or(Not(t <= 0), Exists(...))`, e o `Exists` já implica $t \ge 3$). É uma consequência da parte linear do invariante $I$ da alínea 3 ($t = 2r + 1$ com $r \ge 0$ dá $t \ge 1$). O Spacer encontrou só o que precisava para o $\rho$ descer.

    A terminação resolve-se em menos de um décimo de segundo, enquanto a segurança com $w = 12$ dá `unknown`. A dificuldade não está no programa, está no invariante que cada propriedade exige.

    **Porque é que isto garante a terminação.**

    1. **Estrutura do CFA.** O único ciclo é `loop` → `body` → `loop`. O `system` só é visitado no início, e o `stop` e o `error` não têm ramos a sair. Por isso, uma execução infinita teria de dar infinitas voltas a esse ciclo.
    2. **O que o modelo garante.** O $P_\mathsf{loop}$ contém todos os estados alcançáveis do `loop`, para qualquer $0 \le n < 2^w$. Em cada um deles em que se entra no `body` temos $\rho \ge 0$, e, se a volta não der overflow, o $\rho$ do estado seguinte no `loop` é estritamente menor. Se a volta der overflow, a execução vai para `error` e para.
    3. **Conclusão.** Uma execução infinita daria uma sequência infinita, estritamente decrescente, de inteiros não negativos, o que é impossível. Logo toda a execução, para qualquer input de $w$ bits, chega ao `stop` ou ao `error` num número finito de passos (no máximo $\rho$ inicial $= n$ voltas).

    Não precisámos do *look-ahead* da ficha 8, porque este $\rho$ já desce em todas as voltas.
    """)
    return


@app.cell
def _(RaizQuadrada, chcs_pre, spacer, verifica_modelo, z3):
    # alínea 4: terminação com uma função de ranking codificada em CHCs
    def rho(st):
        # função de ranking: rho = n - s + 1
        return st['n'] - st['s'] + 1

    def chcs_terminacao(cfa):
        # parte do sistema pré da alínea 2 e junta as duas condições do ranking
        sis = chcs_pre(cfa, com_pos=False)
        # tira o objetivo de segurança (P_error -> False): acabar em error também é terminar;
        # a regra do ramo body -> error fica
        sis['clausulas'] = [(nm, c) for nm, c in sis['clausulas'] if nm != 'objetivo: error']
        P = sis['pred']
        X, X_ = cfa.declare(''), cfa.declare('_')
        V = list(X.values())

        # a guarda do ciclo (loop -> body) e uma volta completa sem overflow (body -> loop)
        guarda = [g for a, b, g in cfa.ramos() if (a, b) == ('loop', 'body')][0]
        sem_overflow = [g for a, b, g in cfa.ramos() if (a, b) == ('body', 'loop')][0]
        volta = z3.And(cfa.T('body', X, X_), sem_overflow(X_))

        sis['clausulas'] += [
            ('ranking: rho >= 0',  z3.Implies(z3.And(P['loop'](*V), guarda(X)), rho(X) >= 0)),
            ('ranking: rho desce', z3.Implies(z3.And(P['loop'](*V), guarda(X), volta), rho(X_) < rho(X))),
        ]
        return sis

    # B = 2^w: todos os inputs de w bits (em Int, porque em BitVec a subtração do rho dá a volta)
    for _W in [4, 6, 8]:
        _sis = chcs_terminacao(RaizQuadrada(_W, 2**_W, 'int'))
        _r, _dt, _m = spacer(_sis, timeout_ms=10000)
        _ok = '' if _m is None else f", modelo verificado: {verifica_modelo(_sis, _m)}"
        print(f"W = {_W}, B = {2**_W}: {_r} ({_dt}s{_ok})")
        if _m is not None:
            print('   P_loop:', _m.eval(_sis['pred']['loop'](*_sis['V'])))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Conclusão

    - O CFA com 5 locais descreve o programa, e a mesma classe serve as quatro alíneas, em `Int` e em `BitVec`.
    - A *weakest pre-condition* desdobrada prova a segurança até um número limitado de voltas; as CHCs com o Spacer provam-na sem limite.
    - O Spacer é rápido com $w$ pequeno, mas tem limites claros: em `BitVec` só prova a segurança com $w = 4$, em `Int` até $w = 10$, e com a pós-condição (não linear) não responde em `Int`.
    - O maior input seguro é $B_{max}(w) = (2^{w/2} - 1)^2$. Provámo-lo para qualquer $w$ par com o invariante do ciclo, e confirmámo-lo com o Spacer, com a execução direta e com um traço concreto do CFA.
    - O programa termina sempre, pela função de *ranking* $\rho = n - s + 1$.

    **O que ficou de fora:** as extensões opcionais ($w = 32$ ou $64$, e a variante com sinal).

    ## Utilização de ferramentas de IA

    No desenvolvimento deste trabalho usámos modelos de linguagem como apoio: para esclarecer dúvidas sobre a matéria, para nos guiar na organização do código e para rever a redação. As decisões de modelação e a validação dos resultados foram verificadas por nós, e todos os resultados apresentados foram obtidos ao correr este notebook.

    Conversa que serviu de apoio:

    - Claude (Anthropic): <https://claude.ai/share/b6854d0a-0ebc-4195-966b-a2719253d4c3>
    """)
    return


if __name__ == "__main__":
    app.run()
