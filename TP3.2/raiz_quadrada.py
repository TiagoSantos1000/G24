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


@app.cell
def _(RaizQuadrada, time):
    # contraste: o seguro_ate (alínea 1) encontra a falha em BitVec onde o Spacer dá unknown
    _t0 = time.time()
    _res = RaizQuadrada(6, 50, 'bv').seguro_ate(8)
    print(f"seguro_ate em bv W=6 B=50: {_res}, {round(time.time() - _t0, 2)} s")
    return


@app.cell
def _(RaizQuadrada, z3):
    # alínea 3, passo 1: o invariante do ciclo
    _cfa = RaizQuadrada(4, 9, 'int')
    _st = _cfa.declare('')
    _n, _r, _s, _t = _st['n'], _st['r'], _st['s'], _st['t']

    _I = z3.And(_t == 2*_r + 1, _s == (_r + 1)*(_r + 1), _r*_r <= _n)

    print('início   :', _cfa.tautologia(z3.Implies(z3.And(0 <= _n, _r == 0, _s == 1, _t == 1), _I)))
    print('mantém-se:', _cfa.tautologia(z3.Implies(z3.And(_I, _s <= _n), _cfa.wp('body', _I, _st))))
    print('à saída  :', _cfa.tautologia(z3.Implies(z3.And(_I, _s > _n), _cfa.pos_condicao(_st))))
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


@app.cell
def _(RaizQuadrada, chcs_pre, spacer, verifica_modelo, z3):
    # alínea 4: terminação com uma função de ranking codificada em CHCs
    def rho(st):
        # função de ranking: rho = n - s + 1
        return st['n'] - st['s'] + 1

    def chcs_terminacao(cfa):
        # parte do sistema pré da alínea 2 (só segurança) e junta as duas condições do ranking
        sis = chcs_pre(cfa, com_pos=False)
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

    for _W in [4, 6, 8]:
        _sis = chcs_terminacao(RaizQuadrada(_W, B_max(_W), 'int'))
        _r, _dt, _m = spacer(_sis, timeout_ms=10000)
        _ok = '' if _m is None else f", modelo verificado: {verifica_modelo(_sis, _m)}"
        print(f"W = {_W}, B = {B_max(_W)}: {_r} ({_dt}s{_ok})")
    return


if __name__ == "__main__":
    app.run()
