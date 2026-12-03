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
    4. mostrar, com **BMC**, que a variante com regeneração do testemunho é insegura;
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

    return mo, z3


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
        # lista com os nomes das 3N variáveis: w0, c0, t0, w1, c1, t1, ...
        lista = []
        for i in range(N):
            for v in ["w", "c", "t"]:
                lista.append(f"{v}{i}")
        return lista

    def declare(N, k):
        # cria a k-ésima cópia do estado: um dicionário nome -> variável inteira do Z3
        # (k pode ser um número, como no TP2, ou um texto como "'" para X')
        s = {}
        for n in nomes(N):
            s[n] = z3.Int(f"{n}_{k}")
        return s

    return declare, nomes


@app.cell
def _(declare, nomes):
    _s0 = declare(2, 0)
    _s1 = declare(2, 1)
    print("nomes:", nomes(2))
    print("cópia 0:", _s0)
    print("cópia 1:", _s1)
    print("w0 na cópia 0:", _s0["w0"], "| w0 na cópia 1:", _s1["w0"])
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

    return erro, init


@app.cell
def _(declare, erro, init, nomes, z3):
    _N = 3
    _s = declare(_N, 0)

    # 1) init é satisfazível e mostra o estado inicial
    _solver = z3.Solver()
    _solver.add(init(_N, _s))
    print("init é satisfazível:", _solver.check())          # esperado: sat
    _m = _solver.model()
    print("estado inicial:", {n: _m.eval(_s[n]) for n in nomes(_N)})

    # 2) não existe outro estado inicial (o estado inicial é único)
    _solver.add(z3.Or([_s[n] != _m.eval(_s[n]) for n in nomes(_N)]))
    print("existe outro estado inicial:", _solver.check())  # esperado: unsat

    # 3) o sistema não começa num erro
    _solver = z3.Solver()
    _solver.add(init(_N, _s), erro(_N, _s))
    print("init ∧ erro:", _solver.check())                   # esperado: unsat

    # 4) a fórmula do erro, para ver os pares
    print("erro:", erro(_N, _s))
    return


if __name__ == "__main__":
    app.run()
