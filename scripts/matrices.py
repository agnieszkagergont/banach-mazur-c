"""Check the isomorphism formulas on finite truncations.

The two matrix products and the maximum absolute row sums are computed
symbolically. Convergence and the general lower bounds require proofs.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
from itertools import product
from functools import lru_cache
import sympy as sp

t, n, b, x, q, beta, V = sp.symbols("t n b x q beta V")


def eq(A, B=0):
    v = sp.cancel(A - B)
    if v != 0:
        raise AssertionError(v)


p1 = t**2 - 2 * n * t - 2 * n + 3
p2 = t**2 - (2 * n + 3) * t + 2 * n + 4
p3 = (t - 1) ** 2 - 2 * n * t
q0 = t / (t - 1)
F = 1 / t + 2 / (t - b) + 2 * (n - 1) / (t - q0 + b / (t - 1))
eq(1 - 2 / (t + 1) - 2 * (n - 1) / (t - 1), p1 / ((t - 1) * (t + 1)))
eq(1 - F.subs(b, 0), p2 / (t * (t - 2)))
eq(F.subs(n,1+(t-3)*(t-2)/(2*(t-1)))-1,
   b*(b+t)*(t-1)/(t*(t-b)*(t*(t-2)+b)))
eq(1 - 1 / t - 2 * n / (t - 1), p3 / (t * (t - 1)))
D = 1 - (1 + (q - 2 * x) * beta) / t - 2 / (t - q + 2 * x) - 2 * (n - 1) / (t - q)
eq(
    t * (t - q) * D,
    p3 - (t - 1) * (q - 1) + 4 * t * x / (t - q + 2 * x) - (t - q) * (q - 2 * x) * beta,
)
eq((t - 1) / (t - q), 1 + (q - 1) / (t - q))
roots = [
    n + sp.sqrt((n - 1) * (n + 3)),
    (2 * n + 3 + sp.sqrt(4 * n**2 + 4 * n - 7)) / 2,
    n + 1 + sp.sqrt(n * (n + 2)),
]
for P, R in zip([p1, p2, p3], roots):
    eq(P.subs(t, R))
print("OK: symbolic identities")


# The word u describes a path in the j-th interval.
def example(height, k):
    r = roots[min(k, 3) - 1].subs(n, height)
    q = r / (r - 1)
    E = [
        (j, u)
        for j in range(k)
        for d in range(1, height + 1)
        for u in product((1, 2), repeat=d)
    ]
    inp = [(j, ()) for j in range(k)] + E
    if k >= 3:
        inp += ["Z"] + [("z", e) for e in E]
    out = (
        ["L"] + list(range(1, k)) + E
        if k <= 2
        else (["L"] + list(range(1, k + 1)) + [(s, e) for e in E for s in (1, -1)])
    )
    assert len(inp) == len(out)

    # The output coordinate L records the limit of the image.
    # It is a free parameter in the finite-dimensional model.
    def forward(f):
        g = {}
        if k == 1:
            g["L"] = f[0, ()]
        elif k == 2:
            g["L"] = q * (f[0, ()] + f[1, ()]) / 2
            g[1] = r * (f[0, ()] - f[1, ()]) / 2
        else:
            g["L"] = f["Z"]
            for j in range(k):
                g[j + 1] = r * f[j, ()]
        for e in E:
            j, u = e
            diff = f[e] - f[j, u[:-1]]
            if k <= 2:
                h = (
                    (r + 1 if len(u) == 1 else r - 1)
                    if k == 1
                    else (r if len(u) == 1 else r - q)
                ) / 2
                g[e] = g["L"] + h * diff
            else:
                for s in (1, -1):
                    g[s, e] = f["z", e] + s * (r - 1) * diff / 2
        return g

    def backward(g):
        f = {}
        if k == 1:
            f[0, ()] = g["L"]
        elif k == 2:
            for j in range(2):
                f[j, ()] = g["L"] / q + (-1) ** j * g[1] / r
        else:
            f["Z"] = g["L"]
            for j in range(k):
                f[j, ()] = g[j + 1] / r
        for e in E:
            j, u = e
            if k == 1:
                d = 2 * (g[e] - g["L"]) / (r + (1 if len(u) == 1 else -1))
            elif k == 2:
                d = 2 * (g[e] - g["L"]) / (r if len(u) == 1 else r - q)
            else:
                d = (g[1, e] - g[-1, e]) / (r - 1)
                f["z", e] = (g[1, e] + g[-1, e]) / 2
            f[e] = f[j, u[:-1]] + d
        return f

    @lru_cache(None)
    def clean(a):
        return sp.expand(sp.radsimp(sp.expand(a)))

    def matrix(keys1, keys2, op):
        identity = sp.eye(len(keys1), cls=sp.SparseMatrix)
        values = op({v: identity.row(i) for i, v in enumerate(keys1)})
        return sp.SparseMatrix.vstack(*(values[v] for v in keys2)).applyfunc(clean)

    A = matrix(inp, out, forward)
    B = matrix(out, inp, backward)
    for Y in (A * B, B * A):
        Z = Y - sp.eye(len(inp), cls=sp.SparseMatrix)
        assert all(clean(a) == 0 for a in Z.todok().values())
    for Y, expected in [(A, r), (B, sp.Integer(1))]:
        rows = [sp.S.Zero] * Y.rows
        for (i, _), a in Y.todok().items():
            rows[i] += abs(a)
        gaps = {clean(expected - a) for a in rows}
        assert 0 in gaps and all(d.is_nonnegative is True for d in gaps), gaps
    print(f"OK: n={height}, k={k}, size={len(inp)}, product={r}")


for _n in (2, 3, 4):
    for _k in (1, 2, 3, 4):
        example(_n, _k)

# Section 2.1, including the first two displayed pairs when k=3.
# Use N terms per sequence for the first k-1 sequences and (k-1)N
# terms for the last one. The final row records the output limit.
for _k in (3, 4, 6):
    v = 2+sp.sqrt(3)
    h = (v-1)/2
    q, N = _k-1, 3
    d = q+2*q*N+1
    A, B = sp.zeros(d), sp.zeros(d)
    A[-1, -1] = B[-1, -1] = 1
    for j in range(q):
        A[j, j] = v
        B[j, j] = 1/v
        for l in range(N):
            r = q*l+j
            a, b = q+2*r, q+2*r+1
            X, Z = q+r, q+q*N+r
            A[a, Z] = A[b, Z] = 1
            A[a, X], A[a, j] = h, -h
            A[b, X], A[b, j] = -h, h
            B[Z, a] = B[Z, b] = sp.Rational(1,2)
            B[X, a], B[X, b], B[X, j] = 1/(2*h), -1/(2*h), 1/v
    for C in (A*B, B*A):
        assert (C-sp.eye(d)).applyfunc(sp.simplify) == sp.zeros(d)
    for C, D in ((A,v),(B,sp.Integer(1))):
        gaps = [sp.simplify(D-sum(abs(y) for y in row)) for row in C.tolist()]
        assert 0 in gaps and all(y.is_nonnegative is True for y in gaps)
    print(f"OK: n=1, k={_k}, size={d}, product={v}")
