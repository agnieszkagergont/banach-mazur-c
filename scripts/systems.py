"""Remark 5.4. Check the printed systems of arXiv:2511.03435v2.

Use rational arithmetic, the sign of the derivatives and endpoint values.
The transcription of (A.3.4) retains the printed cancellation -y+y.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
import sympy as sp

R = sp.Rational
t = R(7, 2)
assert t < R(113, 32) and R(113, 32) - t == R(1, 32)
c = sp.Symbol("c", real=True)
s = (t + c) / 2
b = (t - c - 1) / c


def g(u, w):
    return 2 * (u - w) / (u - 1)


def eqs(k, x, y, z, a=0):
    p = g(t, 0) + z + a
    u = g(t, x) - x + y + z + a
    if k == 4:
        return [
            p,
            u,
            g(c, z) - z + x + y + a,
            g(s, z - (x + y) / 2) - z + x + y + a,
        ], b * (x + y) + z + a
    if k == 3:
        return [
            p,
            u,
            g(c, y) - y + x + z + a,
            g(s, y - (x + z) / 2) - y + y + z + a,
        ], b * x + y + z + a
    return [
        p,
        g(c, x) - x + y + z + a,
        g(s, x - (y + z) / 2) - x + y + z + a,
    ], x + y + z + a


def dec(f, left, right):
    v = sp.cancel(sp.diff(f, c))
    if v == 0:
        return
    n, d = sp.fraction(v)
    assert n.is_number and n < 0
    assert all(j < left or j > right for j in sp.solve(d, c)) and d.subs(c, left) > 0


cases = [
    (4, t / 2, R(19, 10), R(1, 2), R(1, 2), R(7, 10)),
    (3, R(19, 10), t - 1, R(1, 6), R(1, 2), R(1, 2)),
    (2, t - 1, t, R(1, 3), R(1, 3), R(1, 3)),
]
for k, left, right, x, y, z in cases:
    assert 0 <= x <= y <= z
    P, Q = eqs(k, x, y, z)
    for f in P + [Q]:
        dec(f, left, right)
    U = [f.subs(c, left) for f in P]
    L = Q.subs(c, right)
    assert max(U) <= t and L >= 1
    print("A." + str(k), left, right, U, L)
print("Feasibility checked throughout the three intervals.")
