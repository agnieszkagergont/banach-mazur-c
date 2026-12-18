"""Exact symbolic checks for the two branches of Section 5.3."""
from sympy import Rational as R, sqrt, symbols, simplify, expand

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

b = sqrt(3)
t = 2+b
W = b/3
a = 1-W
p, e = symbols("p e", real=True)
V = 2+e
D = e+2*p


def equal(left, right):
    delta = simplify(expand(left-right))
    if delta != 0:
        raise ArithmeticError(delta)


equal((t-1)/(t+1), W)
equal(t*(t-3), t-1)
equal((2*b-1)/(t-a-1), R(3,2)-b/4)
assert R(3,2)-b/4 < 4/t
equal(4-(t-1)*4/t, 4/t)
equal(a*W, (b-1)/3)
equal(p*(2-(t-1)*D/V), (1-b)*p+2*(1+b)*p*(1-p)/V)
equal(2*(1+b)*a*W, R(4,3))
equal(4/(3*(2+e))-(2-e)/3, e**2/(3*(2+e)))
equal((1-b)*(b-e)+2-e, (b-e)-1+(b-1)*e)
equal(2*W-4/t, a*(3*b-5))
assert 0 < 3*b-5 < R(1,5)
assert t-1-a < R(5,2)
assert W/2 < a and 3*(1+a) > t
G = (1-b)*p+(2-e)/3-(t-1)*(b-p-2*V/t)
equal(G, (11*b-19+(6*b-10)*e)/3 + 2*(p-W+e/2))
assert 11*b-19 > 0 and 6*b-10 > 0
print("OK: exact scalar identities and comparisons for Section 5.3")
