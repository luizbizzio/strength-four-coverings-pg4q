#!/usr/bin/env python3
"""Exact checks of the arithmetic in main.tex (version 1.0.0), for q = 3, ..., 60.

MIT licence. Only the Python standard library. Only integers and fractions.
Usage: python check_draft.py [main.tex]

The tables are read from main.tex (between the lines "% CHECK ... begin/end")
and compared with values that are computed here.

What this program does NOT check:
  * It does not prove anything. The identities are tested for q = 3..60 only.
  * It does not check the combinatorial arguments: regularity, the recovery of
    the plane, the overlap lemma, the charging rule, the counts of cores and
    transfers, the spectral lemma, the compression argument. It checks only
    the numbers that these arguments use.
  * It does not construct or search for any covering.
  * It does not check the proof of C(120,40,4) >= 121 in the cited paper. For
    that section it checks only a few numbers, and the number of 27 lists.
  * It does not check the row argument of the end for point deletion. It
    checks only its numbers: the row sum, the bound q + 4 - q^2 < 0 and the
    value of d_p at X = 0.
  * It does not check the names in the table of Lean statements, and it does
    not run Lean. The text checks only look for fixed strings in main.tex.
"""
import re
import sys
from fractions import Fraction as Fr
from math import comb

TEX = sys.argv[1] if len(sys.argv) > 1 else "main.tex"
text = open(TEX, encoding="utf-8").read()
QS = range(3, 61)
count = {}
failed = []


def ok(part, cond, info=""):
    count[part] = count.get(part, 0) + 1
    if not cond:
        failed.append((part, info))


def rows(name):
    body = re.search(r"% CHECK " + name + r" begin\n(.*?)% CHECK " + name + " end",
                     text, re.S).group(1)
    body = body.replace("\\midrule", "").replace("\\toprule", "")
    return [[c.strip().replace("$", "") for c in line.split("&")]
            for line in body.split("\\\\") if line.strip()]


def ceil(a, b):
    return -(-a // b)


class P:
    """Parameters of the paper."""
    def __init__(s, q, e):
        s.q, s.e = q, e
        s.Q, s.l, s.n = q*q, q + 1, q*q + q + 1
        s.k = q*s.n + e
        s.v, s.r = q*s.k, q*s.n + 1
        s.b = q*s.r
        s.mu = comb(s.l, 2)
        s.F = Fr(s.v*(s.n - 1 + e), 2)
        s.rho = s.n if e else 1 - q**3
        s.kappa = s.l**2 if e else -q**3
        s.beta = 0 if e else -q**3 - 3*q*q
        s.gamma = s.n*(s.n + 1) if e else 2*q**4 + 2*q**3 + 3*q*q - 2*q - 1
        s.alpha = 2*s.n if e else 4*s.Q
        s.J0 = (s.mu - 1)*s.alpha


def best_tail(total, cap):
    """Largest sum of squares of integers in 0..cap with the given sum."""
    return (total//cap)*cap*cap + (total % cap)**2


def omission_lists(X, parts, top=None):
    """Nonincreasing lists of `parts` nonnegative integers with sum X."""
    top = X if top is None else top
    if parts == 0:
        if X == 0:
            yield ()
        return
    for a in range(min(X, top), -1, -1):
        for rest in omission_lists(X - a, parts - 1, a):
            yield (a,) + rest


# ---------------------------------------------------------------- parameters
for q in QS:
    for e in (0, 1):
        p = P(q, e)
        Q, l, n, k, v, r, b = p.Q, p.l, p.n, p.k, p.v, p.r, p.b
        A = "parameters and regularity"
        ok(A, k == q**3 + q*q + q + e and v == (b if e else b - q), (q, e))
        ok(A, b == q**4 + q**3 + q*q + q and n - 1 == q*l and k == l*k - v)
        ok(A, v - 3 == q*(k - 3) + 3*(q - 1))
        ok(A, (v - 2)*l == (n - 1)*(k - 2) + 2*(q - 1)*l)
        ok(A, (v - 1)*n == q*n*(k - 1) + (q - 1)*n)
        ok(A, 3*(q-1) <= k-3 and 2*(q-1)*l <= k-2 and (q-1)*n <= k-1)
        x = 1
        for i in (3, 2, 1, 0):
            x = ceil((v - i)*x, k - i)
        ok(A, x == b, (q, e))
        ok(A, v*r == b*k and r*(k - 1) - n*(v - 1) == n - 1 + e)
        ok(A, n*k - l*v == k)

        A = "matrix and second moment"
        ok(A, r - n == q**3 and k - n == q**3 - 1 + e)
        ok(A, k*(r - 1) - n*(b - 1) == p.rho and (e or p.rho == n - k))
        ok(A, q**3 + n - 1 + e == k and q**3 > n)
        Lam = (n-1)*k*(k-1) - (2*n-1)*k*(r-1) + (b-1)*n*n
        ok(A, Lam == (-n*n if e else q**3 - 1 - n*(n-1)))
        M = 2*n*p.F + b*Lam
        ok(A, M == (0 if e else q*l*n*(q**3 - Q - 1)), (q, e))

        A = "signed count"
        for d in range(-n, n + 2):
            s = n + d
            if e:
                ok(A, s*(s-1)*d == n*(n+1)*d + (2*n+d)*d*(d-1) and (2*n+d)*d*(d-1) >= 0)
            else:
                ok(A, s*(s-1)*d == (n-2)*s*d + s*d*(d+1) and s*d*(d+1) >= 0)
        if e:
            ok(A, b*p.rho == 2*p.F)
        else:
            ok(A, b*(q**3 - 1) == b*(q-1)*n and 2*p.F == q**3*l*n)
            D2 = q*(Q-1)*n*n
            ok(A, 2*p.F + M == D2 and r - l == Q*l)
            ok(A, -n*b*(q-1)*n + D2 == -q**3*(Q-1)*n*n)
            ok(A, Fr(-(n-2)*q**3*(Q-1)*n*n, 2) == p.beta*comb(v, 2) + p.gamma*p.F)
            ok(A, p.beta*(Q*n-1) + p.gamma*q*l == -(n-2)*n*q*(Q-1))

        A = "tight pairs"
        ok(A, l*Q*Q + v*l*(l-1) + (2*l-1)*k - n*n*(n-1) == p.kappa and k - l*Q == q + e)

        # a source: constraints X, tau that remain possible
        if e and q < 4:
            continue
        A = "sources"
        allowed = set()
        for X in range(0, q + 3):
            # For q > 10 and X >= 4 the bound (dp2) excludes the case at once.
            dp2 = p.kappa - 2*Q*X + X*X + (q+e+X)**2
            if q > 10 and X >= 4:
                ok(A, (dp2 < 0) if e else (dp2 <= p.beta), (q, e, X))
                continue
            for om in omission_lists(X, q - 1):
                gS = Q - (om[0] if om else 0)
                d = p.kappa - 2*Q*X + sum(a*a for a in om) + best_tail(q+e+X, gS)
                ok(A, d <= p.kappa - Q*X + (q+e)*gS)
                ok(A, d <= p.kappa - 2*Q*X + X*X + (q+e+X)**2)
                # e = 1: Lemma 6.3 is for every tight pair with d_p >= 0, which
                # includes the sources (d_p > 0); e = 0: the sources, d_p > beta.
                if (d >= 0) if e else (d > p.beta):
                    allowed.add((X, tuple(a for a in om if a), d))
        ok(A, p.kappa - Q*(q+3) + (q+e)*Q < (0 if e else p.beta + 1), ("X<=q+2", q, e))
        if e:
            top = {4: 3, 5: 2}.get(q, 1)
            ok(A, max(X for X, _, _ in allowed) <= top, (q, allowed))
            ok(A, all(len(o) <= 1 or (o == (1, 1) and q in (4, 5)) for _, o, _ in allowed))
            lim = {(4, 2): 14, (4, 3): 2, (5, 2): 4}
            for X, o, d in allowed:
                if o:
                    ok(A, d <= (6*l if min(o) == 1 else lim[(q, min(o))]), (q, o, d))
            Pi = lambda X: l*l + (l - Q)*X + X*X
            ok(A, Pi(q+2) == -(q+1)*(Q-2*q-7) and Pi(4) == -3*(Q-2*q-7))
            ok(A, Pi(3) == -2*Q+5*q+13 and Pi(2) == -Q+4*q+7 and 2*Pi(1) == 6*l)
            ok(A, Pi(2) <= 3*l and Pi(4) < 0 and Pi(q+2) < 0)
            ok(A, (q < 5 or Pi(3) < 0) and (q < 6 or Pi(2) < 0))
        else:
            for X, o, d in allowed:
                lam = Q - q**3 - d
                ok(A, lam >= 2*X*(Q-q-X) and p.beta == Q - q**3 - p.alpha)
            if q >= 4:
                ok(A, max(X for X, _, _ in allowed) <= 3, q)
                g = lambda X: 2*X*(Q-q-X) - 4*Q
                ok(A, g(4) == 4*(q-4)*(q+2) and g(q+2) == 2*(q-4)*(Q+2*q+2) + 8)
        Xmax = max(X for X, _, _ in allowed)
        ok(A, all((not o) or (o[0] <= q and min(o) <= 3) for _, o, _ in allowed))

        A = "plane and overlap"
        if q >= 4:
            ok(A, all(2*X + q + e <= Q - 2 for X in range(Xmax + 1)), (q, e))
        # all X, tau with X + tau <= Q - 2 for q <= 8; X <= q + 2 and three tau for q > 8
        for X in range(0, Q - 1 if q <= 8 else q + 3):
            for tau in ({0, 1, Q-2-X} if q > 8 else range(0, Q-1-X)):
                ok(A, k - l - tau > q**3 + e + X)
                ok(A, (v-l-tau) - q*(k-l) == Q - 1 - tau)
                if X == 0:
                    continue
                for a in range(1, min(q, X) + 1):
                    H = q + e + X + (q-2)*a
                    ok(A, a*(l-a) == q + (a-1)*(q-a) >= q)
                    ok(A, a*(l-a)*(Q-tau) > H, (q, e, X, tau, a))
                    ok(A, k - l - tau + 1 > 2*n)
        ok(A, k - n + 4 == 2*n + (q-3)*n + 4 + e)

        if e:
            A = "row ending, point"
            # pi_i = sum over z in B_i of (q + g_z) - n(n-1) = qk - n(n-1) + sum_{B_i} g_z
            ok(A, q*k - n*(n-1) == -l*Q, q)
            # tight pair: sum of all g_z is k, so pi_i = l - sum_{z not in B_i} g_z
            ok(A, q*k - n*(n-1) + k == l, q)
            ok(A, l - (Q - 3) == q + 4 - Q < 0, q)
            ok(A, Xmax <= 3, (q, Xmax))
            for X, o, d in allowed:
                for a in o:          # an omitted selected point w has a_w <= X
                    ok(A, a <= X <= 3 and l - (Q - a) < 0, (q, X, o))
                if X == 0:           # (dp) with X = 0: d_p = kappa + sum g_z^2
                    ok(A, d >= p.kappa == l*l > 0 and d > p.beta, (q, d))
            ok(A, p.kappa == l*l and p.beta == 0)

        A = "cores and transfers"
        ok(A, l*(r-n) == l*q**3 == b - n + 1)
        ok(A, k*l - n*n == -n + e*l and n - l == Q)
        for u in range(2, l + 1):
            ok(A, u*n + (k-u)*l + q + e - n*n == (u-1)*Q - 1 + e*(q+2))
        if e:
            ok(A, 2*l*l > 2*n)
        if q >= 4:
            ok(A, n - 7 - (2*q+5) == (q-4)*(q+3) + 1 > 0 and l+q+e+Xmax <= 2*q+5)

# ---------------------------------------------------------------- line, q >= 3
three = rows("three")
for q in QS:
    p = P(q, 0)
    Q, l, n, k, v = p.Q, p.l, p.n, p.k, p.v
    A = "line deletion"
    ok(A, p.gamma == p.J0 + 6*Q - 2 + (q-1)**2)
    ok(A, p.beta + p.gamma == Q - q**3 + 2*(Q-1) + p.J0 + (q-1)**2)
    if q >= 4:
        ok(A, all(2*X*(Q-q-X) >= 2*(Q-q-1) for X in (1, 2, 3)))
        ok(A, Fr(4*Q - 2*(Q-q-1), 2) == n)
        ok(A, 4*(Fr(n, 2) - l) >= n - 1 and 5*(Fr(n, 2) - l) > n - 1)
    ok(A, 2*q < 2*(Q-q) and Q - q >= 6 and k > q and Fr(k, p.b) > Fr(1, l))
    H0 = lambda f: l*(p.beta + p.gamma*f - n*(n+f)) + (n+1)**2
    R0 = lambda f: (Q-3)*H0(f) - l*n*(k - 2*Q + (k-2)*f)
    poly = [H0(1) - l*(q-1)*n, H0(2) - l*p.J0, R0(2),
            R0(3) - l*(Q-3)*p.J0, R0(6) - 3*l*(Q-3)*p.J0,
            2*(R0(3)-R0(2)) - l*(Q-3)*p.J0]
    for row, val in zip(rows("rows"), poly):
        co = [int(c) for c in row[1].split(",")]
        ok("table of six polynomials", min(co) > 0 and
           sum(c*(q-3)**i for i, c in enumerate(co)) == val, (q, row[0]))
    # core count: every f and c allowed by the inequality satisfies c <= f/2
    for f in range(Q - q, n):
        t = Fr(n*n, n + f) - l
        for c in range(2, 10):
            if c*t <= n - 1:
                ok(A, 2*c <= f, (q, f, c))
    # excess at least 2, directly
    for f in range(1, n):
        D = n*(n+f) - Fr(k*(n+f)**2, p.b)
        jt = Fr(n*(k - 2*Q + (k-2)*f), Q-3)
        room = p.beta + p.gamma*f - D
        ok(A, room > Fr(H0(f), l))
        if f == 2:
            ok(A, room > p.J0 and room > jt)
        elif 3 <= f <= 5:
            ok(A, room > p.J0 + jt)
        elif f >= 6:
            ok(A, room > (f//2)*p.J0 + jt)
    for u in range(2, l + 1):
        for p0 in range(comb(u, 2), p.mu + 1):
            j = 4*Q*(Fr(p.mu, p0) - 1)
            ok(A, Q - q**3 + 2*((u-1)*Q - 1) + j < p.beta + p.gamma, (q, u, p0))
    if q >= 4:
        ok(A, (q-1)*n < Fr(H0(1), l))

# table for q = 3, computed from all tails
q3 = P(3, 0)
found = {}
for X in range(0, 6):
    for om in omission_lists(X, 2):
        a2, a1 = om
        def tails(total, cap):
            if total == 0:
                yield ()
                return
            for g in range(min(total, cap), 0, -1):
                for t in tails(total - g, g):
                    yield (g,) + t
        for t in tails(3 + X, 9 - a2):
            d = q3.kappa - 18*X + a1*a1 + a2*a2 + sum(g*g for g in t)
            if d > q3.beta:
                lam = 9 - 27 - d
                T, L = found.get((a1, a2), (0, 99))
                found[(a1, a2)] = (max(T, len(t)), min(L, lam))
A = "table of sources, q = 3"
heads = [tuple(map(int, c.strip("()").split(","))) for c in three[0][1:]]
ok(A, set(heads) == set(found), (heads, sorted(found)))
for i, h in enumerate(heads, 1):
    X, T, L = (int(three[j][i]) for j in (1, 2, 3))
    ok(A, X == sum(h) and found[h][0] <= T and found[h][1] >= L and X + T <= 7, h)
    ok(A, h == (0, 0) or L >= 10)
    if (T, L) != found[h]:
        print("note: at", h, "the table has", (T, L), "and the exact extremes are", found[h])
A = "table of transfers, q = 3"
for h, tail, num, one, tot in rows("trans"):
    h, tail, one, tot = int(h), int(tail), int(one), int(tot)
    ok(A, tail == max(3 + X for (a, c) in heads for X in [a + c]
                      if X and min(z for z in (a, c) if z) == h), h)
    N = 2 + tail//(5 - h)
    ok(A, num.endswith("=%d" % N), num)
    L = min(int(three[3][i]) for i, (a, c) in enumerate(heads, 1)
            if a + c and min(z for z in (a, c) if z) >= h)
    ok(A, one == (36 - L)//2 and tot == N*one < 49, (h, one, tot))
p = q3
ok(A, 4*(p.beta + p.gamma - 13*14) + 196 == 4*49)

# ---------------------------------------------------------------- point, q >= 4
for q in QS:
    if q < 4:
        continue
    p = P(q, 1)
    Q, l, n, k, v = p.Q, p.l, p.n, p.k, p.v
    A = "point deletion"
    ok(A, 3*n - 7*(2*q+1) == (q-4)*(3*q+1) >= 0)
    ok(A, Fr(n - (2*q+1)) / (Fr(n, 2) - (2*q+1)) <= 8)
    ok(A, p.J0 == n*(Q+q-2) < n*n and k - 2*Q < q*n and k - 2 < q*n)
    ok(A, Q - 3 >= 13 and Q - q >= 12 and Q - q - 3 >= 9)
    for eta in range(0, n + 1):
        ok(A, -eta*l*q + q*(1 + q*eta) == q*(1 - eta))
    for f in range(2, n + 1):
        jt = Fr(3*l*(k - 2*Q + (k-2)*f), Q-3)
        ok(A, jt < Fr(3*n*n*(f+1), 13))
        room = p.gamma*f - n*(n+f)
        ok(A, room >= n*n*(f-1))
        ok(A, jt < room and p.J0 < room)
        if f >= Q - q - 3:
            ok(A, p.J0 + jt < room)
        if f >= Q - q:
            ok(A, 8*p.J0 + jt < room)
    ok(A, 4*n + 2*n*(p.mu - 1) == p.gamma)
    for u in range(2, l + 1):
        for p0 in range(max(2, comb(u, 2)), p.mu + 1):
            ok(A, 2*n + 2*(n + (u-2)*Q) + 2*n*(Fr(p.mu, p0) - 1) < p.gamma, (q, u, p0))
    if q >= 6:
        D = 6*l + 2*Q
        phi, th = Fr(D, n-1), Fr(n*(n-3), n+1)
        ok(A, phi < 4 < th and 2*Q + 6*l < 4*n and 3*l*(q-1) < 3*n)
        ok(A, (n-6)**2 - 8*n == (n-2)*(n-18) > 0)
        # d_p + j_p < gamma, exactly: 4sm(n^2-phi^2) < (gamma - j - (s-m)phi)^2
        rest = p.gamma - 3*l*(q-1) - (n-3)*phi
        ok(A, rest > 0 and rest**2 > 8*(n-1)*(n*n - phi*phi))
    A = "end of the proof, point"
    ok(A, v - 1 == Q*n + q - 1 > p.mu*n and p.mu < Q)

src = {(4, 1): 30, (4, 2): 14, (4, 3): 2, (5, 1): 36, (5, 2): 4}
DU = {}
A = "tables for q = 4 and q = 5"
for case, dI, pi, dW, tot in rows("DU"):
    q, h = map(int, case.strip("()").split(","))
    dI, pi, dW, tot = map(int, (dI, pi, dW, tot))
    n = P(q, 1).n
    ok(A, dI == src[(q, h)], case)
    ok(A, pi == 2*h*(2 if h == 1 else 1)*q*q, case)
    ok(A, dW == (0 if h == 1 else n*h) and tot == dI + pi + dW, case)
    DU[(q, h)] = tot
for case, sm, phi, th, b0, G, j, gam in rows("comp"):
    q, h = map(int, case.strip("()").split(","))
    s, m = map(int, sm.strip("()").split(","))
    p = P(q, 1)
    n = p.n
    phi, th, G, b0, j, gam = Fr(phi), Fr(th), Fr(G), int(b0), int(j), int(gam)
    ok(A, s == n - h and m == h + 1 and gam == p.gamma, case)
    ok(A, phi == Fr(DU[(q, h)], s) and th == Fr(n*(s-m), s+m) and phi < th, case)
    ok(A, G == (b0 - (s-m)*phi)**2 - 4*s*m*(n*n - phi*phi) > 0, (case, G))
    ok(A, b0 > (s-m)*phi and b0 + j < gam, case)
    ok(A, j == (q-1)*max(d for (a, c), d in src.items() if a == q and c >= h)//2, case)

# ---------------------------------------------------------------- other numbers
A = "table of values"
for row in rows("values"):
    q, v1, k1, v0, k0, c = map(int, row)
    a, z = P(q, 1), P(q, 0)
    ok(A, (v1, k1, v0, k0) == (a.v, a.k, z.v, z.k) and c == a.b + 1 == z.b + 1, q)
p = P(3, 0)
ok(A, (p.beta, p.gamma, p.F) == (-54, 236, 702))
ok(A, p.beta*comb(117, 2) + 236*702 == -200772)

A = "partition remark"
for q in QS:
    p = P(q, 0)
    n, r = p.n, p.r
    ok(A, q*(q*q-1)*n*n - q*r*(q-1)*n == q*(q-1)*n*(n-1) and q*p.k == p.v)
ok(A, 3 + 1521 + 5616 == comb(120, 2) and 3*13 + 1521 == 120*26//2)

A = "summary of point deletion, q = 3"
p = P(3, 1)
ok(A, (p.v, p.b, p.k, p.r, p.n, p.l, p.gamma, p.F) == (120, 120, 40, 40, 13, 4, 182, 780))
ok(A, comb(120, 2) - 780 == 6360 and 5*780 == 3900 and p.k - 2*9 == 22)
ok(A, 4*81 - 16 - 2*81 == 146)
ok(A, (16 - 5*3 + 9, 16 - 5*4 + 16) == (10, 12))


def lists(total, cap):
    if total == 0:
        yield ()
        return
    for g in range(min(total, cap), 0, -1):
        for t in lists(total - g, g):
            yield (g,) + t


good = [t for t in lists(22, 9) if sum(g*g for g in t) >= 146]
ok(A, len(good) == 27, len(good))

A = "comparison with the literature"
for q in QS:
    for e in (0, 1):
        p = P(q, e)
        n, r = p.n, p.r
        ok(A, Fr(p.b, r) == q == Fr(p.v, p.k) and Fr(r-1, n) == q)
        ok(A, q + Fr(1, r) - Fr(r-n, r*(r-1)*n) > q)
        ok(A, Fr(1, r) - Fr(1, q**8) > 0 and r + q**4 == p.b + 1)
        ok(A, Fr(r*(r-1), n) + 1 == p.b + 1)
        ok(A, ceil(p.v*(r+1), p.k+1) <= p.b)
        ok(A, p.k % q**3 == q*q + q + e != 0)

# ---------------------------------------------------------------- final text
A = "final text (1.0.0)"
def has(s):
    return s in text
ok(A, has(r"A tight pair $p$ is a \emph{source} if $d_p>\beta$."), "definition")
ok(A, not has(r"$d_p\ge0$ in the case $\eps=1$"), "old definition")
ok(A, has(r"let $p$ be a tight pair with $d_p\ge0$. Then $X\le3$"), "lemma 6.3")
ok(A, has(r"For $X>0$, the following bounds hold for $d_p$."), "lemma 6.3 end")
i = text.index(r"\label{sec:pointend}")
j = text.index(r"\subsection", i)
end = text[i:j]
ok(A, r"\todo" not in end, "box in 11.1")
ok(A, r"0\le\pi_i\le\ell-(Q-3)=q+4-q^2<0" in end and r"$d_p\ge\ell^2>0$" in end, "row bound")
for s in ("zero-valued", "value $0$", "shorter end", "We have not checked all these works",
          "deviations are nonnegative", "concentration lemma", "total excess identity",
          "strict source convention", "natively audited", "evidence index"):
    ok(A, not has(s), s)
ok(A, has("Neither of us has read these six papers in full."), "section 2")
ok(A, has(r"we know this paper through~\cite{HorsleySingh}."), "Horsley")
ok(A, not has("We have not read"), "old sentences")
ok(A, has(r"\url{https://github.com/luizbizzio/strength-four-coverings-pg4q}") and has(r"release \texttt{v1.0.0}")
   and has(r"\texttt{point/}") and has(r"\texttt{line/}"), "repository")
ok(A, has(r"\date{30 December 2026}") and text.startswith("% 30 December 2026.\n"), "date")
ok(A, not re.search(r"(?i)confidential|draft 3|not for distribution|open in this draft", text), "draft marks")
ok(A, r"\newcommand{\todo}" not in text and r"\todo" not in text, "todo macro")
ok(A, has("It also corrected comments in nine Lean files, without changing their code."), "section 17 comments")
ok(A, has("Astra~6.3 found the row argument"), "section 17")
ok(A, has("The same session also reviewed the later drafts and the files of the repository."), "section 17 review")
ok(A, r"Since all $\delta_{ij}$ are nonnegative" in end and
   r"\eqref{sumg} with $f_p=0$" in end and r"So $p$ is a source with $X=0$" in end, "11.1 wording")
ok(A, has(r"For every name in Table~\ref{tab:lean}, the axioms were printed directly"), "axioms")
for s in (r"RowPointGlobal.C\_strength4\_lower\_expanded\_row",
          r"RowPointGlobal.C\_strength4\_exact\_all\_row"):
    ok(A, s in text.split("% CHECK names begin")[1].split("% CHECK names end")[0], s)
secs = [(m.start(), m.group(1) or "?") for m in
        re.finditer(r"\\section\{[^\n]*?(?:\\label\{([^}]*)\})?$", text, re.M)]
where = []
for m in re.finditer(r"\\todo\{", text):
    where.append([lab for pos, lab in secs if pos < m.start()][-1])
ok(A, where == [], where)
body = text[:text.index(r"\begin{thebibliography}")]
ok(A, not re.search(r"\b(new|newly|best|fastest)\b", body, re.I), "forbidden words")

# ---------------------------------------------------------------- report
print("Exact checks for q = 3..60")
for part, c in count.items():
    bad = [i for a, i in failed if a == part]
    print("  %-34s %7d checks, %s" % (part, c, "all correct" if not bad else "FAILED: %s" % bad[:5]))
print("Total: %d checks, %d failed." % (sum(count.values()), len(failed)))
print(__doc__[__doc__.index("What this program does NOT check"):].rstrip())
sys.exit(1 if failed else 0)
