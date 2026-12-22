#!/usr/bin/env python3
"""Independent finite checks for:
'Deterministic NC Perfect Matching in Fixed-Degree r-Graphs and Maximal Paired Routing'.

Standard library only. Run:
    python3 -I -B -W error verify.py

Scope: exact small-instance checks of selected combinatorial identities,
algebraic rank bounds, deterministic packing primitives, local r-graph
reductions/lifts, and paired-routing/blocker constructions. Asymptotic
circuit depth, logspace uniformity, and large-order progress bounds are
proved analytically in the manuscript and are not established by this script.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt
from random import Random


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def edge(a, b):
    return (a, b) if a < b else (b, a)


def ring(n, offset=0, step=1):
    return [edge(offset + i, offset + (i + step) % n) for i in range(n)]


def petersen():
    return ring(5) + ring(5, 5, 2) + [(i, i + 5) for i in range(5)]


def prism(n):
    return ring(n) + ring(n, n) + [(i, i + n) for i in range(n)]


class Graph:
    def __init__(self, n, edges):
        self.n = n
        self.V = frozenset(range(n))
        self.E = tuple(edge(a, b) for a, b in edges)
        self.M = frozenset(range(len(self.E)))
        self.adj = [[] for _ in range(n)]
        for i, (a, b) in enumerate(self.E):
            check(0 <= a < b < n, 'loop or label', a, b, n)
            self.adj[a].append((b, i))
            self.adj[b].append((a, i))

    def bd(self, X):
        return frozenset(
            i for i, (a, b) in enumerate(self.E) if (a in X) != (b in X)
        )

    def components(self, vertices=None, drop=frozenset()):
        todo = set(self.V if vertices is None else vertices)
        out = []
        while todo:
            a = min(todo)
            todo.remove(a)
            seen = {a}
            stack = [a]
            while stack:
                for v, i in self.adj[stack.pop()]:
                    if i not in drop and v in todo:
                        todo.remove(v)
                        seen.add(v)
                        stack.append(v)
            out.append(frozenset(seen))
        return out

    def connected(self, drop=frozenset()):
        return len(self.components(drop=drop)) <= 1

    def is_matching(self, A, covered=None):
        X = self.V if covered is None else covered
        return (
            A <= self.M
            and 2 * len(A) == len(X)
            and frozenset(v for i in A for v in self.E[i]) == X
        )

    def matchings(self, V=None):
        X = self.V if V is None else frozenset(V)
        if not X:
            yield frozenset()
            return
        if len(X) % 2:
            return
        a = min(X)
        for b, i in self.adj[a]:
            if b in X:
                for h in self.matchings(X - {a, b}):
                    yield h | {i}

    def one(self, need=None):
        if need is None:
            return next(self.matchings(), None)
        A = next(self.matchings(self.V - set(self.E[need])), None)
        return None if A is None else A | {need}

    def cycles(self, limit, V=None, exact=False):
        X = self.V if V is None else V
        for a in sorted(X):
            S = [((a,), ())]
            while S:
                P, A = S.pop()
                for b, i in self.adj[P[-1]]:
                    if (
                        b == a
                        and len(P) >= 4
                        and not len(P) % 2
                        and P[1] < P[-1]
                    ):
                        if not exact or len(P) == limit:
                            yield P, A + (i,)
                    if len(P) < limit and b > a and b in X and b not in P:
                        S.append((P + (b,), A + (i,)))


def make(E):
    E = list(E)
    return Graph(1 + max(max(e) for e in E), E)


def shores(G, b=None):
    for mask in range(1, 1 << (G.n - 1)):
        X = frozenset(i + 1 for i in range(G.n - 1) if mask >> i & 1)
        F = G.bd(X)
        if b is None or len(F) == b:
            yield X, F


def opt_size(G, V=None):
    @lru_cache(None)
    def dp(S):
        if not S:
            return 0
        a = min(S, key=lambda x: len(G.adj[x]))
        best = dp(S - {a})
        for b, _ in G.adj[a]:
            if b in S:
                best = max(best, 1 + dp(S - {a, b}))
        return best

    k = dp(G.V if V is None else frozenset(V))
    dp.cache_clear()
    return k


# ---------------------------------------------------------------------------
# Suite 1: Deterministic pairwise-independent selection, residue cells & MIS
# ---------------------------------------------------------------------------

@lru_cache(None)
def cells(probs):
    lines = {(0, Fraction(0)), (0, Fraction(1))}
    for i, q in enumerate(probs):
        for j in range(i + 2):
            for d in (0, q):
                lines.add((-i, Fraction(j) + d))
    xvals = {Fraction(0), Fraction(1)}
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            x = (b - d) / (c - a)
            if 0 < x < 1 and 0 <= a * x + b <= 1:
                xvals.add(x)
    out = set()
    X = sorted(xvals)
    for a, b in zip(X, X[1:]):
        x = (a + b) / 2
        Z = sorted({u * x + v for u, v in lines if 0 <= u * x + v <= 1})
        for c, d in zip(Z, Z[1:]):
            y = (c + d) / 2
            out.add(tuple((y + i * x) % 1 < q for i, q in enumerate(probs)))
    return sorted(out)


def mark_batch(objects, b, I, C):
    p = Fraction(1, 4 * b * b)
    first = [[k for k, V in enumerate(objects) if i in V] for i in I]

    def score(rows, coeff):
        freq = [Counter(u for k in row for u in objects[k]) for row in rows]
        A = sum(coeff)
        for i, j in combinations(range(len(I)), 2):
            if coeff[i] and coeff[j]:
                z = sum(f * freq[j][u] for u, f in freq[i].items())
                A -= 2 * coeff[i] * coeff[j] * z / (len(rows[i]) * len(rows[j]))
        return A

    prior = score(first, [p] * len(I))
    check(prior >= p * len(I) / 2, 'batch bound')
    rows = first
    for pos in [-1] + list(range(len(objects).bit_length())):
        if pos == -1:
            proba = (p,) * len(I)
        else:
            proba = tuple(
                Fraction(sum(k >> pos & 1 for k in row), len(row))
                if row
                else Fraction(0)
                for row in rows
            )
        best = None
        for bits in cells(proba):
            if pos == -1:
                choice = [row if yes else [] for row, yes in zip(rows, bits)]
            else:
                choice = [
                    [k for k in row if (k >> pos & 1) == yes]
                    for row, yes in zip(rows, bits)
                ]
                check(
                    all(t or not s for t, s in zip(choice, rows)),
                    'zero conditional mass',
                )
            S = score(choice, [Fraction(bool(row)) for row in choice])
            if best is None or best[0] < S:
                best = S, choice
        check(best and best[0] >= prior, 'lost expectation')
        prior, rows = best
        C['conditional steps'] += 1
    check(all(len(x) <= 1 for x in rows), 'incomplete')
    picked = [r[0] for r in rows if r]
    kept = [
        k
        for i, k in enumerate(picked)
        if all(
            i == j or not objects[k] & objects[l]
            for j, l in enumerate(picked)
        )
    ]
    check(len(kept) >= prior > 0, 'bad score')
    return [objects[j] for j in kept]


def selection_and_mis_suite(C):
    rng = Random(143)
    for n in range(2, 7):
        objs = [
            frozenset(rng.sample(range(n), rng.randrange(1, min(n, 3) + 1)))
            for _ in range(16)
        ]
        objs += [objs[0], objs[1]]
        family = list(objs)
        b = max(map(len, family))
        used = set()
        while family:
            d = max(Counter(v for X in family for v in X).values())
            while True:
                freq = Counter(v for X in family for v in X)
                rows = sorted(v for v in freq if 2 * freq[v] >= d)
                if not rows:
                    break
                kept = mark_batch(family, b, rows, C)
                for X in kept:
                    check(not used & X and X in objs, 'disjoint')
                    used.update(X)
                family = [X for X in family if not used & X]
                C['proposal batches'] += 1
        check(all(used & X for X in objs), 'maximality')

    # Check the explicit-graph MIS estimator and deterministic round on all
    # labelled simple graphs of order 2..5.
    for n in range(2, 6):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            E = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            G = Graph(n, E)
            V_rem = set(G.V)
            indep = set()
            while V_rem:
                adj = {
                    v: sorted(w for w, _ in G.adj[v] if w in V_rem)
                    for v in V_rem
                }
                iso = {v for v in V_rem if not adj[v]}
                indep |= iso
                V_rem -= iso
                if not V_rem:
                    break
                deg = {v: len(adj[v]) for v in V_rem}
                nodes = sorted(V_rem)
                idx = {v: i for i, v in enumerate(nodes)}
                prio = {v: (deg[v], v) for v in nodes}
                probs = tuple(Fraction(1, 8 * deg[v]) for v in nodes)
                good = [
                    v
                    for v in nodes
                    if 3 * sum(deg[w] <= deg[v] for w in adj[v]) >= deg[v]
                ]
                check(
                    2 * sum(deg[v] for v in good)
                    > sum(deg[v] for v in nodes) // 2,
                    'good degree sum',
                )
                prefixes = {}
                for v in good:
                    low_nbrs = [w for w in adj[v] if deg[w] <= deg[v]]
                    pref, s = [], Fraction(0)
                    for w in low_nbrs:
                        pref.append(w)
                        s += probs[idx[w]]
                        if s >= Fraction(1, 24):
                            break
                    check(
                        Fraction(1, 24) <= s <= Fraction(1, 24) + Fraction(1, 8)
                    )
                    prefixes[v] = pref

                def estimator(bits):
                    total = 0
                    for v in good:
                        P = prefixes[v]
                        marked = [w for w in P if bits[idx[w]]]
                        val = len(marked)
                        val -= len(marked) * (len(marked) - 1) // 2
                        for w in marked:
                            for u in adj[w]:
                                if prio[u] > prio[w] and bits[idx[u]]:
                                    val -= 1
                        total += deg[v] * val
                    return total

                best_bits = max(cells(probs), key=estimator)
                check(estimator(best_bits) > 0, 'MIS estimator positive')
                surv = {
                    v
                    for v in nodes
                    if best_bits[idx[v]]
                    and all(
                        not best_bits[idx[w]]
                        for w in adj[v]
                        if prio[w] > prio[v]
                    )
                }
                check(surv, 'nonempty survivor set')
                indep |= surv
                nbrs = {w for v in surv for w in adj[v]}
                V_rem -= surv | nbrs
                C['MIS rounds'] += 1
            check(all(not (a in indep and b in indep) for a, b in G.E))
            check(
                all(
                    v in indep or any(w in indep for w, _ in G.adj[v])
                    for v in G.V
                )
            )
            C['MIS graphs'] += 1

    # Regression: exact common-denominator product score on the d=2048
    # prime-denominator instance (where the reduced denominator has 1,455 bits,
    # exceeding O(p) for 19-bit descriptions).
    d = 2048
    primes = [
        a
        for a in range(d // 2, d)
        if all(a % b for b in range(2, isqrt(a) + 1))
    ]
    check(len(primes) == 137, 'prime count in (1024, 2048)')
    desc_bits = sum(a + d - 1 for a in primes).bit_length()
    check(desc_bits == 19, 'description bit length')

    # Rows: for each prime a, row 2*k is x_a (count a) and row 2*k+1 is y_a
    # (count d). Element 2*k is x_a (counts a, 1) and element 2*k+1 is y_a
    # (counts 1, d).
    m_rows = 2 * len(primes)
    base_D = []
    elem_counts = []
    for k, a in enumerate(primes):
        base_D.extend([a, d])
        # (row_idx, count) pairs for element x_a and element y_a
        elem_counts.append(((2 * k, a), (2 * k + 1, 1)))
        elem_counts.append(((2 * k, 1), (2 * k + 1, d)))

    def product_score(active):
        D = [base_D[i] if active[i] else 1 for i in range(m_rows)]
        # Balanced-style prefix/suffix exclusion products (no division needed)
        pref = [1] * (m_rows + 1)
        for i in range(m_rows):
            pref[i + 1] = pref[i] * D[i]
        suff = [1] * (m_rows + 1)
        for i in range(m_rows - 1, -1, -1):
            suff[i] = suff[i + 1] * D[i]
        P_all = pref[m_rows]
        E = [pref[i] * suff[i + 1] for i in range(m_rows)]
        Q = P_all * P_all
        num = Q * sum(active)
        for pairs in elem_counts:
            s1 = 0
            s2 = 0
            for idx_r, c_rv in pairs:
                if active[idx_r]:
                    term = E[idx_r] * c_rv
                    s1 += term
                    s2 += term * term
            num -= s1 * s1 - s2
        return num, Q

    all_active = [1] * m_rows
    num_all, den_all = product_score(all_active)
    exact_all = 2 * len(primes) - 2 * sum(
        Fraction(1, a) + Fraction(1, d) for a in primes
    )
    check(Fraction(num_all, den_all) == exact_all, 'product score exact')
    check(exact_all.denominator.bit_length() == 1455, '1455-bit reduced den')
    # Compare candidate active vectors via exact integer cross-products
    variants = [
        all_active,
        [0 if i == 0 else 1 for i in range(m_rows)],
        [0 if i == 1 else 1 for i in range(m_rows)],
        [0 if i in (0, 1) else 1 for i in range(m_rows)],
        [0 if i % 2 == 1 else 1 for i in range(m_rows)],
    ]
    prod_vals = [product_score(act) for act in variants]
    frac_vals = [Fraction(n_v, q_v) for n_v, q_v in prod_vals]
    for i, j in combinations(range(len(variants)), 2):
        n1, q1 = prod_vals[i]
        n2, q2 = prod_vals[j]
        check(
            (n1 * q2 > n2 * q1) == (frac_vals[i] > frac_vals[j])
            and (n1 * q2 == n2 * q1) == (frac_vals[i] == frac_vals[j]),
            'cross-product comparison',
        )
        C['product score comparisons'] += 1
    C['prime score den bits'] = exact_all.denominator.bit_length()


# ---------------------------------------------------------------------------
# Suite 2: Weighted bounded-length walk prefix counting
# ---------------------------------------------------------------------------

def footprint(G, X):
    return frozenset(X) | frozenset(v for u in X for v, _ in G.adj[u])


def walk_oracle_suite(C):
    R = 4
    width = 3 + 2 * R
    pad = '0' * width
    rng = Random(7021)
    for orig in (
        list(combinations(range(4), 2)),
        prism(4),
        prism(5),
        petersen(),
    ):
        G = make(orig)
        Z = sorted(G.cycles(8), key=lambda a: len(a[0]))
        for _, A in Z[:3]:
            F = set(A[::2])
            for e in sorted(F)[:1]:
                a, b = G.E[e]

                def words(drop, ban):
                    Q = [(a, (), '')]
                    for u, J, w in Q:
                        if u == b:
                            yield format(len(J), '03b') + w.ljust(2 * R, '0'), J
                        if len(J) < R:
                            for j, (v, f) in enumerate(G.adj[u]):
                                if f not in drop and v not in ban:
                                    Q.append((v, J + (f,), w + format(j, '02b')))

                def direct(ban):
                    if {a, b} & ban:
                        return []
                    T = []
                    for code, P in words(F, ban):
                        alts = [list(words(F | {i}, ban)) for i in P]
                        for x in product(*alts):
                            h = code + ''.join(w for w, _ in x) + pad * (R - len(P))
                            T.append(h)
                            if len(set(P)) != len(P):
                                C['repeated-step descriptions'] += 1
                    return T

                def count(pref, ban):
                    if {a, b} & ban or len(pref) > width * (R + 1):
                        return 0

                    @lru_cache(None)
                    def value(k, forbid):
                        bits = pref[k * width : (k + 1) * width]
                        ans = 0
                        for r in range(R + 1):
                            if (
                                not format(r, '03b').startswith(bits[:3])
                                or '1' in bits[3 + 2 * r :]
                            ):
                                continue
                            if k == 0 and '1' in pref[(1 + r) * width :]:
                                continue
                            now = {a: 1}
                            for h in range(r):
                                nxt = Counter()
                                for u in now:
                                    for j, (v, i) in enumerate(G.adj[u]):
                                        if i in F or i == forbid or v in ban:
                                            continue
                                        if format(j, '02b').startswith(
                                            bits[3 + 2 * h : 5 + 2 * h]
                                        ):
                                            nxt[v] += now[u] * (
                                                value(h + 1, i) if not k else 1
                                            )
                                now = nxt
                            ans += now.get(b, 0)
                        return ans

                    return value(0, None)

                for ban in (set(), {max(G.V)}, footprint(G, {min(G.V)})):
                    table = direct(ban)
                    check(len(table) == len(set(table)), 'padded words')
                    prefixes = {'', '0', '1', '010', '101', '000'}
                    for _ in range(18):
                        s = (
                            rng.choice(table)
                            if table
                            else ''.join(rng.choice('01') for _ in range(55))
                        )
                        k = rng.randrange(len(s) + 1)
                        prefixes.add(s[:k])
                        if k:
                            prefixes.add(s[: k - 1] + str(1 - int(s[k - 1])))
                    for p in prefixes:
                        check(
                            count(p, ban) == sum(w.startswith(p) for w in table),
                            'walk count',
                            p,
                        )
                        C['prefix counts'] += 1
                    C['direct walk descriptions'] += len(table)
    check(C['repeated-step descriptions'] > 0)


# ---------------------------------------------------------------------------
# Suite 3: Part I — Fixed-degree r-graphs, tight cuts, descents & regressions
# ---------------------------------------------------------------------------

def r_graph(G, degree):
    if any(len(row) != degree for row in G.adj):
        return False
    if G.n <= 12:
        return not any(len(X) % 2 and len(F) < degree for X, F in shores(G))
    for count in range(0, degree - 1):
        for D in combinations(range(len(G.E)), count):
            if any(len(X) % 2 for X in G.components(drop=D)):
                return False
    return True


def spread(G, req, C, tight_cuts, degree):
    u = G.E[req][0]
    L = []
    for S in sorted(tight_cuts, key=lambda a: (-len(a), sorted(a))):
        S = G.V - S if u in S else S
        if all(S <= T or T <= S or not S & T for T in L):
            L.append(S)
    L += [frozenset([u]), G.V]
    L = sorted(set(L), key=lambda a: (len(a), sorted(a)))
    children = {S: [] for S in L}
    for S in L[:-1]:
        parent = next(T for T in L if S < T)
        children[parent].append(S)
    states = {}
    for X in L:
        if len(X) <= 1:
            continue
        blocks = children[X] + ([G.V - X] if X != G.V else [])
        pi = {v: j for j, S in enumerate(blocks) for v in S}
        pairs = [
            (i, (pi[a], pi[b]))
            for i, (a, b) in enumerate(G.E)
            if pi[a] != pi[b]
        ]
        H = Graph(len(blocks), [e for _, e in pairs])
        check(r_graph(H, degree), 'quotient fails', X, H.E)
        states[X] = {}
        labels = [i for i, _ in pairs]
        for i in (G.bd(X) if X != G.V else [req]):
            K = H.one(labels.index(i))
            check(K is not None, 'prescribed quotient')
            states[X][i] = frozenset(labels[e] for e in K)
            C['quotient states'] += 1
    stack = [(G.V, req)]
    result = set()
    while stack:
        X, i = stack.pop()
        A = states[X][i]
        result.update(A - G.bd(X))
        for Y in children[X]:
            if len(Y) > 1:
                f = G.bd(Y) & A
                check(len(f) == 1, 'incoming edge')
                stack.append((Y, next(iter(f))))
    check(req in result and G.is_matching(result), 'tree lift')
    check(
        all(len(result & F) == 1 for F in tight_cuts.values()),
        'crossing cut',
        G.E,
        result,
    )
    C['spread outputs'] += 1
    return result


def minimal_deficiencies(H, r):
    out = set()
    for k in range(r - 1):
        for D in combinations(range(len(H.E)), k):
            out.update(X for X in H.components(drop=D) if len(X) % 2)
    return {X for X in out if not any(Y < X for Y in out)}


def apply_interval(G, cycle, q, L, X=frozenset()):
    """Apply q full units + 1 extra unit on indices L, then contract X.
    Returns (H, parts, port_ptrs) where each edge copy j in H stores a pointer
    port_ptrs[j] to a specific original edge index in G.
    """
    orig_by_pair = {}
    for idx, e in enumerate(G.E):
        orig_by_pair.setdefault(e, []).append(idx)
    W = Counter(G.E)
    for i in range(len(cycle)):
        W[cycle[i]] += (q + int(i in L)) * (1 if i % 2 else -1)
    check(min(W.values()) >= 0)
    parts = ([X] if X else []) + [frozenset([i]) for i in sorted(G.V - X)]
    ID = {v: i for i, P in enumerate(parts) for v in P}
    edges_h = []
    port_ptrs = []
    for e, mult in sorted(W.items()):
        if mult == 0 or ID[e[0]] == ID[e[1]]:
            continue
        src_copies = orig_by_pair[e]
        for c_idx in range(mult):
            edges_h.append((ID[e[0]], ID[e[1]]))
            # Point to a specific original copy of support edge e
            port_ptrs.append(src_copies[c_idx % len(src_copies)])
    H = Graph(len(parts), edges_h)
    return H, parts, port_ptrs


def critical_check(G, X):
    for u in X:
        A = next(G.matchings(X - {u}), None)
        check(A is not None and G.is_matching(A, X - {u}), 'factor-critical', u, X)


def degree_lift(G, H, parts, port_ptrs):
    cover = H.one()
    check(cover is not None)
    old = {port_ptrs[j] for j in cover}
    if len(parts) != G.n:
        X = parts[0]
        i, = G.bd(X) & old
        u, = X & set(G.E[i])
        inside = next(G.matchings(X - {u}), None)
        check(inside is not None)
        old.update(inside)
    check(G.is_matching(old), 'degree lift')


def interval_choices(cycle, I, Y, original_boundary, r):
    n_c = len(cycle)
    L = I + I if len(I) == n_c else I
    out = []
    for start in range(len(I)):
        i = L[start]
        if i % 2 or cycle[i][0] not in Y or cycle[i][1] in Y:
            continue
        val = original_boundary
        for pos in range(start, min(len(L), start + len(I) - 1)):
            j = L[pos]
            u, v = cycle[j]
            if (u in Y) != (v in Y):
                val += 1 if j % 2 else -1
            if not j % 2 and u not in Y and v in Y and val == r:
                out.append(L[start : pos + 1])
    return out


def two_failure_cases(C):
    extra = [
        [
            (0, 18), (11, 18), (12, 21), (12, 17), (0, 22), (17, 22),
            (11, 22), (21, 22), (3, 7), (7, 14), (4, 15), (8, 15),
            (3, 23), (8, 23), (4, 23), (14, 23), (13, 19), (9, 13),
            (9, 16), (1, 16), (1, 20), (10, 20), (6, 10), (2, 6),
            (2, 5), (5, 19),
        ],
        [
            (17, 21), (11, 21), (12, 18), (0, 18), (0, 22), (17, 22),
            (11, 22), (12, 22), (3, 15), (3, 7), (7, 13), (4, 13),
            (4, 16), (14, 16), (8, 14), (8, 15), (1, 6), (6, 9),
            (2, 19), (2, 10), (10, 20), (5, 20), (1, 23), (5, 23),
            (9, 23), (19, 23),
        ],
    ]
    X = frozenset([0, 11, 12, 17, 18, 21, 22])
    for i, edges in enumerate(extra):
        G = Graph(24, ring(22) + edges)
        check(len(set(G.E)) == len(G.E) and r_graph(G, 4))
        Z = (
            frozenset([3, 4, 7, 8, 14, 15, 23])
            if not i
            else X | frozenset([3, 4, 7, 8, 13, 14, 15, 16])
        )
        cycle = [(j, (j + 1) % 22) for j in range(22)]
        E = [edge(a, b) for a, b in cycle]
        choices = [list(range(11)), list(range(4, 7) if not i else range(7))]
        I, old = list(range(22)), frozenset()
        for Y, J in zip((X, Z), choices):
            H, parts, _ = apply_interval(G, E, 0, I, old)
            check(all(len(row) == 4 for row in H.adj))
            y = frozenset(k for k, P in enumerate(parts) if P <= Y)
            check(y in minimal_deficiencies(H, 4), 'not minimal', i, Y)
            critical_check(H, y)
            critical_check(G, Y)
            check(J in interval_choices(cycle, I, Y, len(G.bd(Y)), 4))
            I, old = J, Y
            C['minimal deficient sets'] += 1
        H, parts, ptrs = apply_interval(G, E, 0, I, old)
        check(r_graph(H, 4))
        degree_lift(G, H, parts, ptrs)
        C['disjoint descent' if not i else 'containing descent'] += 1


def rotated_trials(C):
    rng = Random(76482)
    for test in range(325):
        r = rng.choice([3, 4, 4, 5, 6, 8])
        n = rng.choice([6, 8, 8, 10])
        E = []
        for _ in range(r):
            V = list(range(n))
            rng.shuffle(V)
            E.extend(zip(V[::2], V[1::2]))
        if test == 0:
            n, r, E = 6, 5, list(combinations(range(6), 2))
        if test in (1, 2):
            n, r, E = 10, 3 * test, petersen() * test
        if test % 7 == 6:
            r, E = 2 * r, E * 2
        G = Graph(n, E)
        check(r_graph(G, r))
        C['inputs'] += 1
        if test < 66 and G.connected():
            tight = {X: F for X, F in shores(G) if len(X) % 2 and len(F) == r}
            for req in (0, len(E) - 1):
                spread(G, req, C, tight, r)
        odd = [(X, len(F)) for X, F in shores(G) if len(X) % 2]
        odd += [(G.V - X, b) for X, b in odd]
        cycles = list(make(sorted(set(G.E))).cycles(n))
        rng.shuffle(cycles)
        for P, _ in cycles[:4]:
            for V in (P, P[1:] + P[:1]):
                l_c = len(V)
                cycle = [(a, V[(i + 1) % l_c]) for i, a in enumerate(V)]
                ring_edges = [edge(a, b) for a, b in cycle]
                s = min(G.E.count(e) for e in ring_edges[::2])
                changes = {
                    X: [
                        (1 if i % 2 else -1) if ((u in X) != (v in X)) else 0
                        for i, (u, v) in enumerate(cycle)
                    ]
                    for X, _ in odd
                }
                all_delta = {X: sum(T) for X, T in changes.items()}
                I, old = list(range(l_c)), frozenset()
                for q in range(s):
                    while True:
                        H, parts, ptrs = apply_interval(G, ring_edges, q, I, old)
                        check(all(len(row) == r for row in H.adj))
                        bad = []
                        for Y, b in odd:
                            if Y & old and not old <= Y:
                                continue
                            a = b + q * all_delta[Y]
                            c = a + sum(changes[Y][i] for i in I)
                            if c < r:
                                bad.append((Y, a, c))
                        C['steps'] += 1
                        if not bad:
                            if old or q + 1 == s:
                                degree_lift(G, H, parts, ptrs)
                                C['successful lifts'] += 1
                            else:
                                C['extra full units'] += 1
                            break
                        Y, a, _ = min(bad, key=lambda z: (len(z[0]), sorted(z[0])))
                        y = frozenset(j for j, R in enumerate(parts) if R <= Y)
                        critical_check(H, y)
                        critical_check(G, Y)
                        if a == r:
                            check(1 < len(Y) < n - 1)
                            C['tight stop'] += 1
                            break
                        check(a >= r + 2 and (a - r) % 2 == 0)
                        J = interval_choices(cycle, I, Y, a, r)
                        check(J and max(map(len, J)) < len(I))
                        I, old = max(J, key=len), Y
                        C['strict descents'] += 1
                    if old or bad:
                        break
    check(C['strict descents'] >= 1 and C['extra full units'] >= 1)
    two_failure_cases(C)


def rgraph_edge_case_regressions(C):
    """Dedicated regression tests for:
    - Part A/B: the q = s disconnected tight clean odd set repair in Lemma 13;
    - Part C: parallel port-pointer lifting across distinct inside endpoints;
    - Part D: the residual-subgraph deletion semantics J = (G' - D)[K] in the
      recursive (r - 2)-failure certificate (6-vertex 4-graph counterexample
      and exhaustive 322-instance check rejecting all 31 unsafe rotations).
    """
    # Part A: Concrete 12-vertex connected loopless 4-graph with s = 1 on the
    # 8-cycle C = (4, 0, 1, 5, 6, 2, 3, 7).
    # X2 = {0, 1, 2, 3} has internal multiplicities w(0,1)=w(2,3)=1 (T-edges)
    # and w(0,2)=w(1,3)=2, and boundary consisting solely of four F-edges of
    # multiplicity 1: (4,0), (1,5), (6,2), (3,7).
    E = [
        # Inside X2 = {0,1,2,3}
        (0, 1), (2, 3), (0, 2), (0, 2), (1, 3), (1, 3),
        # Four F-edges crossing bd(X2)
        (4, 0), (1, 5), (6, 2), (3, 7),
        # Remaining T-edges on C
        (5, 6), (7, 4),
        # Exterior edges completing a connected 4-graph on {4..11}
        (4, 5), (6, 7), (4, 8), (7, 8), (5, 9), (6, 9),
        (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (10, 11),
    ]
    G = Graph(12, E)
    check(G.connected() and r_graph(G, 4), 'base 4-graph')
    C_verts = (4, 0, 1, 5, 6, 2, 3, 7)
    ring_edges = [edge(C_verts[i], C_verts[(i + 1) % 8]) for i in range(8)]
    F_edges = ring_edges[0::2]
    s = min(G.E.count(e) for e in F_edges)
    check(s == 1, 'expected s = 1')

    # Apply q = s = 1 full unit rotation without contraction (Trial 1).
    H_trial1, parts1, ptrs1 = apply_interval(G, ring_edges, 1, [])
    check(r_graph(H_trial1, 4), 'Trial 1 at q=s is a valid 4-graph')
    check(len(set(H_trial1.E)) == len(set(G.E)) - 4, 'Trial 1 loses 4 support edges')

    # Verify that X2 becomes isolated (boundary 0 in w_1), so X = {u} | X2 is
    # a DISCONNECTED tight odd set of order 5 for every u not in X2, including
    # vertices 10 and 11 at distance 2 from C.
    X2 = frozenset({0, 1, 2, 3})
    check(len(G.bd(X2)) == 4 and len(H_trial1.bd(X2)) == 0, 'X2 disconnects at q=s')
    for u in sorted(G.V - X2):
        X = X2 | {u}
        check(len(X) == 5)
        check(len(H_trial1.components(X)) == 2, 'X is disconnected in w_s')
        check(len(H_trial1.bd(X)) == 4, 'X becomes tight at q=s')
        if u >= 8:
            # Non-neighbors of X2 (including 10, 11 at distance 2 from C):
            # X is disconnected even in the original support G!
            check(len(G.components(X)) == 2, 'X disconnected in original support')
            check(len(G.bd(X)) == 8)
            C['q=s orig-disconnected tight sets'] += 1
        else:
            # Neighbors of X2 on C: X becomes disconnected in w_s
            check(len(G.components(X)) == 1 and len(G.bd(X)) == 6)
        C['q=s disconnected tight sets'] += 1

    # Confirm that Trial 1 directly admits perfect matchings and ALL 112 lift to G.
    lifted = 0
    for M in H_trial1.matchings():
        orig_M = {ptrs1[j] for j in M}
        check(G.is_matching(orig_M), 'Trial 1 lift failed')
        lifted += 1
    check(lifted == 112, 'Trial 1 lifts', lifted)
    C['Trial 1 verified lifts'] += lifted

    # Part B: Double all multiplicities to get an 8-graph with s = 2.
    # At intermediate stage q = 1 (1 <= q < s = 2), EVERY F-edge still has
    # weight >= s - q = 1, so the support equals the original connected support
    # of G2; therefore NO disconnected tight odd set can exist at q = 1.
    G2 = Graph(12, E * 2)
    check(G2.connected() and r_graph(G2, 8), 'doubled 8-graph')
    H_mid, _, _ = apply_interval(G2, ring_edges, 1, [])
    check(set(H_mid.E) == set(G2.E), 'support preserved for 1 <= q < s')
    check(r_graph(H_mid, 8), 'intermediate 8-graph valid')
    for X, F_cut in shores(H_mid):
        if len(X) % 2 and len(F_cut) == 8 and 1 < len(X) < 11:
            check(len(G2.components(X)) == 1, 'intermediate tight set must be connected')
            if len(G2.bd(X)) > 8:
                check(bool(X & set(C_verts)), 'newly tight set must meet C')
            C['intermediate tight sets checked'] += 1
    # Also test a 6-graph (doubled Petersen, s = 2) with NO original nontrivial
    # tight odd cuts outside 3-cuts? Wait: Petersen has NO nontrivial 3-cuts!
    # So doubled Petersen has ZERO original nontrivial tight 6-cuts at stage 0!
    G3 = Graph(10, petersen() * 2)
    check(G3.connected() and r_graph(G3, 6))
    check(
        all(
            len(F_cut) > 6
            for X, F_cut in shores(G3)
            if len(X) % 2 and 1 < len(X) < 9
        ),
        'doubled Petersen has no stage-0 nontrivial tight odd cut',
    )
    C8 = (2, 3, 4, 9, 6, 8, 5, 7)
    ring8 = [edge(C8[i], C8[(i + 1) % 8]) for i in range(8)]
    check(all(e in G3.E for e in ring8), 'Petersen 8-cycle')
    s3 = min(G3.E.count(e) for e in ring8[::2])
    check(s3 == 2)
    H3, _, _ = apply_interval(G3, ring8, 1, [])
    check(set(H3.E) == set(G3.E), 'Petersen doubled support preserved at q=1<2')
    check(r_graph(H3, 6))
    tight_mid = 0
    for X, F_cut in shores(H3):
        if len(X) % 2 and len(F_cut) == 6 and 1 < len(X) < 9:
            check(
                len(G3.bd(X)) > 6
                and len(G3.components(X)) == 1
                and bool(X & set(C8)),
                'newly tight intermediate set must be connected and meet C',
            )
            tight_mid += 1
    check(tight_mid > 0, 'expected intermediate tight odd set at q=1<s=2')
    C['intermediate newly tight sets'] += tight_mid

    # Part C: Parallel port pointers when a contracted odd set X has two
    # boundary edges to the SAME exterior vertex w from DISTINCT inside vertices
    # x1, x2 in X. Verify distinct port pointers lift each copy to its exact hole.
    # Build a 4-graph on 6 vertices: odd triangle X={0,1,2} with internal
    # edges (0,1)^2, (1,2)^2, (0,2)^0? Wait: inside X={0,1,2} put (0,1)^2,
    # (1,2)^1, (0,2)^1 -> internal degrees (3,3,2); boundary ports:
    # (0,3)^1, (1,3)^1 (TWO parallel ports to the SAME exterior vertex 3 from
    # DISTINCT inside endpoints 0 and 1!), and (2,4)^1, (2,5)^1!
    # Complete {3,4,5} to a 4-graph: (3,4)^1, (3,5)^1, (4,5)^2.
    E_port = [
        (0, 1), (0, 1), (1, 2), (0, 2),  # inside X={0,1,2}
        (0, 3), (1, 3), (2, 4), (2, 5),  # 4 boundary ports of X
        (3, 4), (3, 5), (4, 5), (4, 5),  # exterior
    ]
    Gp = Graph(6, E_port)
    check(Gp.connected() and r_graph(Gp, 4), 'parallel-port 4-graph')
    Xp = frozenset({0, 1, 2})
    check(len(Gp.bd(Xp)) == 4)
    # Contract Xp with explicit port pointers preserving each original edge id
    parts_p = [Xp, frozenset({3}), frozenset({4}), frozenset({5})]
    ID_p = {v: i for i, P in enumerate(parts_p) for v in P}
    edges_hp = []
    ptrs_p = []
    for orig_idx, (a, b) in enumerate(Gp.E):
        if ID_p[a] != ID_p[b]:
            edges_hp.append((ID_p[a], ID_p[b]))
            ptrs_p.append(orig_idx)
    Hp = Graph(4, edges_hp)
    check(r_graph(Hp, 4), 'contracted parallel-port quotient')
    # Edges (0, 1) in Hp appear TWICE (indices pointing to (0,3) and (1,3))!
    par_copies = [j for j, e in enumerate(Hp.E) if e == (0, 1)]
    check(len(par_copies) == 2)
    seen_holes = set()
    for copy_idx in par_copies:
        M_q = Hp.one(copy_idx)
        check(M_q is not None)
        orig_port = ptrs_p[copy_idx]
        hole, = Xp & set(Gp.E[orig_port])
        seen_holes.add(hole)
        inside = next(Gp.matchings(Xp - {hole}), None)
        check(inside is not None)
        lifted_M = {ptrs_p[j] for j in M_q} | set(inside)
        check(Gp.is_matching(lifted_M) and orig_port in lifted_M)
        C['parallel port lifts'] += 1
    check(seen_holes == {0, 1}, 'both distinct inside endpoints lifted')

    # Part D: Residual-subgraph deletion semantics J = (G' - D)[K] in
    # the recursive (r - 2)-failure safety certificate. Reinducing K in G'
    # silently restores internal failed edges of D and accepts unsafe rotations.
    def cert_check_4graph(edges_list, ring_verts, restore_internal):
        @lru_cache(None)
        def comp_of(u, D_f):
            S = {u}
            for _ in range(6):
                for idx_e, (a_e, b_e) in enumerate(edges_list):
                    if idx_e not in D_f and (a_e in S or b_e in S):
                        S.add(a_e)
                        S.add(b_e)
            return frozenset(S)

        @lru_cache(None)
        def survives(u, D_f):
            K = comp_of(u, D_f)
            if len(K) % 2:
                return False
            inside = [
                idx_e
                for idx_e, (a_e, b_e) in enumerate(edges_list)
                if a_e in K and b_e in K and idx_e not in D_f
            ]
            # Correct residual semantics (restore_internal=False): keep ALL of
            # D_f deleted, so further deletions occur inside J = (G'-D)[K].
            # Broken reinducing semantics (restore_internal=True): drop edges
            # of D_f having both endpoints in K.
            fixed = frozenset(
                idx_e
                for idx_e in D_f
                if not restore_internal
                or not (edges_list[idx_e][0] in K and edges_list[idx_e][1] in K)
            )
            return all(
                len(comp_of(u, fixed | frozenset(X))) % 2 == 0
                for k_d in range(3 - len(D_f))
                for X in combinations(inside, k_d)
            )

        @lru_cache(None)
        def safe(u, v, D_f):
            if survives(u, D_f) or survives(v, D_f):
                return True
            if v not in comp_of(u, D_f):
                return False
            if len(D_f) == 2:
                return True
            failed = frozenset(
                idx_e
                for idx_e in range(len(edges_list))
                if idx_e in D_f or not safe(u, v, D_f | {idx_e})
            )
            return v in comp_of(u, failed)

        return all(
            safe(u, v, frozenset()) for u, v in combinations(ring_verts, 2)
        )

    # Explicit 6-vertex 4-graph counterexample (a..f = 0..5):
    # G  = ab bc bc ca   de ef ef fd   ad be af cd
    # G' = ab bc bc ca ca de ef ef fd fd ad be   (rotate a-f-d-c-a, F={af,cd})
    G_ce = Graph(
        6,
        [
            (0, 1), (1, 2), (1, 2), (0, 2),
            (3, 4), (4, 5), (4, 5), (3, 5),
            (0, 3), (1, 4), (0, 5), (2, 3),
        ],
    )
    check(G_ce.connected() and r_graph(G_ce, 4), '6-vertex counterexample G')
    G_ce_rot = [
        (0, 1), (1, 2), (1, 2), (0, 2), (0, 2),
        (3, 4), (4, 5), (4, 5), (3, 5), (3, 5),
        (0, 3), (1, 4),
    ]
    G_ce_p = Graph(6, G_ce_rot)
    check(not r_graph(G_ce_p, 4), 'rotated G_ce has odd 2-cut {a,b,c}')
    check(len(G_ce_p.bd(frozenset({0, 1, 2}))) == 2)
    check(not cert_check_4graph(G_ce_rot, (0, 5, 3, 2), False), 'residual rejects')
    check(cert_check_4graph(G_ce_rot, (0, 5, 3, 2), True), 'reinduced falsely accepts')

    # Exhaustive 6-vertex 4-graph ring enumeration (ring lengths 4 and 6).
    def multigraph_tails(remaining):
        if max(remaining) == 0:
            yield []
            return
        a_v = next(i for i, deg_v in enumerate(remaining) if deg_v)

        def row(j, left, rem, acc):
            if not left:
                for tail in multigraph_tails(rem):
                    yield acc + tail
                return
            if j == 6:
                return
            for mult in range(min(rem[j], left) + 1):
                nxt = rem[:]
                nxt[j] -= mult
                yield from row(j + 1, left - mult, nxt, acc + [(a_v, j)] * mult)

        nxt0 = remaining[:]
        nxt0[a_v] = 0
        yield from row(a_v + 1, remaining[a_v], nxt0, [])

    for r_len in (4, 6):
        ring_e = [edge(i, (i + 1) % r_len) for i in range(r_len)]
        for tail in multigraph_tails([2] * r_len + [4] * (6 - r_len)):
            G_edges = tail + ring_e
            if not all(
                sum((u in S) != (v in S) for u, v in G_edges) >= 4
                for S in combinations(range(6), 3)
            ):
                continue
            if r_len == 4 and not any(x < r_len <= y for x, y in tail):
                continue
            H_edges = G_edges[:]
            s_val = min(G_edges.count(e_r) for e_r in ring_e[::2])
            for i_r in range(0, r_len, 2):
                for _ in range(s_val):
                    H_edges.remove(ring_e[i_r])
                    H_edges.append(ring_e[i_r + 1])
            is_valid = all(
                sum((u in S) != (v in S) for u, v in H_edges) >= 4
                for S in combinations(range(6), 3)
            )
            C['6v 4-graph inputs'] += 1
            res_ok = cert_check_4graph(H_edges, tuple(range(r_len)), False)
            check(res_ok == is_valid, 'residual semantics must match exact 4-graph')
            if not is_valid:
                C['6v unsafe rotations rejected'] += 1
                check(
                    cert_check_4graph(H_edges, tuple(range(r_len)), True),
                    'reinduced semantics falsely accepts unsafe rotation',
                )
    check(C['6v 4-graph inputs'] == 322 and C['6v unsafe rotations rejected'] == 31)


# ---------------------------------------------------------------------------
# Suite 4: Part II — Exact rational / modular rank, Wronskian Taylor columns,
#          0/1 bipartite min-weight faces, and cyclic/acyclic linkage quotients
# ---------------------------------------------------------------------------

def rational_rank(columns):
    piv = {}
    for column in columns:
        x = list(column)
        j = 0
        while j < len(x):
            if not x[j]:
                j += 1
                continue
            if j not in piv:
                piv[j] = x
                break
            row = piv[j]
            a, b = row[j], x[j]
            g = gcd(a, b)
            a, b = a // g, b // g
            z = 0
            for h in range(j, len(x)):
                x[h] = a * x[h] - b * row[h]
                z = gcd(z, x[h])
            if z > 1:
                x = [u // z for u in x]
            j += 1
    return len(piv)


def modular_rank(columns, prime=1000003):
    piv = {}
    for x in columns:
        x = list(x)
        for j in range(len(x)):
            if not x[j] % prime:
                continue
            if j not in piv:
                a = pow(x[j], prime - 2, prime)
                piv[j] = [a * v % prime for v in x]
                break
            a = x[j]
            x = [(b - a * c) % prime for b, c in zip(x, piv[j])]
    return len(piv)


def jet(exp, offset, order, prime=None):
    if prime:
        x = pow(offset, exp, prime)
        a = pow(offset, prime - 2, prime)
        out = []
        for i in range(order):
            out.append(comb(exp, i) * x % prime if i <= exp else 0)
            x = x * a % prime
        return out
    return [
        comb(exp, i) * offset ** (exp - i) if exp >= i else 0
        for i in range(order)
    ]


def slot_matrix(adj, v, width, prime=None):
    l = len(adj)
    K = l * width + l * l + 2
    B = width + 4 * l
    return [
        [
            sum(
                (
                    jet(K + r, j + l + 1 - i, B, prime)
                    if j in row
                    else [0] * B
                    for j in range(v)
                ),
                [],
            )
            for r in range(width)
        ]
        for i, row in enumerate(adj)
    ]


def matchable_bipartite(adj):
    used = {}

    def add(i, seen):
        for a in sorted(adj[i]):
            if a in seen:
                continue
            seen.add(a)
            if a not in used or add(used[a], seen):
                used[a] = i
                return True
        return False

    return sum(add(i, set()) for i in range(len(adj)))


def weighted_face_suite(C):
    n = 3
    perms = list(permutations(range(n)))
    seen = set()
    c = 4 * n
    D = 4 * n * n * c + n * c + 1
    for L in product(range(3), repeat=n * n):
        W = {
            (i, j): L[n * i + j]
            for i in range(n)
            for j in range(n)
            if L[n * i + j] < 2
        }
        feasible = [
            (sum(W[i, j] for i, j in enumerate(P)), P)
            for P in perms
            if all((i, j) in W for i, j in enumerate(P))
        ]
        C['weighted masks'] += 1
        if not feasible:
            continue
        opt, match = min(feasible)
        potential = [0] * n
        for _ in range(n):
            for i, j in W:
                k = match[i]
                potential[j] = min(potential[j], potential[k] + W[i, j] - W[i, k])
        a = [W[i, j] - potential[j] for i, j in enumerate(match)]
        check(min(potential) >= -n and sum(a) + sum(potential) == opt)
        check(all(a[i] + potential[j] <= W[i, j] for i, j in W))
        face = frozenset(
            e for val, P in feasible if val == opt for e in enumerate(P)
        )
        tight = frozenset(
            (i, j) for i, j in W if W[i, j] == a[i] + potential[j]
        )
        check(
            face <= tight
            and all(
                (val == opt) == (set(enumerate(P)) <= tight)
                for val, P in feasible
            )
        )
        if tight not in seen:
            seen.add(tight)
            adj = [{j for i, j in tight if i == u} for u in range(n)]
            cols = slot_matrix(adj, n, 3)
            check(rational_rank(sum(cols, [])) == 3 * n, 'tight matrix')
            for first in range(-2 * c, c + 1):
                for second in range(-2 * c, c + 1):
                    third = -first - second
                    if third > c:
                        continue
                    check(
                        2
                        * abs(
                            sum(
                                t * b
                                for t, b in zip((first, second, third), potential)
                            )
                        )
                        < D
                    )
            C['tight matrices'] += 1
        C['weighted feasible'] += 1


def residual(E, f):
    B = (E - f) | {(b, a) for a, b in f}
    check(len(B) == len(E), 'parallel or antiparallel arc in test')
    return B


def reach(E, s):
    go = {}
    for a, b in sorted(E):
        go.setdefault(a, []).append(b)
    pred = {s: None}
    Q = deque([s])
    while Q:
        u = Q.popleft()
        for v in go.get(u, []):
            if v not in pred:
                pred[v] = u
                Q.append(v)
    return pred


def flow(E, s, t):
    f = set()
    while True:
        D = reach(residual(E, f), s)
        if t not in D:
            H = {(a, b) for a, b in E if a in D and b not in D}
            check(len(H) == sum(u == s for u, _ in f), 'minimum cut')
            return f, H
        v = t
        while v != s:
            u = D[v]
            if (u, v) in E:
                f.add((u, v))
            else:
                f.remove((v, u))
            v = u


def slot_suite(C):
    for n in (1, 2, 3):
        for mask in range(1 << (n * n)):
            adj = [
                {j for j in range(n) if mask >> (n * i + j) & 1}
                for i in range(n)
            ]
            D = 2 if n == 3 else 3
            A = slot_matrix(adj, n, D)
            for J in range(1 << n):
                sub = [i for i in range(n) if J >> i & 1]
                r = matchable_bipartite([adj[i] for i in sub])
                Q = rational_rank([v for i in sub for v in A[i]])
                check(D * r <= Q <= D * r + 4 * n * n)
                if len(sub) == r:
                    check(Q == D * r, 'injective columns')
                C['Taylor restrictions'] += 1
    for mask in range(16):
        adj = [
            {j for j in range(2) if mask >> (2 * i + j) & 1}
            for i in range(2)
        ]
        D = 17
        A = slot_matrix(adj, 2, D)
        R = rational_rank(sum(A, []))
        check(R // D == matchable_bipartite(adj))
        C['slot floor tests'] += 1
    rng = Random(332)
    for trial in range(24):
        n, roots = 8, 2
        parents = [set(), set()]
        for a in range(roots, n):
            prior = range(roots) if a < 4 else range(2, 4)
            parents.append(set(rng.sample(list(prior), rng.randrange(1, 3))))
        # On half of trials also add a directed 2-cycle between vertices 2 and 3
        # to verify the permanent/optional slot construction handles directed cycles.
        if trial % 2 == 1:
            parents[2].add(3)
            parents[3].add(2)
        E = {(2 * i, 2 * i + 1) for i in range(n)}
        E |= {(2 * j + 1, 2 * i) for i in range(n) for j in parents[i]}
        E |= {(2 * n, 2 * i) for i in range(roots)}
        perm = [parents[i] | {i} for i in range(roots, n)]
        slots = perm + [{i} for i in range(4, 8)]
        A = slot_matrix(slots, n, 2, 1000003)
        P = sum(A[: len(perm)], [])
        check(modular_rank(P) == len(P))
        for mask in range(16):
            T = [i for i in range(4) if mask >> i & 1]
            E1 = E | {(2 * (4 + i) + 1, 2 * n + 1) for i in T}
            r = len(flow(E1, 2 * n, 2 * n + 1)[1])
            check(
                r == matchable_bipartite(perm + [{4 + i} for i in T]) - len(perm),
                'link rank',
            )
            R = modular_rank(P + sum([A[len(perm) + i] for i in T], [])) - len(P)
            check(2 * r <= R <= 2 * len(T))
            C['linkage quotients'] += 1
            if trial % 2 == 1:
                C['cyclic linkage quotients'] += 1

    # Regression: deterministic NC parallel cycle-erasure shortcutting
    # on nonsimple slot trails (starting with s -> u -> v -> u -> t).
    def parallel_shortcut_trail(verts, arcs):
        k_len = len(arcs)
        check(len(verts) == k_len + 1)
        for i_e, (u_e, v_e) in enumerate(arcs):
            check(u_e == verts[i_e] and v_e == verts[i_e + 1])
        # Compute last occurrence l(i) of verts[i] in parallel
        last_occ = [
            max(j for j in range(i, k_len + 1) if verts[j] == verts[i])
            for i in range(k_len + 1)
        ]
        # Strictly increasing successor map sigma(i) = l(i) + 1 (or stop if l(i) == k)
        succ = [
            last_occ[i] + 1 if last_occ[i] < k_len else k_len
            for i in range(k_len + 1)
        ]
        # Follow sigma from 0 until reaching an index with last_occ[i] == k_len
        out_verts = [verts[0]]
        out_arcs = []
        pos = 0
        while last_occ[pos] < k_len:
            arc_idx = last_occ[pos]
            out_arcs.append(arcs[arc_idx])
            nxt = succ[pos]
            check(nxt > pos, 'successor must strictly increase')
            out_verts.append(verts[nxt])
            pos = nxt
        check(out_verts[0] == verts[0] and out_verts[-1] == verts[-1])
        check(len(out_verts) == len(set(out_verts)), 'must be simple path')
        check(all(a in arcs for a in out_arcs), 'uses only original trail arcs')
        for idx_a, (u_a, v_a) in enumerate(out_arcs):
            check(u_a == out_verts[idx_a] and v_a == out_verts[idx_a + 1])
        return out_verts, out_arcs

    # Build the bipartite slot graph for D with arcs s->u, u->v, v->u, u->t
    # (vertices 0=s, 1=u, 2=v, 3=t) and verify a perfect matching at f=1 yields
    # the nonsimple trail s->u->v->u->t (no separate cycle), which shortcuts to s->u->t.
    D_arcs = [(0, 1), (1, 2), (2, 1), (1, 3)]
    # In the slot matching: left = incoming slots (source slot + 4 arc in-slots),
    # right = outgoing slots (4 arc out-slots + sink slot).
    # Matching source->arc0, arc0->arc1, arc1->arc2, arc2->arc3, arc3->sink
    # is a valid perfect matching using every arc once!
    trail_v = [0, 1, 2, 1, 3]
    pv, pa = parallel_shortcut_trail(trail_v, D_arcs)
    check(pv == [0, 1, 3] and pa == [(0, 1), (1, 3)], 's->u->v->u->t shortcut')
    C['shortcut trails'] += 1

    # Additional nonsimple trail cases: repeated source, repeated sink, nested cycles
    extra_trails = [
        ([0, 1, 0, 3], [(0, 1), (1, 0), (0, 3)], [0, 3]),
        ([0, 3, 1, 3], [(0, 3), (3, 1), (1, 3)], [0, 3]),
        (
            [0, 1, 2, 3, 2, 1, 4, 5],
            [(0, 1), (1, 2), (2, 3), (3, 2), (2, 1), (1, 4), (4, 5)],
            [0, 1, 4, 5],
        ),
    ]
    for tv, ta, expected_v in extra_trails:
        sv, _ = parallel_shortcut_trail(tv, ta)
        check(sv == expected_v, 'extra trail shortcut', tv, sv)
        C['shortcut trails'] += 1


# ---------------------------------------------------------------------------
# Suite 5: Part II — Subspace-deficiency dimension test & pairwise sampling
# ---------------------------------------------------------------------------

def space_matrix(L, w, q, D, prime=None):
    l = sum(len(X) for X in L)
    K = l * D + l * l + 2
    height = q * (D + 4 * l)
    return [
        [a * y for a in x for y in jet(K + h, i + 1, height, prime)]
        for i, U in enumerate(L)
        for x in U
        for h in range(D)
    ]


def delta_lines(L, q):
    A = set()
    val = 0
    for S in range(1 << len(L)):
        B = [v for i, v in enumerate(L) if S >> i & 1]
        r = rational_rank(B)
        inside = {i for i, v in enumerate(L) if rational_rank(B + [v]) == r}
        z = len(inside) - q * r
        if z > val:
            A, val = inside, z
        if z == val:
            A |= inside
    return val, A


def overlap_suite(C):
    e, f, g = (1, 0), (0, 1), (1, 1)
    for L in ([e], [e, e], [e, f], [f, g], [e, f, g], [g, g, g]):
        q = 1
        D = q * 2 * 4 * len(L) + 1
        d, _ = delta_lines(L, q)
        R = rational_rank(space_matrix([[x] for x in L], 2, q, D))
        check(len(L) - R // D == d, 'deficiency integer decoding')
        C['overlap floor tests'] += 1
    rng = Random(79)
    for _ in range(74):
        m = rng.randrange(2, 8)
        q = rng.randrange(1, 4)
        D = rng.randrange(1, 5)
        L = [rng.choice([e, f, g, (1, -1), (2, 3)]) for _ in range(m)]
        d, A = delta_lines(L, q)
        R = modular_rank(space_matrix([[x] for x in L], 2, q, D, 1000003))
        check((m - d) * D <= R <= (m - d) * D + 2 * q * 4 * m, 'overlap rank range')
        candidates = [(0, set()), (2, set(range(m)))]
        candidates += [(1, {i for i, v in enumerate(L) if x == v}) for x in set(L)]
        for i in range(m):
            z = max((m + 1) * (len(t) - q * h) + (i in t) for h, t in candidates)
            check(z - (m + 1) * d == int(i in A), 'largest maximizer')
            C['derivative dimensions'] += 1
        C['modular overlap tests'] += 1
    w = 5
    V = [tuple((i + 1) ** j for j in range(w)) for i in range(w)]
    check(rational_rank(V) == w)
    for _ in range(44):
        U = [rng.sample(range(w), 2) for _ in range(rng.randint(2, 7))]
        q = rng.randint(1, 4)
        freq = Counter(j for P in U for j in P)
        d = sum(max(0, a - q) for a in freq.values())
        L = [[V[i], V[j]] for i, j in U]
        R = modular_rank(space_matrix(L, w, q, 2, 1000003))
        check((2 * len(L) - d) * 2 <= R <= (2 * len(L) - d) * 2 + q * w * 8 * len(L))
        C['coordinate overlap tests'] += 1


def coordinate_packing(E, C):
    G = make(E)
    check(len(E) == len(set(E)))
    k = opt_size(G)
    h = (len(E) + 1).bit_length()
    ans = []
    A = set(range(len(E)))
    while A:
        guess = max(
            len(S)
            for j in range(len(A) + 1)
            for S in combinations(sorted(A), j)
            if len(set(v for i in S for v in E[i])) == 2 * j
        )
        m = len(A)
        q = (128 * h * m + guess - 1) // guess
        degrees = Counter(v for i in A for v in E[i])
        check(sum(max(t - q, 0) for t in degrees.values()) * 8 <= m)
        p = Fraction(1, 8 * (q + 1))
        best = -1
        take = []
        for mask in cells((p,) * m):
            I = [i for i, bit in zip(sorted(A), mask) if bit]
            left, both = set(), []
            for i in I:
                if not left & set(E[i]):
                    both.append(i)
                left.update(E[i])
            r = len(left)
            check(len(both) >= r - len(I))
            if r - len(I) > best:
                best, take = r - len(I), both
        check(best >= p * m / 2 and len(take) * 4096 * h >= guess)
        ans.extend(take)
        used = set(v for i in take for v in E[i])
        A = {i for i in A if not used & set(E[i])}
        C['coordinate packing rounds'] += 1
    used = set(v for i in ans for v in E[i])
    check(len(used) == 2 * len(ans) and all(set(e) & used for e in E))
    check(len(ans) * 4096 * h >= k)


def sample_suite(C):
    rng = Random(420)
    for _ in range(38):
        coordinate_packing(
            rng.sample(list(combinations(range(6), 2)), rng.randrange(2, 7)), C
        )
    for _ in range(190):
        m, n = rng.randrange(2, 85), rng.randrange(3, 32)
        E = [rng.sample(range(n), 2) for _ in range(m)]
        q = rng.randint(1, 15)
        counts = Counter(x for e in E for x in e)
        d = sum(max(0, t - q) for t in counts.values())
        if d * 8 > m:
            continue
        p = Fraction(1, 8 * (q + 1))
        trimmed = [min(t, q) for t in counts.values()]
        lower = sum(trimmed) * p - sum(t * (t - 1) for t in trimmed) * p * p
        check(lower - p * m >= 41 * p * m / 64, 'rank score')
        C['pairwise score tests'] += 1
    for k in (9000, 11111, 15001):
        good = [(2 * i, 2 * i + 1) for i in range(k)]
        star = [(2 * k, j) for j in range(2 * k)]
        E = good + star
        m, h = len(E), (len(E) + 1).bit_length()
        q = (128 * h * m + k - 1) // k
        count = Counter(u for a in E for u in a)
        S = {v for v, t in count.items() if t >= q}
        d = sum(max(t - q, 0) for t in count.values())
        B = [e for e in E if S & set(e)]
        check(d * 8 > m and S == {2 * k} and B == star)
        check(len(B) * 32 > m and len(S) * q < 2 * len(B))
        check(all(not S & set(e) for e in good))
        q = 128 * h
        p = Fraction(1, 8 * (q + 1))
        selected = [e for i, e in enumerate(good) if Fraction(i, k) < p]
        check(len(selected) >= p * k / 2 and len(selected) * 4096 * h >= k)
        C['large deletions'] += 1


# ---------------------------------------------------------------------------
# Suite 6: Part II — Paired routing, reroutable 1/2-approx & 4a-blocker
# ---------------------------------------------------------------------------

def pathset(E, a, targets):
    go = {}
    for u, v in sorted(E):
        go.setdefault(u, []).append(v)
    out = {t: set() for t in targets}
    stack = [(a, frozenset())]
    while stack:
        u, P = stack.pop()
        if u in out:
            out[u].add(P)
        for v in go.get(u, []):
            check((u, v) not in P, 'cyclic enumeration')
            stack.append((v, P | {(u, v)}))
    return out


def verify_blocker(n, E, T, A, F, C):
    D = residual(E, F)
    U = set(reach(D, 0))
    Z = set(range(n)) - U
    H = {(u, v) for u, v in E if u in U and v in Z}
    check(H <= F and len(H) == 2 * len(A), 'reachable cut')
    check(all(set(T[i]) <= Z for i in A))
    for a, b in T:
        if len(flow((E - H) | {(a, n), (b, n)}, 0, n)[1]) == 2:
            C['insufficient initial cuts'] += 1
            break
    parts = set()
    for arc in D:
        if set(arc) <= U:
            X = frozenset(U - set(reach(D - {arc}, 0)))
            if X:
                parts.add(X)
    maximal = [X for X in parts if not any(X < Y for Y in parts)]
    check(sum(map(len, maximal)) == len(set().union(*maximal)))
    for X in maximal:
        a_arcs = {(u, v) for u, v in E if u in U - X and v in X}
        b_arcs = {(u, v) for u, v in E if u in X and v in Z}
        check(len(a_arcs) == 1 + len(b_arcs), 'residual dominance')
        H.update(sorted(a_arcs)[1:])
    for a, b in T:
        check(len(flow((E - H) | {(a, n), (b, n)}, 0, n)[1]) <= 1, 'unblocked pair')
    check(len(H) <= 4 * len(A), 'blocker budget')
    C['full blocker tests'] += 1


def reroute_check(E, n, T, C, opt, rank, rng):
    V = frozenset(range(len(T)))

    @lru_cache(None)
    def reach_count(U):
        return len(flow(E | {(v, n) for v in U}, 0, n)[1])

    def terminals(H):
        return frozenset(u for i in H for u in T[i])

    A = frozenset()
    while True:
        active = sorted(i for i in V - A if rank(A | {i}) == 2 * len(A) + 2)
        if not active:
            break
        J = frozenset(rng.sample(active, rng.randint(1, len(active))))
        full = start = terminals(A)
        keep = set(start)
        for t in sorted(terminals(J)):
            more = full | {t}
            if reach_count(more) > reach_count(full):
                keep.add(t)
            full = more
        check(
            len(keep) == rank(A | J) == reach_count(frozenset(keep)),
            'prefix basis',
        )
        extra = frozenset(i for i in J if set(T[i]) <= keep)
        check(len(extra) >= rank(A | J) - 2 * len(A) - len(J))
        if not extra:
            extra = frozenset([active[0]])
        A |= extra
        check(rank(A) == 2 * len(A), 'lost old pair')
        C['rerouting extensions'] += 1
    check(opt <= 2 * len(A) and all(rank(A | {i}) < 2 * len(A) + 2 for i in V - A))
    f, _ = flow(E | {(t, n) for t in terminals(A)}, 0, n)
    verify_blocker(n, E, T, A, f & E, C)
    C['maximal with rerouting'] += 1
    C['factor two attained'] += int(opt and opt == 2 * len(A))
    reach_count.cache_clear()


def paired_suite(C):
    # Explicit 8-vertex example where H_0 alone (2a arcs) fails to block pair 2
    check0 = {(0, 1), (0, 2), (0, 3), (1, 4), (3, 5), (2, 1), (1, 6), (2, 7)}
    verify_blocker(
        8, check0, [(4, 5), (6, 7)], {0}, {(0, 1), (1, 4), (0, 3), (3, 5)}, C
    )
    check(C['insufficient initial cuts'] == 1)

    rng = Random(43430)
    for z in range(320):
        m = rng.randrange(1, 8)
        levels = [list(range(1, rng.randrange(3, 8)))]
        for _ in range(rng.randrange(1, 4)):
            a = levels[-1][-1] + 1
            levels.append(list(range(a, a + rng.randrange(2, 6))))
        t = levels[-1][-1] + 1
        levels.append(list(range(t, t + 2 * m)))
        E = {(0, i) for i in levels[0]}
        for P, Q in zip(levels, levels[1:]):
            for v in Q:
                E.update((u, v) for u in rng.sample(P, rng.randrange(1, 3)))
        E |= {(t + i, t + 2 * m + i) for i in range(2 * m)}
        T = [(t + 2 * m + 2 * i, t + 2 * m + 2 * i + 1) for i in range(m)]
        n = t + 4 * m

        @lru_cache(None)
        def rank(S):
            return len(flow(E | {(v, n) for i in S for v in T[i]}, 0, n)[1])

        S0 = frozenset(range(m))
        sub = [frozenset(i for i in S0 if s >> i & 1) for s in range(1 << m)]
        opt = max(len(S) for S in sub if rank(S) == 2 * len(S))
        check(max(rank(S) - len(S) for S in sub) == opt, 'rank formula')
        C['rank subsets'] += len(sub)
        if z % 16 == 0:
            P = pathset(E, 0, set(v for p in T for v in p))
            for i, (s_t, t_t) in enumerate(T):
                yes = any(not x & y for x in P[s_t] for y in P[t_t])
                check(yes == (rank(frozenset({i})) == 2))
                C['direct path pairs'] += 1
        reroute_check(E, n, T, C, opt, rank, Random(480 + z))
        rank.cache_clear()
        C['pair networks'] += 1

    # Tightness of factor 2 for maximality (path on 4 vertices)
    E = {
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10),
    }
    T = [(5, 6), (7, 8), (9, 10)]

    def path_rank(I):
        return len(flow(E | {(t, 11) for i in I for t in T[i]}, 0, 11)[1])

    check(
        path_rank([0, 2]) == 4
        and path_rank([1]) == 2
        and path_rank([0, 1]) == path_rank([1, 2]) == 3,
        'factor two tight',
    )

    # Regression for cyclic path union in Corollary 4 (blocker without
    # assuming flow acyclicity): two simple paths s->u->v->a and s->v->u->b
    # whose union contains the directed 2-cycle u <-> v (vertices 0=s, 1=u,
    # 2=v, 3=a, 4=b, plus an extra pair (5,6) reachable via u,v).
    cyc_arcs = [
        (0, 1), (0, 2), (1, 2), (2, 1), (1, 3), (2, 4),
        (1, 5), (2, 6),
    ]
    # Pair 0 is (3, 4), pair 1 is (5, 6); flow uses arcs 0,1,2,3,4,5
    # (paths 0->1->2->4 and 0->2->1->3; union contains cycle 1<->2!).
    # Note: only 2 arcs leave source 0, so pair 0 is reroutably maximal (a=1).
    used_idx = {0, 1, 2, 3, 4, 5}
    res_arcs = [
        (v_c, u_c) if idx_c in used_idx else (u_c, v_c)
        for idx_c, (u_c, v_c) in enumerate(cyc_arcs)
    ]
    # Compute reachable set U from s=0 in labelled residual digraph
    U_cyc = {0}
    for _ in range(7):
        for u_c, v_c in res_arcs:
            if u_c in U_cyc:
                U_cyc.add(v_c)
    Z_cyc = set(range(7)) - U_cyc
    H0_cyc = [
        idx_c
        for idx_c, (u_c, v_c) in enumerate(cyc_arcs)
        if u_c in U_cyc and v_c in Z_cyc
    ]
    # Closure + conservation alone force H0_cyc <= used_idx and |H0_cyc| == 2a == 2
    check(set(H0_cyc) <= used_idx and len(H0_cyc) == 2, 'cyclic-union H0')
    check({3, 4} <= Z_cyc and not any(
        u_c in Z_cyc and v_c in U_cyc and idx_c in used_idx
        for idx_c, (u_c, v_c) in enumerate(cyc_arcs)
    ), 'no used arc enters U')
    # Every pair is blocked after deleting H0_cyc (in fact H0_cyc = {0, 1} cuts s)
    rem_cyc = {cyc_arcs[idx_c] for idx_c in range(len(cyc_arcs)) if idx_c not in H0_cyc}
    for pa_t, pb_t in ((3, 4), (5, 6)):
        check(len(flow(rem_cyc | {(pa_t, 7), (pb_t, 7)}, 0, 7)[1]) <= 1)
    C['cyclic union blocker checks'] += 1


def main():
    suites = [
        ('selection and MIS', selection_and_mis_suite),
        ('walk recurrence', walk_oracle_suite),
        ('fixed-degree r-graphs', rotated_trials),
        ('r-graph edge-case regressions', rgraph_edge_case_regressions),
        ('bipartite 0/1 costs', weighted_face_suite),
        ('Taylor columns and slots', slot_suite),
        ('subspace dimension tests', overlap_suite),
        ('pairwise sampling', sample_suite),
        ('paired routing and 4a-blocker', paired_suite),
    ]
    for name, work in suites:
        C = Counter()
        work(C)
        check(sum(C.values()) > 0, 'empty suite')
        print(
            name,
            ', '.join('%s=%d' % (key, C[key]) for key in sorted(C)),
            flush=True,
        )
    print(f'PASS all {len(suites)} suites')


if __name__ == '__main__':
    main()
