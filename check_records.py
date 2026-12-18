#!/usr/bin/env python3
"""Exact census checker for OEIS A233341 (stdlib only)."""
import argparse
import sys
from array import array


def build_gpf(limit):
    gpf = array('I', [0]) * (limit + 1)
    for i in range(2, limit + 1):
        if gpf[i] == 0:
            gpf[i::i] = array('I', [i]) * (limit // i)
    if limit >= 1:
        gpf[1] = 1
    return gpf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=int, default=5000000, metavar='N')
    args = ap.parse_args()
    limit = args.limit
    if not 1 <= limit <= 100000000:
        ap.error(f"--limit must be in 1..100000000, got {limit}")

    g = build_gpf(limit)
    d = array('I', [0]) * (limit + 1)
    a = [0]
    nextn = 1

    def factor_distinct(mm):
        out = []
        while mm > 1:
            pp = g[mm]
            out.append(pp)
            while mm % pp == 0:
                mm //= pp
        return out

    # Multi-start forward scan state per depth n: [U, K, winning y].
    # Starts y of depth n are considered ascending (m increases in the loop);
    # U is the running minimum of v(y) = least y+p <= limit over prime
    # divisors p of y with gpf[y+p] = p (minimum taken across all valid p).
    # Once y+2 >= U later starts are skipped, since v(y) >= y+2 >= U
    # cannot improve the running minimum.
    scan = {}

    for m in range(1, limit + 1):
        v = d[m - g[m]] + 1
        d[m] = v
        if v == nextn:
            a.append(m)
            nextn += 1
        if v >= 2:
            st = scan.get(v)
            if st is None:
                st = scan[v] = [0, 0, 0]
            if st[0] and m + 2 >= st[0]:
                continue
            st[1] += 1
            best = 0
            for p in factor_distinct(m):
                if m + p <= limit and g[m + p] == p and (not best or m + p < best):
                    best = m + p
            if best and (not st[0] or best < st[0]):
                st[0] = best
                st[2] = m
    terms = len(a) - 1
    print(f"terms: {terms}")
    if terms:
        print(f"a({terms}) = {a[terms]}")

    # Consecutive records chained by r; check every no-3 triple satisfies
    # the transition constraints, including x%3 == z%3.
    linked = []
    for i in range(1, terms - 1):
        x, y, z = a[i], a[i + 1], a[i + 2]
        if y - g[y] == x and z - g[z] == y:
            linked.append((i, x, y, z))
    no3 = 0
    for i, x, y, z in linked:
        if x % 3 and y % 3 and z % 3:
            no3 += 1
            p, q = g[y], g[z]
            if not (q < p and (q + p) % 3 == 0 and y % (p * q) == 0
                    and y >= 2 * p * q and x % 3 == z % 3):
                raise AssertionError(
                    f"triple n={i}: x={x} y={y} z={z} p={p} q={q} fails constraints")
    print(f"triples: {len(linked)}")
    print(f"subset no-div-3: {no3}")

    # Overlapping no-3 windows of length 4 and 5 starting at triple starts.
    idx = {t[0] for t in linked if t[1] % 3 and t[2] % 3 and t[3] % 3}
    w4 = sum(1 for i in idx if i + 1 in idx)
    w5 = sum(1 for i in idx if i + 1 in idx and i + 2 in idx)
    print(f"no-3 windows len4: {w4}")
    print(f"no-3 windows len5: {w5}")

    # Extension rule at d=3 over any prime divisor p>=3 of a(n)
    factor = [None] * (terms + 1)

    def primes_of(n):
        if factor[n] is None:
            factor[n] = factor_distinct(a[n])
        return factor[n]

    hitset = set()
    bad = 0
    for n in range(1, terms):
        m, b = a[n], a[n + 1]
        applied = False
        for p in primes_of(n):
            if p < 3:
                continue
            c = m // p
            if p <= g[b] and (c + 1) % 3 == 0 and c + 1 <= 3 * p:
                applied = True
                if not (b == p * (c + 1) and b % 3 == 0):
                    bad += 1
                    print(f"discrepancy at n={n}: m={m} b={b} p={p}")
        if applied:
            hitset.add(n)
    print(f"extension hits (d=3, any prime divisor): {len(hitset)}")
    print(f"discrepancies: {bad}")
    if bad:
        sys.exit(1)

    # Forward certificates: least prime divisor p of m=a(n) with r(m+p)=m,
    # so u=m+p is a depth-(n+1) candidate. If no start y with m<y<u-2 has
    # depth n (the endpoint y=u-2 itself is permitted at depth n), then u
    # is minimal and must equal a(n+1). Checked directly against the depth
    # array, so no second depth-n start needs to exist in the census.
    eligible = 0
    certs = 0
    certset = set()
    certdiv3 = 0
    overlap = 0
    firstdiv3 = None
    for n in range(2, terms):
        m = a[n]
        p = None
        for q in sorted(primes_of(n)):
            if m + q <= limit and g[m + q] == q:
                p = q
                break
        if p is None:
            continue
        u = m + p
        eligible += 1
        if not any(d[y] == n for y in range(m + 1, u - 2)):
            certs += 1
            certset.add(n)
            if a[n + 1] != u:
                raise AssertionError(
                    f"certificate n={n}: m={m} p={p} u={u} but a({n+1})={a[n+1]}")
            if u % 3 == 0:
                certdiv3 += 1
                if firstdiv3 is None:
                    firstdiv3 = (n, m, p, u)
            if n in hitset:
                overlap += 1
    print(f"forward eligible: {eligible}")
    print(f"forward certs: {certs}")
    print(f"forward certs divisible by 3: {certdiv3}")
    print(f"forward cert overlap with extension hits: {overlap}")
    if firstdiv3:
        n, m, p, u = firstdiv3
        print(f"first cert divisible by 3: n={n} m={m} p={p} u={u}")

    # Multi-start scan analysis: strict verification that the running
    # minimum U over all depth-n starts equals a(n+1) at every depth, and
    # that K==1 exactly captures the single-start certificate depths.
    fails = 0
    ms_match = 0
    ms_linked = 0
    ms_unlinked = 0
    ms_div3_linked = 0
    ms_div3_unlinked = 0
    ms_maxK = 0
    ms_maxK_n = 0
    hist = {}
    for n in range(2, terms):
        st = scan.get(n)
        if st is None or not st[0]:
            print(f"multi-start failure at n={n}: no U")
            fails += 1
            continue
        U, K, win = st
        if U != a[n + 1]:
            print(f"multi-start failure at n={n}: U={U} != a({n+1})={a[n+1]}")
            fails += 1
            continue
        if (K == 1) != (n in certset):
            print(f"multi-start failure at n={n}: K={K} but cert membership {n in certset}")
            fails += 1
        ms_match += 1
        if win == a[n]:
            ms_linked += 1
            if U % 3 == 0:
                ms_div3_linked += 1
        else:
            ms_unlinked += 1
            if U % 3 == 0:
                ms_div3_unlinked += 1
        hist[K] = hist.get(K, 0) + 1
        if K > ms_maxK:
            ms_maxK = K
            ms_maxK_n = n
    print(f"multi-start verified: {ms_match} of {max(terms - 2, 0)} depths")
    print(f"multi-start linked: {ms_linked} unlinked: {ms_unlinked}")
    print(f"multi-start U div by 3 linked: {ms_div3_linked} unlinked: {ms_div3_unlinked}")
    print(f"multi-start K max: {ms_maxK} at n={ms_maxK_n}")
    print(f"multi-start K histogram: {dict(sorted(hist.items()))}")
    if fails:
        print(f"multi-start failures: {fails}")
        sys.exit(1)


if __name__ == '__main__':
    main()
