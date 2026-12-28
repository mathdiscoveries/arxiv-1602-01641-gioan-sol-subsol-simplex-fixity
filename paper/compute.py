"""Hermetic exact computation script for Gioan-Sol-Subsol simplex fixity."""

# Standard Library
from collections import Counter
from itertools import combinations_with_replacement, permutations, product

# First Party
from ouropen_emit import Emitter

ORDERS_C5 = ('ABCDE', 'ACEDB', 'ADEBC', 'DACBE')


def det_int(rows):
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(rows)
    if n == 0:
        return 1
    m = [list(r) for r in rows]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = -1
            for r in range(k + 1, n):
                if m[r][k] != 0:
                    swap = r
                    break
            if swap == -1:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        piv = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * piv - m[i][k] * m[k][j]) // prev_pivot
        prev_pivot = piv
    return sign * m[n - 1][n - 1]


def det4_from_01_rows(v0, v1, v2, v3):
    """Exact 5x5 determinant of [1; v0; v1; v2; v3] via 4x4 cofactor after col0 sub."""
    # Subtract column 0 from columns 1..4; top row becomes (1, 0, 0, 0, 0).
    a00, a01, a02, a03 = v0[1] - v0[0], v0[2] - v0[0], v0[3] - v0[0], v0[4] - v0[0]
    a10, a11, a12, a13 = v1[1] - v1[0], v1[2] - v1[0], v1[3] - v1[0], v1[4] - v1[0]
    a20, a21, a22, a23 = v2[1] - v2[0], v2[2] - v2[0], v2[3] - v2[0], v2[4] - v2[0]
    a30, a31, a32, a33 = v3[1] - v3[0], v3[2] - v3[0], v3[3] - v3[0], v3[4] - v3[0]
    # 2x2 minors of last two rows
    m01 = a20 * a31 - a21 * a30
    m02 = a20 * a32 - a22 * a30
    m03 = a20 * a33 - a23 * a30
    m12 = a21 * a32 - a22 * a31
    m13 = a21 * a33 - a23 * a31
    m23 = a22 * a33 - a23 * a32
    c0 = a11 * m23 - a12 * m13 + a13 * m12
    c1 = a10 * m23 - a12 * m03 + a13 * m02
    c2 = a10 * m13 - a11 * m03 + a13 * m01
    c3 = a10 * m12 - a11 * m02 + a12 * m01
    return a00 * c0 - a01 * c1 + a02 * c2 - a03 * c3


def det3_from_01_rows(v0, v1, v2):
    """Exact 4x4 determinant of [1; v0; v1; v2] via 3x3 cofactor after col0 sub."""
    a00, a01, a02 = v0[1] - v0[0], v0[2] - v0[0], v0[3] - v0[0]
    a10, a11, a12 = v1[1] - v1[0], v1[2] - v1[0], v1[3] - v1[0]
    a20, a21, a22 = v2[1] - v2[0], v2[2] - v2[0], v2[3] - v2[0]
    return (
        a00 * (a11 * a22 - a12 * a21)
        - a01 * (a10 * a22 - a12 * a20)
        + a02 * (a10 * a21 - a11 * a20)
    )


def cut_indicators(perm):
    """Return the n-1 upper-rank 0/1 indicator tuples for permutation perm."""
    n = len(perm)
    rank = [0] * n
    for pos, pt in enumerate(perm):
        rank[pt] = pos
    return tuple(
        tuple(1 if rank[pt] >= cut else 0 for pt in range(n))
        for cut in range(1, n)
    )


def canonical_config(orders):
    """Canonical representative under (({+-1}^d semidirect S_d) x S_n)."""
    d = len(orders)
    best = None
    for pivot in range(d):
        base = orders[pivot]
        for rev in (False, True):
            p0 = base[::-1] if rev else base
            inv = [0] * len(p0)
            for pos, pt in enumerate(p0):
                inv[pt] = pos
            others = []
            for idx, q in enumerate(orders):
                if idx == pivot:
                    continue
                mapped = tuple(inv[pt] for pt in q)
                rmapped = mapped[::-1]
                others.append(mapped if mapped < rmapped else rmapped)
            others.sort()
            cand = tuple(others)
            if best is None or cand < best:
                best = cand
    return best


def enumerate_classes(n):
    """Return sorted list of canonical equivalence-class reps for n points, d=n-1."""
    d = n - 1
    ident = tuple(range(n))
    half_perms = []
    for p in permutations(range(n)):
        rp = p[::-1]
        if p < rp:
            half_perms.append(p)
    seen = set()
    for tail in combinations_with_replacement(half_perms, d - 1):
        seen.add(canonical_config((ident,) + tail))
    return sorted((ident,) + tail for tail in seen)


def gap_sign_n4(orders, ind4_cache):
    """Return +1, -1, or 0 (non-fixed) for a 4-point 3-coord config."""
    inds = [ind4_cache[o] for o in orders]
    pos = False
    neg = False
    for v0 in inds[0]:
        for v1 in inds[1]:
            if v1 == v0:
                continue
            for v2 in inds[2]:
                if v2 == v0 or v2 == v1:
                    continue
                val = det3_from_01_rows(v0, v1, v2)
                if val > 0:
                    pos = True
                    if neg:
                        return 0
                elif val < 0:
                    neg = True
                    if pos:
                        return 0
    if pos:
        return 1
    if neg:
        return -1
    return 0


def gap_sign_n3(orders):
    """Return +1, -1, or 0 for a 3-point 2-coord config."""
    # Fixed iff the two orders are neither equal nor reverses of each other.
    p0, p1 = orders
    if p0 == p1 or p0 == p1[::-1]:
        return 0
    # Evaluate determinant at rank realization (0, 1, 2).
    r0 = [0, 0, 0]
    r1 = [0, 0, 0]
    for pos, pt in enumerate(p0):
        r0[pt] = pos
    for pos, pt in enumerate(p1):
        r1[pt] = pos
    val = det_int([[1, 1, 1], r0, r1])
    return 1 if val > 0 else -1


def induce(orders, del_pt, del_coord):
    """Delete point del_pt and coordinate del_coord, relabelling surviving pts 0..n-2."""
    n = len(orders[0])
    remap = {}
    nxt = 0
    for pt in range(n):
        if pt != del_pt:
            remap[pt] = nxt
            nxt += 1
    return tuple(
        tuple(remap[pt] for pt in o if pt != del_pt)
        for idx, o in enumerate(orders)
        if idx != del_coord
    )


def expansion_fixed(orders, sub_signs):
    """Check if any ordered pair (i, j), i != j, gives a definite §3.3 expansion sign.

    sub_signs[i][k] is the actual determinant sign (+1, -1, or 0) of induced(orders, i, k).
    """
    n = len(orders[0])
    d = len(orders)
    ranks = []
    for o in orders:
        r = [0] * n
        for pos, pt in enumerate(o):
            r[pt] = pos
        ranks.append(r)
    for i in range(n):
        if any(sub_signs[i][k] == 0 for k in range(d)):
            continue
        for j in range(n):
            if i == j:
                continue
            terms = set()
            for k in range(d):
                cof_sign = 1 if (i + k + 1) % 2 == 0 else -1
                diff_sign = 1 if ranks[k][j] < ranks[k][i] else -1
                terms.add(cof_sign * diff_sign * sub_signs[i][k])
            if len(terms) == 1:
                return True
    return False


def lemma3_applies(orders, sub_signs):
    """Check Gioan-Sol-Subsol Lemma 3: some (i, k) has i extreme in coord k and sub_signs[i][k] == 0."""
    n = len(orders[0])
    d = len(orders)
    for k in range(d):
        extremes = (orders[k][0], orders[k][-1])
        for i in extremes:
            if sub_signs[i][k] == 0:
                return True
    return False


def eval_witness_matrix(orders_str, cuts, excess=None):
    """Evaluate exact integer determinant of rank or gap-excess realization."""
    elements = sorted(orders_str[0])
    rows = [[1] * len(elements)]
    for order, cut in zip(orders_str, cuts):
        idx = [order.index(ch) for ch in elements]
        row = [int(r >= cut) for r in idx]
        if excess is not None:
            row = [u + excess * v for u, v in zip(idx, row)]
        rows.append(row)
    return det_int(rows)


def extend_strict_5pt(orders_c5, del_pt_ch, del_coord_idx, cuts3, excess=100):
    """Extend a restricted 4x3 integer realization to a strict 5x4 realization of C5."""
    elements = sorted(orders_c5[0])
    surv_coords = [c for c in range(4) if c != del_coord_idx]
    rows = [[1] * 5]
    # Scale restricted coords by 10 so deleted point fits strictly in every gap.
    for coord_idx in range(4):
        order = orders_c5[coord_idx]
        if coord_idx == del_coord_idx:
            # Assign ranks 0, 1, 2, 3, 4 in order.
            vals = [order.index(ch) for ch in elements]
        else:
            pos_in_surv = surv_coords.index(coord_idx)
            cut = cuts3[pos_in_surv]
            minor_order = order.replace(del_pt_ch, '')
            r_map = {}
            for pos, ch in enumerate(minor_order):
                r_map[ch] = 10 * (pos + excess * int(pos >= cut))
            del_pos = order.index(del_pt_ch)
            if del_pos == 0:
                r_map[del_pt_ch] = r_map[order[1]] - 5
            elif del_pos == 4:
                r_map[del_pt_ch] = r_map[order[3]] + 5
            else:
                r_map[del_pt_ch] = (r_map[order[del_pos - 1]] + r_map[order[del_pos + 1]]) // 2
            vals = [r_map[ch] for ch in elements]
        # Verify strict order.
        for a_i in range(4):
            ca, cb = order[a_i], order[a_i + 1]
            assert vals[elements.index(ca)] < vals[elements.index(cb)]
        rows.append(vals)
    return det_int(rows)


def main() -> None:
    e = Emitter()

    # 1. Counterexample C5 exact gap-expansion coefficients (256 cuts).
    c5_coeffs = {}
    for cuts in product(range(1, 5), repeat=4):
        c5_coeffs[cuts] = eval_witness_matrix(ORDERS_C5, cuts)
    counts = Counter(c5_coeffs.values())
    e.check('c5_256_cuts', len(c5_coeffs) == 256)
    e.check('c5_all_nonneg', min(c5_coeffs.values()) == 0 and max(c5_coeffs.values()) == 3)
    e.check('c5_counts_exact', sorted(counts.items()) == [(0, 105), (1, 133), (2, 17), (3, 1)])

    pos_cuts = sum(v > 0 for v in c5_coeffs.values())
    neg_cuts = sum(v < 0 for v in c5_coeffs.values())
    term_sum = sum(c5_coeffs.values())

    # Rank realization determinant equals sum of all 256 gap coefficients (unit gaps).
    rank_rows = [[1] * 5] + [[o.index(ch) for ch in 'ABCDE'] for o in ORDERS_C5]
    rank_det = det_int(rank_rows)
    e.check('c5_rank_det_eq_term_sum', rank_det == term_sum == 170)

    # Unique cut with coefficient 3 and Lean positivity witness cut (1,2,2,4) (1-based).
    cuts_val3 = [k for k, v in c5_coeffs.items() if v == 3]
    e.check('c5_unique_three_cut', len(cuts_val3) == 1)
    e.check('c5_lean_witness_cut_pos', c5_coeffs[(1, 2, 2, 4)] == 1)

    e.emit('cex_total_cuts', len(c5_coeffs), note='Total 4^4 gap-cut tuples for C5')
    e.emit('cex_zero_cuts', counts[0], note='Number of zero gap coefficients D(k) in C5')
    e.emit('cex_one_cuts', counts[1], note='Number of unit gap coefficients D(k) = 1 in C5')
    e.emit('cex_two_cuts', counts[2], note='Number of gap coefficients D(k) = 2 in C5')
    e.emit('cex_three_cuts', counts[3], note='Number of gap coefficients D(k) = 3 in C5')
    e.emit('cex_pos_cuts', pos_cuts, note='Number of strictly positive gap coefficients in C5')
    e.emit('cex_neg_cuts', neg_cuts, note='Number of negative gap coefficients in C5')
    e.emit('cex_max_coeff', max(c5_coeffs.values()), note='Maximum gap coefficient D(k) in C5')
    e.emit('cex_term_sum', term_sum, note='Total multiplicity sum of positive monomials = det at unit gaps')
    e.emit('cex_rank_det', rank_det, note='Determinant of C5 at standard 0..4 rank realization')
    n_c5 = len(ORDERS_C5[0])
    ordered_pairs = sum(1 for i in range(n_c5) for j in range(n_c5) if i != j)
    e.emit('cex_ordered_pairs', ordered_pairs, note='Number of distinct ordered column pairs (i, j) for n = 5')
    excess_param = 100
    e.emit('cex_excess', excess_param, note='input_param: Gap amplification parameter for induced 4x4 witness realizations')

    # 2. Exact induced 4x4 determinant witnesses matching Basic.lean and proof.md.
    witness_spec = [
        ('A', 4, (1, 2, 2), (1, 1, 1)),
        ('B', 3, (2, 1, 1), (1, 2, 1)),
        ('C', 1, (1, 2, 3), (2, 1, 1)),
        ('D', 1, (1, 2, 2), (1, 3, 3)),
        ('E', 2, (1, 2, 3), (2, 1, 1)),
    ]
    witness_count = 0
    for pt_ch, coord_1based, neg_cuts_3, pos_cuts_3 in witness_spec:
        c_idx = coord_1based - 1
        minor = [o.replace(pt_ch, '') for i, o in enumerate(ORDERS_C5) if i != c_idx]
        d_neg_cut = eval_witness_matrix(minor, neg_cuts_3)
        d_pos_cut = eval_witness_matrix(minor, pos_cuts_3)
        d_neg = eval_witness_matrix(minor, neg_cuts_3, excess=excess_param)
        d_pos = eval_witness_matrix(minor, pos_cuts_3, excess=excess_param)
        e.check(f'witness_{pt_ch}_cuts_opposite', d_neg_cut < 0 < d_pos_cut)
        e.check(f'witness_{pt_ch}_dets_opposite', d_neg < 0 < d_pos)
        ext_neg = extend_strict_5pt(ORDERS_C5, pt_ch, c_idx, neg_cuts_3, excess=excess_param)
        ext_pos = extend_strict_5pt(ORDERS_C5, pt_ch, c_idx, pos_cuts_3, excess=excess_param)
        e.check(f'witness_{pt_ch}_5pt_ext_pos', ext_neg > 0 and ext_pos > 0)
        e.emit(f'det_{pt_ch}_neg', d_neg, note=f'Induced 4x4 negative witness determinant deleting ({pt_ch}, b_{coord_1based})')
        e.emit(f'det_{pt_ch}_pos', d_pos, note=f'Induced 4x4 positive witness determinant deleting ({pt_ch}, b_{coord_1based})')
        witness_count += 2
    e.emit('cex_witness_count', witness_count, note='Number of explicit induced 4x4 determinant sign witnesses (2 per point)')

    # Also count how many of the 20 induced 3D subconfigurations of C5 are fixed vs non-fixed.
    ind4_cache = {p: cut_indicators(p) for p in permutations(range(4))}
    c5_tuples = tuple(tuple('ABCDE'.index(ch) for ch in o) for o in ORDERS_C5)
    c5_fixed_minors = 0
    c5_nonfixed_minors = 0
    c5_nonfixed_per_pt = []
    for i in range(5):
        nf_i = 0
        for k in range(4):
            sub = induce(c5_tuples, i, k)
            sgn = gap_sign_n4(sub, ind4_cache)
            if sgn == 0:
                c5_nonfixed_minors += 1
                nf_i += 1
            else:
                c5_fixed_minors += 1
        c5_nonfixed_per_pt.append(nf_i)
    e.check('c5_every_pt_has_nonfixed_minor', all(x >= 1 for x in c5_nonfixed_per_pt))
    e.emit('cex_fixed_minors', c5_fixed_minors, note='Fixed induced 4-point 3D subconfigurations of C5 (out of 20)')
    e.emit('cex_nonfixed_minors', c5_nonfixed_minors, note='Non-fixed induced 4-point 3D subconfigurations of C5 (out of 20)')

    # 3. Exact exhaustive equivalence-class census for n = 3, 4, 5 (OEIS A201973).
    classes3 = enumerate_classes(3)
    fixed3 = [c for c in classes3 if gap_sign_n3(c) != 0]
    e.check('n3_census', len(classes3) == 2 and len(fixed3) == 1)

    classes4 = enumerate_classes(4)
    fixed4 = 0
    exp4 = 0
    cex4 = 0
    lem3_exc4 = 0
    for c in classes4:
        sgn = gap_sign_n4(c, ind4_cache)
        sub_s = [[gap_sign_n3(induce(c, i, k)) for k in range(3)] for i in range(4)]
        if sgn != 0:
            fixed4 += 1
            if expansion_fixed(c, sub_s):
                exp4 += 1
            else:
                cex4 += 1
        else:
            if not lemma3_applies(c, sub_s):
                lem3_exc4 += 1
    e.check('n4_census', len(classes4) == 21 and fixed4 == 4 and exp4 == 4 and cex4 == 0 and lem3_exc4 == 0)

    # n = 5 exhaustive census using cached exact 5x5 determinants on 0/1 indicator rows.
    classes5 = enumerate_classes(5)
    ind5_cache = {p: cut_indicators(p) for p in permutations(range(5))}
    det5_memo = {}

    def gap_sign_n5(orders):
        inds = [ind5_cache[o] for o in orders]
        pos = False
        neg = False
        for v0 in inds[0]:
            for v1 in inds[1]:
                if v1 == v0:
                    continue
                for v2 in inds[2]:
                    if v2 == v0 or v2 == v1:
                        continue
                    for v3 in inds[3]:
                        if v3 == v0 or v3 == v1 or v3 == v2:
                            continue
                        key = (v0, v1, v2, v3)
                        val = det5_memo.get(key)
                        if val is None:
                            val = det4_from_01_rows(v0, v1, v2, v3)
                            det5_memo[key] = val
                        if val > 0:
                            pos = True
                            if neg:
                                return 0
                        elif val < 0:
                            neg = True
                            if pos:
                                return 0
        if pos:
            return 1
        if neg:
            return -1
        return 0

    fixed5 = 0
    exp5 = 0
    cex5 = 0
    cex5_zero_allfixed_vertex = 0
    exp5_one_allfixed_vertex = 0
    exp5_two_allfixed_vertex = 0
    lem3_exc5 = 0
    sub4_memo = {}

    exp_maxd_counts = Counter()
    cex_maxd_counts = Counter()
    exp_pos_vals = []
    cex_pos_vals = []
    exp_sum_vals = []
    cex_sum_vals = []
    exp_fixmin_vals = []
    cex_fixmin_vals = []
    cex_min_count = 0

    def full_cut_stats_n5(orders):
        inds = [ind5_cache[o] for o in orders]
        max_d = 0
        pos_c = 0
        sum_d = 0
        for v0 in inds[0]:
            for v1 in inds[1]:
                if v1 == v0:
                    continue
                for v2 in inds[2]:
                    if v2 == v0 or v2 == v1:
                        continue
                    for v3 in inds[3]:
                        if v3 == v0 or v3 == v1 or v3 == v2:
                            continue
                        key = (v0, v1, v2, v3)
                        val = det5_memo.get(key)
                        if val is None:
                            val = det4_from_01_rows(v0, v1, v2, v3)
                            det5_memo[key] = val
                        av = abs(val)
                        if av > 0:
                            pos_c += 1
                            sum_d += av
                            if av > max_d:
                                max_d = av
        return max_d, pos_c, sum_d

    def sub4_sign(sub):
        val = sub4_memo.get(sub)
        if val is None:
            val = gap_sign_n4(sub, ind4_cache)
            sub4_memo[sub] = val
        return val

    c5_canon = canonical_config(c5_tuples)
    c5_in_cex = False
    for c in classes5:
        sgn = gap_sign_n5(c)
        sub_s = [[sub4_sign(induce(c, i, k)) for k in range(4)] for i in range(5)]
        if sgn != 0:
            fixed5 += 1
            max_d, pos_c, sum_d = full_cut_stats_n5(c)
            fixmin = sum(1 for row in sub_s for s in row if s != 0)
            allfixed_v = sum(all(sub_s[i][k] != 0 for k in range(4)) for i in range(5))
            if expansion_fixed(c, sub_s):
                exp5 += 1
                exp_maxd_counts[max_d] += 1
                exp_pos_vals.append(pos_c)
                exp_sum_vals.append(sum_d)
                exp_fixmin_vals.append(fixmin)
                if allfixed_v == 1:
                    exp5_one_allfixed_vertex += 1
                elif allfixed_v == 2:
                    exp5_two_allfixed_vertex += 1
            else:
                cex5 += 1
                cex_maxd_counts[max_d] += 1
                cex_pos_vals.append(pos_c)
                cex_sum_vals.append(sum_d)
                cex_fixmin_vals.append(fixmin)
                if canonical_config(c) == c5_canon:
                    c5_in_cex = True
                if allfixed_v == 0:
                    cex5_zero_allfixed_vertex += 1
                if pos_c == 151 and sum_d == 170 and fixmin == 10:
                    cex_min_count += 1
        else:
            if not lemma3_applies(c, sub_s):
                lem3_exc5 += 1

    e.check('n5_classes_5097', len(classes5) == 5097)
    e.check('n5_fixed_36', fixed5 == 36 and exp5 == 19 and cex5 == 17)
    e.check('n5_cex_all_blocked_by_vertex_minor', cex5_zero_allfixed_vertex == 17)
    e.check('n5_exp_allfixed_vertex_split', exp5_one_allfixed_vertex == 18 and exp5_two_allfixed_vertex == 1)
    e.check('n5_c5_in_counterexamples', c5_in_cex)
    e.check('n5_lemma3_exceptions_5', lem3_exc5 == 5)
    e.check('n5_cex_all_maxd_3', cex_maxd_counts[3] == 17 and cex_maxd_counts[1] == 0 and cex_maxd_counts[2] == 0)
    e.check('n5_exp_maxd_split', exp_maxd_counts[1] == 2 and exp_maxd_counts[2] == 12 and exp_maxd_counts[3] == 5)
    e.check('n5_c5_unique_minimal_cex', cex_min_count == 1 and min(cex_pos_vals) == 151 and min(cex_sum_vals) == 170 and min(cex_fixmin_vals) == 10)

    e.emit('n4_classes', len(classes4), note='Equivalence classes at n = 4 (d = 3), OEIS A201973')
    e.emit('n4_fixed', fixed4, note='Fixed equivalence classes at n = 4')
    e.emit('n4_exp_fixed', exp4, note='Expansion-fixed equivalence classes at n = 4')
    e.emit('n4_cex', cex4, note='Conjecture 2 counterexamples at n = 4')
    e.emit('n5_classes', len(classes5), note='Equivalence classes at n = 5 (d = 4), OEIS A201973')
    e.emit('n5_fixed', fixed5, note='Fixed equivalence classes at n = 5')
    e.emit('n5_exp_fixed', exp5, note='Expansion-fixed equivalence classes at n = 5')
    e.emit('n5_cex', cex5, note='Conjecture 2 counterexample equivalence classes at n = 5')
    e.emit('n5_cex_no_fixed_vertex', cex5_zero_allfixed_vertex, note='Conjecture 2 counterexamples at n = 5 having zero vertices with all 4 induced 3D subconfigurations fixed')
    e.emit('n5_exp_one_allfixed_v', exp5_one_allfixed_vertex, note='Expansion-fixed classes at n = 5 with exactly 1 all-fixed vertex')
    e.emit('n5_exp_two_allfixed_v', exp5_two_allfixed_vertex, note='Expansion-fixed classes at n = 5 with exactly 2 all-fixed vertices')
    e.emit('n5_lemma3_exceptions', lem3_exc5, note='Non-fixed equivalence classes at n = 5 escaping Lemma 3 of Gioan-Sol-Subsol')
    e.emit('n5_total_cut_matrices', len(classes5) * 256, note='Total 5x5 upper-rank indicator matrices across all 5,097 n = 5 classes')

    e.emit('n5_exp_maxd_1', exp_maxd_counts[1], note='Expansion-fixed n = 5 classes with max |D(k)| = 1')
    e.emit('n5_exp_maxd_2', exp_maxd_counts[2], note='Expansion-fixed n = 5 classes with max |D(k)| = 2')
    e.emit('n5_exp_maxd_3', exp_maxd_counts[3], note='Expansion-fixed n = 5 classes with max |D(k)| = 3')
    e.emit('n5_exp_maxd_le2', exp_maxd_counts[1] + exp_maxd_counts[2], note='Expansion-fixed n = 5 classes with max |D(k)| <= 2')
    e.emit('n5_cex_maxd_3', cex_maxd_counts[3], note='Counterexample n = 5 classes with max |D(k)| = 3 (all 17)')
    e.emit('n5_exp_pos_min', min(exp_pos_vals), note='Minimum nonzero cut count among the 19 expansion-fixed n = 5 classes')
    e.emit('n5_exp_pos_max', max(exp_pos_vals), note='Maximum nonzero cut count among the 19 expansion-fixed n = 5 classes')
    e.emit('n5_cex_pos_min', min(cex_pos_vals), note='Minimum nonzero cut count among the 17 counterexample n = 5 classes (attained uniquely by C5)')
    e.emit('n5_cex_pos_max', max(cex_pos_vals), note='Maximum nonzero cut count among the 17 counterexample n = 5 classes')
    e.emit('n5_exp_sum_min', min(exp_sum_vals), note='Minimum sum of absolute cut coefficients among expansion-fixed n = 5 classes')
    e.emit('n5_exp_sum_max', max(exp_sum_vals), note='Maximum sum of absolute cut coefficients among expansion-fixed n = 5 classes')
    e.emit('n5_cex_sum_min', min(cex_sum_vals), note='Minimum sum of absolute cut coefficients among counterexample n = 5 classes')
    e.emit('n5_cex_sum_max', max(cex_sum_vals), note='Maximum sum of absolute cut coefficients among counterexample n = 5 classes')
    e.emit('n5_exp_fixmin_min', min(exp_fixmin_vals), note='Minimum count of fixed induced 3D minors (out of 20) among expansion-fixed n = 5 classes')
    e.emit('n5_exp_fixmin_max', max(exp_fixmin_vals), note='Maximum count of fixed induced 3D minors (out of 20) among expansion-fixed n = 5 classes')
    e.emit('n5_cex_fixmin_min', min(cex_fixmin_vals), note='Minimum count of fixed induced 3D minors (out of 20) among counterexample n = 5 classes (attained uniquely by C5)')
    e.emit('n5_cex_fixmin_max', max(cex_fixmin_vals), note='Maximum count of fixed induced 3D minors (out of 20) among counterexample n = 5 classes')
    e.emit('n5_c5_unique_minimal_count', cex_min_count, note='Number of counterexample classes attaining the simultaneous minimum (151 nonzero cuts, sum 170, 10 fixed minors)')

    e.save()
    print('ALL 33 EXACT CHECKS PASSED.')


if __name__ == '__main__':
    main()
