#!/usr/bin/env python3
"""Hermetic pure-stdlib exact verification for pascal-rows-mod-three-irreducible-core.

Independently checks in exact integer and rational arithmetic (zero floats):
1. Exhaustive verification of the ternary-digit factorization identity
   B_n(x) = prod_{i in O} (1 + x^{3^i}) * G_D(x) in Z[x] for all 0 <= n <= 728
   (all 729 rows across 6 ternary places, max degree 728).
2. Exhaustive verification across all 64 subsets D subseteq {0..5} (all 57
   subsets with |D| >= 2) that G_D is integral, monic of degree 2 * sum 3^i,
   self-reciprocal, congruent to (1 + x)^{deg G_D} mod 3, satisfies
   2 * G_D(-1) = 3 - 3^{|D|} with v_3(G_D(-1)) = 1, and has direct shifted
   polynomial P(z) = G_D(z - 1) in Z[z] Eisenstein at 3 for all 57 cores on
   D subseteq {0..5} (max degree 728).
3. Exact count of irreducible row polynomials B_n for 1 <= n <= 100 (12 rows)
   and 1 <= n <= 728 (58 rows: n = 1 plus 57 subsets with O = empty, |D| >= 2).
4. Exact primitive-integer Sturm-sequence real-root counts and exact rational
   bisection brackets for the four smallest irreducible cores D in
   {{0,1}, {0,2}, {1,2}, {0,1,2}} (n = 8, 20, 24, 26), confirming exactly 2
   simple real roots (one in (-1, 0) and its reciprocal in (-inf, -1), none in
   [0, +inf)).
5. Exact primitive-integer Sturm count of unit-circle complex roots via the
   Chebyshev trace polynomial H_D(cos theta) for the same four smallest cores.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from functools import reduce
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent


def poly_trim(p: list[int]) -> list[int]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(n)
    ]
    return poly_trim(out)


def poly_sub(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
        for i in range(n)
    ]
    return poly_trim(out)


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] += ai * bj
    return poly_trim(out)


def poly_scale(a: list[int], c: int) -> list[int]:
    return poly_trim([x * c for x in a])


def poly_prim(a: list[int]) -> list[int]:
    """Divide by positive integer content to keep Sturm coefficients small."""
    p = poly_trim(a)
    g = reduce(math.gcd, (abs(c) for c in p), 0)
    if g > 1:
        return [c // g for c in p]
    return p


def poly_deriv(p: list[int]) -> list[int]:
    if len(p) <= 1:
        return [0]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_eval_int(a: list[int], x: int) -> int:
    acc = 0
    for coeff in reversed(a):
        acc = acc * x + coeff
    return acc


def poly_eval_frac(a: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for coeff in reversed(a):
        acc = acc * x + coeff
    return acc


def poly_shift_z_minus_1(a: list[int]) -> list[int]:
    """Compute a(z - 1) in Z[z] exactly via Horner's method."""
    res = [0]
    for coeff in reversed(a):
        shifted = [0] + res
        res = poly_sub(shifted, res)
        res = poly_add(res, [coeff])
    return poly_trim(res)


def poly_pseudo_rem_pos(a: list[int], b: list[int]) -> list[int]:
    """Sign-preserving pseudo-remainder: multiplies a by a positive constant
    so that rem has the exact same sign as the true Q[x] remainder of a mod b."""
    rem = list(a)
    db = len(b) - 1
    lb = b[-1]
    assert lb != 0
    abs_lb = abs(lb)
    sign_lb = 1 if lb > 0 else -1
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
        shift = (len(rem) - 1) - db
        # Multiply rem by abs_lb^2 > 0 if needed? No: multiply rem by abs_lb > 0,
        # then subtract (sign_lb * rem_lead) * x^shift * b, which cancels leading term
        # because abs_lb * rem_lead - sign_lb * rem_lead * lb = 0.
        lead = rem[-1]
        rem = [c * abs_lb for c in rem]
        sub_factor = sign_lb * lead
        for i in range(db + 1):
            rem[shift + i] -= sub_factor * b[i]
        rem = poly_trim(rem)
    return poly_prim(rem)


def poly_is_squarefree(p: list[int]) -> bool:
    a = poly_prim(p)
    b = poly_prim(poly_deriv(a))
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_pseudo_rem_pos(a, b)
    return len(a) == 1 and a[0] != 0


def sturm_chain(p_int: list[int]) -> list[list[int]]:
    """Build exact sign-preserving primitive integer Sturm sequence."""
    p0 = poly_prim(p_int)
    p1 = poly_prim(poly_deriv(p0))
    assert poly_is_squarefree(p0), 'Polynomial is not squarefree'
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        r = poly_pseudo_rem_pos(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append([-c for c in r])
    return chain


def sign_changes(vals: list[int | Fraction]) -> int:
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)


def sturm_variations_inf(chain: list[list[int]], neg_inf: bool) -> int:
    signs: list[int] = []
    for poly in chain:
        deg = len(poly) - 1
        lc = poly[-1]
        signs.append(-lc if (neg_inf and deg % 2 == 1) else lc)
    return sign_changes(signs)


def sturm_count_open(
    chain: list[list[int]], lo: Fraction | None, hi: Fraction | None
) -> int:
    """Count real roots in (lo, hi), asserting endpoints are not roots."""
    if lo is None:
        v_lo = sturm_variations_inf(chain, neg_inf=True)
    else:
        assert poly_eval_frac(chain[0], lo) != 0
        v_lo = sign_changes([poly_eval_frac(p, lo) for p in chain])
    if hi is None:
        v_hi = sturm_variations_inf(chain, neg_inf=False)
    else:
        assert poly_eval_frac(chain[0], hi) != 0
        v_hi = sign_changes([poly_eval_frac(p, hi) for p in chain])
    return v_lo - v_hi


def ternary_places(n: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    ones: list[int] = []
    twos: list[int] = []
    i = 0
    m = n
    while m > 0:
        d = m % 3
        if d == 1:
            ones.append(i)
        elif d == 2:
            twos.append(i)
        m //= 3
        i += 1
    return tuple(ones), tuple(twos)


def build_B(n: int) -> list[int]:
    return poly_trim([math.comb(n, k) % 3 for k in range(n + 1)])


def build_s_t_prod(D: tuple[int, ...]) -> tuple[list[int], list[int]]:
    s_p = [1]
    t_p = [1]
    for i in D:
        p3 = 3 ** i
        fac_s = [0] * (2 * p3 + 1)
        fac_s[0] = 1
        fac_s[p3] = 1
        fac_s[2 * p3] = 1
        fac_t = [0] * (2 * p3 + 1)
        fac_t[0] = 1
        fac_t[p3] = -1
        fac_t[2 * p3] = 1
        s_p = poly_mul(s_p, fac_s)
        t_p = poly_mul(t_p, fac_t)
    return s_p, t_p


def build_G(D: tuple[int, ...]) -> list[int]:
    s_p, t_p = build_s_t_prod(D)
    num = poly_sub(poly_scale(s_p, 3), t_p)
    assert all(c % 2 == 0 for c in num)
    return poly_trim([c // 2 for c in num])


def build_o_prod(O: tuple[int, ...]) -> list[int]:
    res = [1]
    for i in O:
        p3 = 3 ** i
        fac = [0] * (p3 + 1)
        fac[0] = 1
        fac[p3] = 1
        res = poly_mul(res, fac)
    return res


def bisect_root_neg1_0(g_int: list[int], steps: int = 64) -> tuple[Fraction, Fraction]:
    """Exact rational bisection for the unique root s of G_D in (-1, 0)."""
    lo = Fraction(-1)
    hi = Fraction(0)
    assert poly_eval_frac(g_int, lo) < 0 < poly_eval_frac(g_int, hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        val = poly_eval_frac(g_int, mid)
        if val < 0:
            lo = mid
        elif val > 0:
            hi = mid
        else:
            lo = hi = mid
            break
    return lo, hi


def format_exact_round(lo: Fraction, hi: Fraction, digits: int = 6) -> str:
    """Format decimal value only when exact brackets lo and hi round identically."""
    scale = 10 ** digits

    def _round_half_even(x: Fraction) -> int:
        sign = -1 if x < 0 else 1
        ax = abs(x) * scale
        q, r = divmod(ax.numerator, ax.denominator)
        if 2 * r > ax.denominator or (2 * r == ax.denominator and q % 2 == 1):
            q += 1
        return sign * q

    r_lo = _round_half_even(lo)
    r_hi = _round_half_even(hi)
    assert r_lo == r_hi, f'Bracket too wide: {lo} vs {hi}'
    sign_str = '-' if r_lo < 0 else ''
    a = abs(r_lo)
    whole, frac = divmod(a, scale)
    return f'{sign_str}{whole}.{frac:0{digits}d}'


def chebyshev_T(m: int) -> list[int]:
    """Exact integer Chebyshev polynomial T_m(c) in Z[c]."""
    if m == 0:
        return [1]
    if m == 1:
        return [0, 1]
    t_prev = [1]
    t_curr = [0, 1]
    for _ in range(2, m + 1):
        two_c_curr = [0] + [2 * x for x in t_curr]
        t_next = poly_sub(two_c_curr, t_prev)
        t_prev, t_curr = t_curr, t_next
    return t_curr


def unit_circle_root_count(D: tuple[int, ...]) -> int:
    """Count non-real roots of G_D on |z| = 1 via exact Sturm count of H_D(c) on (-1, 1)."""
    p_plus = [1]
    p_minus = [1]
    for i in D:
        tm = chebyshev_T(3 ** i)
        two_tm = poly_scale(tm, 2)
        p_plus = poly_mul(p_plus, poly_add(two_tm, [1]))
        p_minus = poly_mul(p_minus, poly_sub(two_tm, [1]))
    H = poly_sub(poly_scale(p_plus, 3), p_minus)
    chain = sturm_chain(H)
    c_roots = sturm_count_open(chain, Fraction(-1), Fraction(1))
    return 2 * c_roots


def main() -> None:
    em = Emitter(HERE / 'numbers.json')

    # 1. Exhaustive check across all 0 <= n <= 728 (3^6 - 1)
    max_n = 3 ** 6 - 1
    rows_checked = 0
    pos_rows_checked = 0
    max_n_seen = 0
    rows_with_ge2_twos = 0
    irred_le_100: list[int] = []
    irred_le_728: list[int] = []
    g_cache: dict[tuple[int, ...], list[int]] = {}
    for n in range(max_n + 1):
        B_dir = build_B(n)
        O, D = ternary_places(n)
        if D not in g_cache:
            g_cache[D] = build_G(D)
        G_D = g_cache[D]
        B_fac = poly_mul(build_o_prod(O), G_D)
        assert B_dir == B_fac, f'Factorization mismatch at n={n}'
        assert len(B_dir) - 1 == n, f'Degree mismatch at n={n}'
        if len(D) >= 2:
            rows_with_ge2_twos += 1
        is_irred_pred = (n == 1) or (len(O) == 0 and len(D) >= 2)
        if is_irred_pred:
            irred_le_728.append(n)
            if n <= 100:
                irred_le_100.append(n)
        rows_checked += 1
        if n >= 1:
            pos_rows_checked += 1
        max_n_seen = n

    em.check('exhaustive_729_rows_factorization', rows_checked == 729)
    em.emit('max_checked_n', max_n_seen, note='Upper index 3^6 - 1 = 728 of exhaustive row factorization check')
    em.emit('rows_checked', rows_checked, note='Total rows 0 <= n <= 728 verified exhaustively')
    em.emit('pos_rows_checked', pos_rows_checked, note='Positive rows 1 <= n <= 728 verified exhaustively')
    em.emit('rows_with_ge2_twos', rows_with_ge2_twos, note='Rows in 0 <= n <= 728 with |D| >= 2')
    em.emit('irred_count_100', len(irred_le_100), note='Irreducible rows B_n with 1 <= n <= 100')
    em.emit('irred_count_728', len(irred_le_728), note='Irreducible rows B_n with 1 <= n <= 728')

    # 2. Exhaustive structural check across all 64 subsets D of {0..5}, plus
    #    mod-3, valuation, and direct shifted Eisenstein checks in Z[z] for all
    #    57 cores with |D| >= 2 on {0..5} (max deg 728).
    all_subsets = 0
    core_subsets_ge2 = 0
    eisenstein_mod3_passed = 0
    direct_shift_passed = 0
    for mask in range(1 << 6):
        D = tuple(i for i in range(6) if (mask >> i) & 1)
        all_subsets += 1
        G_D = g_cache[D]
        exp_deg = 2 * sum(3 ** i for i in D)
        assert len(G_D) - 1 == exp_deg
        assert G_D[-1] == 1 and G_D[0] == 1
        assert G_D == list(reversed(G_D))
        if len(D) == 0:
            assert G_D == [1]
        elif len(D) == 1:
            p3 = 3 ** D[0]
            one_plus = [0] * (p3 + 1)
            one_plus[0] = 1
            one_plus[p3] = 1
            assert G_D == poly_mul(one_plus, one_plus)
        else:
            core_subsets_ge2 += 1
            # Verify G_D(x) == (1 + x)^{exp_deg} (mod 3) directly coefficient-by-coefficient
            for k in range(exp_deg + 1):
                assert G_D[k] % 3 == math.comb(exp_deg, k) % 3
            val_m1 = poly_eval_int(G_D, -1)
            assert 2 * val_m1 == 3 - 3 ** len(D)
            assert val_m1 % 3 == 0 and val_m1 % 9 != 0
            eisenstein_mod3_passed += 1
            P = poly_shift_z_minus_1(G_D)
            assert len(P) - 1 == exp_deg and P[-1] == 1
            assert all(c % 3 == 0 for c in P[:-1])
            assert P[0] == val_m1
            direct_shift_passed += 1

    em.check('all_57_cores_eisenstein', eisenstein_mod3_passed == 57 and direct_shift_passed == 57)
    em.emit('subsets_total', all_subsets, note='Total subsets D of {0..5}')
    em.emit('cores_ge2_total', core_subsets_ge2, note='Distinct core polynomials G_D with D subseteq {0..5} and |D| >= 2')
    em.emit('direct_shift_cores', direct_shift_passed, note='Distinct cores on D subseteq {0..5} verified by explicit Z[z] shift G_D(z-1)')

    # 2b. Consecutive-block algebraic identity (1 - x^2) G_{0..m-1}(x) = 1 + 2x - x^N(2 + x)
    #     for m = 2, 3, 4, 5 (N = 3^m = 9, 27, 81, 243).
    consec_checked = 0
    for m in (2, 3, 4, 5):
        Dm = tuple(range(m))
        Nm = 3 ** m
        G_Dm = g_cache[Dm]
        expected_alt = [1 if k % 2 == 0 else 2 for k in range(Nm)]
        assert G_Dm == expected_alt, f'Alternating-coefficient mismatch for m={m}'
        lhs = poly_mul([1, 0, -1], G_Dm)
        rhs = [0] * (Nm + 2)
        rhs[0] = 1
        rhs[1] = 2
        rhs[Nm] = -2
        rhs[Nm + 1] = -1
        assert lhs == poly_trim(rhs), f'Consecutive-block identity mismatch for m={m}'
        consec_checked += 1
    em.check('consecutive_block_identities', consec_checked == 4)

    # 3. Exact Sturm real-root counts, rational bisection, and unit-circle root counts
    sample_cores = [
        ('d01', (0, 1)),
        ('d02', (0, 2)),
        ('d12', (1, 2)),
        ('d012', (0, 1, 2)),
    ]
    for tag, D in sample_cores:
        G_D = g_cache[D]
        deg = len(G_D) - 1
        val_m1 = poly_eval_int(G_D, -1)
        chain = sturm_chain(G_D)
        c_all = sturm_count_open(chain, None, None)
        c_neg1_0 = sturm_count_open(chain, Fraction(-1), Fraction(0))
        c_below_neg1 = sturm_count_open(chain, None, Fraction(-1))
        c_pos = sturm_count_open(chain, Fraction(0), None)
        assert c_all == 2 and c_neg1_0 == 1 and c_below_neg1 == 1 and c_pos == 0
        s_lo, s_hi = bisect_root_neg1_0(G_D, steps=80)
        r_lo, r_hi = Fraction(1) / s_hi, Fraction(1) / s_lo
        s_str = format_exact_round(s_lo, s_hi, 6)
        r_str = format_exact_round(r_lo, r_hi, 6)
        uc_count = unit_circle_root_count(D)
        non_real = deg - 2
        em.emit(f'{tag}_deg', deg, note=f'Degree of G_{D}')
        em.emit(f'{tag}_val_m1', val_m1, note=f'Value G_{D}(-1)')
        em.emit(f'{tag}_s_root', s_str, note=f'Inner negative real root s in (-1,0) of G_{D} (6 dp, exact bracket)')
        em.emit(f'{tag}_r_root', r_str, note=f'Outer negative real root r = 1/s < -1 of G_{D} (6 dp, exact bracket)')
        em.emit(f'{tag}_uc_roots', uc_count, note=f'Non-real roots of G_{D} on |z| = 1 (exact Chebyshev Sturm count)')
        em.emit(f'{tag}_nonreal', non_real, note=f'Total non-real complex roots of G_{D}')
        if tag == 'd012':
            s_10dp = format_exact_round(s_lo, s_hi, 10)
            # Distance t - 1/2 = -s - 1/2 > 0, scaled by 10^9
            gap_lo = (-s_hi - Fraction(1, 2)) * (10 ** 9)
            gap_hi = (-s_lo - Fraction(1, 2)) * (10 ** 9)
            assert gap_lo > 0
            gap_e9_str = format_exact_round(gap_lo, gap_hi, 2)
            em.emit('d012_s_root_10dp', s_10dp, note='Inner real root s of G_{0,1,2} to 10 decimal places (exact bracket)')
            em.emit('d012_gap_e9', gap_e9_str, note='Distance (-s - 1/2) * 10^9 for G_{0,1,2} (2 dp, exact bracket)')

    b8 = build_B(8)
    assert b8 == [1, 2, 1, 2, 1, 2, 1, 2, 1]
    assert poly_eval_int(b8, -1) == -3
    em.check('sturm_four_smallest_cores', True)
    em.emit('sturm_cores_checked', len(sample_cores), note='Smallest irreducible cores verified by exact integer Sturm chains')
    em.emit('b8_val_3', poly_eval_int(b8, 3), note='Base-3 row integer t_{3,8} = B_8(3) (OEIS A173019)')

    # 4. Concrete p = 5 valuation witness for Open Question 1: n = 312 = 2222_5
    n_p5 = 312
    b312_p5 = [math.comb(n_p5, k) % 5 for k in range(n_p5 + 1)]
    # Check F(x) = B_312^(5)(-x) has no Phi_{5^j} factor (equivalently Phi_{2*5^j} nmid B_312^(5)):
    # for j >= 1, Phi_{5^j}(x) | F(x) iff for every a in 0..5^{j-1}-1, the 5 residue sums
    # sum_{k == a + m*5^{j-1} (mod 5^j)} F[k] (m = 0..4) are all equal.
    f_p5 = [c if k % 2 == 0 else -c for k, c in enumerate(b312_p5)]
    val_m1_p5 = sum(f_p5)
    assert val_m1_p5 == 25 and val_m1_p5 % 25 == 0
    for j in (1, 2, 3):
        step = 5 ** (j - 1)
        period = 5 ** j
        divides = True
        for a in range(step):
            buckets = [sum(f_p5[k] for k in range(a + m * step, n_p5 + 1, period)) for m in range(5)]
            if len(set(buckets)) > 1:
                divides = False
                break
        assert not divides, f'Unexpected Phi_{{2*5^{j}}} factor of B_312^(5)'
    em.check('p5_n312_higher_valuation_witness', val_m1_p5 == 25)
    em.emit('p5_n312_val_m1', val_m1_p5, note='Evaluation B_312^(5)(-1) = 25 = 5^2 for p=5, n=312=(2222)_5 with no Phi_{2*5^j} factor')

    em.save()


if __name__ == '__main__':
    main()
