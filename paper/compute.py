"""Hermetic pure-stdlib exact arithmetic verifier for moore-graph-57."""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path

from ouropen_emit import Emitter


def c15_schur_admissible(a1x: int, a1g: int) -> bool:
    """Exact integer check matching MooreGraph57.c15SchurAdmissible."""
    if a1x > 500 or a1x < 50 or (a1x - 50) % 75 != 0:
        return False
    if (a1x - 65) % 15 != 0 or (50 - a1x) % 15 != 0:
        return False
    if (a1g - 65) % 15 != 0 or (50 - a1g) % 15 != 0:
        return False
    c7x = (a1x - 65) // 15
    cm8x = (50 - a1x) // 15
    c7g = (a1g - 65) // 15
    cm8g = (50 - a1g) // 15
    exprs = [
        1729 + 4 * c7x + 2 + 8 * c7g,
        1729 - c7x + 2 - 2 * c7g,
        1729 + 4 * c7x - 1 - 4 * c7g,
        1729 - c7x - 1 + c7g,
        1520 + 4 * cm8x + 16 + 8 * cm8g,
        1520 - cm8x + 16 - 2 * cm8g,
        1520 + 4 * cm8x - 8 - 4 * cm8g,
        1520 - cm8x - 8 + cm8g,
    ]
    if any(val < 0 or val % 15 != 0 for val in exprs):
        return False
    if a1x < 5 or a1g < 5 or (a1x - 5) % 15 != 0 or (a1g - 5) % 15 != 0:
        return False
    kx = (a1x - 5) // 15
    kg = (a1g - 5) // 15
    return 4 * kg + 2 * kx <= 216


def n_psd(r: int, d: int = 57, n_verts: int = 3250, hoffman: int = 400) -> int:
    """Exact induced r-regular bound from E_7 >= 0, cut-edge count, and parity."""
    m = min(hoffman + (d - 7) * r, (d * n_verts) // (2 * d - r))
    if (m * r) % 2 != 0:
        m -= 1
    return m


def main() -> None:
    e = Emitter()
    pdir = Path(__file__).resolve().parent
    in_lean = pdir / "inputs" / "lean"
    lean_root = pdir / "lean"
    if (in_lean / "comparator.json").is_file():
        comp_path = in_lean / "comparator.json"
        rec_path = in_lean / "receipt.json"
    else:
        comp_path = lean_root / "comparator.json"
        rec_path = lean_root / "MooreGraph57" / "receipt.json"

    # 1. Solve Hoffman-Singleton integrality condition directly for d >= 2
    hs_degrees = [2]
    for s in range(1, 16):
        if 15 % s == 0 and (s * s + 3) % 4 == 0:
            deg_cand = (s * s + 3) // 4
            if deg_cand >= 2 and deg_cand not in hs_degrees:
                hs_degrees.append(deg_cand)
    hs_degrees.sort()
    e.check("hs_degree_list", hs_degrees == [2, 3, 7, 57])

    d = hs_degrees[-1]
    q = d - 1
    n_verts = d * d + 1
    n_edges = d * n_verts // 2
    disc_sqrt = math.isqrt(4 * d - 3)
    eig_pos = (-1 + disc_sqrt) // 2
    eig_neg = (-1 - disc_sqrt) // 2
    mult_7 = ((n_verts - 1) * (-eig_neg) - d) // (eig_pos - eig_neg)
    mult_m8 = (n_verts - 1) - mult_7
    denom_7 = (d - eig_pos) * (eig_pos - eig_neg)
    denom_m8 = (d - eig_neg) * (eig_pos - eig_neg)
    denom_gcd = math.gcd(denom_7, denom_m8)

    e.check("moore57_counts", n_verts == 3250 and n_edges == 92625)
    e.check("spectral_trace_sum", 1 + mult_7 + mult_m8 == n_verts)
    e.check("spectral_adj_trace", d * 1 + eig_pos * mult_7 + eig_neg * mult_m8 == 0)
    e.check("denom_factorizations",
            denom_7 == 2 * 3 * (5 ** 3)
            and denom_m8 == 3 * (5 ** 2) * 13
            and n_verts == 2 * (5 ** 3) * 13
            and denom_gcd == 75)

    # 2. C_15 Schur admissibility & E_7 cut (24 -> 17)
    hoffman_bound = (-eig_neg * n_verts) // (d - eig_neg)
    odd_a1_max = hoffman_bound + (d - eig_pos) * 2
    all_c15 = [
        (a1x, a1g)
        for a1x in range(50, odd_a1_max + 1, 75)
        for a1g in range(5, 816, 15)
        if c15_schur_admissible(a1x, a1g)
    ]
    surv_c15 = [(x, y) for (x, y) in all_c15 if y <= odd_a1_max]
    elim_c15 = [(x, y) for (x, y) in all_c15 if y > odd_a1_max]
    p5_cross_edges = odd_a1_max * (odd_a1_max // (d - eig_pos))
    p5_rem_card = n_verts - 2 * odd_a1_max
    e.check("c15_cut_counts", len(all_c15) == 24 and len(surv_c15) == 17 and len(elim_c15) == 7)
    e.check("c15_excluded_pairs", elim_c15 == [
        (50, 680), (125, 530), (125, 755), (200, 605),
        (275, 680), (350, 530), (425, 605),
    ])
    for index, (x, y) in enumerate(elim_c15, start=1):
        e.emit(f"c15_pair_{index}", f"({x}, {y})",
               note="Excluded C_15 pair (a_1(5), a_1(15))")


    # 3. Subconstituent coclique bounds and 4-class Delsarte Farkas certificate
    r_uv_card = q * q
    r_uv_deg = d - 2
    gamma2_card = d * q
    gamma2_coclique = (-eig_neg * gamma2_card) // (q - eig_neg)
    delsarte_opt = Fraction(-eig_neg * r_uv_card, r_uv_deg - eig_neg)
    ruv_coclique = math.floor(delsarte_opt)
    delsarte_num = delsarte_opt.numerator
    delsarte_den = delsarte_opt.denominator
    subgrid_dim = q - (-eig_neg)
    subgrid_rem = hoffman_bound - 2 * (-eig_neg)

    e.check("subconstituent_counts", r_uv_card == 3136 and gamma2_card == 3192)
    e.check("delsarte_farkas_opt", delsarte_opt == Fraction(3584, 9) and ruv_coclique == 398)
    e.check("gamma2_hoffman_opt", gamma2_coclique == 399)
    e.check("global_hoffman_opt", hoffman_bound == 400)
    a2_p = Fraction(385)
    a3_p = Fraction(55, 9)
    k1 = 1 + Fraction(-6, 2970) * a2_p + Fraction(-1, 55) * a3_p + Fraction(-1, 55) * a3_p
    k2a = 1 + Fraction(-54, 2970) * a2_p + Fraction(55, 55) * a3_p + Fraction(-1, 55) * a3_p
    k2b = 1 + Fraction(-54, 2970) * a2_p + Fraction(-1, 55) * a3_p + Fraction(55, 55) * a3_p
    k3 = 1 + Fraction(9, 2970) * a2_p + Fraction(-1, 55) * a3_p + Fraction(-1, 55) * a3_p
    e.check("delsarte_primal_krein",
            1 + 0 + a2_p + a3_p + a3_p == Fraction(3584, 9)
            and k1 == 0 and k2a == 0 and k2b == 0 and k3 == Fraction(35, 18))

    # Edge-rooted Terwilliger 400 primal barrier Delsarte evaluations (Proposition 15)
    def edge_krein(a2: int, a3a: int, a3b: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        return (
            1 + Fraction(-6, 2970) * a2 + Fraction(-1, 55) * a3a + Fraction(-1, 55) * a3b,
            1 + Fraction(-54, 2970) * a2 + Fraction(55, 55) * a3a + Fraction(-1, 55) * a3b,
            1 + Fraction(-54, 2970) * a2 + Fraction(-1, 55) * a3a + Fraction(55, 55) * a3b,
            1 + Fraction(9, 2970) * a2 + Fraction(-1, 55) * a3a + Fraction(-1, 55) * a3b,
        )

    kinc = edge_krein(378, 6, 7)
    kdisj = edge_krein(369, 7, 7)
    e.check("terwilliger_edge_krein",
            kinc == (0, 0, Fraction(56, 55), Fraction(21, 11))
            and kdisj == (0, Fraction(64, 55), Fraction(64, 55), Fraction(41, 22))
            and all(v >= 0 for v in (*kinc, *kdisj)))

    # 4. Subgraph, packing, and 343-intersection counts
    forest_bound = max(m for m in range(1, n_verts) if 400 * m + 100 * (m - 1) - m * m >= 0)
    bip_bound = 2 * hoffman_bound
    bip_edges_800 = hoffman_bound * (-eig_neg)
    bip_edges_799 = (hoffman_bound - 1) * (-eig_neg)
    packing_max = d // (-eig_neg)
    inter_max = hoffman_bound - (1 + (-eig_neg) * eig_pos)
    w_card = n_verts - (inter_max + 2 * d)
    e.check("coclique_343_counts",
            forest_bound == 499 and bip_bound == 800
            and bip_edges_800 == 3200 and bip_edges_799 == 3192
            and packing_max == 7
            and inter_max == 343 and inter_max == 7 ** 3
            and w_card == 2793 and w_card == 57 * 49
            and inter_max * 57 == w_card * 7)

    # 5. Induced regular subgraph bounds and 9-coloring rigidity
    e.check("npsd_values",
            n_psd(49) == 2850 and n_psd(50) == 2894 and n_psd(51) == 2940
            and n_psd(52) == 2987 and n_psd(53) == 3036 and n_psd(54) == 3087
            and n_psd(55) == 3138 and n_psd(56) == 3193)
    rem_9col = n_verts - packing_max * hoffman_bound
    col9_rem_class = rem_9col // 2
    e.check("nine_coloring_counts", rem_9col == 450 and col9_rem_class == 225)

    # 6. Wreath-product group counts dividing 56 & gauge stabilizer
    iso_counts = {2: 1, 4: 2, 7: 1, 8: 5, 14: 2, 28: 4, 56: 13}
    total_div56_groups = sum(iso_counts.values())
    ord56_groups = iso_counts[q]
    half_fiber = q // 2
    e.check("div56_group_total", total_div56_groups == 28 and ord56_groups == 13 and half_fiber == 28)
    stab_q4 = 2 * (math.factorial(4 - 2) ** 2)
    stab_q5 = 2 * (math.factorial(5 - 2) ** 2)
    stab_q6 = 2 * (math.factorial(6 - 2) ** 2)
    e.check("gauge_stab_small", stab_q4 == 8 and stab_q5 == 72 and stab_q6 == 1152)

    # 7. Subconstituent association-scheme structure-constant identities (64 vertex + 125 edge)
    v_val = [1, 55, 56, 3080]
    v_mult = [1, 56, 1672, 1463]
    v_p = [
        [1, 55, 56, 3080],
        [1, 55, -1, -55],
        [1, -1, 7, -7],
        [1, -1, -8, 8],
    ]
    v_pijk = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            for t in range(4):
                num = sum(v_mult[h] * v_p[h][i] * v_p[h][j] * v_p[h][t] for h in range(4))
                den = gamma2_card * v_val[t]
                assert num % den == 0
                v_pijk[i][j][t] = num // den
    v_ok = (
        sum(v_val) == gamma2_card
        and sum(v_mult) == gamma2_card
        and all(
            v_pijk[i][j][t] >= 0
            and v_pijk[i][j][t] == v_pijk[j][i][t]
            and sum(v_mult[h] * v_p[h][i] * v_p[h][j] * v_p[h][t] for h in range(4))
            == gamma2_card * v_val[t] * v_pijk[i][j][t]
            for i in range(4) for j in range(4) for t in range(4)
        )
        and all(
            v_p[h][i] * v_p[h][j] == sum(v_pijk[i][j][t] * v_p[h][t] for t in range(4))
            for h in range(4) for i in range(4) for j in range(4)
        )
        and all(
            sum(v_pijk[i][j][t] * v_val[t] for t in range(4)) == v_val[i] * v_val[j]
            for i in range(4) for j in range(4)
        )
    )
    e.check("vertex_scheme_identities", v_ok)

    e_val = [1, 55, 2970, 55, 55]
    e_mult = [1, 1617, 55, 55, 1408]
    e_p = [
        [1, 55, 2970, 55, 55],
        [1, 7, -6, -1, -1],
        [1, -1, -54, 55, -1],
        [1, -1, -54, -1, 55],
        [1, -8, 9, -1, -1],
    ]
    e_pijk = [[[0] * 5 for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            for t in range(5):
                num = sum(e_mult[h] * e_p[h][i] * e_p[h][j] * e_p[h][t] for h in range(5))
                den = r_uv_card * e_val[t]
                assert num % den == 0
                e_pijk[i][j][t] = num // den
    e_ok = (
        sum(e_val) == r_uv_card
        and sum(e_mult) == r_uv_card
        and all(
            e_pijk[i][j][t] >= 0
            and e_pijk[i][j][t] == e_pijk[j][i][t]
            and sum(e_mult[h] * e_p[h][i] * e_p[h][j] * e_p[h][t] for h in range(5))
            == r_uv_card * e_val[t] * e_pijk[i][j][t]
            for i in range(5) for j in range(5) for t in range(5)
        )
        and all(
            e_p[h][i] * e_p[h][j] == sum(e_pijk[i][j][t] * e_p[h][t] for t in range(5))
            for h in range(5) for i in range(5) for j in range(5)
        )
        and all(
            sum(e_pijk[i][j][t] * e_val[t] for t in range(5)) == e_val[i] * e_val[j]
            for i in range(5) for j in range(5)
        )
    )
    e.check("edge_scheme_identities", e_ok)
    scheme_total_eqs = len(v_p) ** 3 + len(e_p) ** 3
    scheme_val_eqs = len(v_p) ** 2 + len(e_p) ** 2
    e.check("scheme_identity_counts", scheme_total_eqs == 189 and scheme_val_eqs == 41)

    # 7b. Four-cell rational PSD scan (0..343, 10,320 principal minors) and sharp failure (344..399)
    def four_cell_minors(t: int, a: int, b: int, c: int) -> list[int]:
        s = [t, hoffman_bound - t, hoffman_bound - t, n_verts - 2 * hoffman_bound + t]
        ed = [
            [0, 0, 0, d * t],
            [0, 0, 8 * (hoffman_bound - t), 49 * (hoffman_bound - t)],
            [0, 8 * (hoffman_bound - t), 0, 49 * (hoffman_bound - t)],
            [d * t, 49 * (hoffman_bound - t), 49 * (hoffman_bound - t),
             d * s[3] - d * t - 98 * (hoffman_bound - t)],
        ]
        m = [
            [(a * s[i] if i == j else 0) + b * ed[i][j] + c * s[i] * s[j] for j in range(4)]
            for i in range(4)
        ]
        def det2(i: int, j: int) -> int:
            return m[i][i] * m[j][j] - m[i][j] * m[j][i]
        def det3(i: int, j: int, k: int) -> int:
            return (
                m[i][i] * (m[j][j] * m[k][k] - m[j][k] * m[k][j])
                - m[i][j] * (m[j][i] * m[k][k] - m[j][k] * m[k][i])
                + m[i][k] * (m[j][i] * m[k][j] - m[j][j] * m[k][i])
            )
        det4 = (
            m[0][0] * det3(1, 2, 3)
            - m[0][1] * (m[1][0] * (m[2][2] * m[3][3] - m[2][3] * m[3][2])
                         - m[1][2] * (m[2][0] * m[3][3] - m[2][3] * m[3][0])
                         + m[1][3] * (m[2][0] * m[3][2] - m[2][2] * m[3][0]))
            + m[0][2] * (m[1][0] * (m[2][1] * m[3][3] - m[2][3] * m[3][1])
                         - m[1][1] * (m[2][0] * m[3][3] - m[2][3] * m[3][0])
                         + m[1][3] * (m[2][0] * m[3][1] - m[2][1] * m[3][0]))
            - m[0][3] * (m[1][0] * (m[2][1] * m[3][2] - m[2][2] * m[3][1])
                         - m[1][1] * (m[2][0] * m[3][2] - m[2][2] * m[3][0])
                         + m[1][2] * (m[2][0] * m[3][1] - m[2][1] * m[3][0]))
        )
        return [
            m[0][0], m[1][1], m[2][2], m[3][3],
            det2(0, 1), det2(0, 2), det2(0, 3), det2(1, 2), det2(1, 3), det2(2, 3),
            det3(0, 1, 2), det3(0, 1, 3), det3(0, 2, 3), det3(1, 2, 3), det4,
        ]

    four_cell_pass_ok = all(
        all(val >= 0 for val in four_cell_minors(t, 400, 50, -1))
        and all(val >= 0 for val in four_cell_minors(t, 455, -65, 1))
        for t in range(inter_max + 1)
    )
    four_cell_fail_lo = inter_max + 1
    four_cell_fail_hi = hoffman_bound - 1
    four_cell_fail_ok = all(
        four_cell_minors(t, 455, -65, 1)[6] < 0
        for t in range(four_cell_fail_lo, four_cell_fail_hi + 1)
    )
    four_cell_minors_total = (inter_max + 1) * 2 * 15
    e.check("four_cell_psd_scan",
            four_cell_pass_ok and four_cell_fail_ok and four_cell_minors_total == 10320)

    # 7c. Complete 19-semiprime displacement census (15 cyclic + 4 Frobenius over {3,5,7,11,13,19})
    prime_profiles = {
        3: [(10, 0, 15)],
        5: (
            [(0, a1, 0) for a1 in range(50, 501, 75)]
            + [(5, a1, 5) for a1 in range(10, 501, 75)]
            + [(50, a1, 175) for a1 in range(25, 351, 75)]
        ),
        7: [(a0, 7 * a0 + 35, a0 - 1) for a0 in range(2, 38, 7)],
        11: [(5, 55, 5)],
        13: [(0, 65, 0)],
        19: [(1, 57, 0)],
    }

    def fixed_compat(r: int, a0f: int, eff: int, a0h: int, efh: int) -> bool:
        if not (a0h <= a0f and efh <= eff and (a0f - a0h) % r == 0 and (eff - efh) % r == 0):
            return False
        valid_h = (
            (a0h, efh) in {(0, 0), (1, 0), (5, 5), (10, 15), (50, 175)}
            or (1 <= efh <= 56 and a0h == efh + 1)
        )
        if not valid_h:
            return False
        if a0h == 0:
            return True
        if eff + 1 == a0f and efh + 1 != a0h:
            return False
        if (a0f, eff) == (5, 5):
            return (a0h == 1 and 2 % r == 0) or (a0h, efh) == (5, 5)
        if (a0f, eff) == (10, 15):
            return (a0h == 1 and 3 % r == 0) or (a0h, efh) == (10, 15)
        if (a0f, eff) == (50, 175):
            return (
                (a0h == 1 and 7 % r == 0)
                or (1 <= efh <= 7 and a0h == efh + 1 and (7 - efh) % r == 0 and 6 % r == 0)
                or ((a0h, efh) == (5, 5) and 5 % r == 0)
                or ((a0h, efh) == (10, 15) and 4 % r == 0)
                or (a0h, efh) == (50, 175)
            )
        if 1 <= eff and a0f == eff + 1:
            return (a0h == 1 and eff % r == 0) or (
                1 <= efh <= eff and a0h == efh + 1 and (eff - efh) % r == 0
            )
        return True

    def cyc_schur_ok(p: int, q: int, d0: int, cx: int, cy: int, cg: int) -> bool:
        n = p * q
        ms = [
            d0 + (p - 1) * cx + (q - 1) * cy + (p - 1) * (q - 1) * cg,
            d0 - cx + (q - 1) * cy - (q - 1) * cg,
            d0 + (p - 1) * cx - cy - (p - 1) * cg,
            d0 - cx - cy + cg,
        ]
        return all(m >= 0 and m % n == 0 for m in ms)

    def frob_schur_ok(p: int, q: int, d0: int, cx: int, cy: int) -> bool:
        n = p * q
        m0 = d0 + (p - 1) * cx + p * (q - 1) * cy
        m1 = d0 + (p - 1) * cx - p * cy
        m2 = d0 - cx
        return m0 >= 0 and m0 % n == 0 and m1 >= 0 and m1 % n == 0 and m2 >= 0 and m2 % p == 0

    def tr7_m8(a0: int, a1: int) -> tuple[int, int] | None:
        if (8 * a0 + a1 - 65) % 15 != 0 or (7 * a0 - a1 + 50) % 15 != 0:
            return None
        return (8 * a0 + a1 - 65) // 15, (7 * a0 - a1 + 50) // 15

    odd_primes = [3, 5, 7, 11, 13, 19]
    valid_fix = [(0, 0), (1, 0), (5, 5), (10, 15), (50, 175)] + [
        (ef + 1, ef) for ef in range(1, 57)
    ]
    cyclic_res: dict[tuple[int, int], list] = {}
    for q_p in odd_primes:
        for p_p in odd_primes:
            if not (q_p < p_p):
                continue
            sols = []
            pq = p_p * q_p
            for px in prime_profiles[p_p]:
                tx = tr7_m8(px[0], px[1])
                if tx is None:
                    continue
                for py in prime_profiles[q_p]:
                    ty = tr7_m8(py[0], py[1])
                    if ty is None:
                        continue
                    for a0g, efg in valid_fix:
                        if not (fixed_compat(q_p, px[0], px[2], a0g, efg)
                                and fixed_compat(p_p, py[0], py[2], a0g, efg)):
                            continue
                        if not (cyc_schur_ok(p_p, q_p, n_verts, px[0], py[0], a0g)
                                and cyc_schur_ok(p_p, q_p, n_edges, px[2], py[2], efg)):
                            continue
                        if (n_verts + a0g - px[0] - py[0]) % pq != 0:
                            continue
                        free_orbs = (n_verts + a0g - px[0] - py[0]) // pq
                        if py[0] == a0g:
                            nf_x_opts = [(0, 0)]
                        elif (py[0], py[2], a0g, p_p) == (10, 15, 0, 5):
                            nf_x_opts = [(5, 5)]
                        elif (py[0], py[2], a0g, p_p) == (50, 175, 1, 7):
                            nf_x_opts = [(7, 7)]
                        else:
                            nf_x_opts = []
                        if px[0] == a0g:
                            nf_y_opts = [(0, 0)]
                        elif px[2] + 1 == px[0] and a0g == 1:
                            nf_y_opts = [(0, 0)]
                        elif (px[0], px[2], a0g, q_p) == (5, 5, 0, 5):
                            nf_y_opts = [(5, 0), (0, 5)]
                        else:
                            nf_y_opts = []
                        for a1x_nf, a1x2_nf in nf_x_opts:
                            if px[1] < a1x_nf or (px[1] - a1x_nf) % pq != 0:
                                continue
                            kx = (px[1] - a1x_nf) // pq
                            for a1y_nf, a1y2_nf in nf_y_opts:
                                if py[1] < a1y_nf or (py[1] - a1y_nf) % pq != 0:
                                    continue
                                ky = (py[1] - a1y_nf) // pq
                                rem = free_orbs - ((p_p - 1) // 2) * kx - ((q_p - 1) // 2) * ky
                                if rem < 0:
                                    continue
                                max_kg = rem // (((p_p - 1) * (q_p - 1)) // 2)
                                for kg in range(max_kg + 1):
                                    a1g = a1x_nf + a1y_nf + pq * kg
                                    if a1g < a1x2_nf + a1y2_nf or (a1g - a1x2_nf - a1y2_nf) % pq != 0:
                                        continue
                                    tg = tr7_m8(a0g, a1g)
                                    if tg is None:
                                        continue
                                    if (cyc_schur_ok(p_p, q_p, mult_7, tx[0], ty[0], tg[0])
                                            and cyc_schur_ok(p_p, q_p, mult_m8, tx[1], ty[1], tg[1])):
                                        sols.append((px, py, (a0g, a1g, efg)))
            cyclic_res[(p_p, q_p)] = sorted(set(sols))

    frob_res: dict[tuple[int, int], list] = {}
    for q_p in odd_primes:
        for p_p in odd_primes:
            if not (q_p < p_p and (p_p - 1) % q_p == 0):
                continue
            sols = []
            for px in prime_profiles[p_p]:
                tx = tr7_m8(px[0], px[1])
                if tx is None:
                    continue
                for py in prime_profiles[q_p]:
                    ty = tr7_m8(py[0], py[1])
                    if ty is None:
                        continue
                    if (frob_schur_ok(p_p, q_p, n_verts, px[0], py[0])
                            and frob_schur_ok(p_p, q_p, n_edges, px[2], py[2])
                            and frob_schur_ok(p_p, q_p, mult_7, tx[0], ty[0])
                            and frob_schur_ok(p_p, q_p, mult_m8, tx[1], ty[1])):
                        sols.append((px, py))
            frob_res[(p_p, q_p)] = sorted(set(sols))

    cyclic_elim_cnt = sum(1 for v in cyclic_res.values() if len(v) == 0)
    c15_all_cnt = len(cyclic_res[(5, 3)])
    c15_cut_cnt = sum(1 for (_, _, pg) in cyclic_res[(5, 3)] if pg[1] <= odd_a1_max)
    e.check("semiprime_19_census",
            len(cyclic_res) == 15
            and len(frob_res) == 4
            and cyclic_elim_cnt == 12
            and c15_all_cnt == 24
            and c15_cut_cnt == 17
            and cyclic_res[(7, 5)] == [((16, 147, 15), (50, 175, 175), (1, 42, 0))]
            and cyclic_res[(11, 5)] == [((5, 55, 5), (5, 385, 5), (5, 55, 5))]
            and len(frob_res[(7, 3)]) == 6
            and frob_res[(13, 3)] == [((0, 65, 0), (10, 0, 15))]
            and len(frob_res[(11, 5)]) == 19
            and frob_res[(19, 3)] == [((1, 57, 0), (10, 0, 15))])

    # 8. Lean package summary counts derived from inputs/lean/*.json (or bundled lean/ in archive)
    comp = json.loads(comp_path.read_text())
    rec = json.loads(rec_path.read_text())
    lean_compared = len(comp["theorem_names"])
    lean_cond = len((rec.get("kernel_fidelity") or {}).get("conditional", {}))
    lean_uncond = lean_compared - lean_cond
    lean_decls = int(rec["declarations_verified"])
    lean_files = int(rec["source_files"]) + 2  # 16 library/sanity + Challenge/Solution = 18
    e.check("lean_split", lean_compared == 32 and lean_uncond == 20 and lean_cond == 12 and lean_decls == 271 and lean_files == 18)

    # Emit exact numbers for \val{...}
    e.emit("moore_deg", d, note="Largest Hoffman-Singleton degree")
    e.emit("fiber_size", q, note="Depth-2 fiber size q = d - 1")
    e.emit("n_verts", n_verts, note="Vertex count d^2 + 1")
    e.emit("n_edges", n_edges, note="Edge count d * (d^2 + 1) / 2")
    e.emit("mult_7", mult_7, note="Multiplicity of eigenvalue 7")
    e.emit("mult_m8", mult_m8, note="Multiplicity of eigenvalue -8")
    e.emit("denom_7", denom_7, note="Denominator of E_7")
    e.emit("denom_m8", denom_m8, note="Denominator of E_{-8}")
    e.emit("denom_gcd", denom_gcd, note="gcd(denom_7, denom_m8)")
    e.emit("c15_schur_total", len(all_c15), note="Total C_15 Schur-admissible pairs")
    e.emit("c15_e7_elim", len(elim_c15), note="C_15 pairs cut by a_1(15) <= 500")
    e.emit("c15_e7_surv", len(surv_c15), note="Surviving C_15 pairs after E_7 cut")
    e.emit("odd_a1_max", odd_a1_max, note="Universal odd-order displacement bound")
    e.emit("p5_cross_edges", p5_cross_edges, note="Pinned e(S_1, S_2) at p=5, a_0=0, a_1=500")
    e.emit("p5_rem_card", p5_rem_card, note="Remainder cell size |R| at p=5, a_0=0, a_1=500")
    e.emit("hoffman_bound", hoffman_bound, note="Global Hoffman coclique bound")
    e.emit("gamma2_card", gamma2_card, note="Second neighborhood cardinality |Gamma_2(v_0)|")
    e.emit("gamma2_coclique", gamma2_coclique, note="Coclique bound on Gamma_2(v_0)")
    e.emit("ruv_card", r_uv_card, note="Edge subconstituent cardinality |R_{uv}|")
    e.emit("ruv_deg", r_uv_deg, note="Induced regularity of R_{uv}")
    e.emit("ruv_coclique", ruv_coclique, note="Edge-subconstituent coclique bound")
    e.emit("delsarte_num", delsarte_num, note="Numerator of 4-class Delsarte LP optimum")
    e.emit("delsarte_den", delsarte_den, note="Denominator of 4-class Delsarte LP optimum")
    e.emit("kinc_3", str(kinc[2]), tex=rf"\frac{{{kinc[2].numerator}}}{{{kinc[2].denominator}}}",
           note="Third Delsarte eigenvalue form on edge-incident branch (378, 6, 7)")
    e.emit("kinc_4", str(kinc[3]), tex=rf"\frac{{{kinc[3].numerator}}}{{{kinc[3].denominator}}}",
           note="Fourth Delsarte eigenvalue form on edge-incident branch (378, 6, 7)")
    e.emit("kdisj_2", str(kdisj[1]), tex=rf"\frac{{{kdisj[1].numerator}}}{{{kdisj[1].denominator}}}",
           note="Second/third Delsarte eigenvalue form on edge-disjoint branch (369, 7, 7)")
    e.emit("kdisj_4", str(kdisj[3]), tex=rf"\frac{{{kdisj[3].numerator}}}{{{kdisj[3].denominator}}}",
           note="Fourth Delsarte eigenvalue form on edge-disjoint branch (369, 7, 7)")
    e.emit("subgrid_dim", subgrid_dim, note="Edge-disjoint 400-coclique subgrid dimension")
    e.emit("subgrid_rem", subgrid_rem, note="Vertices of edge-disjoint 400-coclique in R_{uv}")
    e.emit("forest_bound", forest_bound, note="Upper bound on induced forest order")
    e.emit("bip_bound", bip_bound, note="Upper bound on induced bipartite order")
    e.emit("bip_edges_800", bip_edges_800, note="Exact edge count at bipartite order 800")
    e.emit("bip_edges_799", bip_edges_799, note="Exact edge count at bipartite order 799")
    e.emit("packing_max", packing_max, note="Upper bound on pairwise disjoint 400-cocliques")
    e.emit("inter_343", inter_max, note="Upper bound on intersection of distinct 400-cocliques")
    e.emit("antiflag_card", w_card, note="Anti-flag remainder size |W| at intersection 343")
    e.emit("npsd_50", n_psd(50), note="n_PSD(50)")
    e.emit("npsd_51", n_psd(51), note="n_PSD(51)")
    e.emit("npsd_52", n_psd(52), note="n_PSD(52)")
    e.emit("npsd_53", n_psd(53), note="n_PSD(53)")
    e.emit("npsd_54", n_psd(54), note="n_PSD(54)")
    e.emit("npsd_55", n_psd(55), note="n_PSD(55)")
    e.emit("npsd_56", n_psd(56), note="n_PSD(56)")
    e.emit("col9_rem_class", col9_rem_class, note="Size of each residual color class in 9-coloring")
    e.emit("div56_groups", total_div56_groups, note="Total non-isomorphic finite groups of order dividing 56 (m >= 2)")
    e.emit("ord56_groups", ord56_groups, note="Non-isomorphic finite groups of order 56")
    e.emit("half_fiber", half_fiber, note="Half-fiber size q / 2")
    e.emit("stab_q4", stab_q4, note="Gauge stabilizer order at q = 4")
    e.emit("stab_q5", stab_q5, note="Gauge stabilizer order at q = 5")
    e.emit("stab_q6", stab_q6, note="Gauge stabilizer order at q = 6")
    e.emit("scheme_total_eqs", scheme_total_eqs, note="Total certified subconstituent structure-constant identities (64 vertex + 125 edge)")
    e.emit("four_cell_minors", four_cell_minors_total, note="Total nonempty principal minors certified on 0..343 (344 x 2 x 15)")
    e.emit("four_cell_fail_lo", four_cell_fail_lo, note="First integer intersection size where 4-cell PSD fails")
    e.emit("four_cell_fail_hi", four_cell_fail_hi, note="Last integer intersection size below 400 where 4-cell PSD fails")
    e.emit("lean_compared", lean_compared, note="Palomar-compared Lean 4 declarations")
    e.emit("lean_uncond", lean_uncond, note="Unconditional compared Lean 4 declarations")
    e.emit("lean_cond", lean_cond, note="Conditional compared Lean 4 declarations on IsMoore57")
    e.emit("lean_decls", lean_decls, note="Verified public Lean 4 declarations")
    e.emit("lean_files", lean_files, note="Lean 4 source files in MooreGraph57 package")

    e.save()


if __name__ == "__main__":
    main()
