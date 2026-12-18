"""
Pytest verification suite with positive theorems, characteristic-invariance
checks, and adversarial negative controls for the resolution of the
Herzog-Welker Conjecture (JPAA 2011, Conjecture 1.4).
"""

import json
import pathlib
import sys
from fractions import Fraction
from itertools import combinations

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def rank_mod_p(rows: int, cols: int, entries: list[tuple[int, int, int]], p: int) -> int:
    """Exact Gaussian elimination rank over F_p."""
    if rows == 0 or cols == 0 or not entries:
        return 0
    mat = [[0] * cols for _ in range(rows)]
    for r, c, val in entries:
        mat[r][c] = val % p
    rank = 0
    for col in range(cols):
        piv = -1
        for r in range(rank, rows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col], p - 2, p)
        for r in range(rank + 1, rows):
            f = mat[r][col]
            if f != 0:
                scale = (f * inv) % p
                for c in range(col, cols):
                    mat[r][c] = (mat[r][c] - scale * mat[rank][c]) % p
        rank += 1
        if rank == rows:
            break
    return rank


def betti_hochster_fp(gens: list[tuple[int, ...]], p: int) -> list[int]:
    """Exact Hochster homology Betti numbers over F_p."""
    n = len(gens[0])
    lcms = set(gens)
    frontier = list(gens)
    while frontier:
        nxt = []
        for a in frontier:
            for b in gens:
                c = tuple(max(a[i], b[i]) for i in range(n))
                if c not in lcms:
                    lcms.add(c)
                    nxt.append(c)
        frontier = nxt
    betti = [0] * (n + 1)
    betti[0] = 1
    for m in lcms:
        faces: dict[int, list[tuple[int, ...]]] = {r: [] for r in range(0, n + 1)}
        for r in range(0, n + 1):
            for F in combinations(range(n), r):
                v = list(m)
                ok = True
                for j in F:
                    v[j] -= 1
                    if v[j] < 0:
                        ok = False
                        break
                if not ok:
                    continue
                if any(all(g[j] <= v[j] for j in range(n)) for g in gens):
                    faces[r].append(F)
        ranks: dict[int, int] = {0: 0, n + 1: 0}
        for r in range(1, n + 1):
            cols = faces[r]
            rows = faces[r - 1]
            if not cols or not rows:
                ranks[r] = 0
                continue
            row_idx = {f: idx for idx, f in enumerate(rows)}
            entries = []
            for cj, f in enumerate(cols):
                for pos in range(r):
                    sub = f[:pos] + f[pos + 1:]
                    sgn = 1 if (pos % 2 == 0) else -1
                    entries.append((row_idx[sub], cj, sgn))
            ranks[r] = rank_mod_p(len(rows), len(cols), entries, p)
        for r in range(0, n):
            h = len(faces[r]) - ranks[r] - ranks[r + 1]
            if h:
                betti[r + 1] += h
    assert sum(((-1) ** i) * b for i, b in enumerate(betti)) == 0
    return betti


def test_ast_zero_float_audit():
    vzf_path = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.ast_zero_float_audit(vzf_path) == (0, 0, 0)


def test_exact_and_hp_artifacts_exist_and_consistent():
    exact = json.loads((REPO_ROOT / "verify" / "results_exact.json").read_text(encoding="utf-8"))
    hp = json.loads((REPO_ROOT / "verify" / "results_hp.json").read_text(encoding="utf-8"))
    assert exact["ast_audit"] == [0, 0, 0]
    assert exact["featured_examples"]["I_2_1"]["k_coeffs"] == [2, 3, 1]
    assert exact["featured_examples"]["I_2_2"]["k_coeffs"] == [3, 6, 4, 1]
    assert exact["featured_examples"]["M_3"]["k_coeffs"] == [4, 7, 3]
    assert exact["featured_examples"]["M_4"]["k_coeffs"] == [5, 12, 10, 3]
    assert exact["featured_examples"]["M_5"]["k_coeffs"] == [6, 18, 22, 13, 3]
    assert exact["featured_examples"]["L_2_6"]["k_coeffs"] == [15, 18, 4, 1]
    assert exact["featured_examples"]["L_6_15"]["k_coeffs"] == [37, 58, 56, 70, 56, 28, 8, 1]
    assert hp["I_ell_m_roots"]["I_2_2"]["non_real_root_count"] == 2
    assert hp["M_n_roots"]["M_4"]["non_real_root_count"] == 2
    assert hp["L_m_r_roots"]["L_2_6"]["non_real_root_count"] == 2
    assert hp["L_m_r_roots"]["L_6_15"]["non_real_root_count"] == 6


@pytest.mark.parametrize("p", [2, 3, 5])
def test_characteristic_invariance_featured_families(p):
    """Verify Hochster Betti tables match over F_2, F_3, F_5 and Q (characteristic-free)."""
    cases = [
        (vzf.gens_I_ell_m(2, 1), 3, vzf.formula_beta_I_ell_m(2, 1, 3)),
        (vzf.gens_I_ell_m(2, 2), 2, vzf.formula_beta_I_ell_m(2, 2, 2)),
        (vzf.gens_M_n(3), 2, vzf.formula_beta_M_n(3, 2)),
        (vzf.gens_L_m_r(2, 1), 3, [1, 16, 24, 12, 3]),
    ]
    for gens, k, expected in cases:
        gk = vzf.power_gens(gens, k)
        assert betti_hochster_fp(gk, p) == expected


def test_theorem2_universal_strict_violation_and_limit():
    for ell in range(2, 8):
        for m in range(1, 8):
            ks = vzf.formula_k_I_ell_m(ell, m)
            assert ks[0] == m + 1
            assert ks[-1] == 1
            for i in range(2, ell + m + 1):
                assert Fraction(ks[i - 1], ks[0]) < vzf.comb(ell + m - 1, i - 1)
            assert Fraction(ks[-1], ks[0]) == Fraction(1, m + 1)


def test_theorem3_m_primary_violation_and_newton_criterion():
    for n in range(3, 15):
        ks = vzf.formula_k_M_n(n)
        assert ks[0] == n + 1
        assert ks[-1] == 3
        for i in range(2, n + 1):
            assert Fraction(ks[i - 1], ks[0]) < vzf.comb(n - 1, i - 1)
        if n >= 4:
            a0 = Fraction(n + 1)
            a1 = Fraction((n - 2) * (n + 3), 2)
            a2 = Fraction((n - 2) * (n - 3) * (n + 5), 6)
            assert (n - 3) * a1 * a1 - 2 * (n - 2) * a0 * a2 < 0


def test_theorem4_log_concavity_and_unimodality_failure():
    # Log-concavity failure for every n >= 4
    for n in range(4, 11):
        m = n - 2
        # Threshold: 2r > (comb(n,3)^2 / comb(n,4)) - comb(n,2)
        c2, c3, c4 = vzf.comb(n, 2), vzf.comb(n, 3), vzf.comb(n, 4)
        r = (c3 * c3 // c4) + 1
        ks = vzf.formula_k_L_m_r(m, r)
        assert ks[2] * ks[2] < ks[1] * ks[3], f"Expected non-log-concavity at n={n}, r={r}"

    # Unimodality failure (bimodality) for every n >= 8
    for n in range(8, 13):
        m = n - 2
        c2, c3, c4 = vzf.comb(n, 2), vzf.comb(n, 3), vzf.comb(n, 4)
        assert c3 < c4
        r = ((c3 - c2) // 2) + 1
        ks = vzf.formula_k_L_m_r(m, r)
        assert ks[1] > ks[2] and ks[2] < ks[3], f"Expected bimodality at n={n}, r={r}"


def test_negative_control_positive_regimes():
    """
    Adversarial control: regimes where Theorem 1 proves Conjecture 1.4 /
    real-rootedness / log-concavity MUST hold.
    """
    # 1. Ambient dimension n = 2, non-equigenerated reducible fiber cone
    # I = (x^4, x^2 y^2, x y^4, y^6) -> ell = 2 = n, must satisfy k_2 / k_1 == 1
    I_n2 = [(4, 0), (2, 2), (1, 4), (0, 6)]
    bs = [vzf.betti_hochster_q(vzf.power_gens(I_n2, k)) for k in range(1, 7)]
    k1 = bs[-1][1] - bs[-2][1]
    k2 = bs[-1][2] - bs[-2][2]
    assert k1 == k2 and k1 > 0

    # 2. Complete intersection equigenerated ideal A = (x^2, y^2, z^2) -> equality
    A3 = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    bs_a3 = [vzf.betti_hochster_q(vzf.power_gens(A3, k)) for k in range(1, 5)]
    k1_a = bs_a3[3][1] - 2 * bs_a3[2][1] + bs_a3[1][1]
    k2_a = bs_a3[3][2] - 2 * bs_a3[2][2] + bs_a3[1][2]
    k3_a = bs_a3[3][3] - 2 * bs_a3[2][3] + bs_a3[1][3]
    assert (k1_a, k2_a, k3_a) == (1, 2, 1)

    # 3. Dimension n = 3 counterexamples to Conj 1.4 MUST still be real-rooted & log-concave
    for ks in (vzf.formula_k_I_ell_m(2, 1), vzf.formula_k_M_n(3)):
        assert ks[0] - ks[1] + ks[2] == 0
        disc = ks[1] * ks[1] - 4 * ks[0] * ks[2]
        assert disc >= 0
        assert ks[1] * ks[1] > ks[0] * ks[2]


def test_negative_control_perturbation_rejected():
    """Adversarial control: perturbing closed-form Betti formulas must fail against Hochster."""
    bk = vzf.betti_hochster_q(vzf.power_gens(vzf.gens_M_n(3), 2))
    pred = vzf.formula_beta_M_n(3, 2)
    assert bk == pred
    perturbed = list(pred)
    perturbed[2] += 1
    assert bk != perturbed