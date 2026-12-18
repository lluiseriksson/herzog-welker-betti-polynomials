#!/usr/bin/env python3
"""
Exact zero-float verification of the complete resolution of the Herzog-Welker
Conjecture (J. Pure Appl. Algebra 215 (2011), 589-596, Conjecture 1.4) and its
companion questions on Kodiyalam Betti polynomials of powers of ideals.

Uses strictly exact integer and rational (fractions.Fraction) arithmetic.
Zero floating-point literals, calls, or modules.
"""

import ast
import hashlib
import json
import math
import pathlib
import sys
from fractions import Fraction
from itertools import combinations


def ast_zero_float_audit(filepath: pathlib.Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports) in filepath."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"numpy", "scipy", "mpmath", "cmath", "statistics"}
    banned_math_attrs = {
        "sqrt", "sin", "cos", "tan", "exp", "log", "log10", "pow",
        "pi", "e", "inf", "nan", "fabs", "fsum", "hypot", "atan", "acos", "asin",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_math_attrs:
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


def comb(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def min_gens(monoms) -> list[tuple[int, ...]]:
    ms = sorted(set(monoms), key=lambda m: (sum(m), m))
    gens: list[tuple[int, ...]] = []
    for m in ms:
        n = len(m)
        if not any(all(g[i] <= m[i] for i in range(n)) for g in gens):
            gens.append(m)
    return gens


def power_gens(gens: list[tuple[int, ...]], k: int) -> list[tuple[int, ...]]:
    n = len(gens[0])
    cur = [tuple([0] * n)]
    for _ in range(k):
        nxt = set()
        for a in cur:
            for g in gens:
                nxt.add(tuple(a[i] + g[i] for i in range(n)))
        cur = min_gens(nxt)
    return cur


def rank_exact_q(rows: int, cols: int, entries: list[tuple[int, int, int]]) -> int:
    """Exact matrix rank over Q via fraction-free Bareiss / Fraction elimination."""
    if rows == 0 or cols == 0 or not entries:
        return 0
    mat = [[Fraction(0) for _ in range(cols)] for _ in range(rows)]
    for r, c, val in entries:
        mat[r][c] = Fraction(val)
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
        piv_val = mat[rank][col]
        for r in range(rank + 1, rows):
            factor = mat[r][col]
            if factor != 0:
                ratio = factor / piv_val
                for c in range(col, cols):
                    mat[r][c] -= ratio * mat[rank][c]
        rank += 1
        if rank == rows:
            break
    return rank


def betti_hochster_q(gens: list[tuple[int, ...]]) -> list[int]:
    """
    Compute exact Betti numbers beta_0(S/I), ..., beta_n(S/I) over Q via
    Hochster's formula on upper Koszul simplicial complexes K^m(I) over all
    multidegrees m in the lcm-lattice of G(I).
    """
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
            entries: list[tuple[int, int, int]] = []
            for cj, f in enumerate(cols):
                for pos in range(r):
                    sub = f[:pos] + f[pos + 1:]
                    sgn = 1 if (pos % 2 == 0) else -1
                    entries.append((row_idx[sub], cj, sgn))
            ranks[r] = rank_exact_q(len(rows), len(cols), entries)

        for r in range(0, n):
            h = len(faces[r]) - ranks[r] - ranks[r + 1]
            if h:
                betti[r + 1] += h

    euler = sum(((-1) ** i) * b for i, b in enumerate(betti))
    assert euler == 0, f"Euler characteristic nonzero: {betti}"
    return betti


def gens_I_ell_m(ell: int, m: int) -> list[tuple[int, ...]]:
    n = ell + m
    gens = []
    for j in range(ell):
        v = [0] * n
        v[j] = 2
        gens.append(tuple(v))
    for r in range(m):
        v = [0] * n
        v[0] = 1
        v[1] = 1
        v[ell + r] = 1
        gens.append(tuple(v))
    return gens


def formula_beta_I_ell_m(ell: int, m: int, k: int) -> list[int]:
    n = ell + m
    res = [1]
    for i in range(1, n + 1):
        ci_term = comb(k + ell - 1, ell - i) * comb(k - 2 + i, i - 1) if i <= ell else 0
        tail = comb(k + ell - 2, ell - 1) * (comb(ell + m, i) - comb(ell, i))
        res.append(ci_term + tail)
    return res


def formula_k_I_ell_m(ell: int, m: int) -> list[int]:
    return [comb(ell + m, i) - comb(ell - 1, i) for i in range(1, ell + m + 1)]


def gens_M_n(n: int) -> list[tuple[int, ...]]:
    gens = []
    for j in range(n):
        v = [0] * n
        v[j] = 4
        gens.append(tuple(v))
    for j in range(n):
        v = [0] * n
        v[0] = 2
        v[1] = 2
        v[j] += 1
        gens.append(tuple(v))
    return gens


def formula_beta_M_n(n: int, k: int) -> list[int]:
    res = [1]
    mult = comb(k + n - 2, n - 1)
    for i in range(1, n + 1):
        ci_term = comb(k + n - 1, n - i) * comb(k - 2 + i, i - 1)
        ci = n if i == 1 else (comb(n + 1, i) - comb(n - 1, i - 2))
        res.append(ci_term + mult * ci)
    return res


def formula_k_M_n(n: int) -> list[int]:
    ks = [n + 1]
    for i in range(2, n + 1):
        ks.append(comb(n, i) + 2 * comb(n - 1, i - 1))
    return ks


def gens_L_m_r(m: int, r: int) -> list[tuple[int, ...]]:
    n = m + 2
    gens = [
        (4 * r + 4, 0) + (0,) * m,
        (4 * r, 4) + (0,) * m,
        (4 * r - 2, 8) + (0,) * m,
        (0, 8 * r + 4) + (0,) * m,
    ]
    for j in range(m):
        z = [0] * m
        z[j] = 1
        gens.append((4 * r + 2, 2) + tuple(z))
    return gens


def formula_k_L_m_r(m: int, r: int) -> list[int]:
    n = m + 2
    ks = [m + 1 + 2 * r, comb(n, 2) + 2 * r]
    for i in range(3, n + 1):
        ks.append(comb(n, i))
    return ks


def hilbert_D_r(r: int, k: int) -> int:
    """
    Exact dimension of degree-k component of D_r = K[s^{2r}, s^{2r-1} v, v^{2r}],
    equal to the number of distinct sums of k elements from {0, 1, 2r}.
    """
    d = 2 * r
    achievable = set()
    for a in range(k + 1):
        for b in range(k - a + 1):
            achievable.add(b + (k - a - b) * d)
    return len(achievable)


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    ast_counts = ast_zero_float_audit(this_file)
    assert ast_counts == (0, 0, 0), f"AST zero-float audit FAILED: {ast_counts}"
    print(f"AST_AUDIT={ast_counts}")

    out: dict = {
        "ast_audit": list(ast_counts),
        "theorem2_I_ell_m_hochster": {},
        "theorem3_M_n_hochster": {},
        "theorem4_L_m_r_hochster": {},
        "theorem4_D_r_hilbert": {},
        "algebraic_sweeps": {},
        "featured_examples": {},
    }

    # 1. Theorem 2 exact Hochster verification for I_{ell, m}^k
    t2_cases = [
        (2, 1, 6),
        (2, 2, 5),
        (2, 3, 4),
        (3, 1, 4),
        (3, 2, 3),
    ]
    for ell, m, kmax in t2_cases:
        gens = gens_I_ell_m(ell, m)
        rows = []
        for k in range(1, kmax + 1):
            bk = betti_hochster_q(power_gens(gens, k))
            pred = formula_beta_I_ell_m(ell, m, k)
            assert bk == pred, f"Mismatch I_{{{ell},{m}}}^{k}: {bk} != {pred}"
            rows.append({"k": k, "betti": bk})
        ks = formula_k_I_ell_m(ell, m)
        ratios = [str(Fraction(ki, ks[0])) for ki in ks]
        out["theorem2_I_ell_m_hochster"][f"I_{ell}_{m}"] = {
            "ell": ell,
            "m": m,
            "n": ell + m,
            "k_coeffs": ks,
            "ratios": ratios,
            "powers": rows,
        }
        print(f"PASS Theorem 2 Hochster: I_{{{ell},{m}}} (n={ell+m}, k=1..{kmax}), k_i={ks}")

    # 2. Theorem 3 exact Hochster verification for M_n^k (m-primary, ell = n)
    t3_cases = [
        (3, 5),
        (4, 4),
        (5, 2),
    ]
    for n, kmax in t3_cases:
        gens = gens_M_n(n)
        rows = []
        for k in range(1, kmax + 1):
            bk = betti_hochster_q(power_gens(gens, k))
            pred = formula_beta_M_n(n, k)
            assert bk == pred, f"Mismatch M_{n}^{k}: {bk} != {pred}"
            rows.append({"k": k, "betti": bk})
        ks = formula_k_M_n(n)
        ratios = [str(Fraction(ki, ks[0])) for ki in ks]
        out["theorem3_M_n_hochster"][f"M_{n}"] = {
            "n": n,
            "ell": n,
            "k_coeffs": ks,
            "ratios": ratios,
            "powers": rows,
        }
        print(f"PASS Theorem 3 Hochster: M_{n} (ell={n}, k=1..{kmax}), k_i={ks}")

    # 3. Theorem 4 exact Hochster verification for L_{m, r}^k
    t4_cases = [
        (2, 1, 5),
        (2, 2, 7),
    ]
    for m, r, kmax in t4_cases:
        gens = gens_L_m_r(m, r)
        rows = []
        bs = []
        for k in range(1, kmax + 1):
            bk = betti_hochster_q(power_gens(gens, k))
            bs.append(bk)
            rows.append({"k": k, "betti": bk})
        ks_pred = formula_k_L_m_r(m, r)
        # Verify linear growth slope stabilizes to ks_pred for last two steps
        diff_last = [bs[-1][i] - bs[-2][i] for i in range(1, m + 3)]
        diff_prev = [bs[-2][i] - bs[-3][i] for i in range(1, m + 3)]
        assert diff_last == ks_pred and diff_prev == ks_pred, (
            f"Slope mismatch L_{{{m},{r}}}: {diff_prev}, {diff_last} vs {ks_pred}"
        )
        out["theorem4_L_m_r_hochster"][f"L_{m}_{r}"] = {
            "m": m,
            "r": r,
            "n": m + 2,
            "k_coeffs": ks_pred,
            "powers": rows,
        }
        print(f"PASS Theorem 4 Hochster: L_{{{m},{r}}} (n={m+2}, k=1..{kmax}), k_i={ks_pred}")

    # 4. Exact Hilbert function verification for D_r = K[s^{2r}, s^{2r-1}v, v^{2r}]
    for r in range(1, 9):
        d = 2 * r
        missing_const = comb(d - 1, 2)
        for k in range(d - 1, d + 10):
            dim_k = hilbert_D_r(r, k)
            expected = d * k + 1 - missing_const
            assert dim_k == expected, f"D_{r} Hilbert mismatch at k={k}: {dim_k} != {expected}"
        out["theorem4_D_r_hilbert"][f"D_{r}"] = {
            "r": r,
            "multiplicity": d,
            "missing_const": missing_const,
            "verified_k_range": [d - 1, d + 9],
        }
    print("PASS Theorem 4 Hilbert function of D_r for r=1..8")

    # 5. Exact algebraic sweeps (all inequalities in exact Q)
    t2_checked = 0
    for ell in range(2, 10):
        for m in range(1, 10):
            ks = formula_k_I_ell_m(ell, m)
            assert sum(((-1) ** (i + 1)) * ks[i] for i in range(len(ks))) == 0
            for i in range(2, ell + m + 1):
                lhs = Fraction(ks[i - 1], ks[0])
                rhs = Fraction(comb(ell + m - 1, i - 1), 1)
                assert lhs < rhs, f"Violation check failed I_{{{ell},{m}}} at i={i}"
                t2_checked += 1

    t3_checked = 0
    newton_checked = 0
    for n in range(3, 21):
        ks = formula_k_M_n(n)
        assert sum(((-1) ** (i + 1)) * ks[i] for i in range(len(ks))) == 0
        for i in range(2, n + 1):
            lhs = Fraction(ks[i - 1], ks[0])
            rhs = Fraction(comb(n - 1, i - 1), 1)
            assert lhs < rhs, f"Violation check failed M_{n} at i={i}"
            t3_checked += 1
        if n >= 4:
            a0 = Fraction(n + 1)
            a1 = Fraction((n - 2) * (n + 3), 2)
            a2 = Fraction((n - 2) * (n - 3) * (n + 5), 6)
            disc_lhs = (n - 3) * a1 * a1 - 2 * (n - 2) * a0 * a2
            disc_rhs = Fraction(-(n - 3) * ((n - 2) ** 2) * (n - 1) * (n + 7), 12)
            assert disc_lhs == disc_rhs and disc_lhs < 0
            newton_checked += 1

    # Featured examples for Theorem 4 (log-concavity failure at n=4, unimodality failure at n=8)
    ks_L26 = formula_k_L_m_r(2, 6)
    assert ks_L26 == [15, 18, 4, 1]
    assert ks_L26[2] ** 2 < ks_L26[1] * ks_L26[3]  # 16 < 18

    ks_L615 = formula_k_L_m_r(6, 15)
    assert ks_L615 == [37, 58, 56, 70, 56, 28, 8, 1]
    assert ks_L615[1] > ks_L615[2] and ks_L615[2] < ks_L615[3]  # 58 > 56 < 70

    # Also verify exact localization exponent identities for L_{m, r} for r = 1..20
    loc_checked = 0
    for r in range(1, 21):
        u0 = (4 * r + 4, 0, 1)
        u1 = (4 * r, 4, 1)
        u2 = (4 * r - 2, 8, 1)
        u3 = (0, 8 * r + 4, 1)
        w = (4 * r + 2, 2, 1)
        # u0 * u2 = x^2 * u1^2
        assert tuple(u0[j] + u2[j] for j in range(3)) == (2 + 2 * u1[0], 2 * u1[1], 2 * u1[2])
        # u0^r * u3 = y^{4r} * u1^{r+1}
        assert tuple(r * u0[j] + u3[j] for j in range(3)) == ((r + 1) * u1[0], 4 * r + (r + 1) * u1[1], (r + 1) * u1[2])
        # u2 * u0 = x^2 * u1^2 -> u0 = x^2 u1^2 / u2
        # u2 * w = y^2 z_j u1^2 -> w = y^2 z_j u1^2 / u2
        assert tuple(u2[j] + w[j] for j in range(3)) == (2 * u1[0], 2 + 2 * u1[1], 2 * u1[2])
        # w_i * w_j = z_i z_j u0 * u1
        assert tuple(2 * w[j] for j in range(3)) == tuple(u0[j] + u1[j] for j in range(3))
        loc_checked += 1

    out["algebraic_sweeps"] = {
        "t2_ratio_inequalities_checked": t2_checked,
        "t3_ratio_inequalities_checked": t3_checked,
        "t3_newton_discriminants_checked": newton_checked,
        "t4_localization_identities_checked": loc_checked,
    }
    out["featured_examples"] = {
        "I_2_1": {"n": 3, "ell": 2, "k_coeffs": formula_k_I_ell_m(2, 1), "k3_over_k1": "1/2"},
        "I_2_2": {"n": 4, "ell": 2, "k_coeffs": formula_k_I_ell_m(2, 2), "k4_over_k1": "1/3", "quad_disc": -3},
        "M_3": {"n": 3, "ell": 3, "k_coeffs": formula_k_M_n(3), "k3_over_k1": "3/4"},
        "M_4": {"n": 4, "ell": 4, "k_coeffs": formula_k_M_n(4), "k4_over_k1": "3/5", "quad_disc": -11},
        "M_5": {"n": 5, "ell": 5, "k_coeffs": formula_k_M_n(5), "k5_over_k1": "3/6"},
        "L_2_6": {"n": 4, "ell": 2, "r": 6, "k_coeffs": ks_L26, "k3_sq": 16, "k2_k4": 18},
        "L_6_15": {"n": 8, "ell": 2, "r": 15, "k_coeffs": ks_L615, "valley": [58, 56, 70]},
    }

    out_path = this_file.parent / "results_exact.json"
    payload = json.dumps(out, indent=2, sort_keys=True) + "\n"
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"WROTE {out_path} (SHA256={digest})")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()