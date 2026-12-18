#!/usr/bin/env python3
"""
50-digit mpmath high-precision verification of complex root loci for
limiting Kodiyalam polynomials P_I(t) = sum_{i=1}^{K(I)} k_i t^{apd(I)-i}.
"""

import hashlib
import json
import math
import pathlib
import mpmath as mp


def comb(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def k_I_ell_m(ell: int, m: int) -> list[int]:
    return [comb(ell + m, i) - comb(ell - 1, i) for i in range(1, ell + m + 1)]


def k_M_n(n: int) -> list[int]:
    return [n + 1] + [comb(n, i) + 2 * comb(n - 1, i - 1) for i in range(2, n + 1)]


def k_L_m_r(m: int, r: int) -> list[int]:
    n = m + 2
    return [m + 1 + 2 * r, comb(n, 2) + 2 * r] + [comb(n, i) for i in range(3, n + 1)]


def fmt_complex(z: mp.mpc, digits: int = 50) -> dict:
    return {
        "re": mp.nstr(z.real, digits),
        "im": mp.nstr(z.imag, digits),
    }


def main() -> None:
    mp.mp.dps = 65
    tol = mp.mpf("1e-45")

    results: dict = {
        "dps": 65,
        "I_ell_m_roots": {},
        "M_n_roots": {},
        "L_m_r_roots": {},
    }

    # 1. I_{ell, m}: P(t) = (1+t)^{ell-1} * ((1+t)^{m+1} - t^{m+1})
    # Exact non-trivial roots: t_r = -1/2 - (i/2) * cot(pi * r / (m+1)), r = 1..m
    for ell, m in [(2, 2), (2, 3), (2, 4), (2, 6), (3, 2), (3, 3), (4, 2)]:
        # Divide out (1+t)^{ell-1} analytically to avoid multiple-root conditioning issues,
        # and verify both the factored polynomial Q(t) = (1+t)^{m+1} - t^{m+1} and full P(t).
        q_coeffs = [comb(m + 1, j) for j in range(1, m + 2)]  # descending powers t^m .. t^0
        p_coeffs = k_I_ell_m(ell, m)
        # Verify polynomial product (1+t)^{ell-1} * Q(t) == P(t) exactly
        prod = [0] * (ell + m)
        for a in range(ell):
            ca = comb(ell - 1, a)
            for b, qb in enumerate(q_coeffs):
                prod[a + b] += ca * qb
        assert prod == p_coeffs, f"Factorization mismatch for I_{{{ell},{m}}}"

        roots = mp.polyroots([mp.mpf(c) for c in q_coeffs], maxsteps=200, extraprec=40)
        exact_roots = [
            mp.mpc(-mp.mpf("0.5"), -mp.mpf("0.5") * mp.cot(mp.pi * r / (m + 1)))
            for r in range(1, m + 1)
        ]
        # Match roots pairwise
        used = set()
        max_err = mp.mpf(0)
        non_real_count = 0
        for er in exact_roots:
            best_j = -1
            best_d = mp.mpf("1e100")
            for j, nr in enumerate(roots):
                if j in used:
                    continue
                d = abs(nr - er)
                if d < best_d:
                    best_d = d
                    best_j = j
            used.add(best_j)
            if best_d > max_err:
                max_err = best_d
            # Verify full P(er) = 0
            p_val = mp.polyval([mp.mpf(c) for c in p_coeffs], er)
            assert abs(p_val) < tol, f"P(er) != 0 for I_{{{ell},{m}}}: {p_val}"
            if abs(er.imag) > mp.mpf("1e-20"):
                non_real_count += 1
        assert max_err < tol, f"Root match error too large: {max_err}"
        assert non_real_count == 2 * (m // 2), f"Unexpected non-real count: {non_real_count}"
        results["I_ell_m_roots"][f"I_{ell}_{m}"] = {
            "ell": ell,
            "m": m,
            "non_real_root_count": non_real_count,
            "max_abs_err": mp.nstr(max_err, 12),
            "roots_Q": [fmt_complex(z, 50) for z in exact_roots],
        }
        print(f"PASS HP I_{{{ell},{m}}}: {non_real_count} non-real roots, max_err={mp.nstr(max_err, 8)}")

    # 2. M_n (n = 4..8): P(t) = (1+t) * Q_n(t), Q_n(t) = (1+t)^{n-1} + 2(1+t)^{n-2} - t^{n-1}
    for n in [4, 5, 6, 7, 8]:
        p_coeffs = k_M_n(n)
        # Q_n(t) descending coeffs of degree n-2:
        # coeff of t^{n-2-j} (for j=0..n-2) is comb(n-1, j+1) + 2*comb(n-2, j)
        q_coeffs = [comb(n - 1, j + 1) + 2 * comb(n - 2, j) for j in range(0, n - 1)]
        # Verify (1+t) * Q_n(t) == P(t)
        prod = [0] * n
        for j, qj in enumerate(q_coeffs):
            prod[j] += qj
            prod[j + 1] += qj
        assert prod == p_coeffs, f"Factorization mismatch M_{n}"

        roots = mp.polyroots([mp.mpf(c) for c in q_coeffs], maxsteps=200, extraprec=40)
        non_real = [z for z in roots if abs(z.imag) > mp.mpf("1e-20")]
        assert len(non_real) >= 2, f"Expected non-real roots for M_{n}"
        max_res = mp.mpf(0)
        for z in roots:
            val = abs(mp.polyval([mp.mpf(c) for c in p_coeffs], z))
            if val > max_res:
                max_res = val
        assert max_res < tol, f"Residual too large for M_{n}: {max_res}"
        if n == 4:
            # Verify exact roots (-7 +/- i*sqrt(11)) / 10
            z_exact = mp.mpc(-mp.mpf(7) / 10, mp.sqrt(11) / 10)
            err4 = min(abs(z - z_exact) for z in roots)
            assert err4 < tol, f"M_4 exact root mismatch: {err4}"
        results["M_n_roots"][f"M_{n}"] = {
            "n": n,
            "q_coeffs": q_coeffs,
            "non_real_root_count": len(non_real),
            "max_residual": mp.nstr(max_res, 12),
            "roots_Q": [fmt_complex(z, 50) for z in sorted(roots, key=lambda c: (float(c.real), float(c.imag)))],
        }
        print(f"PASS HP M_{n}: {len(non_real)} non-real roots, max_res={mp.nstr(max_res, 8)}")

    # 3. L_{2, 6} (n=4, non-log-concave) and L_{6, 15} (n=8, non-unimodal)
    for m, r in [(2, 6), (6, 15)]:
        p_coeffs = k_L_m_r(m, r)
        # Factor out (1+t)
        q_coeffs = []
        rem = 0
        for c in p_coeffs:
            rem = c - rem
            q_coeffs.append(rem)
        assert q_coeffs[-1] == 0, f"(1+t) does not divide P for L_{{{m},{r}}}"
        q_coeffs = q_coeffs[:-1]
        roots = mp.polyroots([mp.mpf(c) for c in q_coeffs], maxsteps=200, extraprec=40)
        non_real = [z for z in roots if abs(z.imag) > mp.mpf("1e-20")]
        assert len(non_real) >= 2
        max_res = max(abs(mp.polyval([mp.mpf(c) for c in p_coeffs], z)) for z in roots)
        assert max_res < tol
        results["L_m_r_roots"][f"L_{m}_{r}"] = {
            "m": m,
            "r": r,
            "n": m + 2,
            "k_coeffs": p_coeffs,
            "q_coeffs": q_coeffs,
            "non_real_root_count": len(non_real),
            "max_residual": mp.nstr(max_res, 12),
            "roots_Q": [fmt_complex(z, 50) for z in sorted(roots, key=lambda c: (float(c.real), float(c.imag)))],
        }
        print(f"PASS HP L_{{{m},{r}}}: {len(non_real)} non-real roots, max_res={mp.nstr(max_res, 8)}")

    out_path = pathlib.Path(__file__).resolve().parent / "results_hp.json"
    payload = json.dumps(results, indent=2, sort_keys=True) + "\n"
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"WROTE {out_path} (SHA256={digest})")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()