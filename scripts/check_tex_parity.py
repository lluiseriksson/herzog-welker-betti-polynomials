#!/usr/bin/env python3
"""
Parse real table cells from paper/main.tex and verify exact parity with
verify/results_exact.json and verify/results_hp.json, plus prose and branding audits.
"""

import json
import pathlib
import re
from fractions import Fraction

REPO = pathlib.Path(__file__).resolve().parent.parent
TEX_PATH = REPO / "paper" / "main.tex"
EXACT = json.loads((REPO / "verify" / "results_exact.json").read_text(encoding="utf-8"))
HP = json.loads((REPO / "verify" / "results_hp.json").read_text(encoding="utf-8"))


def parse_int_tuple(cell: str) -> list[int]:
    m = re.search(r"\(([\d,\s]+)\)", cell)
    assert m, f"Could not parse int tuple from {cell!r}"
    return [int(x.strip()) for x in m.group(1).split(",")]


def parse_fraction_lhs(cell: str) -> Fraction:
    m = re.search(r"(\d+)\s*/\s*(\d+)", cell)
    assert m, f"Could not parse fraction from {cell!r}"
    return Fraction(int(m.group(1)), int(m.group(2)))


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")

    # 1. Structural & branding checks
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented i forbidden"
    assert "—" not in tex and "–" not in tex, "Unicode em/en-dash forbidden in main.tex"
    # Check for '--' outside LaTeX verbatim/comments/commands
    # Remove verbatim blocks and comments
    no_verb = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    no_verb = re.sub(r"(?m)%.*$", "", no_verb)
    assert "--" not in no_verb, "Double hyphen '--' found outside verbatim/comments!"
    assert "remains open" not in tex.lower(), "Speculative 'remains open' forbidden"
    assert "axiom-free" not in tex.lower(), "Avoid claiming 'axiom-free'; state standard axioms subset"

    # 2. Parse Table 2 (tab:featured) rows directly
    m_tab = re.search(r"\\label\{tab:featured\}.*?\\midrule(.*?)\\bottomrule", tex, flags=re.S)
    assert m_tab, "Could not locate tab:featured in paper/main.tex"
    body = m_tab.group(1).strip()
    raw_rows = [r.strip() for r in body.split(r"\\") if r.strip()]
    assert len(raw_rows) == 10, f"Expected 10 rows in tab:featured, found {len(raw_rows)}"

    # Expected lookup from JSON artifacts
    key_map = {
        r"$I_{2, 1}$": ("t2", "I_2_1"),
        r"$I_{2, 2}$": ("t2", "I_2_2"),
        r"$I_{2, 3}$": ("t2", "I_2_3"),
        r"$I_{3, 1}$": ("t2", "I_3_1"),
        r"$I_{3, 2}$": ("t2", "I_3_2"),
        r"$M_3$": ("t3", "M_3"),
        r"$M_4$": ("t3", "M_4"),
        r"$M_5$": ("t3", "M_5"),
        r"$L_{2, 6}$": ("feat", "L_2_6"),
        r"$L_{6, 15}$": ("feat", "L_6_15"),
    }

    checked = 0
    for row in raw_rows:
        cols = [c.strip() for c in row.split("&")]
        assert len(cols) == 6, f"Expected 6 columns in row: {row}"
        ideal_tex, dims_tex, ks_tex, ratio_tex, nreal_tex, _prop = cols
        assert ideal_tex in key_map, f"Unexpected ideal label: {ideal_tex}"
        src, key = key_map[ideal_tex]

        n_t, ell_t, K_t = parse_int_tuple(dims_tex)
        ks_t = parse_int_tuple(ks_tex)
        ratio_t = parse_fraction_lhs(ratio_tex)
        nreal_t = int(re.sub(r"[^0-9]", "", nreal_tex))

        if src == "t2":
            rec = EXACT["theorem2_I_ell_m_hochster"][key]
            assert (n_t, ell_t, K_t) == (rec["n"], rec["ell"], rec["n"])
            assert ks_t == rec["k_coeffs"]
            assert ratio_t == Fraction(ks_t[-1], ks_t[0])
            if nreal_t > 0:
                assert HP["I_ell_m_roots"][key]["non_real_root_count"] == nreal_t
            else:
                assert rec["m"] == 1
        elif src == "t3":
            rec = EXACT["theorem3_M_n_hochster"][key]
            assert (n_t, ell_t, K_t) == (rec["n"], rec["ell"], rec["n"])
            assert ks_t == rec["k_coeffs"]
            assert ratio_t == Fraction(ks_t[-1], ks_t[0])
            if nreal_t > 0:
                assert HP["M_n_roots"][key]["non_real_root_count"] == nreal_t
            else:
                assert rec["n"] == 3
        else:
            rec = EXACT["featured_examples"][key]
            assert (n_t, ell_t, K_t) == (rec["n"], rec["ell"], rec["n"])
            assert ks_t == rec["k_coeffs"]
            assert ratio_t == Fraction(ks_t[-1], ks_t[0])
            assert HP["L_m_r_roots"][key]["non_real_root_count"] == nreal_t

        checked += 1

    print(f"TEX_PARITY_PASS: {checked}/10 Table 2 rows + all branding/prose checks verified")


if __name__ == "__main__":
    main()