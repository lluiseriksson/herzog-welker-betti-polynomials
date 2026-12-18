# Complete Resolution of the Herzog-Welker Conjecture on Kodiyalam Betti Polynomials

Companion verification repository for:

> **Lluis Eriksson**, *Complete Resolution of the Herzog-Welker Conjecture and Companion Questions on Kodiyalam Betti Polynomials of Powers of Ideals* (December 2026).

## Main Results

We give a complete, characteristic-free resolution of **Herzog-Welker Conjecture 1.4** (*J. Pure Appl. Algebra* **215** (2011), 589-596, `arXiv:0910.3396`) and its three companion questions on real-rootedness, asymptotic log-concavity, and asymptotic unimodality of Kodiyalam Betti polynomials across every ambient dimension $n \ge 1$ and every analytic spread $1 \le \ell \le n$:

1. **Structural Decomposition & Sharp Positive Thresholds (Theorem 2.1):** Exact associativity-formula decomposition of $k_i(I)$ over top-dimensional minimal primes of the fiber cone $F(I)$, proving Conjecture 1.4 for all $n \le 2$, all $\ell = 1$, and all ideals with domain fiber cone and $\mathfrak{K}(I) \le 4$ (without Cohen-Macaulay hypotheses), plus universal real-rootedness and asymptotic strict log-concavity/unimodality for all $n \le 3$.
2. **Universal Disproof for $2 \le \ell \le n - 1$ (Theorem 3.1):** Explicit monomial family $I_{\ell, m} = (x_1^2, \dots, x_\ell^2, x_1 x_2 z_1, \dots, x_1 x_2 z_m)$ ($n = \ell + m \ge 3$) with closed-form Betti numbers for all $k \ge 1$, violating Conjecture 1.4 at every $2 \le i \le n$ with $k_n / k_1 = 1/(m+1) \to 0$, and yielding $2\lfloor m/2 \rfloor$ non-real roots for all $m \ge 2$ ($n \ge 4$).
3. **Universal Disproof at Full Analytic Spread $\ell = n$ (Theorem 4.1):** Explicit $\mathfrak{m}$-primary monomial family $M_n = (x_1^4, \dots, x_n^4) + x_1^2 x_2^2 \mathfrak{m}$ ($n \ge 3$) with closed-form Betti numbers for all $k \ge 1$, violating Conjecture 1.4 at every $2 \le i \le n$ with $k_n / k_1 = 3/(n+1) \to 0$, and violating Newton's real-rootedness inequality for every $n \ge 4$.
4. **Disproof of Asymptotic Log-Concavity ($n \ge 4$) and Unimodality ($n \ge 8$) (Theorem 5.1):** Explicit $(m+4)$-generator two-component fiber cone family $L_{m, r}$ ($n = m+2 \ge 4, \ell = 2$), giving non-log-concavity at $n = 4, r = 6$ ($(15, 18, 4, 1)$, $16 < 18$) and strict bimodality at $n = 8, r = 15$ ($(37, 58, 56, 70, 56, 28, 8, 1)$).

## Verification Layers

- `verify/verify_zero_float.py`: AST `(0, 0, 0)` exact rational (`Fraction`) Hochster homology verification and exact algebraic sweeps -> `verify/results_exact.json`.
- `verify/hp_check.py`: 65-digit `mpmath` complex root verification (`< 1e-45` residual) -> `verify/results_hp.json`.
- `tests/test_suite.py`: `pytest -v -W error` including characteristic invariance over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{Q}$ and adversarial negative controls.
- `scripts/check_tex_parity.py`: Direct parser verifying every Table 2 cell in `paper/main.tex` against JSON artifacts.
- `lean/HerzogWelker/Main.lean`: Pure `Init`-only Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, all axioms within `{propext, Quot.sound}`).

## Quick Reproduction

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -v -W error tests/test_suite.py
python3 scripts/check_tex_parity.py
(cd lean && lake build && lake env lean AuditAxioms.lean)
sha256sum --check SHA256SUMS
```
