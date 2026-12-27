# Erdős Problem 1039 — Linear Inradius Lower Bound for Polynomial Lemniscates (Lean 4)

A Lean 4 formalization by **Gemini Neon** of `Erdos1039.erdos_1039`, `Erdos1039.erdos_1039.variants.pommerenke`, and `Erdos1039.erdos_1039.variants.klr` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1039.lean) (upstream commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Formalized by**: **Gemini Neon**
- **Mathematical References**:
  - P. Erdős, F. Herzog, G. Piranian, *Metric properties of polynomials*, J. Analyse Math. 6 (1958), 125–148.
  - Ch. Pommerenke, *On metric properties of complex polynomials*, Michigan Math. J. 8 (1961), 97–115.
  - M. Krishnapur, E. Lundberg, K. Ramachandran, *On the area of polynomial lemniscates*, [arXiv:2503.18270](https://arxiv.org/abs/2503.18270) (2025).
  - Price, Sothanaphan, and Bloom (2026) (Erdős Problem #1039 discussion) and Section 2 exposition in [arXiv:2609.06461](https://arxiv.org/abs/2609.06461).

## Target Statements

```lean
theorem Erdos1039.erdos_1039 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / n ≤ ρ z

theorem Erdos1039.erdos_1039.variants.pommerenke (n : ℕ) (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : 1 / (2 * Real.exp 1 * n ^ 2) ≤ ρ z

theorem Erdos1039.erdos_1039.variants.klr : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / (n * Real.sqrt (Real.log n)) ≤ ρ z
```

## Proof Overview

We prove the sharp zero-centered bound $\rho(z) \ge 2^{1/n} - 1 > \frac{\log 2}{n}$ completely from scratch over Mathlib (0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Elementary Blaschke product power series**: Inductively construct the Taylor coefficients $b_m$ of $B(w) = \prod_j \frac{w - v_j}{1 - \overline{v_j} w}$ (for $|v_j| < 1$) via a one-factor telescoping identity giving $\sum_{m=0}^N |b_m|^2 \le 1$, $b_0 = \prod_j (-v_j)$, and $\sum_{m=0}^\infty b_m v_j^m = 0$.
2. **Kernel Cauchy–Schwarz inequality**: Applying finite-sum Cauchy–Schwarz to $S_m = \sum_j v_j^m$ and $h_m = \mathbf{1}_{m=0} - \bar{\lambda} b_m$ yields $\sum_{i,j} \Re((1 - \overline{v_i} v_j)^{-1}) \ge n^2 / (1 - \prod_j |v_j|^2)$.
3. **Kernel product bound on the unit circle**: Differentiating $L(a) = \sum_{i,j} \log |1 - a \overline{u_i} u_j|$ on $[0, 1)$ gives $\prod_{i,j} |1 - a \overline{u_i} u_j| \le (1 - a^n)^n$ for $|u_j| = 1$.
4. **Maximum modulus & matched-product inequality**: Pushing each root to the unit circle via the maximum modulus principle and applying an algebraic separation identity with $A = 1 + t$ yields $\prod_i |p(w_i)| \le ((1+t)^n - 1)^n$ whenever $|w_i - z_i| \le t$.
5. **Inradius & corollaries**: Taking $T_n = 2^{1/n} - 1$ guarantees some disc $B(z_i, T_n) \subseteq \{|p| < 1\}$, hence $\rho(z) \ge T_n > (\log 2)/n$, which immediately implies `erdos_1039` ($c = \log 2$), `erdos_1039.variants.pommerenke`, and `erdos_1039.variants.klr` ($c = (\log 2)\sqrt{\log 2}$).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (`Solution.lean`: 0 errors, 0 warnings, 0 `sorry`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Statement Parity**: Verified 0-diff under `set_option pp.all true` between `Challenge.lean` and `Solution.lean`.

## License

Apache-2.0
