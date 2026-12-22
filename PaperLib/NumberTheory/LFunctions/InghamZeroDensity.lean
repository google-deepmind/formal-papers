module

public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi

import PaperLib.NumberTheory.LFunctions.DirichletFourthMoment
import PaperLib.NumberTheory.LFunctions.InghamZeroDetection

/-!
# Ingham's Zero-Density Theorem for Dirichlet $L$-Functions

This module combines the unconditional fixed-modulus fourth-moment estimate for Dirichlet
$L$-functions on the critical line (`PaperLib.NumberTheory.LFunctions.DirichletFourthMoment`)
with the zero-detection reduction (`PaperLib.NumberTheory.LFunctions.InghamZeroDetection`) to
prove Ingham's zero-density bound unconditionally under standard Lean axioms: for every
$\varepsilon > 0$ there exists $C > 0$ such that for all moduli $l \ge 1$,
$\sigma \in [1/2, 1]$, and $T \ge 1$,
\[
  \sum_{\chi \bmod l} N(\sigma, T, \chi) \le
    C\,(l T)^{\frac{3 - 3\sigma}{2 - \sigma} + \varepsilon}.
\]
We also provide the band-restricted variant `exists_zeroDensitySumFrom_ingham_le` (for zeros with
$T_0 \le |\mathrm{Im}(\rho)| \le T$) and the restriction `exists_zeroDensitySum_ingham_of_gqrh`
under `GeneralizedQuasiRiemannHypothesis a`.

## Main declarations

- `DirichletCharacter.exists_zeroDensitySum_ingham_le`: unconditional Ingham zero-density estimate
  for `DirichletCharacter.zeroDensitySum` across all moduli $l \ge 1$, $1 / 2 \le \sigma \le 1$,
  and $T \ge 1$.
- `DirichletCharacter.exists_zeroDensitySumFrom_ingham_le`: corresponding unconditional Ingham
  zero-density estimate for the band-restricted sum `DirichletCharacter.zeroDensitySumFrom`.
- `DirichletCharacter.exists_zeroDensitySum_ingham_of_gqrh`: Ingham zero-density bound restricted
  to $1 / 2 \le \sigma \le a$ together with vanishing for $\sigma > a$ under
  `GeneralizedQuasiRiemannHypothesis a`.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace DirichletCharacter

/-- **Ingham's zero-density theorem for Dirichlet $L$-functions**: for every $\varepsilon > 0$
there exists $C > 0$ depending only on $\varepsilon$ such that for every modulus $l \ge 1$, every
$\sigma \in [1 / 2, 1]$, and every $T \ge 1$,
$\sum_{\chi \bmod l} N(\sigma, T, \chi) \le
C\,(l T)^{\frac{3 - 3\sigma}{2 - \sigma} + \varepsilon}$. -/
theorem exists_zeroDensitySum_ingham_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (σ T : ℝ),
      1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
        zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε) :=
  exists_zeroDensitySum_ingham_of_fourthMoment hε
    (fun _ hε' ↦ exists_sum_integral_norm_LFunction_fourth_le hε')

/-- **Band-restricted Ingham zero-density estimate**: for every $\varepsilon > 0$ there exists
$C > 0$ such that for all $l \ge 1$, $1 / 2 \le \sigma \le 1$, $0 \le T_0$, and $1 \le T$,
`zeroDensitySumFrom l σ T₀ T` satisfies the Ingham upper bound. -/
theorem exists_zeroDensitySumFrom_ingham_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (σ T₀ T : ℝ),
      1 / 2 ≤ σ → σ ≤ 1 → 0 ≤ T₀ → 1 ≤ T →
        zeroDensitySumFrom l σ T₀ T ≤ C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
  obtain ⟨C, hC, hbd⟩ := exists_zeroDensitySum_ingham_le hε
  refine ⟨C, hC, fun l _ σ T₀ T hσ1 hσ2 _ hT ↦ ?_⟩
  exact (zeroDensitySumFrom_le_zeroDensitySum l σ T₀ T).trans (hbd l σ T hσ1 hσ2 hT)

/-- **Ingham zero-density estimate under the Generalized Quasi-Riemann Hypothesis**: assuming
`GeneralizedQuasiRiemannHypothesis a` with $a \le 1$, for every $\varepsilon > 0$ there exists
$C > 0$ such that the Ingham bound holds on $[1 / 2, a]$ while `zeroDensitySum l σ T = 0` for
every $\sigma > a$. -/
theorem exists_zeroDensitySum_ingham_of_gqrh {a ε : ℝ}
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) (ha : a ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε)) ∧
      (∀ (l : ℕ) [NeZero l] (σ T : ℝ), a < σ → zeroDensitySum l σ T = 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_zeroDensitySum_ingham_le hε
  refine ⟨C, hC, ?_, ?_⟩
  · intro l _ σ T hσ1 hσa hT
    exact hbd l σ T hσ1 (hσa.trans ha) hT
  · intro l _ σ T hσa
    exact zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis l hGQRH hσa T

end DirichletCharacter
