module

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind

/-!
# $\ell^\infty$ Regularity of Generalized Minmod and Synchronized Divergence-Free Slope Scaling

Extensions to `PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind` (`minmod`, `minmod3`,
`genMinmodSlope`) and synchronized divergence-free slope scaling directly on `ℝ` (zero proxy
structs):

1. **Associativity, cancellation, and sharp $\ell^\infty$ $1$-Lipschitz regularity of `minmod` and
   `minmod3`**: right-nested reduction `minmod3_eq_minmod_right`, outer transposition
   `minmod3_comm_13`, opposite-sum cancellation, pairwise sign-conflict vanishing, and sharp
   $\ell^\infty$ $1$-Lipschitz bounds `abs_minmod_sub_le`, `abs_minmod_add_le`,
   `abs_minmod3_sub_le`, `abs_minmod3_add_le`.
2. **Extensions for `genMinmodSlope`**: sharpness counterexample `genMinmodSlope_half_not_affine`
   at $\theta = 1/2$, oddness, opposite-sum cancellation, quantitative Lipschitz sum bound
   `abs_dx_mul_genMinmodSlope_add_le` for ODE invariance, and $\Delta x$-scaled cell-edge
   monotone range and positivity preservation (`genMinmod_left_mem_Icc`,
   `genMinmod_right_mem_Icc`, `genMinmod_left_pos`, `genMinmod_right_pos`).
3. **Synchronized divergence-free slope scaling**: one-dimensional clamping ratio `syncSlopeRatio`
   and two-component synchronized factor `syncDivFreeFactor`, $[0, 1]$ range bounds, magnitude
   clamping, sign preservation, exact discrete divergence factorization and vanishing when
   $\bar{a} + \bar{b} = 0$, and concrete examples across all three regimes ($1$, $\in (0, 1)$, and
   $0$).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `minmod3_eq_minmod_right`, `minmod3_comm_13`,
  `minmod3_add_eq_zero_of_add_eq_zero`, `minmod3_eq_zero_of_mul_nonpos_12`,
  `minmod3_eq_zero_of_mul_nonpos_23`, `minmod3_eq_zero_of_mul_nonpos_13`, `abs_minmod_sub_le`,
  `abs_minmod_add_le`, `abs_minmod3_sub_le`, `abs_minmod3_add_le`,
  `genMinmodSlope_half_not_affine`, `genMinmodSlope_neg`,
  `genMinmodSlope_add_eq_zero_of_add_eq_zero`, `abs_dx_mul_genMinmodSlope_add_le`,
  `genMinmod_left_mem_Icc`, `genMinmod_right_mem_Icc`, `genMinmod_left_pos`,
  `genMinmod_right_pos`, `syncSlopeRatio`, `syncSlopeRatio_def`, `syncDivFreeFactor`,
  `syncDivFreeFactor_def`, `syncSlopeRatio_zero_left`, `syncSlopeRatio_zero_right`,
  `syncSlopeRatio_mem_Icc`, `syncDivFreeFactor_mem_Icc`, `syncDivFreeFactor_nonneg`,
  `syncDivFreeFactor_le_one`, `syncDivFreeFactor_le_left`, `syncDivFreeFactor_le_right`,
  `abs_syncSlopeRatio_mul_le`, `abs_syncDivFreeFactor_mul_left_le`,
  `abs_syncDivFreeFactor_mul_right_le`, `syncSlopeRatio_mul_mul_nonneg`,
  `syncDivFreeFactor_mul_add`, `syncDivFreeFactor_mul_add_eq_zero`.

## References

* Alina Chertock, Alexander Kurganov, Michael Redle, Kailiang Wu, *A New Locally Divergence-Free
  Path-Conservative Central-Upwind Scheme for Ideal and Shallow Water Magnetohydrodynamics*,
  arXiv:2212.02682 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Extensions and $\ell^\infty$ Lipschitz Regularity of `minmod` and `minmod3` -/

section MinmodExtensions

/-- Right-nested reduction of `minmod3` to the two-argument `minmod` limiter:
$\mathrm{minmod}_3(a, b, c) = \mathrm{minmod}(a, \mathrm{minmod}(b, c))$. -/
theorem minmod3_eq_minmod_right (a b c : ℝ) : minmod3 a b c = minmod a (minmod b c) := by
  by_cases hbc_pos : 0 < b ∧ 0 < c
  · have hbc : minmod b c = min b c := by rw [minmod_def, ite_eq_left hbc_pos]
    have hm : 0 < min b c := lt_min hbc_pos.1 hbc_pos.2
    rw [hbc, minmod3_eq_ite, minmod_def]
    by_cases ha : 0 < a
    · rw [ite_eq_left ⟨ha, hbc_pos.1, hbc_pos.2⟩, ite_eq_left ⟨ha, hm⟩]
    · have hn1 : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := fun h ↦ ha h.1
      have hn2 : ¬ (a < 0 ∧ b < 0 ∧ c < 0) := fun h ↦ by linarith [hbc_pos.1, h.2.1]
      have hn3 : ¬ (0 < a ∧ 0 < min b c) := fun h ↦ ha h.1
      have hn4 : ¬ (a < 0 ∧ min b c < 0) := fun h ↦ by linarith [hm, h.2]
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]
  · by_cases hbc_neg : b < 0 ∧ c < 0
    · have hbc : minmod b c = max b c := by
        rw [minmod_def, ite_eq_right hbc_pos, ite_eq_left hbc_neg]
      have hM : max b c < 0 := max_lt hbc_neg.1 hbc_neg.2
      rw [hbc, minmod3_eq_ite, minmod_def]
      by_cases ha : a < 0
      · have hn1 : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := fun h ↦ by linarith [ha, h.1]
        have hn3 : ¬ (0 < a ∧ 0 < max b c) := fun h ↦ by linarith [ha, h.1]
        rw [ite_eq_right hn1, ite_eq_left ⟨ha, hbc_neg.1, hbc_neg.2⟩,
          ite_eq_right hn3, ite_eq_left ⟨ha, hM⟩]
      · have hn1 : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := fun h ↦ by linarith [hbc_neg.1, h.2.1]
        have hn2 : ¬ (a < 0 ∧ b < 0 ∧ c < 0) := fun h ↦ ha h.1
        have hn3 : ¬ (0 < a ∧ 0 < max b c) := fun h ↦ by linarith [hM, h.2]
        have hn4 : ¬ (a < 0 ∧ max b c < 0) := fun h ↦ ha h.1
        rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]
    · have hbc : minmod b c = 0 := by rw [minmod_def, ite_eq_right hbc_pos, ite_eq_right hbc_neg]
      have hn1 : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := fun h ↦ hbc_pos h.2
      have hn2 : ¬ (a < 0 ∧ b < 0 ∧ c < 0) := fun h ↦ hbc_neg h.2
      rw [hbc, minmod_zero_right, minmod3_eq_ite, ite_eq_right hn1, ite_eq_right hn2]

/-- Symmetry of `minmod3` in its first and third arguments. -/
theorem minmod3_comm_13 (a b c : ℝ) : minmod3 a b c = minmod3 c b a := by
  rw [minmod3_comm_left, minmod3_comm_right, minmod3_comm_left]

/-- Opposite-sum cancellation: if $a_i + b_i = 0$ for $i \in \{1, 2, 3\}$, then
$\mathrm{minmod}_3(a_1, a_2, a_3) + \mathrm{minmod}_3(b_1, b_2, b_3) = 0$. -/
theorem minmod3_add_eq_zero_of_add_eq_zero {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h1 : a₁ + b₁ = 0) (h2 : a₂ + b₂ = 0) (h3 : a₃ + b₃ = 0) :
    minmod3 a₁ a₂ a₃ + minmod3 b₁ b₂ b₃ = 0 := by
  rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2,
    eq_neg_of_add_eq_zero_right h3, minmod3_neg, add_neg_cancel]

/-- Vanishing of `minmod3` when the first and second arguments have opposite or zero product
($a b \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_12 {a b c : ℝ} (h : a * b ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_def, minmod_eq_zero_of_mul_nonpos h, minmod_zero_left]

/-- Vanishing of `minmod3` when the second and third arguments have opposite or zero product
($b c \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_23 {a b c : ℝ} (h : b * c ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_eq_minmod_right, minmod_eq_zero_of_mul_nonpos h, minmod_zero_right]

/-- Vanishing of `minmod3` when the first and third arguments have opposite or zero product
($a c \le 0$). -/
theorem minmod3_eq_zero_of_mul_nonpos_13 {a b c : ℝ} (h : a * c ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_comm_right, minmod3_eq_zero_of_mul_nonpos_12 h]

private lemma minmod_eq_max_min (a b : ℝ) :
    minmod a b = max (min a b) (min (max a b) 0) := by
  rw [minmod_def]
  split_ifs with hp hn
  · have hm : 0 < min a b := lt_min hp.1 hp.2
    have hM : 0 ≤ max a b := hm.le.trans min_le_max
    rw [min_eq_right hM, max_eq_left hm.le]
  · have hM : max a b < 0 := max_lt hn.1 hn.2
    rw [min_eq_left hM.le, max_eq_right min_le_max]
  · have hm : min a b ≤ 0 := by
      by_contra! h
      exact hp ⟨h.trans_le (min_le_left a b), h.trans_le (min_le_right a b)⟩
    have hM : 0 ≤ max a b := by
      by_contra! h
      exact hn ⟨(le_max_left a b).trans_lt h, (le_max_right a b).trans_lt h⟩
    rw [min_eq_right hM, max_eq_right hm]

private lemma abs_min_sub_min_le {a₁ a₂ b₁ b₂ d : ℝ}
    (h1 : |a₁ - b₁| ≤ d) (h2 : |a₂ - b₂| ≤ d) :
    |min a₁ a₂ - min b₁ b₂| ≤ d := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]; exact h1
  · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_right hb]; exact h2

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ d : ℝ}
    (h1 : |a₁ - b₁| ≤ d) (h2 : |a₂ - b₂| ≤ d) :
    |max a₁ a₂ - max b₁ b₂| ≤ d := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; exact h2
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; exact h1

/-- Sharp $\ell^\infty$ $1$-Lipschitz continuity of two-argument `minmod`:
$|\mathrm{minmod}(a_1, a_2) - \mathrm{minmod}(b_1, b_2)| \le \max(|a_1 - b_1|, |a_2 - b_2|)$. -/
theorem abs_minmod_sub_le (a₁ a₂ b₁ b₂ : ℝ) :
    |minmod a₁ a₂ - minmod b₁ b₂| ≤ max |a₁ - b₁| |a₂ - b₂| := by
  rw [minmod_eq_max_min, minmod_eq_max_min]
  have hd1 : |a₁ - b₁| ≤ max |a₁ - b₁| |a₂ - b₂| := le_max_left _ _
  have hd2 : |a₂ - b₂| ≤ max |a₁ - b₁| |a₂ - b₂| := le_max_right _ _
  have hd0 : |(0 : ℝ) - 0| ≤ max |a₁ - b₁| |a₂ - b₂| := by
    rw [sub_self, abs_zero]; exact (abs_nonneg _).trans hd1
  exact abs_max_sub_max_le (abs_min_sub_min_le hd1 hd2)
    (abs_min_sub_min_le (abs_max_sub_max_le hd1 hd2) hd0)

/-- Sharp $\ell^\infty$ $1$-Lipschitz sum bound for two-argument `minmod`:
$|\mathrm{minmod}(a_1, a_2) + \mathrm{minmod}(b_1, b_2)| \le \max(|a_1 + b_1|, |a_2 + b_2|)$. -/
theorem abs_minmod_add_le (a₁ a₂ b₁ b₂ : ℝ) :
    |minmod a₁ a₂ + minmod b₁ b₂| ≤ max |a₁ + b₁| |a₂ + b₂| := by
  have h := abs_minmod_sub_le a₁ a₂ (-b₁) (-b₂)
  rwa [minmod_neg, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at h

/-- Sharp $\ell^\infty$ $1$-Lipschitz continuity of three-argument `minmod3`:
$|\mathrm{minmod}_3(a_1, a_2, a_3) - \mathrm{minmod}_3(b_1, b_2, b_3)|
\le \max(|a_1 - b_1|, \max(|a_2 - b_2|, |a_3 - b_3|))$. -/
theorem abs_minmod3_sub_le (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    |minmod3 a₁ a₂ a₃ - minmod3 b₁ b₂ b₃| ≤
      max |a₁ - b₁| (max |a₂ - b₂| |a₃ - b₃|) := by
  rw [minmod3_eq_minmod_right, minmod3_eq_minmod_right]
  exact (abs_minmod_sub_le a₁ (minmod a₂ a₃) b₁ (minmod b₂ b₃)).trans
    (max_le_max_left _ (abs_minmod_sub_le a₂ a₃ b₂ b₃))

/-- Sharp $\ell^\infty$ $1$-Lipschitz sum bound for three-argument `minmod3`:
$|\mathrm{minmod}_3(a_1, a_2, a_3) + \mathrm{minmod}_3(b_1, b_2, b_3)|
\le \max(|a_1 + b_1|, \max(|a_2 + b_2|, |a_3 + b_3|))$. -/
theorem abs_minmod3_add_le (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    |minmod3 a₁ a₂ a₃ + minmod3 b₁ b₂ b₃| ≤
      max |a₁ + b₁| (max |a₂ + b₂| |a₃ + b₃|) := by
  have h := abs_minmod3_sub_le a₁ a₂ a₃ (-b₁) (-b₂) (-b₃)
  rwa [minmod3_neg, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at h

end MinmodExtensions

/-! ### 2. Extensions for `genMinmodSlope` -/

section GenMinmodSlopeExtensions

/-- Sharpness witness for `genMinmodSlope_affine`: at $\theta = 1 / 2 < 1$ and $\Delta x = 1$, the
unit-slope affine stencil $(-1, 0, 1)$ yields limited slope $1 / 2 \ne 1$. -/
theorem genMinmodSlope_half_not_affine : genMinmodSlope (1 / 2) 1 (-1) 0 1 = 1 / 2 := by
  rw [genMinmodSlope_def, minmod3_eq_ite]
  norm_num

/-- Oddness of `genMinmodSlope` in the stencil values $(u_L, u_C, u_R)$. -/
theorem genMinmodSlope_neg (θ dx uL uC uR : ℝ) :
    genMinmodSlope θ dx (-uL) (-uC) (-uR) = -genMinmodSlope θ dx uL uC uR := by
  rw [genMinmodSlope_def, genMinmodSlope_def,
    show θ * ((-uC - -uL) / dx) = -(θ * ((uC - uL) / dx)) by ring,
    show (-uR - -uL) / (2 * dx) = -((uR - uL) / (2 * dx)) by ring,
    show θ * ((-uR - -uC) / dx) = -(θ * ((uR - uC) / dx)) by ring, minmod3_neg]

/-- Opposite-sum cancellation for `genMinmodSlope` when two stencils sum pointwise to zero. -/
theorem genMinmodSlope_add_eq_zero_of_add_eq_zero (θ dx : ℝ) {uL uC uR vL vC vR : ℝ}
    (hL : uL + vL = 0) (hC : uC + vC = 0) (hR : uR + vR = 0) :
    genMinmodSlope θ dx uL uC uR + genMinmodSlope θ dx vL vC vR = 0 := by
  rw [eq_neg_of_add_eq_zero_right hL, eq_neg_of_add_eq_zero_right hC,
    eq_neg_of_add_eq_zero_right hR, genMinmodSlope_neg, add_neg_cancel]

/-- Quantitative Lipschitz sum bound for `genMinmodSlope`: if $\theta \ge 0$, $\Delta x > 0$, and
the pointwise stencil sums are bounded by $M$, then the $\Delta x$-scaled sum of generalized minmod
slopes is bounded by $\max(2\theta, 1) M$. -/
theorem abs_dx_mul_genMinmodSlope_add_le {θ dx M uL uC uR vL vC vR : ℝ}
    (hθ : 0 ≤ θ) (hdx : 0 < dx)
    (hL : |uL + vL| ≤ M) (hC : |uC + vC| ≤ M) (hR : |uR + vR| ≤ M) :
    |dx * (genMinmodSlope θ dx uL uC uR + genMinmodSlope θ dx vL vC vR)| ≤
      max (2 * θ) 1 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hL
  rw [mul_add, dx_mul_genMinmodSlope hdx, dx_mul_genMinmodSlope hdx]
  refine (abs_minmod3_add_le _ _ _ _ _ _).trans (max_le ?_ (max_le ?_ ?_))
  · have hdiff : |θ * (uC - uL) + θ * (vC - vL)| ≤ 2 * θ * M := by
      rw [show θ * (uC - uL) + θ * (vC - vL) = θ * ((uC + vC) - (uL + vL)) by ring,
        abs_mul, abs_of_nonneg hθ]
      have hsub : |(uC + vC) - (uL + vL)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith)
      calc
        θ * |(uC + vC) - (uL + vL)| ≤ θ * (2 * M) := mul_le_mul_of_nonneg_left hsub hθ
        _ = 2 * θ * M := by ring
    exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  · have hdiff : |(uR - uL) / 2 + (vR - vL) / 2| ≤ 1 * M := by
      rw [show (uR - uL) / 2 + (vR - vL) / 2 = ((uR + vR) - (uL + vL)) / 2 by ring,
        abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hsub : |(uR + vR) - (uL + vL)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith)
      linarith
    exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
  · have hdiff : |θ * (uR - uC) + θ * (vR - vC)| ≤ 2 * θ * M := by
      rw [show θ * (uR - uC) + θ * (vR - vC) = θ * ((uR + vR) - (uC + vC)) by ring,
        abs_mul, abs_of_nonneg hθ]
      have hsub : |(uR + vR) - (uC + vC)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith)
      calc
        θ * |(uR + vR) - (uC + vC)| ≤ θ * (2 * M) := mul_le_mul_of_nonneg_left hsub hθ
        _ = 2 * θ * M := by ring
    exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)

/-- Monotone range preservation for the left cell-edge generalized minmod reconstruction
$u_C - \frac{\Delta x}{2}\,s_\theta$ whenever $0 \le \theta \le 2$ and $\Delta x > 0$. -/
theorem genMinmod_left_mem_Icc {θ dx : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (uL uC uR : ℝ) :
    uC - (dx / 2) * genMinmodSlope θ dx uL uC uR ∈
      Set.Icc (min uL (min uC uR)) (max uL (max uC uR)) := by
  have heq : uC - (dx / 2) * genMinmodSlope θ dx uL uC uR = genMusclLeftPlus θ uL uC uR := by
    rw [genMusclLeftPlus_def, show (dx / 2) * genMinmodSlope θ dx uL uC uR =
      (1 / 2 : ℝ) * (dx * genMinmodSlope θ dx uL uC uR) by ring, dx_mul_genMinmodSlope hdx]
  have hmem := genMusclLeftPlus_mem_Icc hθ0 hθ2 uL uC uR
  rw [heq]
  exact ⟨(min_le_min_left uL (min_le_left uC uR)).trans hmem.1,
    hmem.2.trans (max_le_max_left uL (le_max_left uC uR))⟩

/-- Monotone range preservation for the right cell-edge generalized minmod reconstruction
$u_C + \frac{\Delta x}{2}\,s_\theta$ whenever $0 \le \theta \le 2$ and $\Delta x > 0$. -/
theorem genMinmod_right_mem_Icc {θ dx : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (uL uC uR : ℝ) :
    uC + (dx / 2) * genMinmodSlope θ dx uL uC uR ∈
      Set.Icc (min uL (min uC uR)) (max uL (max uC uR)) := by
  have heq : uC + (dx / 2) * genMinmodSlope θ dx uL uC uR = genMusclRightMinus θ uL uC uR := by
    rw [genMusclRightMinus_def, show (dx / 2) * genMinmodSlope θ dx uL uC uR =
      (1 / 2 : ℝ) * (dx * genMinmodSlope θ dx uL uC uR) by ring, dx_mul_genMinmodSlope hdx]
  have hmem := genMusclRightMinus_mem_Icc hθ0 hθ2 uL uC uR
  rw [heq]
  exact ⟨(min_le_right uL (min uC uR)).trans hmem.1,
    hmem.2.trans (le_max_right uL (max uC uR))⟩

/-- Strict positivity preservation for the left cell-edge generalized minmod reconstruction when
$u_L, u_C, u_R > 0$, $0 \le \theta \le 2$, and $\Delta x > 0$. -/
theorem genMinmod_left_pos {θ dx uL uC uR : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (huL : 0 < uL) (huC : 0 < uC) (huR : 0 < uR) :
    0 < uC - (dx / 2) * genMinmodSlope θ dx uL uC uR :=
  (lt_min huL (lt_min huC huR)).trans_le (genMinmod_left_mem_Icc hθ0 hθ2 hdx uL uC uR).1

/-- Strict positivity preservation for the right cell-edge generalized minmod reconstruction when
$u_L, u_C, u_R > 0$, $0 \le \theta \le 2$, and $\Delta x > 0$. -/
theorem genMinmod_right_pos {θ dx uL uC uR : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hdx : 0 < dx)
    (huL : 0 < uL) (huC : 0 < uC) (huR : 0 < uR) :
    0 < uC + (dx / 2) * genMinmodSlope θ dx uL uC uR :=
  (lt_min huL (lt_min huC huR)).trans_le (genMinmod_right_mem_Icc hθ0 hθ2 hdx uL uC uR).1

end GenMinmodSlopeExtensions

/-! ### 3. Synchronized Divergence-Free Slope Scaling (`syncSlopeRatio`, `syncDivFreeFactor`) -/

section SyncDivFreeScaling

/-- One-dimensional clamping ratio comparing a candidate limited slope $\hat{s}$ against a central
reference slope $\bar{a}$: returns $\min(1, \hat{s} / \bar{a})$ when $\hat{s}$ and $\bar{a}$ share
strict sign, and $0$ otherwise. -/
noncomputable def syncSlopeRatio (sHat aBar : ℝ) : ℝ :=
  if 0 < sHat * aBar then min 1 (sHat / aBar) else 0

/-- Two-component synchronized divergence-free slope scaling factor
$\min(1, \min(r_x, r_y))$ formed from directional slope ratios `syncSlopeRatio`. -/
noncomputable def syncDivFreeFactor (sxHat aBar syHat bBar : ℝ) : ℝ :=
  min 1 (min (syncSlopeRatio sxHat aBar) (syncSlopeRatio syHat bBar))

/-- Definitional unfolding of `syncSlopeRatio`. -/
theorem syncSlopeRatio_def (sHat aBar : ℝ) :
    syncSlopeRatio sHat aBar = if 0 < sHat * aBar then min 1 (sHat / aBar) else 0 := by
  rw [syncSlopeRatio]

/-- Definitional unfolding of `syncDivFreeFactor`. -/
theorem syncDivFreeFactor_def (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar =
      min 1 (min (syncSlopeRatio sxHat aBar) (syncSlopeRatio syHat bBar)) := by
  rw [syncDivFreeFactor]

/-- Vanishing of `syncSlopeRatio` when the candidate slope is zero. -/
@[simp, grind =] theorem syncSlopeRatio_zero_left (aBar : ℝ) : syncSlopeRatio 0 aBar = 0 := by
  rw [syncSlopeRatio_def, zero_mul, ite_eq_right (lt_irrefl 0)]

/-- Vanishing of `syncSlopeRatio` when the central reference slope is zero. -/
@[simp, grind =] theorem syncSlopeRatio_zero_right (sHat : ℝ) : syncSlopeRatio sHat 0 = 0 := by
  rw [syncSlopeRatio_def, mul_zero, ite_eq_right (lt_irrefl 0)]

/-- Every directional clamping ratio `syncSlopeRatio` lies in $[0, 1]$. -/
theorem syncSlopeRatio_mem_Icc (sHat aBar : ℝ) : syncSlopeRatio sHat aBar ∈ Set.Icc 0 1 := by
  rw [syncSlopeRatio_def]
  split_ifs with h
  · have hdiv : 0 < sHat / aBar := by
      rcases mul_pos_iff.mp h with ⟨hs, ha⟩ | ⟨hs, ha⟩
      · exact div_pos hs ha
      · exact div_pos_of_neg_of_neg hs ha
    exact ⟨le_min zero_le_one hdiv.le, min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The synchronized divergence-free scaling factor `syncDivFreeFactor` always lies in $[0, 1]$. -/
theorem syncDivFreeFactor_mem_Icc (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar ∈ Set.Icc 0 1 := by
  rw [syncDivFreeFactor_def]
  exact ⟨le_min zero_le_one
    (le_min (syncSlopeRatio_mem_Icc sxHat aBar).1 (syncSlopeRatio_mem_Icc syHat bBar).1),
    min_le_left _ _⟩

/-- Nonnegativity of `syncDivFreeFactor`. -/
theorem syncDivFreeFactor_nonneg (sxHat aBar syHat bBar : ℝ) :
    0 ≤ syncDivFreeFactor sxHat aBar syHat bBar :=
  (syncDivFreeFactor_mem_Icc sxHat aBar syHat bBar).1

/-- Unit upper bound on `syncDivFreeFactor`. -/
theorem syncDivFreeFactor_le_one (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar ≤ 1 :=
  (syncDivFreeFactor_mem_Icc sxHat aBar syHat bBar).2

/-- `syncDivFreeFactor` is bounded above by the first directional ratio
`syncSlopeRatio sxHat aBar`. -/
theorem syncDivFreeFactor_le_left (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar ≤ syncSlopeRatio sxHat aBar := by
  rw [syncDivFreeFactor_def]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- `syncDivFreeFactor` is bounded above by the second directional ratio
`syncSlopeRatio syHat bBar`. -/
theorem syncDivFreeFactor_le_right (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar ≤ syncSlopeRatio syHat bBar := by
  rw [syncDivFreeFactor_def]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- Magnitude clamping of `syncSlopeRatio`: scaling $\bar{a}$ by `syncSlopeRatio sHat aBar` never
exceeds $|\hat{s}|$. -/
theorem abs_syncSlopeRatio_mul_le (sHat aBar : ℝ) :
    |syncSlopeRatio sHat aBar * aBar| ≤ |sHat| := by
  have hr0 : 0 ≤ syncSlopeRatio sHat aBar := (syncSlopeRatio_mem_Icc sHat aBar).1
  rw [abs_mul, abs_of_nonneg hr0]
  rw [syncSlopeRatio_def]
  split_ifs with h
  · have ha : aBar ≠ 0 := fun ha0 ↦ by rw [ha0, mul_zero] at h; exact lt_irrefl 0 h
    have hdiv : 0 < sHat / aBar := by
      rcases mul_pos_iff.mp h with ⟨hs, ha'⟩ | ⟨hs, ha'⟩
      · exact div_pos hs ha'
      · exact div_pos_of_neg_of_neg hs ha'
    have hle : min 1 (sHat / aBar) ≤ |sHat| / |aBar| := by
      rw [← abs_div, abs_of_pos hdiv]
      exact min_le_right _ _
    calc
      min 1 (sHat / aBar) * |aBar| ≤ (|sHat| / |aBar|) * |aBar| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg aBar)
      _ = |sHat| := div_mul_cancel₀ _ (abs_ne_zero.mpr ha)
  · rw [zero_mul]; exact abs_nonneg sHat

/-- First-component magnitude clamping under `syncDivFreeFactor`:
$|\mu\,\bar{a}| \le |\hat{s}_x|$. -/
theorem abs_syncDivFreeFactor_mul_left_le (sxHat aBar syHat bBar : ℝ) :
    |syncDivFreeFactor sxHat aBar syHat bBar * aBar| ≤ |sxHat| := by
  have hμ0 : 0 ≤ syncDivFreeFactor sxHat aBar syHat bBar :=
    syncDivFreeFactor_nonneg sxHat aBar syHat bBar
  have hr0 : 0 ≤ syncSlopeRatio sxHat aBar := (syncSlopeRatio_mem_Icc sxHat aBar).1
  calc
    |syncDivFreeFactor sxHat aBar syHat bBar * aBar|
        = syncDivFreeFactor sxHat aBar syHat bBar * |aBar| := by
          rw [abs_mul, abs_of_nonneg hμ0]
    _ ≤ syncSlopeRatio sxHat aBar * |aBar| :=
        mul_le_mul_of_nonneg_right (syncDivFreeFactor_le_left sxHat aBar syHat bBar)
          (abs_nonneg aBar)
    _ = |syncSlopeRatio sxHat aBar * aBar| := by rw [abs_mul, abs_of_nonneg hr0]
    _ ≤ |sxHat| := abs_syncSlopeRatio_mul_le sxHat aBar

/-- Second-component magnitude clamping under `syncDivFreeFactor`:
$|\mu\,\bar{b}| \le |\hat{s}_y|$. -/
theorem abs_syncDivFreeFactor_mul_right_le (sxHat aBar syHat bBar : ℝ) :
    |syncDivFreeFactor sxHat aBar syHat bBar * bBar| ≤ |syHat| := by
  have hμ0 : 0 ≤ syncDivFreeFactor sxHat aBar syHat bBar :=
    syncDivFreeFactor_nonneg sxHat aBar syHat bBar
  have hr0 : 0 ≤ syncSlopeRatio syHat bBar := (syncSlopeRatio_mem_Icc syHat bBar).1
  calc
    |syncDivFreeFactor sxHat aBar syHat bBar * bBar|
        = syncDivFreeFactor sxHat aBar syHat bBar * |bBar| := by
          rw [abs_mul, abs_of_nonneg hμ0]
    _ ≤ syncSlopeRatio syHat bBar * |bBar| :=
        mul_le_mul_of_nonneg_right (syncDivFreeFactor_le_right sxHat aBar syHat bBar)
          (abs_nonneg bBar)
    _ = |syncSlopeRatio syHat bBar * bBar| := by rw [abs_mul, abs_of_nonneg hr0]
    _ ≤ |syHat| := abs_syncSlopeRatio_mul_le syHat bBar

/-- Sign preservation of the clamped slope: `syncSlopeRatio sHat aBar * aBar` never opposes the
sign of `sHat`. -/
theorem syncSlopeRatio_mul_mul_nonneg (sHat aBar : ℝ) :
    0 ≤ (syncSlopeRatio sHat aBar * aBar) * sHat := by
  rw [show (syncSlopeRatio sHat aBar * aBar) * sHat =
      syncSlopeRatio sHat aBar * (sHat * aBar) by ring]
  have hr0 : 0 ≤ syncSlopeRatio sHat aBar := (syncSlopeRatio_mem_Icc sHat aBar).1
  by_cases h : 0 < sHat * aBar
  · exact mul_nonneg hr0 h.le
  · rw [syncSlopeRatio_def, ite_eq_right h, zero_mul]

/-- Exact discrete divergence factorization under common `syncDivFreeFactor` scaling. -/
theorem syncDivFreeFactor_mul_add (sxHat aBar syHat bBar : ℝ) :
    syncDivFreeFactor sxHat aBar syHat bBar * aBar +
        syncDivFreeFactor sxHat aBar syHat bBar * bBar =
      syncDivFreeFactor sxHat aBar syHat bBar * (aBar + bBar) :=
  (mul_add _ _ _).symm

/-- Exact discrete divergence preservation: whenever the central slopes satisfy
$\bar{a} + \bar{b} = 0$, the synchronized limited slopes also sum to zero. -/
theorem syncDivFreeFactor_mul_add_eq_zero {aBar bBar : ℝ} (sxHat syHat : ℝ)
    (h : aBar + bBar = 0) :
    syncDivFreeFactor sxHat aBar syHat bBar * aBar +
        syncDivFreeFactor sxHat aBar syHat bBar * bBar = 0 := by
  rw [syncDivFreeFactor_mul_add, h, mul_zero]

-- Concrete example for the unclipped regime ($\mu = 1$) of `syncDivFreeFactor` on a
-- divergence-free central-slope pair $(\bar{a}, \bar{b}) = (1, -1)$.
example : syncDivFreeFactor 2 1 (-2) (-1) = 1 := by
  rw [syncDivFreeFactor_def, syncSlopeRatio_def, syncSlopeRatio_def]
  norm_num

-- Concrete example for the strictly damped interior regime ($\mu = 1 / 2 \in (0, 1)$) of
-- `syncDivFreeFactor` on $(\bar{a}, \bar{b}) = (1, -1)$.
example : syncDivFreeFactor (1 / 2) 1 (-2) (-1) = 1 / 2 := by
  rw [syncDivFreeFactor_def, syncSlopeRatio_def, syncSlopeRatio_def]
  norm_num

-- Concrete example for the clipped zero regime ($\mu = 0$) of `syncDivFreeFactor` when a
-- candidate slope opposes the central slope sign.
example : syncDivFreeFactor (-1) 1 (-2) (-1) = 0 := by
  rw [syncDivFreeFactor_def, syncSlopeRatio_def, syncSlopeRatio_def]
  norm_num

end SyncDivFreeScaling

end NumericalAnalysis.FiniteVolume
