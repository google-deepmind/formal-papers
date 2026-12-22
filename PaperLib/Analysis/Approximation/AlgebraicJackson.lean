module

public import PaperLib.Analysis.Approximation.LegendreProjection

import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Fractional Algebraic Jackson Theorem and $C^s([0, 1])$ Hölder Norms

Develops the fractional-order $C^s([0, 1])$ Hölder norms (`Real.holderIntPart`,
`Real.holderFracPart`, `Real.supNormIcc`, `Real.holderSeminormIcc`, `Real.holderNormIcc`), their
basic norm calculus and Hölder interpolation inequality on $[0, 1]$
(`Real.holderSeminormIcc_le_two_mul_rpow`, `Real.holderSeminormIcc_le_of_contDiffOn`), the
fractional algebraic Jackson direct theorem on $[0, 1]$ for $C^{r,\alpha}$ and $C^s([0, 1])$
functions (`Polynomial.exists_poly_abs_sub_eval_le_of_contDiffOn_holder`,
`Polynomial.exists_poly_abs_sub_eval_le_of_holderNormIcc`), the corresponding fractional Legendre
$L^2$-projection rate (`Polynomial.sqrt_integral_sub_legendreProj_sq_le_of_holderNormIcc`), and
concrete Hölder norm evaluations.

## Main declarations

* `Real.holderIntPart`, `Real.holderFracPart`, `Real.one_le_natCeil_of_pos`,
  `Real.holderIntPart_add_holderFracPart`, `Real.holderFracPart_pos`,
  `Real.holderFracPart_le_one`, `Real.eq_holderIntPart_and_holderFracPart_iff`.
* `Real.supNormIcc`, `Real.supNormIcc_nonneg`, `Real.abs_le_supNormIcc`,
  `Real.supNormIcc_add_le`, `Real.supNormIcc_smul`, `Real.supNormIcc_const`.
* `Real.holderSeminormIcc`, `Real.holderSeminormIcc_nonneg`, `Real.holderSeminormIcc_le`,
  `Real.abs_sub_le_holderSeminormIcc_mul`, `Real.holderSeminormIcc_add_le`,
  `Real.holderSeminormIcc_smul`, `Real.holderSeminormIcc_const`,
  `Real.holderSeminormIcc_le_two_mul_rpow`, `Real.holderSeminormIcc_le_of_contDiffOn`.
* `Real.holderNormIcc`, `Real.holderNormIcc_nonneg`, `Real.holderNormIcc_add_le`,
  `Real.holderNormIcc_smul`, `Real.holderNormIcc_const`, `Real.holderNormIcc_const_one`,
  `Real.holderNormIcc_three_div_two_const_one`, `Real.holderNormIcc_sqrt_half`.
* `Polynomial.exists_poly_abs_sub_eval_le_of_contDiffOn_holder`,
  `Polynomial.exists_poly_abs_sub_eval_le_of_holderNormIcc`,
  `Polynomial.sqrt_integral_sub_legendreProj_sq_le_of_holderNormIcc`,
  `Polynomial.exists_poly_abs_sub_eval_le_sqrt`.

## References

* JungHo Lee, Edward H. Kennedy, *Minimax Rates for Learning Smooth Populations of Parameters*,
  arXiv:2610.04135 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set TopologicalSpace
open scoped Real Topology

namespace Real

section HolderExponents

/-- Integer regularity order $r = \lceil s \rceil - 1$ for $C^s([0, 1])$ ($s > 0$). -/
@[expose] def holderIntPart (s : ℝ) : ℕ := Nat.ceil s - 1

lemma holderIntPart_def (s : ℝ) : holderIntPart s = Nat.ceil s - 1 := rfl

/-- Fractional Hölder exponent $\alpha = s - (\lceil s \rceil - 1)$ for $C^s([0, 1])$ ($s > 0$). -/
@[expose] def holderFracPart (s : ℝ) : ℝ := s - (holderIntPart s : ℝ)

lemma holderFracPart_def (s : ℝ) : holderFracPart s = s - (holderIntPart s : ℝ) := rfl

/-- For `0 < s`, `1 ≤ Nat.ceil s`. -/
theorem one_le_natCeil_of_pos {s : ℝ} (hs : 0 < s) : 1 ≤ Nat.ceil s := Nat.ceil_pos.mpr hs

/-- Exact decomposition `(holderIntPart s : ℝ) + holderFracPart s = s`. -/
@[simp, grind =] theorem holderIntPart_add_holderFracPart (s : ℝ) :
    (holderIntPart s : ℝ) + holderFracPart s = s := by rw [holderFracPart_def]; ring

/-- For `0 < s`, the fractional part `holderFracPart s` is strictly positive. -/
theorem holderFracPart_pos {s : ℝ} (hs : 0 < s) : 0 < holderFracPart s := by
  rw [holderFracPart_def, holderIntPart_def, sub_pos]
  exact Nat.lt_ceil.mp (Nat.sub_lt (one_le_natCeil_of_pos hs) Nat.zero_lt_one)

/-- For `0 < s`, the fractional part `holderFracPart s` is at most `1`. -/
theorem holderFracPart_le_one {s : ℝ} (hs : 0 < s) : holderFracPart s ≤ 1 := by
  rw [holderFracPart_def, holderIntPart_def]
  have h1 : 1 ≤ Nat.ceil s := one_le_natCeil_of_pos hs
  have hcast : ((Nat.ceil s - 1 : ℕ) : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  linarith [Nat.le_ceil s]

/-- For `0 < s`, `holderFracPart s ∈ Set.Ioc 0 1`. -/
theorem holderFracPart_mem_Ioc {s : ℝ} (hs : 0 < s) : holderFracPart s ∈ Set.Ioc 0 1 :=
  ⟨holderFracPart_pos hs, holderFracPart_le_one hs⟩

/-- Uniqueness of the $C^{r, \alpha}$ decomposition `s = r + α` with `0 < α ≤ 1`. -/
theorem eq_holderIntPart_and_holderFracPart_iff {s : ℝ} (hs : 0 < s) {r : ℕ} {α : ℝ} :
    ((r : ℝ) + α = s ∧ 0 < α ∧ α ≤ 1) ↔ r = holderIntPart s ∧ α = holderFracPart s := by
  constructor
  · rintro ⟨hrs, hα0, hα1⟩
    have hlt : r < Nat.ceil s := Nat.lt_ceil.mpr (by linarith)
    have hle : Nat.ceil s ≤ r + 1 := Nat.ceil_le.mpr (by push_cast; linarith)
    have hr_eq : r = holderIntPart s := by rw [holderIntPart_def]; omega
    exact ⟨hr_eq, by rw [holderFracPart_def, ← hr_eq, ← hrs]; ring⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨holderIntPart_add_holderFracPart s, holderFracPart_pos hs, holderFracPart_le_one hs⟩

/-- Characterization of `s = r + α` when `0 < α ≤ 1` is given directly. -/
theorem add_eq_iff_eq_holderIntPart_and_holderFracPart {r : ℕ} {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (r : ℝ) + α = s ↔ r = holderIntPart s ∧ α = holderFracPart s :=
  ⟨fun hrs ↦ (eq_holderIntPart_and_holderFracPart_iff
    (by linarith [Nat.cast_nonneg (α := ℝ) r])).mp ⟨hrs, hα0, hα1⟩,
    fun ⟨hr, hα⟩ ↦ by rw [hr, hα]; exact holderIntPart_add_holderFracPart s⟩

@[simp, grind =] theorem holderIntPart_one : holderIntPart 1 = 0 := by simp [holderIntPart_def]

@[simp, grind =] theorem holderFracPart_one : holderFracPart 1 = 1 := by simp [holderFracPart_def]

end HolderExponents

section IntervalHolderNorms

/-- Uniform supremum norm `‖f‖_{C([0, 1])}` on the unit interval `[0, 1]`. -/
@[expose] def supNormIcc (f : ℝ → ℝ) : ℝ := sSup ((fun q ↦ |f q|) '' Set.Icc 0 1)

lemma supNormIcc_def (f : ℝ → ℝ) : supNormIcc f = sSup ((fun q ↦ |f q|) '' Set.Icc 0 1) := rfl

/-- Nonnegativity of `Real.supNormIcc`. -/
theorem supNormIcc_nonneg (f : ℝ → ℝ) : 0 ≤ supNormIcc f :=
  Real.sSup_nonneg <| by rintro v ⟨q, -, rfl⟩; exact abs_nonneg _

/-- Boundedness above of `{|f q| : q ∈ [0, 1]}` for functions continuous on `[0, 1]`. -/
theorem bddAbove_abs_image_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    BddAbove ((fun q ↦ |f q|) '' Set.Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

/-- Pointwise bound `|f x| ≤ supNormIcc f` under an explicit `BddAbove` guard. -/
theorem abs_le_supNormIcc_of_bddAbove {f : ℝ → ℝ}
    (hf : BddAbove ((fun q ↦ |f q|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |f x| ≤ supNormIcc f := le_csSup hf ⟨x, hx, rfl⟩

/-- Pointwise bound `|f x| ≤ supNormIcc f` for `ContinuousOn f (Set.Icc 0 1)`. -/
theorem abs_le_supNormIcc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |f x| ≤ supNormIcc f :=
  abs_le_supNormIcc_of_bddAbove (bddAbove_abs_image_Icc hf) hx

/-- Upper-bound introduction rule for `Real.supNormIcc`. -/
theorem supNormIcc_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) : supNormIcc f ≤ M :=
  Real.sSup_le (by rintro v ⟨x, hx, rfl⟩; exact hf x hx) hM

/-- Upper-bound characterization of `Real.supNormIcc` for `ContinuousOn f (Set.Icc 0 1)`. -/
theorem supNormIcc_le_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {M : ℝ} :
    supNormIcc f ≤ M ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M := by
  rw [supNormIcc_def, csSup_le_iff (bddAbove_abs_image_Icc hf)
    ((nonempty_Icc.mpr zero_le_one).image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h v ⟨x, hx, rfl⟩; exact h x hx⟩

/-- Congruence on `[0, 1]` for `Real.supNormIcc`. -/
theorem supNormIcc_congr {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Icc 0 1)) :
    supNormIcc f = supNormIcc g := by
  rw [supNormIcc_def, supNormIcc_def]; congr 1; exact Set.image_congr fun x hx ↦ congrArg abs (h hx)

@[simp] theorem supNormIcc_const (c : ℝ) : supNormIcc (fun _ ↦ c) = |c| := by
  rw [supNormIcc_def, Set.Nonempty.image_const (nonempty_Icc.mpr zero_le_one), csSup_singleton]

@[simp, grind =] theorem supNormIcc_neg (f : ℝ → ℝ) : supNormIcc (-f) = supNormIcc f := by
  simp [supNormIcc_def]

@[simp, grind =] theorem supNormIcc_smul (c : ℝ) (f : ℝ → ℝ) :
    supNormIcc (c • f) = |c| * supNormIcc f := by
  rw [supNormIcc_def, supNormIcc_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact ⟨fun ⟨x, hx, e⟩ ↦ ⟨|f x|, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, rfl⟩, e⟩ ↦ ⟨x, hx, e⟩⟩

/-- Triangle inequality for `Real.supNormIcc` under explicit `BddAbove` guards. -/
theorem supNormIcc_add_le_of_bddAbove {f g : ℝ → ℝ}
    (hf : BddAbove ((fun q ↦ |f q|) '' Set.Icc 0 1))
    (hg : BddAbove ((fun q ↦ |g q|) '' Set.Icc 0 1)) :
    supNormIcc (f + g) ≤ supNormIcc f + supNormIcc g :=
  supNormIcc_le (add_nonneg (supNormIcc_nonneg f) (supNormIcc_nonneg g)) fun x hx ↦
    (abs_add_le (f x) (g x)).trans
      (add_le_add (abs_le_supNormIcc_of_bddAbove hf hx) (abs_le_supNormIcc_of_bddAbove hg hx))

/-- Triangle inequality for `Real.supNormIcc` on functions continuous on `[0, 1]`. -/
theorem supNormIcc_add_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    supNormIcc (f + g) ≤ supNormIcc f + supNormIcc g :=
  supNormIcc_add_le_of_bddAbove (bddAbove_abs_image_Icc hf) (bddAbove_abs_image_Icc hg)

/-- The $\alpha$-Hölder seminorm $[f]_{C^{0,\alpha}([0, 1])}$ on `[0, 1]`. -/
@[expose] def holderSeminormIcc (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
    q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α}

lemma holderSeminormIcc_def (α : ℝ) (f : ℝ → ℝ) :
    holderSeminormIcc α f = sSup {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α} := rfl

/-- Nonnegativity of `Real.holderSeminormIcc`. -/
theorem holderSeminormIcc_nonneg (α : ℝ) (f : ℝ → ℝ) : 0 ≤ holderSeminormIcc α f :=
  Real.sSup_nonneg <| by
    rintro v ⟨q, -, q', -, -, rfl⟩
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma holderQuotient_le_of_bound {α : ℝ} {f : ℝ → ℝ} {H : ℝ}
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ H * |x - y| ^ α) :
    ∀ v ∈ {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α}, v ≤ H := by
  rintro v ⟨q, hq, q', hq', hne, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α)).mpr
    (hH q hq q' hq')

/-- Boundedness above of the Hölder difference-quotient set from any finite Hölder bound. -/
theorem bddAbove_holderSeminormIcc_set {α : ℝ} {f : ℝ → ℝ} {H : ℝ}
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ H * |x - y| ^ α) :
    BddAbove {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α} :=
  ⟨H, holderQuotient_le_of_bound hH⟩

/-- Upper-bound introduction rule for `Real.holderSeminormIcc`. -/
theorem holderSeminormIcc_le {α : ℝ} {f : ℝ → ℝ} {H : ℝ} (hH_nn : 0 ≤ H)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ H * |x - y| ^ α) :
    holderSeminormIcc α f ≤ H :=
  Real.sSup_le (holderQuotient_le_of_bound hH) hH_nn

/-- Pointwise Hölder inequality with `Real.holderSeminormIcc` under a `BddAbove` guard. -/
theorem abs_sub_le_holderSeminormIcc_mul_of_bddAbove {α : ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α})
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |f x - f y| ≤ holderSeminormIcc α f * |x - y| ^ α := by
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonneg (holderSeminormIcc_nonneg α f) (Real.rpow_nonneg le_rfl α)
  · have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨x, hx, y, hy, hxy, rfl⟩)

/-- Pointwise Hölder inequality with `Real.holderSeminormIcc` assuming finite Hölder constant. -/
theorem abs_sub_le_holderSeminormIcc_mul {α : ℝ} {f : ℝ → ℝ}
    (hH : ∃ H : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ H * |x - y| ^ α)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |f x - f y| ≤ holderSeminormIcc α f * |x - y| ^ α :=
  abs_sub_le_holderSeminormIcc_mul_of_bddAbove (bddAbove_holderSeminormIcc_set hH.choose_spec) hx hy

/-- Congruence on `[0, 1]` for `Real.holderSeminormIcc`. -/
theorem holderSeminormIcc_congr {α : ℝ} {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Icc 0 1)) :
    holderSeminormIcc α f = holderSeminormIcc α g := by
  rw [holderSeminormIcc_def, holderSeminormIcc_def]; congr 1; ext v
  exact exists_congr fun q ↦ and_congr_right fun hq ↦ exists_congr fun q' ↦
    and_congr_right fun hq' ↦ and_congr_right fun _ ↦ by rw [h hq, h hq']

@[simp] theorem holderSeminormIcc_const (α c : ℝ) : holderSeminormIcc α (fun _ ↦ c) = 0 :=
  le_antisymm (holderSeminormIcc_le le_rfl fun _ _ _ _ ↦ by simp) (holderSeminormIcc_nonneg α _)

@[simp, grind =] theorem holderSeminormIcc_neg (α : ℝ) (f : ℝ → ℝ) :
    holderSeminormIcc α (-f) = holderSeminormIcc α f := by
  simp only [holderSeminormIcc_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

@[simp, grind =] theorem holderSeminormIcc_smul (α c : ℝ) (f : ℝ → ℝ) :
    holderSeminormIcc α (c • f) = |c| * holderSeminormIcc α f := by
  rw [holderSeminormIcc_def, holderSeminormIcc_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun ⟨q, hq, q', hq', hne, e⟩ ↦ ⟨|f q - f q'| / |q - q'| ^ α, ⟨q, hq, q', hq', hne, rfl⟩,
      by rw [e, ← mul_sub, abs_mul, mul_div_assoc]⟩,
    fun ⟨_, ⟨q, hq, q', hq', hne, rfl⟩, e⟩ ↦ ⟨q, hq, q', hq', hne,
      by rw [← e, ← mul_sub, abs_mul, mul_div_assoc]⟩⟩

/-- Triangle inequality for `Real.holderSeminormIcc` under explicit `BddAbove` guards. -/
theorem holderSeminormIcc_add_le_of_bddAbove {α : ℝ} {f g : ℝ → ℝ}
    (hf : BddAbove {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α})
    (hg : BddAbove {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |g q - g q'| / |q - q'| ^ α}) :
    holderSeminormIcc α (f + g) ≤ holderSeminormIcc α f + holderSeminormIcc α g :=
  holderSeminormIcc_le
    (add_nonneg (holderSeminormIcc_nonneg α f) (holderSeminormIcc_nonneg α g)) fun x hx y hy ↦ by
      calc |(f + g) x - (f + g) y|
          = |(f x - f y) + (g x - g y)| := by simp only [Pi.add_apply]; ring_nf
        _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
        _ ≤ (holderSeminormIcc α f + holderSeminormIcc α g) * |x - y| ^ α := by
            linarith [abs_sub_le_holderSeminormIcc_mul_of_bddAbove hf hx hy,
              abs_sub_le_holderSeminormIcc_mul_of_bddAbove hg hx hy]

/-- Triangle inequality for `Real.holderSeminormIcc` assuming finite Hölder constants. -/
theorem holderSeminormIcc_add_le {α : ℝ} {f g : ℝ → ℝ}
    (hf : ∃ H₁ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ H₁ * |x - y| ^ α)
    (hg : ∃ H₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |g x - g y| ≤ H₂ * |x - y| ^ α) :
    holderSeminormIcc α (f + g) ≤ holderSeminormIcc α f + holderSeminormIcc α g :=
  holderSeminormIcc_add_le_of_bddAbove
    (bddAbove_holderSeminormIcc_set hf.choose_spec)
    (bddAbove_holderSeminormIcc_set hg.choose_spec)

/-- **Pointwise Hölder interpolation on `[0, 1]`**: for `α ∈ (0, 1]` and `f ∈ C^1([0, 1])` with
`|f| ≤ M₀` and `|f'| ≤ M₁` on `[0, 1]`, `|f x - f y| ≤ 2 * M₀ ^ (1 - α) * M₁ ^ α * |x - y| ^ α`. -/
theorem abs_sub_le_two_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin f (Set.Icc 0 1) x| ≤ M₁)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |f x - f y| ≤ 2 * M₀ ^ (1 - α) * M₁ ^ α * |x - y| ^ α := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hbd_lip : |f x - f y| ≤ M₁ * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hf.differentiableOn one_ne_zero z hz).hasDerivWithinAt)
        (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hM₁ z hz) hy hx
  set u : ℝ := |f x - f y|; have hu_nn : 0 ≤ u := abs_nonneg _
  have hp1 : u ^ (1 - α) ≤ 2 * M₀ ^ (1 - α) :=
    (Real.rpow_le_rpow hu_nn ((abs_sub (f x) (f y)).trans (by linarith [hM₀ x hx, hM₀ y hy]) :
      |f x - f y| ≤ 2 * M₀) (sub_nonneg.mpr hα1)).trans <| by
        rw [Real.mul_rpow zero_le_two hM₀_nn]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith)).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg hM₀_nn _)
  have hp2 : u ^ α ≤ M₁ ^ α * |x - y| ^ α :=
    (Real.rpow_le_rpow hu_nn hbd_lip hα0.le).trans_eq (Real.mul_rpow hM₁_nn (abs_nonneg _))
  calc u = u ^ (1 - α) * u ^ α := by
        rw [← Real.rpow_add' hu_nn (by linarith : (1 - α) + α ≠ 0), sub_add_cancel, Real.rpow_one]
    _ ≤ (2 * M₀ ^ (1 - α)) * (M₁ ^ α * |x - y| ^ α) :=
        mul_le_mul hp1 hp2 (Real.rpow_nonneg hu_nn α) (by positivity)
    _ = 2 * M₀ ^ (1 - α) * M₁ ^ α * |x - y| ^ α := by ring

/-- **Explicit Hölder interpolation bound on `[0, 1]`**: for `α ∈ (0, 1]` and `f ∈ C^1([0, 1])`
with `|f| ≤ M₀` and `|f'| ≤ M₁` on `[0, 1]`,
`holderSeminormIcc α f ≤ 2 * M₀ ^ (1 - α) * M₁ ^ α`. -/
theorem holderSeminormIcc_le_two_mul_rpow {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin f (Set.Icc 0 1) x| ≤ M₁) :
    holderSeminormIcc α f ≤ 2 * M₀ ^ (1 - α) * M₁ ^ α := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  exact holderSeminormIcc_le (by positivity) fun x hx y hy ↦
    abs_sub_le_two_mul_rpow hα.1 hα.2 hf hM₀ hM₁ hx hy

private lemma continuousOn_derivWithin_Icc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) := by
  simpa only [iteratedDerivWithin_one] using
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)

/-- **Hölder interpolation inequality on `[0, 1]`**: for `α ∈ (0, 1]` and `f ∈ C^1([0, 1])`,
`holderSeminormIcc α f ≤ 2 * (supNormIcc f) ^ (1 - α) * (supNormIcc (derivWithin f (Icc 0 1))) ^ α`.
-/
theorem holderSeminormIcc_le_of_contDiffOn {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    holderSeminormIcc α f ≤
      2 * (supNormIcc f) ^ (1 - α) * (supNormIcc (derivWithin f (Set.Icc 0 1))) ^ α :=
  holderSeminormIcc_le_two_mul_rpow hα hf (fun _ hx ↦ abs_le_supNormIcc hf.continuousOn hx)
    (fun _ hx ↦ abs_le_supNormIcc (continuousOn_derivWithin_Icc hf) hx)

/-- Boundedness above of $\alpha$-Hölder quotients on `[0, 1]` for `f ∈ C^1([0, 1])`. -/
theorem bddAbove_holderSeminormIcc_set_of_contDiffOn {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    BddAbove {v : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ q' ∈ Set.Icc (0 : ℝ) 1,
      q ≠ q' ∧ v = |f q - f q'| / |q - q'| ^ α} :=
  bddAbove_holderSeminormIcc_set fun _ hx _ hy ↦ abs_sub_le_two_mul_rpow hα.1 hα.2 hf
    (fun _ hz ↦ abs_le_supNormIcc hf.continuousOn hz)
    (fun _ hz ↦ abs_le_supNormIcc (continuousOn_derivWithin_Icc hf) hz) hx hy

/-- Total $C^s([0, 1])$ Hölder norm (`s > 0`). -/
@[expose] def holderNormIcc (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (holderIntPart s + 1), supNormIcc (iteratedDerivWithin j f (Set.Icc 0 1))) +
    holderSeminormIcc (holderFracPart s) (iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1))

lemma holderNormIcc_def (s : ℝ) (f : ℝ → ℝ) :
    holderNormIcc s f = (∑ j ∈ Finset.range (holderIntPart s + 1),
        supNormIcc (iteratedDerivWithin j f (Set.Icc 0 1))) +
      holderSeminormIcc (holderFracPart s)
        (iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1)) := rfl

/-- Nonnegativity of `Real.holderNormIcc`. -/
theorem holderNormIcc_nonneg (s : ℝ) (f : ℝ → ℝ) : 0 ≤ holderNormIcc s f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ supNormIcc_nonneg _) (holderSeminormIcc_nonneg _ _)

/-- Domination of each derivative supremum norm by `Real.holderNormIcc`. -/
theorem supNormIcc_iteratedDerivWithin_le_holderNormIcc {s : ℝ} {j : ℕ}
    (hj : j ≤ holderIntPart s) (f : ℝ → ℝ) :
    supNormIcc (iteratedDerivWithin j f (Set.Icc 0 1)) ≤ holderNormIcc s f :=
  le_add_of_le_of_nonneg (Finset.single_le_sum
    (f := fun k ↦ supNormIcc (iteratedDerivWithin k f (Set.Icc 0 1)))
    (fun _ _ ↦ supNormIcc_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (holderSeminormIcc_nonneg _ _)

/-- Domination of the top-order Hölder seminorm by `Real.holderNormIcc`. -/
theorem holderSeminormIcc_iteratedDerivWithin_le_holderNormIcc (s : ℝ) (f : ℝ → ℝ) :
    holderSeminormIcc (holderFracPart s)
      (iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1)) ≤ holderNormIcc s f :=
  le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ supNormIcc_nonneg _) le_rfl

/-- Pointwise derivative bound by `Real.holderNormIcc` for `ContDiffOn ℝ (holderIntPart s)`. -/
theorem abs_iteratedDerivWithin_le_holderNormIcc {s : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (holderIntPart s) f (Set.Icc 0 1)) {j : ℕ} (hj : j ≤ holderIntPart s)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin j f (Set.Icc 0 1) x| ≤ holderNormIcc s f :=
  (abs_le_supNormIcc (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc zero_lt_one)) hx).trans (supNormIcc_iteratedDerivWithin_le_holderNormIcc hj f)

/-- Pointwise top-order Hölder bound by `Real.holderNormIcc` assuming finite Hölder seminorm. -/
theorem abs_sub_iteratedDerivWithin_le_holderNormIcc_mul {s : ℝ} {f : ℝ → ℝ}
    (hH : ∃ H : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) x -
        iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) y| ≤
        H * |x - y| ^ holderFracPart s)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) x -
      iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) y| ≤
      holderNormIcc s f * |x - y| ^ holderFracPart s :=
  (abs_sub_le_holderSeminormIcc_mul hH hx hy).trans
    (mul_le_mul_of_nonneg_right (holderSeminormIcc_iteratedDerivWithin_le_holderNormIcc s f)
      (Real.rpow_nonneg (abs_nonneg _) _))

/-- Congruence on `[0, 1]` for `Real.holderNormIcc`. -/
theorem holderNormIcc_congr {s : ℝ} {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Icc 0 1)) :
    holderNormIcc s f = holderNormIcc s g := by
  rw [holderNormIcc_def, holderNormIcc_def]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ supNormIcc_congr (iteratedDerivWithin_congr h)
  · exact holderSeminormIcc_congr (iteratedDerivWithin_congr h)

@[simp] theorem holderNormIcc_const (s c : ℝ) : holderNormIcc s (fun _ ↦ c) = |c| := by
  rw [holderNormIcc_def]
  have hsum : ∑ j ∈ Finset.range (holderIntPart s + 1),
      supNormIcc (iteratedDerivWithin j (fun _ ↦ c) (Set.Icc 0 1)) = |c| := by
    refine (Finset.sum_eq_single 0 (fun j _ hj0 ↦ ?_)
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)).trans (by simp)
    rw [supNormIcc_congr (fun x _ ↦ by
      change iteratedDerivWithin j (fun _ ↦ c) (Set.Icc (0 : ℝ) 1) x = 0
      rw [iteratedDerivWithin_const]; simp [hj0]), supNormIcc_const, abs_zero]
  have hsemi : holderSeminormIcc (holderFracPart s)
      (iteratedDerivWithin (holderIntPart s) (fun _ ↦ c) (Set.Icc 0 1)) = 0 := by
    by_cases h0 : holderIntPart s = 0
    · simp [h0]
    · rw [holderSeminormIcc_congr (fun x _ ↦ by
        change iteratedDerivWithin (holderIntPart s) (fun _ ↦ c) (Set.Icc (0 : ℝ) 1) x = 0
        rw [iteratedDerivWithin_const]; simp [h0]), holderSeminormIcc_const]
  rw [hsum, hsemi, add_zero]

/-- Constant `1` has unit `holderNormIcc` for all regularity indices `s` (in particular `s > 0`). -/
theorem holderNormIcc_const_one (s : ℝ) : holderNormIcc s (fun _ ↦ 1) = 1 := by
  rw [holderNormIcc_const, abs_one]

@[simp, grind =] theorem holderNormIcc_neg (s : ℝ) (f : ℝ → ℝ) :
    holderNormIcc s (-f) = holderNormIcc s f := by
  have hneg (j : ℕ) : iteratedDerivWithin j (-f) (Set.Icc 0 1) =
      -iteratedDerivWithin j f (Set.Icc 0 1) := funext fun _ ↦ iteratedDerivWithin_neg f
  simp_rw [holderNormIcc_def, hneg, supNormIcc_neg, holderSeminormIcc_neg]

@[simp, grind =] theorem holderNormIcc_smul (s c : ℝ) (f : ℝ → ℝ) :
    holderNormIcc s (c • f) = |c| * holderNormIcc s f := by
  have hsmul (j : ℕ) : iteratedDerivWithin j (c • f) (Set.Icc 0 1) =
      c • iteratedDerivWithin j f (Set.Icc 0 1) :=
    funext fun _ ↦ iteratedDerivWithin_const_smul_field c f
  simp_rw [holderNormIcc_def, hsmul, supNormIcc_smul, holderSeminormIcc_smul, ← Finset.mul_sum,
    ← mul_add]

/-- Triangle inequality for `Real.holderNormIcc` on $C^s([0, 1])$ functions. -/
theorem holderNormIcc_add_le {s : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (holderIntPart s) f (Set.Icc 0 1))
    (hg : ContDiffOn ℝ (holderIntPart s) g (Set.Icc 0 1))
    (hfH : ∃ H₁ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) x -
        iteratedDerivWithin (holderIntPart s) f (Set.Icc 0 1) y| ≤
        H₁ * |x - y| ^ holderFracPart s)
    (hgH : ∃ H₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (holderIntPart s) g (Set.Icc 0 1) x -
        iteratedDerivWithin (holderIntPart s) g (Set.Icc 0 1) y| ≤
        H₂ * |x - y| ^ holderFracPart s) :
    holderNormIcc s (f + g) ≤ holderNormIcc s f + holderNormIcc s g := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have heq (j : ℕ) (hj : j ≤ holderIntPart s) :
      Set.EqOn (iteratedDerivWithin j (f + g) (Set.Icc 0 1))
        (iteratedDerivWithin j f (Set.Icc 0 1) + iteratedDerivWithin j g (Set.Icc 0 1))
        (Set.Icc 0 1) := fun x hx ↦
    iteratedDerivWithin_add hx hu ((hf.contDiffWithinAt hx).of_le (by exact_mod_cast hj))
      ((hg.contDiffWithinAt hx).of_le (by exact_mod_cast hj))
  rw [holderNormIcc_def, holderNormIcc_def, holderNormIcc_def, add_add_add_comm]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ holderIntPart s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [supNormIcc_congr (heq j hj_le)]
    exact supNormIcc_add_le (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj_le) hu)
      (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj_le) hu)
  · rw [holderSeminormIcc_congr (heq (holderIntPart s) le_rfl)]
    exact holderSeminormIcc_add_le hfH hgH

end IntervalHolderNorms

section Examples

private lemma holderIntPart_half : holderIntPart (1 / 2 : ℝ) = 0 := by
  rw [holderIntPart_def]; exact Nat.sub_eq_zero_of_le (Nat.ceil_le.mpr (by norm_num))

private lemma holderFracPart_half : holderFracPart (1 / 2 : ℝ) = 1 / 2 := by
  rw [holderFracPart_def, holderIntPart_half]; norm_num

private lemma abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)), abs_of_nonneg (sub_nonneg.mpr hxy),
    ← Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * Real.sqrt x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg y)
  rw [Real.mul_self_sqrt hy] at hsq; nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy]

/-- The constant function `1` has unit `holderNormIcc` at regularity `s = 3 / 2`. -/
theorem holderNormIcc_three_div_two_const_one :
    holderNormIcc (3 / 2 : ℝ) (fun _ ↦ 1) = 1 := holderNormIcc_const_one (3 / 2)

/-- Exact $C^{1/2}([0, 1])$ Hölder norm of `Real.sqrt`, a non-constant, non-$C^1$ example. -/
theorem holderNormIcc_sqrt_half : holderNormIcc (1 / 2 : ℝ) Real.sqrt = 2 := by
  have hsup : supNormIcc Real.sqrt = 1 := by
    refine le_antisymm (supNormIcc_le zero_le_one fun x hx ↦
      (abs_of_nonneg (Real.sqrt_nonneg x)).symm ▸ (Real.sqrt_le_sqrt hx.2).trans_eq Real.sqrt_one)
      ?_
    simpa using abs_le_supNormIcc Real.continuous_sqrt.continuousOn
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  have hsemi : holderSeminormIcc (1 / 2 : ℝ) Real.sqrt = 1 := by
    refine le_antisymm (holderSeminormIcc_le zero_le_one fun x hx y hy ↦ by
        rw [one_mul]; exact abs_sqrt_sub_sqrt_le hx.1 hy.1) ?_
    have hbd := bddAbove_holderSeminormIcc_set (α := (1 / 2 : ℝ)) (f := Real.sqrt) (H := 1)
      fun x hx y hy ↦ by rw [one_mul]; exact abs_sqrt_sub_sqrt_le hx.1 hy.1
    simpa using abs_sub_le_holderSeminormIcc_mul_of_bddAbove hbd
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [holderNormIcc_def, holderIntPart_half, holderFracPart_half, Finset.sum_range_one,
    iteratedDerivWithin_zero, hsup, hsemi]; norm_num

end Examples

end Real

namespace Polynomial

section FractionalAlgebraicJackson

private def cosHalf (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

private lemma cosHalf_mem_Icc (θ : ℝ) : cosHalf θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by dsimp [cosHalf]; linarith [Real.neg_one_le_cos θ],
    by dsimp [cosHalf]; linarith [Real.cos_le_one θ]⟩

private lemma contDiff_cosHalf : ContDiff ℝ (⊤ : ℕ∞) cosHalf :=
  (contDiff_const.add Real.contDiff_cos).div_const 2

private lemma periodic_cosHalf : Function.Periodic cosHalf (2 * π) :=
  fun θ ↦ by simp [cosHalf, Real.cos_add_two_pi]

private lemma abs_cosHalf_sub_cosHalf_le (θ₁ θ₂ : ℝ) :
    |cosHalf θ₁ - cosHalf θ₂| ≤ |θ₁ - θ₂| := by
  have hlip : |Real.cos θ₁ - Real.cos θ₂| ≤ 1 * |θ₁ - θ₂| := by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (fun θ _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one θ)
      trivial trivial
  rw [show cosHalf θ₁ - cosHalf θ₂ = (Real.cos θ₁ - Real.cos θ₂) / 2 by dsimp [cosHalf]; ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [abs_nonneg (θ₁ - θ₂)]

private lemma abs_iteratedDeriv_sin_le_one :
    ∀ m (θ : ℝ), |iteratedDeriv m Real.sin θ| ≤ 1 ∧ |iteratedDeriv m Real.cos θ| ≤ 1
  | 0, θ => ⟨Real.abs_sin_le_one θ, Real.abs_cos_le_one θ⟩
  | m + 1, θ => by
    rw [iteratedDeriv_succ', Real.deriv_sin, iteratedDeriv_succ',
      show deriv Real.cos = -Real.sin from _root_.funext fun t ↦ (Real.hasDerivAt_cos t).deriv,
      iteratedDeriv_neg, abs_neg]
    exact ⟨(abs_iteratedDeriv_sin_le_one m θ).2, (abs_iteratedDeriv_sin_le_one m θ).1⟩

private def cosHalfSupBound : ℕ → ℝ
  | 0 => 1 | k + 1 => (2 : ℝ) ^ k * cosHalfSupBound k

private lemma cosHalfSupBound_pos : ∀ k, 0 < cosHalfSupBound k
  | 0 => zero_lt_one | k + 1 => mul_pos (by positivity) (cosHalfSupBound_pos k)

private lemma cosHalfSupBound_mono {i k : ℕ} (h : i ≤ k) :
    cosHalfSupBound i ≤ cosHalfSupBound k := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (le_mul_of_one_le_left (cosHalfSupBound_pos m).le (one_le_pow₀ (by norm_num)))

private lemma deriv_comp_cosHalf_eq {k : ℕ}
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ (k + 1) h (Set.Icc 0 1)) :
    deriv (fun t ↦ h (cosHalf t)) =
      fun t ↦ derivWithin h (Set.Icc 0 1) (cosHalf t) * (-(1 / 2 : ℝ) * Real.sin t) :=
  _root_.funext fun t ↦ ((hh.differentiableOn (by simp) (cosHalf t) (cosHalf_mem_Icc t))
    |>.hasDerivWithinAt.comp_hasDerivAt t ((((hasDerivAt_const t (1 : ℝ)).add
      (Real.hasDerivAt_cos t)).div_const 2).congr_deriv (by ring))
    (Eventually.of_forall cosHalf_mem_Icc)).deriv

private lemma contDiff_comp_cosHalf {k : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc 0 1)) :
    ContDiff ℝ k (fun t ↦ g (cosHalf t)) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_cosHalf.of_le (by simp)).contDiffOn
    fun t _ ↦ cosHalf_mem_Icc t

private lemma abs_iteratedDeriv_comp_cosHalf_le :
    ∀ (k : ℕ) {h : ℝ → ℝ} {M : ℝ}, 0 ≤ M → ContDiffOn ℝ k h (Set.Icc 0 1) →
      (∀ j ≤ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin j h (Set.Icc 0 1) x| ≤ M) →
      ∀ θ : ℝ, |iteratedDeriv k (fun t ↦ h (cosHalf t)) θ| ≤ cosHalfSupBound k * M
  | 0, _, _, _, _, hM, θ => by
    simpa [cosHalfSupBound] using hM 0 le_rfl (cosHalf θ) (cosHalf_mem_Icc θ)
  | k + 1, h, M, hM_nn, hh, hM, θ => by
    have h'cd : ContDiffOn ℝ k (derivWithin h (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hh.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    rw [iteratedDeriv_succ', deriv_comp_cosHalf_eq hh, iteratedDeriv_fun_mul
      (contDiff_comp_cosHalf h'cd).contDiffAt (contDiff_const.mul Real.contDiff_sin).contDiffAt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * (cosHalfSupBound k * M)) fun i hi ↦ ?_)
        |>.trans_eq (by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat, cosHalfSupBound, mul_assoc])
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := abs_iteratedDeriv_comp_cosHalf_le i hM_nn (h'cd.of_le (by exact_mod_cast hik))
      (fun j hj x hx ↦ by simpa only [iteratedDerivWithin_succ'] using hM (j + 1) (by omega) x hx) θ
    have h2 : |iteratedDeriv (k - i) (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ| ≤ 1 := by
      rw [iteratedDeriv_const_mul_field, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith [(abs_iteratedDeriv_sin_le_one (k - i) θ).1]
    rw [abs_mul, abs_mul, Nat.abs_cast]; have hB := (cosHalfSupBound_pos k).le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right (cosHalfSupBound_mono hik) hM_nn)) (Nat.cast_nonneg _))
      (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _))

private lemma abs_sub_le_holder_of_bound_of_deriv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hgA : ∀ θ : ℝ, |g θ| ≤ A) (hgL : ∀ θ : ℝ, |deriv g θ| ≤ L) (θ₁ θ₂ : ℝ) :
    |g θ₁ - g θ₂| ≤ (2 * A + L) * |θ₁ - θ₂| ^ α := by
  rcases le_or_gt |θ₁ - θ₂| 1 with hle1 | hgt1
  · have hlip : |g θ₁ - g θ₂| ≤ L * |θ₁ - θ₂| := by
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun θ _ ↦ (hg θ).hasDerivAt.hasDerivWithinAt)
          (fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hgL θ) trivial trivial
    rcases eq_or_ne θ₁ θ₂ with rfl | hne
    · simpa using mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl α)
    · have hpos : 0 < |θ₁ - θ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hpow : |θ₁ - θ₂| ≤ |θ₁ - θ₂| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα1
      exact hlip.trans ((mul_le_mul_of_nonneg_left hpow hL).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hpos.le α)))
  · have hpow : 1 ≤ |θ₁ - θ₂| ^ α :=
      (Real.one_rpow α).symm.trans_le (Real.rpow_le_rpow zero_le_one hgt1.le hα0.le)
    calc |g θ₁ - g θ₂| ≤ |g θ₁| + |g θ₂| := abs_sub _ _
      _ ≤ 2 * A := by linarith [hgA θ₁, hgA θ₂]
      _ ≤ 2 * A * |θ₁ - θ₂| ^ α := le_mul_of_one_le_right (by positivity) hpow
      _ ≤ (2 * A + L) * |θ₁ - θ₂| ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) α)

private def cosHalfHolderBound : ℕ → ℝ
  | 0 => 1 | k + 1 => (2 : ℝ) ^ k *
      (cosHalfHolderBound k + 5 * cosHalfSupBound k + cosHalfSupBound (k + 1))

private lemma cosHalfHolderBound_pos : ∀ k, 0 < cosHalfHolderBound k
  | 0 => zero_lt_one | k + 1 => mul_pos (by positivity)
      (by have := cosHalfHolderBound_pos k; have := cosHalfSupBound_pos k
          have := cosHalfSupBound_pos (k + 1); positivity)

private lemma negHalfSin_iteratedDeriv_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (m : ℕ) (θ₁ θ₂ : ℝ) :
    |iteratedDeriv m (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ₁| ≤ 1 ∧
      |iteratedDeriv m (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ₁ -
        iteratedDeriv m (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ₂| ≤ 3 * |θ₁ - θ₂| ^ α := by
  have hbd (j : ℕ) (θ : ℝ) : |iteratedDeriv j (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ| ≤ 1 := by
    rw [iteratedDeriv_const_mul_field, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith [(abs_iteratedDeriv_sin_le_one j θ).1]
  have hdiff : Differentiable ℝ (iteratedDeriv m (fun t ↦ -(1 / 2 : ℝ) * Real.sin t)) :=
    (contDiff_const.mul Real.contDiff_sin : ContDiff ℝ (m + 1) _).differentiable_iteratedDeriv' m
  exact ⟨hbd m θ₁, (abs_sub_le_holder_of_bound_of_deriv hα0 hα1 hdiff zero_le_one zero_le_one
    (hbd m) (fun θ ↦ by simpa only [← iteratedDeriv_succ] using hbd (m + 1) θ) θ₁ θ₂).trans_eq
    (by norm_num)⟩

private lemma abs_iteratedDeriv_comp_cosHalf_sub_le :
    ∀ (k : ℕ) {α : ℝ}, 0 < α → α ≤ 1 →
      ∀ {h : ℝ → ℝ} {M : ℝ}, 0 ≤ M → ContDiffOn ℝ k h (Set.Icc 0 1) →
      (∀ j ≤ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin j h (Set.Icc 0 1) x| ≤ M) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k h (Set.Icc 0 1) x - iteratedDerivWithin k h (Set.Icc 0 1) y| ≤
          M * |x - y| ^ α) →
      ∀ θ₁ θ₂ : ℝ, |iteratedDeriv k (fun t ↦ h (cosHalf t)) θ₁ -
          iteratedDeriv k (fun t ↦ h (cosHalf t)) θ₂| ≤ cosHalfHolderBound k * M * |θ₁ - θ₂| ^ α
  | 0, _, hα0, _, h, M, hM_nn, _, _, hH, θ₁, θ₂ => by
    simp only [iteratedDeriv_zero, cosHalfHolderBound, one_mul]
    exact (hH (cosHalf θ₁) (cosHalf_mem_Icc θ₁) (cosHalf θ₂) (cosHalf_mem_Icc θ₂)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_cosHalf_sub_cosHalf_le θ₁ θ₂) hα0.le) hM_nn)
  | k + 1, α, hα0, hα1, h, M, hM_nn, hh, hM, hH, θ₁, θ₂ => by
    have h'cd : ContDiffOn ℝ k (derivWithin h (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hh.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    have hcomp_cd := contDiff_comp_cosHalf h'cd
    have h'M : ∀ j ≤ k, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin j (derivWithin h (Set.Icc 0 1)) (Set.Icc 0 1) x| ≤ M :=
      fun j hj x hx ↦ by simpa only [iteratedDerivWithin_succ'] using hM (j + 1) (by omega) x hx
    have h'H : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k (derivWithin h (Set.Icc 0 1)) (Set.Icc 0 1) x -
          iteratedDerivWithin k (derivWithin h (Set.Icc 0 1)) (Set.Icc 0 1) y| ≤
          M * |x - y| ^ α := fun x hx y hy ↦ by
        simpa only [iteratedDerivWithin_succ'] using hH x hx y hy
    have hleib (θ : ℝ) : iteratedDeriv (k + 1) (fun t ↦ h (cosHalf t)) θ =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (iteratedDeriv i (fun t ↦ derivWithin h (Set.Icc 0 1) (cosHalf t)) θ *
            iteratedDeriv (k - i) (fun t ↦ -(1 / 2 : ℝ) * Real.sin t) θ) := by
      rw [iteratedDeriv_succ', deriv_comp_cosHalf_eq hh, iteratedDeriv_fun_mul hcomp_cd.contDiffAt
        (contDiff_const.mul Real.contDiff_sin).contDiffAt]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hleib θ₁, hleib θ₂, ← Finset.sum_sub_distrib]
    have hHk_pos := cosHalfHolderBound_pos k; have hBk_pos := cosHalfSupBound_pos k
    have hBk1_pos := cosHalfSupBound_pos (k + 1)
    set C_term : ℝ := (cosHalfHolderBound k + 5 * cosHalfSupBound k + cosHalfSupBound (k + 1)) * M
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * (C_term * |θ₁ - θ₂| ^ α))
        fun i hi ↦ ?_).trans_eq (by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat, cosHalfHolderBound]; dsimp only [C_term]; ring)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let u : ℝ → ℝ := iteratedDeriv i (fun t ↦ derivWithin h (Set.Icc 0 1) (cosHalf t))
    let v : ℝ → ℝ := iteratedDeriv (k - i) (fun t ↦ -(1 / 2 : ℝ) * Real.sin t)
    have hu_sup (θ : ℝ) : |u θ| ≤ cosHalfSupBound k * M :=
      (abs_iteratedDeriv_comp_cosHalf_le i hM_nn (h'cd.of_le (by exact_mod_cast hik))
        (fun j hj x hx ↦ h'M j (hj.trans hik) x hx) θ).trans
        (mul_le_mul_of_nonneg_right (cosHalfSupBound_mono hik) hM_nn)
    have hu_holder : |u θ₁ - u θ₂| ≤
        (cosHalfHolderBound k + 2 * cosHalfSupBound k + cosHalfSupBound (k + 1)) * M *
          |θ₁ - θ₂| ^ α := by
      rcases eq_or_lt_of_le hik with rfl | hlt
      · refine (abs_iteratedDeriv_comp_cosHalf_sub_le i hα0 hα1 hM_nn h'cd h'M h'H θ₁ θ₂).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM_nn)
            (Real.rpow_nonneg (abs_nonneg _) α))
      · have hu_deriv (θ : ℝ) : |deriv u θ| ≤ cosHalfSupBound (k + 1) * M := by
          rw [show deriv u θ = iteratedDeriv (i + 1)
              (fun t ↦ derivWithin h (Set.Icc 0 1) (cosHalf t)) θ from
            (iteratedDeriv_succ (n := i) (f := fun t ↦ derivWithin h (Set.Icc 0 1) (cosHalf t)))
              ▸ rfl]
          exact (abs_iteratedDeriv_comp_cosHalf_le (i + 1) hM_nn
            (h'cd.of_le (by exact_mod_cast hlt)) (fun j hj x hx ↦ h'M j (by omega) x hx) θ).trans
            (mul_le_mul_of_nonneg_right (cosHalfSupBound_mono (by omega)) hM_nn)
        have hb := abs_sub_le_holder_of_bound_of_deriv hα0 hα1
          (hcomp_cd.differentiable_iteratedDeriv i (by exact_mod_cast hlt))
          (mul_nonneg hBk_pos.le hM_nn) (mul_nonneg hBk1_pos.le hM_nn) hu_sup hu_deriv θ₁ θ₂
        refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) α))
        have : 0 ≤ cosHalfHolderBound k * M := mul_nonneg hHk_pos.le hM_nn; linarith
    have hv := negHalfSin_iteratedDeriv_bounds hα0 hα1 (k - i) θ₁ θ₂
    rw [← mul_sub, abs_mul, Nat.abs_cast]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc |u θ₁ * v θ₁ - u θ₂ * v θ₂|
        = |(u θ₁ - u θ₂) * v θ₁ + u θ₂ * (v θ₁ - v θ₂)| := by ring_nf
      _ ≤ |u θ₁ - u θ₂| * |v θ₁| + |u θ₂| * |v θ₁ - v θ₂| := by
          simpa only [abs_mul] using abs_add_le ((u θ₁ - u θ₂) * v θ₁) (u θ₂ * (v θ₁ - v θ₂))
      _ ≤ (cosHalfHolderBound k + 2 * cosHalfSupBound k + cosHalfSupBound (k + 1)) * M *
            |θ₁ - θ₂| ^ α * 1 + (cosHalfSupBound k * M) * (3 * |θ₁ - θ₂| ^ α) :=
          add_le_add (mul_le_mul hu_holder hv.1 (abs_nonneg _) (by positivity))
            (mul_le_mul (hu_sup θ₂) hv.2 (abs_nonneg _) (by positivity))
      _ = C_term * |θ₁ - θ₂| ^ α := by dsimp only [C_term]; ring

private lemma iterDiff_liftPeriodic_eq_diff_iteratedDeriv {T : ℝ} (r : ℕ) (h : ℝ) :
    ∀ {g : ℝ → ℝ} (hper : Function.Periodic g T) (hg : ContDiff ℝ r g) (y : ℝ),
      ∃ ξ : ℝ, AddCircle.iterDiff (r + 1) h
        (AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
          (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous))
        (y : AddCircle T) =
        (((-h) ^ r * (iteratedDeriv r g ξ - iteratedDeriv r g (ξ + h)) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    intro g hper hg y; exact ⟨y, by
      rw [AddCircle.iterDiff_succ, AddCircle.iterDiff_zero, AddCircle.iterDiff_zero,
        ← AddCircle.coe_add, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]; simp⟩
  | succ k ih =>
    intro g hper hg y
    set f := AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
      (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous)
    have hg_diff : Differentiable ℝ g := hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    have hg' : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    set f' := AddCircle.liftPeriodic (T := T) (fun s ↦ ((deriv g s : ℝ) : ℂ))
      (hper.deriv.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg'.continuous)
    set φ : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range (k + 2),
      (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * g (u + (i : ℝ) * h)
    have hf_eq (u : ℝ) : AddCircle.iterDiff (k + 1) h f (u : AddCircle T) = (φ u : ℂ) := by
      dsimp only [φ]; rw [AddCircle.iterDiff_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f]; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    have hφ_diff : Differentiable ℝ φ := Differentiable.fun_sum fun _ _ ↦
      (hg_diff.comp (differentiable_id.add (differentiable_const _))).const_mul _
    have hφ_deriv (u : ℝ) :
        ((deriv φ u : ℝ) : ℂ) = AddCircle.iterDiff (k + 1) h f' (u : AddCircle T) := by
      have hhd : HasDerivAt φ (∑ i ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * deriv g (u + (i : ℝ) * h)) u :=
        HasDerivAt.fun_sum fun i _ ↦ (by
          simpa only [mul_one, Function.comp_def, id_eq] using
            (hg_diff (u + (i : ℝ) * h)).hasDerivAt.comp u ((hasDerivAt_id u).add_const _) :
          HasDerivAt (fun x : ℝ ↦ g (x + (i : ℝ) * h)) _ u).const_mul _
      rw [hhd.deriv, Complex.ofReal_sum, AddCircle.iterDiff_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f']; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    rcases eq_or_ne h 0 with rfl | hh_ne
    · exact ⟨y, by rw [AddCircle.iterDiff_zero_step (by omega), neg_zero,
        zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.ofReal_zero]⟩
    · have hmvt : ∃ c : ℝ, φ y - φ (y + h) = (-h) * deriv φ c := by
        rcases lt_or_gt_of_ne hh_ne with hh_neg | hh_pos
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y + h < y)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y < y + h)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
      obtain ⟨c, hc⟩ := hmvt; obtain ⟨ξ, hξ⟩ := ih hper.deriv hg' c
      exact ⟨ξ, by
        rw [AddCircle.iterDiff_succ, ← AddCircle.coe_add, hf_eq y, hf_eq (y + h),
          ← Complex.ofReal_sub, hc, Complex.ofReal_mul, hφ_deriv c, hξ, ← Complex.ofReal_mul,
          ← iteratedDeriv_succ' (n := k), pow_succ']; congr 1; ring⟩

private lemma natDegree_two_mul_X_sub_one : (C (2 : ℝ) * X - 1).natDegree = 1 := by
  rw [show C (2 : ℝ) * X - 1 = C (2 : ℝ) * X + C (-1 : ℝ) by simp [sub_eq_add_neg],
    natDegree_add_C, natDegree_C_mul_X _ two_ne_zero]

/-- **Fractional Algebraic Jackson Theorem on `[0, 1]`** ($C^{r,\alpha}$ form): for every
`r : ℕ` and `α ∈ (0, 1]`, there exists `C > 0` such that every `f ∈ C^r([0, 1])` with
`|f^{(j)}| ≤ M` (`j ≤ r`) and `[f^{(r)}]_{α,[0,1]} ≤ M`, and every `n ≥ 1`, admit a real
polynomial `p` of degree `≤ n` satisfying `|f x - p.eval x| ≤ C * M * n ^ (-(r + α))` on `[0, 1]`.
-/
theorem exists_poly_abs_sub_eval_le_of_contDiffOn_holder
    (r : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (M : ℝ), 0 ≤ M → ContDiffOn ℝ r f (Set.Icc 0 1) →
      (∀ j ≤ r, ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin j f (Set.Icc 0 1) x| ≤ M) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin r f (Set.Icc 0 1) x -
          iteratedDerivWithin r f (Set.Icc 0 1) y| ≤ M * |x - y| ^ α) →
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : ℝ[X], p.natDegree ≤ n ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - p.eval x| ≤ C * M * (n : ℝ) ^ (-((r : ℝ) + α)) := by
  have h2pi : Fact (0 < 2 * π) := ⟨by positivity⟩
  obtain ⟨C₀, hC₀_pos, hJ⟩ := AddCircle.bestTrigError_le_smoothModulus (T := 2 * π)
    (r := r + 1) (by omega)
  have hH_pos := cosHalfHolderBound_pos r
  refine ⟨C₀ * cosHalfHolderBound r * (2 * π) ^ ((r : ℝ) + α), by positivity,
    fun f M hM_nn hf hM hH n hn ↦ ?_⟩
  let F : ℝ → ℝ := fun θ ↦ f (cosHalf θ); let Fc : ℝ → ℂ := fun θ ↦ (F θ : ℂ)
  have hF_per : Function.Periodic F (2 * π) := fun θ ↦ by dsimp [F]; rw [periodic_cosHalf θ]
  have hFc_per : Function.Periodic Fc (2 * π) := fun θ ↦ by dsimp [Fc]; rw [hF_per θ]
  have hF_cd : ContDiff ℝ r F := contDiff_comp_cosHalf hf
  have hFc_cd : ContDiff ℝ r Fc := Complex.ofRealCLM.contDiff.comp hF_cd
  set FL := AddCircle.liftPeriodic (T := 2 * π) Fc hFc_per hFc_cd.continuous
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq (T := 2 * π) n FL
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmod : AddCircle.smoothModulus (r + 1) FL (2 * π / (n : ℝ)) ≤
      cosHalfHolderBound r * M * (2 * π / (n : ℝ)) ^ ((r : ℝ) + α) := by
    refine AddCircle.smoothModulus_le (r + 1) FL (2 * π / (n : ℝ)) fun h x hh ↦ ?_
    rw [max_eq_right (by positivity)] at hh
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨ξ, hξ⟩ := iterDiff_liftPeriodic_eq_diff_iteratedDeriv r h hF_per hF_cd y
    change ‖AddCircle.iterDiff (r + 1) h FL (y : AddCircle (2 * π))‖ ≤ _
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
    have hdiff := abs_iteratedDeriv_comp_cosHalf_sub_le r hα0 hα1 hM_nn hf hM hH ξ (ξ + h)
    rw [show |ξ - (ξ + h)| = |h| by rw [sub_add_cancel_left, abs_neg]] at hdiff
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg h) hh r)
      (hdiff.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg h) hh hα0.le) (by positivity)))
      (abs_nonneg _) (pow_nonneg (by positivity) r)).trans_eq ?_
    rw [← Real.rpow_natCast (2 * π / (n : ℝ)) r,
      Real.rpow_add_of_nonneg (by positivity) (Nat.cast_nonneg r) hα0.le]; ring
  set E : ℝ := C₀ * cosHalfHolderBound r * (2 * π) ^ ((r : ℝ) + α) * M * (n : ℝ) ^ (-((r : ℝ) + α))
  have hQ_pt (θ : ℝ) : ‖Fc θ - Q (θ : AddCircle (2 * π))‖ ≤ E :=
    ((show ‖Fc θ - Q (θ : AddCircle (2 * π))‖ ≤ ‖FL - Q‖ by
      simpa only [sub_apply, FL, AddCircle.liftPeriodic_coe] using
        (FL - Q).norm_coe_le_norm (θ : AddCircle (2 * π))).trans hQ_err.le).trans
      ((hJ n hn FL).trans ((mul_le_mul_of_nonneg_left hmod hC₀_pos.le).trans_eq (by
        dsimp only [E]; rw [Real.div_rpow (by positivity) hn_pos.le, Real.rpow_neg hn_pos.le,
          div_eq_mul_inv]; ring)))
  set b := AddCircle.trigPolyBasis (T := 2 * π) n; set c := b.repr ⟨Q, hQ_mem⟩
  let q : ℝ[X] :=
      ∑ m : Finset.Icc (-(n : ℤ)) n, C (c m).re * (Chebyshev.T ℝ m.val).comp (C 2 * X - 1)
  have hq_natDeg : q.natDegree ≤ n :=
    (natDegree_sum_le _ _).trans <| Finset.sup_le fun m _ ↦ (natDegree_C_mul_le _ _).trans <| by
      rw [natDegree_comp, natDegree_two_mul_X_sub_one, mul_one, Chebyshev.natDegree_T]
      have hm := Finset.mem_Icc.mp m.property; omega
  have hq_eval (θ : ℝ) : q.eval (cosHalf θ) =
      ((Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re := by
    have hQ_sum (t : ℝ) : Q (t : AddCircle (2 * π)) =
        ∑ m : Finset.Icc (-(n : ℤ)) n, c m * AddCircle.fourier (T :=
            2 * π) m.val (t : AddCircle (2 * π)) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
        FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
        AddCircle.coe_trigPolyBasis] using (congr_arg (fun g : AddCircle.trigPolySubspace (2 * π) n
          ↦ (g : C(AddCircle (2 * π), ℂ)) (t : AddCircle (2 * π))) (b.sum_repr ⟨Q, hQ_mem⟩)).symm
    have hsum_even : ((Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re =
        ∑ m : Finset.Icc (-(n : ℤ)) n, (c m).re * Real.cos ((m.val : ℝ) * θ) := by
      rw [hQ_sum θ, hQ_sum (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hf_exp (t : ℝ) : AddCircle.fourier (T := 2 * π) m.val (t : AddCircle (2 * π)) =
          Complex.exp (((m.val : ℝ) * t : ℝ) * Complex.I) := by
        rw [AddCircle.fourier_coe_apply]; congr 1; push_cast
        field_simp [show (2 * (π : ℂ)) ≠ 0 by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)]
      rw [← mul_add, mul_div_assoc, hf_exp θ, hf_exp (-θ),
        show (Complex.exp (((m.val : ℝ) * θ : ℝ) * Complex.I) +
            Complex.exp (((m.val : ℝ) * -θ : ℝ) * Complex.I)) / 2 =
          (Real.cos ((m.val : ℝ) * θ) : ℂ) by
          rw [Complex.ofReal_cos, Complex.cos,
            show (((m.val : ℝ) * -θ : ℝ) : ℂ) * Complex.I =
                -(((m.val : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hsum_even, show q.eval (cosHalf θ) = ∑ m : Finset.Icc (-(n : ℤ)) n,
        (c m).re * ((Chebyshev.T ℝ m.val).comp (C 2 * X - 1)).eval (cosHalf θ) by
      simpa only [coe_evalRingHom, eval_mul, eval_C] using
        map_sum (evalRingHom (cosHalf θ)) (fun m : Finset.Icc (-(n : ℤ)) n ↦
          C (c m).re * (Chebyshev.T ℝ m.val).comp (C 2 * X - 1)) Finset.univ]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have harg : (C (2 : ℝ) * X - 1).eval (cosHalf θ) = Real.cos θ := by simp [cosHalf]; ring
      rw [eval_comp, harg, Chebyshev.T_real_cos]
  refine ⟨q, hq_natDeg, fun x hx ↦ ?_⟩
  let θ : ℝ := Real.arccos (2 * x - 1)
  have hcos : cosHalf θ = x := by
    dsimp [cosHalf, θ]; rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]; ring
  rw [← hcos, hq_eval θ, show f (cosHalf θ) - ((Q (θ : AddCircle (2 * π)) +
      Q ((-θ : ℝ) : AddCircle (2 * π))) / 2).re =
    (((Fc θ - Q (θ : AddCircle (2 * π))) +
      (Fc (-θ) - Q ((-θ : ℝ) : AddCircle (2 * π)))) / 2).re by
      rw [show Fc (-θ) = Fc θ by simp [Fc, F, cosHalf, Real.cos_neg]]; simp [Fc, F]; ring]
  refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Fc θ - Q (θ : AddCircle (2 * π)))
    (Fc (-θ) - Q ((-θ : ℝ) : AddCircle (2 * π))), hQ_pt θ, hQ_pt (-θ)]

/-- **Fractional Algebraic Jackson Theorem on `[0, 1]`** ($C^s([0, 1])$ norm form): for every
`s > 0`, there exists `C > 0` such that every `f ∈ C^s([0, 1])` (meaning
`ContDiffOn ℝ (holderIntPart s)` with finite `holderFracPart s`-Hölder seminorm on the highest
derivative) and every `n ≥ 1` admit a real polynomial `p` of degree `≤ n` satisfying
`|f x - p.eval x| ≤ C * Real.holderNormIcc s f * (n : ℝ) ^ (-s)` for all `x ∈ [0, 1]`. -/
theorem exists_poly_abs_sub_eval_le_of_holderNormIcc {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), ContDiffOn ℝ (Real.holderIntPart s) f (Set.Icc 0 1) →
      (∃ H ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc 0 1) x -
          iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc 0 1) y| ≤
          H * |x - y| ^ Real.holderFracPart s) →
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : ℝ[X], p.natDegree ≤ n ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |f x - p.eval x| ≤ C * Real.holderNormIcc s f * (n : ℝ) ^ (-s) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_abs_sub_eval_le_of_contDiffOn_holder
    (Real.holderIntPart s) (Real.holderFracPart_pos hs) (Real.holderFracPart_le_one hs)
  refine ⟨C, hC_pos, fun f hf ⟨H, _, hH⟩ n hn ↦ ?_⟩
  simpa only [Real.holderIntPart_add_holderFracPart s] using
    hC f (Real.holderNormIcc s f) (Real.holderNormIcc_nonneg s f) hf
      (fun j hj x hx ↦ Real.abs_iteratedDerivWithin_le_holderNormIcc hf hj hx)
      (fun x hx y hy ↦ Real.abs_sub_iteratedDerivWithin_le_holderNormIcc_mul ⟨H, hH⟩ hx hy) n hn

/-- **Fractional $C^s([0, 1])$ Legendre $L^2$-Projection Rate**: for every `s > 0`, there exists
`C > 0` such that every `f ∈ C^s([0, 1])` and `n ≥ 1` satisfy
`Real.sqrt (∫ x in 0..1, (f x - legendreProj (n + 1) f x) ^ 2) ≤ C * holderNormIcc s f * n ^ (-s)`.
-/
theorem sqrt_integral_sub_legendreProj_sq_le_of_holderNormIcc {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : ℝ → ℝ), ContDiffOn ℝ (Real.holderIntPart s) f (Set.Icc 0 1) →
      (∃ H ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc 0 1) x -
          iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc 0 1) y| ≤
          H * |x - y| ^ Real.holderFracPart s) →
      ∀ n : ℕ, 1 ≤ n →
        Real.sqrt (∫ x in (0 : ℝ)..1, (f x - legendreProj (n + 1) f x) ^ 2) ≤
          C * Real.holderNormIcc s f * (n : ℝ) ^ (-s) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_abs_sub_eval_le_of_holderNormIcc hs
  refine ⟨C, hC_pos, fun f hf hH n hn ↦ ?_⟩
  obtain ⟨p, hp_deg, hp⟩ := hC f hf hH n hn
  set R : ℝ := C * Real.holderNormIcc s f * (n : ℝ) ^ (-s)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := hf.continuousOn
  have hp_deg_lt : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    by_cases hp0 : p = 0 <;> [simp [hp0]; (rw [degree_eq_natDegree hp0, Nat.cast_lt]; omega)]
  have hbest := integral_sub_legendreProj_sq_le_of_degree_lt (n := n + 1) (p := p)
    (hf_cont.intervalIntegrable_of_Icc zero_le_one)
    ((hf_cont.pow 2).intervalIntegrable_of_Icc zero_le_one) hp_deg_lt
  have hle : ∫ x in (0 : ℝ)..1, (f x - p.eval x) ^ 2 ≤ R ^ 2 :=
    (intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (u := fun x ↦ (f x - p.eval x) ^ 2)
        fun x hx ↦ ((hf_cont x hx).sub p.continuous.continuousWithinAt).pow 2)
      intervalIntegrable_const fun x hx ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt (hbest.trans hle)).trans_eq
    (Real.sqrt_sq ((abs_nonneg _).trans (hp 0 ⟨le_rfl, zero_le_one⟩)))

/-- Non-constant $C^{1/2}([0, 1])$ algebraic Jackson witness for `Real.sqrt`. -/
theorem exists_poly_abs_sub_eval_le_sqrt :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |Real.sqrt x - p.eval x| ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_poly_abs_sub_eval_le_of_holderNormIcc (by norm_num : (0 : ℝ) < 1 / 2)
  have hcd : ContDiffOn ℝ (Real.holderIntPart (1 / 2 : ℝ)) Real.sqrt (Set.Icc 0 1) := by
    rw [Real.holderIntPart_half, Nat.cast_zero, contDiffOn_zero]
    exact Real.continuous_sqrt.continuousOn
  have hH : ∃ H ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (Real.holderIntPart (1 / 2 : ℝ)) Real.sqrt (Set.Icc 0 1) x -
        iteratedDerivWithin (Real.holderIntPart (1 / 2 : ℝ)) Real.sqrt (Set.Icc 0 1) y| ≤
        H * |x - y| ^ Real.holderFracPart (1 / 2 : ℝ) :=
    ⟨1, zero_le_one, fun x hx y hy ↦ by
      rw [Real.holderIntPart_half, Real.holderFracPart_half, iteratedDerivWithin_zero, one_mul]
      exact Real.abs_sqrt_sub_sqrt_le hx.1 hy.1⟩
  refine ⟨C * Real.holderNormIcc (1 / 2 : ℝ) Real.sqrt,
    mul_pos hC_pos (by rw [Real.holderNormIcc_sqrt_half]; norm_num), fun n hn ↦ ?_⟩
  simpa only [mul_assoc] using hC Real.sqrt hcd hH n hn
end FractionalAlgebraicJackson

end Polynomial
