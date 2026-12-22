module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator

/-!
# Convex-Combination Piecewise-Linear Envelopes and MILP Relaxations

Reusable optimization infrastructure for cellwise affine interpolation, exact uniform
underestimator/overestimator cell approximation errors, and mixed-integer linear programming (MILP)
convex-combination (SOS2) envelope relaxations of continuous scalar nonlinearities over finite
interval subdivisions `IntervalSubdivision a b`.

## Main declarations

- **Cell interpolants & approximation errors**: `Optimization.cellInterpolant`,
  `Optimization.underestimatorErr`, `Optimization.overestimatorErr`, with `_def`/`_iff`/`_self`/
  `_const`/`_congr`/`_nonneg`/`_le_iff` APIs, `Optimization.cellInterpolant_mem_Icc_min_max`,
  `Optimization.exists_mem_Icc_eq_underestimatorErr`,
  `Optimization.exists_mem_Icc_eq_overestimatorErr`,
  and oscillation bounds (`Optimization.underestimatorErr_le_of_oscillation`,
  `Optimization.overestimatorErr_le_of_oscillation`).
- **Convex-combination MILP & localization**: `Optimization.SatisfiesPwlEnvelopeMILP`
  (`_def`, `_iff`, `_adjacency_iff`, `_iff_threeCase`),
  `Optimization.existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP`,
  `Optimization.abs_sub_le_of_satisfiesPwlEnvelopeMILP`,
  `Optimization.exists_satisfiesPwlEnvelopeMILP_exact`.
- **MINLP-to-MILP relaxation soundness & attainment**: `Optimization.pwlLinearObj`,
  `Optimization.IsMinlpFeasible`, `Optimization.IsMilpPwlRelaxFeasible`,
  `Optimization.IsOptimalMilpPwlRelax`, `Optimization.minlpObjSet`, `Optimization.milpPwlObjSet`,
  `Optimization.exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible`,
  `Optimization.milpPwlRelax_obj_le_minlp_obj`, `Optimization.sInf_milpPwlObjSet_le_minlp_obj`,
  `Optimization.sInf_milpPwlObjSet_le_sInf_minlpObjSet`,
  `Optimization.abs_pwlLinearObj_sub_le_of_isMilpPwlRelaxFeasible`,
  `Optimization.isCompact_satisfiesPwlEnvelopeMILP_set`,
  `Optimization.isCompact_milpPwlEnvelope_prodSet`,
  `Optimization.exists_isOptimalMilpPwlRelax_of_feasible`,
  `Optimization.exists_isOptimalMilpPwlRelax`.
- **Non-vacuity and sharpness witnesses**: `Optimization.pwlEnvelopeMILP_quad_twoCell_witness`,
  `Optimization.exists_pwlMILP_failure_without_nonneg`,
  `Optimization.minlpToMilpPwlRelax_quad_witness`.

## References

* Viktoriya Nikitina, Sergejs Rogovs, Matthias Gerdts, *Piecewise linear value function
  approximations in nonlinear dynamic scheduling problems with VTOLs*, arXiv:2303.03351 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Cell affine interpolants -/

section CellInterpolant

/-- Affine interpolant of `g : ℝ → ℝ` across `[a, b]` evaluated at `t`, defined as
`AffineMap.lineMap (g a) (g b) ((t - a) / (b - a))`. When `a = b`, division by zero totalizes
`(t - a) / 0 = 0` so `cellInterpolant g a a t = g a`. -/
noncomputable def cellInterpolant (g : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  AffineMap.lineMap (g a) (g b) ((t - a) / (b - a))

/-- Definitional unfolding lemma for `cellInterpolant`. -/
theorem cellInterpolant_def (g : ℝ → ℝ) (a b t : ℝ) :
    cellInterpolant g a b t = AffineMap.lineMap (g a) (g b) ((t - a) / (b - a)) := rfl

/-- Convex-combination expansion of `cellInterpolant g a b t`. -/
theorem cellInterpolant_eq_convex (g : ℝ → ℝ) (a b t : ℝ) :
    cellInterpolant g a b t = (1 - (t - a) / (b - a)) * g a + ((t - a) / (b - a)) * g b :=
  AffineMap.lineMap_apply_ring (g a) (g b) ((t - a) / (b - a))

/-- Evaluating `cellInterpolant g a b` at the left endpoint `a` returns `g a`. -/
@[simp, grind =]
theorem cellInterpolant_left (g : ℝ → ℝ) (a b : ℝ) : cellInterpolant g a b a = g a := by
  rw [cellInterpolant_def, sub_self, zero_div, AffineMap.lineMap_apply_zero]

/-- Evaluating `cellInterpolant g a b` at the right endpoint `b` returns `g b` when `a ≠ b`. -/
theorem cellInterpolant_right_of_ne (g : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    cellInterpolant g a b b = g b := by
  rw [cellInterpolant_def, div_self (sub_ne_zero.mpr hab.symm), AffineMap.lineMap_apply_one]

/-- Evaluating `cellInterpolant g a b` at the right endpoint `b` returns `g b` when `a < b`. -/
@[simp, grind =]
theorem cellInterpolant_right (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    cellInterpolant g a b b = g b := cellInterpolant_right_of_ne g hab.ne

/-- On a degenerate interval `[a, a]`, `cellInterpolant g a a` is constantly `g a`. -/
@[simp, grind =]
theorem cellInterpolant_self (g : ℝ → ℝ) (a t : ℝ) : cellInterpolant g a a t = g a := by
  rw [cellInterpolant_def, sub_self, div_zero, AffineMap.lineMap_apply_zero]

/-- `cellInterpolant` preserves constant functions identically. -/
@[simp]
theorem cellInterpolant_const (c a b t : ℝ) : cellInterpolant (fun _ ↦ c) a b t = c := by
  rw [cellInterpolant_def, AffineMap.lineMap_same_apply]

/-- Congruence of `cellInterpolant` in endpoint function values `g a` and `g b`. -/
theorem cellInterpolant_congr {g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (ha : g₁ a = g₂ a) (hb : g₁ b = g₂ b) (t : ℝ) :
    cellInterpolant g₁ a b t = cellInterpolant g₂ a b t := by
  simp only [cellInterpolant_def, ha, hb]

/-- Convex-combination formula along `AffineMap.lineMap a b θ` when `a < b`. -/
theorem cellInterpolant_lineMap (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) (θ : ℝ) :
    cellInterpolant g a b (AffineMap.lineMap a b θ) = (1 - θ) * g a + θ * g b := by
  rw [cellInterpolant_eq_convex, AffineMap.lineMap_apply_ring', add_sub_cancel_right,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]

/-- Convex-combination formula at `(1 - θ) * a + θ * b` when `a < b`. -/
theorem cellInterpolant_convexCombo (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) (θ : ℝ) :
    cellInterpolant g a b ((1 - θ) * a + θ * b) = (1 - θ) * g a + θ * g b := by
  simpa only [AffineMap.lineMap_apply_ring] using cellInterpolant_lineMap g hab θ

/-- General affine-combination formula: whenever `lam₀ + lam₁ = 1` and `t = lam₀ * a + lam₁ * b`,
`cellInterpolant g a b t = lam₀ * g a + lam₁ * g b` (including when `a = b`). -/
theorem cellInterpolant_of_affineCombo (g : ℝ → ℝ) {a b lam₀ lam₁ t : ℝ}
    (hsum : lam₀ + lam₁ = 1) (ht : t = lam₀ * a + lam₁ * b) :
    cellInterpolant g a b t = lam₀ * g a + lam₁ * g b := by
  rcases eq_or_ne a b with rfl | hab
  · have hta : t = a := by rw [ht, ← add_mul, hsum, one_mul]
    rw [hta, cellInterpolant_self]
    calc g a = (lam₀ + lam₁) * g a := by rw [hsum, one_mul]
      _ = lam₀ * g a + lam₁ * g a := by ring
  · have hratio : (t - a) / (b - a) = lam₁ := by
      have hnum : t - a = lam₁ * (b - a) := by
        calc t - a = (lam₀ * a + lam₁ * b) - (lam₀ + lam₁) * a := by rw [ht, hsum, one_mul]
          _ = lam₁ * (b - a) := by ring
      rw [hnum, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.symm)]
    rw [cellInterpolant_eq_convex, hratio, show lam₀ = 1 - lam₁ by linarith]

/-- `cellInterpolant g a b` is globally continuous on `ℝ`. -/
theorem continuous_cellInterpolant (g : ℝ → ℝ) (a b : ℝ) : Continuous (cellInterpolant g a b) := by
  have hfun : cellInterpolant g a b =
      fun t ↦ (1 - (t - a) / (b - a)) * g a + ((t - a) / (b - a)) * g b :=
    funext (cellInterpolant_eq_convex g a b)
  rw [hfun]; fun_prop

/-- For any `t ∈ Set.Icc a b`, `cellInterpolant g a b t` lies in
`[min (g a) (g b), max (g a) (g b)]`. -/
theorem cellInterpolant_mem_Icc_min_max (g : ℝ → ℝ) {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    cellInterpolant g a b t ∈ Set.Icc (min (g a) (g b)) (max (g a) (g b)) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hab
  · rw [le_antisymm ht.2 ht.1, cellInterpolant_self]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  · set θ := (t - a) / (b - a)
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right ht.2 a))
    rw [cellInterpolant_eq_convex]
    exact ⟨by nlinarith [min_le_left (g a) (g b), min_le_right (g a) (g b)],
      by nlinarith [le_max_left (g a) (g b), le_max_right (g a) (g b)]⟩

/-- Bridge to `IntervalSubdivision.piecewiseLinear`: on any closed cell `[P.pts k.castSucc,
P.pts k.succ]`, `P.piecewiseLinear g t` agrees with `cellInterpolant`. -/
theorem piecewiseLinear_eq_cellInterpolant {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ)
    (k : Fin P.n) {t : ℝ} (ht : t ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) :
    P.piecewiseLinear g t = cellInterpolant g (P.pts k.castSucc) (P.pts k.succ) t :=
  P.piecewiseLinear_eq_lineMap g k ht

end CellInterpolant

/-! ### Cell underestimator and overestimator approximation errors -/

section EnvelopeErrors

/-- Uniform cell underestimator error `sup_{t ∈ [a, b]} (g t - cellInterpolant g a b t)`. -/
noncomputable def underestimatorErr (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ g t - cellInterpolant g a b t) '' Set.Icc a b)

/-- Uniform cell overestimator error `sup_{t ∈ [a, b]} (cellInterpolant g a b t - g t)`. -/
noncomputable def overestimatorErr (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ cellInterpolant g a b t - g t) '' Set.Icc a b)

/-- Definitional unfolding lemma for `underestimatorErr`. -/
theorem underestimatorErr_def (g : ℝ → ℝ) (a b : ℝ) :
    underestimatorErr g a b = sSup ((fun t ↦ g t - cellInterpolant g a b t) '' Set.Icc a b) := rfl

/-- Definitional unfolding lemma for `overestimatorErr`. -/
theorem overestimatorErr_def (g : ℝ → ℝ) (a b : ℝ) :
    overestimatorErr g a b = sSup ((fun t ↦ cellInterpolant g a b t - g t) '' Set.Icc a b) := rfl

/-- On a degenerate interval `[a, a]`, `underestimatorErr g a a` vanishes. -/
@[simp, grind =]
theorem underestimatorErr_self (g : ℝ → ℝ) (a : ℝ) : underestimatorErr g a a = 0 := by
  simp [underestimatorErr_def]

/-- On a degenerate interval `[a, a]`, `overestimatorErr g a a` vanishes. -/
@[simp, grind =]
theorem overestimatorErr_self (g : ℝ → ℝ) (a : ℝ) : overestimatorErr g a a = 0 := by
  simp [overestimatorErr_def]

private lemma sSup_const_zero_image {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ t, f t = 0) :
    sSup (f '' Set.Icc a b) = 0 := by
  rcases le_or_gt a b with hab | hba
  · have himg : f '' Set.Icc a b = {0} := by
      ext y; simp only [hf, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨a, ⟨le_rfl, hab⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  · rw [Set.Icc_eq_empty_of_lt hba, Set.image_empty, Real.sSup_empty]

/-- Constant functions incur zero underestimator error on any interval `[a, b]`. -/
@[simp]
theorem underestimatorErr_const (c a b : ℝ) : underestimatorErr (fun _ ↦ c) a b = 0 :=
  sSup_const_zero_image fun t ↦ by rw [cellInterpolant_const, sub_self]

/-- Constant functions incur zero overestimator error on any interval `[a, b]`. -/
@[simp]
theorem overestimatorErr_const (c a b : ℝ) : overestimatorErr (fun _ ↦ c) a b = 0 :=
  sSup_const_zero_image fun t ↦ by rw [cellInterpolant_const, sub_self]

private lemma sSup_err_congr {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc a b))
    (s : ℝ) : sSup ((fun t ↦ s * (g₁ t - cellInterpolant g₁ a b t)) '' Set.Icc a b) =
      sSup ((fun t ↦ s * (g₂ t - cellInterpolant g₂ a b t)) '' Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · congr 1; exact Set.image_congr fun t ht ↦ by
      rw [h ht, cellInterpolant_congr (h ⟨le_rfl, hab⟩) (h ⟨hab, le_rfl⟩) t]
  · simp [Set.Icc_eq_empty_of_lt hba]

/-- Congruence of `underestimatorErr` under functions agreeing on `Set.Icc a b`. -/
theorem underestimatorErr_congr {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc a b)) :
    underestimatorErr g₁ a b = underestimatorErr g₂ a b := by
  simpa only [underestimatorErr_def, one_mul] using sSup_err_congr h 1

/-- Congruence of `overestimatorErr` under functions agreeing on `Set.Icc a b`. -/
theorem overestimatorErr_congr {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc a b)) :
    overestimatorErr g₁ a b = overestimatorErr g₂ a b := by
  simpa only [overestimatorErr_def, neg_one_mul, neg_sub] using sSup_err_congr h (-1)

private lemma bddAbove_sub_cellInterpolant {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    BddAbove ((fun t ↦ g t - cellInterpolant g a b t) '' Set.Icc a b) :=
  isCompact_Icc.bddAbove_image (hg.sub (continuous_cellInterpolant g a b).continuousOn)

private lemma bddAbove_cellInterpolant_sub {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    BddAbove ((fun t ↦ cellInterpolant g a b t - g t) '' Set.Icc a b) :=
  isCompact_Icc.bddAbove_image ((continuous_cellInterpolant g a b).continuousOn.sub hg)

/-- For `a ≤ b` and continuous `g` on `[a, b]`, `underestimatorErr g a b` is nonnegative. -/
theorem underestimatorErr_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) : 0 ≤ underestimatorErr g a b :=
  le_csSup (bddAbove_sub_cellInterpolant hg)
    ⟨a, ⟨le_rfl, hab⟩, by dsimp only; rw [cellInterpolant_left, sub_self]⟩

/-- For `a ≤ b` and continuous `g` on `[a, b]`, `overestimatorErr g a b` is nonnegative. -/
theorem overestimatorErr_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) : 0 ≤ overestimatorErr g a b :=
  le_csSup (bddAbove_cellInterpolant_sub hg)
    ⟨a, ⟨le_rfl, hab⟩, by dsimp only; rw [cellInterpolant_left, sub_self]⟩

/-- Pointwise underestimator bound: `g t - cellInterpolant g a b t ≤ underestimatorErr g a b` for
every `t ∈ Set.Icc a b` when `g` is continuous on `[a, b]`. -/
theorem sub_cellInterpolant_le_underestimatorErr {g : ℝ → ℝ} {a b t : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    g t - cellInterpolant g a b t ≤ underestimatorErr g a b :=
  le_csSup (bddAbove_sub_cellInterpolant hg) (Set.mem_image_of_mem _ ht)

/-- Pointwise overestimator bound: `cellInterpolant g a b t - g t ≤ overestimatorErr g a b` for
every `t ∈ Set.Icc a b` when `g` is continuous on `[a, b]`. -/
theorem cellInterpolant_sub_le_overestimatorErr {g : ℝ → ℝ} {a b t : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    cellInterpolant g a b t - g t ≤ overestimatorErr g a b :=
  le_csSup (bddAbove_cellInterpolant_sub hg) (Set.mem_image_of_mem _ ht)

/-- Characterization of `underestimatorErr g a b ≤ c` for `a ≤ b` and `g` continuous on `[a, b]`.
-/
theorem underestimatorErr_le_iff {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    underestimatorErr g a b ≤ c ↔ ∀ t ∈ Set.Icc a b, g t - cellInterpolant g a b t ≤ c :=
  ⟨fun h t ht ↦ (sub_cellInterpolant_le_underestimatorErr hg ht).trans h, fun h ↦
    csSup_le ⟨g a - cellInterpolant g a b a, a, ⟨le_rfl, hab⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

/-- Characterization of `overestimatorErr g a b ≤ c` for `a ≤ b` and `g` continuous on `[a, b]`.
-/
theorem overestimatorErr_le_iff {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    overestimatorErr g a b ≤ c ↔ ∀ t ∈ Set.Icc a b, cellInterpolant g a b t - g t ≤ c :=
  ⟨fun h t ht ↦ (cellInterpolant_sub_le_overestimatorErr hg ht).trans h, fun h ↦
    csSup_le ⟨cellInterpolant g a b a - g a, a, ⟨le_rfl, hab⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

/-- Compactness attainment: when `a ≤ b` and `g` is continuous on `[a, b]`, `underestimatorErr`
is attained at some `t ∈ Set.Icc a b`. -/
theorem exists_mem_Icc_eq_underestimatorErr {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ t ∈ Set.Icc a b, g t - cellInterpolant g a b t = underestimatorErr g a b := by
  obtain ⟨t, ht, hsup, _⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge ⟨a, le_rfl, hab⟩
    (hg.sub (continuous_cellInterpolant g a b).continuousOn)
  exact ⟨t, ht, hsup.symm⟩

/-- Compactness attainment: when `a ≤ b` and `g` is continuous on `[a, b]`, `overestimatorErr`
is attained at some `t ∈ Set.Icc a b`. -/
theorem exists_mem_Icc_eq_overestimatorErr {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ t ∈ Set.Icc a b, cellInterpolant g a b t - g t = overestimatorErr g a b := by
  obtain ⟨t, ht, hsup, _⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge ⟨a, le_rfl, hab⟩
    ((continuous_cellInterpolant g a b).continuousOn.sub hg)
  exact ⟨t, ht, hsup.symm⟩

/-- Pointwise oscillation bound on `[a, b]`: if `|g s - g u| ≤ δ` for all `s, u ∈ Set.Icc a b`,
then `|g t - cellInterpolant g a b t| ≤ δ` for every `t ∈ Set.Icc a b`. -/
theorem abs_sub_cellInterpolant_le_of_oscillation {g : ℝ → ℝ} {a b δ t : ℝ}
    (hosc : ∀ s ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, |g s - g u| ≤ δ) (ht : t ∈ Set.Icc a b) :
    |g t - cellInterpolant g a b t| ≤ δ := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hb : b ∈ Set.Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hab
  · rw [le_antisymm ht.2 ht.1, cellInterpolant_self, sub_self, abs_zero]
    simpa only [sub_self, abs_zero] using hosc a ha a ha
  · set θ := (t - a) / (b - a)
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right ht.2 a))
    have hdiff : g t - cellInterpolant g a b t = (1 - θ) * (g t - g a) + θ * (g t - g b) := by
      rw [cellInterpolant_eq_convex]; ring
    rw [hdiff]
    calc |(1 - θ) * (g t - g a) + θ * (g t - g b)|
        ≤ (1 - θ) * |g t - g a| + θ * |g t - g b| := (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0])
      _ ≤ (1 - θ) * δ + θ * δ := by nlinarith [hosc t ht a ha, hosc t ht b hb]
      _ = δ := by ring

/-- Oscillation bound on `underestimatorErr`: if `0 ≤ δ` and `|g s - g u| ≤ δ` for all
`s, u ∈ Set.Icc a b`, then `underestimatorErr g a b ≤ δ`. -/
theorem underestimatorErr_le_of_oscillation {g : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ s ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, |g s - g u| ≤ δ) :
    underestimatorErr g a b ≤ δ := by
  rw [underestimatorErr_def]; rcases le_or_gt a b with hab | hba
  · exact csSup_le ⟨g a - cellInterpolant g a b a, a, ⟨le_rfl, hab⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩
          exact (le_abs_self _).trans (abs_sub_cellInterpolant_le_of_oscillation hosc ht))
  · rw [Set.Icc_eq_empty_of_lt hba, Set.image_empty, Real.sSup_empty]; exact hδ

/-- Oscillation bound on `overestimatorErr`: if `0 ≤ δ` and `|g s - g u| ≤ δ` for all
`s, u ∈ Set.Icc a b`, then `overestimatorErr g a b ≤ δ`. -/
theorem overestimatorErr_le_of_oscillation {g : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ s ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, |g s - g u| ≤ δ) :
    overestimatorErr g a b ≤ δ := by
  rw [overestimatorErr_def]; rcases le_or_gt a b with hab | hba
  · exact csSup_le ⟨cellInterpolant g a b a - g a, a, ⟨le_rfl, hab⟩, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact (by rw [← abs_neg, neg_sub]; exact le_abs_self _ :
        cellInterpolant g a b t - g t ≤ |g t - cellInterpolant g a b t|).trans
        (abs_sub_cellInterpolant_le_of_oscillation hosc ht))
  · rw [Set.Icc_eq_empty_of_lt hba, Set.image_empty, Real.sSup_empty]; exact hδ

end EnvelopeErrors

/-! ### Convex-combination SOS2 MILP formulation and active-cell localization -/

section PwlEnvelopeMILP

/-- Convex-combination mixed-integer linear programming (MILP) envelope system for `g : ℝ → ℝ`
over `P : IntervalSubdivision a b`: binary cell selectors `z : Fin P.n → ℝ` with unit sum,
nonnegative nodal convex-combination weights `lam : Fin (P.n + 1) → ℝ` with unit sum and SOS2
adjacency inequalities, coordinate reconstruction `t = ∑ j, lam j * P.pts j`, approximation
`d_pw = ∑ j, lam j * g (P.pts j) + e`, and active-cell bounded slack `e`. -/
def SatisfiesPwlEnvelopeMILP {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ)
    (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (t d_pw e : ℝ) : Prop :=
  (∑ k : Fin P.n, z k = 1) ∧ (∀ k : Fin P.n, IsBinary (z k)) ∧
  (∑ j : Fin (P.n + 1), lam j = 1) ∧ (∀ j : Fin (P.n + 1), 0 ≤ lam j) ∧
  (∀ j : Fin (P.n + 1),
    lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
      (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0)) ∧
  (t = ∑ j : Fin (P.n + 1), lam j * P.pts j) ∧
  (d_pw = ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + e) ∧
  (- ∑ k : Fin P.n, overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k ≤ e) ∧
  (e ≤ ∑ k : Fin P.n, underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k)

/-- Definitional unfolding lemma for `SatisfiesPwlEnvelopeMILP`. -/
theorem satisfiesPwlEnvelopeMILP_def {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ)
    (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (t d_pw e : ℝ) :
    SatisfiesPwlEnvelopeMILP P g z lam t d_pw e = ((∑ k : Fin P.n, z k = 1) ∧
      (∀ k : Fin P.n, IsBinary (z k)) ∧ (∑ j : Fin (P.n + 1), lam j = 1) ∧
      (∀ j : Fin (P.n + 1), 0 ≤ lam j) ∧
      (∀ j : Fin (P.n + 1), lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
        (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0)) ∧
      (t = ∑ j : Fin (P.n + 1), lam j * P.pts j) ∧
      (d_pw = ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + e) ∧
      (- ∑ k : Fin P.n, overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k ≤ e) ∧
      (e ≤ ∑ k : Fin P.n, underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k)) := rfl

@[simp, grind =]
theorem satisfiesPwlEnvelopeMILP_iff {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ)
    (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (t d_pw e : ℝ) :
    SatisfiesPwlEnvelopeMILP P g z lam t d_pw e ↔ (∑ k : Fin P.n, z k = 1) ∧
      (∀ k : Fin P.n, IsBinary (z k)) ∧ (∑ j : Fin (P.n + 1), lam j = 1) ∧
      (∀ j : Fin (P.n + 1), 0 ≤ lam j) ∧
      (∀ j : Fin (P.n + 1), lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
        (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0)) ∧
      (t = ∑ j : Fin (P.n + 1), lam j * P.pts j) ∧
      (d_pw = ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + e) ∧
      (- ∑ k : Fin P.n, overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k ≤ e) ∧
      (e ≤ ∑ k : Fin P.n, underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k) :=
  Iff.rfl

/-- Equivalence between the unified dependent-`if` SOS2 adjacency inequalities and the explicit
three-case endpoint/interior inequalities (`j = 0`, `0 < j < P.n`, and `j = Fin.last P.n`). -/
theorem satisfiesPwlEnvelopeMILP_adjacency_iff {a b : ℝ} (P : IntervalSubdivision a b)
    (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) :
    (∀ j : Fin (P.n + 1), lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
      (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0)) ↔
    lam 0 ≤ z ⟨0, P.hn⟩ ∧
      (∀ (j : Fin (P.n + 1)) (h1 : 0 < j.val) (h2 : j.val < P.n),
        lam j ≤ z ⟨j.val - 1, by omega⟩ + z ⟨j.val, h2⟩) ∧
      lam (Fin.last P.n) ≤ z ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩ := by
  constructor
  · intro hadj; refine ⟨?_, fun j h1 h2 ↦ ?_, ?_⟩
    · simpa only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, P.hn, zero_add] using hadj 0
    · simpa only [h1, ↓reduceDIte, h2] using hadj j
    · simpa only [Fin.val_last, P.hn, ↓reduceDIte, lt_self_iff_false, add_zero] using
        hadj (Fin.last P.n)
  · rintro ⟨h0, hint, hlast⟩ j
    have hjlt : j.val < P.n + 1 := j.isLt
    by_cases h1 : 0 < j.val
    · by_cases h2 : j.val < P.n
      · simpa only [h1, ↓reduceDIte, h2] using hint j h1 h2
      · have hjlast : j = Fin.last P.n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hjlast
        simpa only [Fin.val_last, P.hn, ↓reduceDIte, lt_self_iff_false, add_zero] using hlast
    · have hj0 : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hj0; simpa only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, P.hn, zero_add] using h0

/-- Three-case characterization of `SatisfiesPwlEnvelopeMILP`, splitting the adjacency constraint
into `j = 0`, `0 < j < P.n`, and `j = Fin.last P.n`. -/
theorem satisfiesPwlEnvelopeMILP_iff_threeCase {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ)
    (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (t d_pw e : ℝ) :
    SatisfiesPwlEnvelopeMILP P g z lam t d_pw e ↔ (∑ k : Fin P.n, z k = 1) ∧
      (∀ k : Fin P.n, IsBinary (z k)) ∧ (∑ j : Fin (P.n + 1), lam j = 1) ∧
      (∀ j : Fin (P.n + 1), 0 ≤ lam j) ∧ (lam 0 ≤ z ⟨0, P.hn⟩) ∧
      (∀ (j : Fin (P.n + 1)) (h1 : 0 < j.val) (h2 : j.val < P.n),
        lam j ≤ z ⟨j.val - 1, by omega⟩ + z ⟨j.val, h2⟩) ∧
      (lam (Fin.last P.n) ≤ z ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩) ∧
      (t = ∑ j : Fin (P.n + 1), lam j * P.pts j) ∧
      (d_pw = ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + e) ∧
      (- ∑ k : Fin P.n, overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k ≤ e) ∧
      (e ≤ ∑ k : Fin P.n, underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k) := by
  simp only [satisfiesPwlEnvelopeMILP_iff, satisfiesPwlEnvelopeMILP_adjacency_iff, and_assoc]

/-- Any finite binary family summing to `1` has a unique index equal to `1`, with all other
coordinates equal to `0`. -/
theorem existsUnique_eq_one_of_isBinary_sum_eq_one {ι : Type*} [Fintype ι]
    {z : ι → ℝ} (hsum : ∑ k : ι, z k = 1) (hbin : ∀ k : ι, IsBinary (z k)) :
    ∃! k₀ : ι, z k₀ = 1 ∧ ∀ k : ι, k ≠ k₀ → z k = 0 := by
  classical
  have hex : ∃ k₀ : ι, z k₀ = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ k : ι, z k = 0 := Finset.sum_eq_zero fun k _ ↦
      (hbin k).eq_zero_of_ne_one (hnone k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hzero : ∀ k : ι, k ≠ k₀ → z k = 0 := by
    intro k hne; by_contra hnz
    have hk1 : z k = 1 := (hbin k).eq_one_of_ne_zero hnz
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({k₀, k} : Finset ι)) fun i _ _ ↦ (hbin i).nonneg
    rw [Finset.sum_pair hne.symm] at hle; linarith
  exact ⟨k₀, ⟨hk₀, hzero⟩, fun k₁ ⟨hk₁, _⟩ ↦ by_contra fun hne ↦ by
    have := hzero k₁ hne; linarith⟩

private lemma adjacency_rhs_eq_ite {n : ℕ} {z : Fin n → ℝ} {k₀ : Fin n}
    (hk₀ : z k₀ = 1) (hz0 : ∀ k : Fin n, k ≠ k₀ → z k = 0) (j : Fin (n + 1)) :
    (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
      (if h2 : j.val < n then z ⟨j.val, h2⟩ else 0) =
      (if j = k₀.succ then 1 else 0) + (if j = k₀.castSucc then 1 else 0) := by
  have hleft : (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) =
      if j = k₀.succ then 1 else 0 := by
    split_ifs with h1 hjs hjs
    · have heq : (⟨j.val - 1, by omega⟩ : Fin n) = k₀ := Fin.ext (by subst hjs; simp)
      rw [heq, hk₀]
    · exact hz0 _ fun heq ↦ hjs (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp only at hv; rw [Fin.val_succ]; omega))
    · exfalso; apply h1; rw [hjs, Fin.val_succ]; omega
    · rfl
  have hright : (if h2 : j.val < n then z ⟨j.val, h2⟩ else 0) =
      if j = k₀.castSucc then 1 else 0 := by
    split_ifs with h2 hjc hjc
    · have heq : (⟨j.val, h2⟩ : Fin n) = k₀ := Fin.ext (by subst hjc; simp)
      rw [heq, hk₀]
    · exact hz0 _ fun heq ↦ hjc (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp only at hv; rw [Fin.val_castSucc]; exact hv))
    · exfalso; apply h2; rw [hjc, Fin.val_castSucc]; exact k₀.isLt
    · rfl
  rw [hleft, hright]

private lemma sum_mul_eq_single_of_eq_zero {ι : Type*} [Fintype ι] {z : ι → ℝ} (w : ι → ℝ)
    {k₀ : ι} (hk₀ : z k₀ = 1) (hz0 : ∀ k : ι, k ≠ k₀ → z k = 0) : ∑ k : ι, w k * z k = w k₀ := by
  classical
  calc ∑ k : ι, w k * z k = w k₀ * z k₀ := Finset.sum_eq_single k₀
        (fun k _ hne ↦ by rw [hz0 k hne, mul_zero]) (fun h ↦ absurd (Finset.mem_univ k₀) h)
    _ = w k₀ := by rw [hk₀, mul_one]

private lemma sum_lam_mul_eq_add_of_support {n : ℕ} {lam : Fin (n + 1) → ℝ} (f : Fin (n + 1) → ℝ)
    {k₀ : Fin n} (hzero : ∀ j : Fin (n + 1), j ≠ k₀.castSucc → j ≠ k₀.succ → lam j = 0) :
    ∑ j : Fin (n + 1), lam j * f j =
      lam k₀.castSucc * f k₀.castSucc + lam k₀.succ * f k₀.succ := by
  have hsub : ∑ j ∈ ({k₀.castSucc, k₀.succ} : Finset (Fin (n + 1))), lam j * f j =
      ∑ j : Fin (n + 1), lam j * f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    rw [hzero j hmem.1 hmem.2, zero_mul]
  rw [← hsub, Finset.sum_pair (Fin.ne_of_lt k₀.castSucc_lt_succ)]

/-- Active-cell localization theorem for `SatisfiesPwlEnvelopeMILP`: there is a unique cell index
`k₀ : Fin P.n` with `z k₀ = 1` and `z k = 0` for `k ≠ k₀`; all convex-combination weights `lam j`
outside `{k₀.castSucc, k₀.succ}` vanish; `lam k₀.castSucc + lam k₀.succ = 1`; `t` lies in the
active cell `[P.pts k₀.castSucc, P.pts k₀.succ]`; and `∑ j, lam j * g (P.pts j)` equals
`cellInterpolant g (P.pts k₀.castSucc) (P.pts k₀.succ) t` (valid even on degenerate cells). -/
theorem existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ}
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) :
    ∃! k₀ : Fin P.n, z k₀ = 1 ∧ (∀ k : Fin P.n, k ≠ k₀ → z k = 0) ∧
      lam k₀.castSucc + lam k₀.succ = 1 ∧
      (∀ j : Fin (P.n + 1), j ≠ k₀.castSucc → j ≠ k₀.succ → lam j = 0) ∧
      t ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) ∧
      ∑ j : Fin (P.n + 1), lam j * g (P.pts j) =
        cellInterpolant g (P.pts k₀.castSucc) (P.pts k₀.succ) t := by
  rcases h with ⟨hzsum, hzbin, hlamsum, hlam0, hadj, ht, _, _, _⟩
  obtain ⟨k₀, ⟨hk₀, hz0⟩, hk₀uniq⟩ := existsUnique_eq_one_of_isBinary_sum_eq_one hzsum hzbin
  have hlamZero : ∀ j : Fin (P.n + 1), j ≠ k₀.castSucc → j ≠ k₀.succ → lam j = 0 := by
    intro j hjc hjs; have hle := hadj j
    rw [adjacency_rhs_eq_ite hk₀ hz0 j, ite_eq_right hjs, ite_eq_right hjc, add_zero] at hle
    exact le_antisymm hle (hlam0 j)
  have hlamPairSum : lam k₀.castSucc + lam k₀.succ = 1 := by
    have h1 := sum_lam_mul_eq_add_of_support (fun _ ↦ (1 : ℝ)) hlamZero
    simpa only [mul_one, hlamsum] using h1.symm
  have htPair : t = lam k₀.castSucc * P.pts k₀.castSucc + lam k₀.succ * P.pts k₀.succ := by
    rw [ht]; exact sum_lam_mul_eq_add_of_support P.pts hlamZero
  have htIcc : t ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) := by
    have hcell := P.pts_castSucc_le_succ k₀
    have h1 := mul_le_mul_of_nonneg_left hcell (hlam0 k₀.succ)
    have h2 := mul_le_mul_of_nonneg_left hcell (hlam0 k₀.castSucc)
    have hlo : lam k₀.castSucc * P.pts k₀.castSucc + lam k₀.succ * P.pts k₀.castSucc =
        P.pts k₀.castSucc := by rw [← add_mul, hlamPairSum, one_mul]
    have hhi : lam k₀.castSucc * P.pts k₀.succ + lam k₀.succ * P.pts k₀.succ =
        P.pts k₀.succ := by rw [← add_mul, hlamPairSum, one_mul]
    exact ⟨by linarith, by linarith⟩
  have hinterp : ∑ j : Fin (P.n + 1), lam j * g (P.pts j) =
      cellInterpolant g (P.pts k₀.castSucc) (P.pts k₀.succ) t := by
    rw [sum_lam_mul_eq_add_of_support (fun j ↦ g (P.pts j)) hlamZero]
    exact (cellInterpolant_of_affineCombo g hlamPairSum htPair).symm
  exact ⟨k₀, ⟨hk₀, hz0, hlamPairSum, hlamZero, htIcc, hinterp⟩,
    fun k₁ ⟨hk₁, hz1⟩ ↦ hk₀uniq k₁ ⟨hk₁, hz1.1⟩⟩

/-- Any input `t` encoded by `SatisfiesPwlEnvelopeMILP P g z lam t d_pw e` lies in `Set.Icc a b`.
-/
theorem SatisfiesPwlEnvelopeMILP.mem_Icc
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ}
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) : t ∈ Set.Icc a b := by
  obtain ⟨k₀, ⟨_, _, _, _, htIcc, _⟩, _⟩ := existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP h
  exact ⟨(P.pts_mem_Icc k₀.castSucc).1.trans htIcc.1,
    htIcc.2.trans (P.pts_mem_Icc k₀.succ).2⟩

/-- Given the active cell `k₀` (`z k₀ = 1`) of a feasible MILP tuple, `d_pw` equals the cell
affine interpolant shifted by `e`, and `e` lies between `-overestimatorErr` and
`underestimatorErr` on cell `k₀`. -/
theorem SatisfiesPwlEnvelopeMILP.d_pw_eq_and_err_bounds_of_active
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ}
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) {k₀ : Fin P.n} (hk₀ : z k₀ = 1) :
    lam k₀.castSucc + lam k₀.succ = 1 ∧ t ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) ∧
    d_pw = cellInterpolant g (P.pts k₀.castSucc) (P.pts k₀.succ) t + e ∧
    - overestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) ≤ e ∧
    e ≤ underestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) := by
  obtain ⟨k₁, ⟨hk₁, hz1, hsum, _, htIcc, hinterp⟩, _⟩ :=
    existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP h
  have hk_eq : k₀ = k₁ := by_contra fun hne ↦ by have h0 := hz1 k₀ hne; linarith
  subst hk_eq; rcases h with ⟨_, _, _, _, _, _, hdpw, hlo, hhi⟩
  rw [sum_mul_eq_single_of_eq_zero _ hk₁ hz1] at hlo hhi
  exact ⟨hsum, htIcc, by rw [hdpw, hinterp], hlo, hhi⟩

/-- Pointwise envelope error bound: when `g` is continuous on `[a, b]` and
`SatisfiesPwlEnvelopeMILP P g z lam t d_pw e` holds with active cell `k₀` (`z k₀ = 1`),
`|g t - d_pw| ≤ underestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) +
overestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ)` (valid for any monotone subdivision `P`,
whether strictly monotone or degenerate). -/
theorem abs_sub_le_of_satisfiesPwlEnvelopeMILP
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) {k₀ : Fin P.n} (hk₀ : z k₀ = 1) :
    |g t - d_pw| ≤ underestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) +
      overestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) := by
  obtain ⟨_, htIcc, hdpw, helo, hehi⟩ := h.d_pw_eq_and_err_bounds_of_active hk₀
  have hgcell := hg.mono (Set.Icc_subset_Icc (P.pts_mem_Icc k₀.castSucc).1
    (P.pts_mem_Icc k₀.succ).2)
  have hu := sub_cellInterpolant_le_underestimatorErr hgcell htIcc
  have ho := cellInterpolant_sub_le_overestimatorErr hgcell htIcc
  rw [hdpw, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Unique-cell version of `abs_sub_le_of_satisfiesPwlEnvelopeMILP`. -/
theorem existsUnique_activeCell_abs_sub_le_of_satisfiesPwlEnvelopeMILP
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) :
    ∃! k₀ : Fin P.n, z k₀ = 1 ∧ |g t - d_pw| ≤
      underestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) +
        overestimatorErr g (P.pts k₀.castSucc) (P.pts k₀.succ) := by
  obtain ⟨k₀, ⟨hk₀, hz0, _⟩, _⟩ := existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP h
  refine ⟨k₀, ⟨hk₀, abs_sub_le_of_satisfiesPwlEnvelopeMILP hg h hk₀⟩, fun k₁ ⟨hk₁, _⟩ ↦ ?_⟩
  by_contra hne; have := hz0 k₁ hne; linarith

private lemma satisfiesPwlEnvelopeMILP_of_cellCombo
    {a b : ℝ} (P : IntervalSubdivision a b) (g : ℝ → ℝ) (k : Fin P.n)
    {θ e : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (helo : -overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) ≤ e)
    (hehi : e ≤ underestimatorErr g (P.pts k.castSucc) (P.pts k.succ)) :
    ∃ (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ),
      SatisfiesPwlEnvelopeMILP P g z lam
        ((1 - θ) * P.pts k.castSucc + θ * P.pts k.succ)
        ((1 - θ) * g (P.pts k.castSucc) + θ * g (P.pts k.succ) + e) e := by
  classical
  let z : Fin P.n → ℝ := fun i ↦ if i = k then 1 else 0
  let lam : Fin (P.n + 1) → ℝ :=
    fun j ↦ if j = k.castSucc then 1 - θ else if j = k.succ then θ else 0
  have hne_cs : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have hzk : z k = 1 := by simp [z]
  have hz0 : ∀ i : Fin P.n, i ≠ k → z i = 0 := fun i hi ↦ by simp [z, hi]
  have hlamZero : ∀ j : Fin (P.n + 1), j ≠ k.castSucc → j ≠ k.succ → lam j = 0 :=
    fun j hjc hjs ↦ by simp only [lam, ite_eq_right hjc, ite_eq_right hjs]
  have hlam_cs : lam k.castSucc = 1 - θ := by simp [lam]
  have hlam_s : lam k.succ = θ := by simp [lam, hne_cs.symm]
  have hlamsum : ∑ j : Fin (P.n + 1), lam j = 1 := by
    have h1 := sum_lam_mul_eq_add_of_support (fun _ ↦ (1 : ℝ)) hlamZero
    simp only [mul_one, hlam_cs, hlam_s] at h1; linarith
  have hlam0 : ∀ j : Fin (P.n + 1), 0 ≤ lam j := fun j ↦ by
    dsimp only [lam]; split_ifs <;> [exact sub_nonneg.mpr hθ.2; exact hθ.1; exact le_rfl]
  have hadj : ∀ j : Fin (P.n + 1),
      lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
        (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0) := fun j ↦ by
    rw [adjacency_rhs_eq_ite hzk hz0 j]; dsimp only [lam]
    split_ifs with hjc hjs
    · exact absurd (hjc.symm.trans hjs) hne_cs
    · linarith [hθ.1]
    · linarith [hθ.2]
    · norm_num
  have ht_eq : (1 - θ) * P.pts k.castSucc + θ * P.pts k.succ =
      ∑ j : Fin (P.n + 1), lam j * P.pts j := by
    rw [sum_lam_mul_eq_add_of_support P.pts hlamZero, hlam_cs, hlam_s]
  have hdpw : (1 - θ) * g (P.pts k.castSucc) + θ * g (P.pts k.succ) + e =
      ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + e := by
    rw [sum_lam_mul_eq_add_of_support (fun j ↦ g (P.pts j)) hlamZero, hlam_cs, hlam_s]
  have hlo : -∑ i : Fin P.n, overestimatorErr g (P.pts i.castSucc) (P.pts i.succ) * z i ≤ e := by
    rwa [sum_mul_eq_single_of_eq_zero _ hzk hz0]
  have hhi : e ≤ ∑ i : Fin P.n, underestimatorErr g (P.pts i.castSucc) (P.pts i.succ) * z i := by
    rwa [sum_mul_eq_single_of_eq_zero _ hzk hz0]
  exact ⟨z, lam, by simp [z], fun i ↦ isBinary_ite (i = k), hlamsum, hlam0, hadj, ht_eq, hdpw,
    hlo, hhi⟩

/-- Completeness / exact lifting: for any subdivision `P : IntervalSubdivision a b`, continuous
`g : ℝ → ℝ` on `[a, b]`, and point `t ∈ Set.Icc a b`, there exist `(z, lam, e)` satisfying
`SatisfiesPwlEnvelopeMILP P g z lam t (g t) e`. -/
theorem exists_satisfiesPwlEnvelopeMILP_exact
    {a b : ℝ} (P : IntervalSubdivision a b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (e : ℝ),
      SatisfiesPwlEnvelopeMILP P g z lam t (g t) e := by
  let k := P.cellIdx t; have hk := P.mem_Icc_cellIdx ht
  let θ := (t - P.pts k.castSucc) / (P.pts k.succ - P.pts k.castSucc)
  have hθ := P.subintervalRatio_mem_Icc k hk
  let e : ℝ := g t - cellInterpolant g (P.pts k.castSucc) (P.pts k.succ) t
  have hgcell := hg.mono
    (Set.Icc_subset_Icc (P.pts_mem_Icc k.castSucc).1 (P.pts_mem_Icc k.succ).2)
  have helo : -overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) ≤ e := by
    have ho := cellInterpolant_sub_le_overestimatorErr hgcell hk; dsimp only [e]; linarith
  have hehi : e ≤ underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) :=
    sub_cellInterpolant_le_underestimatorErr hgcell hk
  obtain ⟨z, lam, hsat⟩ := satisfiesPwlEnvelopeMILP_of_cellCombo P g k hθ helo hehi
  have ht_eq : (1 - θ) * P.pts k.castSucc + θ * P.pts k.succ = t := by
    rcases eq_or_lt_of_le (P.pts_castSucc_le_succ k) with heq | hlt
    · have htk : t = P.pts k.castSucc := le_antisymm (heq ▸ hk.2) hk.1
      rw [← heq, ← add_mul, sub_add_cancel, one_mul, htk]
    · have hne : P.pts k.succ - P.pts k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
      dsimp only [θ]; field_simp [hne]; ring
  have hdpw_eq : (1 - θ) * g (P.pts k.castSucc) + θ * g (P.pts k.succ) + e = g t := by
    rw [← cellInterpolant_eq_convex]; dsimp only [e]; ring
  exact ⟨z, lam, e, by rwa [ht_eq, hdpw_eq] at hsat⟩

/-- Compactness of the feasible `(t, d_pw)` projection of `SatisfiesPwlEnvelopeMILP P g`: for any
finite subdivision `P : IntervalSubdivision a b` and any `g : ℝ → ℝ`, the set of pairs
`(t, d_pw) : ℝ × ℝ` admitting `(z, lam, e)` with `SatisfiesPwlEnvelopeMILP P g z lam t d_pw e`
is compact. -/
theorem isCompact_satisfiesPwlEnvelopeMILP_set {a b : ℝ} (P : IntervalSubdivision a b)
    (g : ℝ → ℝ) :
    IsCompact { p : ℝ × ℝ | ∃ (z : Fin P.n → ℝ) (lam : Fin (P.n + 1) → ℝ) (e : ℝ),
      SatisfiesPwlEnvelopeMILP P g z lam p.1 p.2 e } := by
  let box : Fin P.n → Set (ℝ × ℝ) := fun k ↦
    Set.Icc 0 1 ×ˢ Set.Icc (-overestimatorErr g (P.pts k.castSucc) (P.pts k.succ))
      (underestimatorErr g (P.pts k.castSucc) (P.pts k.succ))
  let φ : Fin P.n → ℝ × ℝ → ℝ × ℝ := fun k q ↦
    ((1 - q.1) * P.pts k.castSucc + q.1 * P.pts k.succ,
      (1 - q.1) * g (P.pts k.castSucc) + q.1 * g (P.pts k.succ) + q.2)
  have heq : { p : ℝ × ℝ | ∃ z lam e, SatisfiesPwlEnvelopeMILP P g z lam p.1 p.2 e } =
      ⋃ k : Fin P.n, φ k '' box k := by
    ext ⟨t, d_pw⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨z, lam, e, hsat⟩
      obtain ⟨k, ⟨hk, hz0, hsum, hlamZero, _, _⟩, _⟩ :=
        existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP hsat
      rcases hsat with ⟨_, _, _, hlam0, _, ht, hdpw, helo, hehi⟩
      rw [sum_mul_eq_single_of_eq_zero _ hk hz0] at helo hehi
      refine ⟨k, (lam k.succ, e), ⟨⟨hlam0 k.succ, by linarith [hlam0 k.castSucc]⟩,
        ⟨helo, hehi⟩⟩, ?_⟩
      have hcs : 1 - lam k.succ = lam k.castSucc := by linarith
      ext
      · dsimp only [φ]; rw [hcs, ht, sum_lam_mul_eq_add_of_support P.pts hlamZero]
      · dsimp only [φ]
        rw [hcs, hdpw, sum_lam_mul_eq_add_of_support (fun j ↦ g (P.pts j)) hlamZero]
    · rintro ⟨k, ⟨θ, e⟩, ⟨hθ, helo, hehi⟩, hp⟩
      have ht : (1 - θ) * P.pts k.castSucc + θ * P.pts k.succ = t := congrArg Prod.fst hp
      have hdpw : (1 - θ) * g (P.pts k.castSucc) + θ * g (P.pts k.succ) + e = d_pw :=
        congrArg Prod.snd hp
      obtain ⟨z, lam, hsat⟩ := satisfiesPwlEnvelopeMILP_of_cellCombo P g k hθ helo hehi
      exact ⟨z, lam, e, by rwa [ht, hdpw] at hsat⟩
  rw [heq]
  refine isCompact_iUnion fun k ↦ (isCompact_Icc.prod isCompact_Icc).image ?_
  dsimp only [φ]
  fun_prop

end PwlEnvelopeMILP

/-! ### General MINLP-to-MILP relaxation soundness and compactness attainment -/

section MinlpRelaxation

section ObjDefs

/-- General separable linear objective `∑ i : Fin N, (c_t i * t i + c_d i * d i)` across input
coordinates `t` and nonlinear/surrogate evaluations `d`. -/
def pwlLinearObj {N : ℕ} (c_t c_d : Fin N → ℝ) (t d : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (c_t i * t i + c_d i * d i)

/-- Definitional unfolding lemma for `pwlLinearObj`. -/
theorem pwlLinearObj_def {N : ℕ} (c_t c_d : Fin N → ℝ) (t d : Fin N → ℝ) :
    pwlLinearObj c_t c_d t d = ∑ i : Fin N, (c_t i * t i + c_d i * d i) := rfl

@[simp, grind =]
theorem pwlLinearObj_apply {N : ℕ} (c_t c_d : Fin N → ℝ) (t d : Fin N → ℝ) :
    pwlLinearObj c_t c_d t d = ∑ i : Fin N, (c_t i * t i + c_d i * d i) := rfl

/-- Joint continuity of `(t, d) ↦ pwlLinearObj c_t c_d t d` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem continuous_pwlLinearObj {N : ℕ} (c_t c_d : Fin N → ℝ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ pwlLinearObj c_t c_d p.1 p.2) := by
  have hfun : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ pwlLinearObj c_t c_d p.1 p.2) =
      fun p ↦ ∑ i : Fin N, (c_t i * p.1 i + c_d i * p.2 i) := rfl
  rw [hfun]
  fun_prop

end ObjDefs

section Defs
variable {N : ℕ} {Aux : Type*} (a b : Fin N → ℝ) (D : Fin N → ℝ → ℝ)
  (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux))
/-- Exact MINLP feasibility for `N` scalar nonlinearities `D i (t i)` over `[a i, b i]`
subject to coupled constraints `C` on `(t, fun i ↦ D i (t i), aux)`. -/
def IsMinlpFeasible (t : Fin N → ℝ) (aux : Aux) : Prop :=
  (∀ i : Fin N, t i ∈ Set.Icc (a i) (b i)) ∧ (t, (fun i ↦ D i (t i)), aux) ∈ C

/-- Definitional unfolding lemma for `IsMinlpFeasible`. -/
theorem isMinlpFeasible_def (t : Fin N → ℝ) (aux : Aux) : IsMinlpFeasible a b D C t aux =
    ((∀ i : Fin N, t i ∈ Set.Icc (a i) (b i)) ∧ (t, (fun i ↦ D i (t i)), aux) ∈ C) := rfl

@[simp, grind =]
theorem isMinlpFeasible_iff (t : Fin N → ℝ) (aux : Aux) : IsMinlpFeasible a b D C t aux ↔
    (∀ i : Fin N, t i ∈ Set.Icc (a i) (b i)) ∧ (t, (fun i ↦ D i (t i)), aux) ∈ C := Iff.rfl

/-- Set of achievable exact MINLP objective values `pwlLinearObj c_t c_d` over `IsMinlpFeasible`.
-/
def minlpObjSet (c_t c_d : Fin N → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (t : Fin N → ℝ) (aux : Aux),
    IsMinlpFeasible a b D C t aux ∧ v = pwlLinearObj c_t c_d t (fun i ↦ D i (t i))}

/-- Definitional unfolding lemma for `minlpObjSet`. -/
theorem minlpObjSet_def (c_t c_d : Fin N → ℝ) :
    minlpObjSet a b D C c_t c_d = {v : ℝ | ∃ (t : Fin N → ℝ) (aux : Aux),
      IsMinlpFeasible a b D C t aux ∧ v = pwlLinearObj c_t c_d t (fun i ↦ D i (t i))} := rfl
end Defs

section RelaxDefs
variable {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
  (P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (D : Fin N → ℝ → ℝ)
  (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux))
/-- MILP convex-combination relaxation feasibility, replacing each `D i (t i)` by `d_pw i`
governed by `SatisfiesPwlEnvelopeMILP (P i) (D i)` inside `C`. -/
def IsMilpPwlRelaxFeasible (t d_pw : Fin N → ℝ) (aux : Aux)
    (z : ∀ i : Fin N, Fin (P i).n → ℝ) (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
    (e : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, SatisfiesPwlEnvelopeMILP (P i) (D i) (z i) (lam i) (t i) (d_pw i) (e i)) ∧
    (t, d_pw, aux) ∈ C

/-- Definitional unfolding lemma for `IsMilpPwlRelaxFeasible`. -/
theorem isMilpPwlRelaxFeasible_def (t d_pw : Fin N → ℝ) (aux : Aux)
    (z : ∀ i : Fin N, Fin (P i).n → ℝ) (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ) :
    IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e = ((∀ i : Fin N,
      SatisfiesPwlEnvelopeMILP (P i) (D i) (z i) (lam i) (t i) (d_pw i) (e i)) ∧
      (t, d_pw, aux) ∈ C) := rfl

@[simp, grind =]
theorem isMilpPwlRelaxFeasible_iff (t d_pw : Fin N → ℝ) (aux : Aux)
    (z : ∀ i : Fin N, Fin (P i).n → ℝ) (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ) :
    IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ↔ ((∀ i : Fin N,
      SatisfiesPwlEnvelopeMILP (P i) (D i) (z i) (lam i) (t i) (d_pw i) (e i)) ∧
      (t, d_pw, aux) ∈ C) := Iff.rfl

/-- Global optimality of `(tStar, dStar, auxStar, zStar, lamStar, eStar)` for the piecewise-linear
MILP relaxation with linear objective `pwlLinearObj c_t c_d`. -/
def IsOptimalMilpPwlRelax (c_t c_d : Fin N → ℝ) (tStar dStar : Fin N → ℝ) (auxStar : Aux)
    (zStar : ∀ i : Fin N, Fin (P i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) : Prop :=
  IsMilpPwlRelaxFeasible P D C tStar dStar auxStar zStar lamStar eStar ∧
    ∀ (t' d' : Fin N → ℝ) (aux' : Aux) (z' : ∀ i : Fin N, Fin (P i).n → ℝ)
      (lam' : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e' : Fin N → ℝ),
      IsMilpPwlRelaxFeasible P D C t' d' aux' z' lam' e' →
        pwlLinearObj c_t c_d tStar dStar ≤ pwlLinearObj c_t c_d t' d'

/-- Definitional unfolding lemma for `IsOptimalMilpPwlRelax`. -/
theorem isOptimalMilpPwlRelax_def (c_t c_d : Fin N → ℝ) (tStar dStar : Fin N → ℝ) (auxStar : Aux)
    (zStar : ∀ i : Fin N, Fin (P i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) :
    IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar =
      (IsMilpPwlRelaxFeasible P D C tStar dStar auxStar zStar lamStar eStar ∧
        ∀ (t' d' : Fin N → ℝ) (aux' : Aux) (z' : ∀ i : Fin N, Fin (P i).n → ℝ)
          (lam' : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e' : Fin N → ℝ),
          IsMilpPwlRelaxFeasible P D C t' d' aux' z' lam' e' →
            pwlLinearObj c_t c_d tStar dStar ≤ pwlLinearObj c_t c_d t' d') := rfl

@[simp, grind =]
theorem isOptimalMilpPwlRelax_iff (c_t c_d : Fin N → ℝ) (tStar dStar : Fin N → ℝ) (auxStar : Aux)
    (zStar : ∀ i : Fin N, Fin (P i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) :
    IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar ↔
      IsMilpPwlRelaxFeasible P D C tStar dStar auxStar zStar lamStar eStar ∧
        ∀ (t' d' : Fin N → ℝ) (aux' : Aux) (z' : ∀ i : Fin N, Fin (P i).n → ℝ)
          (lam' : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e' : Fin N → ℝ),
          IsMilpPwlRelaxFeasible P D C t' d' aux' z' lam' e' →
            pwlLinearObj c_t c_d tStar dStar ≤ pwlLinearObj c_t c_d t' d' := Iff.rfl

/-- Set of achievable MILP relaxation objective values `pwlLinearObj c_t c_d` over
`IsMilpPwlRelaxFeasible`. -/
def milpPwlObjSet (c_t c_d : Fin N → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (t d_pw : Fin N → ℝ) (aux : Aux) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
    (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ),
    IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ v = pwlLinearObj c_t c_d t d_pw}

/-- Definitional unfolding lemma for `milpPwlObjSet`. -/
theorem milpPwlObjSet_def (c_t c_d : Fin N → ℝ) : milpPwlObjSet P D C c_t c_d =
    {v : ℝ | ∃ (t d_pw : Fin N → ℝ) (aux : Aux) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
      (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ),
      IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ v = pwlLinearObj c_t c_d t d_pw} := rfl
end RelaxDefs

section Theorems
variable {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
  {P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)} {D : Fin N → ℝ → ℝ}
  {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}

/-- Any optimal MILP relaxation tuple witnesses `BddBelow` of `milpPwlObjSet`. -/
theorem IsOptimalMilpPwlRelax.bddBelow_milpPwlObjSet
    {c_t c_d tStar dStar : Fin N → ℝ} {auxStar : Aux}
    {zStar : ∀ i : Fin N, Fin (P i).n → ℝ}
    {lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ} {eStar : Fin N → ℝ}
    (hOpt : IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar) :
    BddBelow (milpPwlObjSet P D C c_t c_d) :=
  ⟨pwlLinearObj c_t c_d tStar dStar, by
    rintro v ⟨t', d', aux', z', lam', e', hmilp', rfl⟩
    exact hOpt.2 t' d' aux' z' lam' e' hmilp'⟩

/-- Any optimal MILP relaxation tuple achieves `sInf (milpPwlObjSet P D C c_t c_d)`. -/
theorem IsOptimalMilpPwlRelax.obj_eq_sInf
    {c_t c_d tStar dStar : Fin N → ℝ} {auxStar : Aux}
    {zStar : ∀ i : Fin N, Fin (P i).n → ℝ}
    {lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ} {eStar : Fin N → ℝ}
    (hOpt : IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar) :
    pwlLinearObj c_t c_d tStar dStar = sInf (milpPwlObjSet P D C c_t c_d) :=
  le_antisymm
    (le_csInf ⟨_, tStar, dStar, auxStar, zStar, lamStar, eStar, hOpt.1, rfl⟩
      (by rintro v ⟨t', d', aux', z', lam', e', hm, rfl⟩; exact hOpt.2 t' d' aux' z' lam' e' hm))
    (csInf_le hOpt.bddBelow_milpPwlObjSet
      ⟨tStar, dStar, auxStar, zStar, lamStar, eStar, hOpt.1, rfl⟩)

/-- Exact MINLP-to-MILP lifting: any MINLP-feasible pair `(t, aux)` for continuous `D i` on
`[a i, b i]` lifts via `exists_satisfiesPwlEnvelopeMILP_exact` to a feasible MILP tuple with
`d_pw i = D i (t i)` and identical objective `pwlLinearObj c_t c_d`. -/
theorem exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {t : Fin N → ℝ} {aux : Aux} (hfeas : IsMinlpFeasible a b D C t aux) :
    ∃ (d_pw : Fin N → ℝ) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
      (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ),
      IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ (∀ i : Fin N, d_pw i = D i (t i)) ∧
        ∀ c_t c_d : Fin N → ℝ,
          pwlLinearObj c_t c_d t d_pw = pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) := by
  have hcoord : ∀ i : Fin N, ∃ (z : Fin (P i).n → ℝ) (lam : Fin ((P i).n + 1) → ℝ) (e : ℝ),
      SatisfiesPwlEnvelopeMILP (P i) (D i) z lam (t i) (D i (t i)) e :=
    fun i ↦ exists_satisfiesPwlEnvelopeMILP_exact (P i) (hD i) (hfeas.1 i)
  choose z h1 using hcoord; choose lam h2 using h1; choose e h3 using h2
  exact ⟨fun i ↦ D i (t i), z, lam, e, ⟨h3, hfeas.2⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every achievable MINLP objective value is also an achievable MILP relaxation objective value.
-/
theorem minlpObjSet_subset_milpPwlObjSet
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (c_t c_d : Fin N → ℝ) :
    minlpObjSet a b D C c_t c_d ⊆ milpPwlObjSet P D C c_t c_d := by
  rintro v ⟨t, aux, hfeas, rfl⟩
  obtain ⟨d_pw, z, lam, e, hmilp, _, hobj⟩ :=
    exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible (P := P) hD hfeas
  exact ⟨t, d_pw, aux, z, lam, e, hmilp, (hobj c_t c_d).symm⟩

/-- Pointwise relaxation lower bound: any optimal solution `(tStar, dStar, ...)` of the MILP
relaxation (`IsOptimalMilpPwlRelax`) lower-bounds the objective of every MINLP-feasible
`(t, aux)`. -/
theorem milpPwlRelax_obj_le_minlp_obj
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {c_t c_d tStar dStar : Fin N → ℝ} {auxStar : Aux}
    {zStar : ∀ i : Fin N, Fin (P i).n → ℝ}
    {lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ} {eStar : Fin N → ℝ}
    (hOpt : IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar)
    {t : Fin N → ℝ} {aux : Aux} (hfeas : IsMinlpFeasible a b D C t aux) :
    pwlLinearObj c_t c_d tStar dStar ≤ pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) := by
  obtain ⟨d_pw, z, lam, e, hmilp, _, hobj⟩ :=
    exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible (P := P) hD hfeas
  exact (hOpt.2 t d_pw aux z lam e hmilp).trans_eq (hobj c_t c_d)

/-- Infimal relaxation lower bound against any feasible MINLP point: when `milpPwlObjSet` is
bounded below, `sInf (milpPwlObjSet P D C c_t c_d)` lower-bounds every MINLP-feasible objective.
-/
theorem sInf_milpPwlObjSet_le_minlp_obj
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {c_t c_d : Fin N → ℝ} (hBdd : BddBelow (milpPwlObjSet P D C c_t c_d))
    {t : Fin N → ℝ} {aux : Aux} (hfeas : IsMinlpFeasible a b D C t aux) :
    sInf (milpPwlObjSet P D C c_t c_d) ≤ pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) :=
  csInf_le hBdd (minlpObjSet_subset_milpPwlObjSet (P := P) hD C c_t c_d ⟨t, aux, hfeas, rfl⟩)

/-- Optimal-value relaxation soundness: whenever the MINLP feasible set is nonempty and the MILP
relaxation objective set is bounded below, `sInf (milpPwlObjSet P D C c_t c_d) ≤
sInf (minlpObjSet a b D C c_t c_d)`. -/
theorem sInf_milpPwlObjSet_le_sInf_minlpObjSet
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i))) {c_t c_d : Fin N → ℝ}
    (hNe : (minlpObjSet a b D C c_t c_d).Nonempty)
    (hBdd : BddBelow (milpPwlObjSet P D C c_t c_d)) :
    sInf (milpPwlObjSet P D C c_t c_d) ≤ sInf (minlpObjSet a b D C c_t c_d) :=
  csInf_le_csInf hBdd hNe (minlpObjSet_subset_milpPwlObjSet (P := P) hD C c_t c_d)

/-- Objective discrepancy bound for any MILP-feasible tuple `(t, d_pw, aux, z, lam, e)` with
active cells `k i` (`z i (k i) = 1`). -/
theorem abs_pwlLinearObj_sub_le_of_isMilpPwlRelaxFeasible
    (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i))) (c_t c_d : Fin N → ℝ)
    {t d_pw : Fin N → ℝ} {aux : Aux} {z : ∀ i : Fin N, Fin (P i).n → ℝ}
    {lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ} {e : Fin N → ℝ}
    (hmilp : IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e)
    {k : ∀ i : Fin N, Fin (P i).n} (hk : ∀ i : Fin N, z i (k i) = 1) :
    |pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) - pwlLinearObj c_t c_d t d_pw| ≤
      ∑ i : Fin N, |c_d i| *
        (underestimatorErr (D i) ((P i).pts (k i).castSucc) ((P i).pts (k i).succ) +
          overestimatorErr (D i) ((P i).pts (k i).castSucc) ((P i).pts (k i).succ)) := by
  have hdiff : pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) - pwlLinearObj c_t c_d t d_pw =
      ∑ i : Fin N, c_d i * (D i (t i) - d_pw i) := by
    simp only [pwlLinearObj_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc |∑ i : Fin N, c_d i * (D i (t i) - d_pw i)|
      ≤ ∑ i : Fin N, |c_d i * (D i (t i) - d_pw i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |c_d i| * |D i (t i) - d_pw i| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul (c_d i) _
    _ ≤ ∑ i : Fin N, |c_d i| * (underestimatorErr (D i) ((P i).pts (k i).castSucc)
          ((P i).pts (k i).succ) + overestimatorErr (D i) ((P i).pts (k i).castSucc)
          ((P i).pts (k i).succ)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (abs_sub_le_of_satisfiesPwlEnvelopeMILP (hD i) (hmilp.1 i) (hk i)) (abs_nonneg (c_d i))

/-- Product compactness of the joint `(t, d_pw)` projection across `N` coordinates of
`SatisfiesPwlEnvelopeMILP (P i) (D i)`. -/
theorem isCompact_milpPwlEnvelope_prodSet {N : ℕ} {a b : Fin N → ℝ}
    (P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (D : Fin N → ℝ → ℝ) :
    IsCompact { p : (Fin N → ℝ) × (Fin N → ℝ) |
      ∀ i : Fin N, ∃ (z : Fin (P i).n → ℝ) (lam : Fin ((P i).n + 1) → ℝ) (e : ℝ),
        SatisfiesPwlEnvelopeMILP (P i) (D i) z lam (p.1 i) (p.2 i) e } := by
  let S : Fin N → Set (ℝ × ℝ) := fun i ↦
    { q : ℝ × ℝ | ∃ z lam e, SatisfiesPwlEnvelopeMILP (P i) (D i) z lam q.1 q.2 e }
  let ψ : (Fin N → ℝ × ℝ) → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2)
  have heq : { p : (Fin N → ℝ) × (Fin N → ℝ) |
      ∀ i : Fin N, ∃ z lam e,
        SatisfiesPwlEnvelopeMILP (P i) (D i) z lam (p.1 i) (p.2 i) e } =
      ψ '' Set.pi Set.univ S := by
    ext ⟨t, d_pw⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    constructor
    · intro h
      exact ⟨fun i ↦ (t i, d_pw i), h, rfl⟩
    · rintro ⟨q, hq, hψ⟩ i
      have hti : (q i).1 = t i := congrFun (congrArg Prod.fst hψ) i
      have hdi : (q i).2 = d_pw i := congrFun (congrArg Prod.snd hψ) i
      simpa only [S, Set.mem_ofPred_eq, hti, hdi] using hq i
  rw [heq]
  have hK : IsCompact (Set.pi Set.univ S) :=
    isCompact_univ_pi fun i ↦ isCompact_satisfiesPwlEnvelopeMILP_set (P i) (D i)
  have hcont : Continuous ψ := by dsimp only [ψ]; fun_prop
  exact hK.image hcont

/-- Compactness attainment for the MILP piecewise-linear relaxation: whenever the projected
coupling constraint set `{ (t, d_pw) | ∃ aux, (t, d_pw, aux) ∈ C }` is closed and at least one
MILP-feasible tuple exists, `pwlLinearObj c_t c_d` attains its global minimum at an optimal MILP
tuple `(tStar, dStar, auxStar, zStar, lamStar, eStar)`. -/
theorem exists_isOptimalMilpPwlRelax_of_feasible
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (D : Fin N → ℝ → ℝ)
    {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}
    (hC_closed : IsClosed { p : (Fin N → ℝ) × (Fin N → ℝ) | ∃ aux : Aux, (p.1, p.2, aux) ∈ C })
    (c_t c_d : Fin N → ℝ)
    (hfeas : ∃ (t₀ d₀ : Fin N → ℝ) (aux₀ : Aux)
      (z₀ : ∀ i : Fin N, Fin (P i).n → ℝ) (lam₀ : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
      (e₀ : Fin N → ℝ), IsMilpPwlRelaxFeasible P D C t₀ d₀ aux₀ z₀ lam₀ e₀) :
    ∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux)
      (zStar : ∀ i : Fin N, Fin (P i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar := by
  let K_env : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    { p | ∀ i : Fin N, ∃ z lam e, SatisfiesPwlEnvelopeMILP (P i) (D i) z lam (p.1 i) (p.2 i) e }
  let C_proj : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    { p | ∃ aux : Aux, (p.1, p.2, aux) ∈ C }
  let K_feas := K_env ∩ C_proj
  have hK_comp : IsCompact K_feas :=
    (isCompact_milpPwlEnvelope_prodSet P D).inter_right hC_closed
  obtain ⟨t₀, d₀, aux₀, z₀, lam₀, e₀, hmilp₀⟩ := hfeas
  have hK_ne : K_feas.Nonempty :=
    ⟨(t₀, d₀), fun i ↦ ⟨z₀ i, lam₀ i, e₀ i, hmilp₀.1 i⟩, aux₀, hmilp₀.2⟩
  obtain ⟨⟨tStar, dStar⟩, ⟨hStar_env, auxStar, hStar_C⟩, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_pwlLinearObj c_t c_d).continuousOn
  choose zStar h1 using hStar_env; choose lamStar h2 using h1; choose eStar h3 using h2
  refine ⟨tStar, dStar, auxStar, zStar, lamStar, eStar, ⟨h3, hStar_C⟩, ?_⟩
  intro t' d' aux' z' lam' e' hmilp'
  have hmem : (t', d') ∈ K_feas := ⟨fun i ↦ ⟨z' i, lam' i, e' i, hmilp'.1 i⟩, aux', hmilp'.2⟩
  exact hmin hmem

/-- MILP relaxation minimum attainment from MINLP feasibility: if each `D i` is continuous on
`[a i, b i]`, the projected coupling set `{ (t, d_pw) | ∃ aux, (t, d_pw, aux) ∈ C }` is closed,
and the exact MINLP has at least one feasible solution `(t₀, aux₀)`, then the MILP relaxation
attains its global minimum at some `(tStar, dStar, auxStar, zStar, lamStar, eStar)`. -/
theorem exists_isOptimalMilpPwlRelax
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (P : ∀ i : Fin N, IntervalSubdivision (a i) (b i))
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}
    (hC_closed : IsClosed { p : (Fin N → ℝ) × (Fin N → ℝ) | ∃ aux : Aux, (p.1, p.2, aux) ∈ C })
    (c_t c_d : Fin N → ℝ)
    (hfeas₀ : ∃ (t₀ : Fin N → ℝ) (aux₀ : Aux), IsMinlpFeasible a b D C t₀ aux₀) :
    ∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux)
      (zStar : ∀ i : Fin N, Fin (P i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar := by
  obtain ⟨t₀, aux₀, hf₀⟩ := hfeas₀
  obtain ⟨d₀, z₀, lam₀, e₀, hmilp₀, _, _⟩ :=
    exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible (P := P) hD hf₀
  exact exists_isOptimalMilpPwlRelax_of_feasible P D hC_closed c_t c_d
    ⟨t₀, d₀, aux₀, z₀, lam₀, e₀, hmilp₀⟩

end Theorems
end MinlpRelaxation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma cellInterpolant_sq {a b : ℝ} (hab : a < b) (t : ℝ) :
    cellInterpolant (fun x : ℝ ↦ x ^ 2) a b t = (a + b) * t - a * b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [cellInterpolant_eq_convex, one_sub_div hne, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  have hnum : (b - a - (t - a)) * a ^ 2 + (t - a) * b ^ 2 = (b - a) * ((a + b) * t - a * b) := by
    ring
  rw [hnum, mul_div_cancel_left₀ _ hne]

private lemma underestimatorErr_sq_of_lt {a b : ℝ} (hab : a < b) :
    underestimatorErr (fun x : ℝ ↦ x ^ 2) a b = 0 := by
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc a b) := by fun_prop
  refine le_antisymm ?_ (underestimatorErr_nonneg hab.le hg)
  rw [underestimatorErr_le_iff hab.le hg]; intro t ht; rw [cellInterpolant_sq hab t]
  linarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]

private lemma overestimatorErr_sq_of_lt {a b : ℝ} (hab : a < b) :
    overestimatorErr (fun x : ℝ ↦ x ^ 2) a b = (b - a) ^ 2 / 4 := by
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc a b) := by fun_prop
  refine le_antisymm ?_ ?_
  · rw [overestimatorErr_le_iff hab.le hg]; intro t _; rw [cellInterpolant_sq hab t]
    linarith [sq_nonneg (t - (a + b) / 2)]
  · have hle := cellInterpolant_sub_le_overestimatorErr hg
      (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Set.Icc a b)
    rw [cellInterpolant_sq hab ((a + b) / 2)] at hle; linarith

private lemma uniform_two_eq_mk :
    IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) 2 (by norm_num) =
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩ := by
  symm; refine IntervalSubdivision.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  rw [IntervalSubdivision.uniform_pts]; fin_cases i <;> simp

private lemma sum_z10_eq_one : ∑ k : Fin 2, (![1, 0] : Fin 2 → ℝ) k = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma isBinary_z10 : ∀ k : Fin 2, IsBinary ((![1, 0] : Fin 2 → ℝ) k) := fun k ↦ by
  fin_cases k <;> simp [isBinary_iff]

private lemma sum_mul_z10 (f : Fin 2 → ℝ) :
    ∑ k : Fin 2, f k * (![1, 0] : Fin 2 → ℝ) k = f 0 := by rw [Fin.sum_univ_two]; norm_num

private lemma sq_err_cell {a b : ℝ} (hab : a < b) :
    underestimatorErr (fun x : ℝ ↦ x ^ 2) a b = 0 ∧
    overestimatorErr (fun x : ℝ ↦ x ^ 2) a b = (b - a) ^ 2 / 4 :=
  ⟨underestimatorErr_sq_of_lt hab, overestimatorErr_sq_of_lt hab⟩

/-- Positive witness on `[0, 2]` with `n = 2` cells for `g t = t ^ 2` at `t = 1 / 2`: computes
`underestimatorErr = 0` and `overestimatorErr = 1 / 4` on both cells, verifies exact lifting
`SatisfiesPwlEnvelopeMILP` with `z = ![1, 0]`, `lam = ![1 / 2, 1 / 2, 0]`, `d_pw = 1 / 4`,
`e = -(1 / 4)`, and verifies the envelope error bound (as well as slack saturation at `e' = 0`).
-/
theorem pwlEnvelopeMILP_quad_twoCell_witness :
    let P : IntervalSubdivision 0 2 :=
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    let z : Fin 2 → ℝ := ![1, 0]
    let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    P = IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) 2 (by norm_num) ∧
    underestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) = 0 ∧
    overestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) = 1 / 4 ∧
    underestimatorErr g (P.pts (1 : Fin 2).castSucc) (P.pts (1 : Fin 2).succ) = 0 ∧
    overestimatorErr g (P.pts (1 : Fin 2).castSucc) (P.pts (1 : Fin 2).succ) = 1 / 4 ∧
    SatisfiesPwlEnvelopeMILP P g z lam (1 / 2) (g (1 / 2)) (-(1 / 4)) ∧
    SatisfiesPwlEnvelopeMILP P g z lam (1 / 2) (1 / 2) 0 ∧
    |g (1 / 2) - g (1 / 2)| ≤
      underestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) +
        overestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) ∧
    |g (1 / 2) - (1 / 2)| =
      underestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) +
        overestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) := by
  dsimp only
  have hu0 : underestimatorErr (fun x : ℝ ↦ x ^ 2) ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).succ) = 0 :=
    (sq_err_cell (a := 0) (b := 1) (by norm_num)).1
  have ho0 : overestimatorErr (fun x : ℝ ↦ x ^ 2) ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).succ) = 1 / 4 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2) 0 1 = 1 / 4
    rw [(sq_err_cell (a := 0) (b := 1) (by norm_num)).2]; norm_num
  have hu1 : underestimatorErr (fun x : ℝ ↦ x ^ 2) ((![0, 1, 2] : Fin 3 → ℝ) (1 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (1 : Fin 2).succ) = 0 :=
    (sq_err_cell (a := 1) (b := 2) (by norm_num)).1
  have ho1 : overestimatorErr (fun x : ℝ ↦ x ^ 2) ((![0, 1, 2] : Fin 3 → ℝ) (1 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (1 : Fin 2).succ) = 1 / 4 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2) 1 2 = 1 / 4
    rw [(sq_err_cell (a := 1) (b := 2) (by norm_num)).2]; norm_num
  have hlamg : ∑ j : Fin 3,
      (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j * ((![0, 1, 2] : Fin 3 → ℝ) j) ^ 2 = 1 / 2 := by
    rw [Fin.sum_univ_three]; norm_num
  refine ⟨uniform_two_eq_mk.symm, hu0, ho0, hu1, ho1,
    ⟨sum_z10_eq_one, isBinary_z10, by rw [Fin.sum_univ_three]; norm_num,
      fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num, by rw [hlamg]; norm_num,
      by rw [sum_mul_z10, ho0], by rw [sum_mul_z10, hu0]; norm_num⟩,
    ⟨sum_z10_eq_one, isBinary_z10, by rw [Fin.sum_univ_three]; norm_num,
      fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num, by rw [hlamg]; norm_num,
      by rw [sum_mul_z10, ho0]; norm_num, by rw [sum_mul_z10, hu0]⟩,
    by rw [hu0, ho0]; norm_num, by rw [hu0, ho0]; norm_num⟩

/-- Sharpness counterexample when `∀ j, 0 ≤ lam j` is omitted from `SatisfiesPwlEnvelopeMILP`:
on `[0, 2]` with nodes `![0, 1, 2]`, `g t = max 0 (t - 1)`, `z = ![1, 0]`,
`lam = ![1 / 2, 1, -(1 / 2)]`, `t = 0`, `e = 0`, and `d_pw = -(1 / 2)`, all other constraints of
`SatisfiesPwlEnvelopeMILP` hold and cell `0` has zero approximation errors, yet `lam 2 < 0`,
`d_pw < g 0`, and `¬ SatisfiesPwlEnvelopeMILP P g z lam 0 d_pw 0`. -/
theorem exists_pwlMILP_failure_without_nonneg :
    let P : IntervalSubdivision 0 2 :=
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
    let g : ℝ → ℝ := fun x ↦ max 0 (x - 1)
    let z : Fin P.n → ℝ := ![1, 0]
    let lam : Fin (P.n + 1) → ℝ := ![1 / 2, 1, -(1 / 2)]
    let d_pw : ℝ := -(1 / 2)
    (∑ k : Fin P.n, z k = 1) ∧ (∀ k : Fin P.n, IsBinary (z k)) ∧
    (∑ j : Fin (P.n + 1), lam j = 1) ∧ (∀ j : Fin (P.n + 1),
      lam j ≤ (if h1 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) +
        (if h2 : j.val < P.n then z ⟨j.val, h2⟩ else 0)) ∧
    ((0 : ℝ) = ∑ j : Fin (P.n + 1), lam j * P.pts j) ∧
    (d_pw = ∑ j : Fin (P.n + 1), lam j * g (P.pts j) + 0) ∧
    (- ∑ k : Fin P.n, overestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k ≤ 0) ∧
    (0 ≤ ∑ k : Fin P.n, underestimatorErr g (P.pts k.castSucc) (P.pts k.succ) * z k) ∧
    underestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) = 0 ∧
    overestimatorErr g (P.pts (0 : Fin 2).castSucc) (P.pts (0 : Fin 2).succ) = 0 ∧
    lam 2 < 0 ∧ d_pw < g 0 ∧ ¬ SatisfiesPwlEnvelopeMILP P g z lam 0 d_pw 0 := by
  dsimp only
  let g : ℝ → ℝ := fun x ↦ max 0 (x - 1)
  have heq0 : Set.EqOn g (fun _ ↦ (0 : ℝ)) (Set.Icc 0 1) :=
    fun _ hx ↦ max_eq_left (sub_nonpos.mpr hx.2)
  have hu0 : underestimatorErr g ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).succ) = 0 := by
    change underestimatorErr g 0 1 = 0; rw [underestimatorErr_congr heq0, underestimatorErr_const]
  have ho0 : overestimatorErr g ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc)
      ((![0, 1, 2] : Fin 3 → ℝ) (0 : Fin 2).succ) = 0 := by
    change overestimatorErr g 0 1 = 0; rw [overestimatorErr_congr heq0, overestimatorErr_const]
  refine ⟨sum_z10_eq_one, isBinary_z10, by rw [Fin.sum_univ_three]; norm_num,
    fun j ↦ by fin_cases j <;> norm_num, by rw [Fin.sum_univ_three]; norm_num,
    by rw [Fin.sum_univ_three]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num,
    by rw [sum_mul_z10, ho0]; norm_num, by rw [sum_mul_z10, hu0],
    hu0, ho0, by norm_num, by norm_num, fun hsat ↦ by have h := hsat.2.2.2.1 2; norm_num at h⟩

/-- Non-vacuity witness for the MINLP-to-MILP relaxation and MILP compactness attainment theorems
on `N = 1` with `D 0 x = x ^ 2` over `[0, 2]`, uniform 2-cell subdivision `P 0`, coupled closed
constraint `1 / 2 ≤ t 0`, and weights `c_t = ![2]`, `c_d = ![1]`: `(fun _ ↦ 1 / 2, ())` is
MINLP-feasible with objective `5 / 4`, lifts to a MILP-feasible tuple with `d_pw 0 = 1 / 4` and
equal objective `5 / 4`, and the MILP relaxation attains a global optimum satisfying
`pwlLinearObj c_t c_d tStar dStar ≤ 5 / 4`. -/
theorem minlpToMilpPwlRelax_quad_witness :
    let a : Fin 1 → ℝ := fun _ ↦ 0; let b : Fin 1 → ℝ := fun _ ↦ 2
    let P : ∀ i : Fin 1, IntervalSubdivision (a i) (b i) := fun _ ↦
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
    let D : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2
    let C : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ) × Unit) := {p | (1 / 2 : ℝ) ≤ p.1 0}
    let c_t : Fin 1 → ℝ := ![2]; let c_d : Fin 1 → ℝ := ![1]
    let t : Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsMinlpFeasible a b D C t () ∧ pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) = 5 / 4 ∧
    (∃ (d_pw : Fin 1 → ℝ) (z : ∀ i : Fin 1, Fin (P i).n → ℝ)
      (lam : ∀ i : Fin 1, Fin ((P i).n + 1) → ℝ) (e : Fin 1 → ℝ),
      IsMilpPwlRelaxFeasible P D C t d_pw () z lam e ∧
      d_pw 0 = 1 / 4 ∧ pwlLinearObj c_t c_d t d_pw = 5 / 4) ∧
    (∃ (tStar dStar : Fin 1 → ℝ) (zStar : ∀ i : Fin 1, Fin (P i).n → ℝ)
      (lamStar : ∀ i : Fin 1, Fin ((P i).n + 1) → ℝ) (eStar : Fin 1 → ℝ),
      IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar () zStar lamStar eStar ∧
      pwlLinearObj c_t c_d tStar dStar ≤ 5 / 4) ∧
    sInf (milpPwlObjSet P D C c_t c_d) ≤ 5 / 4 := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 0; let b : Fin 1 → ℝ := fun _ ↦ 2
  let P : ∀ i : Fin 1, IntervalSubdivision (a i) (b i) := fun _ ↦
    ⟨2, by decide, ![0, 1, 2],
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
  let D : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2
  let C : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ) × Unit) := {p | (1 / 2 : ℝ) ≤ p.1 0}
  let c_t : Fin 1 → ℝ := ![2]; let c_d : Fin 1 → ℝ := ![1]
  let t : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hD : ∀ i : Fin 1, ContinuousOn (D i) (Set.Icc (a i) (b i)) := fun _ ↦ by fun_prop
  have hfeas : IsMinlpFeasible a b D C t () :=
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by dsimp [C, t]; norm_num⟩
  have hobj : pwlLinearObj c_t c_d t (fun i ↦ D i (t i)) = 5 / 4 := by
    simp only [pwlLinearObj_apply, Fin.sum_univ_one, c_t, c_d, t, D, Matrix.cons_val_zero]
    norm_num
  have hC_closed :
      IsClosed {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ∃ aux : Unit, (p.1, p.2, aux) ∈ C} := by
    have heq : {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ∃ aux : Unit, (p.1, p.2, aux) ∈ C} =
        {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | (1 / 2 : ℝ) ≤ p.1 0} := by
      ext p; simp [C]
    rw [heq]
    exact isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)
  obtain ⟨tStar, dStar, _, zStar, lamStar, eStar, hOpt⟩ :=
    exists_isOptimalMilpPwlRelax P hD hC_closed c_t c_d ⟨t, (), hfeas⟩
  have hle_opt : pwlLinearObj c_t c_d tStar dStar ≤ 5 / 4 :=
    (milpPwlRelax_obj_le_minlp_obj hD hOpt hfeas).trans_eq hobj
  obtain ⟨d_pw, z, lam, e, hmilp, hd_eq, hobj_eq⟩ :=
    exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible (P := P) hD hfeas
  refine ⟨hfeas, hobj, ⟨d_pw, z, lam, e, hmilp, by rw [hd_eq 0]; norm_num [D, t],
    by rw [hobj_eq, hobj]⟩, ⟨tStar, dStar, zStar, lamStar, eStar, hOpt, hle_opt⟩,
    by rw [← hOpt.obj_eq_sInf]; exact hle_opt⟩

end Witnesses

end Optimization
