module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.FiniteSum
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KMethod
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.PiLp
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SimpleCore

import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Peetre's `J`-Functional and Dyadic Equivalence of the `K`-Method Norm

For a compatible couple `(X₀, X₁)` of normed spaces over `𝕜` in a topological `𝕜`-module `V`, we
develop Peetre's supremal `J`-functional on `X₀ ∩ X₁`, its convexity, scaling, functoriality, and
infimal log-convexity identity, and the dyadic `ℓ^q(ℤ)` equivalence of the `K`-method norm.

## Main declarations

- `TauCeti.CompatibleCouple.jFunctional`, `TauCeti.CompatibleCouple.convexOn_jFunctional`,
  `TauCeti.CompatibleCouple.kFunctional_fstToSum_interFst_le_jFunctional`,
  `TauCeti.CompatibleCouple.csInf_rpow_neg_mul_jFunctional`
- `TauCeti.CompatibleCouple.ofReal_mul_eLpNorm_dyadic_le_kMethodENorm`,
  `TauCeti.CompatibleCouple.kMethodENorm_le_ofReal_mul_eLpNorm_dyadic`,
  `TauCeti.CompatibleCouple.mem_kMethod_iff_eLpNorm_dyadic_lt_top`
-/

public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace TauCeti.CompatibleCouple

/-! ### 1. Peetre's `J`-Functional on the Intersection -/

section JFunctional
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- Peetre's `J`-functional `J(t, x) = max ‖x‖_{X₀} (t ‖x‖_{X₁})` on `X₀ ∩ X₁`. -/
def jFunctional (t : ℝ) (x : C.inter) : ℝ := max ‖C.interFst x‖ (t * ‖C.interSnd x‖)

/-- Definitional unfolding of `TauCeti.CompatibleCouple.jFunctional`. -/
theorem jFunctional_def (t : ℝ) (x : C.inter) :
    C.jFunctional t x = max ‖C.interFst x‖ (t * ‖C.interSnd x‖) := (rfl)
variable {C} {s t : ℝ}
@[simp, grind =] theorem jFunctional_zero (t : ℝ) : C.jFunctional t 0 = 0 := by
  simp [jFunctional_def]

/-- At `t = 1`, `J(1, x)` equals `‖x‖_{X₀ ∩ X₁}`. -/
@[simp, grind =] theorem jFunctional_one (x : C.inter) : C.jFunctional 1 x = ‖x‖ := by
  rw [jFunctional_def, one_mul, C.norm_inter, interFst_apply, interSnd_apply]

/-- Nonnegativity `0 ≤ J(t, x)` for all `t ∈ ℝ` and `x ∈ X₀ ∩ X₁`. -/
theorem jFunctional_nonneg (x : C.inter) : 0 ≤ C.jFunctional t x :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- `J(t, c • x) = ‖c‖ * J(t, x)`. -/
theorem jFunctional_smul (t : ℝ) (c : 𝕜) (x : C.inter) :
    C.jFunctional t (c • x) = ‖c‖ * C.jFunctional t x := by
  rw [jFunctional_def, jFunctional_def, map_smul, map_smul, norm_smul, norm_smul,
    mul_max_of_nonneg _ _ (norm_nonneg c)]; congr 1; ring

@[simp, grind =] theorem jFunctional_neg (t : ℝ) (x : C.inter) :
    C.jFunctional t (-x) = C.jFunctional t x := by simp [jFunctional_def]

/-- For `t ≥ 0`, `J(t, x + y) ≤ J(t, x) + J(t, y)`. -/
theorem jFunctional_add_le (ht : 0 ≤ t) (x y : C.inter) :
    C.jFunctional t (x + y) ≤ C.jFunctional t x + C.jFunctional t y := by
  refine max_le ?_ ?_
  · rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [map_add]; exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans
      (by rw [mul_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _))

/-- For `s > 0` and `t ≥ 0`, `min 1 (t / s) * J(s, x) ≤ J(t, x)`. -/
theorem min_mul_jFunctional_le (hs : 0 < s) (ht : 0 ≤ t) (x : C.inter) :
    min 1 (t / s) * C.jFunctional s x ≤ C.jFunctional t x := by
  rw [jFunctional_def, jFunctional_def,
    mul_max_of_nonneg _ _ (le_min zero_le_one (div_nonneg ht hs.le))]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans (le_max_left _ _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']; exact le_max_right _ _))

/-- For `s > 0`, `J(t, x) ≤ max 1 (t / s) * J(s, x)`. -/
theorem jFunctional_le_max_mul (hs : 0 < s) (t : ℝ) (x : C.inter) :
    C.jFunctional t x ≤ max 1 (t / s) * C.jFunctional s x := by
  rw [jFunctional_def, jFunctional_def, mul_max_of_nonneg _ _ (zero_le_one.trans (le_max_left _ _))]
  exact max_le ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)).trans (le_max_left _ _))
    ((by field_simp : t * ‖C.interSnd x‖ = (t / s) * (s * ‖C.interSnd x‖)).le.trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans (le_max_right _ _)))

/-- For `t ≥ 0`, `min 1 t * ‖x‖_{X₀ ∩ X₁} ≤ J(t, x)`. -/
theorem min_one_mul_norm_le_jFunctional (ht : 0 ≤ t) (x : C.inter) :
    min 1 t * ‖x‖ ≤ C.jFunctional t x := by simpa using min_mul_jFunctional_le one_pos ht x

/-- `J(t, x) ≤ max 1 t * ‖x‖_{X₀ ∩ X₁}`. -/
theorem jFunctional_le_max_one_mul_norm (t : ℝ) (x : C.inter) :
    C.jFunctional t x ≤ max 1 t * ‖x‖ := by simpa using jFunctional_le_max_mul one_pos t x

/-- For `t > 0`, `J(t, x) = 0` iff `x = 0`. -/
theorem jFunctional_eq_zero_iff (ht : 0 < t) {x : C.inter} : C.jFunctional t x = 0 ↔ x = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.1 <| nonpos_of_mul_nonpos_right
      (h ▸ min_one_mul_norm_le_jFunctional ht.le x) (lt_min one_pos ht),
    fun h ↦ h ▸ jFunctional_zero t⟩

/-- `t ↦ J(t, x)` is monotone nondecreasing on `ℝ`. -/
theorem jFunctional_mono (hst : s ≤ t) (x : C.inter) : C.jFunctional s x ≤ C.jFunctional t x :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_right hst (norm_nonneg _))

/-- For fixed `x ∈ X₀ ∩ X₁`, `t ↦ J(t, x)` is convex on `[0, ∞)`. -/
theorem convexOn_jFunctional (x : C.inter) : ConvexOn ℝ (Ici 0) (C.jFunctional · x) :=
  ⟨convex_Ici 0, fun s _ t _ a b ha hb hab ↦ by
    simp only [smul_eq_mul, jFunctional_def]
    exact max_le ((by linear_combination -‖C.interFst x‖ * hab :
        ‖C.interFst x‖ = a * ‖C.interFst x‖ + b * ‖C.interFst x‖).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      ((by ring : (a * s + b * t) * ‖C.interSnd x‖ =
        a * (s * ‖C.interSnd x‖) + b * (t * ‖C.interSnd x‖)).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))⟩

/-- For fixed `x ∈ X₀ ∩ X₁`, `t ↦ J(t, x)` is Lipschitz with constant `‖x‖_{X₁}`. -/
theorem lipschitzWith_jFunctional_param (x : C.inter) :
    LipschitzWith ‖C.interSnd x‖₊ (C.jFunctional · x) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [coe_nnNorm, Real.dist_eq, Real.dist_eq, jFunctional_def, jFunctional_def]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_eq <| by
      rw [sub_self, abs_zero, ← sub_mul, abs_mul, abs_norm, max_eq_right (by positivity), mul_comm]

/-- For `θ ∈ [0, 1]` and `t > 0`, `‖x‖_{X₀} ^ (1 - θ) * ‖x‖_{X₁} ^ θ ≤ t ^ (-θ) * J(t, x)`. -/
theorem norm_interFst_rpow_mul_norm_interSnd_rpow_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    (x : C.inter) :
    ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ ≤ t ^ (-θ) * C.jFunctional t x := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rcases eq_or_lt_of_le (jFunctional_nonneg (t := t) x) with hj | hj
  · have hfst0 := le_antisymm ((le_max_left _ _).trans hj.symm.le) (norm_nonneg _)
    have hsnd0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((le_max_right _ _).trans hj.symm.le) ht) (norm_nonneg _)
    rw [← hj, hfst0, hsnd0, mul_zero]; rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simp
    · simp [hθ_pos.ne']
  · calc ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ
        ≤ C.jFunctional t x ^ (1 - θ) * (t⁻¹ * C.jFunctional t x) ^ θ :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) (sub_nonneg.2 hθ1))
            (Real.rpow_le_rpow (norm_nonneg _) ((le_inv_mul_iff₀ ht).2 (le_max_right _ _)) hθ0)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hj.le _)
      _ = t ^ (-θ) * C.jFunctional t x := by
          rw [Real.mul_rpow (inv_nonneg.2 ht.le) hj.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
            mul_left_comm, ← Real.rpow_add hj, sub_add_cancel, Real.rpow_one]

/-- For `θ ∈ (0, 1)`, `inf_{t > 0} t ^ (-θ) J(t, x) = ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ`. -/
theorem csInf_rpow_neg_mul_jFunctional {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    sInf ((fun t : ℝ ↦ t ^ (-θ) * C.jFunctional t x) '' Ioi 0) =
      ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by
  have hbdd : BddBelow ((fun t : ℝ ↦ t ^ (-θ) * C.jFunctional t x) '' Ioi 0) :=
    ⟨0, fun _ ⟨t, ht, h⟩ ↦ h ▸ mul_nonneg (Real.rpow_nonneg ht.le _) (jFunctional_nonneg x)⟩
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨1, one_pos, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦
    h ▸ norm_interFst_rpow_mul_norm_interSnd_rpow_le (Ioo_subset_Icc_self hθ) ht x)
  obtain ⟨hθ0, hθ1⟩ := hθ; have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  by_cases h0 : ‖C.interFst x‖ = 0
  · rw [h0, Real.zero_rpow h1θ.ne', zero_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]; by_cases h1 : ‖C.interSnd x‖ = 0
    · exact (csInf_le hbdd (mem_image_of_mem _ one_pos)).trans
        (by rw [jFunctional_def, h0, h1, mul_zero, max_self, mul_zero]; exact hε.le)
    · have h1p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
      have ht : 0 < (ε / ‖C.interSnd x‖) ^ (1 - θ)⁻¹ := Real.rpow_pos_of_pos (div_pos hε h1p) _
      exact (csInf_le hbdd (mem_image_of_mem _ ht)).trans_eq (by
        rw [jFunctional_def, h0, max_eq_right (by positivity), ← mul_assoc,
          ← Real.rpow_add_one ht.ne', show -θ + 1 = 1 - θ by ring,
          ← Real.rpow_mul (div_nonneg hε.le h1p.le), inv_mul_cancel₀ h1θ.ne', Real.rpow_one,
          div_mul_cancel₀ _ h1p.ne'])
  · have h0p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); by_cases h1 : ‖C.interSnd x‖ = 0
    · rw [h1, Real.zero_rpow hθ0.ne', mul_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]; exact (csInf_le hbdd
        (mem_image_of_mem _ (Real.rpow_pos_of_pos (div_pos h0p hε) θ⁻¹))).trans_eq (by
          rw [jFunctional_def, h1, mul_zero, max_eq_left h0p.le,
            ← Real.rpow_mul (div_nonneg h0p.le hε.le), mul_neg, inv_mul_cancel₀ hθ0.ne',
            Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ h0p.ne'])
    · have h1p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
      exact (csInf_le hbdd (mem_image_of_mem _ (div_pos h0p h1p))).trans_eq (by
        rw [jFunctional_def, div_mul_cancel₀ _ h1p.ne', max_self, Real.div_rpow h0p.le h1p.le,
          div_eq_mul_inv, ← Real.rpow_neg h1p.le, neg_neg, mul_right_comm,
          ← Real.rpow_add_one h0p.ne', show -θ + 1 = 1 - θ by ring])

/-- If `T : X₀ ∩ X₁ → Y₀ ∩ Y₁` restricts to `T₀ : X₀ → Y₀` and `T₁ : X₁ → Y₁` bounded by `M₀ > 0`
and `M₁`, then `J(t, T x) ≤ M₀ J(t M₁ / M₀, x)` for `t ≥ 0`. -/
theorem jFunctional_map_le {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    {D : CompatibleCouple 𝕜 Y₀ Y₁ W} (T : C.inter → D.inter) {T₀ : X₀ → Y₀} {T₁ : X₁ → Y₁}
    (hT₀ : ∀ x, D.interFst (T x) = T₀ (C.interFst x))
    (hT₁ : ∀ x, D.interSnd (T x) = T₁ (C.interSnd x)) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀)
    (h₀ : ∀ x₀, ‖T₀ x₀‖ ≤ M₀ * ‖x₀‖) (h₁ : ∀ x₁, ‖T₁ x₁‖ ≤ M₁ * ‖x₁‖) (ht : 0 ≤ t)
    (x : C.inter) : D.jFunctional t (T x) ≤ M₀ * C.jFunctional (t * M₁ / M₀) x := by
  rw [jFunctional_def, jFunctional_def, mul_max_of_nonneg _ _ hM₀.le, hT₀, hT₁]
  exact max_le ((h₀ _).trans (le_max_left _ _)) ((mul_le_mul_of_nonneg_left (h₁ _) ht).trans
    ((by field_simp : t * (M₁ * ‖C.interSnd x‖) = M₀ * (t * M₁ / M₀ * ‖C.interSnd x‖)).le.trans
      (le_max_right _ _)))

/-- For `(X, X)`, `J(t, x; X, X) = max 1 t * ‖x‖`. -/
theorem jFunctional_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (t : ℝ)
    (x : (refl 𝕜 X).inter) : (refl 𝕜 X).jFunctional t x = max 1 t * ‖(refl 𝕜 X).interFst x‖ := by
  have h : (x : X × X).1 = (x : X × X).2 := by simpa using (refl 𝕜 X).mem_inter_iff.1 x.property
  rw [jFunctional_def, interFst_apply, interSnd_apply, ← h, max_mul_of_nonneg _ _ (norm_nonneg _),
    one_mul]
end JFunctional

/-! ### 2. Discrete Dyadic Equivalence of the `K`-Method Norm -/

section DyadicKMethod
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ s t : ℝ} {q : ℝ≥0∞}
/-- For `s > 0`, `t ≥ 0`, and `x ∈ X₀ ∩ X₁`, `K(t, ι_∩(x)) ≤ min 1 (t / s) * J(s, x)`. -/
theorem kFunctional_fstToSum_interFst_le_jFunctional (hs : 0 < s) (ht : 0 ≤ t) (x : C.inter) :
    C.kFunctional t (C.fstToSum (C.interFst x)) ≤ min 1 (t / s) * C.jFunctional s x := by
  rcases le_total 1 (t / s) with h | h
  · rw [min_eq_left h, one_mul]; exact (C.kFunctional_fstToSum_le ht _).trans (le_max_left _ _)
  · rw [min_eq_right h, C.fstToSum_interFst]
    exact (C.kFunctional_sndToSum_le ht _).trans
      ((by field_simp : t * ‖C.interSnd x‖ = (t / s) * (s * ‖C.interSnd x‖)).le.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg ht hs.le)))

/-- For `s > 0` and `x ∈ X₀ ∩ X₁`, `‖ι_∩(x)‖_{X₀ + X₁} ≤ min 1 s⁻¹ * J(s, x)`. -/
theorem norm_fstToSum_interFst_le_jFunctional (hs : 0 < s) (x : C.inter) :
    ‖C.fstToSum (C.interFst x)‖ ≤ min 1 s⁻¹ * C.jFunctional s x := by
  simpa [one_div] using kFunctional_fstToSum_interFst_le_jFunctional hs zero_le_one x

private theorem dyadic_kMethodENorm_bounds (θ : ℝ) (hq : q ≠ 0) (u : C.SumSpace) :
    ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|)) *
        eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
          q Measure.count ≤ C.kMethodENorm θ q u ∧
      C.kMethodENorm θ q u ≤ ENNReal.ofReal (2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ|) *
        eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
          q Measure.count := by
  have hpart : (⋃ m : ℤ, Ico ((2 : ℝ) ^ (m : ℝ)) ((2 : ℝ) ^ ((m : ℝ) + 1))) = Ioi 0 := by
    ext t; simp only [mem_iUnion, mem_Ico, mem_Ioi]
    refine ⟨fun ⟨m, hm, _⟩ ↦ lt_of_lt_of_le (by positivity) hm, fun ht ↦ ?_⟩
    set m : ℤ := ⌊Real.log t / Real.log 2⌋; refine ⟨m, ?_, ?_⟩
    · rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_le_exp]
      exact (le_div_iff₀ (Real.log_pos one_lt_two)).1 (Int.floor_le _)
    · rw [← Real.exp_log ht, Real.rpow_def_of_pos two_pos, mul_comm, Real.exp_lt_exp]
      exact (div_lt_iff₀ (Real.log_pos one_lt_two)).1 (Int.lt_floor_add_one _)
  set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u
  set f : ℝ → ℝ := fun t ↦ t ^ (-θ) * C.kFunctional t u
  have hf : AEStronglyMeasurable f multHaar := aestronglyMeasurable_rpow_neg_mul_kFunctional θ u
  have ha0 (m : ℤ) : 0 ≤ a m := mul_nonneg (by positivity) (kFunctional_nonneg (by positivity))
  have hbds (m : ℤ) {t : ℝ} (ht : t ∈ Ico ((2 : ℝ) ^ (m : ℝ)) ((2 : ℝ) ^ ((m : ℝ) + 1))) :
      ‖(((2 : ℝ) ^ (-|θ|) • a) m)‖ₑ ≤ ‖f t‖ₑ ∧ ‖f t‖ₑ ≤ ‖(((2 * (2 : ℝ) ^ |θ|) • a) m)‖ₑ := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by positivity
    have ht0 : 0 < t := h2m.trans_le ht.1
    set r := t / (2 : ℝ) ^ (m : ℝ); have hr1 : 1 ≤ r := (one_le_div h2m).2 ht.1
    have hr2 : r ≤ 2 := (div_le_iff₀ h2m).2
      (by rw [mul_comm, ← Real.rpow_add_one two_pos.ne']; exact ht.2.le)
    have hr_bds : (2 : ℝ) ^ (-|θ|) ≤ r ^ (-θ) ∧ r ^ (-θ) ≤ (2 : ℝ) ^ |θ| := by
      rcases le_total 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ]
        exact ⟨Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr1) hr2 (neg_nonpos.2 hθ),
          (Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.2 hθ)).trans
            (Real.one_le_rpow one_le_two hθ)⟩
      · rw [abs_of_nonpos hθ, neg_neg]
        exact ⟨(Real.rpow_le_one_of_one_le_of_nonpos one_le_two hθ).trans
            (Real.one_le_rpow hr1 (neg_nonneg.2 hθ)),
          Real.rpow_le_rpow (zero_le_one.trans hr1) hr2 (neg_nonneg.2 hθ)⟩
    have hkU : C.kFunctional t u ≤ 2 * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u :=
      (kFunctional_mono ht0.le ht.2.le u).trans <| (kFunctional_le_max_mul h2m (by positivity)
        u).trans_eq <| by rw [Real.rpow_add_one two_pos.ne', mul_div_cancel_left₀ _ h2m.ne',
          max_eq_right one_le_two]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Real.eNorm_of_nonneg (mul_nonneg (by positivity) (ha0 m)),
      Real.eNorm_of_nonneg (mul_nonneg (by positivity) (ha0 m)),
      Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (kFunctional_nonneg ht0.le))]
    have hpow : t ^ (-θ) = r ^ (-θ) * (2 : ℝ) ^ (-θ * (m : ℝ)) := by
      rw [(div_mul_cancel₀ t h2m.ne').symm, Real.mul_rpow (zero_le_one.trans hr1) h2m.le,
        ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ)]
    rw [hpow]
    exact ⟨ENNReal.ofReal_le_ofReal <| (mul_assoc _ _ _).symm.le.trans <| mul_le_mul
        (mul_le_mul_of_nonneg_right hr_bds.1 (by positivity))
        (kFunctional_mono h2m.le ht.1 u) (kFunctional_nonneg h2m.le) (by positivity),
      ENNReal.ofReal_le_ofReal <| (mul_le_mul (mul_le_mul_of_nonneg_right hr_bds.2 (by positivity))
        hkU (kFunctional_nonneg ht0.le) (by positivity)).trans_eq (by ring)⟩
  have hmeas (m : ℤ) : multHaar (Ico ((2 : ℝ) ^ (m : ℝ)) ((2 : ℝ) ^ ((m : ℝ) + 1))) =
      ENNReal.ofReal (Real.log 2) := by simpa using multHaar_Ico_mul_rpow one_le_two one_pos m 1
  set g₁ : ℤ → ℝ≥0∞ := fun m ↦ ‖(((2 : ℝ) ^ (-|θ|) • a) m)‖ₑ
  set g₂ : ℤ → ℝ≥0∞ := fun m ↦ ‖(((2 * (2 : ℝ) ^ |θ|) • a) m)‖ₑ
  have hmain : ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ * eLpNorm g₁ q Measure.count ≤
        eLpNorm f q multHaar ∧
      eLpNorm f q multHaar ≤
        ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹ * eLpNorm g₂ q Measure.count := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, one_mul, eLpNorm_count_top,
        eLpNorm_count_top, eLpNorm_exponent_top hf]
      refine ⟨iSup_le fun m ↦ ?_, eLpNormEssSup_le_of_ae_eNorm_bound ?_⟩
      · by_contra! hlt; simp only [eNorm_eq_self] at hlt
        exact (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne' (hmeas m ▸ measure_mono_null
          (fun t ht ↦ not_lt.2 (hbds m ht).1) (ae_iff.1 (ae_lt_of_essSup_lt hlt)))
      · filter_upwards [ae_pos_multHaar] with t ht
        have ht_mem : t ∈ Ioi 0 := ht; rw [← hpart, mem_iUnion] at ht_mem
        obtain ⟨m, hm⟩ := ht_mem
        have hsup : g₂ m ≤ ⨆ i : ℤ, ‖g₂ i‖ₑ := by
          simpa only [eNorm_eq_self] using le_iSup (fun i : ℤ ↦ ‖g₂ i‖ₑ) m
        exact (hbds m hm).2.trans hsup
    · have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
      have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ ↦
          Ico ((2 : ℝ) ^ (m : ℝ)) ((2 : ℝ) ^ ((m : ℝ) + 1))) := fun m n hmn ↦ by
        simp only [Function.onFun, Set.Ico_disjoint_Ico]
        rcases lt_or_gt_of_ne hmn with h | h
        · exact (min_le_left _ _).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by exact_mod_cast Int.add_one_le_iff.2 h)).trans (le_max_right _ _))
        · exact (min_le_right _ _).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by exact_mod_cast Int.add_one_le_iff.2 h)).trans (le_max_left _ _))
      rw [eLpNorm_count_eq_tsum hq hq_top, eLpNorm_count_eq_tsum hq hq_top,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hf, one_div,
        ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
        ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
        ← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ)) ae_pos_multHaar, ← hpart,
        lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left]
      refine ⟨ENNReal.rpow_le_rpow (tsum_le_tsum fun m ↦ ?_) (inv_nonneg.2 hr.le),
        ENNReal.rpow_le_rpow (tsum_le_tsum fun m ↦ ?_) (inv_nonneg.2 hr.le)⟩
      · rw [eNorm_eq_self, mul_comm (ENNReal.ofReal _), ← hmeas m, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.rpow_le_rpow (hbds m ht).1 hr.le
      · rw [eNorm_eq_self, mul_comm (ENNReal.ofReal _), ← hmeas m, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ico fun t ht ↦
          ENNReal.rpow_le_rpow (hbds m ht).2 hr.le
  obtain ⟨hL, hU⟩ := hmain
  rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_const_smul,
    Real.eNorm_of_nonneg (by positivity)] at hL hU
  rw [kMethodENorm_def]
  exact ⟨by rwa [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (Real.log_pos one_lt_two).le (by positivity), mul_assoc],
    by rwa [show 2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ| =
        (Real.log 2) ^ q.toReal⁻¹ * (2 * (2 : ℝ) ^ |θ|) by ring,
      ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (Real.log_pos one_lt_two).le (by positivity), mul_assoc]⟩

/-- Lower dyadic `ℓ^q(ℤ)` bound for `C.kMethodENorm θ q u` (`q ≠ 0`). -/
theorem ofReal_mul_eLpNorm_dyadic_le_kMethodENorm (θ : ℝ) (hq : q ≠ 0) (u : C.SumSpace) :
    ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|)) *
        eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
          q Measure.count ≤ C.kMethodENorm θ q u := (dyadic_kMethodENorm_bounds θ hq u).1

/-- Upper dyadic `ℓ^q(ℤ)` bound for `C.kMethodENorm θ q u` (`q ≠ 0`). -/
theorem kMethodENorm_le_ofReal_mul_eLpNorm_dyadic (θ : ℝ) (hq : q ≠ 0) (u : C.SumSpace) :
    C.kMethodENorm θ q u ≤ ENNReal.ofReal (2 * (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ |θ|) *
      eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
        q Measure.count := (dyadic_kMethodENorm_bounds θ hq u).2

/-- For `q ≠ 0`, `u ∈ (X₀, X₁)_{θ, q}` iff `(2 ^ (-m θ) K(2 ^ m, u))_{m ∈ ℤ} ∈ ℓ^q(ℤ)`. -/
theorem mem_kMethod_iff_eLpNorm_dyadic_lt_top (hq : q ≠ 0) {u : C.SumSpace} :
    u ∈ C.kMethod θ q ↔
      eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)
        q Measure.count < ∞ := by
  rw [mem_kMethod_iff]
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun htop ↦ ?_, fun h ↦
    (kMethodENorm_le_ofReal_mul_eLpNorm_dyadic θ hq u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩
  have hle := ofReal_mul_eLpNorm_dyadic_le_kMethodENorm θ hq u
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2
    (mul_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _) (by positivity))).ne'] at hle
  exact h.ne (top_le_iff.1 hle)
end DyadicKMethod

/-- Non-vacuity witness on a nontrivial normed space `X`: `jFunctional` is strictly positive on
nonzero diagonal elements. -/
theorem exists_jFunctional_pos_refl (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] :
    ∃ x : (refl 𝕜 X).inter, 0 < (refl 𝕜 X).jFunctional 1 x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨⟨(v, v), by simp⟩, ?_⟩
  rw [jFunctional_refl, interFst_apply]
  exact mul_pos (lt_max_of_lt_left one_pos) (norm_pos_iff.2 hv)

end TauCeti.CompatibleCouple
