module

public import PaperLib.Probability.ProbabilisticMetric.TNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Exponential–Logarithmic Duality and Canonical Triangular Conorms on `[0, ∞]`

This module constructs the order-reversing homeomorphism `x ↦ -ln x` (`negLogUnit`) and its inverse
`t ↦ exp(-t)` (`expNegUnit`) between `unitInterval` and `ℝ≥0∞`, develops the duality correspondence
`T ↔ T^*` (`tnormDual` and `tconormDual`) between binary operations on `[0, 1]` and `[0, ∞]`,
instantiates the canonical dual triangular conorms `tconormMax`, `tconormAdd`, `tconormLukasiewicz`,
and `tconormDrastic` with their universal bounds and `(LS)`/`(LCS)` strictness properties, and
constructs the ordered-monoid isomorphism `truncAddIsoLukasiewicz : I ≃o ℝ≥0∞` identifying
`(I, ⇑SNorm.lukasiewicz)` with `(ℝ≥0∞, tconormLukasiewicz)`.

## Main declarations

* `ProbabilityTheory.negLogUnit`, `ProbabilityTheory.expNegUnit`,
  `ProbabilityTheory.negLogOrderIso`, `ProbabilityTheory.negLogHomeo`: order-reversing
  homeomorphism between `unitInterval` and `ℝ≥0∞`.
* `ProbabilityTheory.tnormDual`, `ProbabilityTheory.tconormDual`,
  `ProbabilityTheory.isTConorm_tnormDual_iff`, `ProbabilityTheory.continuous_tnormDual_iff`:
  involutive duality `T ↔ T^*` preserving t-norm / t-conorm axioms and joint continuity.
* `ProbabilityTheory.tconormMax`, `ProbabilityTheory.tconormAdd`,
  `ProbabilityTheory.tconormLukasiewicz`, `ProbabilityTheory.tconormDrastic`,
  `ProbabilityTheory.IsTConorm.max_le_and_le_drastic`: canonical t-conorms on `ℝ≥0∞`, universal
  bounds `M^* ≤ L ≤ D^*`, and strictness properties `(LS)` and `(LCS)`.
* `ProbabilityTheory.truncAddIsoLukasiewicz`,
  `ProbabilityTheory.truncAddIsoLukasiewicz_lukasiewicz`: order isomorphism `t ↦ -ln(1 - t)`
  identifying `(I, ⇑SNorm.lukasiewicz)` with `(ℝ≥0∞, tconormLukasiewicz)`.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter OrderDual Set Topology
open scoped unitInterval ENNReal

namespace ProbabilityTheory

/-! ### 1. Exponential–Logarithmic Homeomorphism Between `unitInterval` and `ℝ≥0∞` -/

/-- The order-reversing bijection `x ↦ -ln x` from `unitInterval` to `ℝ≥0∞`, with `0 ↦ ⊤`. -/
def negLogUnit (x : I) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal (-Real.log (x : ℝ))

/-- Definitional unfolding of `negLogUnit`. -/
theorem negLogUnit_def (x : I) :
    negLogUnit x = if x = 0 then ⊤ else ENNReal.ofReal (-Real.log (x : ℝ)) := by rw [negLogUnit]

/-- The order-reversing bijection `t ↦ exp(-t)` from `ℝ≥0∞` to `unitInterval`, with `⊤ ↦ 0`. -/
def expNegUnit (t : ℝ≥0∞) : I :=
  if t = ⊤ then 0
  else ⟨Real.exp (-t.toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- Definitional unfolding of `expNegUnit`. -/
theorem expNegUnit_def (t : ℝ≥0∞) :
    expNegUnit t =
      if t = ⊤ then 0
      else ⟨Real.exp (-t.toReal), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩ := by rw [expNegUnit]

@[simp, grind =]
theorem negLogUnit_zero : negLogUnit 0 = ⊤ := by simp [negLogUnit_def]

@[simp, grind =]
theorem negLogUnit_one : negLogUnit 1 = 0 := by simp [negLogUnit_def]

@[simp, grind =]
theorem expNegUnit_top : expNegUnit ⊤ = 0 := by simp [expNegUnit_def]

@[simp, grind =]
theorem expNegUnit_zero : expNegUnit 0 = 1 := by
  apply Subtype.ext; simp [expNegUnit_def]

theorem negLogUnit_of_ne_zero {x : I} (hx : x ≠ 0) :
    negLogUnit x = ENNReal.ofReal (-Real.log (x : ℝ)) := by rw [negLogUnit_def, ite_eq_right hx]

theorem expNegUnit_of_ne_top {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (expNegUnit t : ℝ) = Real.exp (-t.toReal) := by simp [expNegUnit_def, ht]

theorem negLogUnit_ne_top_iff {x : I} : negLogUnit x ≠ ⊤ ↔ x ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [negLogUnit_of_ne_zero hx, hx]

theorem expNegUnit_ne_zero_iff {t : ℝ≥0∞} : expNegUnit t ≠ 0 ↔ t ≠ ⊤ := by
  by_cases ht : t = ⊤
  · simp [ht]
  · refine ⟨fun _ ↦ ht, fun _ h0 ↦ ?_⟩
    have hval : (expNegUnit t : ℝ) = 0 := congrArg Subtype.val h0
    rw [expNegUnit_of_ne_top ht] at hval
    exact (Real.exp_pos _).ne' hval

@[simp, grind =]
theorem negLogUnit_expNegUnit (t : ℝ≥0∞) : negLogUnit (expNegUnit t) = t := by
  by_cases ht : t = ⊤
  · subst ht; simp
  have hne : expNegUnit t ≠ 0 := expNegUnit_ne_zero_iff.mpr ht
  rw [negLogUnit_of_ne_zero hne, expNegUnit_of_ne_top ht, Real.log_exp, neg_neg,
    ENNReal.ofReal_toReal ht]

@[simp, grind =]
theorem expNegUnit_negLogUnit (x : I) : expNegUnit (negLogUnit x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hne : negLogUnit x ≠ ⊤ := negLogUnit_ne_top_iff.mpr hx
  apply Subtype.ext
  rw [expNegUnit_of_ne_top hne, negLogUnit_of_ne_zero hx]
  have hx_pos : (0 : ℝ) < (x : ℝ) := unitInterval.pos_iff_ne_zero.mpr hx
  have hlog_nonneg : 0 ≤ -Real.log (x : ℝ) :=
      neg_nonneg.mpr (Real.log_nonpos hx_pos.le x.property.2)
  rw [ENNReal.toReal_ofReal hlog_nonneg, neg_neg, Real.exp_log hx_pos]

/-- `negLogUnit` is strictly antitone on `unitInterval`. -/
theorem strictAnti_negLogUnit : StrictAnti negLogUnit := by
  intro x y hxy
  have hy_ne : y ≠ 0 := (unitInterval.nonneg'.trans_lt hxy).ne'
  by_cases hx : x = 0
  · subst hx; rw [negLogUnit_zero]
    exact lt_top_iff_ne_top.mpr (negLogUnit_ne_top_iff.mpr hy_ne)
  · rw [negLogUnit_of_ne_zero hx, negLogUnit_of_ne_zero hy_ne]
    have hx_pos : (0 : ℝ) < (x : ℝ) := unitInterval.pos_iff_ne_zero.mpr hx
    have hy_pos : (0 : ℝ) < (y : ℝ) := unitInterval.pos_iff_ne_zero.mpr hy_ne
    have hlog_lt : Real.log (x : ℝ) < Real.log (y : ℝ) :=
      Real.log_lt_log hx_pos (Subtype.coe_lt_coe.mpr hxy)
    have hneg_pos : 0 < -Real.log (x : ℝ) := by
      have : Real.log (y : ℝ) ≤ 0 := Real.log_nonpos hy_pos.le y.property.2; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hneg_pos).mpr (neg_lt_neg hlog_lt)

/-- `expNegUnit` is strictly antitone on `ℝ≥0∞`. -/
theorem strictAnti_expNegUnit : StrictAnti expNegUnit := by
  intro s t hst
  have hs_ne : s ≠ ⊤ := ne_top_of_lt hst
  by_cases ht : t = ⊤
  · subst ht; rw [expNegUnit_top]
    exact unitInterval.pos_iff_ne_zero.mpr (expNegUnit_ne_zero_iff.mpr hs_ne)
  · rw [← Subtype.coe_lt_coe, expNegUnit_of_ne_top hs_ne, expNegUnit_of_ne_top ht]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (ENNReal.toReal_strict_mono ht hst))

/-- `negLogUnit` bundled as an order isomorphism `I ≃o ℝ≥0∞ᵒᵈ`. -/
def negLogOrderIso : I ≃o ℝ≥0∞ᵒᵈ where
  toFun x := toDual (negLogUnit x)
  invFun t := expNegUnit (ofDual t)
  left_inv := expNegUnit_negLogUnit
  right_inv t := by simp
  map_rel_iff' := fun {a b} ↦ strictAnti_negLogUnit.le_iff_ge (a := b) (b := a)

@[simp]
theorem negLogOrderIso_apply (x : I) : negLogOrderIso x = toDual (negLogUnit x) := by
  rw [negLogOrderIso]; rfl

@[simp]
theorem negLogOrderIso_symm_apply (t : ℝ≥0∞ᵒᵈ) :
    negLogOrderIso.symm t = expNegUnit (ofDual t) := by rw [negLogOrderIso]; rfl

/-- `negLogUnit` bundled as a homeomorphism `I ≃ₜ ℝ≥0∞`. -/
def negLogHomeo : I ≃ₜ ℝ≥0∞ :=
  let _ : OrderTopology I := orderTopology_of_ordConnected (t := Set.Icc (0 : ℝ) 1)
  negLogOrderIso.toHomeomorph.trans
    { toFun := ofDual
      invFun := toDual
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_ofDual
      continuous_invFun := continuous_toDual }

@[simp]
theorem negLogHomeo_apply (x : I) : negLogHomeo x = negLogUnit x := by rw [negLogHomeo]; rfl

@[simp]
theorem negLogHomeo_symm_apply (t : ℝ≥0∞) : negLogHomeo.symm t = expNegUnit t := by
  rw [negLogHomeo]; rfl

/-- `negLogUnit` is continuous. -/
@[continuity, fun_prop]
theorem continuous_negLogUnit : Continuous negLogUnit := negLogHomeo.continuous

/-- `expNegUnit` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expNegUnit : Continuous expNegUnit := negLogHomeo.symm.continuous

/-! ### 2. Duality Correspondence `T ↔ T^*` -/

/-- The dual operation `T^*(x, y) = -ln(T(exp(-x), exp(-y)))` on `ℝ≥0∞` associated with
`T : I → I → I`. -/
def tnormDual (T : I → I → I) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  negLogUnit (T (expNegUnit x) (expNegUnit y))

/-- Definitional unfolding of `tnormDual`. -/
theorem tnormDual_def (T : I → I → I) (x y : ℝ≥0∞) :
    tnormDual T x y = negLogUnit (T (expNegUnit x) (expNegUnit y)) := by rw [tnormDual]

/-- The dual operation `L_*(a, b) = exp(-L(-ln a, -ln b))` on `unitInterval` associated with
`L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞`. -/
def tconormDual (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (a b : I) : I :=
  expNegUnit (L (negLogUnit a) (negLogUnit b))

/-- Definitional unfolding of `tconormDual`. -/
theorem tconormDual_def (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (a b : I) :
    tconormDual L a b = expNegUnit (L (negLogUnit a) (negLogUnit b)) := by rw [tconormDual]

@[simp, grind =]
theorem tconormDual_tnormDual (T : I → I → I) : tconormDual (tnormDual T) = T := by
  ext a b; simp [tconormDual_def, tnormDual_def]

@[simp, grind =]
theorem tnormDual_tconormDual (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : tnormDual (tconormDual L) = L := by
  ext x y; simp [tnormDual_def, tconormDual_def]

/-- Duality correspondence: `tnormDual T` is a t-conorm on `ℝ≥0∞` if and only if `T` is a t-norm
on `unitInterval`. -/
theorem isTConorm_tnormDual_iff {T : I → I → I} : IsTConorm (tnormDual T) ↔ IsTNorm T := by
  constructor
  · intro hL
    have hcomm : ∀ x y : I, T x y = T y x := fun x y ↦ by
      simpa [tnormDual_def] using congrArg expNegUnit (hL.comm (negLogUnit x) (negLogUnit y))
    have hassoc : ∀ x y z : I, T (T x y) z = T x (T y z) := fun x y z ↦ by
      simpa [tnormDual_def] using
        congrArg expNegUnit (hL.assoc (negLogUnit x) (negLogUnit y) (negLogUnit z))
    have hone_mul : ∀ x : I, T 1 x = x := fun x ↦ by
      simpa [tnormDual_def] using congrArg expNegUnit (hL.zero_left (negLogUnit x))
    have hmono : ∀ ⦃a a' b b' : I⦄, a ≤ a' → b ≤ b' → T a b ≤ T a' b' := fun _ _ _ _ ha hb ↦ by
      have h3 := hL.mono (strictAnti_negLogUnit.antitone ha) (strictAnti_negLogUnit.antitone hb)
      simpa [tnormDual_def, strictAnti_negLogUnit.le_iff_ge] using h3
    exact ⟨hassoc, hcomm, hmono, hone_mul⟩
  · intro hT
    exact isTConorm_iff.mpr ⟨fun _ _ _ ↦ by simp [tnormDual_def, hT.assoc],
      fun _ _ ↦ by simp [tnormDual_def, hT.comm],
      fun _ _ _ _ hu hv ↦ strictAnti_negLogUnit.antitone
        (hT.mono (strictAnti_expNegUnit.antitone hu) (strictAnti_expNegUnit.antitone hv)),
      fun _ ↦ by simp [tnormDual_def, hT.one_left]⟩

/-- Duality preserves joint continuity: `tnormDual T` is jointly continuous if and only if `T` is
jointly continuous. -/
theorem continuous_tnormDual_iff {T : I → I → I} :
    Continuous (Function.uncurry (tnormDual T)) ↔ Continuous (Function.uncurry T) := by
  constructor
  · intro hc
    have hEq : Function.uncurry T =
        expNegUnit ∘ Function.uncurry (tnormDual T) ∘ Prod.map negLogUnit negLogUnit := by
      ext ⟨a, b⟩; simp [tnormDual_def]
    rw [hEq]
    exact continuous_expNegUnit.comp
      (hc.comp (continuous_negLogUnit.prodMap continuous_negLogUnit))
  · intro hc
    have hEq : Function.uncurry (tnormDual T) =
        negLogUnit ∘ Function.uncurry T ∘ Prod.map expNegUnit expNegUnit := by
      ext ⟨x, y⟩; exact tnormDual_def T x y
    rw [hEq]
    exact continuous_negLogUnit.comp
      (hc.comp (continuous_expNegUnit.prodMap continuous_expNegUnit))

/-! ### 3. Canonical Triangular Conorms on `ℝ≥0∞` and Universal Bounds -/

/-- The maximum t-conorm `M^*(x, y) = max x y` on `ℝ≥0∞`. -/
def tconormMax (x y : ℝ≥0∞) : ℝ≥0∞ := max x y

/-- Definitional unfolding of `tconormMax`. -/
theorem tconormMax_def (x y : ℝ≥0∞) : tconormMax x y = max x y := by rw [tconormMax]

/-- `tnormDual ⇑TNorm.godel = tconormMax`. -/
@[simp, grind =]
theorem tnormDual_godel : tnormDual ⇑TNorm.godel = tconormMax := by
  ext x y
  simp only [tnormDual_def, TNorm.godel_apply, tconormMax_def]
  exact strictAnti_negLogUnit.antitone.map_min.trans (by simp)

/-- `tconormMax` is a t-conorm on `ℝ≥0∞`. -/
theorem isTConorm_tconormMax : IsTConorm tconormMax := by
  rw [← tnormDual_godel, isTConorm_tnormDual_iff]; exact TNorm.godel.isTNorm

/-- `tconormMax` is jointly continuous. -/
@[continuity, fun_prop]
theorem continuous_tconormMax : Continuous (Function.uncurry tconormMax) := by
  rw [← tnormDual_godel, continuous_tnormDual_iff]; exact TNorm.continuous_godel

/-- `tconormMax` satisfies condition `(LS)`. -/
theorem satisfiesLS_tconormMax : SatisfiesLS tconormMax :=
  satisfiesLS_iff.mpr fun _ _ _ _ hu hv ↦ by
    simp only [tconormMax_def, max_lt_iff]
    exact ⟨lt_max_of_lt_left hu, lt_max_of_lt_right hv⟩

/-- `tconormMax` satisfies condition `(LCS)`. -/
theorem satisfiesLCS_tconormMax : SatisfiesLCS tconormMax := satisfiesLS_tconormMax.satisfiesLCS

/-- The additive t-conorm `Π^*(x, y) = x + y` on `ℝ≥0∞`. -/
def tconormAdd (x y : ℝ≥0∞) : ℝ≥0∞ := x + y

/-- Definitional unfolding of `tconormAdd`. -/
theorem tconormAdd_def (x y : ℝ≥0∞) : tconormAdd x y = x + y := by rw [tconormAdd]

/-- `tnormDual ⇑TNorm.product = tconormAdd`. -/
@[simp, grind =]
theorem tnormDual_product : tnormDual ⇑TNorm.product = tconormAdd := by
  ext x y
  simp only [tnormDual_def, TNorm.product_apply, tconormAdd_def]
  by_cases hx : x = ⊤
  · subst hx; simp
  by_cases hy : y = ⊤
  · subst hy; simp
  have hmul : expNegUnit x * expNegUnit y ≠ 0 :=
    mul_ne_zero (expNegUnit_ne_zero_iff.mpr hx) (expNegUnit_ne_zero_iff.mpr hy)
  rw [negLogUnit_of_ne_zero hmul]
  have hcoe :
      ((expNegUnit x * expNegUnit y : I) : ℝ) = Real.exp (-(x.toReal + y.toReal)) := by
    rw [Set.Icc.coe_mul, expNegUnit_of_ne_top hx, expNegUnit_of_ne_top hy, ← Real.exp_add]
    ring_nf
  rw [hcoe, Real.log_exp, neg_neg, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy]

/-- `tconormAdd` is a t-conorm on `ℝ≥0∞`. -/
theorem isTConorm_tconormAdd : IsTConorm tconormAdd := by
  rw [← tnormDual_product, isTConorm_tnormDual_iff]; exact TNorm.product.isTNorm

/-- `tconormAdd` is jointly continuous. -/
@[continuity, fun_prop]
theorem continuous_tconormAdd : Continuous (Function.uncurry tconormAdd) := by
  rw [← tnormDual_product, continuous_tnormDual_iff]; exact TNorm.continuous_product

/-- `tconormAdd` satisfies condition `(LS)`. -/
theorem satisfiesLS_tconormAdd : SatisfiesLS tconormAdd :=
  satisfiesLS_iff.mpr fun _ _ _ _ hu hv ↦ ENNReal.add_lt_add hu hv

/-- `tconormAdd` satisfies condition `(LCS)`. -/
theorem satisfiesLCS_tconormAdd : SatisfiesLCS tconormAdd := satisfiesLS_tconormAdd.satisfiesLCS

/-- The dual Łukasiewicz t-conorm `W^* = tnormDual ⇑TNorm.lukasiewicz` on `ℝ≥0∞`. -/
def tconormLukasiewicz (x y : ℝ≥0∞) : ℝ≥0∞ := tnormDual ⇑TNorm.lukasiewicz x y

/-- Definitional unfolding of `tconormLukasiewicz`. -/
theorem tconormLukasiewicz_def (x y : ℝ≥0∞) :
    tconormLukasiewicz x y = tnormDual ⇑TNorm.lukasiewicz x y := by rw [tconormLukasiewicz]

/-- Explicit closed form of `tconormLukasiewicz`:
`W^*(x, y) = -ln(e^{-x} + e^{-y} - 1)` when `e^{-x} + e^{-y} > 1`, and `⊤` otherwise. -/
theorem tconormLukasiewicz_eq (x y : ℝ≥0∞) :
    tconormLukasiewicz x y =
      if (1 : ℝ) < (expNegUnit x : ℝ) + (expNegUnit y : ℝ) then
        ENNReal.ofReal (-Real.log ((expNegUnit x : ℝ) + (expNegUnit y : ℝ) - 1))
      else ⊤ := by
  rw [tconormLukasiewicz_def, tnormDual_def]
  by_cases h : (1 : ℝ) < (expNegUnit x : ℝ) + (expNegUnit y : ℝ)
  · have hpos : (0 : ℝ) < (expNegUnit x : ℝ) + (expNegUnit y : ℝ) - 1 := by linarith
    have hne : TNorm.lukasiewicz (expNegUnit x) (expNegUnit y) ≠ 0 := by
      intro h0
      have hval := congrArg Subtype.val h0
      simp only [TNorm.coe_lukasiewicz, max_eq_right hpos.le, Set.Icc.coe_zero] at hval; linarith
    rw [ite_eq_left h, negLogUnit_of_ne_zero hne, TNorm.coe_lukasiewicz, max_eq_right hpos.le]
  · have hle : (expNegUnit x : ℝ) + (expNegUnit y : ℝ) - 1 ≤ 0 := by linarith
    have h0 : TNorm.lukasiewicz (expNegUnit x) (expNegUnit y) = 0 := by
      apply Subtype.ext; simp [TNorm.coe_lukasiewicz, max_eq_left hle]
    rw [ite_eq_right h, h0, negLogUnit_zero]

/-- `tconormLukasiewicz` is a t-conorm on `ℝ≥0∞`. -/
theorem isTConorm_tconormLukasiewicz : IsTConorm tconormLukasiewicz :=
  isTConorm_tnormDual_iff.mpr TNorm.lukasiewicz.isTNorm

/-- `tconormLukasiewicz` is jointly continuous. -/
@[continuity, fun_prop]
theorem continuous_tconormLukasiewicz : Continuous (Function.uncurry tconormLukasiewicz) :=
  continuous_tnormDual_iff.mpr TNorm.continuous_lukasiewicz

/-- `tconormLukasiewicz` satisfies condition `(LCS)`. -/
theorem satisfiesLCS_tconormLukasiewicz : SatisfiesLCS tconormLukasiewicz := by
  rw [satisfiesLCS_iff]
  intro u u' v v' hu hv hfin
  have hW_ne : TNorm.lukasiewicz (expNegUnit u') (expNegUnit v') ≠ 0 :=
    negLogUnit_ne_top_iff.mp hfin.ne
  have hpos' : (0 : ℝ) < (expNegUnit u' : ℝ) + (expNegUnit v' : ℝ) - 1 := by
    by_contra hle; push Not at hle; apply hW_ne; apply Subtype.ext
    simp [TNorm.coe_lukasiewicz, max_eq_left hle]
  have hau : (expNegUnit u' : ℝ) < (expNegUnit u : ℝ) :=
    Subtype.coe_lt_coe.mpr (strictAnti_expNegUnit hu)
  have hbv : (expNegUnit v' : ℝ) < (expNegUnit v : ℝ) :=
    Subtype.coe_lt_coe.mpr (strictAnti_expNegUnit hv)
  have hlt : TNorm.lukasiewicz (expNegUnit u') (expNegUnit v') <
      TNorm.lukasiewicz (expNegUnit u) (expNegUnit v) := by
    rw [← Subtype.coe_lt_coe, TNorm.coe_lukasiewicz, TNorm.coe_lukasiewicz,
      max_eq_right hpos'.le, max_eq_right (by linarith)]
    linarith
  exact strictAnti_negLogUnit hlt

/-- `tconormLukasiewicz` fails condition `(LS)`. -/
theorem not_satisfiesLS_tconormLukasiewicz : ¬ SatisfiesLS tconormLukasiewicz := by
  rw [satisfiesLS_iff]
  intro hLS
  have hlt := hLS (show (1 : ℝ≥0∞) < 2 by norm_num) (show (1 : ℝ≥0∞) < 2 by norm_num)
  have h1top : tconormLukasiewicz 1 1 = ⊤ := by
    rw [tconormLukasiewicz_eq, ite_eq_right]
    intro hgt
    rw [expNegUnit_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one, Real.exp_neg] at hgt
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  rw [h1top] at hlt
  exact not_top_lt hlt

/-- The drastic t-conorm `T_D^*(x, y) = max x y` if `x = 0 ∨ y = 0` and `⊤` otherwise. -/
def tconormDrastic (x y : ℝ≥0∞) : ℝ≥0∞ := if x = 0 ∨ y = 0 then max x y else ⊤

/-- Definitional unfolding of `tconormDrastic`. -/
theorem tconormDrastic_def (x y : ℝ≥0∞) :
    tconormDrastic x y = if x = 0 ∨ y = 0 then max x y else ⊤ := by rw [tconormDrastic]

@[simp]
theorem tconormDrastic_zero_right (x : ℝ≥0∞) : tconormDrastic x 0 = x := by
  simp [tconormDrastic_def]

@[simp]
theorem tconormDrastic_zero_left (x : ℝ≥0∞) : tconormDrastic 0 x = x := by
  simp [tconormDrastic_def]

@[simp]
theorem tconormDrastic_of_ne_zero {x y : ℝ≥0∞} (hx : x ≠ 0) (hy : y ≠ 0) :
    tconormDrastic x y = ⊤ := by simp [tconormDrastic_def, hx, hy]

/-- `tnormDual ⇑TNorm.drastic = tconormDrastic`. -/
@[simp, grind =]
theorem tnormDual_drastic : tnormDual ⇑TNorm.drastic = tconormDrastic := by
  classical
  ext x y
  by_cases hx : x = 0
  · subst hx; simp [tnormDual_def]
  by_cases hy : y = 0
  · subst hy; simp [tnormDual_def]
  have hx' : expNegUnit x ≠ 1 := fun h ↦ hx (by simpa using congrArg negLogUnit h)
  have hy' : expNegUnit y ≠ 1 := fun h ↦ hy (by simpa using congrArg negLogUnit h)
  have hmax : max (expNegUnit x) (expNegUnit y) ≠ 1 :=
    mt unitInterval.max_eq_one_iff.mp (not_or.mpr ⟨hx', hy'⟩)
  simp [tnormDual_def, TNorm.drastic_eq_zero_of_max_ne_one hmax, tconormDrastic_of_ne_zero hx hy]

/-- `tconormDrastic` is a t-conorm on `ℝ≥0∞`. -/
theorem isTConorm_tconormDrastic : IsTConorm tconormDrastic := by
  rw [← tnormDual_drastic, isTConorm_tnormDual_iff]; exact TNorm.drastic.isTNorm

/-- Universal bounds for every t-conorm `L` on `ℝ≥0∞`:
`tconormMax x y ≤ L x y ≤ tconormDrastic x y`. -/
theorem IsTConorm.max_le_and_le_drastic {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (x y : ℝ≥0∞) : tconormMax x y ≤ L x y ∧ L x y ≤ tconormDrastic x y := by
  refine ⟨hL.max_le x y, ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [hL.zero_left, tconormDrastic_zero_left]
  by_cases hy : y = 0
  · subst hy; rw [hL.zero_right, tconormDrastic_zero_right]
  rw [tconormDrastic_of_ne_zero hx hy]; exact le_top

/-! ### 4. Order Isomorphism Between `(I, ⇑SNorm.lukasiewicz)` and `(ℝ≥0∞, tconormLukasiewicz)` -/

/-- De Morgan duality between `SNorm.lukasiewicz` and `TNorm.lukasiewicz`:
`σ (SNorm.lukasiewicz x y) = TNorm.lukasiewicz (σ x) (σ y)`. -/
theorem symm_snormLukasiewicz (x y : I) :
    σ (SNorm.lukasiewicz x y) = TNorm.lukasiewicz (σ x) (σ y) := by
  have h := isDualTSNorm_lukasiewicz x y
  exact (congrArg σ h).trans (unitInterval.symm_symm _)

/-- The order isomorphism `t ↦ -ln(1 - t)` (with `1 ↦ ⊤`) identifying `(I, ⇑SNorm.lukasiewicz)`
with `(ℝ≥0∞, tconormLukasiewicz)`. -/
def truncAddIsoLukasiewicz : I ≃o ℝ≥0∞ where
  toFun t := negLogUnit (σ t)
  invFun s := σ (expNegUnit s)
  left_inv t := by simp
  right_inv s := by simp
  map_rel_iff' := by
    intro a b
    change negLogUnit (σ a) ≤ negLogUnit (σ b) ↔ a ≤ b
    rw [strictAnti_negLogUnit.le_iff_ge, unitInterval.symm_le_symm]

@[simp]
theorem truncAddIsoLukasiewicz_apply (t : I) :
    truncAddIsoLukasiewicz t = negLogUnit (σ t) := by rw [truncAddIsoLukasiewicz]; rfl

@[simp]
theorem truncAddIsoLukasiewicz_symm_apply (s : ℝ≥0∞) :
    truncAddIsoLukasiewicz.symm s = σ (expNegUnit s) := by rw [truncAddIsoLukasiewicz]; rfl

/-- `truncAddIsoLukasiewicz` maps `0` to `0`. -/
theorem truncAddIsoLukasiewicz_zero : truncAddIsoLukasiewicz 0 = 0 := by
  simp [truncAddIsoLukasiewicz_apply]

/-- `truncAddIsoLukasiewicz` maps `1` to `⊤`. -/
theorem truncAddIsoLukasiewicz_one : truncAddIsoLukasiewicz 1 = ⊤ := by
  simp [truncAddIsoLukasiewicz_apply]

/-- `truncAddIsoLukasiewicz` intertwines `⇑SNorm.lukasiewicz` and `tconormLukasiewicz`. -/
theorem truncAddIsoLukasiewicz_lukasiewicz (x y : I) :
    truncAddIsoLukasiewicz (SNorm.lukasiewicz x y) =
      tconormLukasiewicz (truncAddIsoLukasiewicz x) (truncAddIsoLukasiewicz y) := by
  simp only [truncAddIsoLukasiewicz_apply, tconormLukasiewicz_def, tnormDual_def,
    expNegUnit_negLogUnit]
  rw [symm_snormLukasiewicz]

end ProbabilityTheory
