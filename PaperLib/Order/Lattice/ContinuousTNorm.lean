module

public import Mathlib.Algebra.Order.Quantale
public import PaperLib.Logic.Propositional.BasicLogic.TAlgebra
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous Triangular Norms, Ordinal Gluing, and Unit-Interval Quantales

This module develops the bundled carrier `Order.ContinuousTNorm` of jointly continuous triangular
norms on $[0, 1]$, their infinitary order-continuity properties, behavior across idempotent
elements $T(p, p) = p$, binary ordinal gluing `TNorm.ordinalGlue` and
`Order.ContinuousTNorm.ordinalGlue` across interior pivots $0 < p < 1$, and the commutative unital
quantale `Order.TNormQuantale T` associated with any residuated or continuous triangular norm
(established under standard Lean axioms).

## Main declarations

- `TNorm.ordinalGlue`, `TNorm.ordinalGlue_apply_le`, `TNorm.coe_ordinalGlue_le`,
  `TNorm.ordinalGlue_apply_ge`, `TNorm.coe_ordinalGlue_ge`, `TNorm.ordinalGlue_apply_mixed`,
  `TNorm.ordinalGlue_apply_pivot`, `TNorm.continuous_ordinalGlue`: binary ordinal gluing of two
  triangular norms on $[0, p]$ and $[p, 1]$ across an interior pivot $0 < p < 1$, and preservation
  of joint continuity.
- `Order.ContinuousTNorm`, `Order.ContinuousTNorm.ofContinuous`, `Order.ContinuousTNorm.godel`,
  `Order.ContinuousTNorm.product`, `Order.ContinuousTNorm.lukasiewicz`,
  `Order.ContinuousTNorm.ordinalGlue`, `Order.ContinuousTNorm.not_continuous_drastic`: bundled
  continuous triangular norms extending `ResiduatedTNorm`, canonical examples, and non-continuity
  of the drastic t-norm.
- `Order.ContinuousTNorm.mul_sInf`, `Order.ContinuousTNorm.sInf_mul`,
  `Order.ContinuousTNorm.mul_sSup`, `Order.ContinuousTNorm.sSup_mul`,
  `Order.ContinuousTNorm.sInf_Iio_resid`, `Order.ContinuousTNorm.isClosed_idempotent_set`,
  `Order.ContinuousTNorm.mul_eq_left_of_le_idempotent`,
  `Order.ContinuousTNorm.mul_eq_right_of_le_idempotent`,
  `Order.ContinuousTNorm.apply_eq_min_of_idempotent_between`,
  `Order.ContinuousTNorm.apply_eq_min_of_idempotent_mem_Icc`,
  `Order.ContinuousTNorm.resid_eq_of_lt_idempotent_le`: preservation of nonempty infima and
  arbitrary suprema, left-continuity of residuation in its first argument, closedness of the
  idempotent set, and behavior across idempotent elements.
- `Order.TNormQuantale`, `Order.TNormQuantale.equivUnitInterval`,
  `Order.TNormQuantale.homeomorphUnitInterval`, `Order.TNormQuantale.equivTAlgebra`,
  `Order.TNormQuantale.instIsQuantaleResiduated`, `Order.TNormQuantale.instIsQuantaleContinuous`,
  `Order.TNormQuantale.val_rightMulResiduation`, `Order.TNormQuantale.val_leftMulResiduation`:
  canonical commutative unital quantale and compact order-topological monoid on $[0, 1]$.

## References

* Junche Yu, Dexue Zhang, *Continuous [0,1]-lattices and injective [0,1]-approach spaces*,
  arXiv:2102.02939 (2021) (source licensed under CC BY 4.0).
-/

public section

open unitInterval Set.Icc

namespace TNorm

/-! ### Internal residuation supremum and binary ordinal-gluing helpers -/

private lemma resid_mul_sSup {T : TNorm} (hT : T.IsResiduated) (p : unitInterval)
    (A : Set unitInterval) :
    T p (sSup A) = ⨆ a ∈ A, T p a := by
  have hgc : GaloisConnection (T p) (T.resid p) := fun z y ↦ by
    rw [T.comm p z]; exact (hT p y z).symm
  exact hgc.l_sSup

private lemma resid_sSup_mul {T : TNorm} (hT : T.IsResiduated) (A : Set unitInterval)
    (p : unitInterval) :
    T (sSup A) p = ⨆ a ∈ A, T a p := by
  rw [T.comm, resid_mul_sSup hT p A]
  simp_rw [T.comm p]

private noncomputable def ordinalScaleLower (p x : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((x : ℝ) / (p : ℝ))

private noncomputable def ordinalScaleUpper (p x : unitInterval) : unitInterval :=
  σ (ordinalScaleLower (σ p) (σ x))

private lemma coe_ordinalScaleLower_of_le {p x : unitInterval} (hx : x ≤ p) :
    (ordinalScaleLower p x : ℝ) = (x : ℝ) / (p : ℝ) := by
  rw [ordinalScaleLower, Set.coe_projIcc]
  have h1 : min (1 : ℝ) ((x : ℝ) / (p : ℝ)) = (x : ℝ) / (p : ℝ) :=
    min_eq_right (div_le_one_of_le₀ (Subtype.coe_le_coe.mpr hx) p.property.1)
  rw [h1]
  exact max_eq_right (div_nonneg x.property.1 p.property.1)

private lemma ordinalScaleLower_eq_one_of_ge {p x : unitInterval} (hp : 0 < p) (hx : p ≤ x) :
    ordinalScaleLower p x = 1 := by
  have hp' : (0 : ℝ) < p := coe_pos.mpr hp
  apply Subtype.ext
  rw [ordinalScaleLower, Set.coe_projIcc, coe_one]
  have h1 : min (1 : ℝ) ((x : ℝ) / (p : ℝ)) = 1 :=
    min_eq_left ((one_le_div hp').mpr (Subtype.coe_le_coe.mpr hx))
  rw [h1]
  exact max_eq_right zero_le_one

private lemma ordinalScaleLower_one {p : unitInterval} (hp : 0 < p) :
    ordinalScaleLower p 1 = 1 :=
  ordinalScaleLower_eq_one_of_ge hp le_one'

private lemma ordinalScaleUpper_eq_zero_of_le {p x : unitInterval} (hp1 : p < 1) (hx : x ≤ p) :
    ordinalScaleUpper p x = 0 := by
  have hσp : 0 < σ p := by simpa only [symm_one] using symm_lt_symm.mpr hp1
  rw [ordinalScaleUpper, ordinalScaleLower_eq_one_of_ge hσp (symm_le_symm.mpr hx), symm_one]

private lemma coe_ordinalScaleUpper_of_ge {p x : unitInterval} (hp1 : p < 1) (hx : p ≤ x) :
    (ordinalScaleUpper p x : ℝ) = ((x : ℝ) - (p : ℝ)) / (1 - (p : ℝ)) := by
  have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (coe_lt_one.mpr hp1))
  rw [ordinalScaleUpper, coe_symm_eq, coe_ordinalScaleLower_of_le (symm_le_symm.mpr hx),
    coe_symm_eq, coe_symm_eq]
  field_simp [h1p]
  ring

private lemma ordinalScaleUpper_one {p : unitInterval} (hp1 : p < 1) :
    ordinalScaleUpper p 1 = 1 := by
  have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (coe_lt_one.mpr hp1))
  apply Subtype.ext
  rw [coe_ordinalScaleUpper_of_ge hp1 le_one', coe_one, div_self h1p]

private lemma monotone_ordinalScaleLower (p : unitInterval) :
    Monotone (ordinalScaleLower p) := fun _ _ hxy ↦
  Set.monotone_projIcc zero_le_one (div_le_div_of_nonneg_right hxy p.property.1)

private lemma monotone_ordinalScaleUpper (p : unitInterval) :
    Monotone (ordinalScaleUpper p) := fun _ _ hxy ↦
  symm_le_symm.mpr (monotone_ordinalScaleLower (σ p) (symm_le_symm.mpr hxy))

private lemma continuous_ordinalScaleLower (p : unitInterval) :
    Continuous (ordinalScaleLower p) :=
  continuous_projIcc.comp (continuous_subtypeVal.div_const (p : ℝ))

private lemma continuous_ordinalScaleUpper (p : unitInterval) :
    Continuous (ordinalScaleUpper p) :=
  continuous_symm.comp ((continuous_ordinalScaleLower (σ p)).comp continuous_symm)

private lemma convexComb_ordinalScale {p z : unitInterval} (hp0 : 0 < p) (hp1 : p < 1) :
    Set.Icc.convexComb (ordinalScaleUpper p z) (ordinalScaleLower p z) p = z := by
  apply Subtype.ext
  rw [Set.Icc.coe_convexComb]
  rcases le_total z p with hzp | hpz
  · have hp' : (p : ℝ) ≠ 0 := ne_of_gt (coe_pos.mpr hp0)
    rw [ordinalScaleUpper_eq_zero_of_le hp1 hzp, coe_zero, mul_zero, zero_add,
      coe_ordinalScaleLower_of_le hzp, mul_div_cancel₀ _ hp']
  · have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (coe_lt_one.mpr hp1))
    rw [ordinalScaleLower_eq_one_of_ge hp0 hpz, coe_one, mul_one,
      coe_ordinalScaleUpper_of_ge hp1 hpz, mul_div_cancel₀ _ h1p, sub_add_cancel]

private lemma ordinalScale_convexComb {p a b : unitInterval} (hp0 : 0 < p) (hp1 : p < 1)
    (hab : a = 1 ∨ b = 0) :
    ordinalScaleLower p (Set.Icc.convexComb b a p) = a ∧
      ordinalScaleUpper p (Set.Icc.convexComb b a p) = b := by
  rcases hab with rfl | rfl
  · have hge : p ≤ Set.Icc.convexComb b 1 p := by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_convexComb, coe_one, mul_one]
      nlinarith [unitInterval.one_sub_nonneg p, b.property.1]
    refine ⟨ordinalScaleLower_eq_one_of_ge hp0 hge, Subtype.ext ?_⟩
    have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (coe_lt_one.mpr hp1))
    rw [coe_ordinalScaleUpper_of_ge hp1 hge, Set.Icc.coe_convexComb, coe_one, mul_one,
      add_sub_cancel_right, mul_div_cancel_left₀ _ h1p]
  · have hle : Set.Icc.convexComb 0 a p ≤ p := by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_convexComb, coe_zero, mul_zero, zero_add]
      exact mul_le_of_le_one_right p.property.1 a.property.2
    refine ⟨Subtype.ext ?_, ordinalScaleUpper_eq_zero_of_le hp1 hle⟩
    have hp' : (p : ℝ) ≠ 0 := ne_of_gt (coe_pos.mpr hp0)
    rw [coe_ordinalScaleLower_of_le hle, Set.Icc.coe_convexComb, coe_zero, mul_zero, zero_add,
      mul_div_cancel_left₀ _ hp']

private noncomputable def ordinalGlueFun (T₁ T₂ : TNorm) (p x y : unitInterval) : unitInterval :=
  Set.Icc.convexComb
    (T₂ (ordinalScaleUpper p x) (ordinalScaleUpper p y))
    (T₁ (ordinalScaleLower p x) (ordinalScaleLower p y)) p

private lemma ordinalScale_ordinalGlueFun (T₁ T₂ : TNorm) {p : unitInterval}
    (hp0 : 0 < p) (hp1 : p < 1) (x y : unitInterval) :
    ordinalScaleLower p (ordinalGlueFun T₁ T₂ p x y) =
        T₁ (ordinalScaleLower p x) (ordinalScaleLower p y) ∧
      ordinalScaleUpper p (ordinalGlueFun T₁ T₂ p x y) =
        T₂ (ordinalScaleUpper p x) (ordinalScaleUpper p y) := by
  apply ordinalScale_convexComb hp0 hp1
  rcases le_total (min x y) p with hmin | hmin
  · right
    rcases min_le_iff.mp hmin with hxp | hyp
    · rw [ordinalScaleUpper_eq_zero_of_le hp1 hxp, T₂.zero_left]
    · rw [ordinalScaleUpper_eq_zero_of_le hp1 hyp, T₂.zero_right]
  · left
    have hpx : p ≤ x := hmin.trans (min_le_left x y)
    have hpy : p ≤ y := hmin.trans (min_le_right x y)
    rw [ordinalScaleLower_eq_one_of_ge hp0 hpx, ordinalScaleLower_eq_one_of_ge hp0 hpy,
      T₁.one_left]

/-! ### Binary ordinal gluing across an interior pivot -/

/-- Binary ordinal gluing of triangular norms $T_1$ and $T_2$ across an interior pivot
$0 < p < 1$, rescaling $T_1$ linearly onto $[0, p]$, $T_2$ linearly onto $[p, 1]$, and coinciding
with $\min(x, y)$ whenever $x$ and $y$ lie on opposite sides of $p$. -/
noncomputable def ordinalGlue (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) : TNorm where
  toFun := ordinalGlueFun T₁ T₂ p
  assoc' x y z := by
    have hxy := ordinalScale_ordinalGlueFun T₁ T₂ hp0 hp1 x y
    have hyz := ordinalScale_ordinalGlueFun T₁ T₂ hp0 hp1 y z
    set lhs := ordinalGlueFun T₁ T₂ p (ordinalGlueFun T₁ T₂ p x y) z
    set rhs := ordinalGlueFun T₁ T₂ p x (ordinalGlueFun T₁ T₂ p y z)
    have h1 := ordinalScale_ordinalGlueFun T₁ T₂ hp0 hp1 (ordinalGlueFun T₁ T₂ p x y) z
    have h2 := ordinalScale_ordinalGlueFun T₁ T₂ hp0 hp1 x (ordinalGlueFun T₁ T₂ p y z)
    rw [← convexComb_ordinalScale hp0 hp1 (z := lhs),
      ← convexComb_ordinalScale hp0 hp1 (z := rhs),
      h1.1, h1.2, h2.1, h2.2, hxy.1, hxy.2, hyz.1, hyz.2, T₁.assoc, T₂.assoc]
  comm' x y := by
    simp only [ordinalGlueFun, T₁.comm (ordinalScaleLower p x), T₂.comm (ordinalScaleUpper p x)]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    rw [← Subtype.coe_le_coe, ordinalGlueFun, ordinalGlueFun,
      Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
    have hL : (T₁ (ordinalScaleLower p x₁) (ordinalScaleLower p y₁) : ℝ) ≤
        T₁ (ordinalScaleLower p x₂) (ordinalScaleLower p y₂) :=
      T₁.mono (monotone_ordinalScaleLower p hx) (monotone_ordinalScaleLower p hy)
    have hU : (T₂ (ordinalScaleUpper p x₁) (ordinalScaleUpper p y₁) : ℝ) ≤
        T₂ (ordinalScaleUpper p x₂) (ordinalScaleUpper p y₂) :=
      T₂.mono (monotone_ordinalScaleUpper p hx) (monotone_ordinalScaleUpper p hy)
    nlinarith [p.property.1, unitInterval.one_sub_nonneg p]
  one_left' x := by
    rw [ordinalGlueFun, ordinalScaleLower_one hp0, ordinalScaleUpper_one hp1,
      T₁.one_left, T₂.one_left, convexComb_ordinalScale hp0 hp1]

/-- Definitional unfolding of `TNorm.ordinalGlue` on arguments. -/
theorem ordinalGlue_def (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    (x y : unitInterval) :
    ordinalGlue T₁ T₂ p hp0 hp1 x y =
      Set.Icc.convexComb
        (T₂ (σ (Set.projIcc 0 1 zero_le_one ((σ x : ℝ) / (σ p : ℝ))))
          (σ (Set.projIcc 0 1 zero_le_one ((σ y : ℝ) / (σ p : ℝ)))))
        (T₁ (Set.projIcc 0 1 zero_le_one ((x : ℝ) / (p : ℝ)))
          (Set.projIcc 0 1 zero_le_one ((y : ℝ) / (p : ℝ)))) p := by
  rfl

/-- Evaluation of `TNorm.ordinalGlue` on $[0, p]^2$: for $x, y \le p$,
$T(x, y) = p \cdot T_1(x / p, y / p)$. -/
theorem ordinalGlue_apply_le (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    {x y : unitInterval} (hx : x ≤ p) (hy : y ≤ p) :
    ordinalGlue T₁ T₂ p hp0 hp1 x y =
      p * T₁ ⟨(x : ℝ) / (p : ℝ), div_mem x.property.1 p.property.1 hx⟩
        ⟨(y : ℝ) / (p : ℝ), div_mem y.property.1 p.property.1 hy⟩ := by
  apply Subtype.ext
  have hxL : ordinalScaleLower p x = ⟨(x : ℝ) / (p : ℝ), div_mem x.property.1 p.property.1 hx⟩ :=
    Subtype.ext (coe_ordinalScaleLower_of_le hx)
  have hyL : ordinalScaleLower p y = ⟨(y : ℝ) / (p : ℝ), div_mem y.property.1 p.property.1 hy⟩ :=
    Subtype.ext (coe_ordinalScaleLower_of_le hy)
  change (ordinalGlueFun T₁ T₂ p x y : ℝ) = _
  rw [ordinalGlueFun, Set.Icc.coe_convexComb,
    ordinalScaleUpper_eq_zero_of_le hp1 hx, ordinalScaleUpper_eq_zero_of_le hp1 hy,
    T₂.zero_left, coe_zero, mul_zero, zero_add, hxL, hyL, coe_mul]

/-- Real-valued formula for `TNorm.ordinalGlue` on $[0, p]^2$. -/
theorem coe_ordinalGlue_le (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    {x y : unitInterval} (hx : x ≤ p) (hy : y ≤ p) :
    (ordinalGlue T₁ T₂ p hp0 hp1 x y : ℝ) =
      (p : ℝ) * (T₁ ⟨(x : ℝ) / (p : ℝ), div_mem x.property.1 p.property.1 hx⟩
        ⟨(y : ℝ) / (p : ℝ), div_mem y.property.1 p.property.1 hy⟩ : ℝ) := by
  rw [ordinalGlue_apply_le T₁ T₂ p hp0 hp1 hx hy, coe_mul]

/-- Evaluation of `TNorm.ordinalGlue` on $[p, 1]^2$: for $p \le x, y$, `ordinalGlue` rescales
$T_2$ linearly onto $[p, 1]$ via `Set.Icc.convexComb p 1`. -/
theorem ordinalGlue_apply_ge (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    {x y : unitInterval} (hx : p ≤ x) (hy : p ≤ y) :
    ordinalGlue T₁ T₂ p hp0 hp1 x y =
      Set.Icc.convexComb p 1
        (T₂ ⟨((x : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
            div_mem (sub_nonneg.mpr hx) (unitInterval.one_sub_nonneg p)
              (sub_le_sub_right x.property.2 _)⟩
          ⟨((y : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
            div_mem (sub_nonneg.mpr hy) (unitInterval.one_sub_nonneg p)
              (sub_le_sub_right y.property.2 _)⟩) := by
  apply Subtype.ext
  have hxU : ordinalScaleUpper p x =
      ⟨((x : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
        div_mem (sub_nonneg.mpr hx) (unitInterval.one_sub_nonneg p)
          (sub_le_sub_right x.property.2 _)⟩ :=
    Subtype.ext (coe_ordinalScaleUpper_of_ge hp1 hx)
  have hyU : ordinalScaleUpper p y =
      ⟨((y : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
        div_mem (sub_nonneg.mpr hy) (unitInterval.one_sub_nonneg p)
          (sub_le_sub_right y.property.2 _)⟩ :=
    Subtype.ext (coe_ordinalScaleUpper_of_ge hp1 hy)
  change (ordinalGlueFun T₁ T₂ p x y : ℝ) = _
  rw [ordinalGlueFun, Set.Icc.coe_convexComb, Set.Icc.coe_convexComb,
    ordinalScaleLower_eq_one_of_ge hp0 hx, ordinalScaleLower_eq_one_of_ge hp0 hy,
    T₁.one_left, coe_one, hxU, hyU]
  ring

/-- Real-valued formula for `TNorm.ordinalGlue` on $[p, 1]^2$:
$p + (1 - p) \cdot T_2((x - p) / (1 - p), (y - p) / (1 - p))$. -/
theorem coe_ordinalGlue_ge (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    {x y : unitInterval} (hx : p ≤ x) (hy : p ≤ y) :
    (ordinalGlue T₁ T₂ p hp0 hp1 x y : ℝ) =
      (p : ℝ) + (1 - (p : ℝ)) *
        (T₂ ⟨((x : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
            div_mem (sub_nonneg.mpr hx) (unitInterval.one_sub_nonneg p)
              (sub_le_sub_right x.property.2 _)⟩
          ⟨((y : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
            div_mem (sub_nonneg.mpr hy) (unitInterval.one_sub_nonneg p)
              (sub_le_sub_right y.property.2 _)⟩ : ℝ) := by
  rw [ordinalGlue_apply_ge T₁ T₂ p hp0 hp1 hx hy, Set.Icc.coe_convexComb, coe_one]
  ring

/-- Evaluation of `TNorm.ordinalGlue` across the pivot $p$: whenever
$\min(x, y) \le p \le \max(x, y)$, `ordinalGlue T₁ T₂ p hp0 hp1 x y = min x y`. -/
theorem ordinalGlue_apply_mixed (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1)
    {x y : unitInterval} (hmin : min x y ≤ p) (hmax : p ≤ max x y) :
    ordinalGlue T₁ T₂ p hp0 hp1 x y = min x y := by
  have aux : ∀ {u v : unitInterval}, u ≤ p → p ≤ v →
      ordinalGlue T₁ T₂ p hp0 hp1 u v = u := fun {u v} hup hpv ↦ by
    change ordinalGlueFun T₁ T₂ p u v = u
    rw [ordinalGlueFun,
      ordinalScaleUpper_eq_zero_of_le hp1 hup, T₂.zero_left,
      ordinalScaleLower_eq_one_of_ge hp0 hpv, T₁.one_right]
    rw [← ordinalScaleUpper_eq_zero_of_le hp1 hup]
    exact convexComb_ordinalScale hp0 hp1
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    exact aux (by rwa [min_eq_left hxy] at hmin) (by rwa [max_eq_right hxy] at hmax)
  · rw [(ordinalGlue T₁ T₂ p hp0 hp1).comm, min_eq_right hyx]
    exact aux (by rwa [min_eq_right hyx] at hmin) (by rwa [max_eq_left hyx] at hmax)

/-- Evaluating `TNorm.ordinalGlue` diagonally at the pivot $p$ returns $p$. -/
@[simp, grind =]
theorem ordinalGlue_apply_pivot (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    ordinalGlue T₁ T₂ p hp0 hp1 p p = p := by
  rw [ordinalGlue_apply_mixed T₁ T₂ p hp0 hp1 (min_le_left p p) (le_max_left p p), min_self]

/-- The binary ordinal gluing of two continuous triangular norms is jointly continuous on
$[0, 1] \times [0, 1]$. -/
theorem continuous_ordinalGlue {T₁ T₂ : TNorm}
    (hT₁ : Continuous fun p : unitInterval × unitInterval ↦ T₁ p.1 p.2)
    (hT₂ : Continuous fun p : unitInterval × unitInterval ↦ T₂ p.1 p.2)
    (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous fun q : unitInterval × unitInterval ↦
      ordinalGlue T₁ T₂ p hp0 hp1 q.1 q.2 := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have hcL : Continuous fun q : unitInterval × unitInterval ↦
      (T₁ (ordinalScaleLower p q.1) (ordinalScaleLower p q.2) : ℝ) :=
    continuous_subtypeVal.comp <| hT₁.comp <|
      ((continuous_ordinalScaleLower p).comp continuous_fst).prodMk
        ((continuous_ordinalScaleLower p).comp continuous_snd)
  have hcU : Continuous fun q : unitInterval × unitInterval ↦
      (T₂ (ordinalScaleUpper p q.1) (ordinalScaleUpper p q.2) : ℝ) :=
    continuous_subtypeVal.comp <| hT₂.comp <|
      ((continuous_ordinalScaleUpper p).comp continuous_fst).prodMk
        ((continuous_ordinalScaleUpper p).comp continuous_snd)
  change Continuous fun q : unitInterval × unitInterval ↦
    (1 - (p : ℝ)) * (T₂ (ordinalScaleUpper p q.1) (ordinalScaleUpper p q.2) : ℝ) +
      (p : ℝ) * (T₁ (ordinalScaleLower p q.1) (ordinalScaleLower p q.2) : ℝ)
  exact (continuous_const.mul hcU).add (continuous_const.mul hcL)

end TNorm

namespace Order

/-! ### Bundled continuous triangular norms -/

/-- Bundled structure of a jointly continuous triangular norm on $[0, 1]$, extending
`ResiduatedTNorm`. -/
structure ContinuousTNorm extends ResiduatedTNorm where
  /-- Joint continuity of the underlying triangular norm on $[0, 1] \times [0, 1]$. -/
  continuous' : Continuous fun p : unitInterval × unitInterval ↦ toTNorm p.1 p.2

namespace ContinuousTNorm

/-- Underlying curried binary operation on $[0, 1]$ of a bundled continuous triangular norm. -/
@[expose, coe]
def coeFn (T : ContinuousTNorm) : unitInterval → unitInterval → unitInterval :=
  T.toTNorm

/-- Definitional unfolding of `Order.ContinuousTNorm.coeFn`. -/
theorem coeFn_def (T : ContinuousTNorm) : T.coeFn = ⇑T.toTNorm := by rfl

/-- Coercion of `Order.ContinuousTNorm` to a binary operation on $[0, 1]$. -/
instance instCoeFun :
    CoeFun ContinuousTNorm (fun _ ↦ unitInterval → unitInterval → unitInterval) where
  coe := coeFn

/-- Coercion of `toResiduatedTNorm` agrees with coercion of `Order.ContinuousTNorm`. -/
@[simp, grind =]
theorem coe_toResiduatedTNorm (T : ContinuousTNorm) : ⇑T.toResiduatedTNorm = ⇑T := by rfl

/-- Coercion of `toTNorm` agrees with coercion of `Order.ContinuousTNorm`. -/
theorem coe_toTNorm (T : ContinuousTNorm) : ⇑T.toTNorm = ⇑T := by rfl

/-- Two bundled continuous triangular norms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {T₁ T₂ : ContinuousTNorm} (h : ∀ x y, T₁ x y = T₂ x y) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; exact ResiduatedTNorm.ext h

/-- Pointwise partial order on `Order.ContinuousTNorm`. -/
instance instPartialOrder : PartialOrder ContinuousTNorm where
  le T₁ T₂ := ∀ x y, T₁ x y ≤ T₂ x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := le_trans (h₁₂ x y) (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- Pointwise dominance characterization of `≤` on `Order.ContinuousTNorm`. -/
theorem le_def {T₁ T₂ : ContinuousTNorm} : T₁ ≤ T₂ ↔ ∀ x y, T₁ x y ≤ T₂ x y := by rfl

/-- Forgetful projection to `ResiduatedTNorm` preserves and reflects the pointwise order. -/
@[simp, grind =]
theorem toResiduatedTNorm_le_toResiduatedTNorm_iff {T₁ T₂ : ContinuousTNorm} :
    T₁.toResiduatedTNorm ≤ T₂.toResiduatedTNorm ↔ T₁ ≤ T₂ := by rfl

/-- Forgetful projection to `TNorm` preserves and reflects the pointwise order. -/
theorem toTNorm_le_toTNorm_iff {T₁ T₂ : ContinuousTNorm} :
    T₁.toTNorm ≤ T₂.toTNorm ↔ T₁ ≤ T₂ := by rfl

/-- Joint continuity of a bundled `Order.ContinuousTNorm` on $[0, 1] \times [0, 1]$. -/
theorem continuous (T : ContinuousTNorm) :
    Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2 := T.continuous'

/-- Left-section continuity $x \mapsto T(x, y)$ of a bundled continuous triangular norm. -/
theorem continuous_left (T : ContinuousTNorm) (y : unitInterval) :
    Continuous fun x : unitInterval ↦ T x y :=
  T.continuous.comp (continuous_id.prodMk continuous_const)

/-- Right-section continuity $y \mapsto T(x, y)$ of a bundled continuous triangular norm. -/
theorem continuous_right (T : ContinuousTNorm) (x : unitInterval) :
    Continuous fun y : unitInterval ↦ T x y :=
  T.continuous.comp (continuous_const.prodMk continuous_id)

/-- Every `Order.ContinuousTNorm` satisfies `TNorm.IsResiduated`. -/
theorem isResiduated (T : ContinuousTNorm) : T.toTNorm.IsResiduated :=
  T.toResiduatedTNorm.isResiduated

/-- Construct an `Order.ContinuousTNorm` from a `TNorm` and a proof of joint continuity on
$[0, 1] \times [0, 1]$. -/
@[expose]
def ofContinuous (T : TNorm)
    (hT : Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2) : ContinuousTNorm where
  toResiduatedTNorm := ResiduatedTNorm.ofIsResiduated T (T.isResiduated_of_continuous hT)
  continuous' := hT

/-- Definitional unfolding of `Order.ContinuousTNorm.ofContinuous`. -/
theorem ofContinuous_def (T : TNorm)
    (hT : Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2) :
    ofContinuous T hT =
      ⟨ResiduatedTNorm.ofIsResiduated T (T.isResiduated_of_continuous hT), hT⟩ := by
  rfl

/-- Underlying `ResiduatedTNorm` of `Order.ContinuousTNorm.ofContinuous`. -/
@[simp, grind =]
theorem ofContinuous_toResiduatedTNorm (T : TNorm)
    (hT : Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2) :
    (ofContinuous T hT).toResiduatedTNorm =
      ResiduatedTNorm.ofIsResiduated T (T.isResiduated_of_continuous hT) := by
  rfl

/-- Underlying `TNorm` of `Order.ContinuousTNorm.ofContinuous`. -/
theorem ofContinuous_toTNorm (T : TNorm)
    (hT : Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2) :
    (ofContinuous T hT).toTNorm = T := by
  rfl

/-- Pointwise evaluation of `Order.ContinuousTNorm.ofContinuous`. -/
@[simp, grind =]
theorem ofContinuous_apply (T : TNorm)
    (hT : Continuous fun p : unitInterval × unitInterval ↦ T p.1 p.2) (x y : unitInterval) :
    ofContinuous T hT x y = T x y := by
  rfl

/-- Residuated implication operation associated with a bundled `Order.ContinuousTNorm`. -/
@[expose]
noncomputable def resid (T : ContinuousTNorm) (x y : unitInterval) : unitInterval :=
  T.toTNorm.resid x y

/-- Definitional unfolding of `Order.ContinuousTNorm.resid`. -/
theorem resid_def (T : ContinuousTNorm) (x y : unitInterval) :
    T.resid x y = T.toTNorm.resid x y := by rfl

/-- Pointwise formula for `Order.ContinuousTNorm.resid` in terms of `TNorm.resid`. -/
@[simp, grind =]
theorem resid_apply (T : ContinuousTNorm) (x y : unitInterval) :
    T.resid x y = T.toTNorm.resid x y := by rfl

/-- Galois adjunction for a bundled `Order.ContinuousTNorm`:
$z \le R_T(x, y) \iff T(z, x) \le y$. -/
theorem le_resid_iff (T : ContinuousTNorm) (x y z : unitInterval) :
    z ≤ T.resid x y ↔ T z x ≤ y :=
  T.le_resid_iff' x y z

/-- Divisibility law for any bundled `Order.ContinuousTNorm`: $\min(x, y) = T(x, R_T(x, y))$. -/
theorem min_eq_mul_resid (T : ContinuousTNorm) (x y : unitInterval) :
    min x y = T x (T.resid x y) :=
  T.toTNorm.min_eq_mul_resid T.continuous x y

/-! ### Infinitary distributivity and idempotent structure on `Order.ContinuousTNorm` -/

/-- Right multiplication under a continuous triangular norm preserves nonempty subset infima:
$T(p, \inf A) = \inf_{a \in A} T(p, a)$. -/
theorem mul_sInf (T : ContinuousTNorm) (p : unitInterval) {A : Set unitInterval} (hA : A.Nonempty) :
    T p (sInf A) = ⨅ a ∈ A, T p a := by
  have hord : RightOrdContinuous (T p) :=
    (T.toTNorm.mono_right p).rightOrdContinuous fun _ ↦ (T.continuous_right p).continuousWithinAt
  exact (hord.map_sInf' hA).trans sInf_image

/-- Left multiplication under a continuous triangular norm preserves nonempty subset infima:
$T(\inf A, p) = \inf_{a \in A} T(a, p)$. -/
theorem sInf_mul (T : ContinuousTNorm) {A : Set unitInterval} (hA : A.Nonempty) (p : unitInterval) :
    T (sInf A) p = ⨅ a ∈ A, T a p := by
  rw [← coe_toTNorm, T.toTNorm.comm, coe_toTNorm, T.mul_sInf p hA]
  simp_rw [← coe_toTNorm, T.toTNorm.comm p]

/-- Right multiplication under a continuous triangular norm preserves arbitrary subset suprema:
$T(p, \sup A) = \sup_{a \in A} T(p, a)$. -/
theorem mul_sSup (T : ContinuousTNorm) (p : unitInterval) (A : Set unitInterval) :
    T p (sSup A) = ⨆ a ∈ A, T p a :=
  TNorm.resid_mul_sSup T.isResiduated p A

/-- Left multiplication under a continuous triangular norm preserves arbitrary subset suprema:
$T(\sup A, p) = \sup_{a \in A} T(a, p)$. -/
theorem sSup_mul (T : ContinuousTNorm) (A : Set unitInterval) (p : unitInterval) :
    T (sSup A) p = ⨆ a ∈ A, T a p :=
  TNorm.resid_sSup_mul T.isResiduated A p

/-- Left-continuity of residuation in its first argument for any continuous triangular norm: for
$p, y \in [0, 1]$, $\inf_{q < p} R_T(q, y) = R_T(p, y)$. -/
theorem sInf_Iio_resid (T : ContinuousTNorm) (p y : unitInterval) :
    (⨅ q ∈ Set.Iio p, T.resid q y) = T.resid p y := by
  set w := ⨅ q ∈ Set.Iio p, T.toTNorm.resid q y
  change w = T.toTNorm.resid p y
  apply le_antisymm
  · rw [T.isResiduated p y w]
    have hp_eq : p = sSup (Set.Iio p) := by
      refine le_antisymm ?_ (sSup_le fun _ hq ↦ hq.le)
      by_contra hlt
      obtain ⟨m, hm1, hm2⟩ := exists_between (lt_of_not_ge hlt)
      exact hm1.not_ge (le_sSup hm2)
    have hwp : T.toTNorm w p = ⨆ q ∈ Set.Iio p, T.toTNorm w q := by
      calc
        T.toTNorm w p = T.toTNorm w (sSup (Set.Iio p)) := congrArg (T.toTNorm w) hp_eq
        _ = ⨆ q ∈ Set.Iio p, T.toTNorm w q := TNorm.resid_mul_sSup T.isResiduated w (Set.Iio p)
    rw [hwp]
    exact iSup₂_le fun q hq ↦ (T.isResiduated q y w).mp (iInf₂_le q hq)
  · exact le_iInf₂ fun q hq ↦
      (T.isResiduated q y _).mpr ((T.toTNorm.mono le_rfl hq.le).trans
        (T.isResiduated.resid_mul_le p y))

/-- For any continuous triangular norm $T$, the idempotent set $\{p \mid T(p, p) = p\}$ is closed
in $[0, 1]$. -/
theorem isClosed_idempotent_set (T : ContinuousTNorm) :
    IsClosed {p : unitInterval | T p p = p} :=
  isClosed_eq (T.continuous.comp (continuous_id.prodMk continuous_id)) continuous_id

/-- If $T$ is a continuous triangular norm and $q$ is idempotent ($T(q, q) = q$), then $q$ acts as
a right neutral element on $[0, q]$: $T(x, q) = x$ for all $x \le q$. -/
theorem mul_eq_left_of_le_idempotent (T : ContinuousTNorm) {q x : unitInterval} (hq : T q q = q)
    (hx : x ≤ q) :
    T x q = x := by
  have hx_mem : x ∈ Set.Icc (T 0 q) (T q q) := by
    rw [← coe_toTNorm, T.toTNorm.zero_left, coe_toTNorm, hq]
    exact ⟨nonneg', hx⟩
  obtain ⟨z, -, hzx⟩ :=
    intermediate_value_Icc (nonneg' : (0 : unitInterval) ≤ q) (T.continuous_left q).continuousOn
      hx_mem
  dsimp only at hzx
  calc
    T x q = T (T z q) q := by rw [← hzx]
    _ = T z (T q q) := T.toTNorm.assoc z q q
    _ = T z q := by rw [hq]
    _ = x := hzx

/-- If $T$ is a continuous triangular norm and $q$ is idempotent ($T(q, q) = q$), then $q$ acts as
a left neutral element on $[0, q]$: $T(q, x) = x$ for all $x \le q$. -/
theorem mul_eq_right_of_le_idempotent (T : ContinuousTNorm) {q x : unitInterval} (hq : T q q = q)
    (hx : x ≤ q) :
    T q x = x := by
  rw [← coe_toTNorm, T.toTNorm.comm]
  exact T.mul_eq_left_of_le_idempotent hq hx

/-- If $T$ is a continuous triangular norm and $p$ is idempotent ($T(p, p) = p$) with
$x \le p \le y$, then $T(x, y) = \min(x, y)$. -/
theorem apply_eq_min_of_idempotent_between (T : ContinuousTNorm) {p x y : unitInterval}
    (hp : T p p = p) (hxp : x ≤ p) (hpy : p ≤ y) :
    T x y = min x y := by
  rw [min_eq_left (hxp.trans hpy)]
  apply le_antisymm (T.toTNorm.le_left x y)
  calc
    x = T x p := (T.mul_eq_left_of_le_idempotent hp hxp).symm
    _ ≤ T x y := T.toTNorm.mono le_rfl hpy

/-- Symmetric form: if $T$ is a continuous triangular norm and an idempotent element $p$ lies in
$[\min(x, y), \max(x, y)]$, then $T(x, y) = \min(x, y)$. -/
theorem apply_eq_min_of_idempotent_mem_Icc (T : ContinuousTNorm) {p x y : unitInterval}
    (hp : T p p = p) (hmin : min x y ≤ p) (hmax : p ≤ max x y) :
    T x y = min x y := by
  rcases le_total x y with hxy | hyx
  · exact T.apply_eq_min_of_idempotent_between hp
      (by rwa [min_eq_left hxy] at hmin) (by rwa [max_eq_right hxy] at hmax)
  · rw [← coe_toTNorm, T.toTNorm.comm, min_comm]
    exact T.apply_eq_min_of_idempotent_between hp
      (by rwa [min_eq_right hyx] at hmin) (by rwa [max_eq_left hyx] at hmax)

/-- Residuation across an idempotent element of a continuous triangular norm: if $T(p, p) = p$ and
$x < p \le y$, then $R_T(y, x) = x$. -/
theorem resid_eq_of_lt_idempotent_le (T : ContinuousTNorm) {p x y : unitInterval} (hp : T p p = p)
    (hxp : x < p) (hpy : p ≤ y) :
    T.resid y x = x := by
  apply le_antisymm
  · rcases le_or_gt p (T.resid y x) with hpz | hzp
    · exact absurd
        ((hp.symm.trans_le (T.toTNorm.mono hpz hpy)).trans (T.isResiduated.resid_mul_le y x))
        hxp.not_ge
    · have heq : T (T.resid y x) y = T.resid y x :=
        (T.apply_eq_min_of_idempotent_between hp hzp.le hpy).trans
          (min_eq_left (hzp.le.trans hpy))
      exact heq ▸ T.isResiduated.resid_mul_le y x
  · exact (T.isResiduated y x x).mpr (T.toTNorm.le_left x y)

/-! ### Canonical bundled continuous triangular norms -/

/-- Bundled Gödel (minimum) continuous triangular norm. -/
@[expose]
def godel : ContinuousTNorm := ofContinuous TNorm.godel TNorm.continuous_godel

/-- Definitional unfolding of `Order.ContinuousTNorm.godel`. -/
theorem godel_def : godel = ofContinuous TNorm.godel TNorm.continuous_godel := by rfl

/-- Underlying `TNorm` of `Order.ContinuousTNorm.godel`. -/
@[simp, grind =]
theorem godel_toTNorm : godel.toTNorm = TNorm.godel := by rfl

/-- Pointwise evaluation of `Order.ContinuousTNorm.godel`. -/
@[simp, grind =]
theorem godel_apply (x y : unitInterval) : godel x y = min x y := by rfl

/-- Bundled product continuous triangular norm. -/
@[expose]
def product : ContinuousTNorm := ofContinuous TNorm.product TNorm.continuous_product

/-- Definitional unfolding of `Order.ContinuousTNorm.product`. -/
theorem product_def : product = ofContinuous TNorm.product TNorm.continuous_product := by rfl

/-- Underlying `TNorm` of `Order.ContinuousTNorm.product`. -/
@[simp, grind =]
theorem product_toTNorm : product.toTNorm = TNorm.product := by rfl

/-- Pointwise evaluation of `Order.ContinuousTNorm.product`. -/
@[simp, grind =]
theorem product_apply (x y : unitInterval) : product x y = x * y := by rfl

/-- Bundled Łukasiewicz continuous triangular norm. -/
@[expose]
def lukasiewicz : ContinuousTNorm :=
  ofContinuous TNorm.lukasiewicz TNorm.continuous_lukasiewicz

/-- Definitional unfolding of `Order.ContinuousTNorm.lukasiewicz`. -/
theorem lukasiewicz_def :
    lukasiewicz = ofContinuous TNorm.lukasiewicz TNorm.continuous_lukasiewicz := by rfl

/-- Underlying `TNorm` of `Order.ContinuousTNorm.lukasiewicz`. -/
@[simp, grind =]
theorem lukasiewicz_toTNorm : lukasiewicz.toTNorm = TNorm.lukasiewicz := by rfl

/-- Real-valued formula for `Order.ContinuousTNorm.lukasiewicz`. -/
@[simp, grind =]
theorem coe_lukasiewicz (x y : unitInterval) :
    (lukasiewicz x y : ℝ) = max 0 ((x : ℝ) + (y : ℝ) - 1) := by rfl

/-- Binary ordinal gluing of two bundled continuous triangular norms across an interior pivot
$0 < p < 1$. -/
@[expose]
noncomputable def ordinalGlue (T₁ T₂ : ContinuousTNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) : ContinuousTNorm :=
  ofContinuous (TNorm.ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1)
    (TNorm.continuous_ordinalGlue T₁.continuous' T₂.continuous' p hp0 hp1)

/-- Definitional unfolding of `Order.ContinuousTNorm.ordinalGlue`. -/
theorem ordinalGlue_def (T₁ T₂ : ContinuousTNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    ordinalGlue T₁ T₂ p hp0 hp1 =
      ofContinuous (TNorm.ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1)
        (TNorm.continuous_ordinalGlue T₁.continuous' T₂.continuous' p hp0 hp1) := by rfl

/-- Underlying `TNorm` of `Order.ContinuousTNorm.ordinalGlue`. -/
@[simp, grind =]
theorem ordinalGlue_toTNorm (T₁ T₂ : ContinuousTNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (ordinalGlue T₁ T₂ p hp0 hp1).toTNorm =
      TNorm.ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1 := by rfl

/-- Pointwise evaluation of `Order.ContinuousTNorm.ordinalGlue`. -/
@[simp, grind =]
theorem ordinalGlue_apply (T₁ T₂ : ContinuousTNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) (x y : unitInterval) :
    ordinalGlue T₁ T₂ p hp0 hp1 x y =
      TNorm.ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1 x y := by rfl

/-- `Order.ContinuousTNorm` is nontrivial, witnessed by Łukasiewicz and Gödel t-norms at
$1 / 2$. -/
instance instNontrivial : Nontrivial ContinuousTNorm where
  exists_pair_ne := ⟨lukasiewicz, godel, fun h ↦ by
    have hval : (lukasiewicz halfUnitInterval halfUnitInterval : ℝ) =
        (godel halfUnitInterval halfUnitInterval : ℝ) := by rw [h]
    rw [coe_lukasiewicz, godel_apply, min_self, coe_halfUnitInterval] at hval
    norm_num at hval⟩

/-- The drastic triangular norm `TNorm.drastic` is not jointly continuous on $[0, 1]^2$, since
every continuous t-norm is residuated while `TNorm.drastic` is not residuated. -/
theorem not_continuous_drastic :
    ¬ Continuous fun p : unitInterval × unitInterval ↦ TNorm.drastic p.1 p.2 :=
  fun hc ↦ TNorm.not_isResiduated_drastic (TNorm.isResiduated_of_continuous TNorm.drastic hc)

end ContinuousTNorm

/-! ### Unit-interval quantale carrier -/

/-- Canonical quantale carrier on the real unit interval $[0, 1]$ tagged by a triangular norm
`T : TNorm`, equipped with the complete linear order and compact order topology of `unitInterval`
and commutative monoid multiplication induced by `T`. -/
@[ext]
structure TNormQuantale (T : TNorm) where
  /-- Underlying element of the real unit interval $[0, 1]$. -/
  val : unitInterval

/-- Abbreviation for the unit-interval quantale associated with a bundled `ContinuousTNorm`. -/
abbrev ContinuousTNorm.Quantale (T : ContinuousTNorm) : Type := TNormQuantale T.toTNorm

namespace TNormQuantale

section General

variable {T : TNorm}

/-- Commutative monoid structure on `Order.TNormQuantale T` with multiplication induced by `T`
and identity element `1`. -/
instance instCommMonoid : CommMonoid (TNormQuantale T) where
  mul a b := ⟨T a.val b.val⟩
  mul_assoc a b c := TNormQuantale.ext (T.assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := TNormQuantale.ext (T.one_left a.val)
  mul_one a := TNormQuantale.ext (T.one_right a.val)
  mul_comm a b := TNormQuantale.ext (T.comm a.val b.val)

/-- Complete linear order structure on `Order.TNormQuantale T` inherited directly from
`unitInterval`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder (TNormQuantale T) :=
  let lo : LinearOrder (TNormQuantale T) :=
    { le a b := a.val ≤ b.val
      lt a b := a.val < b.val
      le_refl a := le_refl a.val
      le_trans a b c h₁ h₂ := le_trans (a := a.val) (b := b.val) (c := c.val) h₁ h₂
      lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
      le_antisymm a b h₁ h₂ := TNormQuantale.ext (le_antisymm (a := a.val) (b := b.val) h₁ h₂)
      min a b := ⟨min a.val b.val⟩
      max a b := ⟨max a.val b.val⟩
      min_def a b := by
        split_ifs with h
        · exact TNormQuantale.ext (min_eq_left h)
        · exact TNormQuantale.ext (min_eq_right (le_of_not_ge h))
      max_def a b := by
        split_ifs with h
        · exact TNormQuantale.ext (max_eq_right h)
        · exact TNormQuantale.ext (max_eq_left (le_of_not_ge h))
      le_total a b := le_total a.val b.val
      toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val)) }
  let cl : CompleteLattice (TNormQuantale T) :=
    { __ := lo.toLattice
      top := ⟨1⟩
      bot := ⟨0⟩
      le_top a := le_one a.val
      bot_le a := nonneg a.val
      sSup s := ⟨sSup (TNormQuantale.val '' s)⟩
      sInf s := ⟨sInf (TNormQuantale.val '' s)⟩
      isLUB_sSup s :=
        And.intro
          (fun a ha ↦ show a.val ≤ sSup (TNormQuantale.val '' s) from
            le_sSup (Set.mem_image_of_mem TNormQuantale.val ha))
          (fun b hb ↦ show sSup (TNormQuantale.val '' s) ≤ b.val from
            sSup_le fun _ hu ↦ by rcases hu with ⟨a, ha, rfl⟩; exact hb ha)
      isGLB_sInf s :=
        And.intro
          (fun a ha ↦ show sInf (TNormQuantale.val '' s) ≤ a.val from
            sInf_le (Set.mem_image_of_mem TNormQuantale.val ha))
          (fun b hb ↦ show b.val ≤ sInf (TNormQuantale.val '' s) from
            le_sInf fun _ hu ↦ by rcases hu with ⟨a, ha, rfl⟩; exact hb ha) }
  { __ := lo
    __ := cl
    __ := @LinearOrder.toBiheytingAlgebra _ lo cl.toBoundedOrder }

/-- Order comparison on underlying `unitInterval` values agrees with `≤` on `TNormQuantale T`. -/
@[simp, grind =]
theorem val_le_val_iff {a b : TNormQuantale T} : a.val ≤ b.val ↔ a ≤ b := by rfl

/-- Strict order comparison on underlying `unitInterval` values agrees with `<` on
`TNormQuantale T`. -/
@[simp, grind =]
theorem val_lt_val_iff {a b : TNormQuantale T} : a.val < b.val ↔ a < b := by rfl

/-- The underlying `unitInterval` value of `1 : TNormQuantale T` is `1`. -/
@[simp, grind =]
theorem val_one : (1 : TNormQuantale T).val = 1 := by rfl

/-- The underlying `unitInterval` value of `⊥ : TNormQuantale T` is `0`. -/
@[simp, grind =]
theorem val_bot : (⊥ : TNormQuantale T).val = 0 := by rfl

/-- The underlying `unitInterval` value of `⊤ : TNormQuantale T` is `1`. -/
@[simp, grind =]
theorem val_top : (⊤ : TNormQuantale T).val = 1 := by rfl

/-- Every `Order.TNormQuantale T` is nontrivial since `⊥ ≠ ⊤` in `unitInterval`. -/
instance instNontrivial : Nontrivial (TNormQuantale T) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have hv := congrArg TNormQuantale.val h
    rw [val_bot, val_top] at hv
    exact zero_ne_one hv⟩

/-- The underlying `unitInterval` value of `a * b` in `TNormQuantale T` is `T a.val b.val`. -/
@[simp, grind =]
theorem val_mul (a b : TNormQuantale T) : (a * b).val = T a.val b.val := by rfl

/-- The underlying `unitInterval` value of `a ⊓ b` in `TNormQuantale T` is `min a.val b.val`. -/
@[simp, grind =]
theorem val_inf (a b : TNormQuantale T) : (a ⊓ b).val = min a.val b.val := by rfl

/-- The underlying `unitInterval` value of `a ⊔ b` in `TNormQuantale T` is `max a.val b.val`. -/
@[simp, grind =]
theorem val_sup (a b : TNormQuantale T) : (a ⊔ b).val = max a.val b.val := by rfl

/-- The underlying `unitInterval` value of `sSup s` in `TNormQuantale T` is
`⨆ a ∈ s, a.val`. -/
@[simp, grind =]
theorem val_sSup (s : Set (TNormQuantale T)) : (sSup s).val = ⨆ a ∈ s, a.val := by
  change sSup (TNormQuantale.val '' s) = ⨆ a ∈ s, a.val
  exact sSup_image

/-- The underlying `unitInterval` value of `sInf s` in `TNormQuantale T` is
`⨅ a ∈ s, a.val`. -/
@[simp, grind =]
theorem val_sInf (s : Set (TNormQuantale T)) : (sInf s).val = ⨅ a ∈ s, a.val := by
  change sInf (TNormQuantale.val '' s) = ⨅ a ∈ s, a.val
  exact sInf_image

/-- The underlying `unitInterval` value of `⨆ i, f i` in `TNormQuantale T` is
`⨆ i, (f i).val`. -/
@[simp, grind =]
theorem val_iSup {ι : Sort*} (f : ι → TNormQuantale T) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, val_sSup, iSup_range]

/-- The underlying `unitInterval` value of `⨅ i, f i` in `TNormQuantale T` is
`⨅ i, (f i).val`. -/
@[simp, grind =]
theorem val_iInf {ι : Sort*} (f : ι → TNormQuantale T) :
    (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [iInf, val_sInf, iInf_range]

/-- Rewrapping `a.val` with `TNormQuantale.mk` recovers `a`. -/
@[simp, grind =]
theorem mk_val (a : TNormQuantale T) : (⟨a.val⟩ : TNormQuantale T) = a := by rfl

variable (T) in
/-- Canonical order isomorphism `TNormQuantale T ≃o unitInterval`. -/
@[expose]
def equivUnitInterval : TNormQuantale T ≃o unitInterval where
  toFun := TNormQuantale.val
  invFun := TNormQuantale.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; exact val_le_val_iff

variable (T) in
/-- Definitional unfolding of `Order.TNormQuantale.equivUnitInterval`. -/
theorem equivUnitInterval_def :
    equivUnitInterval T =
      ⟨⟨TNormQuantale.val, TNormQuantale.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {_ _} ↦ val_le_val_iff⟩ := by rfl

/-- Forward evaluation of `Order.TNormQuantale.equivUnitInterval`. -/
@[simp, grind =]
theorem equivUnitInterval_apply (a : TNormQuantale T) : equivUnitInterval T a = a.val := by rfl

/-- Inverse evaluation of `Order.TNormQuantale.equivUnitInterval`. -/
@[simp, grind =]
theorem equivUnitInterval_symm_apply (x : unitInterval) :
    (equivUnitInterval T).symm x = ⟨x⟩ := by rfl

/-- Induced topological space structure on `Order.TNormQuantale T` pulled back from
`unitInterval`. -/
instance instTopologicalSpace : TopologicalSpace (TNormQuantale T) :=
  TopologicalSpace.induced TNormQuantale.val inferInstance

/-- The induced topology on `Order.TNormQuantale T` is its order topology. -/
instance instOrderTopology : OrderTopology (TNormQuantale T) :=
  induced_orderTopology' TNormQuantale.val (fun {_ _} ↦ val_lt_val_iff)
    (fun {_ x} h ↦ ⟨⟨x⟩, val_lt_val_iff.mp h, le_rfl⟩)
    (fun {_ x} h ↦ ⟨⟨x⟩, val_lt_val_iff.mp h, le_rfl⟩)

variable (T) in
/-- Canonical homeomorphism `TNormQuantale T ≃ₜ unitInterval` induced by the order isomorphism. -/
@[expose]
noncomputable def homeomorphUnitInterval : TNormQuantale T ≃ₜ unitInterval :=
  (equivUnitInterval T).toHomeomorph

variable (T) in
/-- Definitional unfolding of `Order.TNormQuantale.homeomorphUnitInterval`. -/
theorem homeomorphUnitInterval_def :
    homeomorphUnitInterval T = (equivUnitInterval T).toHomeomorph := by rfl

/-- Forward evaluation of `Order.TNormQuantale.homeomorphUnitInterval`. -/
@[simp, grind =]
theorem homeomorphUnitInterval_apply (a : TNormQuantale T) :
    homeomorphUnitInterval T a = a.val := by rfl

/-- Inverse evaluation of `Order.TNormQuantale.homeomorphUnitInterval`. -/
@[simp, grind =]
theorem homeomorphUnitInterval_symm_apply (x : unitInterval) :
    (homeomorphUnitInterval T).symm x = ⟨x⟩ := by rfl

/-- Compactness of `Order.TNormQuantale T` transferred across `homeomorphUnitInterval`. -/
instance instCompactSpace : CompactSpace (TNormQuantale T) :=
  (homeomorphUnitInterval T).symm.compactSpace

variable (T) in
/-- Canonical multiplicative equivalence `TNormQuantale T ≃* PaperLib.TAlgebra T`. -/
@[expose]
def equivTAlgebra : TNormQuantale T ≃* PaperLib.TAlgebra T where
  toFun a := ⟨a.val⟩
  invFun a := ⟨a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (T) in
/-- Definitional unfolding of `Order.TNormQuantale.equivTAlgebra`. -/
theorem equivTAlgebra_def :
    equivTAlgebra T =
      ⟨⟨fun a ↦ ⟨a.val⟩, fun a ↦ ⟨a.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩ := by rfl

/-- Underlying value of `Order.TNormQuantale.equivTAlgebra`. -/
@[simp, grind =]
theorem val_equivTAlgebra (a : TNormQuantale T) : (equivTAlgebra T a).val = a.val := by rfl

/-- Underlying value of the inverse of `Order.TNormQuantale.equivTAlgebra`. -/
@[simp, grind =]
theorem val_equivTAlgebra_symm (a : PaperLib.TAlgebra T) :
    ((equivTAlgebra T).symm a).val = a.val := by rfl

end General

section QuantaleStructure

/-- Every bundled residuated triangular norm endows `TNormQuantale T.toTNorm` with a commutative
unital quantale structure (`IsQuantale`). -/
instance instIsQuantaleResiduated (T : ResiduatedTNorm) :
    IsQuantale (TNormQuantale T.toTNorm) where
  mul_sSup_distrib x s := by
    apply TNormQuantale.ext
    simp only [val_mul, val_sSup, val_iSup]
    rw [← sSup_image]
    simpa only [iSup_image] using
      TNorm.resid_mul_sSup T.isResiduated x.val (TNormQuantale.val '' s)
  sSup_mul_distrib s y := by
    apply TNormQuantale.ext
    simp only [val_mul, val_sSup, val_iSup]
    rw [← sSup_image]
    simpa only [iSup_image] using
      TNorm.resid_sSup_mul T.isResiduated (TNormQuantale.val '' s) y.val

/-- Every bundled continuous triangular norm endows `TNormQuantale T.toTNorm` (`T.Quantale`) with
a commutative unital quantale structure (`IsQuantale`), definitionally equal to the instance
inherited from `T.toResiduatedTNorm`. -/
instance instIsQuantaleContinuous (T : ContinuousTNorm) :
    IsQuantale (TNormQuantale T.toTNorm) :=
  instIsQuantaleResiduated T.toResiduatedTNorm

/-- Topological monoid continuity (`ContinuousMul`) on `TNormQuantale T.toTNorm` for any bundled
continuous triangular norm `T`. -/
instance instContinuousMul (T : ContinuousTNorm) :
    ContinuousMul (TNormQuantale T.toTNorm) where
  continuous_mul := by
    have hind : Topology.IsInducing (TNormQuantale.val (T := T.toTNorm)) := ⟨rfl⟩
    rw [hind.continuous_iff]
    exact T.continuous.comp
      ((hind.continuous.comp continuous_fst).prodMk (hind.continuous.comp continuous_snd))

/-- In `TNormQuantale T.toTNorm`, right quantale residuation `a ⇨ᵣ b` equals `T.resid a b`. -/
@[simp, grind =]
theorem val_rightMulResiduation (T : ResiduatedTNorm) (a b : TNormQuantale T.toTNorm) :
    (Quantale.rightMulResiduation a b).val = T.resid a.val b.val := by
  refine eq_of_forall_le_iff fun z ↦ ?_
  rw [val_le_val_iff (a := ⟨z⟩), Quantale.rightMulResiduation_le_iff_mul_le,
    ← val_le_val_iff, val_mul, T.toTNorm.comm a.val z, T.coe_toTNorm, ← T.le_resid_iff]

/-- In `TNormQuantale T.toTNorm`, left quantale residuation `a ⇨ₗ b` equals `T.resid a b`. -/
@[simp, grind =]
theorem val_leftMulResiduation (T : ResiduatedTNorm) (a b : TNormQuantale T.toTNorm) :
    (Quantale.leftMulResiduation a b).val = T.resid a.val b.val := by
  refine eq_of_forall_le_iff fun z ↦ ?_
  rw [val_le_val_iff (a := ⟨z⟩), Quantale.leftMulResiduation_le_iff_mul_le,
    ← val_le_val_iff, val_mul, T.coe_toTNorm, ← T.le_resid_iff]

end QuantaleStructure

end TNormQuantale

end Order
