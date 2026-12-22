module

public import PaperLib.Analysis.OperatorAlgebraClassification.ConeSuspension
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Unital Loop Algebras, Polar Retraction, and Fejér Approximation

Foundational analytic reduction steps for elementary Bott periodicity:
1. `UnitalLoop R`: unital $C^*$-algebra of continuous loops $f : [0, 1] \to R$ with $f(0) = f(1)$,
   together with its matrix isomorphism, evaluation at $0$, constant loop embedding, equivalence
   with `LoopCStar R`, and pointwise invertibility criterion (`UnitalLoop.isUnit_iff`).
2. `polarUnitaryOfUnit`: continuous polar retraction $g \mapsto g (g^* g)^{-1/2}$ from invertible
   elements to unitaries in any unital $C^*$-algebra, yielding `k1OfUnitary_eq_of_unitPath`.
3. `circlePhase` and Fejér kernel approximation on $[0, 1]$ (`exists_laurentPoly_norm_sub_lt`),
   approximating any continuous loop uniformly by a finite Laurent polynomial.

## Main declarations

* Unital loop $C^*$-algebra: `unitalLoopSubalgebra`, `UnitalLoop`, `UnitalLoop.instCStarAlgebra`,
  `UnitalLoop.instPartialOrder`, `UnitalLoop.instStarOrderedRing`, `UnitalLoop.toContinuousMap`,
  `UnitalLoop.mk`, `UnitalLoop.evalZero`, `UnitalLoop.const`, `UnitalLoop.map`,
  `UnitalLoop.toLoopCStar`, `UnitalLoop.ofLoopCStar`, `UnitalLoop.isUnit_iff`,
  `UnitalLoop.matrixEquiv`, `UnitalLoop.evalZero_matrixEquiv`.
* Polar unitary retraction and $K_1$-homotopy: `polarUnitaryOfUnit`,
  `continuous_polarUnitaryOfUnit`, `exists_unitPath_polar_mul`, `k1OfUnitary_eq_of_unitPath`,
  `k1OfUnitary_eq_polar_of_norm_sub_lt_one`, `k1OfUnitary_polar_mul`.
* Circle phase and Fejér approximation: `circlePhase`, `integral_circlePhase_zpow`, `fejerKernel`,
  `fejerKernel_def`, `fejerKernel_ofReal_eq`, `integral_fejerKernel`,
  `fejerKernel_le_of_circlePhase_ne_one`, `UnitalLoop.periodicExt`,
  `exists_laurentPoly_norm_sub_lt`.
-/

@[expose] public section

open scoped CStarAlgebra Topology NNReal
open MeasureTheory

namespace CStarAlgebra

/-! ### Section 1: Unital Loop $C^*$-Algebra `UnitalLoop` -/

section UnitalLoopDef

variable (R : Type*) [CStarAlgebra R]

/-- Closed unital $*$-subalgebra of continuous loops $f : [0, 1] \to R$ with $f(0) = f(1)$. -/
def unitalLoopSubalgebra : StarSubalgebra ℂ C(unitInterval, R) where
  carrier := {f | f 0 = f 1}
  mul_mem' {a b} ha hb := by
    change a 0 * b 0 = a 1 * b 1
    rw [ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = a 1 + b 1
    rw [ha, hb]
  zero_mem' := rfl
  algebraMap_mem' _ := rfl
  star_mem' {a} ha := by
    change star (a 0) = star (a 1)
    rw [ha]

/-- The unital loop subalgebra `unitalLoopSubalgebra R` is closed in $C([0, 1], R)$. -/
instance isClosed_unitalLoopSubalgebra :
    IsClosed (unitalLoopSubalgebra R : Set C(unitInterval, R)) :=
  isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1)

/-- The unital loop $C^*$-algebra $\{f \in C([0, 1], R) \mid f(0) = f(1)\}$. -/
def UnitalLoop : Type _ := unitalLoopSubalgebra R

end UnitalLoopDef

namespace UnitalLoop

/-- The $C^*$-algebra structure on `UnitalLoop R`, inherited from `unitalLoopSubalgebra R`. -/
noncomputable instance instCStarAlgebra (R : Type*) [CStarAlgebra R] :
    CStarAlgebra (UnitalLoop R) :=
  inferInstanceAs (CStarAlgebra (unitalLoopSubalgebra R))

/-- The spectral partial order on `UnitalLoop R`. -/
noncomputable instance instPartialOrder (R : Type*) [CStarAlgebra R] :
    PartialOrder (UnitalLoop R) :=
  CStarAlgebra.spectralOrder (UnitalLoop R)

/-- The spectral star-ordered ring structure on `UnitalLoop R`. -/
noncomputable instance instStarOrderedRing (R : Type*) [CStarAlgebra R] :
    StarOrderedRing (UnitalLoop R) :=
  CStarAlgebra.spectralOrderedRing (UnitalLoop R)

section Basic

variable {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]

/-- Underlying continuous map $f : [0, 1] \to R$ of an element of `UnitalLoop R`. -/
def toContinuousMap (f : UnitalLoop R) : C(unitInterval, R) := Subtype.val f

/-- Constructor for `UnitalLoop R`. -/
def mk (f : C(unitInterval, R)) (h : f 0 = f 1) : UnitalLoop R := ⟨f, h⟩

/-- Evaluating `toContinuousMap` on `UnitalLoop.mk` recovers the underlying continuous map. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, R)) (h : f 0 = f 1) :
    (mk f h).toContinuousMap = f := rfl

/-- Endpoint periodicity $f(0) = f(1)$ for every element $f \in \mathrm{UnitalLoop}\, R$. -/
theorem apply_zero_eq_one (f : UnitalLoop R) : f.toContinuousMap 0 = f.toContinuousMap 1 :=
    f.property

/-- Extensionality for `UnitalLoop R` via pointwise values on $[0, 1]$. -/
@[ext] theorem ext {f g : UnitalLoop R}
    (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- The zero loop has underlying continuous map $0$. -/
@[simp] theorem toContinuousMap_zero : (0 : UnitalLoop R).toContinuousMap = 0 := rfl

/-- The unit loop has underlying continuous map $1$. -/
@[simp] theorem toContinuousMap_one : (1 : UnitalLoop R).toContinuousMap = 1 := rfl

/-- Addition in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_add (f g : UnitalLoop R) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

/-- Subtraction in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_sub (f g : UnitalLoop R) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

/-- Negation in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_neg (f : UnitalLoop R) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

/-- Multiplication in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_mul (f g : UnitalLoop R) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- Scalar multiplication in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : UnitalLoop R) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

/-- Involution in `UnitalLoop R` commutes with `toContinuousMap`. -/
@[simp] theorem toContinuousMap_star (f : UnitalLoop R) :
    (star f).toContinuousMap = star f.toContinuousMap := rfl

/-- The norm on `UnitalLoop R` coincides with the supremum norm on $C([0, 1], R)$. -/
theorem norm_eq (f : UnitalLoop R) : ‖f‖ = ‖f.toContinuousMap‖ := rfl

/-- Pointwise norm bound $\|f(t)\| \le \|f\|$ for $f \in \mathrm{UnitalLoop}\, R$. -/
theorem norm_apply_le (f : UnitalLoop R) (t : unitInterval) :
    ‖f.toContinuousMap t‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f.toContinuousMap t

/-- Supremum norm characterization $\|f\| \le C \iff \forall t \in [0, 1], \|f(t)\| \le C$
for $C \ge 0$. -/
theorem norm_le_iff (f : UnitalLoop R) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ t : unitInterval, ‖f.toContinuousMap t‖ ≤ C :=
  ContinuousMap.norm_le f.toContinuousMap hC

end Basic

/-- Evaluation at $t = 0$: $\mathrm{ev}_0 : \mathrm{UnitalLoop}\, R \to_{\star a} R$. -/
def evalZero (R : Type*) [CStarAlgebra R] : UnitalLoop R →⋆ₐ[ℂ] R where
  toFun f := f.toContinuousMap 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Pointwise formula for `evalZero`. -/
@[simp] theorem evalZero_apply {R : Type*} [CStarAlgebra R] (f : UnitalLoop R) :
    evalZero R f = f.toContinuousMap 0 := rfl

/-- Constant loop embedding $R \hookrightarrow \mathrm{UnitalLoop}\, R$. -/
def const (R : Type*) [CStarAlgebra R] : R →⋆ₐ[ℂ] UnitalLoop R where
  toFun r := mk (ContinuousMap.const unitInterval r) rfl
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  commutes' _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of the constant loop `const R r`. -/
@[simp] theorem const_apply {R : Type*} [CStarAlgebra R] (r : R) (t : unitInterval) :
    (const R r).toContinuousMap t = r := rfl

/-- Evaluation at $0$ is a left inverse to the constant loop embedding `const R`. -/
theorem evalZero_comp_const (R : Type*) [CStarAlgebra R] :
    (evalZero R).comp (const R) = StarAlgHom.id ℂ R :=
  StarAlgHom.ext fun _ ↦ rfl

/-- Functorial action of $\varphi : R \to_{\star a} S$ on unital loop algebras. -/
def map {R S : Type*} [CStarAlgebra R] [CStarAlgebra S] (φ : R →⋆ₐ[ℂ] S) :
    UnitalLoop R →⋆ₐ[ℂ] UnitalLoop S where
  toFun f := mk ⟨fun t ↦ φ (f.toContinuousMap t),
      (map_continuous φ).comp f.toContinuousMap.continuous_toFun⟩
    (by change φ (f.toContinuousMap 0) = φ (f.toContinuousMap 1); rw [f.apply_zero_eq_one])
  map_one' := ext fun _ ↦ map_one φ
  map_mul' f g := ext fun t ↦ map_mul φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun t ↦ map_add φ (f.toContinuousMap t) (g.toContinuousMap t)
  commutes' c := ext fun _ ↦ φ.commutes c
  map_star' f := ext fun t ↦ map_star φ (f.toContinuousMap t)

/-- Pointwise evaluation of the functorial loop map `map φ`. -/
@[simp] theorem map_apply {R S : Type*} [CStarAlgebra R] [CStarAlgebra S] (φ : R →⋆ₐ[ℂ] S)
    (f : UnitalLoop R) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Canonical nonunital $*$-isomorphism `UnitalLoop R →⋆ₙₐ[ℂ] LoopCStar R`. -/
noncomputable def toLoopCStar (R : Type*) [CStarAlgebra R] : UnitalLoop R →⋆ₙₐ[ℂ] LoopCStar R where
  toFun f := LoopCStar.mk f.toContinuousMap f.apply_zero_eq_one
  map_smul' _ _ := LoopCStar.ext fun _ ↦ rfl
  map_zero' := LoopCStar.ext fun _ ↦ rfl
  map_add' _ _ := LoopCStar.ext fun _ ↦ rfl
  map_mul' _ _ := LoopCStar.ext fun _ ↦ rfl
  map_star' _ := LoopCStar.ext fun _ ↦ rfl

/-- Inverse nonunital $*$-isomorphism `LoopCStar R →⋆ₙₐ[ℂ] UnitalLoop R`. -/
noncomputable def ofLoopCStar (R : Type*) [CStarAlgebra R] : LoopCStar R →⋆ₙₐ[ℂ] UnitalLoop R where
  toFun f := mk f.toContinuousMap f.apply_zero_eq_one
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- `toLoopCStar R` and `ofLoopCStar R` compose to the identity on `LoopCStar R`. -/
@[simp] theorem toLoopCStar_comp_ofLoopCStar (R : Type*) [CStarAlgebra R] :
    (toLoopCStar R).comp (ofLoopCStar R) = NonUnitalStarAlgHom.id ℂ (LoopCStar R) :=
  NonUnitalStarAlgHom.ext fun _ ↦ LoopCStar.ext fun _ ↦ rfl

/-- `ofLoopCStar R` and `toLoopCStar R` compose to the identity on `UnitalLoop R`. -/
@[simp] theorem ofLoopCStar_comp_toLoopCStar (R : Type*) [CStarAlgebra R] :
    (ofLoopCStar R).comp (toLoopCStar R) = NonUnitalStarAlgHom.id ℂ (UnitalLoop R) :=
  NonUnitalStarAlgHom.ext fun _ ↦ ext fun _ ↦ rfl

/-- Pointwise invertibility criterion in `UnitalLoop R`. -/
theorem isUnit_iff {R : Type*} [CStarAlgebra R] (f : UnitalLoop R) :
    IsUnit f ↔ ∀ t : unitInterval, IsUnit (f.toContinuousMap t) := by
  constructor
  · rintro ⟨u, rfl⟩ t
    refine ⟨⟨u.val.toContinuousMap t, u.inv.toContinuousMap t, ?_, ?_⟩, rfl⟩
    · exact congrArg (fun g : UnitalLoop R ↦ g.toContinuousMap t) u.val_inv
    · exact congrArg (fun g : UnitalLoop R ↦ g.toContinuousMap t) u.inv_val
  · intro h
    let gFun : unitInterval → R := fun t ↦ Ring.inverse (f.toContinuousMap t)
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨u, hu⟩ := h t
      have hinv := NormedRing.inverse_continuousAt u
      rw [hu] at hinv
      exact hinv.comp f.toContinuousMap.continuous.continuousAt
    have hg01 : gFun 0 = gFun 1 := by
      change Ring.inverse (f.toContinuousMap 0) = Ring.inverse (f.toContinuousMap 1)
      rw [f.apply_zero_eq_one]
    let g : UnitalLoop R := mk ⟨gFun, hg_cont⟩ hg01
    refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
    · refine ext fun t ↦ ?_
      change f.toContinuousMap t * Ring.inverse (f.toContinuousMap t) = 1
      obtain ⟨u, hu⟩ := h t
      rw [← hu, Ring.inverse_unit, Units.mul_inv]
    · refine ext fun t ↦ ?_
      change Ring.inverse (f.toContinuousMap t) * f.toContinuousMap t = 1
      obtain ⟨u, hu⟩ := h t
      rw [← hu, Ring.inverse_unit, Units.inv_mul]

/-- Canonical $*$-algebra isomorphism
$\mathrm{M}_N(\mathrm{UnitalLoop}\, R) \simeq_{\star a} \mathrm{UnitalLoop}(\mathrm{M}_N(R))$. -/
noncomputable def matrixEquiv (N : ℕ) (R : Type*) [CStarAlgebra R]
    [PartialOrder R] [StarOrderedRing R] :
    CStarMatrix (Fin N) (Fin N) (UnitalLoop R) ≃⋆ₐ[ℂ]
      UnitalLoop (CStarMatrix (Fin N) (Fin N) R) where
  toFun M :=
    mk ⟨fun t ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (M i j).toContinuousMap t),
        CStarMatrix.ofMatrixL.continuous.comp
          (continuous_pi fun i ↦ continuous_pi fun j ↦ (M i j).toContinuousMap.continuous)⟩
      (CStarMatrix.ext fun i j ↦ (M i j).apply_zero_eq_one)
  invFun f := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    mk ⟨fun t ↦ f.toContinuousMap t i j,
        (continuous_apply j).comp ((continuous_apply i).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp f.toContinuousMap.continuous))⟩
      (by
        change f.toContinuousMap 0 i j = f.toContinuousMap 1 i j
        rw [f.apply_zero_eq_one]))
  left_inv M := CStarMatrix.ext fun _ _ ↦ ext fun _ ↦ rfl
  right_inv f := ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  map_add' M₁ M₂ := ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  map_mul' M₁ M₂ := ext fun t ↦ CStarMatrix.ext fun i j ↦ by
    change (∑ k : Fin N, M₁ i k * M₂ k j).toContinuousMap t =
      ∑ k : Fin N, (M₁ i k).toContinuousMap t * (M₂ k j).toContinuousMap t
    have h : ∀ (s : Finset (Fin N)) (g : Fin N → UnitalLoop R),
        (∑ k ∈ s, g k).toContinuousMap t = ∑ k ∈ s, (g k).toContinuousMap t := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, toContinuousMap_add,
          add_apply, ih]
    exact h Finset.univ (fun k ↦ M₁ i k * M₂ k j)
  map_smul' c M := ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  map_star' M := ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl

/-- Entrywise evaluation of `matrixEquiv`. -/
@[simp] theorem matrixEquiv_apply {N : ℕ} {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (M : CStarMatrix (Fin N) (Fin N) (UnitalLoop R))
    (t : unitInterval) (i j : Fin N) :
    (matrixEquiv N R M).toContinuousMap t i j = (M i j).toContinuousMap t := rfl

/-- Entrywise evaluation of `(matrixEquiv N R).symm`. -/
@[simp] theorem matrixEquiv_symm_apply {N : ℕ} {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (f : UnitalLoop (CStarMatrix (Fin N) (Fin N) R))
    (i j : Fin N) (t : unitInterval) :
    ((matrixEquiv N R).symm f i j).toContinuousMap t = f.toContinuousMap t i j := rfl

/-- Evaluation at $0$ intertwines `matrixEquiv` with `matrixMapStarAlgHom`. -/
theorem evalZero_matrixEquiv {N : ℕ} {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (M : CStarMatrix (Fin N) (Fin N) (UnitalLoop R)) :
    evalZero (CStarMatrix (Fin N) (Fin N) R) (matrixEquiv N R M) =
      matrixMapStarAlgHom N (evalZero R) M :=
  CStarMatrix.ext fun _ _ ↦ rfl

end UnitalLoop

/-! ### Section 2: Polar Unitary Retraction on Units -/

section PolarRetraction

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Polar unitary retraction $g \mapsto g (g^* g)^{-1/2}$ on invertible elements of a unital
$C^*$-algebra. -/
noncomputable def polarUnitaryOfUnit {g : B} (hg : IsUnit g) : unitary B :=
  ⟨g * (star g * g) ^ (-(1 / 2 : ℝ)), by
    set s : B := star g * g
    set h : B := s ^ (-(1 / 2 : ℝ))
    have hs_pos : IsStrictlyPositive s :=
      IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg g, hg.star.mul hg⟩
    have hs_nn : 0 ≤ s := hs_pos.nonneg
    have hh_sa : IsSelfAdjoint h := (CFC.rpow_nonneg (a := s) (y := -(1 / 2 : ℝ))).isSelfAdjoint
    have hhs_h : h * s * h = 1 := by
      have hs1 : s = s ^ (1 : ℝ) := (CFC.rpow_one s hs_nn).symm
      calc h * s * h
          = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hs1]
        _ = s ^ (-(1 / 2 : ℝ) + 1) * s ^ (-(1 / 2 : ℝ)) := by rw [← CFC.rpow_add hs_pos.isUnit]
        _ = s ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by rw [← CFC.rpow_add hs_pos.isUnit]
        _ = s ^ (0 : ℝ) := by norm_num
        _ = 1 := CFC.rpow_zero s hs_nn
    have h1 : star (g * h) * (g * h) = 1 := by
      rw [star_mul, hh_sa.star_eq, mul_assoc, ← mul_assoc (star g), ← mul_assoc h]
      exact hhs_h
    have hh_unit : IsUnit h :=
      ⟨⟨h, s ^ (1 / 2 : ℝ), by
          rw [← CFC.rpow_add hs_pos.isUnit]; norm_num; exact CFC.rpow_zero s hs_nn,
        by
          rw [← CFC.rpow_add hs_pos.isUnit]; norm_num; exact CFC.rpow_zero s hs_nn⟩, rfl⟩
    have hgh_unit : IsUnit (g * h) := hg.mul hh_unit
    have h2 : (g * h) * star (g * h) = 1 := by
      obtain ⟨u, hu⟩ := hgh_unit
      have hst : star (u : B) = (u⁻¹ : Bˣ) := by
        calc star (u : B) = star (u : B) * (u * (u⁻¹ : Bˣ)) := by simp
          _ = (star (u : B) * u) * (u⁻¹ : Bˣ) := by rw [mul_assoc]
          _ = 1 * (u⁻¹ : Bˣ) := by rw [hu, h1]
          _ = (u⁻¹ : Bˣ) := one_mul _
      rw [← hu, hst, Units.mul_inv]
    exact Unitary.mem_iff.mpr ⟨h1, h2⟩⟩

/-- Underlying algebra element of `polarUnitaryOfUnit hg` is $g (g^* g)^{-1/2}$. -/
@[simp] theorem coe_polarUnitaryOfUnit {g : B} (hg : IsUnit g) :
    (polarUnitaryOfUnit hg : B) = g * (star g * g) ^ (-(1 / 2 : ℝ)) := rfl

/-- The polar unitary retraction fixes every unitary element. -/
@[simp] theorem polarUnitaryOfUnit_of_unitary (u : unitary B) :
    polarUnitaryOfUnit (Unitary.isUnit_coe (U := u)) = u := by
  ext
  rw [coe_polarUnitaryOfUnit]
  have h1 : star (u : B) * (u : B) = 1 := Unitary.coe_star_mul_self u
  rw [h1, CFC.one_rpow, mul_one]

/-- Left multiplication by a unitary commutes with the polar unitary retraction. -/
theorem polarUnitaryOfUnit_unitary_mul (u : unitary B) {g : B} (hg : IsUnit g) :
    polarUnitaryOfUnit ((Unitary.isUnit_coe (U := u)).mul hg) = u * polarUnitaryOfUnit hg := by
  ext
  change (u : B) * g * (star ((u : B) * g) * ((u : B) * g)) ^ (-(1 / 2 : ℝ)) =
    (u : B) * (g * (star g * g) ^ (-(1 / 2 : ℝ)))
  have hst : star ((u : B) * g) * ((u : B) * g) = star g * g := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (u : B)), Unitary.coe_star_mul_self, one_mul]
  rw [hst, mul_assoc]

/-- The polar unitary retraction is continuous along any continuous family of invertibles. -/
theorem continuous_polarUnitaryOfUnit {X : Type*} [TopologicalSpace X] {g : X → B}
    (hg_cont : Continuous g) (hg_unit : ∀ x, IsUnit (g x)) :
    Continuous (fun x ↦ polarUnitaryOfUnit (hg_unit x)) := by
  refine Continuous.subtype_mk ?_ _
  have ha_cont : Continuous (fun x ↦ star (g x) * g x) := hg_cont.star.mul hg_cont
  have ha_nn : ∀ x, 0 ≤ star (g x) * g x := fun x ↦ star_mul_self_nonneg (g x)
  have hspec : (Set.Ioi (0 : ℝ≥0)) ∈ 𝓝ˢ (⋃ x, spectrum ℝ≥0 (star (g x) * g x)) := by
    refine isOpen_Ioi.mem_nhdsSet.mpr ?_
    refine Set.iUnion_subset fun x r hr ↦ ?_
    change (0 : ℝ≥0) < r
    by_contra hle
    have hr0 : r = 0 := le_antisymm (not_lt.mp hle) zero_le
    subst hr0
    have hsp : IsUnit (star (g x) * g x) := (hg_unit x).star.mul (hg_unit x)
    exact spectrum.zero_notMem ℝ≥0 hsp hr
  have hf_cont : ContinuousOn (fun r : ℝ≥0 ↦ r ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ≥0)) :=
    fun r hr ↦ (NNReal.continuousAt_rpow_const (Or.inl (ne_of_gt hr))).continuousWithinAt
  have hrpow_cont : Continuous (fun x ↦ (star (g x) * g x) ^ (-(1 / 2 : ℝ))) := by
    change Continuous (fun x ↦ cfc (fun r : ℝ≥0 ↦ r ^ (-(1 / 2 : ℝ))) (star (g x) * g x))
    exact Continuous.cfc_nnreal_of_mem_nhdsSet _ hspec ha_cont ha_nn hf_cont
  exact hg_cont.mul hrpow_cont

/-- Continuous path of invertibles $t \mapsto g ((1 - t) \cdot 1 + t (g^* g)^{-1/2}) h$ joining
$g h$ to `polarUnitaryOfUnit hg * h` in any unital $C^*$-algebra. -/
theorem exists_unitPath_polar_mul {g h : B} (hg : IsUnit g) (hh : IsUnit h) :
    ∃ (p : unitInterval → B), Continuous p ∧ (∀ t, IsUnit (p t)) ∧
      p 0 = g * h ∧ p 1 = (polarUnitaryOfUnit hg : B) * h := by
  set s : B := star g * g
  set q : B := s ^ (-(1 / 2 : ℝ))
  have hs_pos : IsStrictlyPositive s :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg g, hg.star.mul hg⟩
  have hs_nn : 0 ≤ s := hs_pos.nonneg
  have hq_nn : 0 ≤ q := CFC.rpow_nonneg
  have hq_unit : IsUnit q :=
    ⟨⟨q, s ^ (1 / 2 : ℝ), by
        rw [← CFC.rpow_add hs_pos.isUnit]; norm_num; exact CFC.rpow_zero s hs_nn,
      by
        rw [← CFC.rpow_add hs_pos.isUnit]; norm_num; exact CFC.rpow_zero s hs_nn⟩, rfl⟩
  let mid : unitInterval → B := fun t ↦
    ((1 - (t : ℝ) : ℝ) : ℂ) • (1 : B) + ((t : ℝ) : ℂ) • q
  refine ⟨fun t ↦ g * mid t * h, ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous (fun t : unitInterval ↦ ((1 - (t : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)
    have h2 : Continuous (fun t : unitInterval ↦ ((t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtypeVal
    exact (continuous_const.mul ((h1.smul continuous_const).add
      (h2.smul continuous_const))).mul continuous_const
  · intro t
    refine (hg.mul ?_).mul hh
    by_cases ht1 : (t : ℝ) = 1
    · have hm : mid t = q := by
        dsimp only [mid]
        rw [ht1, sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
      rwa [hm]
    · have hc_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht1)
      set c : ℝ := 1 - (t : ℝ)
      have hfac : mid t = (c : ℂ) • ((1 : B) + ((t : ℝ) / c) • q) := by
        dsimp only [mid]
        rw [smul_add, ← Complex.coe_smul ((t : ℝ) / c), smul_smul]
        congr 1
        have hmul : (c : ℂ) * (((t : ℝ) / c : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
          norm_cast; exact mul_div_cancel₀ _ (ne_of_gt hc_pos)
        rw [hmul]
      rw [hfac]
      have hc_unit : IsUnit (c : ℂ) :=
        isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      have hsmul_unit : ∀ (z : ℂ) (a : B), IsUnit z → IsUnit a → IsUnit (z • a) := by
        intro z a hz ha
        obtain ⟨uz, rfl⟩ := hz; obtain ⟨ua, rfl⟩ := ha
        refine ⟨⟨(uz : ℂ) • (ua : B), ((uz⁻¹ : ℂˣ) : ℂ) • (ua⁻¹ : Bˣ), ?_, ?_⟩, rfl⟩
        · rw [smul_mul_smul_comm, Units.mul_inv, Units.mul_inv, one_smul]
        · rw [smul_mul_smul_comm, Units.inv_mul, Units.inv_mul, one_smul]
      refine hsmul_unit (c : ℂ) _ hc_unit ?_
      have hb_nn : 0 ≤ ((t : ℝ) / c) • q := smul_nonneg (div_nonneg t.property.1 hc_pos.le) hq_nn
      have hnotmem : (-1 : ℝ) ∉ spectrum ℝ (((t : ℝ) / c) • q) := fun hmem ↦ by
        have hle : (0 : ℝ) ≤ -1 := spectrum_nonneg_of_nonneg hb_nn hmem
        linarith
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, neg_smul, one_smul] at hnotmem
      have hneg : -(-(1 : B) - ((t : ℝ) / c) • q) = (1 : B) + ((t : ℝ) / c) • q := by abel
      rw [← hneg]
      exact hnotmem.neg
  · have hm0 : mid 0 = 1 := by
      dsimp only [mid]
      rw [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, add_zero]
    dsimp only
    rw [hm0, mul_one]
  · have hm1 : mid 1 = q := by
      dsimp only [mid]
      rw [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
        one_smul, zero_add]
    dsimp only
    rw [hm1, coe_polarUnitaryOfUnit]

/-- Any continuous path of invertible matrices joins its unitary endpoints in `K1Group`. -/
theorem k1OfUnitary_eq_of_unitPath {n : ℕ}
    {u₀ u₁ : unitary (CStarMatrix (Fin n) (Fin n) B)}
    (g : unitInterval → CStarMatrix (Fin n) (Fin n) B)
    (hg_cont : Continuous g) (hg_unit : ∀ s, IsUnit (g s))
    (h0 : g 0 = u₀) (h1 : g 1 = u₁) :
    k1OfUnitary u₀ = k1OfUnitary u₁ := by
  let γ : Path u₀ u₁ :=
    { toFun := fun s ↦ polarUnitaryOfUnit (hg_unit s)
      continuous_toFun := continuous_polarUnitaryOfUnit hg_cont hg_unit
      source' := Subtype.ext <| by
        rw [coe_polarUnitaryOfUnit, h0]
        have hs : star (u₀ : CStarMatrix (Fin n) (Fin n) B) * u₀ = 1 :=
          Unitary.coe_star_mul_self u₀
        rw [hs, CFC.one_rpow, mul_one]
      target' := Subtype.ext <| by
        rw [coe_polarUnitaryOfUnit, h1]
        have hs : star (u₁ : CStarMatrix (Fin n) (Fin n) B) * u₁ = 1 :=
          Unitary.coe_star_mul_self u₁
        rw [hs, CFC.one_rpow, mul_one] }
  have hmem : u₀ * u₁⁻¹ ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) B)) := by
    change Joined 1 (u₀ * u₁⁻¹)
    refine ⟨{
      toFun := fun s ↦ γ.symm s * u₁⁻¹
      continuous_toFun := γ.symm.continuous.mul continuous_const
      source' := by simp [γ]
      target' := by simp [γ] }⟩
  have hzero := k1OfUnitary_eq_zero_of_mem_pathComponentOne hmem
  rw [k1OfUnitary_mul, k1OfUnitary_inv, add_neg_eq_zero] at hzero
  exact hzero

/-- Any invertible element within distance $1$ of a unitary $u$ is joined to $u$ by a linear path
of invertibles, so `polarUnitaryOfUnit` defines the same `K1Group` class as $u$. -/
theorem k1OfUnitary_eq_polar_of_norm_sub_lt_one {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) B))
    {g : CStarMatrix (Fin n) (Fin n) B} (hg : ‖(u : CStarMatrix (Fin n) (Fin n) B) - g‖ < 1) :
    ∃ hgu : IsUnit g, k1OfUnitary u = k1OfUnitary (polarUnitaryOfUnit hgu) := by
  have hpath_unit : ∀ s : unitInterval,
      IsUnit (((1 - (s : ℝ) : ℝ) : ℂ) • (u : CStarMatrix (Fin n) (Fin n) B) +
        ((s : ℝ) : ℂ) • g) := fun s ↦ by
    have hfac : ((1 - (s : ℝ) : ℝ) : ℂ) • (u : CStarMatrix (Fin n) (Fin n) B) +
        ((s : ℝ) : ℂ) • g =
        (u : CStarMatrix (Fin n) (Fin n) B) *
          (1 - ((s : ℝ) : ℂ) • (star (u : CStarMatrix (Fin n) (Fin n) B) * ((u : _) - g))) := by
      have hus : (u : CStarMatrix (Fin n) (Fin n) B) * star (u : CStarMatrix (Fin n) (Fin n) B) =
          1 := Unitary.coe_mul_star_self u
      have h1 : (((1 - (s : ℝ) : ℝ) : ℂ)) = 1 - ((s : ℝ) : ℂ) := by push_cast; ring
      rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hus, one_mul,
        smul_sub, h1, sub_smul, one_smul]
      abel
    rw [hfac]
    refine (Unitary.isUnit_coe (U := u)).mul ?_
    have hu_norm : ‖(u : CStarMatrix (Fin n) (Fin n) B)‖ ≤ 1 := by
      have hsq : ‖(u : CStarMatrix (Fin n) (Fin n) B)‖ ^ 2 =
          ‖star (u : CStarMatrix (Fin n) (Fin n) B) * u‖ := by
        rw [sq, CStarRing.norm_star_mul_self]
      rw [Unitary.coe_star_mul_self] at hsq
      have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) B)‖ ≤ 1 := by
        have h1sq : ‖(1 : CStarMatrix (Fin n) (Fin n) B)‖ ^ 2 =
            ‖(1 : CStarMatrix (Fin n) (Fin n) B)‖ := by
          have h := CStarRing.norm_star_mul_self (x := (1 : CStarMatrix (Fin n) (Fin n) B))
          simpa [sq] using h.symm
        nlinarith [norm_nonneg (1 : CStarMatrix (Fin n) (Fin n) B)]
      nlinarith [norm_nonneg (u : CStarMatrix (Fin n) (Fin n) B)]
    have hnorm : ‖((s : ℝ) : ℂ) • (star (u : CStarMatrix (Fin n) (Fin n) B) * ((u : _) - g))‖ <
        1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg s.property.1]
      calc (s : ℝ) * ‖star (u : CStarMatrix (Fin n) (Fin n) B) * ((u : _) - g)‖
          ≤ 1 * ‖star (u : CStarMatrix (Fin n) (Fin n) B) * ((u : _) - g)‖ :=
            mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg _)
        _ = ‖star (u : CStarMatrix (Fin n) (Fin n) B) * ((u : _) - g)‖ := one_mul _
        _ ≤ ‖star (u : CStarMatrix (Fin n) (Fin n) B)‖ * ‖(u : _) - g‖ := norm_mul_le _ _
        _ ≤ 1 * ‖(u : _) - g‖ := by
            rw [norm_star]
            exact mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
        _ = ‖(u : _) - g‖ := one_mul _
        _ < 1 := hg
    exact (Units.oneSub _ hnorm).isUnit
  have hgu : IsUnit g := by
    have h1 := hpath_unit 1
    simpa using h1
  refine ⟨hgu, ?_⟩
  let f : unitInterval → CStarMatrix (Fin n) (Fin n) B := fun s ↦
    ((1 - (s : ℝ) : ℝ) : ℂ) • (u : CStarMatrix (Fin n) (Fin n) B) + ((s : ℝ) : ℂ) • g
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun s : unitInterval ↦ ((1 - (s : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)
    have h2 : Continuous (fun s : unitInterval ↦ ((s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtypeVal
    exact (h1.smul continuous_const).add (h2.smul continuous_const)
  have hf_unit : ∀ s, IsUnit (f s) := hpath_unit
  let γ : unitInterval → unitary (CStarMatrix (Fin n) (Fin n) B) := fun s ↦
    polarUnitaryOfUnit (hf_unit s)
  have hγ_cont : Continuous γ := continuous_polarUnitaryOfUnit hf_cont hf_unit
  have hγ0 : γ 0 = u := Subtype.ext <| by
    rw [coe_polarUnitaryOfUnit]
    have hf0 : f 0 = u := by
      change ((1 - (0 : ℝ) : ℝ) : ℂ) • (u : CStarMatrix (Fin n) (Fin n) B) +
          ((0 : ℝ) : ℂ) • g = u
      rw [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]
    rw [hf0, Unitary.coe_star_mul_self, CFC.one_rpow, mul_one]
  have hγ1 : γ 1 = polarUnitaryOfUnit hgu := Subtype.ext <| by
    rw [coe_polarUnitaryOfUnit, coe_polarUnitaryOfUnit]
    have hf1 : f 1 = g := by
      change ((1 - (1 : ℝ) : ℝ) : ℂ) • (u : CStarMatrix (Fin n) (Fin n) B) +
          ((1 : ℝ) : ℂ) • g = g
      rw [sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add]
    rw [hf1]
  exact k1OfUnitary_eq_of_unitPath (fun s ↦ (γ s : CStarMatrix (Fin n) (Fin n) B))
    (continuous_subtypeVal.comp hγ_cont) (fun s ↦ Unitary.isUnit_coe)
    (congrArg Subtype.val hγ0) (congrArg Subtype.val hγ1)

/-- For any two invertible matrices $g, h \in \mathrm{M}_n(B)$, the polar unitary of $g h$
has the same `K1Group` class as `polarUnitaryOfUnit hg * polarUnitaryOfUnit hh`. -/
theorem k1OfUnitary_polar_mul {n : ℕ} {g h : CStarMatrix (Fin n) (Fin n) B}
    (hg : IsUnit g) (hh : IsUnit h) :
    k1OfUnitary (polarUnitaryOfUnit (hg.mul hh)) =
      k1OfUnitary (polarUnitaryOfUnit hg) + k1OfUnitary (polarUnitaryOfUnit hh) := by
  rw [← k1OfUnitary_mul]
  obtain ⟨p, hp_cont, hp_unit, hp0, hp1⟩ := exists_unitPath_polar_mul hg hh
  let γ : unitInterval → unitary (CStarMatrix (Fin n) (Fin n) B) := fun t ↦
    polarUnitaryOfUnit (hp_unit t)
  have hγ_cont : Continuous γ := continuous_polarUnitaryOfUnit hp_cont hp_unit
  have hγ0 : γ 0 = polarUnitaryOfUnit (hg.mul hh) := Subtype.ext <| by
    rw [coe_polarUnitaryOfUnit, coe_polarUnitaryOfUnit, hp0]
  have hγ1 : γ 1 = polarUnitaryOfUnit hg * polarUnitaryOfUnit hh := by
    have h1 : γ 1 = polarUnitaryOfUnit ((Unitary.isUnit_coe (U := polarUnitaryOfUnit hg)).mul hh) :=
      Subtype.ext <| by rw [coe_polarUnitaryOfUnit, coe_polarUnitaryOfUnit, hp1]
    rw [h1, polarUnitaryOfUnit_unitary_mul]
  exact k1OfUnitary_eq_of_unitPath (fun t ↦ (γ t : CStarMatrix (Fin n) (Fin n) B))
    (continuous_subtypeVal.comp hγ_cont) (fun t ↦ Unitary.isUnit_coe)
    (congrArg Subtype.val hγ0) (congrArg Subtype.val hγ1)

end PolarRetraction

/-! ### Section 3: Circle Phase and Fejér Approximation on $[0, 1]$ -/

section FejerApproximation

/-- Circle phase $e^{2\pi i t} \in \mathbb{C}$ for $t \in \mathbb{R}$. -/
noncomputable def circlePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The circle phase evaluates to $1$ at $t = 0$. -/
@[simp] theorem circlePhase_zero : circlePhase 0 = 1 := by
  simp [circlePhase]

/-- The circle phase evaluates to $1$ at $t = 1$. -/
@[simp] theorem circlePhase_one : circlePhase 1 = 1 := by
  rw [circlePhase, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]

/-- Multiplicative homomorphism law $e^{2\pi i (s + t)} = e^{2\pi i s} e^{2\pi i t}$. -/
theorem circlePhase_add (s t : ℝ) : circlePhase (s + t) = circlePhase s * circlePhase t := by
  simp only [circlePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Negation law $e^{-2\pi i t} = (e^{2\pi i t})^{-1}$. -/
theorem circlePhase_neg (t : ℝ) : circlePhase (-t) = (circlePhase t)⁻¹ := by
  simp only [circlePhase, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- Subtraction law $e^{2\pi i (s - t)} = e^{2\pi i s} (e^{2\pi i t})^{-1}$. -/
theorem circlePhase_sub (s t : ℝ) : circlePhase (s - t) = circlePhase s * (circlePhase t)⁻¹ := by
  rw [sub_eq_add_neg, circlePhase_add, circlePhase_neg]

/-- Unit-shift invariance $e^{2\pi i (t + 1)} = e^{2\pi i t}$. -/
theorem circlePhase_add_one (t : ℝ) : circlePhase (t + 1) = circlePhase t := by
  rw [circlePhase_add, circlePhase_one, mul_one]

/-- The circle phase $t \mapsto e^{2\pi i t}$ is $1$-periodic. -/
theorem circlePhase_periodic : Function.Periodic circlePhase 1 := circlePhase_add_one

/-- Integer power law $(e^{2\pi i t})^k = e^{2\pi i k t}$ for $k \in \mathbb{Z}$. -/
theorem circlePhase_zpow (k : ℤ) (t : ℝ) : circlePhase t ^ k = circlePhase ((k : ℝ) * t) := by
  simp only [circlePhase, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

/-- Natural power law $(e^{2\pi i t})^k = e^{2\pi i k t}$ for $k \in \mathbb{N}$. -/
theorem circlePhase_pow (k : ℕ) (t : ℝ) : circlePhase t ^ k = circlePhase ((k : ℝ) * t) := by
  simpa using circlePhase_zpow (k : ℤ) t

/-- The circle phase has unit modulus $\|e^{2\pi i t}\| = 1$ for every $t \in \mathbb{R}$. -/
theorem norm_circlePhase (t : ℝ) : ‖circlePhase t‖ = 1 := by
  rw [circlePhase]
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Complex conjugation satisfies $\overline{e^{2\pi i t}} = e^{-2\pi i t}$. -/
theorem star_circlePhase (t : ℝ) : star (circlePhase t) = circlePhase (-t) := by
  rw [circlePhase_neg, Complex.star_def, circlePhase]
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

/-- Continuity of the circle phase $t \mapsto e^{2\pi i t}$ on $\mathbb{R}$. -/
theorem continuous_circlePhase : Continuous circlePhase :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Derivative formula $\frac{d}{dt} e^{2\pi i t} = 2\pi i e^{2\pi i t}$. -/
theorem hasDerivAt_circlePhase (t : ℝ) :
    HasDerivAt circlePhase (2 * Real.pi * Complex.I * circlePhase t) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * Complex.I * (x : ℂ))
      (2 * Real.pi * Complex.I) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp).const_mul (2 * Real.pi * Complex.I)
    simpa only [id_eq, Complex.ofReal_one, mul_one] using h1
  exact hlin.cexp.congr_deriv (by rw [mul_comm]; rfl)

/-- Orthogonality integral: $\int_0^1 e^{2\pi i k t}\,dt = \delta_{k, 0}$. -/
theorem integral_circlePhase_zpow (k : ℤ) :
    ∫ t in (0 : ℝ)..1, circlePhase t ^ k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hfk : ∀ t : ℝ, circlePhase t ^ k = circlePhase ((k : ℝ) * t) := circlePhase_zpow k
    simp_rw [hfk]
    have hc_ne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℂ := fun t ↦ (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ * circlePhase ((k : ℝ) * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (circlePhase ((k : ℝ) * t)) t := by
      intro t _
      have hkt : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * Complex.I * (((k : ℝ) * x : ℝ) : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) t := by
        have h1 := (hkt.ofReal_comp).const_mul (2 * Real.pi * Complex.I)
        simpa using h1
      have h1 : HasDerivAt (fun x : ℝ ↦ circlePhase ((k : ℝ) * x))
          (circlePhase ((k : ℝ) * t) * (2 * Real.pi * Complex.I * (k : ℂ))) t := hlin.cexp
      have h2 := h1.const_mul (2 * Real.pi * Complex.I * (k : ℂ))⁻¹
      convert h2 using 1
      calc circlePhase ((k : ℝ) * t)
          = ((2 * Real.pi * Complex.I * (k : ℂ))⁻¹ * (2 * Real.pi * Complex.I * (k : ℂ))) *
              circlePhase ((k : ℝ) * t) := by rw [inv_mul_cancel₀ hc_ne, one_mul]
        _ = (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
              (circlePhase ((k : ℝ) * t) * (2 * Real.pi * Complex.I * (k : ℂ))) := by ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ circlePhase ((k : ℝ) * t)) volume 0 1 :=
      (continuous_circlePhase.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have h1 : circlePhase ((k : ℝ) * 1) = 1 := by
      rw [← circlePhase_zpow, circlePhase_one, one_zpow]
    have h0 : circlePhase ((k : ℝ) * 0) = 1 := by simp
    rw [h1, h0, sub_self]

/-- The real Fejér kernel
$K_N(s) = \frac{1}{N + 1} \left\|\sum_{j=0}^N e^{2\pi i j s}\right\|^2$. -/
noncomputable def fejerKernel (N : ℕ) (s : ℝ) : ℝ :=
  (1 / ((N + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2

/-- Definitional formula for the real Fejér kernel `fejerKernel`. -/
theorem fejerKernel_def (N : ℕ) (s : ℝ) :
    fejerKernel N s =
      (1 / ((N + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2 := rfl

/-- Nonnegativity of the Fejér kernel: $0 \le K_N(s)$ for all $N \in \mathbb{N}$ and
$s \in \mathbb{R}$. -/
theorem fejerKernel_nonneg (N : ℕ) (s : ℝ) : 0 ≤ fejerKernel N s := by
  rw [fejerKernel_def]
  positivity

/-- The Fejér kernel $K_N$ is $1$-periodic on $\mathbb{R}$. -/
theorem fejerKernel_periodic (N : ℕ) : Function.Periodic (fejerKernel N) 1 := fun s ↦ by
  simp only [fejerKernel_def, circlePhase_add_one]

/-- Continuity of the Fejér kernel $K_N$ on $\mathbb{R}$. -/
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  have hdef : fejerKernel N = fun s ↦
      (1 / ((N + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2 :=
    funext (fejerKernel_def N)
  rw [hdef]
  refine continuous_const.mul ((continuous_norm.comp ?_).pow 2)
  exact continuous_finsetSum _ fun j _ ↦ continuous_circlePhase.pow j

/-- Complex trigonometric expansion of the Fejér kernel. -/
theorem fejerKernel_ofReal_eq (N : ℕ) (s : ℝ) :
    (fejerKernel N s : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * circlePhase s ^ k := by
  have hNpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne : circlePhase s ≠ 0 := fun h0 ↦ by
    have := norm_circlePhase s; rw [h0, norm_zero] at this; norm_num at this
  have hnorm_sq : ((‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range (N + 1), circlePhase s ^ j) *
        star (∑ l ∈ Finset.range (N + 1), circlePhase s ^ l) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : (∑ j ∈ Finset.range (N + 1), circlePhase s ^ j) *
        star (∑ l ∈ Finset.range (N + 1), circlePhase s ^ l) =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        circlePhase s ^ ((j : ℤ) + -(l : ℤ)) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_pow, star_circlePhase, circlePhase_neg, inv_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_neg, ← zpow_add₀ hne]
  rw [fejerKernel_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, hnorm_sq, hprod]
  have hpair : ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        circlePhase s ^ ((j : ℤ) + -(l : ℤ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((N + 1 : ℝ) - |(k : ℝ)| : ℝ) : ℂ) * circlePhase s ^ k := by
    rw [← Finset.sum_product']
    have hmap : ∀ x ∈ (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)),
        ((x.1 : ℤ) + -(x.2 : ℤ)) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rintro ⟨j, l⟩ hjl
      simp only [Finset.mem_product, Finset.mem_range] at hjl
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hconst : ∑ x ∈ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
        (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = k), circlePhase s ^ ((x.1 : ℤ) + -(x.2 : ℤ)) =
      (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = k)).card : ℂ) * circlePhase s ^ k := by
      calc _ = ∑ _x ∈ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
              (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = k), circlePhase s ^ k :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    have hcard : (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = k)).card : ℝ) = (N + 1 : ℝ) - |(k : ℝ)| := by
      by_cases hk0 : 0 ≤ k
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        have hm : m ≤ N := by omega
        have hbij : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = (m : ℤ))).card =
            (Finset.range (N + 1 - m)).card := by
          refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
            omega
          · intro x hx y hy hxy
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
            exact Prod.ext (by omega) hxy
          · intro l hl
            simp only [Finset.mem_range] at hl
            refine ⟨(l + m, l), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range, Nat.cast_sub (by omega)]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
        push_cast; ring
      · have hkneg : 0 ≤ -k := by omega
        obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hkneg
        have hk_eq : k = -(m : ℤ) := by omega
        subst hk_eq
        have hm : m ≤ N := by omega
        have hbij : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = -(m : ℤ))).card =
            (Finset.range (N + 1 - m)).card := by
          refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
            omega
          · intro x hx y hy hxy
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
            exact Prod.ext hxy (by omega)
          · intro j hj
            simp only [Finset.mem_range] at hj
            refine ⟨(j, j + m), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range, Nat.cast_sub (by omega)]
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        push_cast; ring
    have hcardC : ((((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun x ↦ (x.1 : ℤ) + -(x.2 : ℤ) = k)).card : ℝ) : ℂ) =
        (((N + 1 : ℝ) - |(k : ℝ)| : ℝ) : ℂ) := congrArg Complex.ofReal hcard
    simpa using hcardC
  rw [hpair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hreal : (1 / ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℝ) - |(k : ℝ)|) =
      1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) := by
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hN1] at hNpos ⊢
    field_simp [hNpos]
  exact_mod_cast hreal

/-- The Fejér kernel has unit integral over $[0, 1]$. -/
theorem integral_fejerKernel (N : ℕ) : ∫ s in (0 : ℝ)..1, fejerKernel N s = 1 := by
  have hC : ((∫ s in (0 : ℝ)..1, fejerKernel N s : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [fejerKernel_ofReal_eq]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_circlePhase_zpow]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exfalso; apply h0; simp
    · intro k _
      exact (continuous_const.mul (continuous_circlePhase.zpow₀ _ fun t ↦ Or.inl fun h0 ↦ by
        have := norm_circlePhase t; rw [h0, norm_zero] at this; norm_num at this)
        ).intervalIntegrable 0 1
  exact Complex.ofReal_injective hC

/-- Pointwise off-origin bound for the Fejér kernel: for $s \in \mathbb{R}$ with
$e^{2\pi i s} \neq 1$, $K_N(s) \le \frac{4}{(N + 1) \|1 - e^{2\pi i s}\|^2}$. -/
theorem fejerKernel_le_of_circlePhase_ne_one (N : ℕ) {s : ℝ} (hs : circlePhase s ≠ 1) :
    fejerKernel N s ≤ 4 / (((N + 1 : ℕ) : ℝ) * ‖1 - circlePhase s‖ ^ 2) := by
  have hne : 1 - circlePhase s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hgeom : (∑ j ∈ Finset.range (N + 1), circlePhase s ^ j) * (1 - circlePhase s) =
      1 - circlePhase s ^ (N + 1) := by
    have h := geom_sum_mul (circlePhase s) (N + 1)
    calc (∑ j ∈ Finset.range (N + 1), circlePhase s ^ j) * (1 - circlePhase s)
        = -((∑ j ∈ Finset.range (N + 1), circlePhase s ^ j) * (circlePhase s - 1)) := by ring
      _ = -(circlePhase s ^ (N + 1) - 1) := by rw [h]
      _ = 1 - circlePhase s ^ (N + 1) := by ring
  have hnum : ‖1 - circlePhase s ^ (N + 1)‖ ≤ 2 := by
    calc ‖1 - circlePhase s ^ (N + 1)‖
        ≤ ‖(1 : ℂ)‖ + ‖circlePhase s ^ (N + 1)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, norm_pow, norm_circlePhase, one_pow]
      _ = 2 := by norm_num
  have hsum_le : ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ * ‖1 - circlePhase s‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum
  have hden_pos : 0 < ‖1 - circlePhase s‖ := norm_pos_iff.mpr hne
  have hsum_div : ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ≤ 2 / ‖1 - circlePhase s‖ :=
    (le_div_iff₀ hden_pos).mpr hsum_le
  have hsq : ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2 ≤
      4 / ‖1 - circlePhase s‖ ^ 2 := by
    calc ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2
        ≤ (2 / ‖1 - circlePhase s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_div 2
      _ = 4 / ‖1 - circlePhase s‖ ^ 2 := by ring
  rw [fejerKernel_def]
  calc (1 / ((N + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (N + 1), circlePhase s ^ j‖ ^ 2
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (4 / ‖1 - circlePhase s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 / (((N + 1 : ℕ) : ℝ) * ‖1 - circlePhase s‖ ^ 2) := by ring

/-- Periodic extension of a loop $f \in \mathrm{UnitalLoop}\, R$ to $\mathbb{R}$. -/
noncomputable def UnitalLoop.periodicExt {R : Type*} [CStarAlgebra R]
    (f : UnitalLoop R) (t : ℝ) : R :=
  f.toContinuousMap ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩

/-- The periodic extension `f.periodicExt` is $1$-periodic on $\mathbb{R}$. -/
theorem UnitalLoop.periodicExt_periodic {R : Type*} [CStarAlgebra R] (f : UnitalLoop R) :
    Function.Periodic f.periodicExt 1 := fun t ↦ by
  simp [UnitalLoop.periodicExt, Int.fract_add_one]

/-- On the unit interval $[0, 1]$, `f.periodicExt` agrees with `f.toContinuousMap`. -/
theorem UnitalLoop.periodicExt_eq_of_mem_Icc {R : Type*} [CStarAlgebra R] (f : UnitalLoop R)
    (t : unitInterval) : f.periodicExt (t : ℝ) = f.toContinuousMap t := by
  by_cases ht : (t : ℝ) = 1
  · have ht1 : t = 1 := Subtype.ext ht
    subst ht1
    simp only [UnitalLoop.periodicExt, Set.Icc.coe_one, Int.fract_one]
    exact f.apply_zero_eq_one
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    simp only [UnitalLoop.periodicExt, Int.fract_eq_self.mpr ⟨t.property.1, hlt⟩]

/-- Continuity of the periodic extension `f.periodicExt` on $\mathbb{R}$. -/
theorem UnitalLoop.continuous_periodicExt {R : Type*} [CStarAlgebra R] (f : UnitalLoop R) :
    Continuous f.periodicExt := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx : Int.fract x₀ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hf0 := Metric.continuousAt_iff.mp (f.toContinuousMap.continuous.continuousAt (x := 0))
      ε hε
    have hf1 := Metric.continuousAt_iff.mp (f.toContinuousMap.continuous.continuousAt (x := 1))
      ε hε
    obtain ⟨δ₀, hδ₀, h0⟩ := hf0
    obtain ⟨δ₁, hδ₁, h1⟩ := hf1
    refine ⟨min (min δ₀ δ₁) (1 / 2), lt_min (lt_min hδ₀ hδ₁) (by norm_num), fun x hdist ↦ ?_⟩
    have hfx₀ : f.periodicExt x₀ = f.toContinuousMap 0 := by
      simp [UnitalLoop.periodicExt, hx]
    rw [hfx₀]
    have hfl : (⌊x₀⌋ : ℝ) = x₀ := by linarith [Int.fract_add_floor x₀]
    rw [Real.dist_eq] at hdist
    have hd_half : |x - x₀| < 1 / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hd0 : |x - x₀| < δ₀ := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
    have hd1 : |x - x₀| < δ₁ := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
    by_cases hge : x₀ ≤ x
    · have hflx : ⌊x⌋ = ⌊x₀⌋ := by
        rw [Int.floor_eq_iff, hfl]
        exact ⟨hge, by linarith [(abs_lt.mp hd_half).2]⟩
      have hfr : Int.fract x = x - x₀ := by rw [Int.fract, hflx, hfl]
      refine h0 ?_
      change |Int.fract x - 0| < δ₀
      rw [hfr, sub_zero, abs_of_nonneg (sub_nonneg.mpr hge)]
      exact lt_of_eq_of_lt (abs_of_nonneg (sub_nonneg.mpr hge)).symm hd0
    · have hlt : x < x₀ := not_le.mp hge
      have hflx : ⌊x⌋ = ⌊x₀⌋ - 1 := by
        rw [Int.floor_eq_iff]; push_cast; rw [hfl]
        exact ⟨by linarith [(abs_lt.mp hd_half).1], by linarith⟩
      have hfr : Int.fract x = x - x₀ + 1 := by rw [Int.fract, hflx]; push_cast; rw [hfl]; ring
      rw [f.apply_zero_eq_one]
      refine h1 ?_
      change |Int.fract x - 1| < δ₁
      rw [hfr]; simpa using hd1
  · have hpos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm hx)
    have hlt1 : Int.fract x₀ < 1 := Int.fract_lt_one x₀
    have hfr_cont : ContinuousAt Int.fract x₀ := by
      have hev : ∀ᶠ x in 𝓝 x₀, Int.fract x = x - (⌊x₀⌋ : ℝ) := by
        have hopen : IsOpen (Set.Ioo ((⌊x₀⌋ : ℝ)) ((⌊x₀⌋ : ℝ) + 1)) := isOpen_Ioo
        have hmem : x₀ ∈ Set.Ioo ((⌊x₀⌋ : ℝ)) ((⌊x₀⌋ : ℝ) + 1) := by
          constructor <;> linarith [Int.fract_add_floor x₀]
        filter_upwards [hopen.mem_nhds hmem] with x hxmem
        have hfl : ⌊x⌋ = ⌊x₀⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hxmem.1, hxmem.2⟩
        rw [Int.fract, hfl]
      exact ContinuousAt.congr (continuousAt_id.sub continuousAt_const)
        (hev.mono fun _ h ↦ h.symm)
    have hsub_cont : ContinuousAt (fun x : ℝ ↦
        (⟨Int.fract x, Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩ : unitInterval)) x₀ :=
      tendsto_subtype_rng.mpr hfr_cont
    exact f.toContinuousMap.continuous.continuousAt.comp hsub_cont

/-- **Fejér uniform approximation for unital loops**: every $f \in \mathrm{UnitalLoop}\, R$ is
uniformly approximated within any $\varepsilon > 0$ by a finite Laurent polynomial
$\sum_{k=-N}^N e^{2\pi i k t} c_k$. -/
theorem exists_laurentPoly_norm_sub_lt {R : Type*} [CStarAlgebra R]
    (f : UnitalLoop R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℤ → R),
      ∀ t : unitInterval,
        ‖f.toContinuousMap t -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k‖ < ε := by
  have huc : UniformContinuous f.periodicExt := by
    have hcomp : UniformContinuousOn f.periodicExt (Set.Icc (-1 : ℝ) 2) :=
      isCompact_Icc.uniformContinuousOn_of_continuous f.continuous_periodicExt.continuousOn
    rw [Metric.uniformContinuous_iff]
    intro η hη
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp hcomp η hη
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun x y hxy ↦ ?_⟩
    set k : ℤ := ⌊x⌋
    have hx' : x - k ∈ Set.Icc (-1 : ℝ) 2 := by
      have := Int.fract_nonneg x; have := Int.fract_lt_one x
      rw [Int.fract] at *; constructor <;> linarith
    have hy' : y - k ∈ Set.Icc (-1 : ℝ) 2 := by
      have h1 := Real.dist_eq x y ▸ hxy
      have h2 : |x - y| < 1 / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
      have := abs_lt.mp h2
      have := Int.fract_nonneg x; have := Int.fract_lt_one x
      rw [Int.fract] at *; constructor <;> linarith
    have hpx : f.periodicExt (x - k) = f.periodicExt x := by
      have h := f.periodicExt_periodic.int_mul (-k) x
      simpa [sub_eq_add_neg, zsmul_eq_mul] using h
    have hpy : f.periodicExt (y - k) = f.periodicExt y := by
      have h := f.periodicExt_periodic.int_mul (-k) y
      simpa [sub_eq_add_neg, zsmul_eq_mul] using h
    rw [← hpx, ← hpy]
    refine hδ_prop (x - k) hx' (y - k) hy' ?_
    rw [Real.dist_eq] at hxy ⊢
    have : (x - k) - (y - k) = x - y := by ring
    rw [this]
    exact lt_of_lt_of_le hxy (min_le_left _ _)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  set δ' : ℝ := min (δ / 2) (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hmin_pos : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc δ' (1 - δ'), m ≤ ‖1 - circlePhase s‖ ^ 2 := by
    have hne : Set.Icc δ' (1 - δ') |>.Nonempty := ⟨1 / 2, by linarith, by linarith⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖1 - circlePhase s‖ ^ 2) (Set.Icc δ' (1 - δ')) :=
      ((continuous_norm.comp (continuous_const.sub continuous_circlePhase)).pow 2).continuousOn
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    refine ⟨‖1 - circlePhase s₀‖ ^ 2, ?_, fun s hs ↦ hmin hs⟩
    have hne1 : circlePhase s₀ ≠ 1 := by
      intro h1
      rw [circlePhase, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : (s₀ : ℝ) = (k : ℝ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hEq : (s₀ : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc 2 * Real.pi * Complex.I * (s₀ : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
        exact Complex.ofReal_injective (by simpa using hEq)
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith [hs₀.1]
      have hk1 : (k : ℝ) < 1 := by linarith [hs₀.2]
      have hk0' : 0 < k := Int.cast_pos.mp hk0
      have hk1' : k < 1 := by exact_mod_cast hk1
      omega
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm))
  obtain ⟨m, hm_pos, hm_le⟩ := hmin_pos
  set M : ℝ := 2 * ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * M / (m * ε))
  let c : ℤ → R := fun k ↦
    (((1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
      ∫ u in (0 : ℝ)..1, (circlePhase u ^ (-k)) • f.periodicExt u
  refine ⟨N, c, fun t ↦ ?_⟩
  have hconv : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k =
      ∫ s in (0 : ℝ)..1, (fejerKernel N s : ℂ) • f.periodicExt ((t : ℝ) - s) := by
    have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        circlePhase (t : ℝ) ^ k • c k =
          ∫ u in (0 : ℝ)..1,
            ((((1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
              circlePhase ((t : ℝ) - u) ^ k) • f.periodicExt u := fun k _ ↦ by
      dsimp only [c]
      rw [smul_smul, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [smul_smul, circlePhase_sub, mul_zpow, inv_zpow, ← zpow_neg]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
    · have hper : ∫ u in (0 : ℝ)..1,
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((((1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
              circlePhase ((t : ℝ) - u) ^ k) • f.periodicExt u) =
        ∫ u in (0 : ℝ)..1, (fejerKernel N ((t : ℝ) - u) : ℂ) • f.periodicExt u := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [← Finset.sum_smul, ← fejerKernel_ofReal_eq]
      rw [hper]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ (fejerKernel N ((t : ℝ) - u) : ℂ) • f.periodicExt u) (t : ℝ) (a := 0) (b := 1)
      have hsimp : ∫ s in (0 : ℝ)..1, (fejerKernel N s : ℂ) • f.periodicExt ((t : ℝ) - s) =
          ∫ u in ((t : ℝ) - 1)..(t : ℝ), (fejerKernel N ((t : ℝ) - u) : ℂ) • f.periodicExt u := by
        simpa [sub_zero, sub_sub_cancel] using hcomp
      rw [hsimp]
      have hper2 : Function.Periodic
          (fun u : ℝ ↦ (fejerKernel N ((t : ℝ) - u) : ℂ) • f.periodicExt u) 1 := fun u ↦ by
        dsimp only
        have h1 : fejerKernel N ((t : ℝ) - (u + 1)) = fejerKernel N ((t : ℝ) - u) := by
          have heq : (t : ℝ) - u = ((t : ℝ) - (u + 1)) + 1 := by ring
          rw [heq, fejerKernel_periodic N]
        have h2 : f.periodicExt (u + 1) = f.periodicExt u := f.periodicExt_periodic u
        rw [h1, h2]
      have hshift := hper2.intervalIntegral_add_eq ((t : ℝ) - 1) 0
      simpa [sub_add_cancel, zero_add] using hshift.symm
    · intro k _
      have hc : Continuous (fun u : ℝ ↦
          ((((1 - |(k : ℝ)| / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            circlePhase ((t : ℝ) - u) ^ k) • f.periodicExt u) :=
        (continuous_const.mul ((continuous_circlePhase.comp
          (continuous_const.sub continuous_id)).zpow₀ _ fun u ↦ Or.inl fun h0 ↦ by
            have h0' : circlePhase ((t : ℝ) - u) = 0 := h0
            have := norm_circlePhase ((t : ℝ) - u)
            rw [h0', norm_zero] at this; norm_num at this)).smul f.continuous_periodicExt
      exact hc.intervalIntegrable 0 1
  rw [hconv]
  have hft : f.toContinuousMap t =
      ∫ s in (0 : ℝ)..1, (fejerKernel N s : ℂ) • f.periodicExt (t : ℝ) := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
      integral_fejerKernel, Complex.ofReal_one, one_smul, f.periodicExt_eq_of_mem_Icc]
  rw [hft, ← intervalIntegral.integral_sub]
  · have hsub_eq : ∀ s : ℝ,
        (fejerKernel N s : ℂ) • f.periodicExt (t : ℝ) -
          (fejerKernel N s : ℂ) • f.periodicExt ((t : ℝ) - s) =
        (fejerKernel N s : ℂ) • (f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s)) :=
      fun s ↦ (smul_sub _ _ _).symm
    simp_rw [hsub_eq]
    have hbound : ‖∫ s in (0 : ℝ)..1, (fejerKernel N s : ℂ) •
        (f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s))‖ ≤
        ∫ s in (0 : ℝ)..1,
          fejerKernel N s * ‖f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s)‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N s)]
    refine lt_of_le_of_lt hbound ?_
    let g : ℝ → ℝ := fun s ↦
      fejerKernel N s * ‖f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s)‖
    have hg_cont : Continuous g :=
      (continuous_fejerKernel N).mul (continuous_norm.comp
        (continuous_const.sub (f.continuous_periodicExt.comp
          (continuous_const.sub continuous_id))))
    have hsplit1 : ∫ s in (0 : ℝ)..1, g s =
        (∫ s in (0 : ℝ)..δ', g s) + (∫ s in δ'..(1 - δ'), g s) + (∫ s in (1 - δ')..1, g s) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hg_cont.intervalIntegrable 0 δ') (hg_cont.intervalIntegrable δ' (1 - δ'))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hg_cont.intervalIntegrable 0 (1 - δ')) (hg_cont.intervalIntegrable (1 - δ') 1)
      linarith
    rw [hsplit1]
    have hnear1 : ∫ s in (0 : ℝ)..δ', g s ≤
        ∫ s in (0 : ℝ)..δ', fejerKernel N s * (ε / 2) := by
      refine intervalIntegral.integral_mono_on hδ'_pos.le
        (hg_cont.intervalIntegrable 0 δ')
        (((continuous_fejerKernel N).mul continuous_const).intervalIntegrable 0 δ')
        fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg N s)
      have hdist : dist (t : ℝ) ((t : ℝ) - s) < δ := by
        rw [Real.dist_eq, sub_sub_cancel, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 hδ'_lt
      exact le_of_lt (by simpa [dist_eq_norm] using hδ_prop hdist)
    have hnear2 : ∫ s in (1 - δ')..1, g s ≤
        ∫ s in (1 - δ')..1, fejerKernel N s * (ε / 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hg_cont.intervalIntegrable (1 - δ') 1)
        (((continuous_fejerKernel N).mul continuous_const).intervalIntegrable (1 - δ') 1)
        fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg N s)
      have hper_eq : f.periodicExt ((t : ℝ) - s) = f.periodicExt ((t : ℝ) - s + 1) :=
        (f.periodicExt_periodic ((t : ℝ) - s)).symm
      rw [hper_eq]
      have hdist : dist (t : ℝ) ((t : ℝ) - s + 1) < δ := by
        rw [Real.dist_eq]
        have heq : (t : ℝ) - ((t : ℝ) - s + 1) = -(1 - s) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        have : 1 - s ≤ δ' := by linarith [hs.1]
        exact lt_of_le_of_lt this hδ'_lt
      exact le_of_lt (by simpa [dist_eq_norm] using hδ_prop hdist)
    have hnear_sum : (∫ s in (0 : ℝ)..δ', fejerKernel N s * (ε / 2)) +
        (∫ s in (1 - δ')..1, fejerKernel N s * (ε / 2)) ≤ ε / 2 := by
      have hK_int : ∀ a b : ℝ, ∫ s in a..b, fejerKernel N s * (ε / 2) =
          (∫ s in a..b, fejerKernel N s) * (ε / 2) := fun a b ↦
        intervalIntegral.integral_mul_const _ _
      rw [hK_int, hK_int, ← add_mul]
      have hmid_nn : 0 ≤ ∫ s in δ'..(1 - δ'), fejerKernel N s :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ fejerKernel_nonneg N s
      have htot : (∫ s in (0 : ℝ)..δ', fejerKernel N s) +
          (∫ s in δ'..(1 - δ'), fejerKernel N s) +
          (∫ s in (1 - δ')..1, fejerKernel N s) = 1 := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((continuous_fejerKernel N).intervalIntegrable 0 δ')
          ((continuous_fejerKernel N).intervalIntegrable δ' (1 - δ'))
        have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((continuous_fejerKernel N).intervalIntegrable 0 (1 - δ'))
          ((continuous_fejerKernel N).intervalIntegrable (1 - δ') 1)
        linarith [integral_fejerKernel N]
      nlinarith
    have hfar : ∫ s in δ'..(1 - δ'), g s < ε / 2 := by
      have hbound_mid : ∫ s in δ'..(1 - δ'), g s ≤
          ∫ _s in δ'..(1 - δ'), (4 / (((N + 1 : ℕ) : ℝ) * m)) * M := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hg_cont.intervalIntegrable δ' (1 - δ'))
          (intervalIntegrable_const) fun s hs ↦ ?_
        have hK_le : fejerKernel N s ≤ 4 / (((N + 1 : ℕ) : ℝ) * m) := by
          have hm_s : m ≤ ‖1 - circlePhase s‖ ^ 2 := hm_le s hs
          have hne1 : circlePhase s ≠ 1 := by
            intro h1
            have : ‖1 - circlePhase s‖ ^ 2 = 0 := by simp [h1]
            linarith
          refine (fejerKernel_le_of_circlePhase_ne_one N hne1).trans ?_
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hm_s (by positivity))
        have hdiff_le : ‖f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s)‖ ≤ M := by
          calc ‖f.periodicExt (t : ℝ) - f.periodicExt ((t : ℝ) - s)‖
              ≤ ‖f.periodicExt (t : ℝ)‖ + ‖f.periodicExt ((t : ℝ) - s)‖ := norm_sub_le _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_apply_le _) (f.norm_apply_le _)
            _ ≤ M := by linarith
        exact mul_le_mul hK_le hdiff_le (norm_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound_mid
      have hlen : 1 - δ' - δ' ≤ 1 := by linarith
      have hN1 : (8 * M / (m * ε)) < ((N + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hmul : (4 / (((N + 1 : ℕ) : ℝ) * m)) * M < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have h1 : 8 * M < ((N + 1 : ℕ) : ℝ) * (m * ε) := (div_lt_iff₀ (by positivity)).mp hN1
        nlinarith
      calc ∫ s in δ'..(1 - δ'), g s
          ≤ (1 - δ' - δ') * ((4 / (((N + 1 : ℕ) : ℝ) * m)) * M) := hbound_mid
        _ ≤ 1 * ((4 / (((N + 1 : ℕ) : ℝ) * m)) * M) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (4 / (((N + 1 : ℕ) : ℝ) * m)) * M := one_mul _
        _ < ε / 2 := hmul
    linarith
  · exact ((Complex.continuous_ofReal.comp (continuous_fejerKernel N)).smul
      continuous_const).intervalIntegrable 0 1
  · exact ((Complex.continuous_ofReal.comp (continuous_fejerKernel N)).smul
      (f.continuous_periodicExt.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1

end FejerApproximation

end CStarAlgebra
