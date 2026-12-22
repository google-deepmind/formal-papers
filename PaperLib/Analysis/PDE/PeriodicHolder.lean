module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Hölder Spaces, Torus Calculus, and Stationary Phase on `T^d`

Smooth calculus, spatial $C^m$ and $C^{m,\alpha}$ Hölder seminorms and norms, bilinear Leibniz
and interpolation inequalities, and high-frequency stationary phase integral estimates on the
canonical $2\pi$-periodic $d$-dimensional torus `Torus d = Fin d → AddCircle (2 * Real.pi)`.
All results are proved under standard Lean axioms.

## Main declarations

- **Torus, lift & measure**: `PeriodicPDE.Torus`, `PeriodicPDE.Torus3`, `PeriodicPDE.Vec3`,
  `PeriodicPDE.Mat3`, `PeriodicPDE.toTorus`, `PeriodicPDE.torusRepr`, `PeriodicPDE.lift`,
  `PeriodicPDE.torusEquivUnitAddTorus`, `PeriodicPDE.torusHomeomorphUnitAddTorus`,
  `PeriodicPDE.volume_torus_univ`, `PeriodicPDE.integral_torus_eq_Ioc`,
  `PeriodicPDE.integral_torus_eq_Icc`, `PeriodicPDE.integral_torus_eq_unitAddTorus`,
  `PeriodicPDE.torusAvg`.
- **Smoothness & operators**: `PeriodicPDE.IsPeriodicSmooth`, `PeriodicPDE.pDeriv`,
  `PeriodicPDE.pGrad`, `PeriodicPDE.pDiv`, `PeriodicPDE.pMatDiv`, `PeriodicPDE.pCurl`,
  `PeriodicPDE.pLaplacian`, `PeriodicPDE.pDiv_pCurl_eq_zero`,
  `PeriodicPDE.integral_pDeriv_eq_zero`, `PeriodicPDE.integral_mul_pDeriv_eq_neg`.
- **Hölder norms, bilinear & interpolation**: `PeriodicPDE.supNorm`, `PeriodicPDE.derivSeminorm`,
  `PeriodicPDE.holderSeminorm`, `PeriodicPDE.cmNorm`, `PeriodicPDE.holderNorm`,
  `PeriodicPDE.holderSeminorm_zero_bilin_le`, `PeriodicPDE.derivSeminorm_bilin_le`,
  `PeriodicPDE.holderSeminorm_bilin_le`, `PeriodicPDE.cmNorm_bilin_le`,
  `PeriodicPDE.holderSeminorm_le_rpow_mul_rpow`, `PeriodicPDE.holderSeminorm_le_eps`,
  `PeriodicPDE.exists_derivSeminorm_le_mul_add_supNorm`.
- **Oscillatory exponentials & stationary phase**: `PeriodicPDE.freqVec`, `PeriodicPDE.oscExp`,
  `PeriodicPDE.pDeriv_oscExp`, `PeriodicPDE.pLaplacian_oscExp`,
  `PeriodicPDE.derivSeminorm_oscExp_le`, `PeriodicPDE.holderSeminorm_oscExp_le`,
  `PeriodicPDE.integral_oscExp_eq_zero`, `PeriodicPDE.norm_integral_mul_oscExp_le`,
  `PeriodicPDE.norm_integral_mul_oscExp_le_div_pow`.

## References

* Tao Tao, Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*,
  arXiv:1511.03448 (2015) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

universe u

open scoped ContDiff NNReal ENNReal InnerProductSpace Gradient Laplacian Matrix.Norms.Frobenius
open scoped Pointwise
open MeasureTheory Set Filter Topology

namespace PeriodicPDE

/-- Scoped positivity witness for the canonical torus period `2 * π`. -/
scoped instance instPeriodicPDEFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## Section 1: Canonical $2\pi$-Periodic Torus, Lift, and Haar Measure -/

/-- Canonical $2\pi$-periodic $d$-dimensional torus $(\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (2 * Real.pi)
/-- Canonical three-dimensional $2\pi$-periodic torus $(\mathbb{R} / 2\pi\mathbb{Z})^3$. -/
abbrev Torus3 := Torus 3
/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
/-- Space of $3 \times 3$ real matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin d)` to `Torus d`. -/
def toTorus (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Torus d :=
  fun i ↦ (x.ofLp i : AddCircle (2 * Real.pi))
theorem toTorus_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    toTorus d x = fun i ↦ (x.ofLp i : AddCircle (2 * Real.pi)) := by rfl
@[simp] theorem toTorus_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toTorus d x i = (x.ofLp i : AddCircle (2 * Real.pi)) := by rfl
@[simp] theorem toTorus_zero (d : ℕ) : toTorus d 0 = 0 := by ext i; simp
@[simp] theorem toTorus_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    toTorus d (-x) = -toTorus d x := by ext i; simp [QuotientAddGroup.mk_neg]
@[simp] theorem toTorus_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    toTorus d (x + y) = toTorus d x + toTorus d y := by ext i; simp [QuotientAddGroup.mk_add]
@[simp] theorem toTorus_sub (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    toTorus d (x - y) = toTorus d x - toTorus d y := by ext i; simp [QuotientAddGroup.mk_sub]
theorem continuous_toTorus (d : ℕ) : Continuous (toTorus d) :=
  continuous_pi fun i ↦
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
theorem surjective_toTorus (d : ℕ) : Function.Surjective (toTorus d) := fun x ↦
  ⟨WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ), by ext i; simp⟩
theorem toTorus_add_two_pi_int (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    toTorus d (x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) = toTorus d x := by
  ext i; simp only [toTorus_apply, PiLp.add_apply]
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k i), ?_⟩)
  simp only [zsmul_eq_mul, Int.cast_neg, neg_mul]; ring
theorem toTorus_add_single_two_pi (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toTorus d (x + EuclideanSpace.single i (2 * Real.pi)) = toTorus d x := by
  rw [show EuclideanSpace.single i (2 * Real.pi) =
      WithLp.toLp 2 fun j ↦ (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) * (2 * Real.pi) by
    ext j; by_cases hij : j = i <;> simp [hij]]
  exact toTorus_add_two_pi_int d x (Pi.single i 1)
theorem toTorus_eq_iff (d : ℕ) {x y : EuclideanSpace ℝ (Fin d)} :
    toTorus d x = toTorus d y ↔
      ∃ k : Fin d → ℤ, y = x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (toTorus_add_two_pi_int d x k).symm⟩
  have hc : ∀ i : Fin d, ∃ m : ℤ, y.ofLp i = x.ofLp i + (m : ℝ) * (2 * Real.pi) := fun i ↦ by
    have hi := congrFun h i; simp only [toTorus_apply] at hi
    rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi) with ⟨m, hm⟩
    exact ⟨m, by simp only [zsmul_eq_mul] at hm; linarith⟩
  choose k hk using hc; exact ⟨k, by ext i; simpa using hk i⟩

/-- Canonical representative in `[0, 2π)^d` of a point on `Torus d`. -/
def torusRepr {d : ℕ} (x : Torus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ)
theorem torusRepr_def {d : ℕ} (x : Torus d) :
    torusRepr x = WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ) := by rfl
@[simp] theorem torusRepr_apply {d : ℕ} (x : Torus d) (i : Fin d) :
    torusRepr x i = (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ) := by rfl
@[simp] theorem toTorus_torusRepr {d : ℕ} (x : Torus d) : toTorus d (torusRepr x) = x := by
  ext i; simp [torusRepr_def]

/-- Additive equivalence between `Torus d` and `UnitAddTorus (Fin d)`. -/
def torusEquivUnitAddTorus (d : ℕ) : Torus d ≃+ UnitAddTorus (Fin d) :=
  AddEquiv.piCongrRight fun _ ↦
    AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
theorem torusEquivUnitAddTorus_def (d : ℕ) : torusEquivUnitAddTorus d =
    AddEquiv.piCongrRight fun _ ↦
      AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero := by rfl
@[simp] theorem torusEquivUnitAddTorus_apply (d : ℕ) (x : Torus d) (i : Fin d) :
    torusEquivUnitAddTorus d x i =
      AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero (x i) := by rfl
@[simp] theorem torusEquivUnitAddTorus_symm_apply (d : ℕ) (y : UnitAddTorus (Fin d)) (i : Fin d) :
    (torusEquivUnitAddTorus d).symm y i =
      (AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero).symm (y i) := by
  rfl
theorem torusEquivUnitAddTorus_toTorus (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusEquivUnitAddTorus d (toTorus d x) =
      UnitAddTorus.ofEuclidean d ((2 * Real.pi)⁻¹ • x) := by
  ext i; simp [torusEquivUnitAddTorus_apply, UnitAddTorus.ofEuclidean_apply,
    AddCircle.equivAddCircle_apply_mk, mul_comm]
theorem torusEquivUnitAddTorus_symm_ofEuclidean (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    (torusEquivUnitAddTorus d).symm (UnitAddTorus.ofEuclidean d y) =
      toTorus d ((2 * Real.pi) • y) := by
  ext i; simp [torusEquivUnitAddTorus_symm_apply, UnitAddTorus.ofEuclidean_apply,
    AddCircle.equivAddCircle_symm_apply_mk, mul_comm]

/-- Homeomorphism between `Torus d` and `UnitAddTorus (Fin d)`. -/
def torusHomeomorphUnitAddTorus (d : ℕ) : Torus d ≃ₜ UnitAddTorus (Fin d) :=
  Homeomorph.piCongrRight fun _ ↦
    AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
theorem torusHomeomorphUnitAddTorus_def (d : ℕ) : torusHomeomorphUnitAddTorus d =
    Homeomorph.piCongrRight fun _ ↦
      AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero := by rfl
@[simp] theorem torusHomeomorphUnitAddTorus_apply (d : ℕ) (x : Torus d) (i : Fin d) :
    torusHomeomorphUnitAddTorus d x i =
      AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero (x i) := by rfl
theorem isOpenQuotientMap_toTorus (d : ℕ) : IsOpenQuotientMap (toTorus d) := by
  let hscale : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.trans (Homeomorph.piCongrRight fun _ ↦
      Homeomorph.mulLeft₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  rw [show toTorus d = (torusHomeomorphUnitAddTorus d).symm ∘
      (fun x : Fin d → ℝ ↦ (fun i ↦ (x i : UnitAddCircle) : UnitAddTorus (Fin d))) ∘ hscale by
    ext x i; change toTorus d x i =
      (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero).symm
        (((2 * Real.pi)⁻¹ * x.ofLp i : ℝ) : UnitAddCircle)
    rw [AddCircle.homeomorphAddCircle_symm_apply_mk, inv_one, one_mul, toTorus_apply]
    exact (congrArg ((↑) : ℝ → AddCircle (2 * Real.pi))
      (by field_simp [Real.two_pi_pos.ne'])).symm]
  exact ((torusHomeomorphUnitAddTorus d).symm.isOpenQuotientMap).comp
    (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp hscale.isOpenQuotientMap)

/-- Lift of a function on `Torus d` to a $2\pi\mathbb{Z}^d$-periodic map on $\mathbb{R}^d$. -/
def lift {d : ℕ} {F : Type*} (f : Torus d → F) : EuclideanSpace ℝ (Fin d) → F := f ∘ toTorus d
theorem lift_def {d : ℕ} {F : Type*} (f : Torus d → F) : lift f = f ∘ toTorus d := by rfl
@[simp] theorem lift_apply {d : ℕ} {F : Type*} (f : Torus d → F) (x : EuclideanSpace ℝ (Fin d)) :
    lift f x = f (toTorus d x) := by rfl
theorem lift_add {d : ℕ} {F : Type*} [Add F] (f g : Torus d → F) :
    lift (f + g) = lift f + lift g := by rfl
theorem lift_sub {d : ℕ} {F : Type*} [Sub F] (f g : Torus d → F) :
    lift (f - g) = lift f - lift g := by rfl
theorem lift_smul {d : ℕ} {𝕜 F : Type*} [SMul 𝕜 F] (c : 𝕜) (f : Torus d → F) :
    lift (c • f) = c • lift f := by rfl
theorem lift_periodic {d : ℕ} {F : Type*} (f : Torus d → F) (i : Fin d) :
    Function.Periodic (lift f) (EuclideanSpace.single i (2 * Real.pi)) := fun x ↦ by
  simp only [lift_apply, toTorus_add_single_two_pi]
theorem lift_periodic_int {d : ℕ} {F : Type*} (f : Torus d → F) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lift f (x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) = lift f x := by
  simp only [lift_apply, toTorus_add_two_pi_int]
theorem continuous_lift_iff {d : ℕ} {F : Type*} [TopologicalSpace F] (f : Torus d → F) :
    Continuous (lift f) ↔ Continuous f :=
  ⟨fun h ↦ (isOpenQuotientMap_toTorus d).isQuotientMap.continuous_iff.mpr h,
   fun h ↦ h.comp (continuous_toTorus d)⟩

/-! ### Haar measure and integration on `Torus d` -/

theorem volume_torus_univ (d : ℕ) :
    (volume : Measure (Torus d)) Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [show (Set.univ : Set (Torus d)) = Set.univ.pi fun _ ↦ Set.univ by ext x; simp,
    MeasureTheory.volume_pi_pi]
  simp [AddCircle.measure_univ, ENNReal.ofReal_pow Real.two_pi_pos.le]
theorem volume_torus_real (d : ℕ) :
    (volume : Measure (Torus d)).real Set.univ = (2 * Real.pi) ^ d := by
  rw [Measure.real, volume_torus_univ, ENNReal.toReal_ofReal (by positivity)]

private def piAddCircleMeasurableEquivIoc (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    (Fin d → AddCircle T) ≃ᵐ {x : Fin d → ℝ // ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + T)} :=
  (MeasurableEquiv.piCongrRight fun _ ↦ AddCircle.measurableEquivIoc T 0).trans
    MeasurableEquiv.subtypePiEquivPi.symm
private lemma measurePreserving_piAddCircleMeasurableEquivIoc (d : ℕ) (T : ℝ) [Fact (0 < T)] :
    MeasurePreserving (piAddCircleMeasurableEquivIoc d T) volume
      (Measure.comap Subtype.val volume) := by
  refine (⟨(piAddCircleMeasurableEquivIoc d T).symm.measurable, symm ?_⟩ :
    MeasurePreserving (piAddCircleMeasurableEquivIoc d T).symm _ _).symm
  have hcomp := Measure.map_map (μ := volume.comap Subtype.val)
    (.of_eval (f := fun x : Fin d → ℝ ↦ (fun i ↦ (x i : AddCircle T) : Fin d → AddCircle T))
      fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)) measurable_subtypeVal
    (α := {x : Fin d → ℝ // ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + T)})
  simp only [Function.comp_def] at hcomp
  rw [show ⇑(piAddCircleMeasurableEquivIoc d T).symm = fun x i ↦ (x.val i : AddCircle T) from rfl,
    ← hcomp]
  convert (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    AddCircle.measurePreserving_mk T 0).map_eq.symm
  · convert! (map_comap_subtypeVal
      (MeasurableSet.univ_pi' fun _ : Fin d ↦ measurableSet_Ioc (a := (0 : ℝ))) volume)
    convert (Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      fun _ ↦ Set.Ioc (0 : ℝ) (0 + T)).symm; simp

section TorusIntegral
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma integral_pi_addCircle_eq_Ioc {T : ℝ} [Fact (0 < T)]
    (f : (Fin d → AddCircle T) → F) :
    ∫ x : Fin d → AddCircle T, f x =
      ∫ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 T},
        f (fun i ↦ (x i : AddCircle T)) := by
  have h := MeasureTheory.integral_map_equiv (μ := volume.comap Subtype.val)
    (piAddCircleMeasurableEquivIoc d T).symm f
  rw [(measurePreserving_piAddCircleMeasurableEquivIoc d T).symm.map_eq] at h
  have hsub := MeasureTheory.integral_subtype_comap (μ := (volume : Measure (Fin d → ℝ)))
    (s := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + T)})
    (by
      rw [show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + T)} =
        Set.univ.pi fun _ ↦ Set.Ioc 0 (0 + T) by ext x; simp [Set.mem_ofPred_eq]]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : AddCircle T)))
  simpa only [zero_add] using h.trans hsub
theorem integral_torus_eq_Ioc (f : Torus d → F) :
    ∫ x : Torus d, f x =
      ∫ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 (2 * Real.pi)},
        f (fun i ↦ (x i : AddCircle (2 * Real.pi))) := integral_pi_addCircle_eq_Ioc f
theorem integral_torus_eq_Icc (f : Torus d → F) :
    ∫ x : Torus d, f x =
      ∫ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)},
        f (fun i ↦ (x i : AddCircle (2 * Real.pi))) := by
  rw [integral_torus_eq_Ioc,
    show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 (2 * Real.pi)} =
      Set.univ.pi fun _ ↦ Set.Ioc 0 (2 * Real.pi) by ext x; simp [Set.mem_ofPred_eq],
    show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)} =
      Set.univ.pi fun _ ↦ Set.Icc 0 (2 * Real.pi) by
    ext x; simp [Set.mem_ofPred_eq, Pi.le_def, forall_and]]
  refine setIntegral_congr_set ?_; rw [MeasureTheory.volume_pi]
  exact Measure.ae_eq_set_pi fun _ _ ↦ Ioc_ae_eq_Icc
theorem integral_torus_eq_unitAddTorus (f : Torus d → F) :
    ∫ x : Torus d, f x =
      (2 * Real.pi) ^ d • ∫ y : UnitAddTorus (Fin d), f ((torusEquivUnitAddTorus d).symm y) := by
  rw [integral_torus_eq_Ioc,
    integral_pi_addCircle_eq_Ioc (T := 1) fun y ↦ f ((torusEquivUnitAddTorus d).symm y)]
  simp_rw [show ∀ y : Fin d → ℝ,
      f ((torusEquivUnitAddTorus d).symm fun i ↦ (y i : UnitAddCircle)) =
        f (fun i ↦ (((2 * Real.pi) • y) i : AddCircle (2 * Real.pi))) from fun y ↦ by
    congr 1; ext i
    simp [torusEquivUnitAddTorus_symm_apply, AddCircle.equivAddCircle_symm_apply_mk, mul_comm]]
  have hsmul := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (Fin d → ℝ)))
    (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : AddCircle (2 * Real.pi))))
    (s := {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1}) (R := 2 * Real.pi) Real.two_pi_pos
  have hset : (2 * Real.pi) • {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} =
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 (2 * Real.pi)} := by
    ext x; simp only [Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ ⟨mul_pos Real.two_pi_pos (hy i).1,
        by rw [Pi.smul_apply, smul_eq_mul]; nlinarith [(hy i).2, Real.two_pi_pos]⟩,
      fun hx ↦ ⟨(2 * Real.pi)⁻¹ • x, fun i ↦ ⟨mul_pos (inv_pos.mpr Real.two_pi_pos) (hx i).1, by
        rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ Real.two_pi_pos]; simpa using (hx i).2⟩,
        by rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]⟩⟩
  rw [hsmul, hset, Module.finrank_fin_fun, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Spatial average of a function on `Torus d` with respect to normalized Haar measure. -/
def torusAvg (f : Torus d → F) : F := ((2 * Real.pi) ^ d)⁻¹ • ∫ x : Torus d, f x
theorem torusAvg_def (f : Torus d → F) :
    torusAvg f = ((2 * Real.pi) ^ d)⁻¹ • ∫ x : Torus d, f x := by rfl
theorem torusAvg_const [CompleteSpace F] (c : F) : torusAvg (fun _ : Torus d ↦ c) = c := by
  rw [torusAvg_def, MeasureTheory.integral_const, volume_torus_real, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
theorem torusAvg_add {f g : Torus d → F} (hf : Integrable f) (hg : Integrable g) :
    torusAvg (f + g) = torusAvg f + torusAvg g := by
  rw [torusAvg_def, torusAvg_def, torusAvg_def, ← smul_add]
  exact congrArg (((2 * Real.pi) ^ d)⁻¹ • ·) (integral_add hf hg)
theorem torusAvg_smul (c : ℝ) (f : Torus d → F) : torusAvg (c • f) = c • torusAvg f := by
  rw [torusAvg_def, torusAvg_def, ← smul_comm]
  exact congrArg (((2 * Real.pi) ^ d)⁻¹ • ·) (integral_smul c f)
theorem norm_torusAvg_le {f : Torus d → F} {C : ℝ} (hf : ∀ x : Torus d, ‖f x‖ ≤ C) :
    ‖torusAvg f‖ ≤ C := by
  rw [torusAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    ((norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hf)).trans_eq
      (by rw [volume_torus_real])) (by positivity)).trans_eq (by field_simp)
theorem integral_sub_torusAvg [CompleteSpace F] {f : Torus d → F} (hf : Integrable f) :
    ∫ x : Torus d, (f x - torusAvg f) = 0 := by
  rw [integral_sub hf (integrable_const _), MeasureTheory.integral_const, volume_torus_real,
    torusAvg_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, sub_self]
end TorusIntegral

/-! ## Section 2: Periodic Smooth Functions, Spatial Derivatives, and Integration by Parts -/

section SmoothAndDeriv
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function on `Torus d` is periodic smooth if its lift to Euclidean space is $C^\infty$. -/
def IsPeriodicSmooth (f : Torus d → F) : Prop := ContDiff ℝ ∞ (lift f)
@[simp] theorem isPeriodicSmooth_iff (f : Torus d → F) :
    IsPeriodicSmooth f ↔ ContDiff ℝ ∞ (lift f) := Iff.rfl
theorem IsPeriodicSmooth.contDiff {f : Torus d → F} (hf : IsPeriodicSmooth f) (n : ℕ) :
    ContDiff ℝ n (lift f) := hf.of_le (by exact_mod_cast le_top)
theorem IsPeriodicSmooth.differentiable {f : Torus d → F} (hf : IsPeriodicSmooth f) :
    Differentiable ℝ (lift f) := (hf.contDiff 1).differentiable one_ne_zero
theorem IsPeriodicSmooth.continuous {f : Torus d → F} (hf : IsPeriodicSmooth f) : Continuous f :=
  (continuous_lift_iff f).mp (ContDiff.continuous hf)
theorem IsPeriodicSmooth.const (c : F) : IsPeriodicSmooth (fun _ : Torus d ↦ c) := contDiff_const
theorem IsPeriodicSmooth.add {f g : Torus d → F} (hf : IsPeriodicSmooth f)
    (hg : IsPeriodicSmooth g) : IsPeriodicSmooth (f + g) := ContDiff.add hf hg
theorem IsPeriodicSmooth.sub {f g : Torus d → F} (hf : IsPeriodicSmooth f)
    (hg : IsPeriodicSmooth g) : IsPeriodicSmooth (f - g) := ContDiff.sub hf hg
theorem IsPeriodicSmooth.neg {f : Torus d → F} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (-f) := ContDiff.neg hf
theorem IsPeriodicSmooth.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (c : 𝕜) {f : Torus d → F} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (c • f) := contDiff_const.smul hf
theorem IsPeriodicSmooth.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : Torus d → A}
    (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) : IsPeriodicSmooth (f * g) :=
  ContDiff.mul hf hg
theorem IsPeriodicSmooth.comp_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Torus d → F} {Φ : F → G} (hΦ : ContDiff ℝ ∞ Φ) (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (Φ ∘ f) := hΦ.comp hf

/-- The `i`-th spatial partial derivative on `Torus d`. -/
def pDeriv (i : Fin d) (f : Torus d → F) (x : Torus d) : F :=
  fderiv ℝ (lift f) (torusRepr x) (EuclideanSpace.single i 1)
theorem pDeriv_def (i : Fin d) (f : Torus d → F) :
    pDeriv i f = fun x ↦ fderiv ℝ (lift f) (torusRepr x) (EuclideanSpace.single i 1) := by rfl
@[simp] theorem pDeriv_apply (i : Fin d) (f : Torus d → F) (x : Torus d) :
    pDeriv i f x = fderiv ℝ (lift f) (torusRepr x) (EuclideanSpace.single i 1) := by rfl
private theorem fderiv_lift_periodic_int (f : Torus d → F) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (lift f) (x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) =
      fderiv ℝ (lift f) x :=
  Function.Periodic.fderiv (hf := fun y ↦ lift_periodic_int f k y) x
private theorem iteratedFDeriv_lift_periodic_int (f : Torus d → F) (m : ℕ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (lift f) (x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) =
      iteratedFDeriv ℝ m (lift f) x :=
  Function.Periodic.iteratedFDeriv (hf := fun y ↦ lift_periodic_int f k y) m x
theorem lift_pDeriv (i : Fin d) (f : Torus d → F) :
    lift (pDeriv i f) = fun x ↦ fderiv ℝ (lift f) x (EuclideanSpace.single i 1) := by
  ext x; simp only [lift_apply, pDeriv_apply]
  rcases (toTorus_eq_iff d).mp (toTorus_torusRepr (toTorus d x)) with ⟨k, hk⟩
  conv_rhs => rw [hk, fderiv_lift_periodic_int]
theorem pDeriv_const (i : Fin d) (c : F) : pDeriv i (fun _ : Torus d ↦ c) = 0 := by
  ext x; simp [pDeriv_apply, lift_def, Function.comp_def]
theorem pDeriv_add (i : Fin d) {f g : Torus d → F}
    (hf : Differentiable ℝ (lift f)) (hg : Differentiable ℝ (lift g)) :
    pDeriv i (f + g) = pDeriv i f + pDeriv i g := by
  ext x; simp only [pDeriv_apply, Pi.add_apply, lift_add]
  rw [fderiv_add (hf _) (hg _), add_apply]
theorem pDeriv_sub (i : Fin d) {f g : Torus d → F}
    (hf : Differentiable ℝ (lift f)) (hg : Differentiable ℝ (lift g)) :
    pDeriv i (f - g) = pDeriv i f - pDeriv i g := by
  ext x; simp only [pDeriv_apply, Pi.sub_apply, lift_sub]
  rw [fderiv_sub (hf _) (hg _), sub_apply]
theorem pDeriv_neg (i : Fin d) (f : Torus d → F) : pDeriv i (-f) = -pDeriv i f := by
  ext x; simp only [pDeriv_apply, Pi.neg_apply, lift_def, Function.comp_def]
  rw [show (fun y ↦ -f (toTorus d y)) = -lift f from rfl, fderiv_neg, neg_apply]; rfl
theorem pDeriv_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (i : Fin d) (c : 𝕜) {f : Torus d → F} (hf : Differentiable ℝ (lift f)) :
    pDeriv i (c • f) = c • pDeriv i f := by
  ext x; simp only [pDeriv_apply, Pi.smul_apply, lift_smul]
  rw [fderiv_const_smul (hf _) c, smul_apply]
theorem pDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (i : Fin d) {f g : Torus d → A}
    (hf : Differentiable ℝ (lift f)) (hg : Differentiable ℝ (lift g)) (x : Torus d) :
    pDeriv i (fun y ↦ f y * g y) x = pDeriv i f x * g x + f x * pDeriv i g x := by
  simp only [pDeriv_apply]
  rw [show lift (fun y ↦ f y * g y) = lift f * lift g from rfl,
    ((hf (torusRepr x)).hasFDerivAt.mul' (hg (torusRepr x)).hasFDerivAt).fderiv]
  simp [lift_apply, add_comm]
theorem pDeriv_comm (i j : Fin d) {f : Torus d → F} (hf : ContDiff ℝ 2 (lift f)) :
    pDeriv i (pDeriv j f) = pDeriv j (pDeriv i f) := by
  ext x
  have hstep : ∀ a b : Fin d, pDeriv a (pDeriv b f) x = fderiv ℝ (fderiv ℝ (lift f))
      (torusRepr x) (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b ↦ by
    rw [pDeriv_apply, lift_pDeriv]
    have hd := (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
      (torusRepr x)
    simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single a 1))
      ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single b 1)).hasFDerivAt.comp
        (torusRepr x) hd.hasFDerivAt).fderiv
  rw [hstep i j, hstep j i]; exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
theorem IsPeriodicSmooth.pDeriv (i : Fin d) {f : Torus d → F} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (PeriodicPDE.pDeriv i f) := by
  rw [isPeriodicSmooth_iff, lift_pDeriv]
  exact ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)).contDiff).comp
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

/-- Periodic gradient on `Torus d`. -/
def pGrad (f : Torus d → ℝ) (x : Torus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ pDeriv i f x)
theorem pGrad_def (f : Torus d → ℝ) :
    pGrad f = fun x ↦ WithLp.toLp 2 (fun i ↦ pDeriv i f x) := by rfl
@[simp] theorem pGrad_apply (f : Torus d → ℝ) (x : Torus d) (i : Fin d) :
    pGrad f x i = pDeriv i f x := by rfl
theorem lift_pGrad (f : Torus d → ℝ) : lift (pGrad f) = ∇ (lift f) := by
  ext x i
  have h1 := congrFun (lift_pDeriv i f) x
  have h2 : ⟪∇ (lift f) x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ (lift f) x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right] at h2; simp only [lift_apply, pGrad_apply] at h1 ⊢
  simpa using h1.trans h2.symm
theorem IsPeriodicSmooth.pGrad {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (PeriodicPDE.pGrad f) := by
  rw [isPeriodicSmooth_iff, show lift (PeriodicPDE.pGrad f) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i ↦ lift (PeriodicPDE.pDeriv i f) x by
    ext x i; rfl]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff).comp
    (contDiff_pi.mpr fun i ↦ hf.pDeriv i)

/-- Periodic divergence of a vector field on `Torus d`. -/
def pDiv (v : Torus d → EuclideanSpace ℝ (Fin d)) (x : Torus d) : ℝ :=
  ∑ i : Fin d, pDeriv i (fun y ↦ v y i) x
theorem pDiv_def (v : Torus d → EuclideanSpace ℝ (Fin d)) :
    pDiv v = fun x ↦ ∑ i : Fin d, pDeriv i (fun y ↦ v y i) x := by rfl
@[simp] theorem pDiv_apply (v : Torus d → EuclideanSpace ℝ (Fin d)) (x : Torus d) :
    pDiv v x = ∑ i : Fin d, pDeriv i (fun y ↦ v y i) x := by rfl
theorem lift_pDiv {v : Torus d → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ (lift v)) :
    lift (pDiv v) = TauCeti.PDE.pointwiseDiv (lift v) := by
  ext x; rw [lift_apply, pDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congrFun (lift_pDeriv i (fun y ↦ v y i)) x; rw [lift_apply] at h1
  rw [h1, show lift (fun y ↦ v y i) =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ lift v from rfl,
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hv x).hasFDerivAt).fderiv]; rfl
theorem IsPeriodicSmooth.pDiv {v : Torus d → EuclideanSpace ℝ (Fin d)} (hv : IsPeriodicSmooth v) :
    IsPeriodicSmooth (PeriodicPDE.pDiv v) := by
  rw [isPeriodicSmooth_iff, show lift (PeriodicPDE.pDiv v) =
      fun x ↦ ∑ i : Fin d, lift (PeriodicPDE.pDeriv i (fun y ↦ v y i)) x by
    ext x; simp [lift_apply, pDiv_apply]]
  exact ContDiff.sum fun i _ ↦
    (hv.comp_smooth (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).pDeriv i

/-- Row-wise periodic divergence of a matrix field on `Torus d`. -/
def pMatDiv (R : Torus d → Matrix (Fin d) (Fin d) ℝ) (x : Torus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, pDeriv j (fun y ↦ R y i j) x)
theorem pMatDiv_def (R : Torus d → Matrix (Fin d) (Fin d) ℝ) :
    pMatDiv R = fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, pDeriv j (fun y ↦ R y i j) x) := by
  rfl
@[simp] theorem pMatDiv_apply (R : Torus d → Matrix (Fin d) (Fin d) ℝ) (x : Torus d) (i : Fin d) :
    pMatDiv R x i = ∑ j : Fin d, pDeriv j (fun y ↦ R y i j) x := by rfl
private def matEntryCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
    rw [one_mul, Real.norm_eq_abs]; change |M i j| ≤ ‖M‖
    have hsq : |M i j| ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [TauCeti.PDE.frobenius_norm_sq_eq_sum_sq, sq_abs]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    nlinarith [norm_nonneg M, abs_nonneg (M i j)]
theorem IsPeriodicSmooth.pMatDiv {R : Torus d → Matrix (Fin d) (Fin d) ℝ}
    (hR : IsPeriodicSmooth R) : IsPeriodicSmooth (PeriodicPDE.pMatDiv R) := by
  rw [isPeriodicSmooth_iff, show lift (PeriodicPDE.pMatDiv R) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun x i ↦ ∑ j : Fin d, lift (PeriodicPDE.pDeriv j (fun y ↦ R y i j)) x by
      ext x i; simp [lift_apply, pMatDiv_apply]]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff).comp
    (contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦
      (hR.comp_smooth (matEntryCLM i j).contDiff).pDeriv j)

/-- Periodic curl on the three-dimensional torus `Torus3`. -/
def pCurl (v : Torus3 → Vec3) (x : Torus3) : Vec3 :=
  WithLp.toLp 2 ![pDeriv 1 (fun y ↦ v y 2) x - pDeriv 2 (fun y ↦ v y 1) x,
    pDeriv 2 (fun y ↦ v y 0) x - pDeriv 0 (fun y ↦ v y 2) x,
    pDeriv 0 (fun y ↦ v y 1) x - pDeriv 1 (fun y ↦ v y 0) x]
theorem pCurl_def (v : Torus3 → Vec3) :
    pCurl v = fun x ↦ WithLp.toLp 2 ![pDeriv 1 (fun y ↦ v y 2) x - pDeriv 2 (fun y ↦ v y 1) x,
      pDeriv 2 (fun y ↦ v y 0) x - pDeriv 0 (fun y ↦ v y 2) x,
      pDeriv 0 (fun y ↦ v y 1) x - pDeriv 1 (fun y ↦ v y 0) x] := by rfl
@[simp] theorem pCurl_apply_zero (v : Torus3 → Vec3) (x : Torus3) :
    pCurl v x 0 = pDeriv 1 (fun y ↦ v y 2) x - pDeriv 2 (fun y ↦ v y 1) x := by rfl
@[simp] theorem pCurl_apply_one (v : Torus3 → Vec3) (x : Torus3) :
    pCurl v x 1 = pDeriv 2 (fun y ↦ v y 0) x - pDeriv 0 (fun y ↦ v y 2) x := by rfl
@[simp] theorem pCurl_apply_two (v : Torus3 → Vec3) (x : Torus3) :
    pCurl v x 2 = pDeriv 0 (fun y ↦ v y 1) x - pDeriv 1 (fun y ↦ v y 0) x := by rfl
theorem lift_pCurl (v : Torus3 → Vec3) : lift (pCurl v) = TauCeti.PDE.spatialCurl (lift v) := by
  ext x i
  have hpart : ∀ a b : Fin 3, pDeriv a (fun y ↦ v y b) (toTorus 3 x) =
      PaperLib.Analysis.PDE.partialDeriv a (fun y ↦ lift v y b) x := fun a b ↦ by
    have h1 := congrFun (lift_pDeriv a (fun y ↦ v y b)) x; rw [lift_apply] at h1
    rw [h1, PaperLib.Analysis.PDE.partialDeriv_apply]; rfl
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lift_apply, pCurl_apply_zero,
      pCurl_apply_one, pCurl_apply_two, TauCeti.PDE.spatialCurl_apply_zero,
      TauCeti.PDE.spatialCurl_apply_one, TauCeti.PDE.spatialCurl_apply_two, hpart]
theorem pDiv_pCurl_eq_zero {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    pDiv (pCurl v) = 0 := by
  ext x
  have hc : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ v y j) :=
    fun j ↦ hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
  have hsub : ∀ a b c : Fin 3,
      pDeriv a (fun y ↦ pDeriv b (fun z ↦ v z c) y - pDeriv c (fun z ↦ v z b) y) x =
        pDeriv a (pDeriv b (fun z ↦ v z c)) x - pDeriv a (pDeriv c (fun z ↦ v z b)) x :=
    fun a b c ↦ congrFun (pDeriv_sub a ((hc c).pDeriv b).differentiable
      ((hc b).pDeriv c).differentiable) x
  simp only [pDiv_apply, Fin.sum_univ_three, Pi.zero_apply,
    pCurl_apply_zero, pCurl_apply_one, pCurl_apply_two]
  rw [hsub 0 1 2, hsub 1 2 0, hsub 2 0 1]
  linarith [congrFun (pDeriv_comm 0 1 ((hc 2).contDiff 2)) x,
    congrFun (pDeriv_comm 0 2 ((hc 1).contDiff 2)) x,
    congrFun (pDeriv_comm 1 2 ((hc 0).contDiff 2)) x]
theorem IsPeriodicSmooth.pCurl {v : Torus3 → Vec3} (hv : IsPeriodicSmooth v) :
    IsPeriodicSmooth (PeriodicPDE.pCurl v) := by
  rw [isPeriodicSmooth_iff, show lift (PeriodicPDE.pCurl v) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun x i ↦ lift (PeriodicPDE.pCurl v) x i by
    ext x i; rfl]
  have hc : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ v y j) :=
    fun j ↦ hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
  refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff).comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((hc 2).pDeriv 1).sub ((hc 1).pDeriv 2)
  · exact ((hc 0).pDeriv 2).sub ((hc 2).pDeriv 0)
  · exact ((hc 1).pDeriv 0).sub ((hc 0).pDeriv 1)

/-- Periodic Laplacian on `Torus d`. -/
def pLaplacian (f : Torus d → F) (x : Torus d) : F := ∑ i : Fin d, pDeriv i (pDeriv i f) x
theorem pLaplacian_def (f : Torus d → F) :
    pLaplacian f = fun x ↦ ∑ i : Fin d, pDeriv i (pDeriv i f) x := by rfl
@[simp] theorem pLaplacian_apply (f : Torus d → F) (x : Torus d) :
    pLaplacian f x = ∑ i : Fin d, pDeriv i (pDeriv i f) x := by rfl
theorem lift_pLaplacian {f : Torus d → F} (hf : ContDiff ℝ 2 (lift f)) :
    lift (pLaplacian f) = Δ (lift f) := by
  ext x
  have hdiff := (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  simp only [lift_apply, pLaplacian_apply, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congrFun (lift_pDeriv i (pDeriv i f)) x; rw [lift_apply] at h1; rw [h1, lift_pDeriv]
theorem IsPeriodicSmooth.pLaplacian {f : Torus d → F} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (PeriodicPDE.pLaplacian f) := by
  rw [isPeriodicSmooth_iff, show lift (PeriodicPDE.pLaplacian f) =
      fun x ↦ ∑ i : Fin d, lift (PeriodicPDE.pDeriv i (PeriodicPDE.pDeriv i f)) x by
    ext x; simp [lift_apply, pLaplacian_apply]]
  exact ContDiff.sum fun i _ ↦ (hf.pDeriv i).pDeriv i

/-! ### Integration by parts on `Torus d` -/

private lemma continuous_pDeriv_of_contDiff (i : Fin d) {f : Torus d → F}
    (hf : ContDiff ℝ 1 (lift f)) : Continuous (pDeriv i f) := by
  rw [← continuous_lift_iff, lift_pDeriv]
  exact ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)).continuous).comp
    (hf.continuous_fderiv one_ne_zero)
private lemma integrable_of_cont {G : Type*} [NormedAddCommGroup G] {g : Torus d → G}
    (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem integral_pDeriv_eq_zero [CompleteSpace F] (i : Fin d) {f : Torus d → F}
    (hf : ContDiff ℝ 1 (lift f)) : ∫ x : Torus d, pDeriv i f x = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hcg := continuous_pDeriv_of_contDiff i hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle (2 * Real.pi)) i
    have hmp : MeasurePreserving e volume volume := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (volume : Measure (AddCircle (2 * Real.pi)))) i
    rw [show ∫ x : Torus (n + 1), pDeriv i f x =
        ∫ p : AddCircle (2 * Real.pi) × Torus n, pDeriv i f (e.symm p) from
      by simpa using (hmp.symm.integral_comp' (pDeriv i f)).symm, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_symm _ (by
        rw [← Measure.volume_eq_prod]
        exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
          (integrable_of_cont hcg))]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    dsimp only; rw [Pi.zero_apply, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
    let base : EuclideanSpace ℝ (Fin (n + 1)) := torusRepr (e.symm (0, x'))
    let u₁ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i (1 : ℝ)
    have hpath : ∀ s : ℝ, e.symm ((s : AddCircle (2 * Real.pi)), x') =
        toTorus (n + 1) (base + s • u₁) := fun s ↦ by
      rw [toTorus_add, toTorus_torusRepr]; ext j
      simp only [e, u₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, toTorus_apply,
        PiLp.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ lift f (base + t • u₁))
        (pDeriv i f (e.symm ((s : AddCircle (2 * Real.pi)), x'))) s := fun s ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ base + t • u₁) u₁ s := by
        simpa using ((hasDerivAt_id s).smul_const u₁).const_add base
      have hcompd := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hline
      rwa [show pDeriv i f (e.symm ((s : AddCircle (2 * Real.pi)), x')) =
          fderiv ℝ (lift f) (base + s • u₁) u₁ by
        rw [hpath s]; exact congrFun (lift_pDeriv i f) _]
    have hcline : Continuous (fun s : ℝ ↦
        pDeriv i f (e.symm ((s : AddCircle (2 * Real.pi)), x'))) := by
      rw [show (fun s : ℝ ↦ pDeriv i f (e.symm ((s : AddCircle (2 * Real.pi)), x'))) =
          fun s ↦ lift (pDeriv i f) (base + s • u₁) from
        funext fun s ↦ by rw [lift_apply, hpath s]]
      exact ((continuous_lift_iff _).mpr hcg).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcline.intervalIntegrable _ _), zero_add, zero_smul, add_zero,
      show (2 * Real.pi) • u₁ = EuclideanSpace.single i (2 * Real.pi) by
        ext j; by_cases h : j = i <;> simp [u₁, h],
      lift_periodic f i base, sub_self]
theorem integral_pDiv_eq_zero {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 1 (lift v)) : ∫ x : Torus d, pDiv v x = 0 := by
  have hc : ∀ i : Fin d, ContDiff ℝ 1 (lift (fun y ↦ v y i)) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hv
  simp_rw [pDiv_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_of_cont (continuous_pDeriv_of_contDiff i (hc i))]
  exact Finset.sum_eq_zero fun i _ ↦ integral_pDeriv_eq_zero i (hc i)
theorem integral_pMatDiv_eq_zero {R : Torus d → Matrix (Fin d) (Fin d) ℝ}
    (hR : ContDiff ℝ 1 (lift R)) : ∫ x : Torus d, pMatDiv R x = 0 := by
  have hentry : ∀ i j : Fin d, ContDiff ℝ 1 (lift (fun y ↦ R y i j)) :=
    fun i j ↦ (matEntryCLM i j).contDiff.comp hR
  have hint : Integrable (pMatDiv R) := by
    refine integrable_of_cont ((continuous_lift_iff _).mp ?_)
    rw [show lift (pMatDiv R) = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun x i ↦ ∑ j : Fin d, lift (pDeriv j fun y ↦ R y i j) x by
      ext x i; simp [lift_apply, pMatDiv_apply]]
    have hc_ij : ∀ i j : Fin d, Continuous (lift (pDeriv j fun y ↦ R y i j)) := fun i j ↦
      (continuous_lift_iff _).mpr (continuous_pDeriv_of_contDiff j (hentry i j))
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fun_prop)
  ext i; rw [PiLp.zero_apply]
  change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (∫ x, pMatDiv R x) = 0
  rw [← (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hint]
  change ∫ x : Torus d, ∑ j : Fin d, pDeriv j (fun y ↦ R y i j) x = 0
  rw [integral_finsetSum _ fun j _ ↦
    integrable_of_cont (continuous_pDeriv_of_contDiff j (hentry i j))]
  exact Finset.sum_eq_zero fun j _ ↦ integral_pDeriv_eq_zero j (hentry i j)
theorem integral_mul_pDeriv_eq_neg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (i : Fin d) {f g : Torus d → A}
    (hf : ContDiff ℝ 1 (lift f)) (hg : ContDiff ℝ 1 (lift g)) :
    ∫ x : Torus d, f x * pDeriv i g x = -∫ x : Torus d, pDeriv i f x * g x := by
  have hzero := integral_pDeriv_eq_zero i
    (show ContDiff ℝ 1 (lift (fun y ↦ f y * g y)) from hf.mul hg)
  rw [show (fun x ↦ pDeriv i (fun y ↦ f y * g y) x) =
      fun x ↦ pDeriv i f x * g x + f x * pDeriv i g x from
    funext fun x ↦ pDeriv_mul i (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero) x,
    integral_add (f := fun x ↦ pDeriv i f x * g x) (g := fun x ↦ f x * pDeriv i g x)
      (integrable_of_cont ((continuous_pDeriv_of_contDiff i hf).mul
        ((continuous_lift_iff g).mp hg.continuous)))
      (integrable_of_cont (((continuous_lift_iff f).mp hf.continuous).mul
        (continuous_pDeriv_of_contDiff i hg)))] at hzero
  exact eq_neg_of_add_eq_zero_right hzero
theorem integral_pLaplacian_eq_zero [CompleteSpace F] {f : Torus d → F}
    (hf : ContDiff ℝ 2 (lift f)) : ∫ x : Torus d, pLaplacian f x = 0 := by
  have hcd : ∀ i : Fin d, ContDiff ℝ 1 (lift (pDeriv i f)) := fun i ↦ by
    rw [lift_pDeriv]
    exact ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))).contDiff).comp
      (hf.fderiv_right (m := (1 : ℕ)) (by norm_num))
  simp_rw [pLaplacian_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_of_cont (continuous_pDeriv_of_contDiff i (hcd i))]
  exact Finset.sum_eq_zero fun i _ ↦ integral_pDeriv_eq_zero i (hcd i)
end SmoothAndDeriv

/-! ## Section 3: Spatial `C^m` and `C^{m,α}` Hölder Seminorms and Norms on `Torus d` -/

section HolderSpaces
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Supremum norm on `Torus d`. -/
def supNorm {G : Type*} [NormedAddCommGroup G] (f : Torus d → G) : ℝ := ⨆ x : Torus d, ‖f x‖
theorem supNorm_def {G : Type*} [NormedAddCommGroup G] (f : Torus d → G) :
    supNorm f = ⨆ x : Torus d, ‖f x‖ := by rfl
/-- Order-`m` homogeneous $C^m$ derivative seminorm on `Torus d`. -/
def derivSeminorm (m : ℕ) (f : Torus d → F) : ℝ :=
  ⨆ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ m (lift f) x‖
theorem derivSeminorm_def (m : ℕ) (f : Torus d → F) :
    derivSeminorm m f = ⨆ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ m (lift f) x‖ := by rfl
/-- Order-`m` spatial `α`-Hölder seminorm on `Torus d`, defined via `nnHolderNorm`. -/
def holderSeminorm (m : ℕ) (α : ℝ) (f : Torus d → F) : ℝ :=
  (nnHolderNorm α.toNNReal (iteratedFDeriv ℝ m (lift f)) : ℝ)
theorem holderSeminorm_def (m : ℕ) (α : ℝ) (f : Torus d → F) :
    holderSeminorm m α f = (nnHolderNorm α.toNNReal (iteratedFDeriv ℝ m (lift f)) : ℝ) := by rfl
/-- Full $C^m$ norm on `Torus d`. -/
def cmNorm (m : ℕ) (f : Torus d → F) : ℝ := ∑ j ∈ Finset.range (m + 1), derivSeminorm j f
theorem cmNorm_def (m : ℕ) (f : Torus d → F) :
    cmNorm m f = ∑ j ∈ Finset.range (m + 1), derivSeminorm j f := by rfl
/-- Full $C^{m,\alpha}$ Hölder norm on `Torus d`. -/
def holderNorm (m : ℕ) (α : ℝ) (f : Torus d → F) : ℝ := cmNorm m f + holderSeminorm m α f
theorem holderNorm_def (m : ℕ) (α : ℝ) (f : Torus d → F) :
    holderNorm m α f = cmNorm m f + holderSeminorm m α f := by rfl

private lemma holderWith_of_norm_sub_le {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {C : ℝ} (hC : 0 ≤ C) {α : ℝ} (hα : 0 ≤ α) {g : X → Y}
    (h : ∀ x y : X, ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) : HolderWith C.toNNReal α.toNNReal g := by
  intro x y; rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hC, Real.coe_toNNReal _ hα,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)
private lemma norm_iteratedFDeriv_zero_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u : EuclideanSpace ℝ (Fin d) → H) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y‖ = ‖u x - u y‖ := by
  have h0 : ∀ z, continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) H
      (iteratedFDeriv ℝ 0 u z) = u z := fun z ↦ by simp [continuousMultilinearCurryFin0_apply]
  rw [← h0 x, ← h0 y, ← map_sub, LinearIsometryEquiv.norm_map]
private lemma cmNorm_zero_eq_supNorm (u : Torus d → F) : cmNorm 0 u = supNorm u := by
  rw [cmNorm_def, Finset.sum_range_one, derivSeminorm_def, supNorm_def]
  refine congrArg sSup (by
    simp_rw [norm_iteratedFDeriv_zero, lift_apply]; ext r; simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨toTorus d x, hx⟩, fun ⟨z, hz⟩ ↦ by
      obtain ⟨x, rfl⟩ := surjective_toTorus d z; exact ⟨x, hz⟩⟩)

theorem bddAbove_norm_range {G : Type*} [NormedAddCommGroup G] {f : Torus d → G}
    (hf : Continuous f) : BddAbove (Set.range fun x : Torus d ↦ ‖f x‖) :=
  (isCompact_range hf.norm).bddAbove
theorem bddAbove_norm_iteratedFDeriv_range {m : ℕ} {f : Torus d → F} (hf : ContDiff ℝ m (lift f)) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ m (lift f) x‖) := by
  let g : Torus d → ℝ := fun z ↦ ‖iteratedFDeriv ℝ m (lift f) (torusRepr z)‖
  have hlift_g : lift g = fun x ↦ ‖iteratedFDeriv ℝ m (lift f) x‖ := by
    ext x; simp only [lift_apply, g]
    rcases (toTorus_eq_iff d).mp (toTorus_torusRepr (toTorus d x)) with ⟨k, hk⟩
    conv_rhs => rw [hk]; rw [iteratedFDeriv_lift_periodic_int]
  rw [show Set.range (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ m (lift f) x‖) =
      Set.range g by
    rw [← hlift_g, lift_def, Set.range_comp, (surjective_toTorus d).range_eq, Set.image_univ]]
  exact (isCompact_range ((continuous_lift_iff g).mp
    (hlift_g ▸ (hf.continuous_iteratedFDeriv le_rfl).norm))).bddAbove
theorem supNorm_nonneg {G : Type*} [NormedAddCommGroup G] (f : Torus d → G) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
theorem derivSeminorm_nonneg (m : ℕ) (f : Torus d → F) : 0 ≤ derivSeminorm m f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
theorem holderSeminorm_nonneg (m : ℕ) (α : ℝ) (f : Torus d → F) : 0 ≤ holderSeminorm m α f :=
  NNReal.coe_nonneg _
theorem cmNorm_nonneg (m : ℕ) (f : Torus d → F) : 0 ≤ cmNorm m f :=
  Finset.sum_nonneg fun j _ ↦ derivSeminorm_nonneg j f
theorem holderNorm_nonneg (m : ℕ) (α : ℝ) (f : Torus d → F) : 0 ≤ holderNorm m α f :=
  add_nonneg (cmNorm_nonneg m f) (holderSeminorm_nonneg m α f)
theorem norm_le_supNorm {G : Type*} [NormedAddCommGroup G] {f : Torus d → G} (hf : Continuous f)
    (x : Torus d) : ‖f x‖ ≤ supNorm f := le_ciSup (bddAbove_norm_range hf) x
theorem supNorm_le_iff {G : Type*} [NormedAddCommGroup G] {f : Torus d → G} (hf : Continuous f)
    {C : ℝ} : supNorm f ≤ C ↔ ∀ x : Torus d, ‖f x‖ ≤ C :=
  ⟨fun h x ↦ (norm_le_supNorm hf x).trans h, fun h ↦ ciSup_le h⟩
theorem norm_iteratedFDeriv_le_derivSeminorm {m : ℕ} {f : Torus d → F}
    (hf : ContDiff ℝ m (lift f)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (lift f) x‖ ≤ derivSeminorm m f :=
  le_ciSup (bddAbove_norm_iteratedFDeriv_range hf) x
theorem derivSeminorm_le_iff {m : ℕ} {f : Torus d → F} (hf : ContDiff ℝ m (lift f)) {C : ℝ} :
    derivSeminorm m f ≤ C ↔ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ m (lift f) x‖ ≤ C :=
  ⟨fun h x ↦ (norm_iteratedFDeriv_le_derivSeminorm hf x).trans h, fun h ↦ ciSup_le h⟩
theorem derivSeminorm_zero_eq_supNorm (f : Torus d → F) : derivSeminorm 0 f = supNorm f := by
  simpa [cmNorm_def] using cmNorm_zero_eq_supNorm f
theorem derivSeminorm_le_cmNorm {j m : ℕ} (hjm : j ≤ m) (f : Torus d → F) :
    derivSeminorm j f ≤ cmNorm m f :=
  Finset.single_le_sum (fun k _ ↦ derivSeminorm_nonneg k f)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
theorem supNorm_le_cmNorm (m : ℕ) (f : Torus d → F) : supNorm f ≤ cmNorm m f := by
  rw [← derivSeminorm_zero_eq_supNorm]; exact derivSeminorm_le_cmNorm (Nat.zero_le m) f
theorem cmNorm_le_holderNorm (m : ℕ) (α : ℝ) (f : Torus d → F) :
    cmNorm m f ≤ holderNorm m α f := le_add_of_nonneg_right (holderSeminorm_nonneg m α f)

theorem supNorm_add_le {G : Type*} [NormedAddCommGroup G] {f g : Torus d → G}
    (hf : Continuous f) (hg : Continuous g) : supNorm (f + g) ≤ supNorm f + supNorm g :=
  (supNorm_le_iff (hf.add hg)).mpr fun x ↦
    (norm_add_le (f x) (g x)).trans (add_le_add (norm_le_supNorm hf x) (norm_le_supNorm hg x))
theorem supNorm_smul {𝕜 G : Type*} [NormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (c : 𝕜) (f : Torus d → G) : supNorm (c • f) = ‖c‖ * supNorm f := by
  simp_rw [supNorm_def, Pi.smul_apply, norm_smul]; rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
theorem derivSeminorm_add_le {m : ℕ} {f g : Torus d → F}
    (hf : ContDiff ℝ m (lift f)) (hg : ContDiff ℝ m (lift g)) :
    derivSeminorm m (f + g) ≤ derivSeminorm m f + derivSeminorm m g :=
  (derivSeminorm_le_iff (hf.add hg)).mpr fun x ↦ by
    rw [lift_add, iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_iteratedFDeriv_le_derivSeminorm hf x) (norm_iteratedFDeriv_le_derivSeminorm hg x))
theorem derivSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {m : ℕ} (c : 𝕜) {f : Torus d → F} (hf : ContDiff ℝ m (lift f)) :
    derivSeminorm m (c • f) = ‖c‖ * derivSeminorm m f := by
  rw [derivSeminorm_def, derivSeminorm_def]
  simp_rw [show ∀ x, ‖iteratedFDeriv ℝ m (lift (c • f)) x‖ =
      ‖c‖ * ‖iteratedFDeriv ℝ m (lift f) x‖ from fun x ↦ by
    rw [lift_smul, iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul]]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
theorem holderSeminorm_le_of_holderWith {m : ℕ} {α : ℝ} {C : ℝ≥0} {f : Torus d → F}
    (h : HolderWith C α.toNNReal (iteratedFDeriv ℝ m (lift f))) : holderSeminorm m α f ≤ C := by
  rw [holderSeminorm_def]; exact_mod_cast h.nnholderNorm_le

theorem holderWith_iteratedFDeriv_rpow {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    HolderWith (((2 * derivSeminorm m f) ^ (1 - α) * (derivSeminorm (m + 1) f) ^ α).toNNReal)
      α.toNNReal (iteratedFDeriv ℝ m (lift f)) := by
  have hf_m : ContDiff ℝ m (lift f) := hf.of_le (by exact_mod_cast Nat.le_succ m)
  have hdiff_m := hf.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_succ_self m)
  set M₀ := derivSeminorm m f; set M₁ := derivSeminorm (m + 1) f
  have hM₀_nn := derivSeminorm_nonneg m f; have hM₁_nn := derivSeminorm_nonneg (m + 1) f
  refine holderWith_of_norm_sub_le (by positivity) hα0 fun x y ↦ ?_
  have hb0 : ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ ≤ 2 * M₀ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_iteratedFDeriv_le_derivSeminorm hf_m x)
      (norm_iteratedFDeriv_le_derivSeminorm hf_m y)).trans_eq (by ring))
  have hb1 : ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ ≤ M₁ * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff_m z)
      (fun z _ ↦ by
        rw [norm_fderiv_iteratedFDeriv]; exact norm_iteratedFDeriv_le_derivSeminorm hf z)
      (Set.mem_univ y) (Set.mem_univ x)
  by_cases h0 : ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ = 0
  · rw [h0]; positivity
  · rw [show ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ =
        ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ ^ (1 - α) *
          ‖iteratedFDeriv ℝ m (lift f) x - iteratedFDeriv ℝ m (lift f) y‖ ^ α by
      rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)),
        sub_add_cancel, Real.rpow_one]]
    exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hb0 (sub_nonneg.mpr hα1))
      (Real.rpow_le_rpow (norm_nonneg _) hb1 hα0) (by positivity) (by positivity)).trans_eq
      (by rw [Real.mul_rpow hM₁_nn (norm_nonneg _), mul_assoc])
theorem memHolder_iteratedFDeriv {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    MemHolder α.toNNReal (iteratedFDeriv ℝ m (lift f)) :=
  (holderWith_iteratedFDeriv_rpow hα0 hα1 hf).memHolder
theorem holderWith_iteratedFDeriv {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    HolderWith (holderSeminorm m α f).toNNReal α.toNNReal (iteratedFDeriv ℝ m (lift f)) := by
  simpa [holderSeminorm_def, Real.toNNReal_coe] using
    (memHolder_iteratedFDeriv hα0 hα1 hf).holderWith
theorem holderSeminorm_add_le {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f g : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) (hg : ContDiff ℝ (m + 1) (lift g)) :
    holderSeminorm m α (f + g) ≤ holderSeminorm m α f + holderSeminorm m α g := by
  have hadd : iteratedFDeriv ℝ m (lift (f + g)) =
      iteratedFDeriv ℝ m (lift f) + iteratedFDeriv ℝ m (lift g) := by
    ext x v
    rw [lift_add, iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt
      (hg.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt]; rfl
  rw [holderSeminorm_def, holderSeminorm_def, holderSeminorm_def, hadd]
  exact_mod_cast (memHolder_iteratedFDeriv hα0 hα1 hf).nnHolderNorm_add_le
    (memHolder_iteratedFDeriv hα0 hα1 hg)
theorem holderSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : 𝕜)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderSeminorm m α (c • f) = ‖c‖ * holderSeminorm m α f := by
  have hsmul : iteratedFDeriv ℝ m (lift (c • f)) = c • iteratedFDeriv ℝ m (lift f) := by
    ext x v
    rw [lift_smul,
      iteratedFDeriv_const_smul_apply (hf.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt]; rfl
  rw [holderSeminorm_def, holderSeminorm_def, hsmul,
    (memHolder_iteratedFDeriv hα0 hα1 hf).nnHolderNorm_smul c]; simp
theorem cmNorm_add_le {m : ℕ} {f g : Torus d → F}
    (hf : ContDiff ℝ m (lift f)) (hg : ContDiff ℝ m (lift g)) :
    cmNorm m (f + g) ≤ cmNorm m f + cmNorm m g := by
  rw [cmNorm_def, cmNorm_def, cmNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjm : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact derivSeminorm_add_le (hf.of_le hjm) (hg.of_le hjm)
theorem cmNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {m : ℕ} (c : 𝕜) {f : Torus d → F} (hf : ContDiff ℝ m (lift f)) :
    cmNorm m (c • f) = ‖c‖ * cmNorm m f := by
  rw [cmNorm_def, cmNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact derivSeminorm_smul c (hf.of_le hjm)
theorem holderNorm_add_le {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f g : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) (hg : ContDiff ℝ (m + 1) (lift g)) :
    holderNorm m α (f + g) ≤ holderNorm m α f + holderNorm m α g := by
  rw [holderNorm_def, holderNorm_def, holderNorm_def]
  linarith [cmNorm_add_le (hf.of_le (by exact_mod_cast Nat.le_succ m))
    (hg.of_le (by exact_mod_cast Nat.le_succ m)), holderSeminorm_add_le hα0 hα1 hf hg]
theorem holderNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : 𝕜)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderNorm m α (c • f) = ‖c‖ * holderNorm m α f := by
  rw [holderNorm_def, holderNorm_def, cmNorm_smul c (hf.of_le (by exact_mod_cast Nat.le_succ m)),
    holderSeminorm_smul hα0 hα1 c hf, mul_add]
theorem derivSeminorm_pDeriv_le (m : ℕ) (i : Fin d) {f : Torus d → F}
    (hf : ContDiff ℝ (m + 1) (lift f)) :
    derivSeminorm m (pDeriv i f) ≤ derivSeminorm (m + 1) f := by
  have hf' : ContDiff ℝ m (fderiv ℝ (lift f)) := hf.fderiv_right (m := (m : ℕ)) (by norm_cast)
  have hpd : ContDiff ℝ m (lift (pDeriv i f)) := by
    rw [lift_pDeriv]
    exact ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))).contDiff).comp hf'
  refine (derivSeminorm_le_iff hpd).mpr fun x ↦ ?_
  rw [lift_pDeriv]
  have h1 := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ (lift f)) (c := EuclideanSpace.single i (1 : ℝ)) (x := x) hf'.contDiffAt le_rfl
  have h2 : ‖iteratedFDeriv ℝ m (fderiv ℝ (lift f)) x‖ = ‖iteratedFDeriv ℝ (m + 1) (lift f) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  exact h1.trans ((by simp [h2] : _ = ‖iteratedFDeriv ℝ (m + 1) (lift f) x‖).trans_le
    (norm_iteratedFDeriv_le_derivSeminorm hf x))

/-! ### Product and bilinear estimates -/

theorem supNorm_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : Continuous f) (hg : Continuous g) :
    supNorm (fun x ↦ B (f x) (g x)) ≤ ‖B‖ * supNorm f * supNorm g :=
  (supNorm_le_iff (B.continuous₂.comp (hf.prodMk hg))).mpr fun x ↦
    (B.le_opNorm₂ (f x) (g x)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_le_supNorm hf x) (norm_nonneg B))
      (norm_le_supNorm hg x) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (supNorm_nonneg f)))
theorem holderSeminorm_zero_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : ContDiff ℝ 1 (lift f)) (hg : ContDiff ℝ 1 (lift g)) :
    holderSeminorm 0 α (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ * (holderSeminorm 0 α f * supNorm g + supNorm f * holderSeminorm 0 α g) := by
  have hfc := (continuous_lift_iff f).mp hf.continuous
  have hgc := (continuous_lift_iff g).mp hg.continuous
  set C := ‖B‖ * (holderSeminorm 0 α f * supNorm g + supNorm f * holderSeminorm 0 α g)
  have hC_nn : 0 ≤ C := by
    have := holderSeminorm_nonneg 0 α f; have := holderSeminorm_nonneg 0 α g
    have := supNorm_nonneg f; have := supNorm_nonneg g; positivity
  refine (holderSeminorm_le_of_holderWith
    (holderWith_of_norm_sub_le hC_nn hα0 fun x y ↦ ?_)).trans_eq (Real.coe_toNNReal _ hC_nn)
  rw [norm_iteratedFDeriv_zero_sub]
  have hdx : ‖lift f x - lift f y‖ ≤ holderSeminorm 0 α f * ‖x - y‖ ^ α := by
    simpa [dist_eq_norm, norm_iteratedFDeriv_zero_sub,
      Real.coe_toNNReal _ (holderSeminorm_nonneg 0 α f), Real.coe_toNNReal _ hα0] using
      (holderWith_iteratedFDeriv (m := 0) hα0 hα1 hf).dist_le x y
  have hdy : ‖lift g x - lift g y‖ ≤ holderSeminorm 0 α g * ‖x - y‖ ^ α := by
    simpa [dist_eq_norm, norm_iteratedFDeriv_zero_sub,
      Real.coe_toNNReal _ (holderSeminorm_nonneg 0 α g), Real.coe_toNNReal _ hα0] using
      (holderWith_iteratedFDeriv (m := 0) hα0 hα1 hg).dist_le x y
  have := norm_le_supNorm hfc (toTorus d y); have := norm_le_supNorm hgc (toTorus d x)
  simp only [← lift_apply] at *
  have := holderSeminorm_nonneg 0 α f; have := holderSeminorm_nonneg 0 α g
  have := supNorm_nonneg f; have := supNorm_nonneg g
  calc ‖B (lift f x) (lift g x) - B (lift f y) (lift g y)‖
      ≤ ‖B (lift f x - lift f y) (lift g x)‖ + ‖B (lift f y) (lift g x - lift g y)‖ := by
        rw [show B (lift f x) (lift g x) - B (lift f y) (lift g y) =
          B (lift f x - lift f y) (lift g x) + B (lift f y) (lift g x - lift g y) by
            simp only [map_sub, sub_apply]; abel]; exact norm_add_le _ _
    _ ≤ ‖B‖ * ‖lift f x - lift f y‖ * ‖lift g x‖ + ‖B‖ * ‖lift f y‖ * ‖lift g x - lift g y‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ ≤ ‖B‖ * (holderSeminorm 0 α f * ‖x - y‖ ^ α) * supNorm g +
          ‖B‖ * supNorm f * (holderSeminorm 0 α g * ‖x - y‖ ^ α) := by gcongr
    _ = C * ‖x - y‖ ^ α := by ring
theorem derivSeminorm_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) (m : ℕ) {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : ContDiff ℝ m (lift f)) (hg : ContDiff ℝ m (lift g)) :
    derivSeminorm m (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ * ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * derivSeminorm k f * derivSeminorm (m - k) g := by
  refine (derivSeminorm_le_iff
    (B.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg))).mpr fun x ↦ ?_
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf hg x (le_refl (m : WithTop ℕ∞))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (norm_nonneg B))
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_le_derivSeminorm (hf.of_le (by exact_mod_cast hkm)) x)
      (Nat.cast_nonneg _))
    (norm_iteratedFDeriv_le_derivSeminorm (hg.of_le (by exact_mod_cast Nat.sub_le m k)) x)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (derivSeminorm_nonneg k f))
theorem cmNorm_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) (m : ℕ) {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : ContDiff ℝ m (lift f)) (hg : ContDiff ℝ m (lift g)) :
    cmNorm m (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ * ((m + 1 : ℝ) * 2 ^ m) * cmNorm m f * cmNorm m g := by
  rw [cmNorm_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖B‖ * (2 ^ m : ℝ) * cmNorm m f * cmNorm m g)
    fun j hj ↦ ?_).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsum : ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * derivSeminorm k f * derivSeminorm (j - k) g ≤
      (2 ^ j : ℝ) * (cmNorm m f * cmNorm m g) := by
    rw [← (by exact_mod_cast Nat.sum_range_choose j :
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) = (2 ^ j : ℝ)), Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (derivSeminorm_le_cmNorm ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hjm) f)
      (derivSeminorm_le_cmNorm ((Nat.sub_le j k).trans hjm) g)
      (derivSeminorm_nonneg _ g) (cmNorm_nonneg m f)) (Nat.cast_nonneg _)
  exact ((derivSeminorm_bilin_le B j (hf.of_le (by exact_mod_cast hjm))
    (hg.of_le (by exact_mod_cast hjm))).trans
    (mul_le_mul_of_nonneg_left hsum (norm_nonneg B))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjm)
      (mul_nonneg (cmNorm_nonneg m f) (cmNorm_nonneg m g))) (norm_nonneg B)).trans_eq (by ring))
theorem holderNorm_zero_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : ContDiff ℝ 1 (lift f)) (hg : ContDiff ℝ 1 (lift g)) :
    holderNorm 0 α (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ * (holderNorm 0 α f * supNorm g + supNorm f * holderNorm 0 α g) := by
  rw [holderNorm_def, holderNorm_def, holderNorm_def,
    cmNorm_zero_eq_supNorm, cmNorm_zero_eq_supNorm, cmNorm_zero_eq_supNorm]
  linarith [supNorm_bilin_le B ((continuous_lift_iff f).mp hf.continuous)
      ((continuous_lift_iff g).mp hg.continuous),
    holderSeminorm_zero_bilin_le B hα0 hα1 hf hg,
    mul_nonneg (norm_nonneg B) (mul_nonneg (supNorm_nonneg f) (supNorm_nonneg g))]

private def torusFDeriv (f : Torus d → F) (x : Torus d) : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
  fderiv ℝ (lift f) (torusRepr x)
private lemma lift_torusFDeriv (f : Torus d → F) : lift (torusFDeriv f) = fderiv ℝ (lift f) := by
  ext x v; simp only [lift_apply, torusFDeriv]
  rcases (toTorus_eq_iff d).mp (toTorus_torusRepr (toTorus d x)) with ⟨k, hk⟩
  conv_rhs => rw [hk]; rw [fderiv_lift_periodic_int]
private lemma derivSeminorm_torusFDeriv (k : ℕ) (f : Torus d → F) :
    derivSeminorm k (torusFDeriv f) = derivSeminorm (k + 1) f := by
  simp only [derivSeminorm_def, lift_torusFDeriv]; congr 1; ext x
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
private lemma holderSeminorm_fderiv_eq {m : ℕ} {α : ℝ} (f : Torus d → F) :
    (nnHolderNorm α.toNNReal (iteratedFDeriv ℝ m (fderiv ℝ (lift f))) : ℝ) =
      holderSeminorm (m + 1) α f := by
  rw [holderSeminorm_def, show iteratedFDeriv ℝ (m + 1) (lift f) =
      (continuousMultilinearCurryRightEquiv' ℝ m (EuclideanSpace ℝ (Fin d)) F).symm ∘
        iteratedFDeriv ℝ m (fderiv ℝ (lift f)) from
    funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right]
  congr 1; simp only [nnHolderNorm]; congr 1; simp only [eHolderNorm]
  refine iInf_congr fun C ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  simp only [HolderWith, Function.comp_apply,
    (continuousMultilinearCurryRightEquiv' ℝ m (EuclideanSpace ℝ (Fin d)) F).symm.isometry.edist_eq]

/-- Order-`m` Leibniz Hölder seminorm estimate for a continuous bilinear map. -/
theorem holderSeminorm_bilin_le (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {E₁ E₂ G : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {f : Torus d → E₁} {g : Torus d → E₂}
    (hf : ContDiff ℝ (m + 1) (lift f)) (hg : ContDiff ℝ (m + 1) (lift g)) :
    holderSeminorm m α (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
        (holderSeminorm k α f * derivSeminorm (m - k) g +
          derivSeminorm k f * holderSeminorm (m - k) α g) := by
  induction m generalizing E₁ E₂ G with
  | zero => simpa [derivSeminorm_zero_eq_supNorm] using holderSeminorm_zero_bilin_le B hα0 hα1 hf hg
  | succ m ih =>
    let B₁ := B.precompL (EuclideanSpace ℝ (Fin d))
    let B₂ := B.precompR (EuclideanSpace ℝ (Fin d))
    have hdf_cd : ContDiff ℝ (m + 1) (lift (torusFDeriv f)) := by
      rw [lift_torusFDeriv]; exact hf.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)
    have hdg_cd : ContDiff ℝ (m + 1) (lift (torusFDeriv g)) := by
      rw [lift_torusFDeriv]; exact hg.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)
    have hf_cd : ContDiff ℝ (m + 1) (lift f) := hf.of_le (by norm_cast; omega)
    have hg_cd : ContDiff ℝ (m + 1) (lift g) := hg.of_le (by norm_cast; omega)
    have hfderiv_eq : fderiv ℝ (lift fun x ↦ B (f x) (g x)) =
        lift ((fun x ↦ B₁ (torusFDeriv f x) (g x)) + (fun x ↦ B₂ (f x) (torusFDeriv g x))) := by
      ext x v
      have hhas : HasFDerivAt (fun y ↦ B (lift f y) (lift g y))
          (B₁ (fderiv ℝ (lift f) x) (lift g x) + B₂ (lift f x) (fderiv ℝ (lift g) x)) x := by
        refine ((B.isBoundedBilinearMap.hasFDerivAt (lift f x, lift g x)).comp x
          (((hf.differentiable (by norm_cast) x).hasFDerivAt).prodMk
            ((hg.differentiable (by norm_cast) x).hasFDerivAt))).congr_fderiv ?_
        ext w; simp only [B₁, B₂, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply]; rw [add_comm]; rfl
      rw [show lift (fun y ↦ B (f y) (g y)) = fun y ↦ B (lift f y) (lift g y) from rfl,
        hhas.fderiv, lift_add, Pi.add_apply]
      simp [lift_apply, ← congrFun (lift_torusFDeriv f) x, ← congrFun (lift_torusFDeriv g) x]
    have hstep1 : holderSeminorm (m + 1) α (fun x ↦ B (f x) (g x)) ≤
        holderSeminorm m α (fun x ↦ B₁ (torusFDeriv f x) (g x)) +
          holderSeminorm m α (fun x ↦ B₂ (f x) (torusFDeriv g x)) := by
      rw [← holderSeminorm_fderiv_eq, hfderiv_eq]
      exact holderSeminorm_add_le hα0 hα1
        (B₁.isBoundedBilinearMap.contDiff.comp (hdf_cd.prodMk hg_cd))
        (B₂.isBoundedBilinearMap.contDiff.comp (hf_cd.prodMk hdg_cd))
    set a : ℕ → ℝ := fun j ↦ holderSeminorm j α f * derivSeminorm (m + 1 - j) g +
      derivSeminorm j f * holderSeminorm (m + 1 - j) α g
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
      have := holderSeminorm_nonneg j α f; have := derivSeminorm_nonneg (m + 1 - j) g
      have := derivSeminorm_nonneg j f; have := holderSeminorm_nonneg (m + 1 - j) α g; positivity
    have h1' : holderSeminorm m α (fun x ↦ B₁ (torusFDeriv f x) (g x)) ≤
        ‖B‖ * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * a (k + 1) := by
      have hih := ih B₁ hdf_cd hg_cd
      simp_rw [derivSeminorm_torusFDeriv, holderSeminorm_def, lift_torusFDeriv,
        holderSeminorm_fderiv_eq] at hih
      refine hih.trans ((mul_le_mul_of_nonneg_right (B.norm_precompL_le (EuclideanSpace ℝ (Fin d)))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn (k + 1)))).trans_eq' ?_)
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, holderSeminorm_def]; rw [show m + 1 - (k + 1) = m - k by omega]
    have h2' : holderSeminorm m α (fun x ↦ B₂ (f x) (torusFDeriv g x)) ≤
        ‖B‖ * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * a k := by
      have hih := ih B₂ hf_cd hdg_cd
      simp_rw [derivSeminorm_torusFDeriv, holderSeminorm_def, lift_torusFDeriv,
        holderSeminorm_fderiv_eq] at hih
      refine hih.trans ((mul_le_mul_of_nonneg_right (B.norm_precompR_le (EuclideanSpace ℝ (Fin d)))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn k))).trans_eq' ?_)
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simp only [a, holderSeminorm_def]; rw [show m + 1 - k = m - k + 1 by omega]
    have hpascal : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * a (k + 1) +
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * a k =
        ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * a k := by
      rw [Finset.sum_range_succ' _ (m + 1),
        Finset.sum_range_succ' (fun k ↦ (m.choose k : ℝ) * a k) m,
        Finset.sum_range_succ (fun k ↦ (m.choose k : ℝ) * a (k + 1)) m,
        Finset.sum_range_succ (fun k ↦ ((m + 1).choose (k + 1) : ℝ) * a (k + 1)) m]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      have hmid : ∑ k ∈ Finset.range m, ((m.choose k : ℝ) + (m.choose (k + 1) : ℝ)) * a (k + 1) =
          ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℝ) * a (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          congr 1; exact_mod_cast (Nat.choose_succ_succ m k).symm
      simp_rw [add_mul, Finset.sum_add_distrib] at hmid; linarith
    exact (hstep1.trans (add_le_add h1' h2')).trans_eq (by rw [← mul_add, hpascal])

/-! ### Interpolation and embedding estimates on `Torus d` -/

theorem holderSeminorm_le_rpow_mul_rpow {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderSeminorm m α f ≤
      (2 * derivSeminorm m f) ^ (1 - α) * (derivSeminorm (m + 1) f) ^ α := by
  have hnn : 0 ≤ (2 * derivSeminorm m f) ^ (1 - α) * (derivSeminorm (m + 1) f) ^ α := by
    have := derivSeminorm_nonneg m f; have := derivSeminorm_nonneg (m + 1) f; positivity
  simpa [Real.coe_toNNReal _ hnn] using
    holderSeminorm_le_of_holderWith (holderWith_iteratedFDeriv_rpow hα0 hα1 hf)
theorem holderSeminorm_le_eps {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) {ε : ℝ} (hε : 0 < ε) :
    holderSeminorm m α f ≤
      2 * ε ^ (-α) * derivSeminorm m f + ε ^ (1 - α) * derivSeminorm (m + 1) f := by
  set M₀ := derivSeminorm m f; set M₁ := derivSeminorm (m + 1) f
  set a := 2 * ε ^ (-α) * M₀; set b := ε ^ (1 - α) * M₁
  have hM₀ := derivSeminorm_nonneg m f; have hM₁ := derivSeminorm_nonneg (m + 1) f
  have ⟨ha, hb⟩ : 0 ≤ a ∧ 0 ≤ b := ⟨by positivity, by positivity⟩
  have hcancel : (2 * M₀) ^ (1 - α) * M₁ ^ α = a ^ (1 - α) * b ^ α := by
    have hexp : (ε ^ (-α)) ^ (1 - α) * (ε ^ (1 - α)) ^ α = 1 := by
      rw [← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
        show -α * (1 - α) + (1 - α) * α = 0 by ring, Real.rpow_zero]
    calc (2 * M₀) ^ (1 - α) * M₁ ^ α
        = ((ε ^ (-α)) ^ (1 - α) * (ε ^ (1 - α)) ^ α) * ((2 * M₀) ^ (1 - α) * M₁ ^ α) := by
          rw [hexp, one_mul]
      _ = (ε ^ (-α) * (2 * M₀)) ^ (1 - α) * (ε ^ (1 - α) * M₁) ^ α := by
          have h1 : (ε ^ (-α) * (2 * M₀)) ^ (1 - α) =
              (ε ^ (-α)) ^ (1 - α) * (2 * M₀) ^ (1 - α) := by
            rw [show ε ^ (-α) * (2 * M₀) = (ε ^ (-α) * M₀) * 2 by ring,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity : 0 ≤ M₀),
              Real.mul_rpow (by positivity) (by positivity : 0 ≤ M₀)]; ring
          rw [h1, Real.mul_rpow (by positivity) hM₁]; ring
      _ = a ^ (1 - α) * b ^ α := by simp only [a, b]; ring_nf
  refine (holderSeminorm_le_rpow_mul_rpow hα0 hα1 hf).trans (hcancel.trans_le
    ((mul_le_mul (Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) (sub_nonneg.mpr hα1))
      (Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hα0)
      (by positivity) (by positivity)).trans_eq ?_))
  by_cases h0 : a + b = 0
  · rw [h0]; by_cases hαz : α = 0 <;> simp [hαz, Real.zero_rpow]
  · rw [← Real.rpow_add (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)),
      sub_add_cancel, Real.rpow_one]
theorem holderSeminorm_le_two_mul_add {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : Torus d → F} (hf : ContDiff ℝ (m + 1) (lift f)) :
    holderSeminorm m α f ≤ 2 * derivSeminorm m f + derivSeminorm (m + 1) f := by
  simpa using holderSeminorm_le_eps hα0 hα1 hf zero_lt_one
theorem derivSeminorm_succ_le_landau {k : ℕ} {f : Torus d → F} (hf : ContDiff ℝ (k + 2) (lift f))
    {ε : ℝ} (hε : 0 < ε) :
    derivSeminorm (k + 1) f ≤ 2 * derivSeminorm k f / ε + derivSeminorm (k + 2) f * ε :=
  (derivSeminorm_le_iff (hf.of_le (by norm_cast; omega))).mpr fun x ↦
    hf.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le
      (norm_iteratedFDeriv_le_derivSeminorm (hf.of_le (by norm_cast; omega)))
      (norm_iteratedFDeriv_le_derivSeminorm hf) hε x
theorem exists_derivSeminorm_le_mul_add_supNorm {m₁ m₂ : ℕ} (hm : m₁ < m₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ f : Torus d → F, IsPeriodicSmooth f →
      derivSeminorm m₁ f ≤ δ * derivSeminorm m₂ f + C * supNorm f := by
  induction m₂ generalizing m₁ δ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : m₁ = 0 := by omega
      exact ⟨1, one_pos, fun f _ ↦ by
        rw [derivSeminorm_zero_eq_supNorm, one_mul]
        linarith [mul_nonneg hδ.le (derivSeminorm_nonneg 1 f)]⟩
    | succ k =>
      have htop : ∀ δ' > 0, ∃ C > 0, ∀ f : Torus d → F, IsPeriodicSmooth f →
          derivSeminorm (k + 1) f ≤ δ' * derivSeminorm (k + 2) f + C * supNorm f := by
        intro δ' hδ'; cases k with
        | zero =>
          refine ⟨4 / δ', by positivity, fun f hf ↦ ?_⟩
          have hL := derivSeminorm_succ_le_landau (k := 0) (hf.contDiff 2)
            (by positivity : 0 < δ' / 2)
          rw [derivSeminorm_zero_eq_supNorm] at hL; have := derivSeminorm_nonneg 2 f
          nlinarith [show 2 * supNorm f / (δ' / 2) = 4 / δ' * supNorm f by ring]
        | succ k' =>
          obtain ⟨C₁, hC₁, hih⟩ := ih (m₁ := k' + 1) (by omega) (δ := δ' / 8) (by positivity)
          refine ⟨8 * C₁ / δ', by positivity, fun f hf ↦ ?_⟩
          have hL := derivSeminorm_succ_le_landau (k := k' + 1) (hf.contDiff (k' + 3))
            (by positivity : 0 < δ' / 2)
          have hmul := mul_le_mul_of_nonneg_left (hih f hf) (by positivity : (0 : ℝ) ≤ 4 / δ')
          have halg : 4 / δ' * (δ' / 8 * derivSeminorm (k' + 1 + 1) f + C₁ * supNorm f) +
              derivSeminorm (k' + 1 + 2) f * (δ' / 2) =
              1 / 2 * derivSeminorm (k' + 1 + 1) f +
                1 / 2 * (δ' * derivSeminorm (k' + 1 + 2) f) + 4 * C₁ / δ' * supNorm f := by
            field_simp; ring
          linarith [show 2 * derivSeminorm (k' + 1) f / (δ' / 2) =
              4 / δ' * derivSeminorm (k' + 1) f by ring,
            show 8 * C₁ / δ' * supNorm f = 2 * (4 * C₁ / δ' * supNorm f) by ring]
      by_cases htop_eq : m₁ = k + 1
      · subst htop_eq; exact htop δ hδ
      · obtain ⟨C₁, hC₁, hih1⟩ := ih (m₁ := m₁) (by omega) (δ := 1) one_pos
        obtain ⟨C₂, hC₂, hih2⟩ := htop δ hδ
        exact ⟨C₁ + C₂, by positivity, fun f hf ↦ by linarith [hih1 f hf, hih2 f hf]⟩
theorem exists_derivSeminorm_le_add_supNorm {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∃ C > 0, ∀ f : Torus d → F, IsPeriodicSmooth f →
      derivSeminorm m₁ f ≤ C * (derivSeminorm m₂ f + supNorm f) := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact ⟨1, one_pos, fun f _ ↦ by rw [one_mul]; linarith [supNorm_nonneg f]⟩
  · obtain ⟨C, hC, h⟩ := exists_derivSeminorm_le_mul_add_supNorm (d := d) (F := F) hlt one_pos
    exact ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun f hf ↦
      (h f hf).trans ((add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left 1 C) (derivSeminorm_nonneg m₂ f))
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (supNorm_nonneg f))).trans_eq (by ring))⟩
end HolderSpaces

/-! ## Section 4: Oscillatory Exponentials and Stationary Phase Integral Estimates -/

section StationaryPhase
variable {d : ℕ}

/-- Canonical embedding of an integer frequency vector into `EuclideanSpace ℝ (Fin d)`. -/
def freqVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
theorem freqVec_def (k : Fin d → ℤ) : freqVec k = WithLp.toLp 2 fun i ↦ (k i : ℝ) := by rfl
@[simp] theorem freqVec_apply (k : Fin d → ℤ) (i : Fin d) : freqVec k i = (k i : ℝ) := by rfl
theorem one_le_norm_freqVec {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ ‖freqVec k‖ := by
  have ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  exact (show (1 : ℝ) ≤ |(k i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans
    (by simpa [freqVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec k) i)
theorem norm_freqVec_pos {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < ‖freqVec k‖ :=
  lt_of_lt_of_le one_pos (one_le_norm_freqVec hk)

/-- Complex oscillatory exponential `x ↦ exp (i ⟨k, x⟩)` on `Torus d`. -/
def oscExp (k : Fin d → ℤ) (x : Torus d) : ℂ :=
  UnitAddTorus.mFourier k (torusEquivUnitAddTorus d x)
theorem oscExp_def (k : Fin d → ℤ) :
    oscExp k = fun x ↦ UnitAddTorus.mFourier k (torusEquivUnitAddTorus d x) := by rfl
theorem oscExp_apply (k : Fin d → ℤ) (x : Torus d) :
    oscExp k x = UnitAddTorus.mFourier k (torusEquivUnitAddTorus d x) := by rfl
theorem oscExp_toTorus (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    oscExp k (toTorus d x) =
      Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * (x.ofLp i : ℂ)) := by
  rw [oscExp_apply, torusEquivUnitAddTorus_toTorus,
    show UnitAddTorus.ofEuclidean d ((2 * Real.pi)⁻¹ • x) =
      fun i ↦ ((((2 * Real.pi)⁻¹ * x.ofLp i : ℝ) : UnitAddCircle)) by
    ext i; simp [UnitAddTorus.ofEuclidean_apply], TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hpi]
@[simp] theorem norm_oscExp (k : Fin d → ℤ) (x : Torus d) : ‖oscExp k x‖ = 1 :=
  UnitAddTorus.norm_mFourier_apply k (torusEquivUnitAddTorus d x)

private def phaseCLM (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp (innerSL ℝ (freqVec k)))
private lemma phaseCLM_apply (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    phaseCLM k x = Complex.I * (⟪freqVec k, x⟫_ℝ : ℂ) := rfl
private lemma norm_phaseCLM_le (k : Fin d → ℤ) : ‖phaseCLM k‖ ≤ ‖freqVec k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    rw [phaseCLM_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact abs_real_inner_le_norm (freqVec k) x
private lemma lift_oscExp_eq (k : Fin d → ℤ) :
    lift (oscExp k) = fun x ↦ Complex.exp (phaseCLM k x) := by
  ext x; rw [lift_apply, oscExp_toTorus, phaseCLM_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, freqVec_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_comm]
private lemma hasFDerivAt_lift_oscExp (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lift (oscExp k)) (lift (oscExp k) x • phaseCLM k) x := by
  rw [lift_oscExp_eq]; exact ((phaseCLM k).hasFDerivAt).cexp

theorem isPeriodicSmooth_oscExp (k : Fin d → ℤ) : IsPeriodicSmooth (oscExp k) := by
  rw [isPeriodicSmooth_iff, lift_oscExp_eq]; exact Complex.contDiff_exp.comp (phaseCLM k).contDiff
theorem pDeriv_oscExp (i : Fin d) (k : Fin d → ℤ) (x : Torus d) :
    pDeriv i (oscExp k) x = Complex.I * (k i : ℂ) * oscExp k x := by
  obtain ⟨y, rfl⟩ := surjective_toTorus d x
  have h1 := congrFun (lift_pDeriv i (oscExp k)) y; rw [lift_apply] at h1
  rw [h1, (hasFDerivAt_lift_oscExp k y).fderiv, smul_apply, smul_eq_mul, phaseCLM_apply,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, freqVec_apply,
    Complex.ofReal_intCast, lift_apply]; ring
theorem pLaplacian_oscExp (k : Fin d → ℤ) (x : Torus d) :
    pLaplacian (oscExp k) x = -((‖freqVec k‖ ^ 2 : ℝ) : ℂ) * oscExp k x := by
  simp only [pLaplacian_apply]
  have hterm : ∀ i : Fin d, pDeriv i (pDeriv i (oscExp k)) x = -((k i : ℂ) ^ 2) * oscExp k x :=
    fun i ↦ by
      rw [show pDeriv i (oscExp k) = (Complex.I * (k i : ℂ)) • oscExp k from
          funext fun y ↦ by rw [Pi.smul_apply, pDeriv_oscExp, smul_eq_mul],
        pDeriv_smul i _ (isPeriodicSmooth_oscExp k).differentiable, Pi.smul_apply,
        pDeriv_oscExp, smul_eq_mul,
        show Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ) * oscExp k x) =
          Complex.I ^ 2 * (k i : ℂ) ^ 2 * oscExp k x by ring, Complex.I_sq]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  simp only [freqVec_apply, Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast]

private theorem iteratedFDeriv_lift_oscExp_apply (k : Fin d → ℤ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (lift (oscExp k)) x v =
      lift (oscExp k) x * ∏ j : Fin m, phaseCLM k (v j) := by
  induction m generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    rw [iteratedFDeriv_succ_apply_left]
    let M := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ m ℂ).compContinuousLinearMap
      (fun _ ↦ phaseCLM k)
    have hM : ∀ w, M w = ∏ j : Fin m, phaseCLM k (w j) := fun w ↦ by
      simp [M, ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_ofFn]
    rw [show iteratedFDeriv ℝ m (lift (oscExp k)) = fun y ↦ lift (oscExp k) y • M from
        funext fun y ↦ ContinuousMultilinearMap.ext fun w ↦ by simp [ih y w, hM, smul_eq_mul],
      ((hasFDerivAt_lift_oscExp k x).smul_const M).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hM,
      Fin.prod_univ_succ, Fin.tail]; ring

theorem derivSeminorm_oscExp_le (k : Fin d → ℤ) (m : ℕ) :
    derivSeminorm m (oscExp k) ≤ ‖freqVec k‖ ^ m := by
  refine (derivSeminorm_le_iff ((isPeriodicSmooth_oscExp k).contDiff m)).mpr fun x ↦
    ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_lift_oscExp_apply, norm_mul, lift_apply, norm_oscExp, one_mul, norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
    ((phaseCLM k).le_opNorm (v j)).trans
      (mul_le_mul_of_nonneg_right (norm_phaseCLM_le k) (norm_nonneg _))).trans_eq
    (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
theorem holderSeminorm_oscExp_le (k : Fin d → ℤ) (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    holderSeminorm m α (oscExp k) ≤
      (2 * ‖freqVec k‖ ^ m) ^ (1 - α) * (‖freqVec k‖ ^ (m + 1)) ^ α :=
  (holderSeminorm_le_rpow_mul_rpow hα0 hα1 ((isPeriodicSmooth_oscExp k).contDiff (m + 1))).trans
    (mul_le_mul (Real.rpow_le_rpow (by have := derivSeminorm_nonneg m (oscExp k); positivity)
        (mul_le_mul_of_nonneg_left (derivSeminorm_oscExp_le k m) (by norm_num))
        (sub_nonneg.mpr hα1))
      (Real.rpow_le_rpow (derivSeminorm_nonneg (m + 1) (oscExp k))
        (derivSeminorm_oscExp_le k (m + 1)) hα0)
      (by have := derivSeminorm_nonneg (m + 1) (oscExp k); positivity) (by positivity))
theorem integral_oscExp_eq_zero {k : Fin d → ℤ} (hk : k ≠ 0) : ∫ x : Torus d, oscExp k x = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  have hzero := integral_pDeriv_eq_zero i ((isPeriodicSmooth_oscExp k).contDiff 1)
  simp_rw [pDeriv_oscExp] at hzero; rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hi))

private def pDirDeriv (v : EuclideanSpace ℝ (Fin d)) (c : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∑ j : Fin d, (v.ofLp j : ℂ) * pDeriv j c x
private lemma isPeriodicSmooth_pDirDeriv (v : EuclideanSpace ℝ (Fin d)) {c : Torus d → ℂ}
    (hc : IsPeriodicSmooth c) : IsPeriodicSmooth (pDirDeriv v c) := by
  rw [isPeriodicSmooth_iff, show lift (pDirDeriv v c) =
      fun x ↦ ∑ j : Fin d, (v.ofLp j : ℂ) * lift (pDeriv j c) x by
    ext x; simp [lift_apply, pDirDeriv]]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hc.pDeriv j)
private lemma lift_pDirDeriv (v : EuclideanSpace ℝ (Fin d)) {c : Torus d → ℂ}
    (x : EuclideanSpace ℝ (Fin d)) : lift (pDirDeriv v c) x = fderiv ℝ (lift c) x v := by
  simp only [lift_apply, pDirDeriv]
  conv_rhs => rw [show v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := congrFun (lift_pDeriv j c) x; rw [lift_apply] at h1
  rw [map_smul, Complex.real_smul, h1]
private lemma lift_pDirDeriv_iterate (v : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) (x : EuclideanSpace ℝ (Fin d)) :
    lift ((pDirDeriv v)^[m] c) x = iteratedFDeriv ℝ m (lift c) x (fun _ ↦ v) := by
  induction m generalizing c with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (isPeriodicSmooth_pDirDeriv v hc),
      show lift (pDirDeriv v c) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ (lift c) from
        funext fun y ↦ lift_pDirDeriv v y,
      (ContinuousLinearMap.apply ℝ ℂ v).iteratedFDeriv_comp_left
        ((hc.fderiv_right (m := (m : ℕ)) (by simp)).contDiffAt) le_rfl,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]; rfl
private lemma integral_pDirDeriv_mul_oscExp (v : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) :
    Complex.I * (⟪freqVec n, v⟫_ℝ : ℂ) * ∫ x : Torus d, c x * oscExp n x =
      -∫ x : Torus d, pDirDeriv v c x * oscExp n x := by
  have hstep : ∫ x : Torus d, pDirDeriv v c x * oscExp n x =
      ∑ j : Fin d, (v.ofLp j : ℂ) * ∫ x : Torus d, pDeriv j c x * oscExp n x := by
    simp only [pDirDeriv, Finset.sum_mul]
    rw [integral_finsetSum (f := fun j x ↦ (v.ofLp j : ℂ) * pDeriv j c x * oscExp n x) _
      fun j _ ↦ integrable_of_cont ((continuous_const.mul (hc.pDeriv j).continuous).mul
        (isPeriodicSmooth_oscExp n).continuous)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_assoc]; exact integral_const_mul _ _
  have hibp : ∀ j : Fin d, ∫ x : Torus d, pDeriv j c x * oscExp n x =
      -(Complex.I * (n j : ℂ)) * ∫ x : Torus d, c x * oscExp n x := fun j ↦ by
    have h := integral_mul_pDeriv_eq_neg j (hc.contDiff 1) ((isPeriodicSmooth_oscExp n).contDiff 1)
    rw [show ∫ x : Torus d, pDeriv j c x * oscExp n x = -∫ x : Torus d, c x * pDeriv j (oscExp n) x
        by rw [h, neg_neg], show (fun x ↦ c x * pDeriv j (oscExp n) x) =
        fun x ↦ (Complex.I * (n j : ℂ)) * (c x * oscExp n x) from
      funext fun x ↦ by rw [pDeriv_oscExp]; ring, integral_const_mul, neg_mul]
  rw [hstep]; simp_rw [hibp, ← mul_assoc]; rw [← Finset.sum_mul, ← neg_mul]; congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, freqVec_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, mul_neg,
    Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Stationary phase integral estimate on `Torus d`** (sharp in both `lam` and `‖freqVec k‖`). -/
theorem norm_integral_mul_oscExp_le {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) (m : ℕ) :
    ‖∫ x : Torus d, c x * oscExp (fun i ↦ (lam : ℤ) * k i) x‖ ≤
      (2 * Real.pi) ^ d * derivSeminorm m c / ((lam : ℝ) * ‖freqVec k‖) ^ m := by
  let n : Fin d → ℤ := fun i ↦ (lam : ℤ) * k i
  let v : EuclideanSpace ℝ (Fin d) := ‖freqVec k‖⁻¹ • freqVec k
  have hk_pos : 0 < ‖freqVec k‖ := norm_freqVec_pos hk
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hk_pos.ne']
  have hinner : ⟪freqVec n, v⟫_ℝ = (lam : ℝ) * ‖freqVec k‖ := by
    rw [show freqVec n = (lam : ℝ) • freqVec k by ext i; simp [n, freqVec_apply],
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; field_simp [hk_pos.ne']
  set freq : ℝ := (lam : ℝ) * ‖freqVec k‖
  have hiter : ∀ r : ℕ, ∀ g : Torus d → ℂ, IsPeriodicSmooth g →
      (Complex.I * (freq : ℂ)) ^ r * ∫ x : Torus d, g x * oscExp n x =
        (-1 : ℂ) ^ r * ∫ x : Torus d, (pDirDeriv v)^[r] g x * oscExp n x := by
    intro r; induction r with
    | zero => intro g _; simp
    | succ r ihr =>
      intro g hg
      have h1 := integral_pDirDeriv_mul_oscExp v n hg; rw [hinner] at h1
      rw [show (Complex.I * (freq : ℂ)) ^ (r + 1) * ∫ x : Torus d, g x * oscExp n x =
          (Complex.I * (freq : ℂ)) ^ r * ((Complex.I * (freq : ℂ)) *
            ∫ x : Torus d, g x * oscExp n x) by ring,
        h1, mul_neg, ihr (pDirDeriv v g) (isPeriodicSmooth_pDirDeriv v hg),
        Function.iterate_succ_apply, show (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) by ring, neg_mul]
  have hnorm_eq : freq ^ m * ‖∫ x : Torus d, c x * oscExp n x‖ =
      ‖∫ x : Torus d, (pDirDeriv v)^[m] c x * oscExp n x‖ := by
    have hm_norm := congrArg norm (hiter m c hc)
    simpa [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ freq)] using hm_norm
  rw [le_div_iff₀ (by positivity), mul_comm, hnorm_eq]
  refine (norm_integral_le_of_norm_le_const (C := derivSeminorm m c)
    (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [volume_torus_real]; ring)
  rw [norm_mul, norm_oscExp, mul_one]; obtain ⟨y, rfl⟩ := surjective_toTorus d x
  have hlift := lift_pDirDeriv_iterate v m hc y; rw [lift_apply] at hlift; rw [hlift]
  exact ((iteratedFDeriv ℝ m (lift c) y).le_opNorm _).trans
    (by simpa [hv_norm] using norm_iteratedFDeriv_le_derivSeminorm (hc.contDiff m) y)

/-- Stationary phase corollary dropping the `‖freqVec k‖ ≥ 1` factor for nonzero `k`. -/
theorem norm_integral_mul_oscExp_le_div_pow {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ}
    (hlam : 1 ≤ lam) {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) (m : ℕ) :
    ‖∫ x : Torus d, c x * oscExp (fun i ↦ (lam : ℤ) * k i) x‖ ≤
      (2 * Real.pi) ^ d * derivSeminorm m c / (lam : ℝ) ^ m :=
  (norm_integral_mul_oscExp_le hk hlam hc m).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (derivSeminorm_nonneg m c))
      (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith [one_le_norm_freqVec hk]) m))
end StationaryPhase
end PeriodicPDE
