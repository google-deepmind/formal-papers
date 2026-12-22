module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Open Hyperrectangles, Reference Scaling, and Sobolev Seminorms

Defines axis-aligned open hyperrectangles `FiniteElement.openBox` in `EuclideanSpace ℝ (Fin n)`,
mesh size `boxMeshSize`, shape-regular aspect ratio `HasBoundedAspectRatio`, reference-to-physical
scaling maps `boxLinearEquiv` and `boxAffineMap`, iterated Sobolev order restrictions `lowerOrderN`,
and `H^k` seminorms `sobolevSeminorm` on `TauCeti`'s weak Sobolev spaces `Wkp ℝ U m 2` with
two-sided reference cube pullback scaling.

## Main declarations
- `FiniteElement.openBox`, `FiniteElement.boxMeshSize`, `FiniteElement.HasBoundedAspectRatio`
- `FiniteElement.boxLinearEquiv`, `FiniteElement.boxAffineMap`, `FiniteElement.boxAffineMapInv`
- `FiniteElement.lowerOrderNL`, `FiniteElement.lowerOrderN`, `FiniteElement.sobolevSeminorm`
- `FiniteElement.norm_sq_eq_sum_sobolevSeminorm_sq`, `FiniteElement.sobolevSeminorm_restrictL_le`,
  `FiniteElement.sobolevSeminorm_of_contDiffOn`, `FiniteElement.qmp_affine_restrict`,
  `FiniteElement.exists_pullback_openBox`

## References

* Xin Li, *On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality
  method*, arXiv:1210.5312 (2012) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

namespace FiniteElement

section OpenBox

variable {n : ℕ}

/-- Axis-aligned open hyperrectangle `{x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}` in `EuclideanSpace ℝ
  (Fin n)`. -/
def openBox (a b : Fin n → ℝ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, a i < x i ∧ x i < b i}
  is_open' := by
    have hEq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i < x i ∧ x i < b i} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (a i) (b i) := by
      ext x; simp [mem_Ioo]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem openBox_def (a b : Fin n → ℝ) :
    (openBox a b : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  rfl

@[simp, grind =]
theorem mem_openBox_iff {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  rfl

theorem convex_openBox (a b : Fin n → ℝ) :
    Convex ℝ (openBox a b : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy c d hc hd hcd i
  have hxi := hx i; have hyi := hy i
  have h1 : a i < c * x i + d * y i := by
    have ha : a i = c * a i + d * a i := by linear_combination -a i * hcd
    rcases hc.eq_or_lt with rfl | hc'
    · simp only [zero_add] at hcd; subst hcd; simp [hyi.1]
    · nlinarith [hxi.1, hyi.1]
  have h2 : c * x i + d * y i < b i := by
    have hb : b i = c * b i + d * b i := by linear_combination -b i * hcd
    rcases hc.eq_or_lt with rfl | hc'
    · simp only [zero_add] at hcd; subst hcd; simp [hyi.2]
    · nlinarith [hxi.2, hyi.2]
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ⟨h1, h2⟩

theorem isBounded_openBox (a b : Fin n → ℝ) :
    Bornology.IsBounded (openBox a b : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√(∑ i : Fin n, (max |a i| |b i|) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := hx i
  have hle : |x i| ≤ max |a i| |b i| := abs_le.mpr
    ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|],
     by linarith [le_abs_self (b i), le_max_right |a i| |b i|]⟩
  simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i)]) hle

theorem nonempty_openBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    (openBox a b : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ (a i + b i) / 2), fun i ↦ ?_⟩
  have h := hab i
  change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
  constructor <;> linarith

theorem volume_openBox (a b : Fin n → ℝ) :
    volume (openBox a b : Set (EuclideanSpace ℝ (Fin n))) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      (openBox a b : Set (EuclideanSpace ℝ (Fin n))) = Set.univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext x; simp [mem_pi, mem_Ioo]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (openBox a b).isOpen.measurableSet.nullMeasurableSet, hpre, Real.volume_pi_Ioo]

theorem volume_openBox_of_le {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume (openBox a b : Set (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
  rw [volume_openBox, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

theorem volume_openBox_pos {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume (openBox a b : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [volume_openBox_of_le fun i ↦ (hab i).le, ENNReal.ofReal_pos]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)

theorem volume_openBox_ne_top (a b : Fin n → ℝ) :
    volume (openBox a b : Set (EuclideanSpace ℝ (Fin n))) ≠ (⊤ : ℝ≥0∞) := by
  rw [volume_openBox]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Maximal coordinate side length `max_i (b_i - a_i)` of an axis-aligned hyperrectangle (0 when
  `n = 0`). -/
def boxMeshSize (a b : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ b i - a i
  else 0

theorem boxMeshSize_def (a b : Fin n → ℝ) :
    boxMeshSize a b =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h fun i ↦ b i - a i
      else 0 := by rfl

theorem le_boxMeshSize (a b : Fin n → ℝ) (i : Fin n) : b i - a i ≤ boxMeshSize a b := by
  rw [boxMeshSize_def]
  split_ifs with h
  · exact Finset.le_sup' (fun j ↦ b j - a j) (Finset.mem_univ i)
  · exact absurd ⟨i, Finset.mem_univ i⟩ h

theorem boxMeshSize_nonneg {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) : 0 ≤ boxMeshSize a b := by
  rw [boxMeshSize_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (sub_nonneg.mpr (hab i)).trans (Finset.le_sup' (fun j ↦ b j - a j) hi)
  · exact le_rfl

theorem boxMeshSize_pos (hn : 0 < n) {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    0 < boxMeshSize a b :=
  (sub_pos.mpr (hab ⟨0, hn⟩)).trans_le (le_boxMeshSize a b ⟨0, hn⟩)

@[simp, grind =]
theorem boxMeshSize_zero_one (hn : 0 < n) :
    boxMeshSize (0 : Fin n → ℝ) (1 : Fin n → ℝ) = 1 := by
  rw [boxMeshSize_def]
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) ?_
    exact le_trans (by simp) (Finset.le_sup'
      (fun i : Fin n ↦ (1 : Fin n → ℝ) i - (0 : Fin n → ℝ) i) (Finset.mem_univ ⟨0, hn⟩))
  · exact absurd ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h

/-- Uniform shape-regularity predicate requiring `0 < γ`, `∀ i, a i < b i`, and `boxMeshSize a b
  ≤ γ * (b i - a i)` for all `i`. -/
def HasBoundedAspectRatio (a b : Fin n → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ (∀ i, a i < b i) ∧ ∀ i, boxMeshSize a b ≤ γ * (b i - a i)

@[simp, grind =]
theorem hasBoundedAspectRatio_iff {a b : Fin n → ℝ} {γ : ℝ} :
    HasBoundedAspectRatio a b γ ↔
      0 < γ ∧ (∀ i, a i < b i) ∧ ∀ i, boxMeshSize a b ≤ γ * (b i - a i) := by rfl

theorem hasBoundedAspectRatio_zero_one {γ : ℝ} (hγ : 1 ≤ γ) :
    HasBoundedAspectRatio (0 : Fin n → ℝ) (1 : Fin n → ℝ) γ := by
  rw [hasBoundedAspectRatio_iff]
  refine ⟨by linarith, fun _ ↦ by simp, fun i ↦ ?_⟩
  rw [boxMeshSize_zero_one i.pos]; simpa using hγ

theorem HasBoundedAspectRatio.mono {a b : Fin n → ℝ} {γ₁ γ₂ : ℝ}
    (h : HasBoundedAspectRatio a b γ₁) (hγ : γ₁ ≤ γ₂) : HasBoundedAspectRatio a b γ₂ := by
  rw [hasBoundedAspectRatio_iff] at h ⊢
  exact ⟨h.1.trans_le hγ, h.2.1, fun i ↦
    (h.2.2 i).trans (mul_le_mul_of_nonneg_right hγ (sub_nonneg.mpr (h.2.1 i).le))⟩

/-- Diagonal continuous linear equivalence scaling `(0, 1)^n` to side lengths `b_i - a_i`. -/
def boxLinearEquiv {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (b i - a i) * x i)
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ (b i - a i)⁻¹ * y i)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      left_inv := fun _ ↦ by ext i; simp [(sub_pos.mpr (hab i)).ne']
      right_inv := fun _ ↦ by ext i; simp [(sub_pos.mpr (hab i)).ne'] }

@[simp, grind =]
theorem boxLinearEquiv_apply {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxLinearEquiv hab x i = (b i - a i) * x i := by rfl

@[simp, grind =]
theorem boxLinearEquiv_symm_apply {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (boxLinearEquiv hab).symm y i = (b i - a i)⁻¹ * y i := by rfl

/-- Operator norm bound `‖boxLinearEquiv hab‖ ≤ boxMeshSize a b`. -/
theorem norm_boxLinearEquiv_le {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ‖(boxLinearEquiv hab : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      boxMeshSize a b := by
  have hnn : 0 ≤ boxMeshSize a b := boxMeshSize_nonneg fun i ↦ (hab i).le
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hnn,
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : 0 ≤ b i - a i := sub_nonneg.mpr (hab i).le
  have hsq : (b i - a i) ^ 2 ≤ (boxMeshSize a b) ^ 2 :=
    sq_le_sq' (by linarith [le_boxMeshSize a b i]) (le_boxMeshSize a b i)
  simp only [ContinuousLinearEquiv.coe_coe, boxLinearEquiv_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Inverse operator norm bound `‖(boxLinearEquiv hab).symm‖ ≤ γ / boxMeshSize a b` under aspect
  ratio `γ`. -/
theorem norm_boxLinearEquiv_symm_le (hn : 0 < n) {a b : Fin n → ℝ} {γ : ℝ}
    (hγ : HasBoundedAspectRatio a b γ) :
    ‖((boxLinearEquiv (hasBoundedAspectRatio_iff.mp hγ).2.1).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      γ / boxMeshSize a b := by
  rw [hasBoundedAspectRatio_iff] at hγ
  have hh : 0 < boxMeshSize a b := boxMeshSize_pos hn hγ.2.1
  have hC : 0 ≤ γ / boxMeshSize a b := div_nonneg hγ.1.le hh.le
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hC,
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : 0 < b i - a i := sub_pos.mpr (hγ.2.1 i)
  have hinv : (b i - a i)⁻¹ ≤ γ / boxMeshSize a b := by
    rw [inv_le_iff_one_le_mul₀' hi, mul_div_assoc', le_div_iff₀ hh]
    linarith [hγ.2.2 i]
  have hsq : ((b i - a i)⁻¹) ^ 2 ≤ (γ / boxMeshSize a b) ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr hi]) hinv
  simp only [ContinuousLinearEquiv.coe_coe, boxLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs,
    mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Jacobian determinant `LinearMap.det (boxLinearEquiv hab) = ∏ i, (b i - a i)`. -/
theorem det_boxLinearEquiv {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    LinearMap.det ((boxLinearEquiv hab :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap) =
      ∏ i : Fin n, (b i - a i) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix e.toBasis]
  have hmat : LinearMap.toMatrix e.toBasis e.toBasis
      ((boxLinearEquiv hab : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap) =
      Matrix.diagonal (fun i ↦ b i - a i) := by
    ext i j; simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e]
  rw [hmat, Matrix.det_diagonal]

private def boxLinearCLM (a b : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (b i - a i) * x i)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i; change (b i - a i) * (c * x i) = c * ((b i - a i) * x i); ring }

/-- Reference-to-physical continuous affine map `x ↦ a + diag(b - a) x` from `(0, 1)^n` onto
  `openBox a b`. -/
def boxAffineMap (a b : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (boxLinearCLM a b).toContinuousAffineMap +ᵥ
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 a)

@[simp, grind =]
theorem boxAffineMap_apply (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxAffineMap a b x i = a i + (b i - a i) * x i := by
  change (b i - a i) * x i + a i = a i + (b i - a i) * x i; ring

theorem boxAffineMap_eq_boxLinearEquiv_add {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (x : EuclideanSpace ℝ (Fin n)) :
    boxAffineMap a b x = boxLinearEquiv hab x + WithLp.toLp 2 a := by
  ext i; simp [add_comm]

theorem preimage_boxAffineMap_openBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    (boxAffineMap a b) ⁻¹' (openBox a b : Set (EuclideanSpace ℝ (Fin n))) =
      (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  simp only [mem_preimage, SetLike.mem_coe, mem_openBox_iff, boxAffineMap_apply, Pi.zero_apply,
    Pi.one_apply]
  refine forall_congr' fun i ↦ ?_
  have hi : 0 < b i - a i := sub_pos.mpr (hab i)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

theorem mapsTo_boxAffineMap {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    MapsTo (boxAffineMap a b)
      (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)))
      (openBox a b : Set (EuclideanSpace ℝ (Fin n))) := fun _ hx ↦ by
  rw [← preimage_boxAffineMap_openBox hab] at hx; exact hx

/-- Physical-to-reference inverse continuous affine map `y ↦ diag(b - a)⁻¹ (y - a)`. -/
def boxAffineMapInv {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((boxLinearEquiv hab).symm :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousAffineMap +ᵥ
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n))
      (-((boxLinearEquiv hab).symm (WithLp.toLp 2 a)))

@[simp, grind =]
theorem boxAffineMapInv_apply {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxAffineMapInv hab y i = (b i - a i)⁻¹ * (y i - a i) := by
  change (b i - a i)⁻¹ * y i + -((b i - a i)⁻¹ * a i) = (b i - a i)⁻¹ * (y i - a i); ring

@[simp, grind =]
theorem boxAffineMapInv_comp_boxAffineMap {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (x : EuclideanSpace ℝ (Fin n)) : boxAffineMapInv hab (boxAffineMap a b x) = x := by
  ext i; simp [(sub_pos.mpr (hab i)).ne']

@[simp, grind =]
theorem boxAffineMap_comp_boxAffineMapInv {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (y : EuclideanSpace ℝ (Fin n)) : boxAffineMap a b (boxAffineMapInv hab y) = y := by
  ext i
  have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
  simp only [boxAffineMap_apply, boxAffineMapInv_apply]; field_simp [hne]; ring

end OpenBox

section SobolevSeminorm

variable {n : ℕ}

private def lowerOrderStepL (U : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    (d : ℕ) → TauCeti.Wkp volume U 2 (k + d) →L[ℝ] TauCeti.Wkp volume U 2 k
  | 0 => ContinuousLinearMap.id ℝ _
  | d + 1 => (lowerOrderStepL U k d).comp (TauCeti.Wkp.lowerOrderL (k + d))

private def wkpCastL (U : Opens (EuclideanSpace ℝ (Fin n))) {m m' : ℕ} (h : m = m') :
    TauCeti.Wkp volume U 2 m →L[ℝ] TauCeti.Wkp volume U 2 m' :=
  h ▸ ContinuousLinearMap.id ℝ _

private theorem value_wkpCastL (U : Opens (EuclideanSpace ℝ (Fin n))) {m m' : ℕ} (h : m = m')
    (u : TauCeti.Wkp volume U 2 m) :
    TauCeti.Wkp.value m' (wkpCastL U h u) = TauCeti.Wkp.value m u := by subst h; rfl

private theorem value_lowerOrderStepL (U : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ∀ (d : ℕ) (u : TauCeti.Wkp volume U 2 (k + d)),
      TauCeti.Wkp.value k (lowerOrderStepL U k d u) = TauCeti.Wkp.value (k + d) u
  | 0, _ => rfl
  | d + 1, u => by
    rw [lowerOrderStepL, ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply,
      value_lowerOrderStepL U k d]
    exact (TauCeti.Wkp.value_succ (k + d) u).symm

/-- Iterated continuous linear Sobolev order restriction `W^{m, 2}(U) →L[ℝ] W^{k, 2}(U)` for `k
  ≤ m`. -/
def lowerOrderNL (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m) :
    TauCeti.Wkp volume U 2 m →L[ℝ] TauCeti.Wkp volume U 2 k :=
  (lowerOrderStepL U k (m - k)).comp (wkpCastL U (Nat.add_sub_of_le hkm).symm)

/-- Iterated Sobolev order restriction `W^{m, 2}(U) → W^{k, 2}(U)` for `k ≤ m`. -/
def lowerOrderN (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 m) : TauCeti.Wkp volume U 2 k :=
  lowerOrderNL U hkm u

theorem lowerOrderN_def (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 m) : lowerOrderN U hkm u = lowerOrderNL U hkm u := by rfl

@[simp, grind =]
theorem value_lowerOrderN (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 m) :
    TauCeti.Wkp.value k (lowerOrderN U hkm u) = TauCeti.Wkp.value m u := by
  rw [lowerOrderN_def, lowerOrderNL, ContinuousLinearMap.comp_apply, value_lowerOrderStepL,
    value_wkpCastL]

@[simp, grind =]
theorem lowerOrderN_self (U : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 m) : lowerOrderN U le_rfl u = u :=
  TauCeti.Wkp.ext m (value_lowerOrderN U le_rfl u)

theorem lowerOrderN_succ (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    lowerOrderN U (Nat.le_succ_of_le hkm) u =
      lowerOrderN U hkm (TauCeti.Wkp.lowerOrder m u) :=
  TauCeti.Wkp.ext k (by rw [value_lowerOrderN, value_lowerOrderN, TauCeti.Wkp.value_succ])

@[simp, grind =]
theorem lowerOrderN_add (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u v : TauCeti.Wkp volume U 2 m) :
    lowerOrderN U hkm (u + v) = lowerOrderN U hkm u + lowerOrderN U hkm v :=
  map_add (lowerOrderNL U hkm) u v

@[simp, grind =]
theorem lowerOrderN_sub (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (u v : TauCeti.Wkp volume U 2 m) :
    lowerOrderN U hkm (u - v) = lowerOrderN U hkm u - lowerOrderN U hkm v :=
  map_sub (lowerOrderNL U hkm) u v

@[simp, grind =]
theorem lowerOrderN_smul (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m)
    (c : ℝ) (u : TauCeti.Wkp volume U 2 m) :
    lowerOrderN U hkm (c • u) = c • lowerOrderN U hkm u :=
  map_smul (lowerOrderNL U hkm) c u

@[simp, grind =]
theorem lowerOrderN_zero (U : Opens (EuclideanSpace ℝ (Fin n))) {k m : ℕ} (hkm : k ≤ m) :
    lowerOrderN U hkm (0 : TauCeti.Wkp volume U 2 m) = 0 :=
  map_zero (lowerOrderNL U hkm)

theorem lowerOrderN_restrictL {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp volume U₂ 2 m) :
    lowerOrderN U₁ hkm (TauCeti.Wkp.restrictL hU m u) =
      TauCeti.Wkp.restrictL hU k (lowerOrderN U₂ hkm u) :=
  TauCeti.Wkp.ext k (by
    rw [value_lowerOrderN, TauCeti.Wkp.value_restrictL, TauCeti.Wkp.value_restrictL,
      value_lowerOrderN])

/-- Order-`k` `L^2` Sobolev seminorm `|u|_{H^k(U)}` on `W^{m, 2}(U)` (`0` when `m < k`). -/
def sobolevSeminorm (U : Opens (EuclideanSpace ℝ (Fin n))) :
    (k m : ℕ) → k ≤ m → TauCeti.Wkp volume U 2 m → ℝ
  | 0, m, _, u => ‖TauCeti.Wkp.value m u‖
  | j + 1, _, hkm, u => ‖TauCeti.Wkp.iteratedGradient j (lowerOrderN U hkm u)‖

@[simp, grind =]
theorem sobolevSeminorm_zero_order (U : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (h : 0 ≤ m) (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U 0 m h u = ‖TauCeti.Wkp.value m u‖ := by rfl

@[simp, grind =]
theorem sobolevSeminorm_succ_order (U : Opens (EuclideanSpace ℝ (Fin n))) (j m : ℕ)
    (h : j + 1 ≤ m) (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U (j + 1) m h u =
      ‖TauCeti.Wkp.iteratedGradient j (lowerOrderN U h u)‖ := by rfl

theorem sobolevSeminorm_nonneg (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ)
    (hkm : k ≤ m) (u : TauCeti.Wkp volume U 2 m) : 0 ≤ sobolevSeminorm U k m hkm u := by
  cases k <;> exact norm_nonneg _

@[simp, grind =]
theorem sobolevSeminorm_zero (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m) :
    sobolevSeminorm U k m hkm (0 : TauCeti.Wkp volume U 2 m) = 0 := by
  cases k with
  | zero => simp [sobolevSeminorm, ← TauCeti.Wkp.valueL_apply]
  | succ j => simp [sobolevSeminorm, ← TauCeti.Wkp.iteratedGradientL_apply]

theorem sobolevSeminorm_smul (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m)
    (c : ℝ) (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k m hkm (c • u) = |c| * sobolevSeminorm U k m hkm u := by
  cases k with
  | zero => simp [sobolevSeminorm, norm_smul]
  | succ j =>
    simp only [sobolevSeminorm_succ_order, lowerOrderN_smul, ← TauCeti.Wkp.iteratedGradientL_apply,
      map_smul, norm_smul, Real.norm_eq_abs]

theorem sobolevSeminorm_add_le (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m)
    (u v : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k m hkm (u + v) ≤
      sobolevSeminorm U k m hkm u + sobolevSeminorm U k m hkm v := by
  cases k with
  | zero => simp only [sobolevSeminorm_zero_order, TauCeti.Wkp.value_add]; exact norm_add_le _ _
  | succ j =>
    simp only [sobolevSeminorm_succ_order, lowerOrderN_add, ← TauCeti.Wkp.iteratedGradientL_apply,
      map_add]
    exact norm_add_le _ _

@[simp, grind =]
theorem sobolevSeminorm_neg (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k m hkm (-u) = sobolevSeminorm U k m hkm u := by
  simpa using sobolevSeminorm_smul U k m hkm (-1) u

theorem sobolevSeminorm_sub_comm (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m)
    (u v : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k m hkm (u - v) = sobolevSeminorm U k m hkm (v - u) := by
  rw [← neg_sub u v, sobolevSeminorm_neg]

theorem continuous_sobolevSeminorm (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ)
    (hkm : k ≤ m) : Continuous (sobolevSeminorm U k m hkm) := by
  cases k with
  | zero =>
    have h : sobolevSeminorm U 0 m hkm = fun z ↦ ‖TauCeti.Wkp.valueL m z‖ := by
      ext z; simp [sobolevSeminorm_zero_order, TauCeti.Wkp.valueL_apply]
    rw [h]; exact (TauCeti.Wkp.valueL m).continuous.norm
  | succ j =>
    have h : sobolevSeminorm U (j + 1) m hkm =
        fun z ↦ ‖TauCeti.Wkp.iteratedGradientL j (lowerOrderNL U hkm z)‖ := by
      ext z
      rw [sobolevSeminorm_succ_order, lowerOrderN_def, TauCeti.Wkp.iteratedGradientL_apply]
    rw [h]; exact ((TauCeti.Wkp.iteratedGradientL j).comp (lowerOrderNL U hkm)).continuous.norm

theorem sobolevSeminorm_le_norm (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ) (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 m) : sobolevSeminorm U k m hkm u ≤ ‖u‖ := by
  have hlow : ∀ {r s : ℕ} (hrs : r ≤ s) (w : TauCeti.Wkp volume U 2 s),
      ‖lowerOrderN U hrs w‖ ≤ ‖w‖ := by
    intro r s hrs w
    induction s with
    | zero => obtain rfl := Nat.le_zero.mp hrs; simp
    | succ s ih =>
      rcases eq_or_lt_of_le hrs with rfl | hlt
      · simp
      · rw [lowerOrderN_succ U (Nat.le_of_lt_succ hlt) w]
        exact (ih (Nat.le_of_lt_succ hlt) _).trans (TauCeti.Wkp.norm_lowerOrder_le s w)
  cases k with
  | zero => exact TauCeti.Wkp.norm_value_le m u
  | succ j => exact (TauCeti.Wkp.norm_iteratedGradient_le j _).trans (hlow hkm u)

/-- Pythagorean decomposition `‖u‖_{W^{m,2}(U)}^2 = ∑ k ∈ range (m + 1), |u|_{H^k(U)}^2`. -/
theorem norm_sq_eq_sum_sobolevSeminorm_sq (U : Opens (EuclideanSpace ℝ (Fin n))) :
    ∀ (m : ℕ) (u : TauCeti.Wkp volume U 2 m),
      ‖u‖ ^ 2 = ∑ k : Fin (m + 1), (sobolevSeminorm U k.val m (Nat.le_of_lt_succ k.isLt) u) ^ 2
  | 0, u => by simp [sobolevSeminorm]
  | m + 1, u => by
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m u,
      norm_sq_eq_sum_sobolevSeminorm_sq U m (TauCeti.Wkp.lowerOrder m u),
      Fin.sum_univ_castSucc (n := m + 1)]
    have hlast : sobolevSeminorm U (Fin.last (m + 1)).val (m + 1)
        (Nat.le_of_lt_succ (Fin.last (m + 1)).isLt) u = ‖TauCeti.Wkp.iteratedGradient m u‖ := by
      simp [sobolevSeminorm_succ_order]
    rw [hlast]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => simp [sobolevSeminorm_zero_order, TauCeti.Wkp.value_succ]
    | succ j =>
      simp only [Fin.val_castSucc, sobolevSeminorm_succ_order]
      rw [lowerOrderN_succ U (by omega : j + 1 ≤ m) u]

/-- Domain monotonicity `|u|_{U₁}|_{H^k(U₁)} ≤ |u|_{H^k(U₂)}` for open subsets `U₁ ≤ U₂`. -/
theorem sobolevSeminorm_restrictL_le {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    (k m : ℕ) (hkm : k ≤ m) (u : TauCeti.Wkp volume U₂ 2 m) :
    sobolevSeminorm U₁ k m hkm (TauCeti.Wkp.restrictL hU m u) ≤ sobolevSeminorm U₂ k m hkm u := by
  have hmeas : volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (U₂ : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU)
  cases k with
  | zero =>
    simp only [sobolevSeminorm_zero_order, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (TauCeti.Wkp.value_restrictL_ae hU m u)]
    exact eLpNorm_mono_measure _ hmeas
  | succ j =>
    simp only [sobolevSeminorm_succ_order, lowerOrderN_restrictL hU hkm u, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (TauCeti.Wkp.iteratedGradient_restrictL_ae hU j _)]
    exact eLpNorm_mono_measure _ hmeas

/-- Identification of `sobolevSeminorm U k m u` with the classical `L^2` norm of `iteratedFDeriv
  ℝ k f` for smooth representatives. -/
theorem sobolevSeminorm_of_contDiffOn (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ)
    (hkm : k ≤ m) (u : TauCeti.Wkp volume U 2 m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f U)
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] f) :
    sobolevSeminorm U k m hkm u =
      lpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
  cases k with
  | zero =>
    simp only [sobolevSeminorm_zero_order, Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      ((ContinuousOn.continuousOn_iteratedFDeriv hf U.isOpen (by simp)).aestronglyMeasurable
        U.isOpen.measurableSet) ?_
    filter_upwards [hu] with x hx; rw [hx, norm_iteratedFDeriv_zero]
  | succ j =>
    simp only [sobolevSeminorm_succ_order]
    exact TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn j (lowerOrderN U hkm u)
      (hf.of_le (by exact_mod_cast hkm)) (by simpa only [value_lowerOrderN] using hu)

theorem sobolevSeminorm_lowerOrderN (U : Opens (EuclideanSpace ℝ (Fin n))) (k m : ℕ)
    (hkm : k ≤ m) (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k k le_rfl (lowerOrderN U hkm u) = sobolevSeminorm U k m hkm u := by
  cases k with
  | zero => rw [sobolevSeminorm_zero_order, sobolevSeminorm_zero_order, value_lowerOrderN]
  | succ j => simp [sobolevSeminorm_succ_order]

private theorem eLpNorm_iteratedFDeriv_comp_affine_le
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (hm : AEStronglyMeasurable (iteratedFDeriv ℝ k (fun x ↦ f (e x + c)))
      (volume.restrict ((fun x ↦ e x + c) ⁻¹' s))) :
    eLpNorm (iteratedFDeriv ℝ k (fun x ↦ f (e x + c))) 2
        (volume.restrict ((fun x ↦ e x + c) ⁻¹' s)) ≤
      ENNReal.ofReal (‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ k) *
        (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
          eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s)) := by
  have hfun : (fun x ↦ f (e x + c)) = (fun y ↦ f (y + c)) ∘ e := rfl
  have hpre : (fun x ↦ e x + c) ⁻¹' s = e ⁻¹' ((fun y ↦ y + c) ⁻¹' s) := rfl
  have hstep := e.eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le volume
    (fun y ↦ f (y + c)) (s := (fun y ↦ y + c) ⁻¹' s) k 2 (hfun ▸ hpre ▸ hm)
  have hshift : eLpNorm (iteratedFDeriv ℝ k (fun y ↦ f (y + c))) 2
      (volume.restrict ((fun y ↦ y + c) ⁻¹' s)) =
      eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s) := by
    have hEq : iteratedFDeriv ℝ k (fun y ↦ f (y + c)) =
        (iteratedFDeriv ℝ k f) ∘ (fun y ↦ y + c) := by
      ext y m; simp [iteratedFDeriv_comp_add_right]
    rw [hEq]
    exact (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) (iteratedFDeriv ℝ k f) 2 s
  simpa only [hfun, hpre, hshift] using hstep

private theorem det_inv_rpow_half_eq (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal).toReal =
      |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ) / 2) := by
  have htwo : ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 := by simp
  rw [htwo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Quasi-measure-preserving property of invertible affine maps restricted to open sets with
  respect to Lebesgue measure. -/
theorem qmp_affine_restrict {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x ↦ e x + c) ⁻¹' (V : Set (EuclideanSpace ℝ (Fin n)))) :
    QuasiMeasurePreserving (fun x ↦ e x + c)
      (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) := by
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) ≠ 0 := (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hmaps : MapsTo (fun x ↦ e x + c) (U : Set _) (V : Set _) := fun x hx ↦ by
    rw [hUV] at hx; exact hx
  exact ((measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    (Measure.ContinuousLinearMap.quasiMeasurePreserving volume
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) hdet)).restrict hmaps

private theorem exists_pullback_affine_forward {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x ↦ e x + c) ⁻¹' (V : Set (EuclideanSpace ℝ (Fin n))))
    (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    ∃ w : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
        (fun x ↦ TauCeti.Wkp.value m u (e x + c)) ∧
      ∀ k (hkm : k ≤ m),
        sobolevSeminorm U k m hkm w ≤
          ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ k *
            |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ) / 2) *
            sobolevSeminorm V k m hkm u := by
  have hmaps : MapsTo (fun x ↦ e x + c) (U : Set _) (V : Set _) := fun x hx ↦ by
    rw [hUV] at hx; exact hx
  have hqmp := qmp_affine_restrict e c hUV
  have hfac_ne_top : ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  let D : ℝ := |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ) / 2)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (abs_nonneg _) _
  have hsmooth : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ m g V)
      (u' : TauCeti.Wkp volume V 2 m)
      (hu' : (TauCeti.Wkp.value m u' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict V] g),
      ∃ w' : TauCeti.Wkp volume U 2 m,
        (TauCeti.Wkp.value m w' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
          (fun x ↦ g (e x + c)) ∧
        ∀ i (him : i ≤ m), sobolevSeminorm U i m him w' ≤
          ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ i * D *
            sobolevSeminorm V i m him u' := by
    intro g hg u' hu'
    have hgcomp : ContDiffOn ℝ m (fun x ↦ g (e x + c)) U :=
      hg.comp (e.contDiff.add contDiff_const).contDiffOn hmaps
    have hmem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (fun x ↦ g (e x + c))) 2
        (volume.restrict (U : Set _)) := by
      intro i hi
      have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
          (volume.restrict (U : Set _)) :=
        (ContinuousOn.continuousOn_iteratedFDeriv hgcomp U.isOpen
          (by exact_mod_cast hi)).aestronglyMeasurable U.isOpen.measurableSet
      have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i hi
      have hle := eLpNorm_iteratedFDeriv_comp_affine_le e c g V i (hUV ▸ hmeas)
      rw [← hUV] at hle
      exact (inhmgELpNorm_eq_eLpNorm (by norm_num)).trans_lt
        (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hfac_ne_top.lt_top hmemV.eLpNorm_lt_top)))
    obtain ⟨w', hw'⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
      (mu := volume) (Omega := U) (p := 2) m hgcomp hmem
    refine ⟨w', hw', fun i him ↦ ?_⟩
    rw [sobolevSeminorm_of_contDiffOn U i m him w' hgcomp hw',
      sobolevSeminorm_of_contDiffOn V i m him u' hg hu']
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
        (volume.restrict (U : Set _)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hgcomp U.isOpen
        (by exact_mod_cast him)).aestronglyMeasurable U.isOpen.measurableSet
    have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i him
    have hle := eLpNorm_iteratedFDeriv_comp_affine_le e c g V i (hUV ▸ hmeas)
    rw [← hUV] at hle
    have hrhs_ne_top : ENNReal.ofReal (‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n))‖ ^ i) *
        (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
          eLpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (V : Set _))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hfac_ne_top hmemV.eLpNorm_ne_top)
    have htr := ENNReal.toReal_mono hrhs_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) i), det_inv_rpow_half_eq e] at htr
    simpa only [lpNorm, mul_assoc, D] using htr
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := V) (p := 2) (by norm_num) m u
  choose w hw hwnorm using fun j ↦ hsmooth ((hf j).of_le (by simp)) (v j) (hvf j)
  let K : ℝ := ∑ i : Fin (m + 1),
    (‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ i.val * D) ^ 2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ∀ j l, ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := by
    intro j l
    have hfg : ContDiffOn ℝ m (fun x ↦ f j x - f l x) V := ((hf j).sub (hf l)).of_le (by simp)
    have hval_sub : (TauCeti.Wkp.value m (v j - v l) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict V] (fun x ↦ f j x - f l x) := by
      have hs : TauCeti.Wkp.value m (v j - v l) =
          TauCeti.Wkp.value m (v j) - TauCeti.Wkp.value m (v l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (v j) (v l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (v j)) (TauCeti.Wkp.value m (v l)),
        hvf j, hvf l] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    obtain ⟨wsub, hwsub, hsub_bound⟩ := hsmooth hfg (v j - v l) hval_sub
    have hw_eq : w j - w l = wsub := by
      apply TauCeti.Wkp.ext m; apply Lp.ext
      have hs : TauCeti.Wkp.value m (w j - w l) =
          TauCeti.Wkp.value m (w j) - TauCeti.Wkp.value m (w l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (w j) (w l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (w j)) (TauCeti.Wkp.value m (w l)),
        hw j, hw l, hwsub] with x hx h1 h2 h3
      rw [hx, Pi.sub_apply, h1, h2, h3]
    rw [hw_eq]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [norm_sq_eq_sum_sobolevSeminorm_sq U m wsub, mul_pow, Real.sq_sqrt hK0, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hsub_bound i.val (Nat.le_of_lt_succ i.isLt)).trans
      (mul_le_mul_of_nonneg_left (sobolevSeminorm_le_norm V i.val m (Nat.le_of_lt_succ i.isLt) _)
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) hD_nn))
    simpa [mul_pow] using pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hi 2
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hvlim.cauchySeq (ε / (√K + 1)) (by positivity)
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    have hvl := hN j hj l hl; rw [dist_eq_norm] at hvl ⊢
    calc ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := hdiff j l
      _ ≤ (√K + 1) * ‖v j - v l‖ := by gcongr; linarith
      _ < (√K + 1) * (ε / (√K + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨w0, hw0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hval_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (w j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m w0)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := 2) m).continuous.tendsto w0).comp hw0
  have hv_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (v j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m u)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := V) (p := 2) m).continuous.tendsto u).comp hvlim
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hval_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hval_ae : (TauCeti.Wkp.value m w0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      (fun x ↦ TauCeti.Wkp.value m u (e x + c)) := by
    filter_upwards [h2, hqmp.ae h1, ae_all_iff.mpr hw,
      ae_all_iff.mpr fun j ↦ hqmp.ae (hvf j)] with x hx2 hx1 hwx hfx
    exact tendsto_nhds_unique (hx2.congr fun j ↦ hwx (ns (ms j)))
      ((hx1.comp hms.tendsto_atTop).congr fun j ↦ hfx (ns (ms j)))
  refine ⟨w0, hval_ae, fun k hkm ↦ ?_⟩
  have htL := ((continuous_sobolevSeminorm U k m hkm).tendsto w0).comp hw0
  have htR : Filter.Tendsto
      (fun j ↦ ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ k * D *
        sobolevSeminorm V k m hkm (v j)) Filter.atTop
      (nhds (‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ k * D *
        sobolevSeminorm V k m hkm u)) :=
    tendsto_const_nhds.mul (((continuous_sobolevSeminorm V k m hkm).tendsto u).comp hvlim)
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall fun j ↦ hwnorm j k hkm)

/-- Two-sided affine Sobolev seminorm scaling between `openBox a b` and the reference cube `(0,
  1)^n`. -/
theorem exists_pullback_openBox (hn : 0 < n) {a b : Fin n → ℝ} {γ : ℝ}
    (hγ : HasBoundedAspectRatio a b γ) (m : ℕ)
    (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    ∃ w : TauCeti.Wkp volume (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) 2 m,
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ) : Set _)]
        (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) k m hkm w ≤
          (boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (openBox a b) k m hkm u) ∧
      (∀ k (hkm : k ≤ m),
        sobolevSeminorm (openBox a b) k m hkm u ≤
          (γ / boxMeshSize a b) ^ k * (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) *
            sobolevSeminorm (openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)) k m hkm w) := by
  have hab : ∀ i, a i < b i := (hasBoundedAspectRatio_iff.mp hγ).2.1
  let e := boxLinearEquiv hab
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let Q := openBox a b
  have hfun : ∀ x, e x + c = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hUV : (Q₀ : Set _) = (fun x ↦ e x + c) ⁻¹' (Q : Set _) := by
    have hEq : (fun x ↦ e x + c) = boxAffineMap a b := funext hfun
    rw [hEq, preimage_boxAffineMap_openBox hab]
  obtain ⟨w, hw_ae, hfwd⟩ := exists_pullback_affine_forward e c hUV m u
  have hVU : (Q : Set _) = (fun y ↦ e.symm y + (-e.symm c)) ⁻¹' (Q₀ : Set _) := by
    ext y
    simp only [mem_preimage, hUV, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply,
      neg_add_cancel_right]
  obtain ⟨u', hu'_ae, hrev⟩ := exists_pullback_affine_forward e.symm (-e.symm c) hVU m w
  have hqmp_inv := qmp_affine_restrict e.symm (-e.symm c) hVU
  have hu'_eq : u' = u := by
    apply TauCeti.Wkp.ext m; apply Lp.ext
    filter_upwards [hu'_ae, hqmp_inv.ae hw_ae] with y h1 h2
    have hc : e (e.symm y + (-e.symm c)) + c = y := by simp [map_add, map_neg]
    rw [hc] at h2; exact h1.trans h2
  rw [hu'_eq] at hrev
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∏ i : Fin n, (b i - a i) := det_boxLinearEquiv hab
  have hJ : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hw_ae' : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Q₀]
      (fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) :=
    hw_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [← hfun x]; exact hx
  refine ⟨w, hw_ae', fun k hkm ↦ ?_, fun k hkm ↦ ?_⟩
  · refine (hfwd k hkm).trans ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_boxLinearEquiv_le hab) k
    have h2 : |(LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ) / 2) =
        (∏ i : Fin n, (b i - a i)) ^ (-(1 : ℝ) / 2) := by
      rw [hdet, abs_of_pos (inv_pos.mpr hJ), Real.inv_rpow hJ.le, ← Real.rpow_neg hJ.le, neg_div]
    rw [h2]; gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _
  · refine (hrev k hkm).trans ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_boxLinearEquiv_symm_le hn hγ) k
    have hdet_symm : LinearMap.det (e.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) = (∏ i : Fin n, (b i - a i))⁻¹ := by
      have hmul := LinearMap.det_comp (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (e.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      have hcomp : (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
          (e.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id, hdet] at hmul
      exact eq_inv_of_mul_eq_one_right hmul.symm
    have h2 : |(LinearMap.det (e.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)))⁻¹| ^ ((1 : ℝ) / 2) =
        (∏ i : Fin n, (b i - a i)) ^ ((1 : ℝ) / 2) := by
      rw [hdet_symm, inv_inv, abs_of_pos hJ]
    rw [h2]; gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _

end SobolevSeminorm

end FiniteElement

end
