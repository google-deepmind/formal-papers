module

public import PaperLib.LinearAlgebra.SesquilinearForm.OrthomodularSpace
public import PaperLib.Algebra.Star.Structure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Classical Hilbert Spaces over `ℝ`, `ℂ`, and `ℍ[ℝ]` as Orthomodular Spaces

For each associative real division `*`-algebra `k : StarAlgebra.RealDivKind` (`ℝ`, `ℂ`, `ℍ[ℝ]`)
and index type `ι : Type*`, the square-summable sequence space `lp (fun _ : ι ↦ k.Carrier) 2`
carries the canonical `k.Carrier`-valued Hermitian form
`OrthomodularSpace.hilbertForm k ι x y = ∑' i, star (x i) * y i`.

Develops summability, `hilbertForm_self`, Cauchy–Schwarz (`norm_hilbertForm_le`), the real inner
product bridge (`inner_one_hilbertForm_eq_inner`), topological closedness equivalence
(`isClosedSubmodule_hilbertForm_iff_isClosed`), orthomodularity (`hilbertForm_isOrthomodular`),
Householder reflection transitivity (`householderLinearEquiv`,
`isTransitive_projective_hilbertForm`), and standard basis helpers (`single_one_ne_zero`,
`hilbertForm_single_one_pairwise`).

## References

* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrthomodularSpace

open MulOpposite Order Order.Orthoset StarAlgebra Submodule TauCeti
open PaperLib.StarAlgebra (IsAdjointInnerProduct)
open scoped ENNReal InnerProductSpace Order.Orthoset Quaternion lp

section CarrierInstances

/-- Canonical `CompleteSpace` instance on `k.Carrier` (`ℝ`, `ℂ`, or `ℍ[ℝ]`). -/
scoped instance instCompleteSpaceCarrier (k : RealDivKind) :
    CompleteSpace k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `NormedStarGroup` instance on `k.Carrier` (`ℝ`, `ℂ`, or `ℍ[ℝ]`). -/
scoped instance instNormedStarGroupCarrier (k : RealDivKind) :
    NormedStarGroup k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `ContinuousStar` instance on `k.Carrier` (`ℝ`, `ℂ`, or `ℍ[ℝ]`). -/
scoped instance instContinuousStarCarrier (k : RealDivKind) :
    ContinuousStar k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `IsScalarTower ℝ k.Carrierᵐᵒᵖ k.Carrier` compatibility instance. -/
scoped instance instIsScalarTowerRealOppositeCarrier (k : RealDivKind) :
    IsScalarTower ℝ k.Carrierᵐᵒᵖ k.Carrier where
  smul_assoc r a x := mul_smul_comm r x a.unop

open scoped OrthomodularSpace

private lemma star_mul_self_carrier (k : RealDivKind) (a : k.Carrier) :
    star a * a = (‖a‖ ^ 2 : ℝ) • (1 : k.Carrier) := by
  cases k with
  | real => rw [star_trivial, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_one, sq]
  | complex =>
    rw [Complex.real_smul, mul_one]; change starRingEnd ℂ a * a = ↑(‖a‖ ^ 2)
    rw [Complex.conj_mul', Complex.ofReal_pow]
  | quaternion =>
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]; ext <;> simp [sq]

private lemma real_smul_one_eq_zero_iff (k : RealDivKind) {r : ℝ} :
    r • (1 : k.Carrier) = 0 ↔ r = 0 :=
  ⟨fun h ↦ by have hn := congrArg norm h; simpa using hn, fun h ↦ by rw [h, zero_smul]⟩

/-! ### Classical `ℓ²` Hermitian Form, Closedness, and Orthomodularity -/

section HilbertFormDef

/-- Summability of coordinatewise products `star (x i) * y i` in `ℓ²(ι, k.Carrier)`. -/
theorem summable_hilbertForm {k : RealDivKind} {ι : Type*}
    (x y : lp (fun _ : ι ↦ k.Carrier) 2) : Summable fun i : ι ↦ star (x i) * y i :=
  .of_norm_bounded (lp.summable_mul
    (by rw [(by simp : (2 : ℝ≥0∞).toReal = 2), Real.holderConjugate_iff]; norm_num) x y)
    fun _ ↦ by rw [norm_mul, norm_star]

/-- The classical `k.Carrier`-valued Hermitian form on `lp (fun _ : ι ↦ k.Carrier) 2`,
given by `hilbertForm k ι x y = ∑' i, star (x i) * y i`. -/
noncomputable def hilbertForm (k : RealDivKind) (ι : Type*) :
    StarHermitianForm k.Carrier (lp (fun _ : ι ↦ k.Carrier) 2) where
  toFun x y := ∑' i : ι, star (x i) * y i
  map_add_right' u v₁ v₂ := by
    rw [show (fun i : ι ↦ star (u i) * (v₁ + v₂) i) =
      fun i : ι ↦ star (u i) * v₁ i + star (u i) * v₂ i from by
      ext i; simp only [FunLike.coe_add, Pi.add_apply, mul_add]]
    exact (summable_hilbertForm u v₁).tsum_add (summable_hilbertForm u v₂)
  map_op_smul_right' u v a := by
    rw [show (fun i : ι ↦ star (u i) * (op a • v) i) = fun i : ι ↦ (star (u i) * v i) * a from
      by ext i; change star (u i) * (v i * a) = star (u i) * v i * a; rw [mul_assoc]]
    exact ((summable_hilbertForm u v).hasSum.mul_right a).tsum_eq
  star_apply' u v := by
    rw [← (summable_hilbertForm u v).hasSum.star.tsum_eq]; congr 1; ext; rw [star_mul, star_star]

/-- Unfolding evaluation of `hilbertForm k ι`. -/
theorem hilbertForm_apply (k : RealDivKind) (ι : Type*)
    (x y : lp (fun _ : ι ↦ k.Carrier) 2) : hilbertForm k ι x y = ∑' i : ι, star (x i) * y i := rfl

@[simp] theorem hilbertForm_single_left {k : RealDivKind} {ι : Type*} [DecidableEq ι]
    (i : ι) (a : k.Carrier) (y : lp (fun _ : ι ↦ k.Carrier) 2) :
    hilbertForm k ι (lp.single 2 i a) y = star a * y i := by
  rw [hilbertForm_apply, tsum_eq_single i]; · simp
  · intro _ hji; simp [Pi.single_eq_of_ne hji]

@[simp] theorem hilbertForm_single_right {k : RealDivKind} {ι : Type*} [DecidableEq ι]
    (x : lp (fun _ : ι ↦ k.Carrier) 2) (i : ι) (a : k.Carrier) :
    hilbertForm k ι x (lp.single 2 i a) = star (x i) * a := by
  rw [← (hilbertForm k ι).star_apply, hilbertForm_single_left, star_mul, star_star]

/-- Diagonal formula: `hilbertForm k ι x x = (‖x‖ ^ 2 : ℝ) • 1`. -/
theorem hilbertForm_self (k : RealDivKind) (ι : Type*) (x : lp (fun _ : ι ↦ k.Carrier) 2) :
    hilbertForm k ι x x = (‖x‖ ^ 2 : ℝ) • (1 : k.Carrier) := by
  have hsum : HasSum (fun i : ι ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  let φ : ℝ →+ k.Carrier :=
    { toFun := fun r ↦ r • (1 : k.Carrier)
      map_zero' := zero_smul ℝ _
      map_add' := fun r s ↦ add_smul r s _ }
  rw [hilbertForm_apply, show (fun i : ι ↦ star (x i) * x i) =
    fun i : ι ↦ (‖x i‖ ^ 2 : ℝ) • (1 : k.Carrier) from by ext i; exact star_mul_self_carrier _ _]
  exact (hsum.map φ (continuous_id.smul continuous_const)).tsum_eq

/-- Cauchy–Schwarz inequality for `hilbertForm`: `‖hilbertForm k ι x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_hilbertForm_le (k : RealDivKind) (ι : Type*) (x y : lp (fun _ : ι ↦ k.Carrier) 2) :
    ‖hilbertForm k ι x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hcs := norm_tsum_le_tsum_norm (summable_hilbertForm x y).norm
  have hmul : (∑' i : ι, ‖star (x i) * y i‖) = ∑' i : ι, ‖x i‖ * ‖y i‖ := by
    congr 1; ext i; rw [norm_mul, norm_star]
  have hholder : ∑' i : ι, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
    refine lp.tsum_mul_le_mul_norm' ?_ x y
    rw [(by simp : (2 : ℝ≥0∞).toReal = 2), Real.holderConjugate_iff]; norm_num
  exact (hcs.trans_eq hmul).trans hholder

/-- Real inner product bridge: `⟪(1 : k.Carrier), hilbertForm k ι x y⟫_ℝ = ⟪x, y⟫_ℝ`. -/
theorem inner_one_hilbertForm_eq_inner (k : RealDivKind) (ι : Type*)
    (x y : lp (fun _ : ι ↦ k.Carrier) 2) : ⟪(1 : k.Carrier), hilbertForm k ι x y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let L : k.Carrier →L[ℝ] ℝ := innerSL ℝ (1 : k.Carrier)
  have hL := (summable_hilbertForm x y).hasSum.map L.toLinearMap L.continuous
  have hinner : ((L.toLinearMap : k.Carrier → ℝ) ∘ fun i : ι ↦ star (x i) * y i) =
      fun i : ι ↦ ⟪x i, y i⟫_ℝ := by
    ext i; simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, L, innerSL_apply_apply]
    exact (IsAdjointInnerProduct.inner_mul_left (x i) (1 : k.Carrier) (y i)).symm.trans
      (by rw [mul_one])
  rw [hinner] at hL; rw [lp.inner_eq_tsum x y]; exact hL.tsum_eq.symm

/-- Vanishing of `hilbertForm` in terms of the real Hilbert inner product `⟪·, ·⟫_ℝ`. -/
theorem hilbertForm_eq_zero_iff_forall_inner (k : RealDivKind) (ι : Type*)
    (x y : lp (fun _ : ι ↦ k.Carrier) 2) :
    hilbertForm k ι x y = 0 ↔ ∀ c : k.Carrier, ⟪x, op c • y⟫_ℝ = 0 := by
  refine ⟨fun h0 c ↦ by rw [← inner_one_hilbertForm_eq_inner, (hilbertForm k ι).op_smul_right,
    h0, zero_mul, inner_zero_right], fun hforall ↦ ?_⟩
  have hw : ⟪(1 : k.Carrier), hilbertForm k ι x y * star (hilbertForm k ι x y)⟫_ℝ = 0 := by
    rw [← (hilbertForm k ι).op_smul_right, inner_one_hilbertForm_eq_inner]; exact hforall _
  rwa [← IsAdjointInnerProduct.inner_mul_right, one_mul, inner_self_eq_zero] at hw

/-- `hilbertForm k ι` is anisotropic for every `k : RealDivKind` and `ι : Type*`. -/
theorem hilbertForm_isAnisotropic (k : RealDivKind) (ι : Type*) :
    IsAnisotropic (hilbertForm k ι) := fun x hx ↦ by
  rw [hilbertForm_self] at hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_smul_one_eq_zero_iff k).mp hx))

/-- Orthogonal complement in `hilbertForm k ι` coincides with real Hilbert orthogonal
complement `(M.restrictScalars ℝ)ᗮ`. -/
theorem mem_perpSubmodule_hilbertForm_iff (k : RealDivKind) (ι : Type*)
    (M : Submodule k.Carrierᵐᵒᵖ (lp (fun _ : ι ↦ k.Carrier) 2))
    {x : lp (fun _ : ι ↦ k.Carrier) 2} :
    x ∈ perpSubmodule (hilbertForm k ι) (M : Set (lp (fun _ : ι ↦ k.Carrier) 2)) ↔
      x ∈ (M.restrictScalars ℝ)ᗮ := by
  rw [mem_perpSubmodule_iff, Submodule.mem_orthogonal']
  exact ⟨fun hx y hy ↦ by rw [← inner_one_hilbertForm_eq_inner, hx y hy, inner_zero_right],
    fun hx y hy ↦ (hilbertForm_eq_zero_iff_forall_inner k ι x y).mpr
      fun c ↦ hx (op c • y) (M.smul_mem (op c) hy)⟩

/-- A right `k.Carrier`-submodule of `ℓ²(ι, k.Carrier)` is orthoclosed with respect to
`hilbertForm k ι` if and only if it is topologically closed. -/
theorem isClosedSubmodule_hilbertForm_iff_isClosed (k : RealDivKind) (ι : Type*)
    (M : Submodule k.Carrierᵐᵒᵖ (lp (fun _ : ι ↦ k.Carrier) 2)) :
    IsClosedSubmodule (hilbertForm k ι) M ↔ IsClosed (M : Set (lp (fun _ : ι ↦ k.Carrier) 2)) := by
  have hbidual : (perpSubmodule (hilbertForm k ι) (perpSubmodule (hilbertForm k ι)
      (M : Set (lp (fun _ : ι ↦ k.Carrier) 2)) : Set _) : Set (lp (fun _ : ι ↦ k.Carrier) 2)) =
      ((M.restrictScalars ℝ).topologicalClosure : Set (lp (fun _ : ι ↦ k.Carrier) 2)) := by
    ext x; simp only [SetLike.mem_coe, mem_perpSubmodule_iff]
    rw [← (M.restrictScalars ℝ).orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ (hilbertForm_eq_zero_iff_forall_inner k ι x y).mpr
      fun c ↦ real_inner_comm (y := x) (x := op c • y) ▸ hx (op c • y)
        ((mem_perpSubmodule_hilbertForm_iff k ι M).mp <|
          (perpSubmodule (hilbertForm k ι) (M : Set _)).smul_mem (op c)
            (show y ∈ perpSubmodule (hilbertForm k ι) (M : Set _) from hy))⟩
    rw [← mem_perpSubmodule_hilbertForm_iff k ι M, mem_perpSubmodule_iff] at hy
    rw [← inner_one_hilbertForm_eq_inner, hx y hy, inner_zero_right]
  refine ⟨fun hcl ↦ ?_, fun hclosed ↦ SetLike.coe_injective <| by
    have hcl' : IsClosed ((M.restrictScalars ℝ :
        Submodule ℝ (lp (fun _ : ι ↦ k.Carrier) 2)) : Set (lp (fun _ : ι ↦ k.Carrier) 2)) :=
      hclosed
    exact hbidual.trans (congrArg (fun N : Submodule ℝ (lp (fun _ : ι ↦ k.Carrier) 2) ↦
      (N : Set (lp (fun _ : ι ↦ k.Carrier) 2))) hcl'.submodule_topologicalClosure_eq)⟩
  · have hset : (M : Set (lp (fun _ : ι ↦ k.Carrier) 2)) =
        ((M.restrictScalars ℝ).topologicalClosure : Set _) := by
      rw [← hbidual, hcl]
    rw [hset]; exact (M.restrictScalars ℝ).isClosed_topologicalClosure

/-- **Hilbert spaces are orthomodular**: for every `k ∈ {ℝ, ℂ, ℍ[ℝ]}` and index set `ι`,
`hilbertForm k ι` is orthomodular. -/
theorem hilbertForm_isOrthomodular (k : RealDivKind) (ι : Type*) :
    IsOrthomodular (hilbertForm k ι) := by
  refine ⟨hilbertForm_isAnisotropic k ι, fun M hM ↦ ?_⟩
  have _ : CompleteSpace (M.restrictScalars ℝ) :=
    ((isClosedSubmodule_hilbertForm_iff_isClosed k ι M).mp hM).completeSpace_coe
  have _ := Submodule.HasOrthogonalProjection.ofCompleteSpace (M.restrictScalars ℝ)
  rw [eq_top_iff]; intro x _
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ (M.restrictScalars ℝ) ⊔ (M.restrictScalars ℝ)ᗮ by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  exact Submodule.add_mem _ (Submodule.mem_sup_left hm)
    (Submodule.mem_sup_right ((mem_perpSubmodule_hilbertForm_iff k ι M).mpr hw))

end HilbertFormDef

/-! ### Uniform Householder Reflection Transitivity and Orthogonal Basis Witnesses -/

section HouseholderTransitivity

/-- Householder reflection along a nonzero vector `v : lp (fun _ : ι ↦ k.Carrier) 2` as an
involutive right `k.Carrier`-linear equivalence preserving `hilbertForm k ι`. -/
noncomputable def householderLinearEquiv {k : RealDivKind} {ι : Type*}
    (v : lp (fun _ : ι ↦ k.Carrier) 2) (hv : v ≠ 0) :
    lp (fun _ : ι ↦ k.Carrier) 2 ≃ₗ[k.Carrierᵐᵒᵖ] lp (fun _ : ι ↦ k.Carrier) 2 :=
  let h := hilbertForm k ι; let r : ℝ := ‖v‖ ^ 2
  have hr0 : r ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let c : ℝ := 2 * r⁻¹
  have hrc : r * c = 2 := by
    dsimp only [c]; rw [← mul_assoc, mul_comm r 2, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
  let f : lp (fun _ : ι ↦ k.Carrier) 2 → lp (fun _ : ι ↦ k.Carrier) 2 :=
    fun z ↦ z - op (c • h v z) • v
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    dsimp only [f]
    have hval : c • h v (z - op (c • h v z) • v) = -(c • h v z) := by
      rw [h.sub_right, h.op_smul_right, hilbertForm_self, smul_mul_assoc, one_mul, smul_smul,
        hrc, show (2 : ℝ) • h v z = h v z + h v z from two_smul _ _, sub_add_eq_sub_sub,
        sub_self, zero_sub, smul_neg]
    rw [hval, op_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv
    map_add' := fun z₁ z₂ ↦ by dsimp only [f]; rw [h.add_right, smul_add, op_add, add_smul]; abel
    map_smul' := fun a z ↦ by
      dsimp only [f]
      rw [h.smul_right_op v z a, show op (c • (h v z * a.unop)) • v = a • (op (c • h v z) • v)
        from by rw [← smul_mul_assoc, op_mul, mul_smul, op_unop], smul_sub, RingHom.id_apply] }

@[simp] theorem householderLinearEquiv_apply {k : RealDivKind} {ι : Type*}
    (v : lp (fun _ : ι ↦ k.Carrier) 2) (hv : v ≠ 0) (z : lp (fun _ : ι ↦ k.Carrier) 2) :
    householderLinearEquiv v hv z =
      z - op ((2 * (‖v‖ ^ 2)⁻¹ : ℝ) • hilbertForm k ι v z) • v := rfl

/-- The Householder reflection preserves `hilbertForm k ι`. -/
theorem hilbertForm_householderLinearEquiv {k : RealDivKind} {ι : Type*}
    (v : lp (fun _ : ι ↦ k.Carrier) 2) (hv : v ≠ 0) (x y : lp (fun _ : ι ↦ k.Carrier) 2) :
    hilbertForm k ι (householderLinearEquiv v hv x) (householderLinearEquiv v hv y) =
      hilbertForm k ι x y := by
  have hrc : (2 * (‖v‖ ^ 2)⁻¹) * ‖v‖ ^ 2 = 2 := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), mul_one]
  let c : ℝ := 2 * (‖v‖ ^ 2)⁻¹; let h := hilbertForm k ι
  have h1 : h x (op (c • h v y) • v) = c • (h x v * h v y) := by
    rw [h.op_smul_right, mul_smul_comm]
  have h2 : h (op (c • h v x) • v) y = c • (h x v * h v y) := by
    rw [h.op_smul_left, star_smul, star_trivial, h.star_apply, smul_mul_assoc]
  have h3 : h (op (c • h v x) • v) (op (c • h v y) • v) = (2 * c) • (h x v * h v y) := by
    rw [h.op_smul_left, h.op_smul_right, hilbertForm_self, star_smul, star_trivial, h.star_apply,
      smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm (‖v‖ ^ 2 : ℝ), mul_smul_comm c,
      smul_smul, smul_smul, hrc]
  rw [householderLinearEquiv_apply, householderLinearEquiv_apply, h.sub_left, h.sub_right,
    h.sub_right, h1, h2, h3, two_mul, add_smul]; abel

/-- **Uniform Householder transitivity**: `Projective (hilbertForm k ι) ...` is a transitive
orthoset for every `k ∈ {ℝ, ℂ, ℍ[ℝ]}` and every index set `ι`. -/
theorem isTransitive_projective_hilbertForm (k : RealDivKind) (ι : Type*) :
    Orthoset.IsTransitive (Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)) := by
  classical
  let han := hilbertForm_isAnisotropic k ι; let h := hilbertForm k ι; intro p q
  induction p using Projective.ind with | H0 x hx =>
  induction q using Projective.ind with | H0 y hy =>
  let e : lp (fun _ : ι ↦ k.Carrier) 2 := (‖x‖⁻¹ : ℝ) • x
  let f : lp (fun _ : ι ↦ k.Carrier) 2 := (‖y‖⁻¹ : ℝ) • y
  have hnorm : ∀ {z : lp (fun _ : ι ↦ k.Carrier) 2}, z ≠ 0 → ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 :=
    fun {z} hz ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he_norm : ‖e‖ = 1 := hnorm hx; have hf_norm : ‖f‖ = 1 := hnorm hy
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm]; exact one_ne_zero)
  have hee : h e e = (1 : k.Carrier) := by rw [hilbertForm_self, he_norm, one_pow, one_smul]
  have hff : h f f = (1 : k.Carrier) := by rw [hilbertForm_self, hf_norm, one_pow, one_smul]
  let w : k.Carrier := h e f
  let u : k.Carrier := if w = 0 then -1 else -(‖w‖ : ℝ) • w⁻¹
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs with hw0; · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg w), norm_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let f' : lp (fun _ : ι ↦ k.Carrier) 2 := op u • f
  have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_ne <| by
    have hsm := congrArg (op u⁻¹ • ·) h0
    simpa only [f', smul_smul, ← op_mul, mul_inv_cancel₀ hu0, op_one, one_smul, smul_zero] using hsm
  have hf'f' : h f' f' = (1 : k.Carrier) := by
    dsimp only [f']; rw [h.op_smul_left, h.op_smul_right, hff, one_mul,
      star_mul_self_carrier, hu_norm, one_pow, one_smul]
  have hef' : h e f' = (-(‖w‖ : ℝ)) • (1 : k.Carrier) := by
    dsimp only [f', u]; rw [h.op_smul_right]; split_ifs with hw0
    · change w * (-1) = _; rw [hw0, zero_mul, norm_zero, neg_zero, zero_smul]
    · change w * (-(‖w‖ : ℝ) • w⁻¹) = _; rw [mul_smul_comm, mul_inv_cancel₀ hw0]
  have hf'e : h f' e = (-(‖w‖ : ℝ)) • (1 : k.Carrier) := by
    rw [← h.star_apply e f', hef', star_smul, star_trivial, star_one]
  let v : lp (fun _ : ι ↦ k.Carrier) 2 := e - f'
  have hv_self : h v v = (2 * (1 + ‖w‖) : ℝ) • (1 : k.Carrier) := by
    dsimp only [v]; rw [h.sub_left, h.sub_right, h.sub_right, hee, hf'f', hef', hf'e,
      neg_smul, two_mul, add_smul, add_smul, one_smul]; abel
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h0' : h v v = 0 := by rw [h0, h.zero_right]
    rw [hv_self, real_smul_one_eq_zero_iff] at h0'; linarith [norm_nonneg w]
  have hv_norm_sq : ‖v‖ ^ 2 = 2 * (1 + ‖w‖) := by
    have heq := (hilbertForm_self k ι v).symm.trans hv_self
    rwa [← sub_eq_zero, ← sub_smul, real_smul_one_eq_zero_iff, sub_eq_zero] at heq
  let T := householderLinearEquiv v hv_ne
  let τ : Projective h han ≃⊥ₒ Projective h han := Projective.congrOfSemilinearEquiv T
    (fun a b ↦ by rw [hilbertForm_householderLinearEquiv v hv_ne])
  have hTe : T e = f' := by
    have hve : h v e = (1 + ‖w‖ : ℝ) • (1 : k.Carrier) := by
      dsimp only [v]; rw [h.sub_left, hee, hf'e, neg_smul, sub_neg_eq_add, add_smul, one_smul]
    have hcoeff : (2 * (‖v‖ ^ 2)⁻¹ : ℝ) • h v e = (1 : k.Carrier) := by
      rw [hv_norm_sq, hve, smul_smul]; have hpos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
      rw [show 2 * (2 * (1 + ‖w‖))⁻¹ * (1 + ‖w‖) = 1 from by field_simp, one_smul]
    dsimp only [T]; rw [householderLinearEquiv_apply, hcoeff, op_one, one_smul]
    simp only [v, sub_sub_cancel]
  have hmk_smul : ∀ {z : lp (fun _ : ι ↦ k.Carrier) 2} (hz : z ≠ 0) (hz' : (‖z‖⁻¹ : ℝ) • z ≠ 0),
      Projective.mk h han ((‖z‖⁻¹ : ℝ) • z) hz' = Projective.mk h han z hz :=
    fun {z} hz hz' ↦ (Projective.mk_eq_mk_iff _ _).mpr ⟨(‖z‖⁻¹ : ℝ) • (1 : k.Carrier), by
      rw [MulOpposite.op_smul, op_one, smul_assoc, one_smul]⟩
  refine ⟨τ, ?_, fun z hzx hzy ↦ ?_⟩
  · rw [← hmk_smul hx he_ne, Projective.congrOfSemilinearEquiv_mk]
    exact ((Projective.mk_eq_mk_iff _ hf'_ne).mpr ⟨1, by rw [op_one, one_smul, hTe]⟩).trans
      (((Projective.mk_eq_mk_iff _ _).mpr ⟨u, rfl⟩).trans (hmk_smul hy hf_ne))
  · induction z using Projective.ind with | H0 a ha =>
    rw [Projective.perp_mk_iff] at hzx hzy
    have hscale : ∀ {z : lp (fun _ : ι ↦ k.Carrier) 2}, h a z = 0 → h ((‖z‖⁻¹ : ℝ) • z) a = 0 :=
      fun {z} haz ↦ by rw [show (‖z‖⁻¹ : ℝ) • z = op ((‖z‖⁻¹ : ℝ) • (1 : k.Carrier)) • z from by
        rw [MulOpposite.op_smul, op_one, smul_assoc, one_smul],
        h.op_smul_left, (apply_eq_zero_comm h).mp haz, mul_zero]
    have hva : h v a = 0 := by
      dsimp only [v, f']
      rw [h.sub_left, hscale hzx, h.op_smul_left, hscale hzy, mul_zero, sub_zero]
    have hTa : T a = a := by
      dsimp only [T]
      rw [householderLinearEquiv_apply, hva, smul_zero, op_zero, zero_smul, sub_zero]
    rw [Projective.congrOfSemilinearEquiv_mk]
    exact (Projective.mk_eq_mk_iff _ ha).mpr ⟨1, by rw [op_one, one_smul, hTa]⟩

/-- Standard orthogonal basis sequence `lp.single 2 i 1` in `ℓ²(ι, k.Carrier)` is nonzero. -/
theorem single_one_ne_zero (k : RealDivKind) {ι : Type*} [DecidableEq ι] (i : ι) :
    (lp.single 2 i (1 : k.Carrier) : lp (fun _ : ι ↦ k.Carrier) 2) ≠ 0 := fun h0 ↦ by
  have hi := congrFun (congrArg (fun z : lp (fun _ : ι ↦ k.Carrier) 2 ↦ (z : ι → k.Carrier)) h0) i
  simp at hi

/-- Standard orthogonal basis sequence `lp.single 2 i 1` has pairwise orthogonal terms and constant
self-pairing `1`. -/
theorem hilbertForm_single_one_pairwise (k : RealDivKind) {ι : Type*} [DecidableEq ι] :
    (Pairwise fun i j : ι ↦
      hilbertForm k ι (lp.single 2 i (1 : k.Carrier)) (lp.single 2 j (1 : k.Carrier)) = 0) ∧
    ∀ i : ι, hilbertForm k ι (lp.single 2 i (1 : k.Carrier)) (lp.single 2 i (1 : k.Carrier)) = 1 :=
  ⟨fun {i j} hij ↦ by dsimp only; rw [hilbertForm_single_left]; simp [lp.single_apply, hij],
   fun i ↦ by rw [hilbertForm_single_left]; simp [lp.single_apply]⟩

end HouseholderTransitivity
end CarrierInstances
end OrthomodularSpace
