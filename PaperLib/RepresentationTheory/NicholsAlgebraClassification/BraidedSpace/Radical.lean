module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Woronowicz Braided Nichols Radical and Two-Sided Ideal Structure

Coordinate-free Woronowicz Nichols radical `braidedNicholsRadical K V` on `TensorAlgebra K V`,
braided-shift invariance via the Yang–Baxter equation, left and right ideal absorption, and the
bundled two-sided ideal `braidedNicholsIdeal K V`.

## Main declarations

* `NicholsAlgebra.tensor_eq_sum_basis_evalDual`.
* `NicholsAlgebra.braidedNicholsRadical`, `NicholsAlgebra.mem_braidedNicholsRadical_iff`,
  `NicholsAlgebra.algebraMapInv_eq_zero_of_mem_braidedNicholsRadical`,
  `NicholsAlgebra.braidedSkewDeriv_mem_radical`, `NicholsAlgebra.leftDiff_mem_tensor_radical`,
  `NicholsAlgebra.mul_mem_braidedNicholsRadical_left`,
  `NicholsAlgebra.braidShift_mem_tensor_radical`,
  `NicholsAlgebra.mul_mem_braidedNicholsRadical_right`, `NicholsAlgebra.braidedNicholsIdeal`,
  `NicholsAlgebra.instIsTwoSidedBraidedNicholsIdeal`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

section WoronowiczRadical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Basis expansion of a tensor `ζ : V ⊗[K] M` via coordinate pairings `evalDual (b.coord i)`. -/
theorem tensor_eq_sum_basis_evalDual {ι M : Type*} [AddCommMonoid M] [Module K M]
    (b : Module.Basis ι K V) (ζ : V ⊗[K] M) :
    ∃ s : Finset ι, (∀ i ∉ s, evalDual (b.coord i) ζ = 0) ∧
      ζ = ∑ i ∈ s, b i ⊗ₜ[K] evalDual (b.coord i) ζ := by
  classical
  induction ζ using TensorProduct.inductionOn with
  | tmul v m =>
    refine ⟨(b.repr v).support, fun i hi ↦ by
      simp [evalDual_tmul, Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hi], ?_⟩
    conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [TensorProduct.smul_tmul, Module.Basis.coord_apply]
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, hζ₁⟩; rcases ih₂ with ⟨s₂, hs₂, hζ₂⟩
    refine ⟨s₁ ∪ s₂, fun i hi ↦ ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hi; rw [map_add, hs₁ i hi.1, hs₂ i hi.2, add_zero]
    · simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_subset Finset.subset_union_left
          (fun i _ hi ↦ by rw [hs₁ i hi, TensorProduct.tmul_zero]),
        ← Finset.sum_subset Finset.subset_union_right
          (fun i _ hi ↦ by rw [hs₂ i hi, TensorProduct.tmul_zero]), ← hζ₁, ← hζ₂]

private theorem mem_range_lTensor_subtype_iff {M : Type*} [AddCommGroup M] [Module K M]
    (R : Submodule K M) {ζ : V ⊗[K] M} :
    ζ ∈ LinearMap.range (R.subtype.lTensor V) ↔ ∀ φ : Module.Dual K V, evalDual φ ζ ∈ R := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨η, rfl⟩ φ
    induction η using TensorProduct.inductionOn with
    | tmul v x => simpa [evalDual_tmul] using R.smul_mem (φ v) x.property
    | add _ _ h₁ h₂ => simp only [map_add]; exact R.add_mem h₁ h₂
  · let b := Module.Basis.ofVectorSpace K V
    obtain ⟨s, _, hζ⟩ := tensor_eq_sum_basis_evalDual b ζ
    refine ⟨∑ i ∈ s, b i ⊗ₜ[K] ⟨evalDual (b.coord i) ζ, h (b.coord i)⟩, ?_⟩
    rw [map_sum]; exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans hζ.symm

private def evalDual₂ (φ ψ : Module.Dual K V) :
    V ⊗[K] (V ⊗[K] TensorAlgebra K V) →ₗ[K] TensorAlgebra K V :=
  evalDual ψ ∘ₗ (TensorProduct.lid K (V ⊗[K] TensorAlgebra K V)).toLinearMap ∘ₗ
    (φ.rTensor (V ⊗[K] TensorAlgebra K V))

variable [BraidedVectorSpace K V]

variable (K V) in
/-- The Woronowicz braided Nichols radical of `TensorAlgebra K V`: all elements annihilated by
`ε ∘ ∂_w` for every finite word `w : List (Module.Dual K V)`. -/
def braidedNicholsRadical : Submodule K (TensorAlgebra K V) where
  carrier := {u | ∀ w : List (Module.Dual K V),
    TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w u) = 0}
  zero_mem' _ := by rw [map_zero, map_zero]
  add_mem' hu hv w := by rw [map_add, map_add, hu w, hv w, add_zero]
  smul_mem' _ _ hu w := by rw [map_smul, map_smul, hu w, smul_zero]

theorem braidedNicholsRadical_def :
    (braidedNicholsRadical K V : Set (TensorAlgebra K V)) =
      {u | ∀ w : List (Module.Dual K V),
        TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w u) = 0} := rfl

@[grind =] theorem mem_braidedNicholsRadical_iff {u : TensorAlgebra K V} :
    u ∈ braidedNicholsRadical K V ↔
      ∀ w : List (Module.Dual K V),
        TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w u) = 0 := Iff.rfl

/-- `braidedNicholsRadical K V` is contained in `ker(TensorAlgebra.algebraMapInv)`. -/
theorem algebraMapInv_eq_zero_of_mem_braidedNicholsRadical {u : TensorAlgebra K V}
    (hu : u ∈ braidedNicholsRadical K V) : TensorAlgebra.algebraMapInv u = 0 := hu []

/-- `braidedNicholsRadical K V` is stable under every braided skew derivation. -/
theorem braidedSkewDeriv_mem_radical (φ : Module.Dual K V) {u : TensorAlgebra K V}
    (hu : u ∈ braidedNicholsRadical K V) : braidedSkewDeriv φ u ∈ braidedNicholsRadical K V :=
  fun w ↦ by simpa using hu (w ++ [φ])

/-- If `u ∈ braidedNicholsRadical K V`, then `leftDiff K V u ∈ V ⊗ braidedNicholsRadical K V`. -/
theorem leftDiff_mem_tensor_radical {u : TensorAlgebra K V} (hu : u ∈ braidedNicholsRadical K V) :
    leftDiff K V u ∈ LinearMap.range ((braidedNicholsRadical K V).subtype.lTensor V) :=
  (mem_range_lTensor_subtype_iff _).mpr fun φ ↦ braidedSkewDeriv_mem_radical φ hu

/-- Left ideal absorption of `braidedNicholsRadical K V`. -/
theorem mul_mem_braidedNicholsRadical_left (a : TensorAlgebra K V) {u : TensorAlgebra K V}
    (hu : u ∈ braidedNicholsRadical K V) : a * u ∈ braidedNicholsRadical K V := by
  intro w
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    rw [iteratedBraidedSkewDeriv_nil, LinearMap.id_apply, map_mul,
      algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hu, mul_zero]
  | append_singleton w φ ih =>
    rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, iteratedBraidedSkewDeriv_cons,
      iteratedBraidedSkewDeriv_nil, LinearMap.comp_id, braidedSkewDeriv_mul, map_add, map_add,
      ih _ hu, zero_add]
    let b := Module.Basis.ofVectorSpace K V
    obtain ⟨s, _, hdiff⟩ := tensor_eq_sum_basis_evalDual b (leftDiff K V u)
    rw [hdiff, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul : b i ⊗ₜ[K] evalDual (b.coord i) (leftDiff K V u) =
        ((LinearMap.mulRight K (braidedSkewDeriv (b.coord i) u)).lTensor V) (b i ⊗ₜ[K] 1) := by
      simp [braidedSkewDeriv_apply]
    rw [hmul, braidShift_mulRight, evalDual_mulRight]
    exact ih _ (braidedSkewDeriv_mem_radical (b.coord i) hu)

private def braidLeftT :
    V ⊗[K] (V ⊗[K] TensorAlgebra K V) →ₗ[K] V ⊗[K] (V ⊗[K] TensorAlgebra K V) :=
  (TensorProduct.assoc K V V (TensorAlgebra K V)).toLinearMap ∘ₗ
    ((BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap.rTensor (TensorAlgebra K V)) ∘ₗ
    (TensorProduct.assoc K V V (TensorAlgebra K V)).symm.toLinearMap

@[simp] private theorem braidLeftT_tmul (a b : V) (u : TensorAlgebra K V) :
    braidLeftT (a ⊗ₜ[K] (b ⊗ₜ[K] u)) = TensorProduct.assoc K V V (TensorAlgebra K V)
      ((BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap (a ⊗ₜ[K] b) ⊗ₜ[K] u) := rfl

private def braidStep₂ : V →ₗ[K] Module.End K (V ⊗[K] (V ⊗[K] TensorAlgebra K V)) :=
  TensorProduct.curry (((((mulLeftV K V).lTensor V) ∘ₗ braidLeftT).lTensor V) ∘ₗ
    (TensorProduct.assoc K V V (V ⊗[K] TensorAlgebra K V)).toLinearMap ∘ₗ
    ((BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap.rTensor (V ⊗[K] TensorAlgebra K V)) ∘ₗ
    (TensorProduct.assoc K V V (V ⊗[K] TensorAlgebra K V)).symm.toLinearMap)

@[simp] private theorem braidStep₂_tmul (v w : V) (η : V ⊗[K] TensorAlgebra K V) :
    braidStep₂ v (w ⊗ₜ[K] η) = ((((mulLeftV K V).lTensor V) ∘ₗ braidLeftT).lTensor V)
      (TensorProduct.assoc K V V (V ⊗[K] TensorAlgebra K V)
        ((BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap (v ⊗ₜ[K] w) ⊗ₜ[K] η)) := rfl

private def braidShift₂ :
    TensorAlgebra K V →ₐ[K] Module.End K (V ⊗[K] (V ⊗[K] TensorAlgebra K V)) :=
  TensorAlgebra.lift K braidStep₂

private def applyBraidShift (η : V ⊗[K] TensorAlgebra K V) :
    V ⊗[K] TensorAlgebra K V →ₗ[K] V ⊗[K] (V ⊗[K] TensorAlgebra K V) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun w u ↦ w ⊗ₜ[K] braidShift K V u η)
    (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _) (fun _ _ _ ↦ TensorProduct.smul_tmul' _ _ _)
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))

@[simp] private theorem applyBraidShift_tmul (η : V ⊗[K] TensorAlgebra K V) (w : V)
    (u : TensorAlgebra K V) : applyBraidShift η (w ⊗ₜ[K] u) = w ⊗ₜ[K] braidShift K V u η := rfl

private def braidIntertwine (ξ : V ⊗[K] TensorAlgebra K V) :
    V ⊗[K] TensorAlgebra K V →ₗ[K] V ⊗[K] (V ⊗[K] TensorAlgebra K V) :=
  braidLeftT ∘ₗ applyBraidShift ξ

@[simp] private theorem braidIntertwine_tmul (ξ : V ⊗[K] TensorAlgebra K V) (v : V)
    (u : TensorAlgebra K V) :
    braidIntertwine ξ (v ⊗ₜ[K] u) = braidLeftT (v ⊗ₜ[K] braidShift K V u ξ) := rfl

private theorem braidStepMap_eq (v : V) (ξ : V ⊗[K] TensorAlgebra K V) :
    (((mulLeftV K V).lTensor V) ∘ₗ braidLeftT) (v ⊗ₜ[K] ξ) = braidStep K V v ξ := by
  induction ξ using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]

private theorem leftDiff_lTensor_braidStep (v : V) (ξ : V ⊗[K] TensorAlgebra K V) :
    ((leftDiff K V).lTensor V) (braidStep K V v ξ) =
      braidLeftT (v ⊗ₜ[K] ξ) + braidStep₂ v (((leftDiff K V).lTensor V) ξ) := by
  induction ξ using TensorProduct.inductionOn with
  | tmul w c =>
    have hgen : ∀ η : V ⊗[K] V, ((leftDiff K V).lTensor V) (((mulLeftV K V).lTensor V)
          ((TensorProduct.assoc K V V (TensorAlgebra K V)) (η ⊗ₜ[K] c))) =
        (TensorProduct.assoc K V V (TensorAlgebra K V)) (η ⊗ₜ[K] c) +
        (((((mulLeftV K V).lTensor V) ∘ₗ braidLeftT).lTensor V)
          ((TensorProduct.assoc K V V (V ⊗[K] TensorAlgebra K V)) (η ⊗ₜ[K] leftDiff K V c))) :=
      fun η ↦ by
        induction η using TensorProduct.inductionOn with
        | tmul _ _ =>
          simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mulLeftV_tmul, leftDiff_mul,
            leftDiff_ι, LinearMap.mulRight_apply, one_mul, braidShift_ι, TensorProduct.tmul_add,
            braidStepMap_eq]
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, add_add_add_comm]
    exact hgen (BraidedVectorSpace.braid (v ⊗ₜ[K] w))
  | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, add_add_add_comm]

private theorem braidIntertwine_braidStep_yb (v w x : V) (c : TensorAlgebra K V) :
    braidIntertwine (x ⊗ₜ[K] c) (braidStep K V v (w ⊗ₜ[K] 1)) =
      braidStep₂ v (braidLeftT (w ⊗ₜ[K] (x ⊗ₜ[K] c))) := by
  let N : V ⊗[K] V →ₗ[K] V ⊗[K] TensorAlgebra K V :=
    ((LinearMap.mulRight K c).comp (TensorAlgebra.ι K)).lTensor V
  let M : V ⊗[K] (V ⊗[K] V) →ₗ[K] V ⊗[K] (V ⊗[K] TensorAlgebra K V) := N.lTensor V
  let cV := (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap
  have hN : ∀ y z, braidStep K V y (z ⊗ₜ[K] c) = N (cV (y ⊗ₜ[K] z)) := fun y z ↦ by
    rw [braidStep_tmul]
    induction cV (y ⊗ₜ[K] z) using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
  have h1 : braidStep K V v (w ⊗ₜ[K] 1) = ((TensorAlgebra.ι K).lTensor V) (cV (v ⊗ₜ[K] w)) := by
    rw [braidStep_tmul]
    induction cV (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
  have hML : M ∘ₗ ybLeft cV = braidLeftT ∘ₗ M := TensorProduct.ext' fun a bd ↦ by
    induction bd using TensorProduct.inductionOn with
    | tmul b d =>
      simp only [LinearMap.comp_apply, ybLeft_tmul, M, N, LinearMap.lTensor_tmul,
        LinearMap.mulRight_apply, braidLeftT_tmul]
      induction cV (a ⊗ₜ[K] b) using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  have hL : braidIntertwine (x ⊗ₜ[K] c) (braidStep K V v (w ⊗ₜ[K] 1)) =
      M ((ybLeft cV ∘ₗ ybRight cV ∘ₗ ybLeft cV) (v ⊗ₜ[K] (w ⊗ₜ[K] x))) := by
    rw [h1]; simp only [LinearMap.comp_apply, ybLeft_tmul]
    induction cV (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, braidIntertwine_tmul, braidShift_ι, hN,
        TensorProduct.assoc_tmul, ybRight_tmul]
      exact (LinearMap.congr_fun hML (a ⊗ₜ[K] cV (b ⊗ₜ[K] x))).symm
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
  have hR : braidStep₂ v (braidLeftT (w ⊗ₜ[K] (x ⊗ₜ[K] c))) =
      M ((ybRight cV ∘ₗ ybLeft cV ∘ₗ ybRight cV) (v ⊗ₜ[K] (w ⊗ₜ[K] x))) := by
    simp only [braidLeftT_tmul, LinearMap.comp_apply, ybRight_tmul]
    induction cV (w ⊗ₜ[K] x) using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.assoc_tmul, braidStep₂_tmul, ybLeft_tmul]
      induction cV (v ⊗ₜ[K] a) using TensorProduct.inductionOn with
      | tmul _ _ => simp [braidStepMap_eq, hN, M]
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
  rw [hL, hR, BraidedVectorSpace.braid_eq]

private theorem braidIntertwine_braidShift (ξ : V ⊗[K] TensorAlgebra K V)
    (u : TensorAlgebra K V) (η : V ⊗[K] TensorAlgebra K V) :
    braidIntertwine ξ (braidShift K V u η) = braidShift₂ u (braidIntertwine ξ η) := by
  have hstep : ∀ (v : V) (ζ : V ⊗[K] TensorAlgebra K V),
      braidIntertwine ξ (braidStep K V v ζ) = braidStep₂ v (braidIntertwine ξ ζ) := fun v ζ ↦ by
    induction ζ using TensorProduct.inductionOn with
    | tmul w b =>
      have hrew : braidIntertwine ξ (braidStep K V v (w ⊗ₜ[K] b)) =
          braidIntertwine (braidShift K V b ξ) (braidStep K V v (w ⊗ₜ[K] 1)) := by
        have h1 : w ⊗ₜ[K] b = ((LinearMap.mulRight K b).lTensor V) (w ⊗ₜ[K] 1) := by simp
        rw [h1, ← braidShift_ι, braidShift_mulRight, braidShift_ι]
        induction braidStep K V v (w ⊗ₜ[K] 1) using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hrew, braidIntertwine_tmul]
      induction braidShift K V b ξ using TensorProduct.inductionOn with
      | tmul x c => exact braidIntertwine_braidStep_yb v w x c
      | add u₁ u₂ hu₁ hu₂ =>
        have hadd : braidIntertwine (u₁ + u₂) = braidIntertwine u₁ + braidIntertwine u₂ :=
          TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_add]
        rw [hadd, LinearMap.add_apply, TensorProduct.tmul_add, map_add, map_add, hu₁, hu₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  induction u using TensorAlgebra.induction generalizing η with
  | algebraMap _ => simp [braidShift₂, AlgHom.commutes]
  | ι v => simpa [braidShift₂] using hstep v η
  | mul _ _ ihx ihy => rw [braidShift_mul, map_mul, mul_apply_eq_comp, ← ihy, ← ihx]
  | add _ _ ihx ihy => simp [map_add, ihx, ihy]

private theorem leftDiff_lTensor_braidShift (u : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    ((leftDiff K V).lTensor V) (braidShift K V u ξ) =
      braidIntertwine ξ (leftDiff K V u) + braidShift₂ u (((leftDiff K V).lTensor V) ξ) := by
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap _ => simp [braidShift₂, AlgHom.commutes]
  | ι v => simpa [braidShift₂] using leftDiff_lTensor_braidStep v ξ
  | mul x y ihx ihy =>
    rw [braidShift_mul, ihx, ihy, map_add, leftDiff_mul, map_add, braidIntertwine_braidShift,
      map_mul, mul_apply_eq_comp, add_assoc]; congr 1
    induction leftDiff K V x using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy, add_add_add_comm]

private def pairDual (φ ψ : Module.Dual K V) : V ⊗[K] V →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y ↦ φ x * ψ y)
    (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))

private def braidDual (φ ψ : Module.Dual K V) (v : V) : Module.Dual K V where
  toFun w := pairDual φ ψ (BraidedVectorSpace.braid (v ⊗ₜ[K] w))
  map_add' _ _ := by rw [TensorProduct.tmul_add, map_add, map_add]
  map_smul' _ _ := by simp [TensorProduct.tmul_smul]

private theorem evalDual₂_braidLeftT (φ ψ : Module.Dual K V) (v : V)
    (η : V ⊗[K] TensorAlgebra K V) :
    evalDual₂ φ ψ (braidLeftT (v ⊗ₜ[K] η)) = evalDual (braidDual φ ψ v) η := by
  induction η using TensorProduct.inductionOn with
  | tmul w u =>
    have hgen : ∀ z : V ⊗[K] V,
        evalDual₂ φ ψ ((TensorProduct.assoc K V V (TensorAlgebra K V)) (z ⊗ₜ[K] u)) =
        pairDual φ ψ z • u := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [evalDual₂, pairDual, mul_smul]
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, add_smul, h₁, h₂]
    exact hgen (BraidedVectorSpace.braid (v ⊗ₜ[K] w))
  | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]

private theorem braidShift₂_eq_applyBraidShift (u : TensorAlgebra K V) (w : V)
    (η : V ⊗[K] TensorAlgebra K V) :
    braidShift₂ u (w ⊗ₜ[K] η) = applyBraidShift η (braidShift K V u (w ⊗ₜ[K] 1)) := by
  have hgen : ∀ (x : TensorAlgebra K V) (ζ : V ⊗[K] TensorAlgebra K V),
      braidShift₂ x (applyBraidShift η ζ) = applyBraidShift η (braidShift K V x ζ) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => intro _; simp [braidShift₂, AlgHom.commutes]
    | ι v =>
      intro ζ; simp only [braidShift₂, TensorAlgebra.lift_ι_apply, braidShift_ι]
      induction ζ using TensorProduct.inductionOn with
      | tmul x a =>
        have hz : ∀ z : V ⊗[K] V, (((((mulLeftV K V).lTensor V) ∘ₗ braidLeftT).lTensor V)
            ((TensorProduct.assoc K V V (V ⊗[K] TensorAlgebra K V)) (z ⊗ₜ[K] braidShift K V a η))) =
            applyBraidShift η (((mulLeftV K V).lTensor V)
              ((TensorProduct.assoc K V V (TensorAlgebra K V)) (z ⊗ₜ[K] a))) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul _ _ => simp [braidStepMap_eq]
          | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
        exact hz (BraidedVectorSpace.braid (v ⊗ₜ[K] x))
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul _ _ iha ihb => intro _; rw [map_mul, mul_apply_eq_comp, ihb, iha, braidShift_mul]
    | add _ _ iha ihb => intro _; simp [map_add, iha, ihb]
  simpa using hgen u (w ⊗ₜ[K] 1)

private theorem algebraMapInv_evalDual_braidShift (u : TensorAlgebra K V)
    (ξ : V ⊗[K] TensorAlgebra K V) (φ : Module.Dual K V) :
    TensorAlgebra.algebraMapInv (evalDual φ (braidShift K V u ξ)) =
      TensorAlgebra.algebraMapInv u * TensorAlgebra.algebraMapInv (evalDual φ ξ) := by
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap _ => simp
  | ι v =>
    have h0 : TensorAlgebra.algebraMapInv (TensorAlgebra.ι K v) = 0 := by
      simp [TensorAlgebra.algebraMapInv]
    rw [h0, zero_mul, braidShift_ι]
    induction ξ using TensorProduct.inductionOn with
    | tmul w _ =>
      rw [braidStep_tmul]
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul _ _ => simp [TensorAlgebra.algebraMapInv]
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul _ _ ihx ihy => rw [braidShift_mul, ihx, ihy, map_mul, mul_assoc]
  | add _ _ ihx ihy => simp [map_add, ihx, ihy, add_mul]

private theorem braidShift_vanishing_upTo (n : ℕ) :
    ∀ (u : TensorAlgebra K V), (∀ w : List (Module.Dual K V), w.length ≤ n →
        TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w u) = 0) →
      ∀ (ξ : V ⊗[K] TensorAlgebra K V) (φ : Module.Dual K V) (w : List (Module.Dual K V)),
        w.length ≤ n → TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w
          (evalDual φ (braidShift K V u ξ))) = 0 := by
  induction n with
  | zero =>
    intro u hu ξ φ w hw
    have hw' : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    have hu0 : TensorAlgebra.algebraMapInv u = 0 := hu [] (Nat.zero_le 0)
    subst hw'; simp [algebraMapInv_evalDual_braidShift, hu0]
  | succ n ih =>
    intro u hu ξ φ w hw
    induction w using List.reverseRecOn with
    | nil =>
      have hu0 : TensorAlgebra.algebraMapInv u = 0 := hu [] (Nat.zero_le _)
      simp [algebraMapInv_evalDual_braidShift, hu0]
    | append_singleton w ψ _ =>
      have hw' : w.length ≤ n := by simpa using hw
      have hbd : ∀ η : V ⊗[K] TensorAlgebra K V,
          braidedSkewDeriv ψ (evalDual φ η) = evalDual₂ φ ψ (((leftDiff K V).lTensor V) η) :=
        fun η ↦ by
          induction η using TensorProduct.inductionOn with
          | tmul _ _ => simp [braidedSkewDeriv_apply, evalDual₂]
          | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, iteratedBraidedSkewDeriv_cons,
        iteratedBraidedSkewDeriv_nil, LinearMap.comp_id, hbd,
        leftDiff_lTensor_braidShift, map_add, map_add, map_add]
      have hterm1 : TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w
          (evalDual₂ φ ψ (braidIntertwine ξ (leftDiff K V u)))) = 0 := by
        let b := Module.Basis.ofVectorSpace K V
        obtain ⟨s, _, hdiff⟩ := tensor_eq_sum_basis_evalDual b (leftDiff K V u)
        rw [hdiff, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [braidIntertwine_tmul, evalDual₂_braidLeftT]
        exact ih (braidedSkewDeriv (b.coord i) u) (fun l hl ↦ by
          simpa using hu (l ++ [b.coord i]) (by simpa using hl)) ξ (braidDual φ ψ (b i)) w hw'
      have hterm2 : TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w
          (evalDual₂ φ ψ (braidShift₂ u (((leftDiff K V).lTensor V) ξ)))) = 0 := by
        induction ((leftDiff K V).lTensor V) ξ using TensorProduct.inductionOn with
        | tmul x η =>
          rw [braidShift₂_eq_applyBraidShift]
          have hev : ∀ z, evalDual₂ φ ψ (applyBraidShift η z) =
              evalDual ψ (braidShift K V (evalDual φ z) η) := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul _ _ => simp [evalDual₂] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
          rw [hev]
          exact ih (evalDual φ (braidShift K V u (x ⊗ₜ[K] 1)))
            (fun l hl ↦ ih u (fun l' hl' ↦ hu l' (Nat.le_succ_of_le hl')) (x ⊗ₜ[K] 1) φ l hl)
            η ψ w hw'
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hterm1, hterm2, add_zero]

/-- If `u ∈ braidedNicholsRadical K V`, then `braidShift K V u ξ` lies in
`V ⊗ braidedNicholsRadical K V`. -/
theorem braidShift_mem_tensor_radical {u : TensorAlgebra K V}
    (hu : u ∈ braidedNicholsRadical K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V u ξ ∈ LinearMap.range ((braidedNicholsRadical K V).subtype.lTensor V) :=
  (mem_range_lTensor_subtype_iff _).mpr fun φ w ↦
    braidShift_vanishing_upTo w.length u (fun l _ ↦ hu l) ξ φ w le_rfl

/-- Right ideal absorption of `braidedNicholsRadical K V`. -/
theorem mul_mem_braidedNicholsRadical_right {u : TensorAlgebra K V}
    (hu : u ∈ braidedNicholsRadical K V) (b : TensorAlgebra K V) :
    u * b ∈ braidedNicholsRadical K V := by
  intro w
  induction w using List.reverseRecOn generalizing u b with
  | nil =>
    rw [iteratedBraidedSkewDeriv_nil, LinearMap.id_apply, map_mul,
      algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hu, zero_mul]
  | append_singleton w φ ih =>
    rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, iteratedBraidedSkewDeriv_cons,
      iteratedBraidedSkewDeriv_nil, LinearMap.comp_id, braidedSkewDeriv_mul, map_add, map_add,
      ih (braidedSkewDeriv_mem_radical φ hu) b, zero_add]
    exact ((mem_range_lTensor_subtype_iff _).mp
      (braidShift_mem_tensor_radical hu (leftDiff K V b)) φ) w

variable (K V) in
/-- The Woronowicz braided Nichols radical bundled as a two-sided `Ideal (TensorAlgebra K V)`. -/
def braidedNicholsIdeal : Ideal (TensorAlgebra K V) where
  carrier := braidedNicholsRadical K V
  zero_mem' := (braidedNicholsRadical K V).zero_mem
  add_mem' := (braidedNicholsRadical K V).add_mem
  smul_mem' a _ hu := mul_mem_braidedNicholsRadical_left a hu

theorem braidedNicholsIdeal_def :
    (braidedNicholsIdeal K V : Set (TensorAlgebra K V)) = braidedNicholsRadical K V := rfl

@[simp, grind =] theorem mem_braidedNicholsIdeal_iff {u : TensorAlgebra K V} :
    u ∈ braidedNicholsIdeal K V ↔ u ∈ braidedNicholsRadical K V := Iff.rfl

/-- `braidedNicholsIdeal K V` is a two-sided ideal of `TensorAlgebra K V`. -/
instance instIsTwoSidedBraidedNicholsIdeal : (braidedNicholsIdeal K V).IsTwoSided :=
  ⟨fun {_} b ha ↦ mul_mem_braidedNicholsRadical_right ha b⟩

end WoronowiczRadical

end NicholsAlgebra
