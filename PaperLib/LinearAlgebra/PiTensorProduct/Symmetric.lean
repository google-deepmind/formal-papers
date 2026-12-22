module

public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic

import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Symmetric Tensors, Blockwise Symmetric Tensors, and Segre–Veronese Contractions

Symmetric and blockwise symmetric tensor submodules inside indexed tensor products, single-slot
contractions, slot annihilators, weight-$w$ basis tensors, and block contractions.

## Main declarations

- `Finset.sum_powersetCard_compl_singleton`: reindexing sums over `w`-element subsets of `{q}ᶜ`.
- `PiTensorProduct.symmetricSubspace`, `PiTensorProduct.symmetricSubspace_fin_eq_symmetricTensors`,
  `PiTensorProduct.symmetricContraction`, `PiTensorProduct.eq_smul_tprod_const_of_isEmpty`:
  symmetric submodule, bridge to `TensorPower.symmetricTensors`, and restricted contraction.
- `PiTensorProduct.symmetricWeightTensor`, `PiTensorProduct.finrank_symmetricSubspace`,
  `PiTensorProduct.symmetricSubspace_inf_annihilatorSubspace_eq_span`,
  `PiTensorProduct.dualDistrib_reindex_swap_fin_two`, `PiTensorProduct.span_tprod_eq_of_span_eq`:
  weight-$w$ tensors, slot-annihilator intersections, and dimension formulas.
- `PiTensorProduct.complSwapEquiv`, `PiTensorProduct.sigmaBlockAut`,
  `PiTensorProduct.blockSymmetricSubspace`, `PiTensorProduct.blockContraction`: blockwise symmetric
  submodules, block contractions, and witnesses on `Fin 2 → K`.
-/

@[expose] public section

open scoped TensorProduct LinearAlgebra.Projectivization

namespace Finset

/-- Reindexing a sum over `w`-element subsets of `{q}ᶜ` as a sum over `w`-element subsets of `ι`
not containing `q`. -/
theorem sum_powersetCard_compl_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (w : ℕ) {β : Type*} [AddCommMonoid β] (f : Finset ι → β) :
    ∑ s ∈ (Finset.univ : Finset ({q}ᶜ : Set ι)).powersetCard w,
        f (s.map ⟨Subtype.val, Subtype.val_injective⟩) =
      ∑ t ∈ ((Finset.univ : Finset ι).powersetCard w).filter (fun t ↦ q ∉ t), f t := by
  refine Finset.sum_bij (fun s _ ↦ s.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard]; rw [Finset.mem_powersetCard] at hs
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩, by simp⟩
  · exact fun _ _ _ _ h ↦ Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    refine ⟨t.subtype (· ∈ ({q}ᶜ : Set ι)), ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun x hx ↦ ?_, ht.1.2]
      simp only [Set.mem_compl_singleton_iff]; rintro rfl; exact ht.2 hx
    · ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_left, exists_prop, exists_eq_right_right]
      refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
      simp only [Set.mem_compl_singleton_iff]; rintro rfl; exact ht.2 hx

end Finset

/-! ### Symmetric tensor submodule, functoriality, weight-$w$ tensors, and dimension -/

section SymmetricTensors
namespace PiTensorProduct

variable (R : Type*) [CommSemiring R] (ι : Type*) (M : Type*) [AddCommMonoid M] [Module R M]

/-- The `R`-submodule `S^ι M ≤ ⨂[R] _ : ι, M` fixed by every permutation `σ : Equiv.Perm ι`. -/
noncomputable def symmetricSubspace : Submodule R (⨂[R] _ : ι, M) :=
  ⨅ σ : Equiv.Perm ι, (reindex R (fun _ : ι ↦ M) σ).toLinearMap.fixedSubmodule

/-- Unfolding definition of `PiTensorProduct.symmetricSubspace`. -/
theorem symmetricSubspace_def :
    symmetricSubspace R ι M =
      ⨅ σ : Equiv.Perm ι, (reindex R (fun _ : ι ↦ M) σ).toLinearMap.fixedSubmodule := rfl

variable {R ι M}

/-- Membership characterization of `PiTensorProduct.symmetricSubspace`. -/
@[simp, grind =] theorem mem_symmetricSubspace_iff {T : ⨂[R] _ : ι, M} :
    T ∈ symmetricSubspace R ι M ↔ ∀ σ : Equiv.Perm ι, reindex R (fun _ : ι ↦ M) σ T = T := by
  simp [symmetricSubspace, LinearMap.mem_fixedSubmodule_iff]

/-- Every constant pure tensor `⨂ₜ[R] _ : ι, x` belongs to `PiTensorProduct.symmetricSubspace`. -/
theorem tprod_const_mem_symmetricSubspace (x : M) : (⨂ₜ[R] _ : ι, x) ∈ symmetricSubspace R ι M :=
  mem_symmetricSubspace_iff.mpr fun σ ↦ reindex_tprod σ (fun _ : ι ↦ x)

/-- The `R`-span of a constant pure tensor lies in `PiTensorProduct.symmetricSubspace`. -/
theorem span_tprod_const_le_symmetricSubspace (x : M) :
    Submodule.span R {⨂ₜ[R] _ : ι, x} ≤ symmetricSubspace R ι M :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (tprod_const_mem_symmetricSubspace x)

/-- Over a subsingleton index type `ι`, `PiTensorProduct.symmetricSubspace R ι M = ⊤`. -/
theorem symmetricSubspace_eq_top_of_subsingleton [Subsingleton ι] :
    symmetricSubspace R ι M = ⊤ := by
  ext T; simp only [mem_symmetricSubspace_iff, Submodule.mem_top, iff_true]
  intro σ; rw [Subsingleton.elim σ (Equiv.refl ι), reindex_refl, LinearEquiv.refl_apply]

/-- `PiTensorProduct.reindex` commutes with diagonal `PiTensorProduct.congr`. -/
theorem reindex_congr_const {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (ϕ : M₁ ≃ₗ[R] M₂) (σ : Equiv.Perm ι) (T : ⨂[R] _ : ι, M₁) :
    reindex R (fun _ : ι ↦ M₂) σ (congr (fun _ : ι ↦ ϕ) T) =
      congr (fun _ : ι ↦ ϕ) (reindex R (fun _ : ι ↦ M₁) σ T) := by
  have hcomp :
      (reindex R (fun _ : ι ↦ M₂) σ).toLinearMap ∘ₗ (congr (fun _ : ι ↦ ϕ)).toLinearMap =
        (congr (fun _ : ι ↦ ϕ)).toLinearMap ∘ₗ (reindex R (fun _ : ι ↦ M₁) σ).toLinearMap := by
    ext m; simp
  exact LinearMap.congr_fun hcomp T

/-- Diagonal `congr` preserves and reflects membership in `PiTensorProduct.symmetricSubspace`. -/
theorem congr_const_mem_symmetricSubspace_iff {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (ϕ : M₁ ≃ₗ[R] M₂) {T : ⨂[R] _ : ι, M₁} :
    congr (fun _ : ι ↦ ϕ) T ∈ symmetricSubspace R ι M₂ ↔ T ∈ symmetricSubspace R ι M₁ := by
  simp only [mem_symmetricSubspace_iff, reindex_congr_const]
  exact forall_congr' fun _ ↦ (congr (fun _ : ι ↦ ϕ)).injective.eq_iff

/-- Diagonal `congr` maps `symmetricSubspace R ι M₁` onto `symmetricSubspace R ι M₂`. -/
@[simp] theorem map_congr_const_symmetricSubspace {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (ϕ : M₁ ≃ₗ[R] M₂) :
    (symmetricSubspace R ι M₁).map (congr (fun _ : ι ↦ ϕ)).toLinearMap =
      symmetricSubspace R ι M₂ := by
  ext T; rw [Submodule.mem_map]
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ (congr_const_mem_symmetricSubspace_iff ϕ).mpr hx,
    fun hT ↦ ⟨(congr (fun _ : ι ↦ ϕ)).symm T, ?_, by simp⟩⟩
  rwa [← congr_const_mem_symmetricSubspace_iff ϕ, LinearEquiv.apply_symm_apply]

/-- Reindexing along `σ : ι ≃ ι'` maps `symmetricSubspace R ι M` into `symmetricSubspace R ι' M`. -/
theorem map_reindex_symmetricSubspace_le {ι' : Type*} (σ : ι ≃ ι') :
    (symmetricSubspace R ι M).map (reindex R (fun _ : ι ↦ M) σ).toLinearMap ≤
      symmetricSubspace R ι' M := by
  rintro _ ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, mem_symmetricSubspace_iff] at hx
  rw [mem_symmetricSubspace_iff]; intro τ; dsimp only [LinearEquiv.coe_toLinearMap]
  have h1 := congrArg (reindex R (fun _ : ι ↦ M) σ) (hx ((σ.trans τ).trans σ.symm))
  rw [reindex_reindex (s := fun _ : ι ↦ M) ((σ.trans τ).trans σ.symm) σ x] at h1
  rw [reindex_reindex (s := fun _ : ι ↦ M) σ τ x, ← h1]; congr 2; ext; simp

/-- Reindexing along `σ : ι ≃ ι'` maps `symmetricSubspace R ι M` onto `symmetricSubspace R ι' M`. -/
@[simp] theorem map_reindex_symmetricSubspace {ι' : Type*} (σ : ι ≃ ι') :
    (symmetricSubspace R ι M).map (reindex R (fun _ : ι ↦ M) σ).toLinearMap =
      symmetricSubspace R ι' M :=
  le_antisymm (map_reindex_symmetricSubspace_le σ) fun y hy ↦
    ⟨reindex R (fun _ : ι' ↦ M) σ.symm y, map_reindex_symmetricSubspace_le σ.symm ⟨y, hy, rfl⟩,
      by simp [← reindex_symm]⟩

/-- Extending `τ : Equiv.Perm ({q}ᶜ : Set ι)` by fixing `q` commutes with `contraction` at `q`. -/
theorem reindex_contraction_eq_contraction_reindex [DecidableEq ι] {V : Type*}
    [AddCommMonoid V] [Module R V] (q : ι) (v : V) (τ : Equiv.Perm ({q}ᶜ : Set ι))
    (T : ⨂[R] _ : ι, Module.Dual R V) :
    reindex R (fun _ : ({q}ᶜ : Set ι) ↦ Module.Dual R V) τ (contraction R (fun _ : ι ↦ V) q v T) =
      contraction R (fun _ : ι ↦ V) q v
        (reindex R (fun _ : ι ↦ Module.Dual R V)
          (Equiv.Perm.extendDomain τ (Equiv.refl _)) T) := by
  let σ : Equiv.Perm ι := Equiv.Perm.extendDomain τ (Equiv.refl _)
  have hcomp :
      (reindex R (fun _ : ({q}ᶜ : Set ι) ↦ Module.Dual R V) τ).toLinearMap ∘ₗ
          contraction R (fun _ : ι ↦ V) q v =
        contraction R (fun _ : ι ↦ V) q v ∘ₗ
          (reindex R (fun _ : ι ↦ Module.Dual R V) σ).toLinearMap := by
    ext f
    have hq : σ.symm q = q :=
      Equiv.Perm.extendDomain_apply_not_subtype τ.symm (Equiv.refl _) (Set.notMem_compl_iff.mpr rfl)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
      contraction_tprod, map_smul, reindex_tprod]
    rw [hq]; congr 2; funext ⟨i, hi⟩
    have hsub : σ.symm i = (τ.symm ⟨i, hi⟩).val :=
      Equiv.Perm.extendDomain_apply_subtype τ.symm (Equiv.refl _) hi
    dsimp only; rw [hsub]
  exact LinearMap.congr_fun hcomp T

/-- Contracting a symmetric tensor at slot `q` yields a symmetric tensor on `{q}ᶜ`. -/
theorem contraction_mem_symmetricSubspace [DecidableEq ι] {V : Type*}
    [AddCommMonoid V] [Module R V] (q : ι) (v : V) {T : ⨂[R] _ : ι, Module.Dual R V}
    (hT : T ∈ symmetricSubspace R ι (Module.Dual R V)) :
    contraction R (fun _ : ι ↦ V) q v T ∈ symmetricSubspace R ({q}ᶜ : Set ι) (Module.Dual R V) := by
  rw [mem_symmetricSubspace_iff] at hT ⊢
  exact fun τ ↦ by rw [reindex_contraction_eq_contraction_reindex, hT]

/-- Equivariance of `PiTensorProduct.contraction` under `σ : Equiv.Perm ι`. -/
theorem contraction_reindex_apply [DecidableEq ι] {V : Type*} [AddCommMonoid V] [Module R V]
    (σ : Equiv.Perm ι) (q : ι) (v : V) (T : ⨂[R] _ : ι, Module.Dual R V) :
    contraction R (fun _ : ι ↦ V) (σ q) v (reindex R (fun _ : ι ↦ Module.Dual R V) σ T) =
      reindex R (fun _ ↦ Module.Dual R V)
        (Equiv.subtypeEquiv σ (by intro i; exact not_congr σ.injective.eq_iff.symm))
        (contraction R (fun _ : ι ↦ V) q v T) := by
  let τ : ({q}ᶜ : Set ι) ≃ ({σ q}ᶜ : Set ι) :=
    Equiv.subtypeEquiv σ (by intro i; exact not_congr σ.injective.eq_iff.symm)
  have hcomp :
      contraction R (fun _ : ι ↦ V) (σ q) v ∘ₗ
          (reindex R (fun _ : ι ↦ Module.Dual R V) σ).toLinearMap =
        (reindex R (fun _ ↦ Module.Dual R V) τ).toLinearMap ∘ₗ
          contraction R (fun _ : ι ↦ V) q v := by
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
      reindex_tprod, contraction_tprod, map_smul]
    rw [Equiv.symm_apply_apply]; rfl
  exact LinearMap.congr_fun hcomp T

/-- Restricted slot contraction linear map on `symmetricSubspace`. -/
noncomputable def symmetricContraction [DecidableEq ι] {V : Type*} [AddCommMonoid V] [Module R V]
    (q : ι) (v : V) :
    symmetricSubspace R ι (Module.Dual R V) →ₗ[R]
      symmetricSubspace R ({q}ᶜ : Set ι) (Module.Dual R V) :=
  (contraction R (fun _ : ι ↦ V) q v).restrict
    (fun _ hT ↦ contraction_mem_symmetricSubspace q v hT)

/-- Unfolding definition of `PiTensorProduct.symmetricContraction`. -/
theorem symmetricContraction_def [DecidableEq ι] {V : Type*} [AddCommMonoid V] [Module R V]
    (q : ι) (v : V) :
    symmetricContraction q v =
      (contraction R (fun _ : ι ↦ V) q v).restrict
        (fun _ hT ↦ contraction_mem_symmetricSubspace q v hT) := rfl

/-- Underlying tensor formula for `PiTensorProduct.symmetricContraction`. -/
@[simp, grind =] theorem coe_symmetricContraction_apply [DecidableEq ι] {V : Type*}
    [AddCommMonoid V] [Module R V] (q : ι) (v : V) (T : symmetricSubspace R ι (Module.Dual R V)) :
    (symmetricContraction q v T : ⨂[R] _ : ({q}ᶜ : Set ι), Module.Dual R V) =
      contraction R (fun _ : ι ↦ V) q v T.val := rfl

/-- Over an empty index type `ι`, every tensor `T` equals `isEmptyEquiv ι T • (⨂ₜ[R] _ : ι, x)`. -/
theorem eq_smul_tprod_const_of_isEmpty [IsEmpty ι] (x : M) (T : ⨂[R] _ : ι, M) :
    T = isEmptyEquiv ι T • (⨂ₜ[R] _ : ι, x) :=
  (isEmptyEquiv ι).injective (by rw [map_smul, isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one])

/-- Weight-`w` symmetric tensor summing pure tensors taking value `α₁` on `s` and `α₀` off `s`. -/
def symmetricWeightTensor [Fintype ι] [DecidableEq ι] (α₀ α₁ : M) (w : ℕ) : ⨂[R] _ : ι, M :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard w, ⨂ₜ[R] i : ι, if i ∈ s then α₁ else α₀

/-- Unfolding definition of `PiTensorProduct.symmetricWeightTensor`. -/
theorem symmetricWeightTensor_def [Fintype ι] [DecidableEq ι] (α₀ α₁ : M) (w : ℕ) :
    symmetricWeightTensor (R := R) (ι := ι) α₀ α₁ w =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard w, ⨂ₜ[R] i : ι, if i ∈ s then α₁ else α₀ := rfl

/-- Every `PiTensorProduct.symmetricWeightTensor α₀ α₁ w` belongs to `symmetricSubspace`. -/
theorem symmetricWeightTensor_mem_symmetricSubspace [Fintype ι] [DecidableEq ι]
    (α₀ α₁ : M) (w : ℕ) :
    symmetricWeightTensor (ι := ι) α₀ α₁ w ∈ symmetricSubspace R ι M := by
  rw [mem_symmetricSubspace_iff]; intro σ; simp only [symmetricWeightTensor, map_sum]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
  · exact fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h
  · intro t ht; refine ⟨t.map σ.symm.toEmbedding, ?_, by ext i; simp⟩
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩
  · intro s _; rw [reindex_tprod]; congr 1; ext i; simp

/-- Weight-`0` symmetric tensor equals the constant pure tensor `⨂ₜ[R] _ : ι, α₀`. -/
@[simp] theorem symmetricWeightTensor_zero [Fintype ι] [DecidableEq ι] (α₀ α₁ : M) :
    symmetricWeightTensor (R := R) (ι := ι) α₀ α₁ 0 = ⨂ₜ[R] _ : ι, α₀ := by
  simp [symmetricWeightTensor]

/-- Full-weight symmetric tensor equals the constant pure tensor `⨂ₜ[R] _ : ι, α₁`. -/
@[simp] theorem symmetricWeightTensor_card [Fintype ι] [DecidableEq ι] (α₀ α₁ : M) :
    symmetricWeightTensor (R := R) (ι := ι) α₀ α₁ (Fintype.card ι) = ⨂ₜ[R] _ : ι, α₁ := by
  rw [symmetricWeightTensor, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]
  congr 1; ext i; simp

end PiTensorProduct
end SymmetricTensors

namespace PiTensorProduct

/-- Bridge identifying `symmetricSubspace R (Fin n) M` with `TensorPower.symmetricTensors R M n`. -/
@[simp] theorem symmetricSubspace_fin_eq_symmetricTensors (R : Type*) [CommSemiring R] (n : ℕ)
    (M : Type*) [AddCommMonoid M] [Module R M] :
    symmetricSubspace R (Fin n) M = TensorPower.symmetricTensors R M n := by
  ext t; rw [mem_symmetricSubspace_iff, TensorPower.mem_symmetricTensors]

end PiTensorProduct

section SymmetricTensorsField
namespace PiTensorProduct

variable {ι K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- Slot-independence of `PiTensorProduct.annihilatorSubspace` on symmetric dual tensors. -/
theorem mem_annihilatorSubspace_of_mem_symmetricSubspace [DecidableEq ι] {q₁ : ι} (q₂ : ι)
    {ℓ : ℙ K W} {T : ⨂[K] _ : ι, Module.Dual K W}
    (hT : T ∈ symmetricSubspace K ι (Module.Dual K W))
    (hℓ : T ∈ annihilatorSubspace K (fun _ : ι ↦ W) q₁ ℓ) :
    T ∈ annihilatorSubspace K (fun _ : ι ↦ W) q₂ ℓ := by
  rw [mem_annihilatorSubspace_iff_contraction_rep] at hℓ ⊢
  let σ : Equiv.Perm ι := Equiv.swap q₁ q₂
  have hσq : σ q₁ = q₂ := Equiv.swap_apply_left q₁ q₂
  rw [← mem_symmetricSubspace_iff.mp hT σ, ← hσq, contraction_reindex_apply, hℓ, map_zero]

/-- Given a `2`-element basis `b` of `W` with `b 0 ∈ ℓ.submodule`, `symmetricSubspace ⊓
annihilatorSubspace` is spanned by `⨂ₜ[K] _ : ι, b.dualBasis 1`. -/
theorem symmetricSubspace_inf_annihilatorSubspace_eq_span_dualBasis [Finite ι] [DecidableEq ι]
    (b : Module.Basis (Fin 2) K W) (q : ι) {ℓ : ℙ K W} (hb₀ : b 0 ∈ ℓ.submodule) :
    symmetricSubspace K ι (Module.Dual K W) ⊓ annihilatorSubspace K (fun _ : ι ↦ W) q ℓ =
      Submodule.span K {⨂ₜ[K] _ : ι, b.dualBasis 1} := by
  cases nonempty_fintype ι; apply le_antisymm
  · generalize hn : Fintype.card ι = n
    induction n generalizing ι with
    | zero => have := Fintype.card_eq_zero_iff.mp hn; exact isEmptyElim q
    | succ n ih =>
      intro T ⟨hTsym, hTann⟩
      have hcontr₀ : contraction K (fun _ : ι ↦ W) q (b 0) T = 0 :=
        (mem_annihilatorSubspace_iff hb₀ (b.ne_zero 0)).mp hTann
      have hsum := sum_singleSlotInsertEquiv_dualBasis_tmul_contraction
        (R := K) (V := fun _ : ι ↦ W) q b T
      rw [Fin.sum_univ_two, hcontr₀, TensorProduct.tmul_zero, map_zero, zero_add] at hsum
      set T' := contraction K (fun _ : ι ↦ W) q (b 1) T
      have hcard' : Fintype.card ({q}ᶜ : Set ι) = n := by
        rw [Fintype.card_compl_set, Set.card_singleton, hn, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have : IsEmpty ({q}ᶜ : Set ι) := Fintype.card_eq_zero_iff.mp hcard'
        rw [← hsum, eq_smul_tprod_const_of_isEmpty (b.dualBasis 1) T', TensorProduct.tmul_smul,
          map_smul, singleSlotInsertEquiv_self_tmul_tprod (f := fun _ : ι ↦ b.dualBasis 1)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · obtain ⟨q'⟩ : Nonempty ({q}ᶜ : Set ι) := Fintype.card_pos_iff.mp (by omega)
        have hT'sym : T' ∈ symmetricSubspace K ({q}ᶜ : Set ι) (Module.Dual K W) :=
          contraction_mem_symmetricSubspace q (b 1) hTsym
        have hT'ann : T' ∈ annihilatorSubspace K (fun _ : ({q}ᶜ : Set ι) ↦ W) q' ℓ := by
          rw [← map_contraction_annihilatorSubspace_of_ne
            (K := K) (V := fun _ : ι ↦ W) q'.property (b.ne_zero 1) ℓ]
          exact ⟨T, mem_annihilatorSubspace_of_mem_symmetricSubspace q'.val hTsym hTann, rfl⟩
        have hT'mem : T' ∈ Submodule.span K {⨂ₜ[K] _ : ({q}ᶜ : Set ι), b.dualBasis 1} :=
          @ih ({q}ᶜ : Set ι) _ _ q' inferInstance hcard' T' ⟨hT'sym, hT'ann⟩
        rw [Submodule.mem_span_singleton] at hT'mem ⊢; rcases hT'mem with ⟨c, hT'c⟩
        exact ⟨c, by rw [← hsum, ← hT'c, TensorProduct.tmul_smul, map_smul,
          singleSlotInsertEquiv_self_tmul_tprod (f := fun _ : ι ↦ b.dualBasis 1)]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨tprod_const_mem_symmetricSubspace (b.dualBasis 1), tprod_mem_annihilatorSubspace ?_⟩
    rw [dualAnnihilator_submodule_eq_ker_eval ℓ hb₀ (b.ne_zero 0), LinearMap.mem_ker,
      Module.Dual.eval_apply, b.dualBasis_apply_self]; simp

/-- When `Module.finrank K W = 2` and `α ∈ ℓ.submodule.dualAnnihilator` is nonzero,
`symmetricSubspace ⊓ annihilatorSubspace` is spanned by `⨂ₜ[K] _ : ι, α`. -/
theorem symmetricSubspace_inf_annihilatorSubspace_eq_span [Finite ι] [DecidableEq ι]
    (hW : Module.finrank K W = 2) (q : ι) (ℓ : ℙ K W) {α : Module.Dual K W}
    (hα_mem : α ∈ ℓ.submodule.dualAnnihilator) (hα_ne : α ≠ 0) :
    symmetricSubspace K ι (Module.Dual K W) ⊓ annihilatorSubspace K (fun _ : ι ↦ W) q ℓ =
      Submodule.span K {⨂ₜ[K] _ : ι, α} := by
  cases nonempty_fintype ι
  obtain ⟨b, hb₀⟩ := Projectivization.exists_basis_fin_two_zero_eq_rep hW ℓ
  have hb₀_mem : b 0 ∈ ℓ.submodule := hb₀ ▸ ℓ.rep_mem_submodule
  rw [symmetricSubspace_inf_annihilatorSubspace_eq_span_dualBasis b q hb₀_mem]; apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    have hα0 : α (b 0) = 0 := by
      rwa [dualAnnihilator_submodule_eq_ker_eval ℓ hb₀_mem (b.ne_zero 0)] at hα_mem
    have hα_eq : α = α (b 1) • b.dualBasis 1 :=
      b.ext fun i ↦ Fin.cases (by simp [hα0]) (fun j ↦ Fin.cases (by simp) finZeroElim j) i
    have hc_ne : α (b 1) ≠ 0 := fun hc ↦ hα_ne (by rw [hα_eq, hc, zero_smul])
    have htprod :
        (⨂ₜ[K] _ : ι, α) = (α (b 1)) ^ (Fintype.card ι) • (⨂ₜ[K] _ : ι, b.dualBasis 1) := by
      conv_lhs => rw [hα_eq]
      rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, RingHom.id_apply]
    exact Submodule.mem_span_singleton.mpr
      ⟨((α (b 1)) ^ (Fintype.card ι))⁻¹, by rw [htprod, inv_smul_smul₀ (pow_ne_zero _ hc_ne)]⟩
  · rw [Submodule.span_singleton_le_iff_mem,
      ← symmetricSubspace_inf_annihilatorSubspace_eq_span_dualBasis b q hb₀_mem]
    exact ⟨tprod_const_mem_symmetricSubspace α, tprod_mem_annihilatorSubspace hα_mem⟩

/-- When `Module.finrank K W = 2`, `symmetricSubspace ⊓ annihilatorSubspace` has dimension `1`. -/
theorem finrank_symmetricSubspace_inf_annihilatorSubspace [Finite ι] [DecidableEq ι]
    (hW : Module.finrank K W = 2) (q : ι) (ℓ : ℙ K W) :
    Module.finrank K
        ↥(symmetricSubspace K ι (Module.Dual K W) ⊓ annihilatorSubspace K (fun _ : ι ↦ W) q ℓ) =
      1 := by
  cases nonempty_fintype ι
  obtain ⟨b, hb₀⟩ := Projectivization.exists_basis_fin_two_zero_eq_rep hW ℓ
  have hb₀_mem : b 0 ∈ ℓ.submodule := hb₀ ▸ ℓ.rep_mem_submodule
  rw [symmetricSubspace_inf_annihilatorSubspace_eq_span_dualBasis b q hb₀_mem]
  let t₁ : ⨂[K] _ : ι, Module.Dual K W := ⨂ₜ[K] _ : ι, b.dualBasis 1
  have ht₁ : dualDistrib t₁ (⨂ₜ[K] _ : ι, b 1) = 1 := by
    simp only [t₁, dualDistrib_apply, Module.Basis.dualBasis_apply_self, ↓reduceIte,
      Finset.prod_const_one]
  let e : K ≃ₗ[K] ↥(Submodule.span K {t₁}) :=
    { toFun c := ⟨c • t₁, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self t₁)⟩
      map_add' c₁ c₂ := Subtype.ext (add_smul c₁ c₂ t₁)
      map_smul' r c := Subtype.ext (mul_smul r c t₁)
      invFun x := dualDistrib x.val (⨂ₜ[K] _ : ι, b 1)
      left_inv c := by dsimp only; rw [map_smul, LinearMap.smul_apply, ht₁, smul_eq_mul, mul_one]
      right_inv x := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
        exact Subtype.ext (by
          dsimp only; rw [← hc, map_smul, LinearMap.smul_apply, ht₁, smul_eq_mul, mul_one]) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- Contracting `symmetricWeightTensor (b.dualBasis 0) (b.dualBasis 1) w` at `q` with `b 0` yields
the weight-`w` symmetric tensor on `{q}ᶜ`. -/
theorem contraction_symmetricWeightTensor [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Fin 2) K W) (q : ι) (w : ℕ) :
    contraction K (fun _ : ι ↦ W) q (b 0)
        (symmetricWeightTensor (ι := ι) (b.dualBasis 0) (b.dualBasis 1) w) =
      symmetricWeightTensor (ι := ({q}ᶜ : Set ι)) (b.dualBasis 0) (b.dualBasis 1) w := by
  simp only [symmetricWeightTensor, map_sum, contraction_tprod]
  have h0 : b.dualBasis 0 (b 0) = 1 := by simp
  have h1 : b.dualBasis 1 (b 0) = 0 := by simp [show (1 : Fin 2) ≠ 0 by decide]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset ι).powersetCard w) (fun s : Finset ι ↦ q ∈ s)]
  have hzero : ∑ x ∈ ((Finset.univ : Finset ι).powersetCard w).filter (fun s ↦ q ∈ s),
      (if q ∈ x then b.dualBasis 1 else b.dualBasis 0) (b 0) •
        (⨂ₜ[K] i : ({q}ᶜ : Set ι), if i.val ∈ x then b.dualBasis 1 else b.dualBasis 0) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      simp only [(Finset.mem_filter.mp hs).2, ↓reduceIte, h1, zero_smul]
  rw [hzero, zero_add, ← Finset.sum_powersetCard_compl_singleton q w]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hq : q ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
  simp only [hq, ↓reduceIte, h0, one_smul]; congr 1; ext ⟨i, hi⟩
  have hiff : i ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨i, hi⟩ : ({q}ᶜ : Set ι)) ∈ s :=
    ⟨fun h ↦ by rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, hj_mem, rfl⟩; exact hj_mem,
      fun h ↦ Finset.mem_map.mpr ⟨⟨i, hi⟩, h, rfl⟩⟩
  by_cases hmem : (⟨i, hi⟩ : ({q}ᶜ : Set ι)) ∈ s <;> simp [hmem, hiff]

private lemma range_symmetricWeightTensor_eq_image_contraction [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Fin 2) K W) (q : ι) :
    Set.range (symmetricWeightTensor (ι := ({q}ᶜ : Set ι)) (b.dualBasis 0) (b.dualBasis 1)) =
      (contraction K (fun _ : ι ↦ W) q (b 0)) ''
        Set.range (symmetricWeightTensor (ι := ι) (b.dualBasis 0) (b.dualBasis 1)) := by
  ext x; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and,
    contraction_symmetricWeightTensor b q]

/-- For a `2`-element basis `b` of `W`, `symmetricSubspace K ι (Module.Dual K W)` is spanned by
`symmetricWeightTensor (b.dualBasis 0) (b.dualBasis 1) w`. -/
theorem symmetricSubspace_eq_span_symmetricWeightTensor [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Fin 2) K W) :
    symmetricSubspace K ι (Module.Dual K W) =
      Submodule.span K
        (Set.range (symmetricWeightTensor (ι := ι) (b.dualBasis 0) (b.dualBasis 1))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr
    (by rintro _ ⟨w, rfl⟩; exact symmetricWeightTensor_mem_symmetricSubspace _ _ w))
  generalize hn : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn; intro T _
    rw [eq_smul_tprod_const_of_isEmpty (b.dualBasis 0) T, ← symmetricWeightTensor_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | succ n ih =>
    obtain ⟨q⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card ({q}ᶜ : Set ι) = n := by
      rw [Fintype.card_compl_set, Set.card_singleton, hn, Nat.add_sub_cancel]
    intro T hT
    have hT' := ih hcard' (contraction_mem_symmetricSubspace q (b 0) hT)
    rw [range_symmetricWeightTensor_eq_image_contraction b q, ← Submodule.map_span] at hT'
    rcases hT' with ⟨T₀, hT₀_mem, hT₀_eq⟩
    let ℓ : ℙ K W := Projectivization.mk K (b 0) (b.ne_zero 0)
    have hb₀_mem : b 0 ∈ ℓ.submodule := by
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self (b 0)
    have hdiff_ann : T - T₀ ∈ annihilatorSubspace K (fun _ : ι ↦ W) q ℓ := by
      rw [mem_annihilatorSubspace_iff hb₀_mem (b.ne_zero 0), map_sub, hT₀_eq, sub_self]
    have hT₀_sym : T₀ ∈ symmetricSubspace K ι (Module.Dual K W) :=
      Submodule.span_le.mpr
        (by rintro _ ⟨w, rfl⟩; exact symmetricWeightTensor_mem_symmetricSubspace _ _ w) hT₀_mem
    have hdiff_sym : T - T₀ ∈ symmetricSubspace K ι (Module.Dual K W) := by
      rw [sub_eq_add_neg, ← neg_one_smul K T₀]
      exact add_mem hT (Submodule.smul_mem _ (-1) hT₀_sym)
    have hdiff_mem : T - T₀ ∈ Submodule.span K {⨂ₜ[K] _ : ι, b.dualBasis 1} := by
      rw [← symmetricSubspace_inf_annihilatorSubspace_eq_span_dualBasis b q hb₀_mem]
      exact ⟨hdiff_sym, hdiff_ann⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff_mem
    have hT_eq : T = T₀ + c • symmetricWeightTensor (ι := ι)
        (b.dualBasis 0) (b.dualBasis 1) (Fintype.card ι) := by
      rw [symmetricWeightTensor_card, hc, add_sub_cancel]
    rw [hT_eq]
    exact add_mem hT₀_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fintype.card ι, rfl⟩))

/-- Surjectivity of `PiTensorProduct.symmetricContraction` at `q` along `b 0`. -/
theorem symmetricContraction_surjective [Finite ι] [DecidableEq ι]
    (b : Module.Basis (Fin 2) K W) (q : ι) :
    Function.Surjective (symmetricContraction (R := K) q (b 0)) := by
  cases nonempty_fintype ι; intro y
  have hy : y.val ∈ Submodule.span K (Set.range (symmetricWeightTensor (ι := ({q}ᶜ : Set ι))
      (b.dualBasis 0) (b.dualBasis 1))) := by
    rw [← symmetricSubspace_eq_span_symmetricWeightTensor b]; exact y.property
  rw [range_symmetricWeightTensor_eq_image_contraction b q, ← Submodule.map_span,
    ← symmetricSubspace_eq_span_symmetricWeightTensor b] at hy
  rcases hy with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- When `Module.finrank K W = 2` and `ι` is finite,
`Module.finrank K (symmetricSubspace K ι (Module.Dual K W)) = Fintype.card ι + 1`. -/
theorem finrank_symmetricSubspace [Fintype ι] (hW : Module.finrank K W = 2) :
    Module.finrank K (symmetricSubspace K ι (Module.Dual K W)) = Fintype.card ι + 1 := by
  classical
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) K W := Module.finBasisOfFinrankEq K W hW
  generalize hn : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    rw [symmetricSubspace_eq_top_of_subsingleton, finrank_top, finrank_piTensorProduct,
      Finset.univ_eq_empty, Finset.prod_empty, Nat.zero_add]
  | succ n ih =>
    obtain ⟨q⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card ({q}ᶜ : Set ι) = n := by
      rw [Fintype.card_compl_set, Set.card_singleton, hn, Nat.add_sub_cancel]
    let f := symmetricContraction (R := K) q (b 0)
    let D₁ := dualDistribEquiv (R := K) (M := fun _ : ι ↦ W)
    let D₂ := dualDistribEquiv (R := K) (M := fun _ : ({q}ᶜ : Set ι) ↦ W)
    let e₁ := (symmetricSubspace K ι (Module.Dual K W)).equivMapOfInjective
      D₁.toLinearMap D₁.injective
    let e₂ := (symmetricSubspace K ({q}ᶜ : Set ι) (Module.Dual K W)).equivMapOfInjective
      D₂.toLinearMap D₂.injective
    let g : ↥((symmetricSubspace K ι (Module.Dual K W)).map D₁.toLinearMap) →ₗ[K]
        ↥((symmetricSubspace K ({q}ᶜ : Set ι) (Module.Dual K W)).map D₂.toLinearMap) :=
      { toFun x := e₂ (f (e₁.symm x))
        map_add' x y := by rw [map_add, map_add, map_add]
        map_smul' c x := by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
    have hg_surj : Function.Surjective g :=
      e₂.surjective.comp ((symmetricContraction_surjective b q).comp e₁.symm.surjective)
    have hrange_g : Module.finrank K (LinearMap.range g) = n + 1 := by
      rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, ← e₂.finrank_eq, ih hcard']
    let ℓ : ℙ K W := Projectivization.mk K (b 0) (b.ne_zero 0)
    have hb₀_mem : b 0 ∈ ℓ.submodule := by
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self (b 0)
    have hker_eq : LinearMap.ker f = (annihilatorSubspace K (fun _ : ι ↦ W) q ℓ).comap
        (symmetricSubspace K ι (Module.Dual K W)).subtype := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff,
        ZeroMemClass.coe_zero, coe_symmetricContraction_apply,
        mem_annihilatorSubspace_iff hb₀_mem (b.ne_zero 0)]
    have hker_g : LinearMap.ker g = (LinearMap.ker f).map e₁.toLinearMap := by
      ext x
      simp only [g, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
        map_eq_zero_iff e₂ e₂.injective, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun hx ↦ ⟨e₁.symm x, hx, e₁.apply_symm_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e₁.symm_apply_apply]; exact hy⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (V := ↥((symmetricSubspace K ι (Module.Dual K W)).map D₁.toLinearMap))
      (V₂ := ↥((symmetricSubspace K ({q}ᶜ : Set ι) (Module.Dual K W)).map D₂.toLinearMap)) g
    rw [e₁.finrank_eq, ← hrn, hrange_g, hker_g, LinearEquiv.finrank_map_eq, hker_eq,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      finrank_symmetricSubspace_inf_annihilatorSubspace hW q ℓ]

/-- Swapping `0` and `1` on `⨂[K] _ : Fin 2, Module.Dual K W` transposes the `dualDistrib` pairing
against `x ⊗ₜ[K] y` under `finTwoEquiv.symm`. -/
theorem dualDistrib_reindex_swap_fin_two (T : ⨂[K] _ : Fin 2, Module.Dual K W) (x y : W) :
    dualDistrib (reindex K (fun _ : Fin 2 ↦ Module.Dual K W) (Equiv.swap 0 1) T)
        ((finTwoEquiv K (fun _ : Fin 2 ↦ W)).symm (x ⊗ₜ[K] y)) =
      dualDistrib T ((finTwoEquiv K (fun _ : Fin 2 ↦ W)).symm (y ⊗ₜ[K] x)) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, LinearMap.smul_apply, reindex_tprod, finTwoEquiv_symm_tmul,
      dualDistrib_apply, Fin.prod_univ_two, Fin.cases_zero, smul_eq_mul]
    have h0 : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := by decide
    have h1 : (Equiv.swap (0 : Fin 2) 1).symm 1 = 0 := by decide
    have hc0 : Fin.cases x (Fin.cases y finZeroElim) (1 : Fin 2) = y := rfl
    have hc1 : Fin.cases y (Fin.cases x finZeroElim) (1 : Fin 2) = x := rfl
    rw [h0, h1, hc0, hc1, mul_comm (f 1 x) (f 0 y)]
  | add T₁ T₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Pure tensors of nonzero vectors spanning identical lines factorwise span the same line. -/
theorem span_tprod_eq_of_span_eq [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] {v w : ∀ i, V i} (hv : ∀ i, v i ≠ 0) (hspan : ∀ i, (K ∙ v i) = K ∙ w i) :
    (K ∙ ⨂ₜ[K] i, v i) = K ∙ ⨂ₜ[K] i, w i := by
  cases nonempty_fintype ι
  have hex : ∀ i, ∃ c : K, c ≠ 0 ∧ c • w i = v i := fun i ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan i ▸ Submodule.mem_span_singleton_self (v i))
    exact ⟨c, fun h0 ↦ hv i (by simpa [h0] using hc.symm), hc⟩
  choose c hc_ne hc_eq using hex
  have htprod : (⨂ₜ[K] i, v i) = (∏ i, c i) • ⨂ₜ[K] i, w i := by
    simp_rw [← hc_eq]; rw [(tprod K).map_smul_univ]; simp only [RingHom.id_apply]
  rw [htprod]
  exact Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i)) _

end PiTensorProduct
end SymmetricTensorsField

/-! ### Within-block automorphisms, blockwise symmetric submodule, and block contractions -/

section BlockSymmetric
namespace PiTensorProduct

variable {κ : Type*}

/-- Bijection swapping the order of removing two distinct blocks `i ≠ j` from `Σ r : κ, δ r`. -/
def complSwapEquiv (δ : κ → Type*) {j i : κ} (hne : i ≠ j) :
    (Σ r : ({⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val) ≃
      (Σ r : ({⟨i, Set.mem_compl_singleton_iff.mpr hne⟩}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val) where
  toFun p := ⟨⟨⟨p.1.val.val, Set.mem_compl_singleton_iff.mpr fun h ↦
    Set.mem_compl_singleton_iff.mp p.1.property (Subtype.ext h)⟩,
    Set.mem_compl_singleton_iff.mpr fun h ↦
      Set.mem_compl_singleton_iff.mp p.1.val.property (congrArg Subtype.val h)⟩, p.2⟩
  invFun p := ⟨⟨⟨p.1.val.val, Set.mem_compl_singleton_iff.mpr fun h ↦
    Set.mem_compl_singleton_iff.mp p.1.property (Subtype.ext h)⟩,
    Set.mem_compl_singleton_iff.mpr fun h ↦
      Set.mem_compl_singleton_iff.mp p.1.val.property (congrArg Subtype.val h)⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application formula for `PiTensorProduct.complSwapEquiv`. -/
@[simp, grind =] theorem complSwapEquiv_apply {δ : κ → Type*} {j i : κ} (hne : i ≠ j)
    (p : Σ r : ({⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩}ᶜ : Set
        ({i}ᶜ : Set κ)), δ r.val.val) :
    complSwapEquiv δ hne p =
      ⟨⟨⟨p.1.val.val, Set.mem_compl_singleton_iff.mpr fun h ↦
        Set.mem_compl_singleton_iff.mp p.1.property (Subtype.ext h)⟩,
        Set.mem_compl_singleton_iff.mpr fun h ↦
          Set.mem_compl_singleton_iff.mp p.1.val.property (congrArg Subtype.val h)⟩, p.2⟩ := rfl

/-- Inverse application formula for `PiTensorProduct.complSwapEquiv`. -/
@[simp, grind =] theorem complSwapEquiv_symm_apply {δ : κ → Type*} {j i : κ} (hne : i ≠ j)
    (p : Σ r : ({⟨i, Set.mem_compl_singleton_iff.mpr hne⟩}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val) :
    (complSwapEquiv δ hne).symm p =
      ⟨⟨⟨p.1.val.val, Set.mem_compl_singleton_iff.mpr fun h ↦
        Set.mem_compl_singleton_iff.mp p.1.property (Subtype.ext h)⟩,
        Set.mem_compl_singleton_iff.mpr fun h ↦
          Set.mem_compl_singleton_iff.mp p.1.val.property (congrArg Subtype.val h)⟩, p.2⟩ := rfl

variable (R : Type*) [CommSemiring R] [DecidableEq κ] (δ : κ → Type*)

/-- Within-block slot linear automorphism permuting block `r` by `τ : Equiv.Perm (δ r)`. -/
noncomputable def sigmaBlockAut (M : κ → Type*) [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    (r : κ) (τ : Equiv.Perm (δ r)) :
    (⨂[R] p : (Σ b : κ, δ b), M p.1) ≃ₗ[R] ⨂[R] p : (Σ b : κ, δ b), M p.1 :=
  (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r).symm.trans
    ((TensorProduct.congr (reindex R (fun _ : δ r ↦ M r) τ) (LinearEquiv.refl R _)).trans
      (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r))

/-- Unfolding definition of `PiTensorProduct.sigmaBlockAut`. -/
theorem sigmaBlockAut_def (M : κ → Type*) [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    (r : κ) (τ : Equiv.Perm (δ r)) :
    sigmaBlockAut R δ M r τ =
      (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r).symm.trans
        ((TensorProduct.congr (reindex R (fun _ : δ r ↦ M r) τ) (LinearEquiv.refl R _)).trans
          (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r)) := rfl

variable {R δ}

/-- Action of `PiTensorProduct.sigmaBlockAut` on a block-`r` inserted elementary tensor. -/
@[simp, grind =] theorem sigmaBlockAut_blockInsertEquiv_self {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] (r : κ) (τ : Equiv.Perm (δ r))
    (x : ⨂[R] _ : δ r, M r) (y : ⨂[R] p : (Σ b : ({r}ᶜ : Set κ), δ b.val), M p.1.val) :
    sigmaBlockAut R δ M r τ (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r (x ⊗ₜ[R] y)) =
      blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r
        (reindex R (fun _ : δ r ↦ M r) τ x ⊗ₜ[R] y) := by simp [sigmaBlockAut]

/-- Action of `PiTensorProduct.sigmaBlockAut` on a pure tensor. -/
@[simp, grind =] theorem sigmaBlockAut_tprod {M : κ → Type*} [∀ r, AddCommMonoid (M r)]
    [∀ r, Module R (M r)] (r : κ) (τ : Equiv.Perm (δ r)) (f : ∀ p : (Σ b : κ, δ b), M p.1) :
    sigmaBlockAut R δ M r τ (⨂ₜ[R] p, f p) =
      blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) r
        ((⨂ₜ[R] i : δ r, f ⟨r, τ.symm i⟩) ⊗ₜ[R]
          (⨂ₜ[R] p : (Σ b : ({r}ᶜ : Set κ), δ b.val), f ⟨p.1.val, p.2⟩)) := by simp [sigmaBlockAut]

variable (R δ) in
/-- Blockwise symmetric submodule `S^δ M ≤ ⨂[R] p : Σ r : κ, δ r, M p.1` fixed by all
`PiTensorProduct.sigmaBlockAut R δ M r τ`. -/
noncomputable def blockSymmetricSubspace (M : κ → Type*)
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] :
    Submodule R (⨂[R] p : (Σ r : κ, δ r), M p.1) :=
  ⨅ (r : κ) (τ : Equiv.Perm (δ r)), (sigmaBlockAut R δ M r τ).toLinearMap.fixedSubmodule

variable (R δ) in
/-- Unfolding definition of `PiTensorProduct.blockSymmetricSubspace`. -/
theorem blockSymmetricSubspace_def (M : κ → Type*)
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] :
    blockSymmetricSubspace R δ M =
      ⨅ (r : κ) (τ : Equiv.Perm (δ r)), (sigmaBlockAut R δ M r τ).toLinearMap.fixedSubmodule := rfl

/-- Membership characterization of `PiTensorProduct.blockSymmetricSubspace`. -/
@[simp, grind =] theorem mem_blockSymmetricSubspace_iff {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] {T : ⨂[R] p : (Σ r : κ, δ r), M p.1} :
    T ∈ blockSymmetricSubspace R δ M ↔
      ∀ (r : κ) (τ : Equiv.Perm (δ r)), sigmaBlockAut R δ M r τ T = T := by
  simp [blockSymmetricSubspace, LinearMap.mem_fixedSubmodule_iff]

/-- Every block-constant pure tensor `⨂ₜ[R] p, m p.1` belongs to `blockSymmetricSubspace`. -/
theorem tprod_block_const_mem_blockSymmetricSubspace {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] (m : ∀ r : κ, M r) :
    (⨂ₜ[R] p : (Σ r : κ, δ r), m p.1) ∈ blockSymmetricSubspace R δ M :=
  mem_blockSymmetricSubspace_iff.mpr fun r τ ↦ by
    rw [sigmaBlockAut_tprod]
    exact blockInsertEquiv_self_tmul_tprod r (fun p : (Σ b : κ, δ b) ↦ m p.1)

/-- Pure-tensor evaluation of two-block insertion and splitting at distinct blocks `i ≠ j`. -/
theorem blockInsertEquiv_symm_blockInsertEquiv_tprod_of_ne {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] {j i : κ} (hne : i ≠ j)
    (w : ∀ p : (Σ b : κ, δ b), M p.1) :
    (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i
          ((⨂ₜ[R] q : δ i, w ⟨i, q⟩) ⊗ₜ[R]
            blockInsertEquiv R (fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
              ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩
              ((⨂ₜ[R] q : δ j, w ⟨j, q⟩) ⊗ₜ[R]
                (⨂ₜ[R] p : (Σ r : ({⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩}ᶜ :
                  Set ({i}ᶜ : Set κ)), δ r.val.val), w ⟨p.1.val.val, p.2⟩)))) =
      (⨂ₜ[R] q : δ j, w ⟨j, q⟩) ⊗ₜ[R]
        blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
          ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
          ((⨂ₜ[R] q : δ i, w ⟨i, q⟩) ⊗ₜ[R]
            reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)
              (⨂ₜ[R] p : (Σ r : ({⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩}ᶜ :
                Set ({i}ᶜ : Set κ)), δ r.val.val), w ⟨p.1.val.val, p.2⟩)) := by
  let j' : ({i}ᶜ : Set κ) := ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩
  let i' : ({j}ᶜ : Set κ) := ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
  have h1 := blockInsertEquiv_self_tmul_tprod (R := R)
    (W := fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val) j' (fun p ↦ w ⟨p.1.val, p.2⟩)
  have h2 := blockInsertEquiv_self_tmul_tprod (R := R)
    (W := fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val) i' (fun p ↦ w ⟨p.1.val, p.2⟩)
  have hre : (reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)
        (⨂ₜ[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), w ⟨p.1.val.val, p.2⟩) :
        ⨂[R] p : (Σ r : ({i'}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val), M p.1.val.val) =
      ⨂ₜ[R] p : (Σ r : ({i'}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val), w ⟨p.1.val.val, p.2⟩ :=
    reindex_tprod (complSwapEquiv δ hne) (fun p ↦ w ⟨p.1.val.val, p.2⟩)
  dsimp only [j', i'] at h1 h2 hre
  rw [h1, blockInsertEquiv_self_tmul_tprod, blockInsertEquiv_symm_tprod, hre, h2]

/-- Two-block insertion splitting identity at distinct blocks `i ≠ j`. -/
theorem blockInsertEquiv_symm_blockInsertEquiv_of_ne {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] {j i : κ} (hne : i ≠ j)
    (x : ⨂[R] _ : δ i, M i) (u : ⨂[R] _ : δ j, M j)
    (v : ⨂[R] p : (Σ r : ({⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩}ᶜ :
      Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val) :
    (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i
          (x ⊗ₜ[R] blockInsertEquiv R (fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
            ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩ (u ⊗ₜ[R] v))) =
      u ⊗ₜ[R]
        blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
          ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
          (x ⊗ₜ[R] reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne) v) := by
  let j' : ({i}ᶜ : Set κ) := ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩
  let i' : ({j}ᶜ : Set κ) := ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
  let Rswap : (⨂[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val) →ₗ[R]
      ⨂[R] p : (Σ r : ({i'}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val), M p.1.val.val :=
    (reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)).toLinearMap
  let E : (⨂[R] p : (Σ b : κ, δ b), M p.1) ≃ₗ[R]
      (⨂[R] _ : δ i, M i) ⊗[R] ((⨂[R] _ : δ j, M j) ⊗[R]
        (⨂[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val)) :=
    (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _)
        (blockInsertEquiv R (fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val) j').symm)
  let F : ((⨂[R] _ : δ i, M i) ⊗[R] ((⨂[R] _ : δ j, M j) ⊗[R]
        (⨂[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val))) →ₗ[R]
      (⨂[R] _ : δ j, M j) ⊗[R] (⨂[R] p : (Σ b : ({j}ᶜ : Set κ), δ b.val), M p.1.val) :=
    TensorProduct.map LinearMap.id
      ((blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val) i').toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id Rswap) ∘ₗ
      (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.comm R _ _).toLinearMap LinearMap.id ∘ₗ
      (TensorProduct.assoc R _ _ _).symm.toLinearMap
  have hcomp : (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm.toLinearMap ∘ₗ
      E.symm.toLinearMap ∘ₗ E.toLinearMap = F ∘ₗ E.toLinearMap := by
    ext w
    simp only [E, F, Rswap, i', j', LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      blockInsertEquiv_symm_tprod, TensorProduct.congr_tmul, TensorProduct.congr_symm,
      LinearEquiv.refl_symm, LinearEquiv.symm_symm, LinearEquiv.refl_apply,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.comm_tmul,
      LinearMap.id_apply, TensorProduct.assoc_tmul]
    exact blockInsertEquiv_symm_blockInsertEquiv_tprod_of_ne hne w
  have hz := LinearMap.congr_fun hcomp (E.symm (x ⊗ₜ[R] (u ⊗ₜ[R] v)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hz
  simp only [E, F, Rswap, i', j', LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    TensorProduct.congr_symm, LinearEquiv.refl_symm, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
    TensorProduct.comm_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul] at hz
  exact hz

/-- Action of `sigmaBlockAut` at block `j` on `blockInsertEquiv` at `i ≠ j`. -/
theorem sigmaBlockAut_blockInsertEquiv_of_ne {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] {j i : κ} (hne : i ≠ j) (τ : Equiv.Perm (δ j))
    (x : ⨂[R] _ : δ i, M i) (y : ⨂[R] p : (Σ b : ({i}ᶜ : Set κ), δ b.val), M p.1.val) :
    sigmaBlockAut R δ M j τ
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i (x ⊗ₜ[R] y)) =
      blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i
        (x ⊗ₜ[R] sigmaBlockAut R (fun b : ({i}ᶜ : Set κ) ↦ δ b.val) (fun b ↦ M b.val)
          ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩ τ y) := by
  let j' : ({i}ᶜ : Set κ) := ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩
  obtain ⟨z, rfl⟩ :=
    (blockInsertEquiv R (fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val) j').surjective y
  induction z with
  | tmul u v =>
    apply (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm.injective
    rw [sigmaBlockAut, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, sigmaBlockAut_blockInsertEquiv_self,
      blockInsertEquiv_symm_blockInsertEquiv_of_ne hne,
      blockInsertEquiv_symm_blockInsertEquiv_of_ne hne]; simp
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]

/-- `blockInsertEquiv` maps `x ⊗ₜ[R] y` into `blockSymmetricSubspace` whenever `x` is symmetric on
block `i` and `y` is blockwise symmetric on `{i}ᶜ`. -/
theorem blockInsertEquiv_mem_blockSymmetricSubspace {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)] (i : κ) {x : ⨂[R] _ : δ i, M i}
    (hx : x ∈ symmetricSubspace R (δ i) (M i))
    {y : ⨂[R] p : (Σ b : ({i}ᶜ : Set κ), δ b.val), M p.1.val}
    (hy : y ∈ blockSymmetricSubspace R (fun b : ({i}ᶜ : Set κ) ↦ δ b.val) (fun b ↦ M b.val)) :
    blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i (x ⊗ₜ[R] y) ∈
      blockSymmetricSubspace R δ M := by
  rw [mem_blockSymmetricSubspace_iff]; intro r τ
  by_cases hri : i = r
  · subst hri; rw [sigmaBlockAut_blockInsertEquiv_self, mem_symmetricSubspace_iff.mp hx τ]
  · rw [sigmaBlockAut_blockInsertEquiv_of_ne hri,
      mem_blockSymmetricSubspace_iff.mp hy ⟨r, Set.mem_compl_singleton_iff.mpr (Ne.symm hri)⟩ τ]

variable (R δ) in
/-- Block contraction linear map contracting block `j : κ` via `Φ : Module.Dual R (⨂[R] _, M j)`. -/
noncomputable def blockContraction (M : κ → Type*)
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    (j : κ) (Φ : Module.Dual R (⨂[R] _ : δ j, M j)) :
    (⨂[R] p : (Σ b : κ, δ b), M p.1) →ₗ[R] ⨂[R] p : (Σ b : ({j}ᶜ : Set κ), δ b.val), M p.1.val :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ TensorProduct.map Φ LinearMap.id ∘ₗ
    (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm.toLinearMap

variable (R δ) in
/-- Unfolding definition of `PiTensorProduct.blockContraction`. -/
theorem blockContraction_def (M : κ → Type*) [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    (j : κ) (Φ : Module.Dual R (⨂[R] _ : δ j, M j)) :
    blockContraction R δ M j Φ =
      (TensorProduct.lid R _).toLinearMap ∘ₗ TensorProduct.map Φ LinearMap.id ∘ₗ
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j).symm.toLinearMap := rfl

/-- Action of `PiTensorProduct.blockContraction` on a block-`j` inserted elementary tensor. -/
@[simp, grind =] theorem blockContraction_blockInsertEquiv_self {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    (j : κ) (Φ : Module.Dual R (⨂[R] _ : δ j, M j)) (x : ⨂[R] _ : δ j, M j)
    (y : ⨂[R] p : (Σ b : ({j}ᶜ : Set κ), δ b.val), M p.1.val) :
    blockContraction R δ M j Φ
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) j (x ⊗ₜ[R] y)) = Φ x • y := by
  simp [blockContraction]

/-- Action of `blockContraction` at block `j` on `blockInsertEquiv` at `i ≠ j`. -/
theorem blockContraction_blockInsertEquiv_of_ne {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    {j i : κ} (hne : i ≠ j) (Φ : Module.Dual R (⨂[R] _ : δ j, M j))
    (x : ⨂[R] _ : δ i, M i) (y : ⨂[R] p : (Σ b : ({i}ᶜ : Set κ), δ b.val), M p.1.val) :
    blockContraction R δ M j Φ
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i (x ⊗ₜ[R] y)) =
      blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
        ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
        (x ⊗ₜ[R] reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)
          (blockContraction R (fun b : ({i}ᶜ : Set κ) ↦ δ b.val) (fun b ↦ M b.val)
            ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩ Φ y)) := by
  let j' : ({i}ᶜ : Set κ) := ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩
  let i' : ({j}ᶜ : Set κ) := ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩
  let Rswap : (⨂[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val) →ₗ[R]
      ⨂[R] p : (Σ r : ({i'}ᶜ : Set ({j}ᶜ : Set κ)), δ r.val.val), M p.1.val.val :=
    (reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)).toLinearMap
  let E₂ : (⨂[R] p : (Σ b : ({i}ᶜ : Set κ), δ b.val), M p.1.val) ≃ₗ[R]
      (⨂[R] _ : δ j, M j) ⊗[R]
        (⨂[R] p : (Σ r : ({j'}ᶜ : Set ({i}ᶜ : Set κ)), δ r.val.val), M p.1.val.val) :=
    (blockInsertEquiv R (fun p : (Σ b : ({i}ᶜ : Set κ), δ b.val) ↦ M p.1.val) j').symm
  obtain ⟨z, rfl⟩ := E₂.symm.surjective y
  have hgoal :
      blockContraction R δ M j Φ
          (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i (x ⊗ₜ[R] E₂.symm z)) =
        blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val) i'
          (x ⊗ₜ[R] Rswap
            (blockContraction R (fun b : ({i}ᶜ : Set κ) ↦ δ b.val) (fun b ↦ M b.val) j' Φ
              (E₂.symm z))) := by
    induction z with
    | tmul u v =>
      dsimp only [E₂, LinearEquiv.symm_symm]
      rw [blockContraction_blockInsertEquiv_self, Rswap.map_smul, TensorProduct.tmul_smul, map_smul]
      simp only [blockContraction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [blockInsertEquiv_symm_blockInsertEquiv_of_ne hne]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]; rfl
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]
  exact hgoal

/-- Operator-level commutation of `blockContraction` at block `j` with `blockInsertEquiv` at
`i ≠ j`. -/
theorem blockContraction_comp_blockInsertEquiv_of_ne {M : κ → Type*}
    [∀ r, AddCommMonoid (M r)] [∀ r, Module R (M r)]
    {j i : κ} (hne : i ≠ j) (Φ : Module.Dual R (⨂[R] _ : δ j, M j)) :
    blockContraction R δ M j Φ ∘ₗ
        (blockInsertEquiv R (fun p : (Σ b : κ, δ b) ↦ M p.1) i).toLinearMap =
      (blockInsertEquiv R (fun p : (Σ b : ({j}ᶜ : Set κ), δ b.val) ↦ M p.1.val)
          ⟨i, Set.mem_compl_singleton_iff.mpr hne⟩).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((reindex R (fun p ↦ M p.1.val.val) (complSwapEquiv δ hne)).toLinearMap ∘ₗ
            blockContraction R (fun b : ({i}ᶜ : Set κ) ↦ δ b.val) (fun b ↦ M b.val)
              ⟨j, Set.mem_compl_singleton_iff.mpr hne.symm⟩ Φ) :=
  TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    blockContraction_blockInsertEquiv_of_ne hne Φ x y)

end PiTensorProduct
end BlockSymmetric

/-! ### Positive and negative witnesses for symmetric and blockwise symmetric submodules -/

section SymmetricWitnesses
namespace PiTensorProduct

variable {K : Type*} [Field K] {κ : Type*} [DecidableEq κ]

/-- For a `2`-element basis `b` of `W` over `K`, `⨂ₜ[K] i : Fin 2, b.dualBasis i` does not belong
to `symmetricSubspace K (Fin 2) (Module.Dual K W)`. -/
theorem not_mem_symmetricSubspace_tprod_of_basis {W : Type*} [AddCommGroup W] [Module K W]
    (b : Module.Basis (Fin 2) K W) :
    (⨂ₜ[K] i : Fin 2, b.dualBasis i) ∉ symmetricSubspace K (Fin 2) (Module.Dual K W) := by
  rw [mem_symmetricSubspace_iff]; intro h
  have heval := congrArg
    (fun T ↦ dualDistrib T ((finTwoEquiv K (fun _ : Fin 2 ↦ W)).symm (b 1 ⊗ₜ[K] b 0)))
    (h (Equiv.swap 0 1))
  rw [dualDistrib_reindex_swap_fin_two, finTwoEquiv_symm_tmul, finTwoEquiv_symm_tmul,
    dualDistrib_apply, dualDistrib_apply, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.cases_zero, Fin.cases_zero] at heval
  have hc0 : Fin.cases (b 0) (Fin.cases (b 1) finZeroElim) (1 : Fin 2) = b 1 := rfl
  have hc1 : Fin.cases (b 1) (Fin.cases (b 0) finZeroElim) (1 : Fin 2) = b 0 := rfl
  rw [hc0, hc1] at heval; simp [show (0 : Fin 2) ≠ 1 by decide] at heval

/-- Positive witness on `Fin 2 → K` for `PiTensorProduct.symmetricSubspace`. -/
theorem tprod_const_dualBasis_mem_symmetricSubspace_fin_two :
    (⨂ₜ[K] _ : Fin 2, (Pi.basisFun K (Fin 2)).dualBasis 0) ∈
      symmetricSubspace K (Fin 2) (Module.Dual K (Fin 2 → K)) :=
  tprod_const_mem_symmetricSubspace ((Pi.basisFun K (Fin 2)).dualBasis 0)

/-- Negative witness on `Fin 2 → K` for `PiTensorProduct.symmetricSubspace`. -/
theorem tprod_dualBasis_not_mem_symmetricSubspace_fin_two :
    (⨂ₜ[K] i : Fin 2, (Pi.basisFun K (Fin 2)).dualBasis i) ∉
      symmetricSubspace K (Fin 2) (Module.Dual K (Fin 2 → K)) :=
  not_mem_symmetricSubspace_tprod_of_basis (Pi.basisFun K (Fin 2))

/-- Inserting `⨂ₜ[K] i : Fin 2, b.dualBasis i` at block `r` with `y ≠ 0` yields a tensor outside
`blockSymmetricSubspace`. -/
theorem not_mem_blockSymmetricSubspace_of_basis {W : Type*} [AddCommGroup W] [Module K W]
    (b : Module.Basis (Fin 2) K W) (r : κ)
    {y : ⨂[K] _ : (Σ _ : ({r}ᶜ : Set κ), Fin 2), Module.Dual K W} (hy : y ≠ 0) :
    blockInsertEquiv K (fun _ : (Σ _ : κ, Fin 2) ↦ Module.Dual K W) r
        ((⨂ₜ[K] i : Fin 2, b.dualBasis i) ⊗ₜ[K] y) ∉
      blockSymmetricSubspace K (fun _ : κ ↦ Fin 2) (fun _ : κ ↦ Module.Dual K W) := by
  rw [mem_blockSymmetricSubspace_iff]; intro h
  have hr := h r (Equiv.swap 0 1); rw [sigmaBlockAut_blockInsertEquiv_self] at hr
  have hinj := (blockInsertEquiv K (fun _ : (Σ _ : κ, Fin 2) ↦ Module.Dual K W) r).injective hr
  let ψ : (⨂[K] _ : Fin 2, Module.Dual K W) →ₗ[K] K :=
    (dualDistrib (R := K) (M := fun _ : Fin 2 ↦ W)).flip
      ((finTwoEquiv K (fun _ : Fin 2 ↦ W)).symm (b 1 ⊗ₜ[K] b 0))
  have hmap := congrArg
    ((TensorProduct.lid K _).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id) hinj
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, ψ, LinearMap.flip_apply] at hmap
  rw [dualDistrib_reindex_swap_fin_two, finTwoEquiv_symm_tmul, finTwoEquiv_symm_tmul,
    dualDistrib_apply, dualDistrib_apply, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.cases_zero, Fin.cases_zero] at hmap
  have hc0 : Fin.cases (b 0) (Fin.cases (b 1) finZeroElim) (1 : Fin 2) = b 1 := rfl
  have hc1 : Fin.cases (b 1) (Fin.cases (b 0) finZeroElim) (1 : Fin 2) = b 0 := rfl
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [hc0, hc1] at hmap
  simp only [Module.Basis.dualBasis_apply_self, ↓reduceIte, hne, hne.symm, mul_one, mul_zero,
    one_smul, zero_smul] at hmap
  exact hy hmap

/-- Positive witness on `Fin 2 → K` for `PiTensorProduct.blockSymmetricSubspace`. -/
theorem tprod_const_dualBasis_mem_blockSymmetricSubspace_fin_two :
    (⨂ₜ[K] _ : (Σ _ : Fin 2, Fin 2), (Pi.basisFun K (Fin 2)).dualBasis 0) ∈
      blockSymmetricSubspace K (fun _ : Fin 2 ↦ Fin 2)
        (fun _ : Fin 2 ↦ Module.Dual K (Fin 2 → K)) :=
  tprod_block_const_mem_blockSymmetricSubspace fun _ : Fin 2 ↦ (Pi.basisFun K (Fin 2)).dualBasis 0

/-- Negative witness on `Fin 2 → K` for `PiTensorProduct.blockSymmetricSubspace`. -/
theorem blockInsertEquiv_tprod_dualBasis_not_mem_blockSymmetricSubspace_fin_two :
    blockInsertEquiv K (fun _ : (Σ _ : Fin 2, Fin 2) ↦ Module.Dual K (Fin 2 → K)) 0
        ((⨂ₜ[K] i : Fin 2, (Pi.basisFun K (Fin 2)).dualBasis i) ⊗ₜ[K]
          (⨂ₜ[K] _ : (Σ _ : ({0}ᶜ : Set (Fin 2)), Fin 2), (Pi.basisFun K (Fin 2)).dualBasis 0)) ∉
      blockSymmetricSubspace K (fun _ : Fin 2 ↦ Fin 2)
        (fun _ : Fin 2 ↦ Module.Dual K (Fin 2 → K)) :=
  not_mem_blockSymmetricSubspace_of_basis (Pi.basisFun K (Fin 2)) 0
    (tprod_ne_zero_pi_tensor_product fun _ ↦ (Pi.basisFun K (Fin 2)).dualBasis.ne_zero 0)

end PiTensorProduct
end SymmetricWitnesses
