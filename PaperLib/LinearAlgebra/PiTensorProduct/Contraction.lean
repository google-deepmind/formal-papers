module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Multilinear Slot Contractions, Projectivizations, and Slot Annihilator Subspaces

This module develops multilinear single-slot contraction operators, infinitude properties of
projectivizations over infinite division rings, and projective slot subspaces and slot annihilator
subspaces inside indexed tensor products `⨂[K] i, V i` and `⨂[K] i, Module.Dual K (V i)`:

1. Single-slot contraction maps `PiTensorProduct.contraction` (bundled linearly in the contracting
   vector as `PiTensorProduct.contractionLinear`), their pure-tensor and insertion evaluation rules,
   adjointness with `PiTensorProduct.singleSlotInsertEquiv` under `PiTensorProduct.dualDistrib`,
   expansion along a finite dual basis, and surjectivity for nonzero vectors over semifields with a
   projective slot module.
2. Representative membership (`Projectivization.rep_mem_submodule`), `2`-dimensional basis
   extension (`Projectivization.exists_basis_fin_two_zero_eq_rep`), and nontriviality/infinitude of
   projective spaces of rank at least `2` over division rings (`Projectivization.instInfinite`,
   `Projectivization.nontrivial_of_two_le_finrank`, `Projectivization.infinite_of_two_le_finrank`).
3. Projective slot subspaces `PiTensorProduct.slotSubspace` and slot annihilator subspaces
   `PiTensorProduct.annihilatorSubspace` attached to a slot `j : ι` and a projective line
   `ℓ : ℙ K (V j)`, their kernel characterizations via `PiTensorProduct.contraction`, pure-tensor
   span descriptions, duality preimage identity under `PiTensorProduct.dualDistrib`, dimension
   `2 ^ (Fintype.card ι - 1)` when all factors have dimension `2`, disjointness for distinct lines,
   contraction-image compatibility across distinct slots, and nontrivial positive/negative witnesses
   on `Fin 2 → K`.

## Main declarations

- `PiTensorProduct.contraction`, `PiTensorProduct.contraction_def`,
  `PiTensorProduct.contraction_singleSlotInsertEquiv_tmul`, `PiTensorProduct.contraction_tprod`,
  `PiTensorProduct.contractionLinear`, `PiTensorProduct.contractionLinear_def`,
  `PiTensorProduct.contractionLinear_apply`, `PiTensorProduct.contraction_zero`,
  `PiTensorProduct.contraction_add`, `PiTensorProduct.contraction_smul`: single-slot contraction
  maps and their linearity in the contracting vector.
- `PiTensorProduct.dualDistrib_contraction_apply`,
  `PiTensorProduct.sum_singleSlotInsertEquiv_dualBasis_tmul_contraction`,
  `PiTensorProduct.contraction_surjective`: duality adjointness, finite dual-basis expansion, and
  surjectivity of slot contractions.
- `Projectivization.rep_mem_submodule`, `Projectivization.instInfinite`,
  `Projectivization.nontrivial_of_two_le_finrank`, `Projectivization.infinite_of_two_le_finrank`,
  `Projectivization.exists_basis_fin_two_zero_eq_rep`: representative membership, infinitude, and
  `2`-dimensional basis extension in projective spaces.
- `PiTensorProduct.ker_lid_comp_map_eq_range_mapIncl`,
  `PiTensorProduct.dualAnnihilator_submodule_eq_ker_eval`, `PiTensorProduct.slotSubspace`,
  `PiTensorProduct.slotSubspace_def`, `PiTensorProduct.annihilatorSubspace`,
  `PiTensorProduct.annihilatorSubspace_def`: projective slot subspaces and slot annihilator
  subspaces.
- `PiTensorProduct.ker_contraction_eq_annihilatorSubspace`,
  `PiTensorProduct.ker_contraction_rep_eq_annihilatorSubspace`,
  `PiTensorProduct.ker_contraction_eq_annihilatorSubspace_mk`,
  `PiTensorProduct.ker_contraction_eq_ker_contraction_of_mem_submodule`,
  `PiTensorProduct.mem_annihilatorSubspace_iff`,
  `PiTensorProduct.mem_annihilatorSubspace_iff_contraction_rep`,
  `PiTensorProduct.tprod_mem_annihilatorSubspace`, `PiTensorProduct.mem_slotSubspace_iff`,
  `PiTensorProduct.slotSubspace_eq_span`, `PiTensorProduct.annihilatorSubspace_eq_span`,
  `PiTensorProduct.annihilatorSubspace_eq_comap_dualAnnihilator`,
  `PiTensorProduct.finrank_annihilatorSubspace_of_finrank_eq_two`,
  `PiTensorProduct.annihilatorSubspace_inf_eq_bot_of_ne`,
  `PiTensorProduct.map_contraction_annihilatorSubspace_of_ne`: kernel, membership, span, duality,
  dimension, disjointness, and contraction-image laws.
- `PiTensorProduct.exists_ne_zero_mem_slotSubspace_fin_two`,
  `PiTensorProduct.exists_notMem_slotSubspace_fin_two`,
  `PiTensorProduct.exists_ne_zero_mem_annihilatorSubspace_fin_two`,
  `PiTensorProduct.exists_notMem_annihilatorSubspace_fin_two`: `[Nontrivial]` positive and negative
  membership witnesses on `Fin 2 → K`.
-/

@[expose] public section

open scoped TensorProduct LinearAlgebra.Projectivization

/-! ### Multilinear slot contraction maps -/

section Contraction

namespace PiTensorProduct

variable (R : Type*) [CommSemiring R]
variable {ι : Type*} [DecidableEq ι] (V : ι → Type*)
variable [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- Single-slot contraction `R`-linear map
`(⨂[R] i, Module.Dual R (V i)) →ₗ[R] ⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i)` associated to
slot `j : ι` and vector `v : V j`, evaluating the `j`-th dual factor at `v` and scaling the
remaining tensor product. -/
noncomputable def contraction (j : ι) (v : V j) :
    (⨂[R] i, Module.Dual R (V i)) →ₗ[R] ⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i) :=
  (TensorProduct.lid R (⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i))).toLinearMap ∘ₗ
    TensorProduct.map (Module.Dual.eval R (V j) v) LinearMap.id ∘ₗ
    (singleSlotInsertEquiv R (fun i ↦ Module.Dual R (V i)) j).symm.toLinearMap

/-- Unfolding identity for `PiTensorProduct.contraction`. -/
theorem contraction_def (j : ι) (v : V j) :
    contraction R V j v =
      (TensorProduct.lid R (⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i))).toLinearMap ∘ₗ
        TensorProduct.map (Module.Dual.eval R (V j) v) LinearMap.id ∘ₗ
        (singleSlotInsertEquiv R (fun i ↦ Module.Dual R (V i)) j).symm.toLinearMap :=
  rfl

variable {R V}

/-- Compatibility of `PiTensorProduct.contraction` with `PiTensorProduct.singleSlotInsertEquiv`:
contracting `singleSlotInsertEquiv R _ j (α ⊗ₜ[R] T)` at `v` returns `α v • T`. -/
@[simp, grind =]
theorem contraction_singleSlotInsertEquiv_tmul (j : ι) (v : V j)
    (α : Module.Dual R (V j)) (T : ⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i)) :
    contraction R V j v (singleSlotInsertEquiv R (fun i ↦ Module.Dual R (V i)) j (α ⊗ₜ[R] T)) =
      α v • T := by
  simp [contraction]

/-- Action of `PiTensorProduct.contraction` on a pure tensor `⨂ₜ[R] i, f i`. -/
@[simp, grind =]
theorem contraction_tprod (j : ι) (v : V j) (f : ∀ i, Module.Dual R (V i)) :
    contraction R V j v (⨂ₜ[R] i, f i) = f j v • ⨂ₜ[R] i : ({j}ᶜ : Set ι), f i := by
  rw [← singleSlotInsertEquiv_self_tmul_tprod j f, contraction_singleSlotInsertEquiv_tmul]

variable (R V) in
/-- Bundled `R`-linear map `v ↦ contraction R V j v` from `V j` into linear maps out of
`⨂[R] i, Module.Dual R (V i)`. -/
noncomputable def contractionLinear (j : ι) :
    V j →ₗ[R]
      ((⨂[R] i, Module.Dual R (V i)) →ₗ[R] ⨂[R] i : ({j}ᶜ : Set ι), Module.Dual R (V i)) where
  toFun := contraction R V j
  map_add' v w := by
    ext f
    simp [add_smul]
  map_smul' c v := by
    ext f
    simp [mul_smul]

variable (R V) in
/-- Unfolding identity for the underlying function of `PiTensorProduct.contractionLinear`. -/
theorem contractionLinear_def (j : ι) :
    ⇑(contractionLinear R V j) = contraction R V j :=
  rfl

/-- Applying `PiTensorProduct.contractionLinear R V j` to `v` yields `contraction R V j v`. -/
@[simp, grind =]
theorem contractionLinear_apply (j : ι) (v : V j) :
    contractionLinear R V j v = contraction R V j v :=
  rfl

/-- Contracting at the zero vector `0 : V j` yields the zero linear map. -/
@[simp]
theorem contraction_zero (j : ι) :
    contraction R V j (0 : V j) = 0 :=
  map_zero (contractionLinear R V j)

/-- `PiTensorProduct.contraction` is additive in the contracting vector `v : V j`. -/
@[simp]
theorem contraction_add (j : ι) (v w : V j) :
    contraction R V j (v + w) = contraction R V j v + contraction R V j w :=
  map_add (contractionLinear R V j) v w

/-- `PiTensorProduct.contraction` is `R`-linear in the contracting vector `v : V j`. -/
@[simp]
theorem contraction_smul (j : ι) (c : R) (v : V j) :
    contraction R V j (c • v) = c • contraction R V j v :=
  map_smul (contractionLinear R V j) c v

/-- Adjointness of `PiTensorProduct.contraction` and `PiTensorProduct.singleSlotInsertEquiv` with
respect to `PiTensorProduct.dualDistrib` over a finite index type `ι`. -/
theorem dualDistrib_contraction_apply [Finite ι]
    (j : ι) (v : V j) (T : ⨂[R] i, Module.Dual R (V i))
    (w : ⨂[R] i : ({j}ᶜ : Set ι), V i) :
    dualDistrib (contraction R V j v T) w =
      dualDistrib T (singleSlotInsertEquiv R V j (v ⊗ₜ[R] w)) := by
  cases nonempty_fintype ι
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction w using PiTensorProduct.induction_on with
    | smul_tprod s m =>
      simp only [map_smul, LinearMap.smul_apply, contraction_tprod,
        singleSlotInsertEquiv_tmul_tprod, dualDistrib_apply, TensorProduct.tmul_smul, smul_eq_mul]
      rw [Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ f i (Function.subtypeNeLift j m v i)) j, Function.subtypeNeLift_compl_self]
      have hprod : (∏ i : { x // x ≠ j }, f i.val (Function.subtypeNeLift j m v i.val)) =
          ∏ i : ({j}ᶜ : Set ι), f i.val (m i) := by
        refine Finset.prod_equiv
          { toFun := fun i ↦ ⟨i.val, i.property⟩
            invFun := fun i ↦ ⟨i.val, i.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
          (fun _ ↦ by simp)
          (fun i _ ↦ by rw [Function.subtypeNeLift_compl_of_ne j m v i.val i.property]; rfl)
      rw [hprod]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Expansion of any tensor `T : ⨂[R] i, Module.Dual R (V i)` along a finite basis `b` of `V j` via
`PiTensorProduct.singleSlotInsertEquiv` and `PiTensorProduct.contraction`. -/
theorem sum_singleSlotInsertEquiv_dualBasis_tmul_contraction {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : ι) (b : Module.Basis κ R (V j)) (T : ⨂[R] i, Module.Dual R (V i)) :
    ∑ k : κ, singleSlotInsertEquiv R (fun i ↦ Module.Dual R (V i)) j
      (b.dualBasis k ⊗ₜ[R] contraction R V j (b k) T) = T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, TensorProduct.tmul_smul, ← Finset.smul_sum]
    congr 1
    simp only [contraction_tprod, TensorProduct.tmul_smul, map_smul,
      singleSlotInsertEquiv_tmul_tprod_restriction]
    have hsum : ∑ k : κ, (f j) (b k) • (⨂ₜ[R] i, Function.update f j (b.dualBasis k) i) =
        singleSlotInsertEquiv R (fun i ↦ Module.Dual R (V i)) j
          ((∑ k : κ, (f j) (b k) • b.dualBasis k) ⊗ₜ[R] (⨂ₜ[R] i : ({j}ᶜ : Set ι), f i)) := by
      rw [TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul, singleSlotInsertEquiv_tmul_tprod_restriction]
    rw [hsum, b.coe_dualBasis, b.sum_dual_apply_smul_coord, singleSlotInsertEquiv_self_tmul_tprod]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

end PiTensorProduct

end Contraction

section ContractionSurjective

namespace PiTensorProduct

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Semifield K]
variable {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]

/-- Over any semifield `K` where `V j` is projective, if `v : V j` is nonzero, then
`PiTensorProduct.contraction K V j v` admits a right inverse and is surjective. -/
theorem contraction_surjective {j : ι} [Module.Projective K (V j)] {v : V j} (hv : v ≠ 0) :
    Function.Surjective (contraction K V j v) := by
  obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one K hv
  intro T
  refine ⟨singleSlotInsertEquiv K (fun i ↦ Module.Dual K (V i)) j (α ⊗ₜ[K] T), ?_⟩
  rw [contraction_singleSlotInsertEquiv_tmul, hα, one_smul]

end PiTensorProduct

end ContractionSurjective

/-! ### Projectivization representatives and infinitude -/

namespace Projectivization

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- Every projective point representative `ℓ.rep` lies in the associated `1`-dimensional subspace
`ℓ.submodule`. -/
@[simp]
theorem rep_mem_submodule (ℓ : ℙ K W) : ℓ.rep ∈ ℓ.submodule := by
  rw [ℓ.submodule_eq]
  exact Submodule.mem_span_singleton_self ℓ.rep

/-- Over an infinite division ring `K`, any nontrivial projective space `ℙ K W` is infinite. -/
instance instInfinite [Infinite K] [Nontrivial (ℙ K W)] : Infinite (ℙ K W) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ K W)
  have hli : LinearIndependent K ![p.rep, q.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hpq
  have hne : ∀ t : K, p.rep + t • q.rep ≠ 0 := by
    intro t ht
    have h0 := (LinearIndependent.pair_iff.mp hli) 1 t (by simpa using ht)
    exact one_ne_zero h0.1
  refine Infinite.of_injective (fun t : K ↦ Projectivization.mk K (p.rep + t • q.rep) (hne t)) ?_
  intro t₁ t₂ ht
  rw [Projectivization.mk_eq_mk_iff] at ht
  rcases ht with ⟨c, hc⟩
  have heq : (c - 1 : K) • p.rep + (c * t₂ - t₁) • q.rep = 0 := by
    calc (c - 1 : K) • p.rep + (c * t₂ - t₁) • q.rep
      _ = (c : K) • (p.rep + t₂ • q.rep) - (p.rep + t₁ • q.rep) := by
          rw [sub_smul, one_smul, sub_smul, mul_smul, smul_add]
          abel
      _ = 0 := by rw [← Units.smul_def, hc, sub_self]
  obtain ⟨hc1, hct⟩ := (LinearIndependent.pair_iff.mp hli) (c - 1) (c * t₂ - t₁) heq
  have hc_one : (c : K) = 1 := sub_eq_zero.mp hc1
  rw [hc_one, one_mul, sub_eq_zero] at hct
  exact hct.symm

/-- If a vector space `W` over a division ring `K` satisfies `2 ≤ Module.finrank K W`, then its
projectivization `ℙ K W` is nontrivial. -/
theorem nontrivial_of_two_le_finrank (hW : 2 ≤ Module.finrank K W) :
    Nontrivial (ℙ K W) := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  let b : Module.Basis (Fin (Module.finrank K W)) K W := Module.finBasis K W
  let i₀ : Fin (Module.finrank K W) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank K W) := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  refine ⟨Projectivization.mk K (b i₀) (b.ne_zero i₀),
    Projectivization.mk K (b i₁) (b.ne_zero i₁), ?_⟩
  rw [Ne, Projectivization.mk_eq_mk_iff]
  rintro ⟨c, hc⟩
  have h0 : b.repr (c • b i₁) i₀ = b.repr (b i₀) i₀ := congrArg (fun x ↦ b.repr x i₀) hc
  simp [Units.smul_def, hi.symm] at h0

/-- Over an infinite division ring `K`, the projectivization `ℙ K W` of any vector space `W` with
`2 ≤ Module.finrank K W` is infinite. -/
theorem infinite_of_two_le_finrank [Infinite K] (hW : 2 ≤ Module.finrank K W) :
    Infinite (ℙ K W) := by
  have : Nontrivial (ℙ K W) := nontrivial_of_two_le_finrank hW
  infer_instance

/-- In a `2`-dimensional vector space `W` over a division ring `K`, every projective point
`ℓ : ℙ K W` extends its representative `ℓ.rep` to a basis `b : Module.Basis (Fin 2) K W` with
`b 0 = ℓ.rep`. -/
theorem exists_basis_fin_two_zero_eq_rep (hW : Module.finrank K W = 2) (ℓ : ℙ K W) :
    ∃ b : Module.Basis (Fin 2) K W, b 0 = ℓ.rep := by
  have : Nontrivial (ℙ K W) := nontrivial_of_two_le_finrank (by rw [hW])
  obtain ⟨ℓ₂, hne⟩ := exists_ne ℓ
  have hli : LinearIndependent K ![ℓ.rep, ℓ₂.rep] :=
    linearIndependent_pair_iff_ne.mpr hne.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW]),
    by simp [basisOfLinearIndependentOfCardEqFinrank]⟩

end Projectivization

/-! ### Slot subspaces and slot annihilator subspaces -/

namespace PiTensorProduct

section SlotSubspaces

variable {K : Type*} [Field K]
variable {ι : Type*}

/-- For a linear functional `f : Module.Dual K A` over a field `K` and any `K`-module `B`, the
kernel of `(TensorProduct.lid K B).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id` equals the
range of `TensorProduct.mapIncl (LinearMap.ker f) ⊤`. -/
theorem ker_lid_comp_map_eq_range_mapIncl {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (f : Module.Dual K A) :
    LinearMap.ker ((TensorProduct.lid K B).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) =
      LinearMap.range (TensorProduct.mapIncl (LinearMap.ker f) (⊤ : Submodule K B)) := by
  refine le_antisymm ?_ ?_
  · by_cases hf : f = 0
    · rintro z -
      have hker : LinearMap.ker f = ⊤ := by simp [hf]
      rw [hker]
      induction z with
      | tmul x y => exact ⟨⟨x, trivial⟩ ⊗ₜ[K] ⟨y, trivial⟩, rfl⟩
      | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂
    · obtain ⟨a, ha⟩ : ∃ a : A, f a ≠ 0 := by
        contrapose! hf
        ext x
        exact hf x
      let a₀ : A := (f a)⁻¹ • a
      have ha₀ : f a₀ = 1 := by simp [a₀, inv_mul_cancel₀ ha]
      let p : A →ₗ[K] LinearMap.ker f :=
        { toFun x := ⟨x - f x • a₀, by simp [LinearMap.mem_ker, ha₀]⟩
          map_add' x y := by ext; simp [add_smul]; abel
          map_smul' c x := by ext; simp [smul_sub, mul_smul] }
      have hp_id : ∀ z : A ⊗[K] B,
          z = TensorProduct.mapIncl (LinearMap.ker f) (⊤ : Submodule K B)
            (TensorProduct.map p Submodule.topEquiv.symm.toLinearMap z) +
            a₀ ⊗ₜ[K] (((TensorProduct.lid K B).toLinearMap ∘ₗ
              TensorProduct.map f LinearMap.id) z) := by
        intro z
        induction z with
        | tmul x y =>
          simp only [TensorProduct.map_tmul, TensorProduct.mapIncl, LinearMap.coe_comp,
            Function.comp_apply, Submodule.coe_subtype, LinearMap.id_coe, id_eq, p,
            LinearMap.coe_mk, AddHom.coe_mk, Submodule.topEquiv_symm_apply_coe,
            LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, TensorProduct.sub_tmul,
            TensorProduct.smul_tmul, sub_add_cancel]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add, map_add, map_add, TensorProduct.tmul_add, add_add_add_comm, ← hz₁, ← hz₂]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      rw [hp_id z, hz, TensorProduct.tmul_zero, add_zero]
      exact LinearMap.mem_range_self _ _
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    induction w with
    | tmul x y =>
      simp only [TensorProduct.mapIncl, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_coe, id_eq]
      rw [x.property, TensorProduct.zero_tmul, map_zero]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add, hw₁, hw₂, add_zero]

/-- For a nonzero vector `v ∈ ℓ.submodule` of a projective point `ℓ : ℙ K W`, the dual annihilator
`ℓ.submodule.dualAnnihilator` equals `LinearMap.ker (Module.Dual.eval K W v)`. -/
theorem dualAnnihilator_submodule_eq_ker_eval {W : Type*} [AddCommGroup W] [Module K W]
    (ℓ : ℙ K W) {v : W} (hv_mem : v ∈ ℓ.submodule) (hv_ne : v ≠ 0) :
    ℓ.submodule.dualAnnihilator = LinearMap.ker (Module.Dual.eval K W v) := by
  have hspan : K ∙ v = ℓ.submodule := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v ℓ.submodule).mpr hv_mem) ?_
    rw [finrank_span_singleton hv_ne, ℓ.finrank_submodule]
  ext α
  rw [← hspan, Submodule.mem_dualAnnihilator, LinearMap.mem_ker, Module.Dual.eval_apply]
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h w hw ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [map_smul, h, smul_zero]

variable [DecidableEq ι]
variable (K)
variable (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Projective slot subspace `Σ_{j, ℓ} ≤ ⨂[K] i, V i` for `j : ι` and `ℓ : ℙ K (V j)`, defined as
the image of `ℓ.submodule ⊗ ⊤` under `PiTensorProduct.singleSlotInsertEquiv`. -/
noncomputable def slotSubspace (j : ι) (ℓ : ℙ K (V j)) : Submodule K (⨂[K] i, V i) :=
  Submodule.map (singleSlotInsertEquiv K V j).toLinearMap
    (LinearMap.range (TensorProduct.mapIncl ℓ.submodule ⊤))

/-- Unfolding identity for `PiTensorProduct.slotSubspace`. -/
theorem slotSubspace_def (j : ι) (ℓ : ℙ K (V j)) :
    slotSubspace K V j ℓ =
      Submodule.map (singleSlotInsertEquiv K V j).toLinearMap
        (LinearMap.range (TensorProduct.mapIncl ℓ.submodule ⊤)) :=
  rfl

/-- Projective slot annihilator subspace `Σ_{j, ℓ}^0 ≤ ⨂[K] i, Module.Dual K (V i)` for `j : ι`
and `ℓ : ℙ K (V j)`, defined as the image of `ℓ.submodule.dualAnnihilator ⊗ ⊤` under
`PiTensorProduct.singleSlotInsertEquiv`. -/
noncomputable def annihilatorSubspace (j : ι) (ℓ : ℙ K (V j)) :
    Submodule K (⨂[K] i, Module.Dual K (V i)) :=
  Submodule.map (singleSlotInsertEquiv K (fun i ↦ Module.Dual K (V i)) j).toLinearMap
    (LinearMap.range (TensorProduct.mapIncl ℓ.submodule.dualAnnihilator ⊤))

/-- Unfolding identity for `PiTensorProduct.annihilatorSubspace`. -/
theorem annihilatorSubspace_def (j : ι) (ℓ : ℙ K (V j)) :
    annihilatorSubspace K V j ℓ =
      Submodule.map (singleSlotInsertEquiv K (fun i ↦ Module.Dual K (V i)) j).toLinearMap
        (LinearMap.range (TensorProduct.mapIncl ℓ.submodule.dualAnnihilator ⊤)) :=
  rfl

variable {K V}

/-- For any nonzero `v ∈ ℓ.submodule`, `LinearMap.ker (contraction K V j v)` equals
`annihilatorSubspace K V j ℓ`. -/
theorem ker_contraction_eq_annihilatorSubspace {j : ι} (ℓ : ℙ K (V j)) {v : V j}
    (hv_mem : v ∈ ℓ.submodule) (hv_ne : v ≠ 0) :
    LinearMap.ker (contraction K V j v) = annihilatorSubspace K V j ℓ := by
  have hker := ker_lid_comp_map_eq_range_mapIncl
    (B := ⨂[K] i : ({j}ᶜ : Set ι), Module.Dual K (V i)) (Module.Dual.eval K (V j) v)
  rw [← dualAnnihilator_submodule_eq_ker_eval ℓ hv_mem hv_ne] at hker
  ext T
  rw [LinearMap.mem_ker, contraction, ← LinearMap.comp_assoc, LinearMap.comp_apply,
    ← LinearMap.mem_ker, hker, annihilatorSubspace, Submodule.mem_map]
  refine ⟨fun h ↦ ⟨(singleSlotInsertEquiv K (fun i ↦ Module.Dual K (V i)) j).symm T, h,
    LinearEquiv.apply_symm_apply _ _⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  simpa using hw

/-- The kernel of `contraction K V j ℓ.rep` equals `annihilatorSubspace K V j ℓ`. -/
@[simp]
theorem ker_contraction_rep_eq_annihilatorSubspace (j : ι) (ℓ : ℙ K (V j)) :
    LinearMap.ker (contraction K V j ℓ.rep) = annihilatorSubspace K V j ℓ :=
  ker_contraction_eq_annihilatorSubspace ℓ ℓ.rep_mem_submodule ℓ.rep_ne_zero

/-- For any nonzero `v : V j`, `LinearMap.ker (contraction K V j v)` equals
`annihilatorSubspace K V j (Projectivization.mk K v hv)`. -/
theorem ker_contraction_eq_annihilatorSubspace_mk (j : ι) {v : V j} (hv : v ≠ 0) :
    LinearMap.ker (contraction K V j v) =
      annihilatorSubspace K V j (Projectivization.mk K v hv) := by
  refine ker_contraction_eq_annihilatorSubspace (Projectivization.mk K v hv) ?_ hv
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self v

/-- Independence of `LinearMap.ker (contraction K V j v)` from the choice of nonzero vector
`v ∈ ℓ.submodule`. -/
theorem ker_contraction_eq_ker_contraction_of_mem_submodule {j : ι} (ℓ : ℙ K (V j))
    {v w : V j} (hv_mem : v ∈ ℓ.submodule) (hv_ne : v ≠ 0)
    (hw_mem : w ∈ ℓ.submodule) (hw_ne : w ≠ 0) :
    LinearMap.ker (contraction K V j v) = LinearMap.ker (contraction K V j w) := by
  rw [ker_contraction_eq_annihilatorSubspace ℓ hv_mem hv_ne,
    ker_contraction_eq_annihilatorSubspace ℓ hw_mem hw_ne]

/-- Characterization of membership in `PiTensorProduct.annihilatorSubspace` via contraction against
any nonzero `v ∈ ℓ.submodule`. -/
theorem mem_annihilatorSubspace_iff {j : ι} {ℓ : ℙ K (V j)} {v : V j}
    (hv_mem : v ∈ ℓ.submodule) (hv_ne : v ≠ 0) {T : ⨂[K] i, Module.Dual K (V i)} :
    T ∈ annihilatorSubspace K V j ℓ ↔ contraction K V j v T = 0 := by
  rw [← ker_contraction_eq_annihilatorSubspace ℓ hv_mem hv_ne, LinearMap.mem_ker]

/-- Characterization of membership in `PiTensorProduct.annihilatorSubspace` via contraction against
`ℓ.rep`. -/
@[simp, grind =]
theorem mem_annihilatorSubspace_iff_contraction_rep {j : ι} {ℓ : ℙ K (V j)}
    {T : ⨂[K] i, Module.Dual K (V i)} :
    T ∈ annihilatorSubspace K V j ℓ ↔ contraction K V j ℓ.rep T = 0 := by
  rw [← ker_contraction_rep_eq_annihilatorSubspace, LinearMap.mem_ker]

/-- If `f j ∈ ℓ.submodule.dualAnnihilator`, then `⨂ₜ[K] i, f i ∈ annihilatorSubspace K V j ℓ`. -/
theorem tprod_mem_annihilatorSubspace {j : ι} {ℓ : ℙ K (V j)}
    {f : ∀ i, Module.Dual K (V i)} (hf : f j ∈ ℓ.submodule.dualAnnihilator) :
    (⨂ₜ[K] i, f i) ∈ annihilatorSubspace K V j ℓ := by
  rw [mem_annihilatorSubspace_iff_contraction_rep, contraction_tprod,
    (Submodule.mem_dualAnnihilator _).mp hf ℓ.rep ℓ.rep_mem_submodule, zero_smul]

/-- Characterization of membership in `PiTensorProduct.slotSubspace` via
`PiTensorProduct.singleSlotInsertEquiv` and `ℓ.rep`. -/
@[simp, grind =]
theorem mem_slotSubspace_iff {j : ι} {ℓ : ℙ K (V j)} {T : ⨂[K] i, V i} :
    T ∈ slotSubspace K V j ℓ ↔
      ∃ w : ⨂[K] i : ({j}ᶜ : Set ι), V i,
        singleSlotInsertEquiv K V j (ℓ.rep ⊗ₜ[K] w) = T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z with
    | tmul x y =>
      have hx : x.val ∈ K ∙ ℓ.rep := by
        rw [← ℓ.submodule_eq]
        exact x.property
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, hcx⟩
      refine ⟨c • y.val, ?_⟩
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype, ← hcx,
        TensorProduct.smul_tmul, LinearEquiv.coe_toLinearMap]
    | add z₁ z₂ hz₁ hz₂ =>
      rcases hz₁ with ⟨w₁, hw₁⟩
      rcases hz₂ with ⟨w₂, hw₂⟩
      refine ⟨w₁ + w₂, ?_⟩
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hw₁, hw₂]
  · rintro ⟨w, rfl⟩
    exact ⟨ℓ.rep ⊗ₜ[K] w, ⟨⟨ℓ.rep, ℓ.rep_mem_submodule⟩ ⊗ₜ[K] ⟨w, trivial⟩, rfl⟩, rfl⟩

/-- `PiTensorProduct.slotSubspace K V j ℓ` is spanned by pure tensors `⨂ₜ[K] i, m i` with
`m j ∈ ℓ.submodule`. -/
theorem slotSubspace_eq_span (j : ι) (ℓ : ℙ K (V j)) :
    slotSubspace K V j ℓ =
      Submodule.span K {t | ∃ m : ∀ i, V i, m j ∈ ℓ.submodule ∧ (⨂ₜ[K] i, m i) = t} := by
  refine le_antisymm ?_ ?_
  · intro T hT
    rcases mem_slotSubspace_iff.mp hT with ⟨w, rfl⟩
    clear hT
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [TensorProduct.tmul_smul, map_smul, singleSlotInsertEquiv_tmul_tprod]
      exact Submodule.smul_mem _ r
        (Submodule.subset_span ⟨Function.subtypeNeLift j m ℓ.rep,
          by rw [Function.subtypeNeLift_compl_self]; exact ℓ.rep_mem_submodule, rfl⟩)
    | add y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ hy₁ hy₂
  · rw [Submodule.span_le]
    rintro _ ⟨m, hmj, rfl⟩
    rw [ℓ.submodule_eq, Submodule.mem_span_singleton] at hmj
    rcases hmj with ⟨c, hcm⟩
    rw [SetLike.mem_coe, mem_slotSubspace_iff]
    refine ⟨c • ⨂ₜ[K] i : ({j}ᶜ : Set ι), m i, ?_⟩
    rw [← TensorProduct.smul_tmul, hcm, singleSlotInsertEquiv_self_tmul_tprod]

/-- `PiTensorProduct.annihilatorSubspace K V j ℓ` is spanned by pure tensors `⨂ₜ[K] i, f i` with
`f j ∈ ℓ.submodule.dualAnnihilator`. -/
theorem annihilatorSubspace_eq_span (j : ι) (ℓ : ℙ K (V j)) :
    annihilatorSubspace K V j ℓ =
      Submodule.span K {t | ∃ f : ∀ i, Module.Dual K (V i),
        f j ∈ ℓ.submodule.dualAnnihilator ∧ (⨂ₜ[K] i, f i) = t} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    induction w with
    | tmul x y =>
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap]
      induction (y : ⨂[K] i : ({j}ᶜ : Set ι), Module.Dual K (V i)) using
          PiTensorProduct.induction_on with
      | smul_tprod r m =>
        rw [TensorProduct.tmul_smul, map_smul, singleSlotInsertEquiv_tmul_tprod]
        refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
        exact ⟨Function.subtypeNeLift j m x.val,
          by rw [Function.subtypeNeLift_compl_self]; exact x.property, rfl⟩
      | add y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.tmul_add, map_add]
        exact Submodule.add_mem _ hy₁ hy₂
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hw₁ hw₂
  · rw [Submodule.span_le]
    rintro _ ⟨f, hfj, rfl⟩
    exact tprod_mem_annihilatorSubspace hfj

/-- Over a finite index type `ι` of finite-dimensional spaces `V i`, `annihilatorSubspace K V j ℓ`
is the preimage under `PiTensorProduct.dualDistrib` of `(slotSubspace K V j ℓ).dualAnnihilator`. -/
theorem annihilatorSubspace_eq_comap_dualAnnihilator [Finite ι] [∀ i, FiniteDimensional K (V i)]
    (j : ι) (ℓ : ℙ K (V j)) :
    annihilatorSubspace K V j ℓ =
      (slotSubspace K V j ℓ).dualAnnihilator.comap PiTensorProduct.dualDistrib := by
  ext T
  rw [mem_annihilatorSubspace_iff_contraction_rep, Submodule.mem_comap]
  simp_rw [Submodule.mem_dualAnnihilator, ← LinearMap.mem_ker, ← le_iff_mem_imp_mem]
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · rw [slotSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨m, hmj, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rw [ℓ.submodule_eq, Submodule.mem_span_singleton] at hmj
    rcases hmj with ⟨c, hcm⟩
    have hm_eq : (⨂ₜ[K] i, m i) =
        singleSlotInsertEquiv K V j ((c • ℓ.rep) ⊗ₜ[K] (⨂ₜ[K] i : ({j}ᶜ : Set ι), m i)) := by
      rw [hcm]
      exact (singleSlotInsertEquiv_self_tmul_tprod j m).symm
    rw [hm_eq, ← TensorProduct.smul_tmul', map_smul, map_smul,
      ← dualDistrib_contraction_apply j ℓ.rep T, hT, map_zero, LinearMap.zero_apply, smul_zero]
  · apply (dualDistribEquiv (R := K) (M := fun i : ({j}ᶜ : Set ι) ↦ V i)).injective
    rw [map_zero]
    ext m
    simp only [dualDistribEquiv, dualDistribEquivOfBasis, LinearEquiv.coe_ofLinearMap,
      LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    rw [dualDistrib_contraction_apply j ℓ.rep T]
    refine LinearMap.mem_ker.mp (hT ?_)
    rw [slotSubspace_eq_span]
    refine Submodule.subset_span ⟨Function.subtypeNeLift j m ℓ.rep, ?_, ?_⟩
    · rw [Function.subtypeNeLift_compl_self]
      exact ℓ.rep_mem_submodule
    · exact (singleSlotInsertEquiv_tmul_tprod j ℓ.rep m).symm

/-- When every factor `V i` has dimension `2`, `annihilatorSubspace K V j ℓ` has dimension
`2 ^ (Fintype.card ι - 1)`. -/
theorem finrank_annihilatorSubspace_of_finrank_eq_two [Fintype ι]
    (hV : ∀ i, Module.finrank K (V i) = 2) (j : ι) (ℓ : ℙ K (V j)) :
    Module.finrank K (annihilatorSubspace K V j ℓ) = 2 ^ (Fintype.card ι - 1) := by
  obtain ⟨b, hb₀⟩ := Projectivization.exists_basis_fin_two_zero_eq_rep (hV j) ℓ
  let e : (⨂[K] i : ({j}ᶜ : Set ι), Module.Dual K (V i)) ≃ₗ[K]
      ↥(annihilatorSubspace K V j ℓ) :=
    { toFun x := ⟨singleSlotInsertEquiv K (fun i ↦ Module.Dual K (V i)) j
        (b.dualBasis 1 ⊗ₜ[K] x), by
        rw [mem_annihilatorSubspace_iff_contraction_rep, ← hb₀,
          contraction_singleSlotInsertEquiv_tmul]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp [h10]⟩
      map_add' x y := by ext; simp [TensorProduct.tmul_add]
      map_smul' c x := by ext; simp [TensorProduct.tmul_smul]
      invFun T := contraction K V j (b 1) T.val
      left_inv x := by simp
      right_inv T := by
        ext
        have hT0 : contraction K V j (b 0) T.val = 0 :=
          hb₀.symm ▸ mem_annihilatorSubspace_iff_contraction_rep.mp T.property
        have hsum := sum_singleSlotInsertEquiv_dualBasis_tmul_contraction j b T.val
        rw [Fin.sum_univ_two, hT0, TensorProduct.tmul_zero, map_zero, zero_add] at hsum
        exact hsum }
  rw [← e.finrank_eq,
    finrank_piTensorProduct_dual_of_finrank_eq_two (fun i : ({j}ᶜ : Set ι) ↦ hV i.val),
    Fintype.card_compl_set, Set.card_singleton]

/-- For distinct lines `ℓ₁ ≠ ℓ₂` in `ℙ K (V j)` of a `2`-dimensional space `V j`, the annihilator
subspaces `annihilatorSubspace K V j ℓ₁` and `annihilatorSubspace K V j ℓ₂` intersect trivially. -/
theorem annihilatorSubspace_inf_eq_bot_of_ne {j : ι} (hj : Module.finrank K (V j) = 2)
    {ℓ₁ ℓ₂ : ℙ K (V j)} (hne : ℓ₁ ≠ ℓ₂) :
    annihilatorSubspace K V j ℓ₁ ⊓ annihilatorSubspace K V j ℓ₂ = ⊥ := by
  rw [eq_bot_iff]
  intro T hT
  rw [Submodule.mem_inf] at hT
  rcases hT with ⟨hT₁, hT₂⟩
  rw [mem_annihilatorSubspace_iff_contraction_rep] at hT₁ hT₂
  have hli : LinearIndependent K ![ℓ₁.rep, ℓ₂.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hne
  let b : Module.Basis (Fin 2) K (V j) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hj])
  have hb₀ : b 0 = ℓ₁.rep := by simp [b]
  have hb₁ : b 1 = ℓ₂.rep := by simp [b]
  rw [Submodule.mem_bot, ← sum_singleSlotInsertEquiv_dualBasis_tmul_contraction j b T,
    Fin.sum_univ_two, hb₀, hb₁, hT₁, hT₂]
  simp

/-- For distinct slots `j ≠ i` and any nonzero `v : V i`, `contraction K V i v` maps
`annihilatorSubspace K V j ℓ` onto the corresponding annihilator subspace on `{i}ᶜ`. -/
theorem map_contraction_annihilatorSubspace_of_ne {i j : ι} (hji : j ≠ i)
    {v : V i} (hv : v ≠ 0) (ℓ : ℙ K (V j)) :
    Submodule.map (contraction K V i v) (annihilatorSubspace K V j ℓ) =
      annihilatorSubspace K (fun r : ({i}ᶜ : Set ι) ↦ V r)
        (⟨j, Set.mem_compl_singleton_iff.mpr hji⟩ : ({i}ᶜ : Set ι)) ℓ := by
  rw [annihilatorSubspace_eq_span j ℓ,
    annihilatorSubspace_eq_span (V := fun r : ({i}ᶜ : Set ι) ↦ V r)
      (⟨j, Set.mem_compl_singleton_iff.mpr hji⟩ : ({i}ᶜ : Set ι)) ℓ,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨f, hfj, rfl⟩, rfl⟩
    rw [contraction_tprod]
    exact Submodule.smul_mem _ (f i v) (Submodule.subset_span ⟨fun r ↦ f r, hfj, rfl⟩)
  · rintro _ ⟨g, hgj, rfl⟩
    obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one K hv
    let g' : ∀ r : {r : ι // r ≠ i}, Module.Dual K (V r) :=
      fun r ↦ g ⟨r.val, Set.mem_compl_singleton_iff.mpr r.property⟩
    refine Submodule.subset_span ⟨_, ⟨Function.subtypeNeLift i g' α, ?_, rfl⟩, ?_⟩
    · rw [Function.subtypeNeLift_of_neq (M := fun r ↦ Module.Dual K (V r)) i g' α j hji]
      exact hgj
    · rw [contraction_tprod, Function.subtypeNeLift_self, hα, one_smul]
      congr 1
      funext r
      exact Function.subtypeNeLift_coe (M := fun r ↦ Module.Dual K (V r)) i g' α
        ⟨r.val, Set.mem_compl_singleton_iff.mp r.property⟩

end SlotSubspaces

/-! ### Nontrivial positive and negative witnesses on `Fin 2 → K` -/

section Witnesses

private lemma dualAnnihilator_proj_one_mk_e0 (K : Type*) [Field K]
    (he₀ : (![(1 : K), 0] : Fin 2 → K) ≠ 0) :
    (LinearMap.proj (R := K) (1 : Fin 2)) ∈
      (Projectivization.mk K (![(1 : K), 0] : Fin 2 → K) he₀).submodule.dualAnnihilator := by
  rw [Projectivization.submodule_mk, Submodule.mem_dualAnnihilator]
  rintro w hw
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  simp

/-- Positive witness on `Fin 2 → K` over any field `K`: there exist a projective line
`ℓ : ℙ K (Fin 2 → K)` and a nonzero tensor `T : ⨂[K] _ : Fin 2, (Fin 2 → K)` belonging to
`slotSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ`. -/
theorem exists_ne_zero_mem_slotSubspace_fin_two (K : Type*) [Field K] :
    ∃ (ℓ : ℙ K (Fin 2 → K)) (T : ⨂[K] _ : Fin 2, (Fin 2 → K)),
      T ≠ 0 ∧ T ∈ slotSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ := by
  have he₀ : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Projectivization.mk K ![(1 : K), 0] he₀, tprodConst K (Fin 2) ![(1 : K), 0],
    tprodConst_ne_zero he₀, ?_⟩
  rw [slotSubspace_eq_span]
  refine Submodule.subset_span ⟨fun _ ↦ ![(1 : K), 0], ?_, rfl⟩
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self _

/-- Negative witness on `Fin 2 → K` over any field `K`: there exist a projective line
`ℓ : ℙ K (Fin 2 → K)` and a tensor `T : ⨂[K] _ : Fin 2, (Fin 2 → K)` not belonging to
`slotSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ`. -/
theorem exists_notMem_slotSubspace_fin_two (K : Type*) [Field K] :
    ∃ (ℓ : ℙ K (Fin 2 → K)) (T : ⨂[K] _ : Fin 2, (Fin 2 → K)),
      T ∉ slotSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ := by
  have he₀ : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let ℓ₀ : ℙ K (Fin 2 → K) := Projectivization.mk K ![(1 : K), 0] he₀
  let α₁ : Module.Dual K (Fin 2 → K) := LinearMap.proj 1
  have hF_mem : (⨂ₜ[K] _ : Fin 2, α₁) ∈
      annihilatorSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ₀ :=
    tprod_mem_annihilatorSubspace (dualAnnihilator_proj_one_mk_e0 K he₀)
  rw [annihilatorSubspace_eq_comap_dualAnnihilator, Submodule.mem_comap,
    Submodule.mem_dualAnnihilator] at hF_mem
  refine ⟨ℓ₀, ⨂ₜ[K] _ : Fin 2, ![(0 : K), 1], fun hmem ↦ ?_⟩
  have hzero := hF_mem (⨂ₜ[K] _ : Fin 2, ![(0 : K), 1]) hmem
  rw [dualDistrib_apply] at hzero
  simp [α₁] at hzero

/-- Positive witness on `Fin 2 → K` over any field `K`: there exist a projective line
`ℓ : ℙ K (Fin 2 → K)` and a nonzero dual tensor `F` belonging to
`annihilatorSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ`. -/
theorem exists_ne_zero_mem_annihilatorSubspace_fin_two (K : Type*) [Field K] :
    ∃ (ℓ : ℙ K (Fin 2 → K)) (F : ⨂[K] _ : Fin 2, Module.Dual K (Fin 2 → K)),
      F ≠ 0 ∧ F ∈ annihilatorSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ := by
  have he₀ : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let α₁ : Module.Dual K (Fin 2 → K) := LinearMap.proj 1
  have hα₁_ne : α₁ ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa [α₁] using LinearMap.congr_fun h ![(0 : K), 1])
  exact ⟨Projectivization.mk K ![(1 : K), 0] he₀, ⨂ₜ[K] _ : Fin 2, α₁,
    tprod_ne_zero_pi_tensor_product fun _ ↦ hα₁_ne,
    tprod_mem_annihilatorSubspace (dualAnnihilator_proj_one_mk_e0 K he₀)⟩

/-- Negative witness on `Fin 2 → K` over any field `K`: there exist a projective line
`ℓ : ℙ K (Fin 2 → K)` and a dual tensor `F` not belonging to
`annihilatorSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ`. -/
theorem exists_notMem_annihilatorSubspace_fin_two (K : Type*) [Field K] :
    ∃ (ℓ : ℙ K (Fin 2 → K)) (F : ⨂[K] _ : Fin 2, Module.Dual K (Fin 2 → K)),
      F ∉ annihilatorSubspace K (fun _ : Fin 2 ↦ Fin 2 → K) 0 ℓ := by
  have he₀ : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let ℓ₀ : ℙ K (Fin 2 → K) := Projectivization.mk K ![(1 : K), 0] he₀
  let α₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  have hα₀_ne : α₀ ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa [α₀] using LinearMap.congr_fun h ![(1 : K), 0])
  have he₀_mem : (![(1 : K), 0] : Fin 2 → K) ∈ ℓ₀.submodule := by
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  refine ⟨ℓ₀, ⨂ₜ[K] _ : Fin 2, α₀, fun hmem ↦ ?_⟩
  rw [mem_annihilatorSubspace_iff he₀_mem he₀, contraction_tprod] at hmem
  have hα₀_e₀ : α₀ ![(1 : K), 0] = 1 := rfl
  rw [hα₀_e₀, one_smul] at hmem
  exact tprod_ne_zero_pi_tensor_product (fun _ : ({(0 : Fin 2)}ᶜ : Set (Fin 2)) ↦ hα₀_ne) hmem

end Witnesses

end PiTensorProduct
