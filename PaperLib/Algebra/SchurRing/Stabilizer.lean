module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.RepresentationTheory.Stabilizer
public import PaperLib.Algebra.SchurRing.BasicExt

/-!
# Schur Rings: Left Stabilizers of Finite Subsets and Group-Algebra Elements

This module develops the Schur-ring closure properties of left stabilizers in
`Algebra.SchurRing F G` over an arbitrary group `G` and field `F` (Wielandt 1964, Proposition 23.2;
Bastian--Brewer--Humphries--Misseldine--Thompson 2020), expressed over Mathlib's pointwise
stabilizer `MulAction.stabilizer G s` and the left-regular representation stabilizer
`(Representation.leftRegular F G).stabilizer α`:

* For any nonempty finite `A`-set `s : Set G` (or `S : Finset G`) in characteristic `0`, the left
  stabilizer `MulAction.stabilizer G s` is an `A`-subgroup
  (`Algebra.SchurRing.isASubgroup_stabilizer`, `Algebra.SchurRing.isASubgroup_stabilizer_finset`).
* For a simple quantity `simpleQuantity F S` over any nontrivial semiring `F`, the left-regular
  stabilizer `(Representation.leftRegular F G).stabilizer (simpleQuantity F S)` coincides with
  `MulAction.stabilizer G (S : Set G)` (`Algebra.SchurRing.stabilizer_leftRegular_simpleQuantity`).
* In characteristic `0`, for any element `α ∈ A`, the left-regular stabilizer
  `(Representation.leftRegular F G).stabilizer α` is an `A`-subgroup
  (`Algebra.SchurRing.isASubgroup_stabilizer_leftRegular`).

## Main declarations

* `Algebra.SchurRing.map_mulLeft_eq_self_of_mem_stabilizer`,
  `Algebra.SchurRing.isASubgroup_stabilizer`,
  `Algebra.SchurRing.isASubgroup_stabilizer_finset`
* `Algebra.SchurRing.stabilizer_leftRegular_simpleQuantity`,
  `Algebra.SchurRing.isASubgroup_stabilizer_leftRegular`

## References

* Gang Chen, Jiawei He, Zhiman Wu, *Schur rings over infinite dihedral group*, arXiv:2305.08608
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Algebra.SchurRing

section SetStabilizer

variable {G : Type*} [Group G]

/-- Left multiplication by an element of `MulAction.stabilizer G (S : Set G)` permutes `S`. -/
theorem map_mulLeft_eq_self_of_mem_stabilizer {S : Finset G} {g : G}
    (hg : g ∈ MulAction.stabilizer G (S : Set G)) :
    S.map (Equiv.mulLeft g).toEmbedding = S := by
  apply Finset.coe_injective
  simpa only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft, ← Set.image_smul,
    smul_eq_mul] using MulAction.mem_stabilizer_iff.mp hg

/-- Over a field `F` of characteristic `0`, the left stabilizer `MulAction.stabilizer G s` of any
nonempty finite `A`-set `s` is an `A`-subgroup. -/
theorem isASubgroup_stabilizer {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F G) {s : Set G} (hne : s.Nonempty) (hfin : s.Finite) (hs : A.IsASet s) :
    A.IsASubgroup (MulAction.stabilizer G s) := by
  classical
  let S : Finset G := hfin.toFinset
  have hS_coe : (S : Set G) = s := hfin.coe_toFinset
  have hS_ne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hS : A.IsASet (S : Set G) := hS_coe.symm ▸ hs
  let σ : MonoidAlgebra F G := simpleQuantity F S
  let τ : MonoidAlgebra F G := invMap σ
  have hσ : σ ∈ A := (A.isASet_finset_iff_simpleQuantity_mem S).mp hS
  have hτ : τ ∈ A := A.invMap_mem hσ
  have hστ : σ * τ ∈ A := A.mul_mem hσ hτ
  have hcoeff : ∀ g : G,
      (σ * τ).coeff g = ((S.filter fun x ↦ g * x ∈ S).card : F) := by
    intro g
    rw [show τ = simpleQuantity F (dual S) from invMap_simpleQuantity S, simpleQuantity_mul_coeff]
    congr 1
    refine Finset.card_bij (fun p _ ↦ p.2⁻¹) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, mem_dual] at hp
      refine Finset.mem_filter.mpr ⟨hp.1.2, ?_⟩
      have huv : g * v⁻¹ = u := by
        calc g * v⁻¹ = (u * v) * v⁻¹ := by rw [hp.2]
          _ = u := mul_inv_cancel_right u v
      exact huv ▸ hp.1.1
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hv
      rw [Finset.mem_filter] at hp₁ hp₂
      have hv_eq : v₁ = v₂ := inv_inj.mp hv
      have hu_eq : u₁ = u₂ := mul_right_cancel (hp₁.2.trans (hv_eq ▸ hp₂.2.symm))
      exact Prod.ext hu_eq hv_eq
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(g * x, x⁻¹), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx.2, by simpa using hx.1⟩, mul_inv_cancel_right g x⟩,
        inv_inv x⟩
  have hset_eq : (MulAction.stabilizer G s : Set G) =
      {g : G | (σ * τ).coeff g = (S.card : F)} := by
    ext g
    rw [SetLike.mem_coe, ← hS_coe, MulAction.mem_stabilizer_set' S.finite_toSet]
    simp only [Finset.mem_coe, smul_eq_mul, Set.mem_ofPred_eq, hcoeff g, Nat.cast_inj]
    constructor
    · intro hg
      have hfilt : S.filter (fun x ↦ g * x ∈ S) = S := Finset.filter_eq_self.mpr fun x hx ↦ hg hx
      rw [hfilt]
    · intro hcard x hx
      have hfilt : S.filter (fun x ↦ g * x ∈ S) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      exact Finset.filter_eq_self.mp hfilt x hx
  have hcard_ne : (S.card : F) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  rw [isASubgroup_def, hset_eq]
  exact A.isASet_coeff_eq hστ hcard_ne

/-- Over a field `F` of characteristic `0`, the left stabilizer `MulAction.stabilizer G S` of any
nonempty finite `A`-set `S : Finset G` is an `A`-subgroup. -/
theorem isASubgroup_stabilizer_finset {F : Type*} [Field F] [CharZero F] [DecidableEq G]
    (A : SchurRing F G) {S : Finset G} (hne : S.Nonempty) (hS : A.IsASet (S : Set G)) :
    A.IsASubgroup (MulAction.stabilizer G S) := by
  rw [← MulAction.stabilizer_coe_finset]
  exact A.isASubgroup_stabilizer (Finset.coe_nonempty.mpr hne) S.finite_toSet hS

end SetStabilizer

section LeftRegularStabilizer

private lemma mem_stabilizer_leftRegular_iff_forall_coeff {F G : Type*} [Semiring F] [Group G]
    {α : MonoidAlgebra F G} {g : G} :
    g ∈ (Representation.leftRegular F G).stabilizer α ↔ ∀ x : G, α.coeff (g * x) = α.coeff x := by
  rw [← Subgroup.inv_mem_iff, Representation.mem_stabilizer, MonoidAlgebra.ext_iff,
    DFunLike.ext_iff]
  simp only [Representation.leftRegular, Representation.coeff_ofMulAction, inv_inv, smul_eq_mul]

/-- For a simple quantity `simpleQuantity F S`, the left-regular stabilizer
`(Representation.leftRegular F G).stabilizer (simpleQuantity F S)` coincides with
`MulAction.stabilizer G (S : Set G)`. -/
theorem stabilizer_leftRegular_simpleQuantity {F G : Type*} [Semiring F] [Nontrivial F] [Group G]
    (S : Finset G) :
    (Representation.leftRegular F G).stabilizer (simpleQuantity F S) =
      MulAction.stabilizer G (S : Set G) := by
  classical
  ext g
  rw [mem_stabilizer_leftRegular_iff_forall_coeff, MulAction.mem_stabilizer_set]
  constructor
  · intro h x
    simp only [smul_eq_mul, Finset.mem_coe]
    have hcoeff := h x
    by_cases hx : x ∈ S
    · rw [coeff_simpleQuantity_of_mem hx] at hcoeff
      refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
      by_contra hnot
      rw [coeff_simpleQuantity_of_notMem hnot] at hcoeff
      exact zero_ne_one hcoeff
    · rw [coeff_simpleQuantity_of_notMem hx] at hcoeff
      refine ⟨fun hgx ↦ ?_, fun hx' ↦ absurd hx' hx⟩
      rw [coeff_simpleQuantity_of_mem hgx] at hcoeff
      exact absurd hcoeff one_ne_zero
  · intro hg x
    have hiff : g * x ∈ S ↔ x ∈ S := by simpa [smul_eq_mul] using hg x
    simp only [coeff_simpleQuantity, hiff]

private lemma mem_finset_inf_subgroup {G ι : Type*} [Group G]
    (s : Finset ι) (H : ι → Subgroup G) (g : G) :
    g ∈ s.inf H ↔ ∀ i ∈ s, g ∈ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Subgroup.mem_inf, ih]
    exact ⟨fun ⟨ha', hs'⟩ i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ ha') (hs' i),
      fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩

private lemma isASubgroup_finset_inf {F G ι : Type*} [Field F] [Group G]
    (A : SchurRing F G) (s : Finset ι) (H : ι → Subgroup G)
    (hH : ∀ i ∈ s, A.IsASubgroup (H i)) :
    A.IsASubgroup (s.inf H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact A.isASubgroup_inf (hH a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Over a field `F` of characteristic `0`, the left-regular stabilizer
`(Representation.leftRegular F G).stabilizer α` of any element `α ∈ A` is an `A`-subgroup. -/
theorem isASubgroup_stabilizer_leftRegular {F G : Type*} [Field F] [CharZero F] [Group G]
    (A : SchurRing F G) {α : MonoidAlgebra F G} (hα : α ∈ A) :
    A.IsASubgroup ((Representation.leftRegular F G).stabilizer α) := by
  classical
  let V : Finset F := α.coeff.support.image α.coeff
  let S (c : F) : Finset G := α.coeff.support.filter fun x ↦ α.coeff x = c
  have hEq : (Representation.leftRegular F G).stabilizer α =
      V.inf fun c ↦ MulAction.stabilizer G (S c : Set G) := by
    ext g
    rw [mem_stabilizer_leftRegular_iff_forall_coeff, mem_finset_inf_subgroup]
    constructor
    · intro hg c hcV
      rw [MulAction.mem_stabilizer_set' (S c).finite_toSet]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hcoeff : α.coeff (g * x) = c := (hg x).trans hx.2
      have hc0 : c ≠ 0 := by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcV
        exact Finsupp.mem_support_iff.mp hy
      exact Finset.mem_coe.mpr <|
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hcoeff ▸ hc0), hcoeff⟩
    · intro hg x
      by_cases hx0 : α.coeff x = 0
      · by_contra hne
        let c : F := α.coeff (g * x)
        have hc0 : c ≠ 0 := by rw [hx0] at hne; exact hne
        have hcV : c ∈ V :=
          Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hc0)
        have hg_inv : g⁻¹ ∈ MulAction.stabilizer G (S c : Set G) :=
          (MulAction.stabilizer G (S c : Set G)).inv_mem (hg c hcV)
        have hgx_mem : g * x ∈ (S c : Set G) :=
          Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc0, rfl⟩
        have hx_mem : x ∈ S c := by
          have hmem := (MulAction.mem_stabilizer_set' (S c).finite_toSet).mp hg_inv hgx_mem
          simpa [smul_eq_mul] using hmem
        exact hc0 ((Finset.mem_filter.mp hx_mem).2.symm.trans hx0)
      · have hcV : α.coeff x ∈ V :=
          Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hx0)
        have hx_mem : x ∈ (S (α.coeff x) : Set G) :=
          Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hx0, rfl⟩
        have hgx_mem : g * x ∈ S (α.coeff x) :=
          (MulAction.mem_stabilizer_set' (S (α.coeff x)).finite_toSet).mp
            (hg (α.coeff x) hcV) hx_mem
        exact (Finset.mem_filter.mp hgx_mem).2
  rw [hEq]
  refine isASubgroup_finset_inf A V (fun c ↦ MulAction.stabilizer G (S c : Set G)) fun c hcV ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcV
  have hy0 : α.coeff y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hne : (S (α.coeff y) : Set G).Nonempty :=
    ⟨y, Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hSet_eq : (S (α.coeff y) : Set G) = {x : G | α.coeff x = α.coeff y} := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy0, h⟩⟩
  have hASet : A.IsASet (S (α.coeff y) : Set G) := by
    rw [hSet_eq]
    exact A.isASet_coeff_eq hα hy0
  exact A.isASubgroup_stabilizer hne (S (α.coeff y)).finite_toSet hASet

end LeftRegularStabilizer

end Algebra.SchurRing

end
