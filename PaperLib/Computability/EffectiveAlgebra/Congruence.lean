module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Computability.RE

/-!
# Effective Congruences, Computably Enumerable Closure, and Mal'cev Quotient Realization

Coset congruence complexity on computable algebraic structures, computably enumerable closure
under algebraic generation, homomorphism kernel/image complexity, computable sections of
surjective maps, Mal'cev's effective quotient realization and first isomorphism theorems, and
converse decidability obstructions with nontrivial separation witnesses.

## Main declarations

- Coset congruences: `IsComputableModule.isComputableAddGroup`,
  `Subgroup.computablePred_inv_mul_mem_iff`, `Subgroup.rePred_inv_mul_mem_iff`,
  `Subgroup.computablePred_leftRel_iff`, `Subgroup.rePred_leftRel_iff`,
  `AddSubgroup.computablePred_sub_mem_iff`, `AddSubgroup.rePred_sub_mem_iff`,
  `AddSubgroup.computablePred_leftRel_iff`, `AddSubgroup.rePred_leftRel_iff`,
  `Ideal.computablePred_sub_mem_iff`, `Ideal.rePred_sub_mem_iff`,
  `TwoSidedIdeal.computablePred_sub_mem_iff`, `TwoSidedIdeal.rePred_sub_mem_iff`,
  `TwoSidedIdeal.computablePred_ringCon_iff`, `TwoSidedIdeal.rePred_ringCon_iff`,
  `Submodule.computablePred_sub_mem_iff`, `Submodule.rePred_sub_mem_iff`,
  `Submodule.computablePred_quotientRel_iff`, `Submodule.rePred_quotientRel_iff`.
- C.e. generation, kernels/images, and sections: `Submonoid.rePred_closure`,
  `AddSubmonoid.rePred_closure`, `Subgroup.rePred_closure`, `AddSubgroup.rePred_closure`,
  `Subgroup.rePred_normalClosure`, `Submodule.rePred_span`, `Ideal.rePred_span`,
  `TwoSidedIdeal.rePred_span` (`_of_finite`), `MonoidHom.computablePred_mem_ker`,
  `MonoidHom.rePred_mem_range`, `AddMonoidHom.computablePred_mem_ker`,
  `AddMonoidHom.rePred_mem_range`, `RingHom.computablePred_mem_ker`, `RingHom.rePred_mem_range`,
  `RingHom.rePred_mem_rangeS`, `LinearMap.computablePred_mem_ker`, `LinearMap.rePred_mem_range`,
  `Computable.surjectiveSection`, `Computable.exists_computable_rightInverse_of_surjective`.
- Mal'cev quotients, first isomorphism theorems, and obstructions: `Setoid.malcevTransversal`,
  `Setoid.malcevSection`, `Setoid.malcevSection_eq_iff`, `Setoid.malcevDenumerable`,
  `Setoid.malcevPrimcodable`, `Setoid.computable_malcevSection`,
  `Setoid.computable_mk_malcevPrimcodable`, `Subgroup.malcevSection`, `AddSubgroup.malcevSection`,
  `Submodule.malcevSection`, `Ideal.malcevSection`, `Subgroup.isComputableGroup_quotient`,
  `AddSubgroup.isComputableAddGroup_quotient`, `Ideal.isComputableRing_quotient`,
  `Submodule.isComputableAddGroup_quotient`, `Submodule.isComputableModule_quotient`,
  `QuotientGroup.computable_quotientKerEquivOfSurjective`,
  `QuotientAddGroup.computable_quotientKerEquivOfSurjective`,
  `RingHom.computable_quotientKerEquivOfSurjective`,
  `LinearMap.computable_quotKerEquivOfSurjective`,
  `computablePred_of_computable_quotient_factor`,
  `Setoid.computablePred_iff_exists_primcodable_computable_mk`,
  `Subgroup.computablePred_iff_exists_primcodable_computable_mk`,
  `AddSubgroup.computablePred_iff_exists_primcodable_computable_mk`,
  `Ideal.computablePred_iff_exists_primcodable_computable_mk`,
  `Submodule.computablePred_iff_exists_primcodable_computable_mk`,
  `exists_ideal_int_finite_nontrivial_isComputableRing_quotient`,
  `exists_submodule_int_prod_infinite_denumerable_isComputableModule_quotient`,
  `exists_setoid_int_rePred_not_computablePred`,
  `exists_submodule_int_rat_rePred_span_not_computablePred`.
-/

public section
open Encodable

/-! ### Module Additive-Group Bridge and Coset Congruence Equivalences -/

/-- Every computable module `M` over a unital ring `R` is a computable additive group. -/
theorem IsComputableModule.isComputableAddGroup (R M : Type*) [Primcodable R] [Primcodable M]
    [Ring R] [AddCommGroup M] [Module R M] [IsComputableModule R M] : IsComputableAddGroup M :=
  have _ : IsComputableAddMonoid M := IsComputableModule.isComputableAddMonoid R M
  isComputableAddGroup_iff.mpr
    ⟨computable₂_add, ((Computable.const (-1 : R)).smul Computable.id).of_eq (neg_one_smul R)⟩

private lemma computablePred_rel_mem_iff {α : Type*} [Primcodable α] {δ : α × α → α}
    (hδ : Computable δ) {ι : α → α × α} (hι : Computable ι) (hret : ∀ a, δ (ι a) = a) (S : Set α) :
    ComputablePred (fun p : α × α ↦ δ p ∈ S) ↔ ComputablePred (· ∈ S) :=
  ⟨fun h ↦ ComputablePred.computable_of_manyOneReducible ⟨ι, hι, fun a ↦ by simp [hret a]⟩ h,
    fun h ↦ ComputablePred.computable_of_manyOneReducible ⟨δ, hδ, fun _ ↦ Iff.rfl⟩ h⟩

private lemma rePred_rel_mem_iff {α : Type*} [Primcodable α] {δ : α × α → α} (hδ : Computable δ)
    {ι : α → α × α} (hι : Computable ι) (hret : ∀ a, δ (ι a) = a) (S : Set α) :
    REPred (fun p : α × α ↦ δ p ∈ S) ↔ REPred (· ∈ S) :=
  ⟨fun h ↦ (PaperLib.REPred.preimage hι h).of_eq fun a ↦ by simp [hret a],
    fun h ↦ PaperLib.REPred.preimage hδ h⟩

private lemma iff_congr_computablePred {α : Type*} [Primcodable α] {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : ComputablePred p ↔ ComputablePred q :=
  ⟨fun hp ↦ hp.of_eq h, fun hq ↦ hq.of_eq fun x ↦ (h x).symm⟩

private lemma iff_congr_rePred {α : Type*} [Primcodable α] {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    REPred p ↔ REPred q := ⟨fun hp ↦ hp.of_eq h, fun hq ↦ hq.of_eq fun x ↦ (h x).symm⟩

namespace Subgroup
variable {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] (H : Subgroup G)
/-- In `[IsComputableGroup G]`, `(x, y) ↦ x⁻¹ * y ∈ H` is computable iff `H` is computable. -/
theorem computablePred_inv_mul_mem_iff :
    ComputablePred (fun p : G × G ↦ p.1⁻¹ * p.2 ∈ H) ↔ ComputablePred (· ∈ H) :=
  computablePred_rel_mem_iff (Computable.fst.inv.mul Computable.snd)
    ((Computable.const (1 : G)).pair Computable.id) (fun g ↦ by simp) H

/-- In `[IsComputableGroup G]`, `(x, y) ↦ x⁻¹ * y ∈ H` is c.e. iff `H` is c.e. -/
theorem rePred_inv_mul_mem_iff : REPred (fun p : G × G ↦ p.1⁻¹ * p.2 ∈ H) ↔ REPred (· ∈ H) :=
  rePred_rel_mem_iff (Computable.fst.inv.mul Computable.snd)
    ((Computable.const (1 : G)).pair Computable.id) (fun g ↦ by simp) H

/-- `QuotientGroup.leftRel H` is computable on `G × G` iff `H` is computable. -/
theorem computablePred_leftRel_iff :
    ComputablePred (fun p : G × G ↦ (QuotientGroup.leftRel H) p.1 p.2) ↔ ComputablePred (· ∈ H) :=
  (iff_congr_computablePred fun _ ↦ QuotientGroup.leftRel_apply).trans
    H.computablePred_inv_mul_mem_iff

/-- `QuotientGroup.leftRel H` is computably enumerable on `G × G` iff `H` is c.e. -/
theorem rePred_leftRel_iff :
    REPred (fun p : G × G ↦ (QuotientGroup.leftRel H) p.1 p.2) ↔ REPred (· ∈ H) :=
  (iff_congr_rePred fun _ ↦ QuotientGroup.leftRel_apply).trans H.rePred_inv_mul_mem_iff
end Subgroup

namespace AddSubgroup
variable {A : Type*} [Primcodable A] [AddGroup A] [IsComputableAddGroup A] (B : AddSubgroup A)
/-- In `[IsComputableAddGroup A]`, `(x, y) ↦ x - y ∈ B` is computable iff `B` is computable. -/
theorem computablePred_sub_mem_iff :
    ComputablePred (fun p : A × A ↦ p.1 - p.2 ∈ B) ↔ ComputablePred (· ∈ B) :=
  computablePred_rel_mem_iff (Computable.fst.sub Computable.snd)
    (Computable.id.pair (Computable.const (0 : A))) (fun a ↦ by simp) B

/-- In `[IsComputableAddGroup A]`, `(x, y) ↦ x - y ∈ B` is c.e. iff `B` is c.e. -/
theorem rePred_sub_mem_iff : REPred (fun p : A × A ↦ p.1 - p.2 ∈ B) ↔ REPred (· ∈ B) :=
  rePred_rel_mem_iff (Computable.fst.sub Computable.snd)
    (Computable.id.pair (Computable.const (0 : A))) (fun a ↦ by simp) B

/-- `QuotientAddGroup.leftRel B` is computable on `A × A` iff `B` is computable. -/
theorem computablePred_leftRel_iff :
    ComputablePred (fun p : A × A ↦ (QuotientAddGroup.leftRel B) p.1 p.2) ↔
      ComputablePred (· ∈ B) :=
  (iff_congr_computablePred fun _ ↦ QuotientAddGroup.leftRel_apply).trans
    (computablePred_rel_mem_iff (Computable.fst.neg.add Computable.snd)
      ((Computable.const (0 : A)).pair Computable.id) (fun a ↦ by simp) B)

/-- `QuotientAddGroup.leftRel B` is computably enumerable on `A × A` iff `B` is c.e. -/
theorem rePred_leftRel_iff :
    REPred (fun p : A × A ↦ (QuotientAddGroup.leftRel B) p.1 p.2) ↔ REPred (· ∈ B) :=
  (iff_congr_rePred fun _ ↦ QuotientAddGroup.leftRel_apply).trans
    (rePred_rel_mem_iff (Computable.fst.neg.add Computable.snd)
      ((Computable.const (0 : A)).pair Computable.id) (fun a ↦ by simp) B)
end AddSubgroup

namespace Ideal
variable {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R] (I : Ideal R)
/-- In `[IsComputableRing R]`, `(x, y) ↦ x - y ∈ I` is computable iff `I` is computable. -/
theorem computablePred_sub_mem_iff :
    ComputablePred (fun p : R × R ↦ p.1 - p.2 ∈ I) ↔ ComputablePred (· ∈ I) :=
  I.toAddSubgroup.computablePred_sub_mem_iff

/-- In `[IsComputableRing R]`, `(x, y) ↦ x - y ∈ I` is c.e. iff `I` is c.e. -/
theorem rePred_sub_mem_iff : REPred (fun p : R × R ↦ p.1 - p.2 ∈ I) ↔ REPred (· ∈ I) :=
  I.toAddSubgroup.rePred_sub_mem_iff
end Ideal

namespace TwoSidedIdeal
variable {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R] (I : TwoSidedIdeal R)
/-- In `[IsComputableRing R]`, `(x, y) ↦ x - y ∈ I` is computable iff `I` is computable. -/
theorem computablePred_sub_mem_iff :
    ComputablePred (fun p : R × R ↦ p.1 - p.2 ∈ I) ↔ ComputablePred (· ∈ I) :=
  I.asIdeal.computablePred_sub_mem_iff

/-- In `[IsComputableRing R]`, `(x, y) ↦ x - y ∈ I` is c.e. iff `I` is c.e. -/
theorem rePred_sub_mem_iff : REPred (fun p : R × R ↦ p.1 - p.2 ∈ I) ↔ REPred (· ∈ I) :=
  I.asIdeal.rePred_sub_mem_iff

/-- `I.ringCon` is computable on `R × R` iff `I` is computable. -/
theorem computablePred_ringCon_iff :
    ComputablePred (fun p : R × R ↦ I.ringCon p.1 p.2) ↔ ComputablePred (· ∈ I) :=
  (iff_congr_computablePred fun (p : R × R) ↦ I.rel_iff p.1 p.2).trans I.computablePred_sub_mem_iff

/-- `I.ringCon` is computably enumerable on `R × R` iff `I` is c.e. -/
theorem rePred_ringCon_iff : REPred (fun p : R × R ↦ I.ringCon p.1 p.2) ↔ REPred (· ∈ I) :=
  (iff_congr_rePred fun (p : R × R) ↦ I.rel_iff p.1 p.2).trans I.rePred_sub_mem_iff
end TwoSidedIdeal

namespace Submodule
variable {R M : Type*} [Primcodable R] [Ring R] [Primcodable M] [AddCommGroup M] [Module R M]
  [IsComputableModule R M] (P : Submodule R M)
/-- In `[IsComputableModule R M]`, `(x, y) ↦ x - y ∈ P` is computable iff `P` is computable. -/
theorem computablePred_sub_mem_iff :
    ComputablePred (fun p : M × M ↦ p.1 - p.2 ∈ P) ↔ ComputablePred (· ∈ P) :=
  have _ : IsComputableAddGroup M := IsComputableModule.isComputableAddGroup R M
  P.toAddSubgroup.computablePred_sub_mem_iff

/-- In `[IsComputableModule R M]`, `(x, y) ↦ x - y ∈ P` is c.e. iff `P` is c.e. -/
theorem rePred_sub_mem_iff : REPred (fun p : M × M ↦ p.1 - p.2 ∈ P) ↔ REPred (· ∈ P) :=
  have _ : IsComputableAddGroup M := IsComputableModule.isComputableAddGroup R M
  P.toAddSubgroup.rePred_sub_mem_iff

/-- `P.quotientRel` is computable on `M × M` iff `P` is computable. -/
theorem computablePred_quotientRel_iff :
    ComputablePred (fun p : M × M ↦ P.quotientRel p.1 p.2) ↔ ComputablePred (· ∈ P) :=
  (iff_congr_computablePred fun _ ↦ P.quotientRel_def).trans P.computablePred_sub_mem_iff

/-- `P.quotientRel` is computably enumerable on `M × M` iff `P` is c.e. -/
theorem rePred_quotientRel_iff : REPred (fun p : M × M ↦ P.quotientRel p.1 p.2) ↔ REPred (· ∈ P) :=
  (iff_congr_rePred fun _ ↦ P.quotientRel_def).trans P.rePred_sub_mem_iff
end Submodule

/-! ### Computably Enumerable Algebraic Generation, Kernels/Images, and Computable Sections -/

/-- In `[IsComputableMonoid M]`, `Submonoid.closure S` is c.e. for any c.e. subset `S`. -/
theorem Submonoid.rePred_closure {M : Type*} [Primcodable M] [Monoid M] [IsComputableMonoid M]
    {S : Set M} (hS : REPred (· ∈ S)) : REPred (· ∈ Submonoid.closure S) := by
  refine (PaperLib.REPred.image
    (PaperLib.REPred.forall_mem_list Computable.id (PaperLib.REPred.preimage Computable.snd hS))
    computable_list_prod).of_eq fun m ↦ ?_
  rw [← SetLike.mem_coe, Submonoid.closure_eq_image_prod]; rfl

/-- Every finitely generated submonoid of `[IsComputableMonoid M]` is c.e. -/
theorem Submonoid.rePred_closure_of_finite {M : Type*} [Primcodable M] [Monoid M]
    [IsComputableMonoid M] {S : Set M} (hS : S.Finite) : REPred (· ∈ Submonoid.closure S) :=
  Submonoid.rePred_closure (PaperLib.REPred.finite hS)

/-- In `[IsComputableAddMonoid A]`, `AddSubmonoid.closure S` is c.e. for any c.e. `S`. -/
theorem AddSubmonoid.rePred_closure {A : Type*} [Primcodable A] [AddMonoid A]
    [IsComputableAddMonoid A] {S : Set A} (hS : REPred (· ∈ S)) :
    REPred (· ∈ AddSubmonoid.closure S) := by
  refine (PaperLib.REPred.image
    (PaperLib.REPred.forall_mem_list Computable.id (PaperLib.REPred.preimage Computable.snd hS))
    computable_list_sum).of_eq fun a ↦ ?_
  rw [← SetLike.mem_coe, AddSubmonoid.closure_eq_image_sum]; rfl

/-- Every finitely generated additive submonoid of `[IsComputableAddMonoid A]` is c.e. -/
theorem AddSubmonoid.rePred_closure_of_finite {A : Type*} [Primcodable A] [AddMonoid A]
    [IsComputableAddMonoid A] {S : Set A} (hS : S.Finite) : REPred (· ∈ AddSubmonoid.closure S) :=
  AddSubmonoid.rePred_closure (PaperLib.REPred.finite hS)

/-- In `[IsComputableGroup G]`, `Subgroup.closure S` is c.e. for any c.e. subset `S`. -/
theorem Subgroup.rePred_closure {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G]
    {S : Set G} (hS : REPred (· ∈ S)) : REPred (· ∈ Subgroup.closure S) := by
  open scoped Pointwise in
  have hinv : REPred (· ∈ S⁻¹) :=
    (PaperLib.REPred.preimage computable_inv hS).of_eq fun _ ↦ Set.mem_inv.symm
  refine (Submonoid.rePred_closure (S := S ∪ S⁻¹)
    ((hS.or hinv).of_eq fun _ ↦ (Set.mem_union _ _ _).symm)).of_eq fun g ↦ ?_
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid]

/-- Every finitely generated subgroup of `[IsComputableGroup G]` is c.e. -/
theorem Subgroup.rePred_closure_of_finite {G : Type*} [Primcodable G] [Group G]
    [IsComputableGroup G] {S : Set G} (hS : S.Finite) : REPred (· ∈ Subgroup.closure S) :=
  Subgroup.rePred_closure (PaperLib.REPred.finite hS)

/-- In `[IsComputableAddGroup A]`, `AddSubgroup.closure S` is c.e. for any c.e. `S`. -/
theorem AddSubgroup.rePred_closure {A : Type*} [Primcodable A] [AddGroup A]
    [IsComputableAddGroup A] {S : Set A} (hS : REPred (· ∈ S)) :
    REPred (· ∈ AddSubgroup.closure S) := by
  open scoped Pointwise in
  have hneg : REPred (· ∈ -S) :=
    (PaperLib.REPred.preimage computable_neg hS).of_eq fun _ ↦ Set.mem_neg.symm
  refine (AddSubmonoid.rePred_closure (S := S ∪ -S)
    ((hS.or hneg).of_eq fun _ ↦ (Set.mem_union _ _ _).symm)).of_eq fun a ↦ ?_
  rw [← AddSubgroup.mem_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid]

/-- Every finitely generated additive subgroup of `[IsComputableAddGroup A]` is c.e. -/
theorem AddSubgroup.rePred_closure_of_finite {A : Type*} [Primcodable A] [AddGroup A]
    [IsComputableAddGroup A] {S : Set A} (hS : S.Finite) : REPred (· ∈ AddSubgroup.closure S) :=
  AddSubgroup.rePred_closure (PaperLib.REPred.finite hS)

/-- In `[IsComputableGroup G]`, `Subgroup.normalClosure S` is c.e. for any c.e. subset `S`. -/
theorem Subgroup.rePred_normalClosure {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G]
    {S : Set G} (hS : REPred (· ∈ S)) : REPred (· ∈ Subgroup.normalClosure S) := by
  refine Subgroup.rePred_closure
    ((PaperLib.REPred.image (PaperLib.REPred.preimage Computable.snd hS)
      (Computable.fst.conj Computable.snd)).of_eq fun h ↦ ?_)
  rw [Group.mem_conjugatesOfSet_iff]
  exact ⟨fun ⟨⟨g, s⟩, hs, hgs⟩ ↦ ⟨s, hs, isConj_iff.mpr ⟨g, hgs⟩⟩,
    fun ⟨s, hs, hc⟩ ↦ let ⟨g, hg⟩ := isConj_iff.mp hc; ⟨(g, s), hs, hg⟩⟩

/-- In `[IsComputableGroup G]`, `Subgroup.normalClosure S` is c.e. for finite `S`. -/
theorem Subgroup.rePred_normalClosure_of_finite {G : Type*} [Primcodable G] [Group G]
    [IsComputableGroup G] {S : Set G} (hS : S.Finite) : REPred (· ∈ Subgroup.normalClosure S) :=
  Subgroup.rePred_normalClosure (PaperLib.REPred.finite hS)

/-- In `[IsComputableModule R M]`, `Submodule.span R S` is c.e. for any c.e. subset `S`. -/
theorem Submodule.rePred_span {R M : Type*} [Primcodable R] [Semiring R] [Primcodable M]
    [AddCommMonoid M] [Module R M] [IsComputableModule R M] {S : Set M} (hS : REPred (· ∈ S)) :
    REPred (· ∈ Submodule.span R S) := by
  have _ : IsComputableAddMonoid M := IsComputableModule.isComputableAddMonoid R M
  have hT : REPred (· ∈ {y : M | ∃ p : R × M, p.2 ∈ S ∧ p.1 • p.2 = y}) :=
    PaperLib.REPred.image (PaperLib.REPred.preimage Computable.snd hS)
      (Computable.fst.smul Computable.snd)
  refine (AddSubmonoid.rePred_closure hT).of_eq fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine AddSubmonoid.closure_le.mpr ?_ hx
    rintro _ ⟨⟨r, m⟩, hm, rfl⟩; exact Submodule.smul_mem _ r (Submodule.subset_span hm)
  · refine Submodule.span_induction
      (fun m hm ↦ AddSubmonoid.subset_closure ⟨(1, m), hm, one_smul R m⟩)
      (AddSubmonoid.zero_mem _) (fun _ _ _ _ ↦ AddSubmonoid.add_mem _) (fun r a _ ha ↦ ?_) hx
    refine AddSubmonoid.closure_induction
      (fun _ ⟨⟨r', m⟩, hm, hrm⟩ ↦ hrm ▸ AddSubmonoid.subset_closure ⟨(r * r', m), hm, mul_smul ..⟩)
      (by rw [smul_zero]; exact AddSubmonoid.zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [smul_add]; exact AddSubmonoid.add_mem _ hu hv) ha

/-- In `[IsComputableModule R M]`, `Submodule.span R S` is c.e. for finite `S`. -/
theorem Submodule.rePred_span_of_finite {R M : Type*} [Primcodable R] [Semiring R] [Primcodable M]
    [AddCommMonoid M] [Module R M] [IsComputableModule R M] {S : Set M} (hS : S.Finite) :
    REPred (· ∈ Submodule.span R S) := Submodule.rePred_span (PaperLib.REPred.finite hS)

/-- In `[IsComputableSemiring R]`, `Ideal.span S` is c.e. for any c.e. subset `S`. -/
theorem Ideal.rePred_span {R : Type*} [Primcodable R] [Semiring R] [IsComputableSemiring R]
    {S : Set R} (hS : REPred (· ∈ S)) : REPred (· ∈ Ideal.span S) := Submodule.rePred_span hS

/-- In `[IsComputableSemiring R]`, `Ideal.span S` is c.e. for finite `S`. -/
theorem Ideal.rePred_span_of_finite {R : Type*} [Primcodable R] [Semiring R]
    [IsComputableSemiring R] {S : Set R} (hS : S.Finite) : REPred (· ∈ Ideal.span S) :=
  Ideal.rePred_span (PaperLib.REPred.finite hS)

/-- In `[IsComputableRing R]`, `TwoSidedIdeal.span S` is c.e. for any c.e. subset `S`. -/
theorem TwoSidedIdeal.rePred_span {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R]
    {S : Set R} (hS : REPred (· ∈ S)) : REPred (· ∈ TwoSidedIdeal.span S) := by
  open scoped Pointwise in
  have hterm : Computable fun t : (R × R) × R ↦ t.1.1 * t.2 * t.1.2 :=
    ((Computable.fst.comp Computable.fst).mul Computable.snd).mul
      (Computable.snd.comp Computable.fst)
  have hmul : REPred (· ∈ (Set.univ : Set R) * S * Set.univ) := by
    refine (PaperLib.REPred.image (PaperLib.REPred.preimage Computable.snd hS) hterm).of_eq
      fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a, b⟩, s⟩, hs, h⟩; exact ⟨a * s, ⟨a, trivial, s, hs, rfl⟩, b, trivial, h⟩
    · rintro ⟨w, ⟨a, -, s, hs, h2⟩, b, -, h3⟩
      change w * b = y at h3; change a * s = w at h2
      exact ⟨((a, b), s), hs, by rw [← h3, ← h2]⟩
  exact (AddSubgroup.rePred_closure hmul).of_eq fun _ ↦
    TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.symm

/-- In `[IsComputableRing R]`, `TwoSidedIdeal.span S` is c.e. for finite `S`. -/
theorem TwoSidedIdeal.rePred_span_of_finite {R : Type*} [Primcodable R] [Ring R]
    [IsComputableRing R] {S : Set R} (hS : S.Finite) : REPred (· ∈ TwoSidedIdeal.span S) :=
  TwoSidedIdeal.rePred_span (PaperLib.REPred.finite hS)
section HomKerRange
variable {α β : Type*} [Primcodable α] [Primcodable β]
/-- The subgroup kernel `f.ker` of a computable `f : α →* β` is computable. -/
theorem MonoidHom.computablePred_mem_ker [Group α] [MulOneClass β] (f : α →* β)
    (hf : Computable f) : ComputablePred (· ∈ f.ker) :=
  (hf.computablePred_eq (Computable.const (1 : β))).of_eq fun _ ↦ MonoidHom.mem_ker.symm

/-- The subgroup range `f.range` of a computable `f : α →* β` is c.e. -/
theorem MonoidHom.rePred_mem_range [Group α] [Group β] (f : α →* β) (hf : Computable f) :
    REPred (· ∈ f.range) :=
  (PaperLib.REPred.image PaperLib.REPred.true hf).of_eq fun _ ↦ by simp

/-- The additive subgroup kernel `f.ker` of a computable `f : α →+ β` is computable. -/
theorem AddMonoidHom.computablePred_mem_ker [AddGroup α] [AddZeroClass β] (f : α →+ β)
    (hf : Computable f) : ComputablePred (· ∈ f.ker) :=
  (hf.computablePred_eq (Computable.const (0 : β))).of_eq fun _ ↦ AddMonoidHom.mem_ker.symm

/-- The additive subgroup range `f.range` of a computable `f : α →+ β` is c.e. -/
theorem AddMonoidHom.rePred_mem_range [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Computable f) :
    REPred (· ∈ f.range) :=
  (PaperLib.REPred.image PaperLib.REPred.true hf).of_eq fun _ ↦ by simp

/-- The ideal kernel `RingHom.ker f` of a computable `f : α →+* β` is computable. -/
theorem RingHom.computablePred_mem_ker [Ring α] [Semiring β] (f : α →+* β) (hf : Computable f) :
    ComputablePred (· ∈ RingHom.ker f) :=
  (hf.computablePred_eq (Computable.const (0 : β))).of_eq fun _ ↦ RingHom.mem_ker.symm

/-- The subsemiring range `f.rangeS` of a computable `f : α →+* β` is c.e. -/
theorem RingHom.rePred_mem_rangeS [Semiring α] [Semiring β] (f : α →+* β) (hf : Computable f) :
    REPred (· ∈ f.rangeS) :=
  (PaperLib.REPred.image PaperLib.REPred.true hf).of_eq fun _ ↦ by simp

/-- The subring range `f.range` of a computable `f : α →+* β` is c.e. -/
theorem RingHom.rePred_mem_range [Ring α] [Ring β] (f : α →+* β) (hf : Computable f) :
    REPred (· ∈ f.range) :=
  (PaperLib.REPred.image PaperLib.REPred.true hf).of_eq fun _ ↦ by simp

/-- The submodule kernel `LinearMap.ker f` of a computable `f : α →ₗ[R] β` is computable. -/
theorem LinearMap.computablePred_mem_ker {R : Type*} [Semiring R] [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] (f : α →ₗ[R] β) (hf : Computable f) :
    ComputablePred (· ∈ LinearMap.ker f) :=
  (hf.computablePred_eq (Computable.const (0 : β))).of_eq fun _ ↦ LinearMap.mem_ker.symm

/-- The submodule range `LinearMap.range f` of a computable `f : α →ₗ[R] β` is c.e. -/
theorem LinearMap.rePred_mem_range {R : Type*} [Semiring R] [AddCommMonoid α] [AddCommMonoid β]
    [Module R α] [Module R β] (f : α →ₗ[R] β) (hf : Computable f) :
    REPred (· ∈ LinearMap.range f) :=
  (PaperLib.REPred.image PaperLib.REPred.true hf).of_eq fun _ ↦ by simp
end HomKerRange

section SurjectiveSection
section Defs
variable {α β : Type*} [Primcodable α] {f : α → β}
/-- Every `y : β` in the range of a surjective `f : α → β` has an encoded preimage. -/
theorem Computable.exists_decode₂_eq_some_and_apply_eq (hsurj : Function.Surjective f) (y : β) :
    ∃ n : ℕ, ∃ x : α, decode₂ α n = some x ∧ f x = y :=
  let ⟨x, hx⟩ := hsurj y; ⟨encode x, x, decode₂_encode x, hx⟩

/-- Canonical least-code right-inverse section `β → α` of a surjective `f : α → β`. -/
noncomputable def Computable.surjectiveSection (hsurj : Function.Surjective f) (y : β) : α :=
  let dec := Classical.decPred fun n : ℕ ↦ ∃ x : α, decode₂ α n = some x ∧ f x = y
  (decode₂ α (@Nat.find _ dec (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y))).get
    (let ⟨x, hx, _⟩ :=
      @Nat.find_spec _ dec (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y);
     Option.isSome_iff_exists.mpr ⟨x, hx⟩)

/-- Definitional unfolding of `Computable.surjectiveSection`. -/
theorem Computable.surjectiveSection_def (hsurj : Function.Surjective f) (y : β) :
    Computable.surjectiveSection hsurj y =
      let dec := Classical.decPred fun n : ℕ ↦ ∃ x : α, decode₂ α n = some x ∧ f x = y
      (decode₂ α (@Nat.find _ dec (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y))).get
        (let ⟨x, hx, _⟩ :=
          @Nat.find_spec _ dec (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y);
         Option.isSome_iff_exists.mpr ⟨x, hx⟩) := (rfl)

/-- `Computable.surjectiveSection hsurj y` minimizes `encode` among preimages of `y`. -/
theorem Computable.encode_surjectiveSection_le (hsurj : Function.Surjective f) {x : α} {y : β}
    (hx : f x = y) : encode (Computable.surjectiveSection hsurj y) ≤ encode x := by
  obtain ⟨z, hz, _⟩ := @Nat.find_spec _ (Classical.decPred _)
    (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y)
  have hget : Computable.surjectiveSection hsurj y = z :=
    Option.some.inj ((Option.some_get _).trans hz)
  rw [hget, decode₂_eq_some.mp hz]
  exact @Nat.find_min' _ (Classical.decPred _)
    (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y) (encode x) ⟨x, decode₂_encode x, hx⟩

/-- Evaluating `f` on `Computable.surjectiveSection hsurj y` recovers `y`. -/
theorem Computable.apply_surjectiveSection (hsurj : Function.Surjective f) (y : β) :
    f (Computable.surjectiveSection hsurj y) = y := by
  obtain ⟨x, hx, hfx⟩ := @Nat.find_spec _ (Classical.decPred _)
    (Computable.exists_decode₂_eq_some_and_apply_eq hsurj y)
  have hget : Computable.surjectiveSection hsurj y = x :=
    Option.some.inj ((Option.some_get _).trans hx)
  rw [hget, hfx]

/-- `Computable.surjectiveSection hsurj` is a right inverse to `f`. -/
theorem Computable.rightInverse_surjectiveSection (hsurj : Function.Surjective f) :
    Function.RightInverse (Computable.surjectiveSection hsurj) f :=
  Computable.apply_surjectiveSection hsurj
end Defs
variable {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
/-- `Computable.surjectiveSection hsurj` is computable whenever `f` is computable. -/
theorem Computable.computable_surjectiveSection (hf : Computable f)
    (hsurj : Function.Surjective f) : Computable (Computable.surjectiveSection hsurj) := by
  have hpred : ComputablePred fun p : β × ℕ ↦ ∃ x : α, decode₂ α p.2 = some x ∧ f x = p.1 :=
    ComputablePred.exists_eq_some_and (Primrec.decode₂.to_comp.comp Computable.snd)
      ((hf.comp Computable.snd).computablePred_eq (Computable.fst.comp Computable.fst))
  let decRel : DecidableRel (fun (y : β) (n : ℕ) ↦ ∃ x : α, decode₂ α n = some x ∧ f x = y) :=
    fun y ↦ Classical.decPred fun n : ℕ ↦ ∃ x : α, decode₂ α n = some x ∧ f x = y
  have hfind := @Computable.find _ _ _ decRel hpred
    (Computable.exists_decode₂_eq_some_and_apply_eq hsurj)
  refine (Computable.ofOption (Primrec.decode₂.to_comp.comp hfind)).of_eq_tot fun y ↦ ?_
  simp only [Part.mem_ofOption, Option.mem_def]; exact (Option.some_get _).symm

/-- Every surjective computable map `f : α → β` admits a computable right-inverse section. -/
theorem Computable.exists_computable_rightInverse_of_surjective (hf : Computable f)
    (hsurj : Function.Surjective f) : ∃ g : β → α, Computable g ∧ Function.RightInverse g f :=
  ⟨Computable.surjectiveSection hsurj, Computable.computable_surjectiveSection hf hsurj,
    Computable.rightInverse_surjectiveSection hsurj⟩
end SurjectiveSection

/-! ### Mal'cev Effective Quotient Realization -/

namespace Setoid
section General
variable {α : Type*} [Primcodable α] (s : Setoid α)

/-- Least-code transversal set `T_s ⊆ ℕ` of `s : Setoid α`. -/
def malcevTransversal : Set ℕ :=
  {n | ∃ x : α, decode₂ α n = some x ∧ ∀ m < n, ∀ y : α, decode₂ α m = some y → ¬ s x y}

/-- Definitional unfolding of `Setoid.malcevTransversal`. -/
theorem malcevTransversal_def : s.malcevTransversal =
    {n | ∃ x : α, decode₂ α n = some x ∧ ∀ m < n, ∀ y : α, decode₂ α m = some y → ¬ s x y} := (rfl)

/-- Membership in `s.malcevTransversal` characterizes least codes of `s`-equivalence classes. -/
@[simp, grind =] theorem mem_malcevTransversal {n : ℕ} :
    n ∈ s.malcevTransversal ↔ ∃ x : α, encode x = n ∧ ∀ y : α, encode y < n → ¬ s x y := by
  simp only [malcevTransversal, Set.mem_ofPred_eq, decode₂_eq_some]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fun h y hy ↦ h (encode y) hy y rfl, fun h m hm y hy ↦ h y (hy ▸ hm)⟩

private lemma hasCodeInClass_exists (x : α) : ∃ m : ℕ, ∃ y : α, decode₂ α m = some y ∧ s x y :=
  ⟨encode x, x, decode₂_encode x, s.refl x⟩

private noncomputable def repCode (x : α) : ℕ :=
  @Nat.find _ (Classical.decPred _) (hasCodeInClass_exists s x)

private lemma repCode_spec (x : α) : ∃ y : α, decode₂ α (repCode s x) = some y ∧ s x y :=
  @Nat.find_spec _ (Classical.decPred _) (hasCodeInClass_exists s x)

/-- Every equivalence class `q : Quotient s` contains a representative whose code lies in
`s.malcevTransversal`. -/
theorem exists_mk_eq_and_encode_mem_malcevTransversal (q : Quotient s) :
    ∃ x : α, Quotient.mk s x = q ∧ encode x ∈ s.malcevTransversal :=
  Quotient.inductionOn q fun a ↦ by
    obtain ⟨y, hy, hsay⟩ := repCode_spec s a
    have hcode : encode y = repCode s a := decode₂_eq_some.mp hy
    refine ⟨y, Quotient.sound (s.symm hsay),
      s.mem_malcevTransversal.mpr ⟨y, rfl, fun z hz hsyz ↦ ?_⟩⟩
    exact @Nat.find_min _ (Classical.decPred _) (hasCodeInClass_exists s a) (encode z)
      (by simpa [hcode, repCode] using hz) ⟨z, decode₂_encode z, s.trans hsay hsyz⟩

/-- Canonical Mal'cev transversal section `Quotient s → α` selecting least-code representatives. -/
noncomputable def malcevSection (q : Quotient s) : α :=
  Classical.choose (s.exists_mk_eq_and_encode_mem_malcevTransversal q)

/-- Definitional unfolding of `Setoid.malcevSection`. -/
theorem malcevSection_def (q : Quotient s) : s.malcevSection q =
    Classical.choose (s.exists_mk_eq_and_encode_mem_malcevTransversal q) := (rfl)

/-- Projecting `s.malcevSection q` back to `Quotient s` recovers `q`. -/
@[simp, grind =] theorem mk_malcevSection (q : Quotient s) :
    Quotient.mk s (s.malcevSection q) = q :=
  (Classical.choose_spec (s.exists_mk_eq_and_encode_mem_malcevTransversal q)).1

/-- For every `q : Quotient s`, `encode (s.malcevSection q)` belongs to `s.malcevTransversal`. -/
theorem encode_malcevSection_mem_malcevTransversal (q : Quotient s) :
    encode (s.malcevSection q) ∈ s.malcevTransversal :=
  (Classical.choose_spec (s.exists_mk_eq_and_encode_mem_malcevTransversal q)).2

/-- `s.malcevSection` is a right inverse to `Quotient.mk s`. -/
theorem rightInverse_malcevSection : Function.RightInverse s.malcevSection (Quotient.mk s) :=
  s.mk_malcevSection

/-- `s.malcevSection` is injective. -/
theorem malcevSection_injective : Function.Injective s.malcevSection :=
  s.rightInverse_malcevSection.injective

/-- Every `x : α` is related under `s` to `s.malcevSection (Quotient.mk s x)`. -/
theorem rel_malcevSection_mk (x : α) : s x (s.malcevSection (Quotient.mk s x)) :=
  Quotient.exact (s.mk_malcevSection (Quotient.mk s x)).symm

/-- `s.malcevSection (Quotient.mk s x)` minimizes `encode` within the equivalence class of `x`. -/
theorem encode_malcevSection_mk_le (x : α) :
    encode (s.malcevSection (Quotient.mk s x)) ≤ encode x := by
  obtain ⟨z, hzx, hmin⟩ :=
    s.mem_malcevTransversal.mp (s.encode_malcevSection_mem_malcevTransversal (Quotient.mk s x))
  obtain ⟨rfl⟩ := encode_injective hzx
  exact le_of_not_gt fun hlt ↦ hmin x hlt (s.symm (s.rel_malcevSection_mk x))

private lemma encode_malcevSection_mk_eq_repCode (x : α) :
    encode (s.malcevSection (Quotient.mk s x)) = repCode s x := by
  obtain ⟨y, hy, hsxy⟩ := repCode_spec s x
  have hmk : Quotient.mk s x = Quotient.mk s y := Quotient.sound hsxy
  refine le_antisymm ?_ (@Nat.find_min' _ (Classical.decPred _) (hasCodeInClass_exists s x) _
    ⟨s.malcevSection (Quotient.mk s x), decode₂_encode _, s.rel_malcevSection_mk x⟩)
  rw [hmk, ← decode₂_eq_some.mp hy]; exact s.encode_malcevSection_mk_le y

/-- Unique characterization of `s.malcevSection q` as the representative in `q` whose code lies in
`s.malcevTransversal`. -/
theorem malcevSection_eq_iff {q : Quotient s} {x : α} :
    s.malcevSection q = x ↔ Quotient.mk s x = q ∧ encode x ∈ s.malcevTransversal := by
  refine ⟨fun h ↦ h ▸ ⟨s.mk_malcevSection q, s.encode_malcevSection_mem_malcevTransversal q⟩, ?_⟩
  rintro ⟨rfl, hx⟩; obtain ⟨z, hzx, hmin⟩ := s.mem_malcevTransversal.mp hx
  obtain ⟨rfl⟩ := encode_injective hzx
  exact encode_injective (le_antisymm (s.encode_malcevSection_mk_le x) (le_of_not_gt fun hlt ↦
    hmin _ hlt (s.rel_malcevSection_mk x)))

private noncomputable def equivMalcevTransversal : Quotient s ≃ s.malcevTransversal :=
  (Equiv.ofInjective (fun q ↦ encode (s.malcevSection q))
    (encode_injective.comp s.malcevSection_injective)).trans
    (Equiv.subtypeEquivRight fun _ ↦
      ⟨fun ⟨q, hq⟩ ↦ hq ▸ s.encode_malcevSection_mem_malcevTransversal q,
       fun hn ↦ let ⟨x, hx, _⟩ := s.mem_malcevTransversal.mp hn
         ⟨Quotient.mk s x, (congrArg encode (s.malcevSection_eq_iff.mpr ⟨rfl, hx ▸ hn⟩)).trans hx⟩⟩)

private lemma computablePred_hasCodeInClass (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    ComputablePred fun p : α × ℕ ↦ ∃ y : α, decode₂ α p.2 = some y ∧ s p.1 y :=
  ComputablePred.exists_eq_some_and (Primrec.decode₂.to_comp.comp Computable.snd)
    (ComputablePred.computable_of_manyOneReducible ⟨fun q : (α × ℕ) × α ↦ (q.1.1, q.2),
        (Computable.fst.comp Computable.fst).pair Computable.snd, fun _ ↦ Iff.rfl⟩ hs)

/-- If `s` is computable on `α × α`, then `s.malcevTransversal ⊆ ℕ` is computable. -/
theorem computablePred_malcevTransversal (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    ComputablePred (· ∈ s.malcevTransversal) := by
  have hex : ComputablePred fun p : α × ℕ ↦ ∃ m < p.2, ∃ y : α, decode₂ α m = some y ∧ s p.1 y :=
    ComputablePred.exists_lt (p := fun x m ↦ ∃ y : α, decode₂ α m = some y ∧ s x y)
      (computablePred_hasCodeInClass s hs)
  exact ComputablePred.exists_eq_some_and Primrec.decode₂.to_comp
    ((ComputablePred.computable_of_manyOneReducible
      ⟨Prod.swap, Computable.snd.pair Computable.fst, fun _ ↦ Iff.rfl⟩ hex.not).of_eq
      fun (_ : ℕ × α) ↦ by simp only [Prod.swap, not_exists, not_and])

/-- If `s` is computable on `α × α`, then `x ↦ encode (s.malcevSection ⟦x⟧)` is computable. -/
theorem computable_encode_malcevSection_mk (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    Computable fun x : α ↦ encode (s.malcevSection (Quotient.mk s x)) :=
  let decRel : DecidableRel (fun (x : α) (m : ℕ) ↦ ∃ y : α, decode₂ α m = some y ∧ s x y) :=
    fun x ↦ Classical.decPred fun m : ℕ ↦ ∃ y : α, decode₂ α m = some y ∧ s x y
  (@Computable.find _ _ _ decRel (computablePred_hasCodeInClass s hs)
    (hasCodeInClass_exists s)).of_eq fun x ↦ (encode_malcevSection_mk_eq_repCode s x).symm

private lemma exists_strictMono_malcevTransversal [Infinite (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    ∃ γ : ℕ → ℕ, StrictMono γ ∧ Computable γ ∧ Set.range γ = s.malcevTransversal :=
  PaperLib.computablePred_and_infinite_iff_exists_strictMono_computable_range.mp
    ⟨s.computablePred_malcevTransversal hs,
      Set.infinite_coe_iff.mp (Infinite.of_injective _ (equivMalcevTransversal s).injective)⟩

/-- **Mal'cev Effective Denumerable Encoding** on an infinite quotient by computable `s`. -/
@[instance_reducible] noncomputable def malcevDenumerable [Infinite (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) : Denumerable (Quotient s) :=
  let hγ := Classical.choose_spec (exists_strictMono_malcevTransversal s hs)
  let eγ : ℕ ≃ s.malcevTransversal :=
    (Equiv.ofInjective _ hγ.1.injective).trans (Equiv.subtypeEquivRight fun n ↦ by rw [hγ.2.2])
  Denumerable.mk' ((equivMalcevTransversal s).trans eγ.symm)

@[instance_reducible] private noncomputable def malcevPrimcodableFinite
    (hnot : ¬ Infinite (Quotient s)) : Primcodable (Quotient s) :=
  have hfin : Finite (Quotient s) := not_infinite_iff_finite.mp hnot
  have hT_fin : s.malcevTransversal.Finite :=
    Set.finite_coe_iff.mp (@Finite.of_equiv _ (Quotient s) hfin (equivMalcevTransversal s))
  let eSub : s.malcevTransversal ≃ hT_fin.toFinset :=
    Equiv.subtypeEquivRight fun _ ↦ hT_fin.mem_toFinset.symm
  Primcodable.ofEquiv (Fin hT_fin.toFinset.card)
    ((equivMalcevTransversal s).trans (eSub.trans (hT_fin.toFinset.orderIsoOfFin rfl).symm.toEquiv))

/-- **Mal'cev Effective Quotient Encoding** on `Quotient s` for computable `s : Setoid α`. -/
@[instance_reducible] noncomputable def malcevPrimcodable
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) : Primcodable (Quotient s) :=
  @dite (Primcodable (Quotient s)) (Infinite (Quotient s)) (Classical.dec _)
    (fun hinf ↦ @Primcodable.ofDenumerable (Quotient s) (@malcevDenumerable α _ s hinf hs))
    (fun hnot ↦ malcevPrimcodableFinite s hnot)

/-- On infinite quotients, `s.malcevPrimcodable hs` agrees with `s.malcevDenumerable hs`. -/
theorem malcevPrimcodable_eq_of_infinite [hinf : Infinite (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    s.malcevPrimcodable hs = @Primcodable.ofDenumerable (Quotient s) (s.malcevDenumerable hs) :=
  @dite_eq_left_iff _ (Infinite (Quotient s)) (Classical.dec _)
    (@Primcodable.ofDenumerable (Quotient s) (@malcevDenumerable α _ s hinf hs)) _ |>.mpr
    fun hnot ↦ (hnot hinf).elim

private lemma computable_mk_of_computable_malcevSection [Primcodable (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) (hsec : Computable s.malcevSection) :
    Computable (Quotient.mk s) := by
  refine PaperLib.computable_iff_rePred_graph.mpr ((ComputablePred.computable_of_manyOneReducible
    ⟨fun p : α × Quotient s ↦ (p.1, s.malcevSection p.2),
      Computable.fst.pair (hsec.comp Computable.snd), fun _ ↦ Iff.rfl⟩ hs).to_re.of_eq fun p ↦ ?_)
  conv_rhs => rw [← s.mk_malcevSection p.2]
  exact Quotient.eq.symm

/-- Under `s.malcevDenumerable hs`, `s.malcevSection` is computable. -/
theorem computable_malcevSection_denumerable [Infinite (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    let _ : Denumerable (Quotient s) := s.malcevDenumerable hs; Computable s.malcevSection := by
  let _ : Denumerable (Quotient s) := s.malcevDenumerable hs
  set γ := Classical.choose (exists_strictMono_malcevTransversal s hs)
  have hγ := Classical.choose_spec (exists_strictMono_malcevTransversal s hs)
  let eγ : ℕ ≃ s.malcevTransversal :=
    (Equiv.ofInjective γ hγ.1.injective).trans (Equiv.subtypeEquivRight fun n ↦ by rw [hγ.2.2])
  refine (Computable.ofOption
    (Primrec.decode₂.to_comp.comp (hγ.2.1.comp Primrec.encode.to_comp))).of_eq_tot fun q ↦ ?_
  have hcode : γ (encode q) = encode (s.malcevSection q) :=
    congrArg Subtype.val (eγ.apply_symm_apply (equivMalcevTransversal s q))
  change s.malcevSection q ∈ Part.ofOption (decode₂ α (γ (encode q)))
  rw [hcode, Part.mem_ofOption, Option.mem_def]; exact decode₂_encode _

/-- Under `s.malcevDenumerable hs`, `Quotient.mk s` is computable. -/
theorem computable_mk_malcevDenumerable [Infinite (Quotient s)]
    (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    let _ : Denumerable (Quotient s) := s.malcevDenumerable hs; Computable (Quotient.mk s) :=
  let _ : Denumerable (Quotient s) := s.malcevDenumerable hs
  computable_mk_of_computable_malcevSection s hs (s.computable_malcevSection_denumerable hs)

/-- Under `s.malcevPrimcodable hs`, `s.malcevSection` is computable. -/
theorem computable_malcevSection (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    let _ : Primcodable (Quotient s) := s.malcevPrimcodable hs; Computable s.malcevSection := by
  by_cases hinf : Infinite (Quotient s)
  · change @Computable _ _ (s.malcevPrimcodable hs) _ s.malcevSection
    rw [@malcevPrimcodable_eq_of_infinite α _ s hinf hs]
    exact @computable_malcevSection_denumerable α _ s hinf hs
  · have heq : s.malcevPrimcodable hs = malcevPrimcodableFinite s hinf :=
      @dite_eq_right_iff _ (Infinite (Quotient s)) (Classical.dec _) _
        (malcevPrimcodableFinite s hinf) |>.mpr fun h ↦ (hinf h).elim
    change @Computable _ _ (s.malcevPrimcodable hs) _ s.malcevSection; rw [heq]
    let _ : Primcodable (Quotient s) := malcevPrimcodableFinite s hinf
    have _ : Finite (Quotient s) := not_infinite_iff_finite.mp hinf
    exact (Primrec.dom_finite s.malcevSection).to_comp

/-- Under `s.malcevPrimcodable hs`, `Quotient.mk s : α → Quotient s` is computable. -/
theorem computable_mk_malcevPrimcodable (hs : ComputablePred fun p : α × α ↦ s p.1 p.2) :
    let _ : Primcodable (Quotient s) := s.malcevPrimcodable hs; Computable (Quotient.mk s) :=
  let _ : Primcodable (Quotient s) := s.malcevPrimcodable hs
  computable_mk_of_computable_malcevSection s hs (s.computable_malcevSection hs)
end General
end Setoid

/-! ### Algebraic Mal'cev Quotients, First Isomorphism Theorems, and Obstructions -/

private lemma computable₂_quotient_op {α Q : Type*} [Primcodable α] [Primcodable Q]
    {mk : α → Q} {sec : Q → α} (hmk : Computable mk) (hsec : Computable sec)
    (hright : ∀ q, mk (sec q) = q) {opα : α → α → α} {opQ : Q → Q → Q}
    (hop : Computable₂ opα) (hmap : ∀ x y, mk (opα x y) = opQ (mk x) (mk y)) : Computable₂ opQ :=
  Computable₂.mk <| (hmk.comp (hop.comp (hsec.comp Computable.fst)
    (hsec.comp Computable.snd))).of_eq fun ⟨q₁, q₂⟩ ↦ by rw [hmap, hright, hright]

private lemma computable_quotient_unary {α Q : Type*} [Primcodable α] [Primcodable Q]
    {mk : α → Q} {sec : Q → α} (hmk : Computable mk) (hsec : Computable sec)
    (hright : ∀ q, mk (sec q) = q) {uα : α → α} {uQ : Q → Q}
    (hu : Computable uα) (hmap : ∀ x, mk (uα x) = uQ (mk x)) : Computable uQ :=
  (hmk.comp (hu.comp hsec)).of_eq fun q ↦ by rw [hmap, hright]

private lemma computable_equiv_of_factor {α Q β : Type*} [Primcodable α] [Primcodable Q]
    [Primcodable β] {f : α → β} {mk : α → Q} {sec : Q → α} {e : Q ≃ β}
    (hf : Computable f) (hsec : Computable sec) (hright : ∀ q, mk (sec q) = q)
    (hfac : ∀ x, e (mk x) = f x) : e.Computable :=
  (Equiv.computable_iff_computable e).mpr ((hf.comp hsec).of_eq fun q ↦ by
    rw [← hfac (sec q), hright])

namespace Subgroup
section SectionOnly
variable {G : Type*} [Primcodable G] [Group G] (N : Subgroup G)
/-- Canonical least-code coset representative section `G ⧸ N → G`. -/
noncomputable def malcevSection : G ⧸ N → G := (QuotientGroup.leftRel N).malcevSection

/-- Definitional unfolding of `Subgroup.malcevSection`. -/
theorem malcevSection_def : N.malcevSection = (QuotientGroup.leftRel N).malcevSection := (rfl)

/-- Projecting `N.malcevSection q` to `G ⧸ N` recovers `q`. -/
@[simp, grind =] theorem mk_malcevSection (q : G ⧸ N) : QuotientGroup.mk (N.malcevSection q) = q :=
  (QuotientGroup.leftRel N).mk_malcevSection q

/-- Applying `QuotientGroup.mk' N` to `N.malcevSection q` recovers `q`. -/
@[grind =] theorem mk'_malcevSection [N.Normal] (q : G ⧸ N) :
    QuotientGroup.mk' N (N.malcevSection q) = q := N.mk_malcevSection q
end SectionOnly
section ComputableGroup
variable {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] (N : Subgroup G)
/-- Mal'cev `Primcodable` encoding of `G ⧸ N` for a computable subgroup `N ≤ G`. -/
@[instance_reducible] noncomputable def malcevPrimcodable (hN : ComputablePred (· ∈ N)) :
    Primcodable (G ⧸ N) :=
  (QuotientGroup.leftRel N).malcevPrimcodable (N.computablePred_leftRel_iff.mpr hN)

/-- Mal'cev `Denumerable` encoding of an infinite coset space `G ⧸ N`. -/
@[instance_reducible] noncomputable def malcevDenumerable [Infinite (G ⧸ N)]
    (hN : ComputablePred (· ∈ N)) : Denumerable (G ⧸ N) :=
  (QuotientGroup.leftRel N).malcevDenumerable (N.computablePred_leftRel_iff.mpr hN)

/-- For infinite `G ⧸ N`, `N.malcevPrimcodable hN` agrees with the `Primcodable` instance induced by
`N.malcevDenumerable hN`. -/
theorem malcevPrimcodable_eq_of_infinite [Infinite (G ⧸ N)] (hN : ComputablePred (· ∈ N)) :
    N.malcevPrimcodable hN = @Primcodable.ofDenumerable (G ⧸ N) (N.malcevDenumerable hN) :=
  (QuotientGroup.leftRel N).malcevPrimcodable_eq_of_infinite (N.computablePred_leftRel_iff.mpr hN)

/-- Under `N.malcevPrimcodable hN`, `N.malcevSection : G ⧸ N → G` is computable. -/
theorem computable_malcevSection (hN : ComputablePred (· ∈ N)) :
    let _ : Primcodable (G ⧸ N) := N.malcevPrimcodable hN; Computable N.malcevSection :=
  (QuotientGroup.leftRel N).computable_malcevSection (N.computablePred_leftRel_iff.mpr hN)

/-- Under `N.malcevPrimcodable hN`, `QuotientGroup.mk : G → G ⧸ N` is computable. -/
theorem computable_mk_malcevPrimcodable (hN : ComputablePred (· ∈ N)) :
    let _ : Primcodable (G ⧸ N) := N.malcevPrimcodable hN
    Computable (QuotientGroup.mk : G → G ⧸ N) :=
  (QuotientGroup.leftRel N).computable_mk_malcevPrimcodable (N.computablePred_leftRel_iff.mpr hN)

/-- Under `N.malcevPrimcodable hN`, `QuotientGroup.mk' N : G →* G ⧸ N` is computable. -/
theorem computable_mk'_malcevPrimcodable [N.Normal] (hN : ComputablePred (· ∈ N)) :
    let _ : Primcodable (G ⧸ N) := N.malcevPrimcodable hN; Computable (QuotientGroup.mk' N) :=
  N.computable_mk_malcevPrimcodable hN

/-- **Mal'cev Quotient Group Theorem**: `G ⧸ N` is a computable group for computable normal `N`. -/
theorem isComputableGroup_quotient [N.Normal] (hN : ComputablePred (· ∈ N)) :
    let _ : Primcodable (G ⧸ N) := N.malcevPrimcodable hN; IsComputableGroup (G ⧸ N) :=
  let _ : Primcodable (G ⧸ N) := N.malcevPrimcodable hN
  isComputableGroup_iff.mpr
    ⟨computable₂_quotient_op (N.computable_mk'_malcevPrimcodable hN) (N.computable_malcevSection hN)
      N.mk_malcevSection computable₂_mul (map_mul (QuotientGroup.mk' N)),
     computable_quotient_unary (N.computable_mk'_malcevPrimcodable hN)
      (N.computable_malcevSection hN) N.mk_malcevSection computable_inv
      (map_inv (QuotientGroup.mk' N))⟩

/-- Infinite `Denumerable` form of `Subgroup.isComputableGroup_quotient`. -/
theorem isComputableGroup_quotient_denumerable [N.Normal] [Infinite (G ⧸ N)]
    (hN : ComputablePred (· ∈ N)) :
    let _ : Denumerable (G ⧸ N) := N.malcevDenumerable hN; IsComputableGroup (G ⧸ N) :=
  show @IsComputableGroup (G ⧸ N) (@Primcodable.ofDenumerable _ (N.malcevDenumerable hN)) _ from
    N.malcevPrimcodable_eq_of_infinite hN ▸
      (N.isComputableGroup_quotient hN : @IsComputableGroup (G ⧸ N) (N.malcevPrimcodable hN) _)
end ComputableGroup
end Subgroup

namespace AddSubgroup
section SectionOnly
variable {A : Type*} [Primcodable A] [AddGroup A] (B : AddSubgroup A)
/-- Canonical least-code coset representative section `A ⧸ B → A`. -/
noncomputable def malcevSection : A ⧸ B → A := (QuotientAddGroup.leftRel B).malcevSection

/-- Definitional unfolding of `AddSubgroup.malcevSection`. -/
theorem malcevSection_def : B.malcevSection = (QuotientAddGroup.leftRel B).malcevSection := (rfl)

/-- Projecting `B.malcevSection q` to `A ⧸ B` recovers `q`. -/
@[simp, grind =] theorem mk_malcevSection (q : A ⧸ B) :
    QuotientAddGroup.mk (B.malcevSection q) = q := (QuotientAddGroup.leftRel B).mk_malcevSection q

/-- Applying `QuotientAddGroup.mk' B` to `B.malcevSection q` recovers `q`. -/
@[grind =] theorem mk'_malcevSection [B.Normal] (q : A ⧸ B) :
    QuotientAddGroup.mk' B (B.malcevSection q) = q := B.mk_malcevSection q
end SectionOnly
section ComputableAddGroup
variable {A : Type*} [Primcodable A] [AddGroup A] [IsComputableAddGroup A] (B : AddSubgroup A)
/-- Mal'cev `Primcodable` encoding of `A ⧸ B` for a computable additive subgroup `B ≤ A`. -/
@[instance_reducible] noncomputable def malcevPrimcodable (hB : ComputablePred (· ∈ B)) :
    Primcodable (A ⧸ B) :=
  (QuotientAddGroup.leftRel B).malcevPrimcodable (B.computablePred_leftRel_iff.mpr hB)

/-- Mal'cev `Denumerable` encoding of an infinite quotient `A ⧸ B`. -/
@[instance_reducible] noncomputable def malcevDenumerable [Infinite (A ⧸ B)]
    (hB : ComputablePred (· ∈ B)) : Denumerable (A ⧸ B) :=
  (QuotientAddGroup.leftRel B).malcevDenumerable (B.computablePred_leftRel_iff.mpr hB)

/-- For infinite `A ⧸ B`, `B.malcevPrimcodable hB` agrees with the `Primcodable` instance induced by
`B.malcevDenumerable hB`. -/
theorem malcevPrimcodable_eq_of_infinite [Infinite (A ⧸ B)] (hB : ComputablePred (· ∈ B)) :
    B.malcevPrimcodable hB = @Primcodable.ofDenumerable (A ⧸ B) (B.malcevDenumerable hB) :=
  (QuotientAddGroup.leftRel B).malcevPrimcodable_eq_of_infinite
    (B.computablePred_leftRel_iff.mpr hB)

/-- Under `B.malcevPrimcodable hB`, `B.malcevSection : A ⧸ B → A` is computable. -/
theorem computable_malcevSection (hB : ComputablePred (· ∈ B)) :
    let _ : Primcodable (A ⧸ B) := B.malcevPrimcodable hB; Computable B.malcevSection :=
  (QuotientAddGroup.leftRel B).computable_malcevSection (B.computablePred_leftRel_iff.mpr hB)

/-- Under `B.malcevPrimcodable hB`, `QuotientAddGroup.mk : A → A ⧸ B` is computable. -/
theorem computable_mk_malcevPrimcodable (hB : ComputablePred (· ∈ B)) :
    let _ : Primcodable (A ⧸ B) := B.malcevPrimcodable hB
    Computable (QuotientAddGroup.mk : A → A ⧸ B) :=
  (QuotientAddGroup.leftRel B).computable_mk_malcevPrimcodable (B.computablePred_leftRel_iff.mpr hB)

/-- Under `B.malcevPrimcodable hB`, `QuotientAddGroup.mk' B : A →+ A ⧸ B` is computable. -/
theorem computable_mk'_malcevPrimcodable [B.Normal] (hB : ComputablePred (· ∈ B)) :
    let _ : Primcodable (A ⧸ B) := B.malcevPrimcodable hB; Computable (QuotientAddGroup.mk' B) :=
  B.computable_mk_malcevPrimcodable hB

/-- **Mal'cev Quotient Additive Group Theorem**: `A ⧸ B` is computable for computable normal `B`. -/
theorem isComputableAddGroup_quotient [B.Normal] (hB : ComputablePred (· ∈ B)) :
    let _ : Primcodable (A ⧸ B) := B.malcevPrimcodable hB; IsComputableAddGroup (A ⧸ B) :=
  let _ : Primcodable (A ⧸ B) := B.malcevPrimcodable hB
  isComputableAddGroup_iff.mpr
    ⟨computable₂_quotient_op (B.computable_mk'_malcevPrimcodable hB) (B.computable_malcevSection hB)
      B.mk_malcevSection computable₂_add (map_add (QuotientAddGroup.mk' B)),
     computable_quotient_unary (B.computable_mk'_malcevPrimcodable hB)
      (B.computable_malcevSection hB) B.mk_malcevSection computable_neg
      (map_neg (QuotientAddGroup.mk' B))⟩

/-- Infinite `Denumerable` form of `AddSubgroup.isComputableAddGroup_quotient`. -/
theorem isComputableAddGroup_quotient_denumerable [B.Normal] [Infinite (A ⧸ B)]
    (hB : ComputablePred (· ∈ B)) :
    let _ : Denumerable (A ⧸ B) := B.malcevDenumerable hB; IsComputableAddGroup (A ⧸ B) :=
  show @IsComputableAddGroup (A ⧸ B) (@Primcodable.ofDenumerable _ (B.malcevDenumerable hB)) _ from
    B.malcevPrimcodable_eq_of_infinite hB ▸
      (B.isComputableAddGroup_quotient hB :
        @IsComputableAddGroup (A ⧸ B) (B.malcevPrimcodable hB) _)
end ComputableAddGroup
end AddSubgroup

namespace Submodule
section SectionOnly
variable {R M : Type*} [Ring R] [Primcodable M] [AddCommGroup M] [Module R M] (P : Submodule R M)
/-- Canonical least-code coset representative section `M ⧸ P → M`. -/
noncomputable def malcevSection : M ⧸ P → M := P.quotientRel.malcevSection

/-- Definitional unfolding of `Submodule.malcevSection`. -/
theorem malcevSection_def : P.malcevSection = P.quotientRel.malcevSection := (rfl)

/-- Projecting `P.malcevSection q` to `M ⧸ P` recovers `q`. -/
@[simp, grind =] theorem mk_malcevSection (q : M ⧸ P) :
    Submodule.Quotient.mk (P.malcevSection q) = q := P.quotientRel.mk_malcevSection q

/-- Applying `P.mkQ` to `P.malcevSection q` recovers `q`. -/
@[grind =] theorem mkQ_malcevSection (q : M ⧸ P) : P.mkQ (P.malcevSection q) = q :=
  P.mk_malcevSection q
end SectionOnly
section ComputableModule
variable {R M : Type*} [Primcodable R] [Ring R] [Primcodable M] [AddCommGroup M] [Module R M]
  [IsComputableModule R M] (P : Submodule R M)
/-- Mal'cev `Primcodable` encoding of `M ⧸ P` for a computable submodule `P ≤ M`. -/
@[instance_reducible] noncomputable def malcevPrimcodable (hP : ComputablePred (· ∈ P)) :
    Primcodable (M ⧸ P) := P.quotientRel.malcevPrimcodable (P.computablePred_quotientRel_iff.mpr hP)

/-- Mal'cev `Denumerable` encoding of an infinite quotient module `M ⧸ P`. -/
@[instance_reducible] noncomputable def malcevDenumerable [Infinite (M ⧸ P)]
    (hP : ComputablePred (· ∈ P)) : Denumerable (M ⧸ P) :=
  P.quotientRel.malcevDenumerable (P.computablePred_quotientRel_iff.mpr hP)

/-- For infinite `M ⧸ P`, `P.malcevPrimcodable hP` agrees with the `Primcodable` instance induced by
`P.malcevDenumerable hP`. -/
theorem malcevPrimcodable_eq_of_infinite [Infinite (M ⧸ P)] (hP : ComputablePred (· ∈ P)) :
    P.malcevPrimcodable hP = @Primcodable.ofDenumerable (M ⧸ P) (P.malcevDenumerable hP) :=
  P.quotientRel.malcevPrimcodable_eq_of_infinite (P.computablePred_quotientRel_iff.mpr hP)

/-- Under `P.malcevPrimcodable hP`, `P.malcevSection : M ⧸ P → M` is computable. -/
theorem computable_malcevSection (hP : ComputablePred (· ∈ P)) :
    let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP; Computable P.malcevSection :=
  P.quotientRel.computable_malcevSection (P.computablePred_quotientRel_iff.mpr hP)

/-- Under `P.malcevDenumerable hP`, `P.malcevSection : M ⧸ P → M` is computable. -/
theorem computable_malcevSection_denumerable [Infinite (M ⧸ P)] (hP : ComputablePred (· ∈ P)) :
    let _ : Denumerable (M ⧸ P) := P.malcevDenumerable hP; Computable P.malcevSection :=
  P.quotientRel.computable_malcevSection_denumerable (P.computablePred_quotientRel_iff.mpr hP)

/-- Under `P.malcevPrimcodable hP`, `P.mkQ : M →ₗ[R] M ⧸ P` is computable. -/
theorem computable_mkQ_malcevPrimcodable (hP : ComputablePred (· ∈ P)) :
    let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP; Computable P.mkQ :=
  P.quotientRel.computable_mk_malcevPrimcodable (P.computablePred_quotientRel_iff.mpr hP)

/-- Under `P.malcevDenumerable hP`, `P.mkQ : M →ₗ[R] M ⧸ P` is computable. -/
theorem computable_mkQ_malcevDenumerable [Infinite (M ⧸ P)] (hP : ComputablePred (· ∈ P)) :
    let _ : Denumerable (M ⧸ P) := P.malcevDenumerable hP; Computable P.mkQ :=
  P.quotientRel.computable_mk_malcevDenumerable (P.computablePred_quotientRel_iff.mpr hP)

/-- Under `P.malcevPrimcodable hP`, `M ⧸ P` is a computable additive group. -/
theorem isComputableAddGroup_quotient (hP : ComputablePred (· ∈ P)) :
    let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP; IsComputableAddGroup (M ⧸ P) := by
  have _ : IsComputableAddGroup M := IsComputableModule.isComputableAddGroup R M
  let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP
  exact isComputableAddGroup_iff.mpr
    ⟨computable₂_quotient_op (P.computable_mkQ_malcevPrimcodable hP) (P.computable_malcevSection hP)
      P.mkQ_malcevSection computable₂_add (map_add P.mkQ),
     computable_quotient_unary (P.computable_mkQ_malcevPrimcodable hP)
      (P.computable_malcevSection hP) P.mkQ_malcevSection computable_neg (map_neg P.mkQ)⟩

/-- **Mal'cev Quotient Module Theorem**: `M ⧸ P` is a computable `R`-module for computable `P`. -/
theorem isComputableModule_quotient (hP : ComputablePred (· ∈ P)) :
    let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP; IsComputableModule R (M ⧸ P) := by
  let _ : Primcodable (M ⧸ P) := P.malcevPrimcodable hP
  have hAG : IsComputableAddGroup (M ⧸ P) := P.isComputableAddGroup_quotient hP
  refine isComputableModule_iff.mpr ⟨IsComputableModule.isComputableSemiring R M,
    hAG.toIsComputableAddMonoid, isComputableSMul_iff.mpr ?_⟩
  refine Computable₂.mk <| ((P.computable_mkQ_malcevPrimcodable hP).comp
    ((Computable.fst (α := R) (β := M ⧸ P)).smul
      ((P.computable_malcevSection hP).comp Computable.snd))).of_eq fun ⟨r, q⟩ ↦ ?_
  change P.mkQ (r • P.malcevSection q) = r • q; rw [map_smul, P.mkQ_malcevSection]

/-- Infinite `Denumerable` form of `Submodule.isComputableAddGroup_quotient`. -/
theorem isComputableAddGroup_quotient_denumerable [Infinite (M ⧸ P)] (hP : ComputablePred (· ∈ P)) :
    let _ : Denumerable (M ⧸ P) := P.malcevDenumerable hP; IsComputableAddGroup (M ⧸ P) :=
  show @IsComputableAddGroup (M ⧸ P) (@Primcodable.ofDenumerable _ (P.malcevDenumerable hP)) _ from
    P.malcevPrimcodable_eq_of_infinite hP ▸ (P.isComputableAddGroup_quotient hP :
      @IsComputableAddGroup (M ⧸ P) (P.malcevPrimcodable hP) _)

/-- Infinite `Denumerable` form of `Submodule.isComputableModule_quotient`. -/
theorem isComputableModule_quotient_denumerable [Infinite (M ⧸ P)] (hP : ComputablePred (· ∈ P)) :
    let _ : Denumerable (M ⧸ P) := P.malcevDenumerable hP; IsComputableModule R (M ⧸ P) :=
  show @IsComputableModule R (M ⧸ P) _
      (@Primcodable.ofDenumerable _ (P.malcevDenumerable hP)) _ _ _ from
    P.malcevPrimcodable_eq_of_infinite hP ▸
      (P.isComputableModule_quotient hP :
        @IsComputableModule R (M ⧸ P) _ (P.malcevPrimcodable hP) _ _ _)
end ComputableModule
end Submodule

namespace Ideal
section SectionOnly
variable {R : Type*} [Primcodable R] [Ring R] (I : Ideal R)
/-- Canonical least-code residue representative section `R ⧸ I → R`. -/
noncomputable def malcevSection : R ⧸ I → R := Submodule.malcevSection I

/-- Definitional unfolding of `Ideal.malcevSection`. -/
theorem malcevSection_def : I.malcevSection = Submodule.malcevSection I := (rfl)

/-- Projecting `I.malcevSection q` to `R ⧸ I` recovers `q`. -/
@[simp, grind =] theorem mk_malcevSection [I.IsTwoSided] (q : R ⧸ I) :
    Ideal.Quotient.mk I (I.malcevSection q) = q := Submodule.mk_malcevSection I q
end SectionOnly
section ComputableRing
variable {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R] (I : Ideal R)
/-- Mal'cev `Primcodable` encoding of `R ⧸ I` for a computable ideal `I` of `R`. -/
@[instance_reducible] noncomputable def malcevPrimcodable (hI : ComputablePred (· ∈ I)) :
    Primcodable (R ⧸ I) := Submodule.malcevPrimcodable I hI

/-- Mal'cev `Denumerable` encoding of an infinite quotient `R ⧸ I`. -/
@[instance_reducible] noncomputable def malcevDenumerable [Infinite (R ⧸ I)]
    (hI : ComputablePred (· ∈ I)) : Denumerable (R ⧸ I) := Submodule.malcevDenumerable I hI

/-- For infinite `R ⧸ I`, `I.malcevPrimcodable hI` agrees with the `Primcodable` instance induced by
`I.malcevDenumerable hI`. -/
theorem malcevPrimcodable_eq_of_infinite [Infinite (R ⧸ I)] (hI : ComputablePred (· ∈ I)) :
    I.malcevPrimcodable hI = @Primcodable.ofDenumerable (R ⧸ I) (I.malcevDenumerable hI) :=
  Submodule.malcevPrimcodable_eq_of_infinite I hI

/-- Under `I.malcevPrimcodable hI`, `I.malcevSection : R ⧸ I → R` is computable. -/
theorem computable_malcevSection (hI : ComputablePred (· ∈ I)) :
    let _ : Primcodable (R ⧸ I) := I.malcevPrimcodable hI; Computable I.malcevSection :=
  Submodule.computable_malcevSection I hI

/-- Under `I.malcevPrimcodable hI`, `Ideal.Quotient.mk I : R →+* R ⧸ I` is computable. -/
theorem computable_mk_malcevPrimcodable [I.IsTwoSided] (hI : ComputablePred (· ∈ I)) :
    let _ : Primcodable (R ⧸ I) := I.malcevPrimcodable hI; Computable (Ideal.Quotient.mk I) :=
  Submodule.computable_mkQ_malcevPrimcodable I hI

/-- **Mal'cev Quotient Ring Theorem**: `R ⧸ I` is a computable ring for computable two-sided `I`. -/
theorem isComputableRing_quotient [I.IsTwoSided] (hI : ComputablePred (· ∈ I)) :
    let _ : Primcodable (R ⧸ I) := I.malcevPrimcodable hI; IsComputableRing (R ⧸ I) :=
  let _ : Primcodable (R ⧸ I) := I.malcevPrimcodable hI
  have hAG : IsComputableAddGroup (R ⧸ I) := Submodule.isComputableAddGroup_quotient I hI
  isComputableRing_iff.mpr ⟨hAG.computable_add, hAG.computable_neg,
    computable₂_quotient_op (I.computable_mk_malcevPrimcodable hI) (I.computable_malcevSection hI)
      I.mk_malcevSection computable₂_mul (map_mul (Ideal.Quotient.mk I))⟩

/-- Infinite `Denumerable` form of `Ideal.isComputableRing_quotient`. -/
theorem isComputableRing_quotient_denumerable [I.IsTwoSided] [Infinite (R ⧸ I)]
    (hI : ComputablePred (· ∈ I)) :
    let _ : Denumerable (R ⧸ I) := I.malcevDenumerable hI; IsComputableRing (R ⧸ I) :=
  show @IsComputableRing (R ⧸ I) (@Primcodable.ofDenumerable _ (I.malcevDenumerable hI)) _ from
    I.malcevPrimcodable_eq_of_infinite hI ▸
      (I.isComputableRing_quotient hI : @IsComputableRing (R ⧸ I) (I.malcevPrimcodable hI) _)
end ComputableRing
end Ideal

/-- **Effective First Isomorphism Theorem for Groups**: `G ⧸ f.ker ≃* H` is two-way computable. -/
theorem QuotientGroup.computable_quotientKerEquivOfSurjective {G H : Type*} [Primcodable G]
    [Group G] [IsComputableGroup G] [Primcodable H] [Group H] {f : G →* H}
    (hf : Computable f) (hsurj : Function.Surjective f) :
    let _ : Primcodable (G ⧸ f.ker) := f.ker.malcevPrimcodable (f.computablePred_mem_ker hf)
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv.Computable :=
  let _ : Primcodable (G ⧸ f.ker) := f.ker.malcevPrimcodable (f.computablePred_mem_ker hf)
  computable_equiv_of_factor hf (f.ker.computable_malcevSection (f.computablePred_mem_ker hf))
    f.ker.mk_malcevSection fun _ ↦ rfl

/-- **Effective First Isomorphism Theorem for Additive Groups**: `A ⧸ f.ker ≃+ B` is computable. -/
theorem QuotientAddGroup.computable_quotientKerEquivOfSurjective {A B : Type*} [Primcodable A]
    [AddGroup A] [IsComputableAddGroup A] [Primcodable B] [AddGroup B] {f : A →+ B}
    (hf : Computable f) (hsurj : Function.Surjective f) :
    let _ : Primcodable (A ⧸ f.ker) := f.ker.malcevPrimcodable (f.computablePred_mem_ker hf)
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv.Computable :=
  let _ : Primcodable (A ⧸ f.ker) := f.ker.malcevPrimcodable (f.computablePred_mem_ker hf)
  computable_equiv_of_factor hf (f.ker.computable_malcevSection (f.computablePred_mem_ker hf))
    f.ker.mk_malcevSection fun _ ↦ rfl

/-- **Effective First Isomorphism Theorem for Rings**: `R ⧸ RingHom.ker f ≃+* S` is computable. -/
theorem RingHom.computable_quotientKerEquivOfSurjective {R S : Type*} [Primcodable R] [Ring R]
    [IsComputableRing R] [Primcodable S] [Semiring S] {f : R →+* S}
    (hf : Computable f) (hsurj : Function.Surjective f) :
    let _ : Primcodable (R ⧸ RingHom.ker f) :=
      (RingHom.ker f).malcevPrimcodable (f.computablePred_mem_ker hf)
    (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv.Computable :=
  let _ : Primcodable (R ⧸ RingHom.ker f) :=
    (RingHom.ker f).malcevPrimcodable (f.computablePred_mem_ker hf)
  computable_equiv_of_factor hf
    ((RingHom.ker f).computable_malcevSection (f.computablePred_mem_ker hf))
    (RingHom.ker f).mk_malcevSection fun _ ↦ rfl

/-- **Effective First Isomorphism Theorem for Modules**: `M ⧸ LinearMap.ker f ≃ₗ[R] N` is
two-way computable under Mal'cev's encoding. -/
theorem LinearMap.computable_quotKerEquivOfSurjective {R M N : Type*} [Primcodable R] [Ring R]
    [Primcodable M] [AddCommGroup M] [Module R M] [IsComputableModule R M]
    [Primcodable N] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Computable f) (hsurj : Function.Surjective f) :
    let _ : Primcodable (M ⧸ LinearMap.ker f) :=
      (LinearMap.ker f).malcevPrimcodable (f.computablePred_mem_ker hf)
    (f.quotKerEquivOfSurjective hsurj).toEquiv.Computable :=
  let _ : Primcodable (M ⧸ LinearMap.ker f) :=
    (LinearMap.ker f).malcevPrimcodable (f.computablePred_mem_ker hf)
  computable_equiv_of_factor hf
    ((LinearMap.ker f).computable_malcevSection (f.computablePred_mem_ker hf))
    (LinearMap.ker f).mk_malcevSection fun _ ↦ rfl

/-- **Converse Decidability Obstruction**: if `φ x = φ y ↔ r x y` for computable `φ : α → Q` into
`[Primcodable Q]`, then `r` is computable on `α × α`. -/
theorem computablePred_of_computable_quotient_factor {α Q : Type*} [Primcodable α] [Primcodable Q]
    {r : α → α → Prop} {φ : α → Q} (hφ : Computable φ) (hiff : ∀ x y, φ x = φ y ↔ r x y) :
    ComputablePred fun p : α × α ↦ r p.1 p.2 :=
  ((hφ.comp Computable.fst).computablePred_eq (hφ.comp Computable.snd)).of_eq fun p ↦ hiff p.1 p.2

/-- **Mal'cev Quotient Equivalence (`Setoid`)**: `s : Setoid α` is computable iff `Quotient s`
admits a `Primcodable` encoding with computable `Quotient.mk s`. -/
theorem Setoid.computablePred_iff_exists_primcodable_computable_mk {α : Type*} [Primcodable α]
    (s : Setoid α) : ComputablePred (fun p : α × α ↦ s p.1 p.2) ↔
      ∃ (_ : Primcodable (Quotient s)), Computable (Quotient.mk s) :=
  ⟨fun hs ↦ ⟨s.malcevPrimcodable hs, s.computable_mk_malcevPrimcodable hs⟩,
    fun ⟨_, hmk⟩ ↦ computablePred_of_computable_quotient_factor hmk fun _ _ ↦ Quotient.eq⟩

/-- **Mal'cev Quotient Equivalence (`Subgroup`)**: `H ≤ G` is computable iff `G ⧸ H` admits a
`Primcodable` encoding with computable `QuotientGroup.mk`. -/
theorem Subgroup.computablePred_iff_exists_primcodable_computable_mk {G : Type*} [Primcodable G]
    [Group G] [IsComputableGroup G] (H : Subgroup G) : ComputablePred (· ∈ H) ↔
      ∃ (_ : Primcodable (G ⧸ H)), Computable (QuotientGroup.mk : G → G ⧸ H) :=
  H.computablePred_leftRel_iff.symm.trans
    (QuotientGroup.leftRel H).computablePred_iff_exists_primcodable_computable_mk

/-- **Mal'cev Quotient Equivalence (`AddSubgroup`)**: `B ≤ A` is computable iff `A ⧸ B` admits a
`Primcodable` encoding with computable `QuotientAddGroup.mk`. -/
theorem AddSubgroup.computablePred_iff_exists_primcodable_computable_mk {A : Type*} [Primcodable A]
    [AddGroup A] [IsComputableAddGroup A] (B : AddSubgroup A) : ComputablePred (· ∈ B) ↔
      ∃ (_ : Primcodable (A ⧸ B)), Computable (QuotientAddGroup.mk : A → A ⧸ B) :=
  B.computablePred_leftRel_iff.symm.trans
    (QuotientAddGroup.leftRel B).computablePred_iff_exists_primcodable_computable_mk

/-- **Mal'cev Quotient Equivalence (`Ideal`)**: a two-sided ideal `I` is computable iff `R ⧸ I`
admits a `Primcodable` encoding with computable `Ideal.Quotient.mk I`. -/
theorem Ideal.computablePred_iff_exists_primcodable_computable_mk {R : Type*} [Primcodable R]
    [Ring R] [IsComputableRing R] (I : Ideal R) [I.IsTwoSided] :
    ComputablePred (· ∈ I) ↔ ∃ (_ : Primcodable (R ⧸ I)), Computable (Ideal.Quotient.mk I) :=
  (Submodule.computablePred_quotientRel_iff I).symm.trans
    I.quotientRel.computablePred_iff_exists_primcodable_computable_mk

/-- **Mal'cev Quotient Equivalence (`Submodule`)**: `P ≤ M` is computable iff `M ⧸ P` admits a
`Primcodable` encoding with computable `P.mkQ`. -/
theorem Submodule.computablePred_iff_exists_primcodable_computable_mk {R M : Type*}
    [Primcodable R] [Ring R] [Primcodable M] [AddCommGroup M] [Module R M] [IsComputableModule R M]
    (P : Submodule R M) : ComputablePred (· ∈ P) ↔ ∃ (_ : Primcodable (M ⧸ P)), Computable P.mkQ :=
  P.computablePred_quotientRel_iff.symm.trans
    P.quotientRel.computablePred_iff_exists_primcodable_computable_mk

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

/-- Positive finite-quotient witness on `ℤ`: `Ideal.span {(2 : ℤ)}` has a finite nontrivial
computable Mal'cev quotient ring. -/
theorem exists_ideal_int_finite_nontrivial_isComputableRing_quotient :
    ∃ (I : Ideal ℤ) (inst : Primcodable (ℤ ⧸ I)),
      ComputablePred (· ∈ I) ∧ Finite (ℤ ⧸ I) ∧ Nontrivial (ℤ ⧸ I) ∧
      @IsComputableRing (ℤ ⧸ I) inst _ ∧ @Computable _ _ _ inst (Ideal.Quotient.mk I) := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hker : RingHom.ker f = I := by
    ext z; change (z : ZMod 2) = 0 ↔ z ∈ Ideal.span {(2 : ℤ)}
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]; norm_num
  have hI : ComputablePred (· ∈ I) := hker ▸ f.computablePred_mem_ker computable_intCast
  have eZ2 : ℤ ⧸ I ≃+* ZMod 2 := Int.quotientSpanNatEquivZMod 2
  exact ⟨I, I.malcevPrimcodable hI, hI, Finite.of_equiv (ZMod 2) eZ2.symm.toEquiv,
    eZ2.toEquiv.nontrivial, I.isComputableRing_quotient hI, I.computable_mk_malcevPrimcodable hI⟩

/-- Positive infinite-quotient witness on `ℤ × ℤ`: `ker (LinearMap.fst ℤ ℤ ℤ)` has an infinite,
nontrivial, `Denumerable` computable Mal'cev quotient module. -/
theorem exists_submodule_int_prod_infinite_denumerable_isComputableModule_quotient :
    ∃ (P : Submodule ℤ (ℤ × ℤ)) (inst : Denumerable ((ℤ × ℤ) ⧸ P)),
      ComputablePred (· ∈ P) ∧ Infinite ((ℤ × ℤ) ⧸ P) ∧ Nontrivial ((ℤ × ℤ) ⧸ P) ∧
      @IsComputableModule ℤ ((ℤ × ℤ) ⧸ P) _ (@Primcodable.ofDenumerable _ inst) _ _ _ := by
  let f : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ
  have hP : ComputablePred (· ∈ LinearMap.ker f) := f.computablePred_mem_ker Computable.fst
  have e : ((ℤ × ℤ) ⧸ LinearMap.ker f) ≃ₗ[ℤ] ℤ := f.quotKerEquivOfSurjective fun z ↦ ⟨(z, 0), rfl⟩
  have _ : Infinite ((ℤ × ℤ) ⧸ LinearMap.ker f) := Infinite.of_injective e.symm e.symm.injective
  exact ⟨LinearMap.ker f, (LinearMap.ker f).malcevDenumerable hP, hP, inferInstance,
    e.toEquiv.nontrivial, (LinearMap.ker f).isComputableModule_quotient_denumerable hP⟩

private def ceHaltingRel (x y : ℤ) : Prop :=
  x = y ∨ ((∃ m ∈ Nat.Partrec.diagonalHaltingSet, x = (m : ℤ)) ∧
    (∃ n ∈ Nat.Partrec.diagonalHaltingSet, y = (n : ℤ)))

private def ceHaltingSetoid : Setoid ℤ where
  r := ceHaltingRel
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
      trans := fun {_ _ _} hxy hyz ↦ hxy.elim (fun heq ↦ heq ▸ hyz) fun ⟨hx, hy⟩ ↦
        hyz.elim (fun heq ↦ Or.inr ⟨hx, heq ▸ hy⟩) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩ }

/-- Negative witness on `ℤ`: a c.e. equivalence relation on `ℤ` that is not computable and admits no
`Primcodable` quotient encoding with computable canonical projection. -/
theorem exists_setoid_int_rePred_not_computablePred :
    ∃ s : Setoid ℤ, REPred (fun p : ℤ × ℤ ↦ s p.1 p.2) ∧
      ¬ ComputablePred (fun p : ℤ × ℤ ↦ s p.1 p.2) ∧
      ¬ ∃ (_ : Primcodable (Quotient s)), Computable (Quotient.mk s) := by
  let S : Set ℤ := {z | ∃ n ∈ Nat.Partrec.diagonalHaltingSet, (n : ℤ) = z}
  have hS : REPred (· ∈ S) :=
    PaperLib.REPred.image PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet
      (Computable.natCast Computable.id)
  have hre : REPred fun p : ℤ × ℤ ↦ ceHaltingSetoid p.1 p.2 := (computablePred_eq.to_re.or
      ((PaperLib.REPred.preimage (Computable.fst (α := ℤ) (β := ℤ)) hS).and
        (PaperLib.REPred.preimage (Computable.snd (α := ℤ) (β := ℤ)) hS))).of_eq fun p ↦ by
      change (p.1 = p.2 ∨ ((∃ m ∈ Nat.Partrec.diagonalHaltingSet, (m : ℤ) = p.1) ∧
        (∃ n ∈ Nat.Partrec.diagonalHaltingSet, (n : ℤ) = p.2))) ↔ ceHaltingRel p.1 p.2
      simp only [ceHaltingRel, eq_comm]
  have hnot : ¬ ComputablePred fun p : ℤ × ℤ ↦ ceHaltingSetoid p.1 p.2 := fun hcomp ↦ by
    let c₀ : Nat.Partrec.Code := Nat.Partrec.Code.const 0
    have hc₀ : encode c₀ ∈ Nat.Partrec.diagonalHaltingSet := by
      rw [PaperLib.Enumeration.diagonalHaltingSet_eq_setOf_mem_ceSet]
      change encode c₀ ∈ PaperLib.Enumeration.ceSet (encode c₀)
      rw [PaperLib.Enumeration.ceSet_encode, Nat.Partrec.Code.mem_domSet,
        Nat.Partrec.Code.eval_const]
      exact Part.some_dom 0
    refine PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
      ((ComputablePred.computable_of_manyOneReducible ⟨fun n : ℕ ↦ ((n : ℤ), (encode c₀ : ℤ)),
          (Computable.natCast Computable.id).pair (Computable.const (encode c₀ : ℤ)),
          fun _ ↦ Iff.rfl⟩ hcomp).of_eq fun n ↦ ?_)
    change ceHaltingRel (n : ℤ) (encode c₀ : ℤ) ↔ n ∈ Nat.Partrec.diagonalHaltingSet
    simp only [ceHaltingRel, Nat.cast_inj]
    exact ⟨fun h ↦ h.elim (fun hne ↦ hne ▸ hc₀) (fun ⟨⟨m, hm, hnm⟩, _⟩ ↦ hnm ▸ hm),
      fun hn ↦ Or.inr ⟨⟨n, hn, rfl⟩, ⟨encode c₀, hc₀, rfl⟩⟩⟩
  exact ⟨ceHaltingSetoid, hre, hnot,
    ceHaltingSetoid.computablePred_iff_exists_primcodable_computable_mk.mpr.mt hnot⟩

private lemma exists_strictMono_computable_primes :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Computable p ∧ ∀ n, (p n).Prime := by
  have hdiv : ComputablePred fun q : ℕ × ℕ ↦ 2 ≤ q.2 ∧ q.1 % q.2 = 0 :=
    ((Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).computablePred).and
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
        (Primrec.const 0)).computablePred)
  have hex : ComputablePred fun p : ℕ × ℕ ↦ ∃ m < p.2, 2 ≤ m ∧ p.1 % m = 0 :=
    ComputablePred.exists_lt (p := fun a m ↦ 2 ≤ m ∧ a % m = 0) hdiv
  have hcomp_prime : ComputablePred fun n : ℕ ↦ n.Prime :=
    (((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).computablePred).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨fun n : ℕ ↦ (n, n), Computable.id.pair Computable.id, fun _ ↦ Iff.rfl⟩ hex.not)).of_eq
      fun n ↦ by
        rw [Nat.prime_def_lt']; simp only [not_exists, not_and, Nat.dvd_iff_mod_eq_zero]
        exact and_congr_right fun _ ↦ ⟨fun h m h2 hm ↦ h m hm h2, fun h m hm h2 ↦ h m h2 hm⟩
  have hinf : {n : ℕ | n.Prime}.Infinite := fun hfin ↦ by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (hfin.toFinset.sup id + 1)
    exact Nat.not_succ_le_self _
      (hge.trans (hfin.toFinset.le_sup (f := id) (hfin.mem_toFinset.mpr hp)))
  obtain ⟨p, hmono, hp_comp, hrange⟩ :=
    PaperLib.computablePred_and_infinite_iff_exists_strictMono_computable_range.mp
      ⟨hcomp_prime, hinf⟩
  exact ⟨p, hmono, hp_comp, fun n ↦ by
    have hmem : p n ∈ {k : ℕ | k.Prime} := hrange ▸ Set.mem_range_self n
    exact hmem⟩

/-- Negative algebraic witness on `ℚ` over `ℤ`: a c.e. subset `S ⊆ ℚ` whose spanned `ℤ`-submodule
`P = Submodule.span ℤ S ≤ ℚ` is c.e. yet not computable, so `ℚ ⧸ P` admits no `Primcodable`
encoding making `P.mkQ` computable. -/
theorem exists_submodule_int_rat_rePred_span_not_computablePred :
    ∃ (S : Set ℚ), REPred (· ∈ S) ∧ REPred (· ∈ Submodule.span ℤ S) ∧
      ¬ ComputablePred (· ∈ Submodule.span ℤ S) ∧
      ¬ ∃ (_ : Primcodable (ℚ ⧸ Submodule.span ℤ S)), Computable (Submodule.span ℤ S).mkQ := by
  obtain ⟨pr, hmono, hpr_comp, hprime⟩ := exists_strictMono_computable_primes
  let invP : ℕ → ℚ := fun n ↦ ((pr n : ℕ) : ℚ)⁻¹
  have hinv : Computable invP := computable_inv_of_divisionRing.comp (Computable.natCast hpr_comp)
  let S : Set ℚ := {q | ∃ n ∈ Nat.Partrec.diagonalHaltingSet, invP n = q}
  have hS : REPred (· ∈ S) :=
    PaperLib.REPred.image PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet hinv
  let P : Submodule ℤ ℚ := Submodule.span ℤ S
  have hmem_iff : ∀ n : ℕ, n ∈ Nat.Partrec.diagonalHaltingSet ↔ invP n ∈ P := fun n ↦
    ⟨fun hn ↦ Submodule.subset_span ⟨n, hn, rfl⟩, fun hmem ↦ by
      by_contra hn
      let M : Submodule ℤ ℚ :=
        { carrier := {q : ℚ | ∃ m : ℕ, ¬ pr n ∣ m ∧ ∃ a : ℤ, (m : ℚ) * q = (a : ℚ)}
          zero_mem' := ⟨1, (hprime n).not_dvd_one, 0, by simp⟩
          add_mem' := fun {q₁ q₂} ⟨m₁, hc₁, a₁, h₁⟩ ⟨m₂, hc₂, a₂, h₂⟩ ↦
            ⟨m₁ * m₂, fun hd ↦ ((hprime n).dvd_mul.mp hd).elim hc₁ hc₂,
              (m₂ : ℤ) * a₁ + (m₁ : ℤ) * a₂, by
                push_cast
                calc (m₁ : ℚ) * (m₂ : ℚ) * (q₁ + q₂)
                    = (m₂ : ℚ) * ((m₁ : ℚ) * q₁) + (m₁ : ℚ) * ((m₂ : ℚ) * q₂) := by ring
                  _ = (m₂ : ℚ) * (a₁ : ℚ) + (m₁ : ℚ) * (a₂ : ℚ) := by rw [h₁, h₂]⟩
          smul_mem' := fun z _ ⟨m, hc, a, hq⟩ ↦
            ⟨m, hc, z * a, by rw [zsmul_eq_mul, Int.cast_mul, mul_left_comm, hq]⟩ }
      have hle : P ≤ M := Submodule.span_le.mpr fun _ ⟨k, hk, hqk⟩ ↦ by
        subst hqk
        have hne : pr n ≠ pr k := fun h ↦ hn (hmono.injective h ▸ hk)
        have hpos : (pr k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime k).ne_zero
        exact ⟨pr k, fun hd ↦ hne (((hprime k).dvd_iff_eq (hprime n).ne_one).mp hd).symm, 1,
          by simp [invP, mul_inv_cancel₀ hpos]⟩
      obtain ⟨m, hndvd, a, heq⟩ := hle hmem
      have hpos : (pr n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime n).ne_zero
      have hmul : (m : ℚ) = (a : ℚ) * (pr n : ℚ) := by
        calc (m : ℚ) = ((m : ℚ) * invP n) * (pr n : ℚ) := by
              dsimp only [invP]; rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]
          _ = (a : ℚ) * (pr n : ℚ) := by rw [heq]
      have hm_int : (m : ℤ) = a * pr n := by exact_mod_cast hmul
      exact hndvd (Int.ofNat_dvd.mp ⟨a, by rw [hm_int, mul_comm]⟩)⟩
  have hP_not : ¬ ComputablePred (· ∈ P) := fun hP_comp ↦
    PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
      (ComputablePred.computable_of_manyOneReducible ⟨invP, hinv, hmem_iff⟩ hP_comp)
  exact ⟨S, hS, Submodule.rePred_span hS, hP_not,
    P.computablePred_iff_exists_primcodable_computable_mk.mpr.mt hP_not⟩

end
