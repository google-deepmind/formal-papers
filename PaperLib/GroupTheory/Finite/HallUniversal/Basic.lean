/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.DFinsupp.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Philip Hall's Universal Locally Finite Group and Sequential Direct Limits

Permanence of locally finite groups (`TauCeti.Group.IsLocallyFinite`), sequential direct limits of
groups (`PaperLib.Group.SeqDirectLimit`), bundled injective monoid homomorphisms
(`PaperLib.MulEmbedding`, `M ↪* N`), and Philip Hall's 1959 Cayley direct-limit construction of the
unique countable universal ultrahomogeneous locally finite group `PaperLib.Group.HallGroup`
($\mathbb{H}$), establishing countable locally finite universality, back-and-forth uniqueness,
simplicity, non-commutativity, and trivial center. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MulEmbedding`: bundled injective monoid homomorphisms (`M ↪* N`).
- `PaperLib.Group.finMulSupportSubgroup`: restricted direct product subgroup inside `∀ i, G i`.
- `PaperLib.Group.SeqDirectSystem.trans`, `PaperLib.Group.SeqDirectLimit`,
  `PaperLib.Group.SeqDirectLimit.of`, `PaperLib.Group.SeqDirectLimit.lift`,
  `PaperLib.Group.SeqDirectLimit.mapHom`, `PaperLib.Group.SeqDirectLimit.mapMulEquiv`,
  `PaperLib.Group.SeqDirectLimit.mapMulAut`: sequential direct limits of groups and functoriality.
- `PaperLib.Group.IsUniversalForFiniteGroups`, `PaperLib.Group.IsUltrahomogeneousForFinite`,
  `PaperLib.Group.IsWeaklyHomogeneousForFinite`: finite universality and homogeneity predicates.
- `PaperLib.Group.HallStage`, `PaperLib.Group.hallStep`, `PaperLib.Group.HallGroup`: Philip
  Hall's Cayley direct-limit construction of the universal locally finite group $\mathbb{H}$.

## Main results

- `PaperLib.Group.IsLocallyFinite.of_injective`, `PaperLib.Group.IsLocallyFinite.instSubgroup`,
  `PaperLib.Group.IsLocallyFinite.of_surjective`, `PaperLib.Group.IsLocallyFinite.of_mulEquiv`,
  `PaperLib.Group.isLocallyFinite_congr`, `PaperLib.Group.IsLocallyFinite.instQuotientGroup`,
  `PaperLib.Group.IsLocallyFinite.instProd`,
  `PaperLib.Group.IsLocallyFinite.instPiOfFiniteIndex`,
  `PaperLib.Group.IsLocallyFinite.instIsLocallyFinitePiOfFinite`,
  `PaperLib.Group.IsLocallyFinite.card_closure_pi_le`,
  `PaperLib.Group.IsLocallyFinite.instMultiplicativeDFinsupp`,
  `PaperLib.Group.not_isLocallyFinite_pi_zmod`: permanence of local finiteness and unrestricted
  product counterexample.
- `PaperLib.Group.SeqDirectLimit.mapHom_id`, `PaperLib.Group.SeqDirectLimit.mapHom_comp`:
  functoriality of sequential direct limits of groups.
- `PaperLib.Group.isWeaklyHomogeneousForFinite_iff`,
  `PaperLib.Group.exists_conj_toPerm_of_mulEquiv`: characterization of weak homogeneity on locally
  finite groups and Hall's Cayley conjugacy lemma.
- `PaperLib.Group.HallGroup.isUniversalForFiniteGroups`,
  `PaperLib.Group.HallGroup.isUltrahomogeneousForFinite`,
  `PaperLib.Group.HallGroup.isWeaklyHomogeneousForFinite`,
  `PaperLib.Group.HallGroup.nonempty_mulEmbedding`,
  `PaperLib.Group.HallGroup.nonempty_mulEquiv_of_isWeaklyHomogeneousForFinite`,
  `PaperLib.Group.HallGroup.nonempty_mulEquiv_iff`,
  `PaperLib.Group.HallGroup.instIsSimpleGroup`, `PaperLib.Group.HallGroup.not_isMulCommutative`,
  `PaperLib.Group.HallGroup.center_eq_bot`: universality, back-and-forth uniqueness, simplicity,
  non-commutativity, and trivial center of $\mathbb{H}$.

## References

- P. Hall, *Some Constructions for Locally Finite Groups*, J. London Math. Soc. **s1-34** (1959),
  no. 3, 305–319, `doi:10.1112/jlms/s1-34.3.305`.
- O. H. Kegel and B. A. F. Wehrfritz, *Locally Finite Groups*, North-Holland Mathematical Library
  **3**, North-Holland, Amsterdam, 1973, ISBN 978-0-7204-2104-0.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`,
  ISBN 978-0-387-94461-6.
* Su Gao, Feng Li, *On the Isomorphism Relation for Omnigenous Locally Finite Groups*,
  arXiv:2507.03907 (2025) (source licensed under CC BY 4.0).
-/

public section
universe u v

namespace PaperLib

/-! ### 1. Bundled Multiplicative Embeddings -/

/-- A bundled injective monoid homomorphism between multiplicative unital magmas `M` and `N`. -/
@[ext] structure MulEmbedding (M N : Type*) [MulOneClass M] [MulOneClass N] extends M →* N, M ↪ N

/-- Reinterpret a bundled multiplicative embedding as an injective function embedding. -/
add_decl_doc MulEmbedding.toEmbedding

namespace MulEmbedding
/-- Scoped notation `M ↪* N` for bundled injective monoid homomorphisms (`MulEmbedding M N`). -/
scoped infixr:25 " ↪* " => MulEmbedding

section Basic
variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
/-- Function coercion for `MulEmbedding`. -/
instance instFunLike : FunLike (M ↪* N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Embedding coercion for `MulEmbedding`. -/
instance instEmbeddingLike : EmbeddingLike (M ↪* N) M N := { injective' := fun f ↦ f.inj' }

/-- Unital multiplicative homomorphism class instance for `MulEmbedding`. -/
instance instMonoidHomClass : MonoidHomClass (M ↪* N) M N :=
  { map_mul := fun f ↦ f.map_mul', map_one := fun f ↦ f.map_one' }

@[simp] theorem toMonoidHom_apply (f : M ↪* N) (x : M) : f.toMonoidHom x = f x := by rfl

@[simp] theorem coe_toMonoidHom (f : M ↪* N) : (f.toMonoidHom : M → N) = f := by rfl

/-- Every `MulEmbedding` is injective. -/
protected theorem injective (f : MulEmbedding M N) : Function.Injective f :=
  EmbeddingLike.injective f

/-- Construct a `MulEmbedding` from a `MonoidHom` and a proof of injectivity. -/
def ofInjective (f : M →* N) (hf : Function.Injective f) : M ↪* N :=
  { toMonoidHom := f, inj' := hf }

theorem ofInjective_def (f : M →* N) (hf : Function.Injective f) :
    ofInjective f hf = { toMonoidHom := f, inj' := hf } := by rfl

@[simp, grind =] theorem ofInjective_apply (f : M →* N) (hf : Function.Injective f) (x : M) :
    ofInjective f hf x = f x := by rfl

@[simp] theorem toMonoidHom_ofInjective (f : M →* N) (hf : Function.Injective f) :
    (ofInjective f hf).toMonoidHom = f := by rfl

/-- Composition of multiplicative embeddings `M ↪* N` and `N ↪* P`. -/
protected def trans (f : M ↪* N) (g : N ↪* P) : M ↪* P :=
  ofInjective (g.toMonoidHom.comp f.toMonoidHom) (g.injective.comp f.injective)

@[simp, grind =] theorem trans_apply (f : M ↪* N) (g : N ↪* P) (x : M) :
    f.trans g x = g (f x) := by rfl
end Basic
/-- The identity multiplicative embedding `M ↪* M`. -/
protected def refl (M : Type*) [MulOneClass M] : M ↪* M :=
  ofInjective (MonoidHom.id M) Function.injective_id

@[simp, grind =] theorem refl_apply {M : Type*} [MulOneClass M] (x : M) :
    MulEmbedding.refl M x = x := by rfl
end MulEmbedding

open scoped MulEmbedding

/-- View a multiplicative equivalence `M ≃* N` as a multiplicative embedding `M ↪* N`. -/
def MulEmbedding.ofMulEquiv {M N : Type*} [MulOneClass M] [MulOneClass N] (e : M ≃* N) : M ↪* N :=
  MulEmbedding.ofInjective e.toMonoidHom e.injective

@[simp, grind =] theorem MulEmbedding.ofMulEquiv_apply {M N : Type*} [MulOneClass M]
    [MulOneClass N] (e : M ≃* N) (x : M) : MulEmbedding.ofMulEquiv e x = e x := by rfl

/-! ### 2. Permanence of Local Finiteness -/

namespace Group
namespace IsLocallyFinite
/-- Local finiteness descends along any injective group homomorphism. -/
theorem of_injective {G H : Type*} [Group G] [Group H] [TauCeti.Group.IsLocallyFinite H]
    (f : G →* H) (hf : Function.Injective f) : TauCeti.Group.IsLocallyFinite G :=
  ⟨fun s hs ↦ by
    have hfin := TauCeti.Group.IsLocallyFinite.finite_closure (f '' s) (hs.image f)
    rw [← MonoidHom.map_closure f s] at hfin
    exact Finite.of_injective
      (fun x : Subgroup.closure s ↦ (⟨f x.val, Subgroup.mem_map_of_mem f x.property⟩ :
        (Subgroup.closure s).map f))
      (fun _ _ hxy ↦ Subtype.ext (hf (Subtype.ext_iff.mp hxy)))⟩

/-- Every subgroup of a locally finite group is locally finite. -/
scoped instance instSubgroup {G : Type*} [Group G] [TauCeti.Group.IsLocallyFinite G]
    (H : Subgroup G) : TauCeti.Group.IsLocallyFinite H :=
  of_injective H.subtype H.subtype_injective

/-- Local finiteness is preserved along any surjective group homomorphism. -/
theorem of_surjective {G H : Type*} [Group G] [Group H] [TauCeti.Group.IsLocallyFinite G]
    (f : G →* H) (hf : Function.Surjective f) : TauCeti.Group.IsLocallyFinite H :=
  ⟨fun s hs ↦ by
    have := hs.to_subtype; let pre : s → G := fun x ↦ (hf x.val).choose
    have hpre : ∀ x : s, f (pre x) = x.val := fun x ↦ (hf x.val).choose_spec
    have himg : f '' Set.range pre = s := Set.ext fun y ↦
      ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [hpre]; exact x.property,
       fun hy ↦ ⟨pre ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hpre _⟩⟩
    have := TauCeti.Group.IsLocallyFinite.finite_closure (Set.range pre) (Set.finite_range pre)
    have hcoe : (Subgroup.closure s : Set H) = f '' (Subgroup.closure (Set.range pre) : Set G) := by
      rw [← Subgroup.coe_map, MonoidHom.map_closure, himg]
    exact (hcoe ▸ (Set.toFinite (Subgroup.closure (Set.range pre) : Set G)).image f).to_subtype⟩

/-- Local finiteness transfers across a multiplicative equivalence. -/
theorem of_mulEquiv {G H : Type*} [Group G] [Group H] [TauCeti.Group.IsLocallyFinite G]
    (e : G ≃* H) : TauCeti.Group.IsLocallyFinite H := of_surjective e.toMonoidHom e.surjective

/-- Every quotient group of a locally finite group by a normal subgroup is locally finite. -/
scoped instance instQuotientGroup {G : Type*} [Group G] [TauCeti.Group.IsLocallyFinite G]
    (N : Subgroup G) [N.Normal] : TauCeti.Group.IsLocallyFinite (G ⧸ N) :=
  of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Binary direct product of locally finite groups is locally finite. -/
scoped instance instProd {G H : Type*} [Group G] [Group H] [TauCeti.Group.IsLocallyFinite G]
    [TauCeti.Group.IsLocallyFinite H] : TauCeti.Group.IsLocallyFinite (G × H) :=
  ⟨fun s hs ↦ by
    let H₁ := Subgroup.closure (Prod.fst '' s); let H₂ := Subgroup.closure (Prod.snd '' s)
    have : Finite H₁ := TauCeti.Group.IsLocallyFinite.finite_closure _ (hs.image Prod.fst)
    have : Finite H₂ := TauCeti.Group.IsLocallyFinite.finite_closure _ (hs.image Prod.snd)
    have hle : Subgroup.closure s ≤ H₁.prod H₂ := (Subgroup.closure_le _).mpr fun x hx ↦
      ⟨Subgroup.subset_closure ⟨x, hx, rfl⟩, Subgroup.subset_closure ⟨x, hx, rfl⟩⟩
    have : Finite (H₁.prod H₂) := Finite.of_equiv (H₁ × H₂) (Subgroup.prodEquiv H₁ H₂).symm
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)⟩

/-- Direct product of a finite family of locally finite groups is locally finite. -/
scoped instance instPiOfFiniteIndex {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TauCeti.Group.IsLocallyFinite (G i)] : TauCeti.Group.IsLocallyFinite (∀ i, G i) :=
  ⟨fun s hs ↦ by
    let H : ∀ i, Subgroup (G i) := fun i ↦ Subgroup.closure ((fun f : ∀ j, G j ↦ f i) '' s)
    have : ∀ i, Finite (H i) := fun i ↦ TauCeti.Group.IsLocallyFinite.finite_closure _ (hs.image _)
    have hle : ∀ i, Subgroup.closure s ≤ (H i).comap (Pi.evalMonoidHom G i) := fun i ↦
      (Subgroup.closure_le _).mpr fun y hy ↦ Subgroup.subset_closure ⟨y, hy, rfl⟩
    exact Finite.of_injective (fun x : Subgroup.closure s ↦ (fun i ↦ ⟨x.val i,
      hle i x.property⟩ : ∀ i, H i))
      (fun _ _ hxy ↦ Subtype.ext (funext fun i ↦ congr_arg Subtype.val (congr_fun hxy i)))⟩

private theorem exists_injective_closure_pi {I : Type*} {F : Type*} [Group F]
    (s : Set (I → F)) :
    ∃ f : Subgroup.closure s → (Set.range (fun (i : I) (x : s) ↦ x.val i) → F),
      Function.Injective f := by
  let prof : I → (s → F) := fun i x ↦ x.val i
  let rep : Set.range prof → I := fun p ↦ p.property.choose
  have hrep : ∀ p : Set.range prof, prof (rep p) = p.val := fun p ↦ p.property.choose_spec
  have heq : ∀ i : I, Subgroup.closure s ≤ MonoidHom.eqLocus (Pi.evalMonoidHom (fun _ ↦ F) i)
      (Pi.evalMonoidHom (fun _ ↦ F) (rep ⟨prof i, ⟨i, rfl⟩⟩)) := fun i ↦
    (Subgroup.closure_le _).mpr fun x hx ↦ (congr_fun (hrep ⟨prof i, ⟨i, rfl⟩⟩) ⟨x, hx⟩).symm
  refine ⟨fun (g : Subgroup.closure s) (p : Set.range prof) ↦ g.val (rep p), fun g₁ g₂ hg ↦ ?_⟩
  ext i
  exact (heq i g₁.property).trans ((congr_fun hg ⟨prof i, ⟨i, rfl⟩⟩).trans (heq i g₂.property).symm)

/-- Explicit double-exponential cardinality bound `|⟨s⟩| ≤ |F| ^ |F| ^ |s|` for finitely generated
subgroups of an unrestricted direct power `I → F` of a finite group `F`. -/
theorem card_closure_pi_le {I : Type*} {F : Type*} [Group F] [Finite F]
    (s : Set (I → F)) (hs : s.Finite) :
    Nat.card (Subgroup.closure s) ≤ Nat.card F ^ (Nat.card F ^ s.ncard) := by
  have := hs.to_subtype
  let prof : I → (s → F) := fun i x ↦ x.val i
  obtain ⟨f, hf⟩ := exists_injective_closure_pi s
  have hle₁ : Nat.card (Subgroup.closure s) ≤ Nat.card (Set.range prof → F) :=
    Nat.card_le_card_of_injective f hf
  have hprof : Nat.card (Set.range prof) ≤ Nat.card (s → F) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hpow₁ : Nat.card (s → F) = Nat.card F ^ s.ncard := by
    rw [Nat.card_fun, Nat.card_coe_set_eq]
  calc Nat.card (Subgroup.closure s)
      ≤ Nat.card (Set.range prof → F) := hle₁
    _ = Nat.card F ^ Nat.card (Set.range prof) := Nat.card_fun
    _ ≤ Nat.card F ^ Nat.card (s → F) := Nat.pow_le_pow_right Nat.card_pos hprof
    _ = Nat.card F ^ (Nat.card F ^ s.ncard) := by rw [hpow₁]

/-- An unrestricted direct power `I → F` of a finite group `F` is locally finite. -/
scoped instance instIsLocallyFinitePiOfFinite {I : Type*} {F : Type*} [Group F] [Finite F] :
    TauCeti.Group.IsLocallyFinite (I → F) :=
  ⟨fun s hs ↦ by
    have := hs.to_subtype
    obtain ⟨f, hf⟩ := exists_injective_closure_pi s
    exact Finite.of_injective f hf⟩
end IsLocallyFinite

open scoped IsLocallyFinite

/-- Local finiteness is invariant under group isomorphism. -/
theorem isLocallyFinite_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    TauCeti.Group.IsLocallyFinite G ↔ TauCeti.Group.IsLocallyFinite H :=
  ⟨fun _ ↦ IsLocallyFinite.of_mulEquiv e, fun _ ↦ IsLocallyFinite.of_mulEquiv e.symm⟩

/-- The restricted (finitely supported) direct product subgroup inside `∀ i, G i`. -/
def finMulSupportSubgroup {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := {f | {i : ι | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (hf.union hg).subset fun i hi ↦ by
    by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  inv_mem' {f} hf := hf.subset fun i hi ↦ by simpa using hi

@[simp, grind =] theorem mem_finMulSupportSubgroup_iff {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {f : ∀ i, G i} :
    f ∈ finMulSupportSubgroup G ↔ {i : ι | f i ≠ 1}.Finite := by rfl

/-- Countability of `finMulSupportSubgroup G` over a countable index type with countable factors. -/
instance instCountableFinMulSupportSubgroup {ι : Type*} [Countable ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Countable (G i)] : Countable (finMulSupportSubgroup G) := by
  classical
  let graph : finMulSupportSubgroup G → Finset (Σ i : ι, G i) := fun f ↦
    (mem_finMulSupportSubgroup_iff.mp f.property).toFinset.image fun i ↦ ⟨i, f.val i⟩
  have hsub : ∀ {f₁ f₂ : finMulSupportSubgroup G}, graph f₁ = graph f₂ →
      ∀ i, f₁.val i ≠ 1 → f₁.val i = f₂.val i := fun {f₁ f₂} h i hi ↦ by
    have hmem : (⟨i, f₁.val i⟩ : Σ j, G j) ∈ graph f₂ :=
      h ▸ Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hi)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rcases Sigma.mk.inj_iff.mp hj with ⟨rfl, hval⟩; exact (eq_of_heq hval).symm
  refine Function.Injective.countable (f := graph) fun f₁ f₂ h ↦ Subtype.ext (funext fun i ↦ ?_)
  by_cases hi₁ : f₁.val i = 1
  · exact if hi₂ : f₂.val i = 1 then hi₁.trans hi₂.symm else (hsub h.symm i hi₂).symm
  · exact hsub h i hi₁

/-- Restricted direct product `finMulSupportSubgroup G` of locally finite groups is locally
finite. -/
instance instIsLocallyFiniteFinMulSupportSubgroup {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TauCeti.Group.IsLocallyFinite (G i)] :
    TauCeti.Group.IsLocallyFinite (finMulSupportSubgroup G) :=
  ⟨fun s hs ↦ by
    let J : Set ι := ⋃ f ∈ s, {i : ι | f.val i ≠ 1}
    have := (hs.biUnion fun f _ ↦ mem_finMulSupportSubgroup_iff.mp f.property).to_subtype
    let res : finMulSupportSubgroup G →* (∀ j : J, G j.val) :=
      { toFun := fun g j ↦ g.val j.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hker : ∀ i, i ∉ J → Subgroup.closure s ≤
        ((Pi.evalMonoidHom G i).comp (finMulSupportSubgroup G).subtype).ker := fun i hi ↦
      (Subgroup.closure_le _).mpr fun f hf ↦ by by_contra hne; exact hi (Set.mem_biUnion hf hne)
    have hfin := TauCeti.Group.IsLocallyFinite.finite_closure (res '' s) (hs.image res)
    rw [← MonoidHom.map_closure res s] at hfin
    refine Finite.of_injective
      (fun g : Subgroup.closure s ↦
        (⟨res g.val, Subgroup.mem_map_of_mem _ g.property⟩ : (Subgroup.closure s).map res))
      fun g₁ g₂ hg ↦ Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    by_cases hi : i ∈ J
    · exact congr_fun (Subtype.ext_iff.mp hg) ⟨i, hi⟩
    · exact (hker i hi g₁.property).trans (hker i hi g₂.property).symm⟩

/-- Unrestricted product `∀ n : ℕ, Multiplicative (ZMod (n + 2))` is not locally finite. -/
theorem not_isLocallyFinite_pi_zmod :
    ¬ TauCeti.Group.IsLocallyFinite (∀ n : ℕ, Multiplicative (ZMod (n + 2))) := by
  intro hLF
  let a : ∀ n : ℕ, Multiplicative (ZMod (n + 2)) := fun n ↦ Multiplicative.ofAdd (1 : ZMod (n + 2))
  obtain ⟨m, hm_pos, hm_eq⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (TauCeti.Group.IsLocallyFinite.isMulTorsion a)
  have hcast : ((m : ℕ) : ZMod (m - 1 + 2)) = 0 := by
    simpa [a, ← ofAdd_nsmul] using congr_fun hm_eq (m - 1)
  have := Nat.le_of_dvd hm_pos ((ZMod.natCast_eq_zero_iff m (m - 1 + 2)).mp hcast); omega

/-- `Multiplicative (Π₀ i, β i)` is locally finite when every `Multiplicative (β i)` is. -/
scoped instance IsLocallyFinite.instMultiplicativeDFinsupp {ι : Type*} {β : ι → Type*}
    [∀ i, AddGroup (β i)] [∀ i, TauCeti.Group.IsLocallyFinite (Multiplicative (β i))] :
    TauCeti.Group.IsLocallyFinite (Multiplicative (Π₀ i, β i)) := by
  let emb : Multiplicative (Π₀ i, β i) →*
      finMulSupportSubgroup (fun i ↦ Multiplicative (β i)) :=
    { toFun := fun f ↦ ⟨fun i ↦ Multiplicative.ofAdd (Multiplicative.toAdd f i), by
        rcases (Multiplicative.toAdd f).support' with ⟨s, hs⟩; classical
        exact s.toFinset.finite_toSet.subset fun i hi ↦ Finset.mem_coe.mpr
          (Multiset.mem_toFinset.mpr ((hs i).resolve_right (by simpa using hi)))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact IsLocallyFinite.of_injective emb fun f g hfg ↦
    Multiplicative.toAdd.injective (DFinsupp.ext fun i ↦
      Multiplicative.ofAdd.injective (congr_fun (congr_arg Subtype.val hfg) i))

/-! ### 3. Sequential Direct Limits of Groups -/

namespace SeqDirectSystem
variable {G : ℕ → Type u} [∀ n, Group (G n)]
/-- Iterated transition homomorphism `G i →* G j` for `i ≤ j` in a sequential direct system. -/
def trans (φ : ∀ n, G n →* G (n + 1)) (i : ℕ) : ∀ (j : ℕ), i ≤ j → (G i →* G j)
  | 0, hij => Nat.eq_zero_of_le_zero hij ▸ MonoidHom.id (G i)
  | j + 1, hij => if h : i ≤ j then (φ j).comp (trans φ i j h)
                  else Nat.le_antisymm hij (Nat.gt_of_not_le h) ▸ MonoidHom.id (G i)

@[simp] theorem trans_refl (φ : ∀ n, G n →* G (n + 1)) (i : ℕ) :
    trans φ i i le_rfl = MonoidHom.id (G i) := by cases i <;> simp [trans]

@[simp] theorem trans_succ (φ : ∀ n, G n →* G (n + 1)) (i : ℕ) :
    trans φ i (i + 1) (Nat.le_succ i) = φ i := by simp [trans]

@[simp] theorem trans_trans (φ : ∀ n, G n →* G (n + 1)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (trans φ j k hjk).comp (trans φ i j hij) = trans φ i k (hij.trans hjk) := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hjk; obtain rfl := Nat.eq_zero_of_le_zero hij; simp
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · simp only [trans, hjk', hij.trans hjk', ↓reduceDIte]; rw [MonoidHom.comp_assoc, ih hjk']
    · obtain rfl : j = k + 1 := Nat.le_antisymm hjk (Nat.gt_of_not_le hjk')
      rw [trans_refl, MonoidHom.id_comp]

@[simp] theorem trans_trans_apply (φ : ∀ n, G n →* G (n + 1)) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (x : G i) :
    trans φ j k hjk (trans φ i j hij x) = trans φ i k (hij.trans hjk) x :=
  DFunLike.congr_fun (trans_trans φ hij hjk) x

/-- If every step homomorphism `φ n` is injective, then `trans φ i j hij` is injective. -/
theorem trans_injective {φ : ∀ n, G n →* G (n + 1)} (hinj : ∀ n, Function.Injective (φ n))
    {i j : ℕ} (hij : i ≤ j) : Function.Injective (trans φ i j hij) := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; simpa using Function.injective_id
  | succ j ih =>
    by_cases hij' : i ≤ j
    · simp only [trans, hij', ↓reduceDIte, MonoidHom.coe_comp]; exact (hinj j).comp (ih hij')
    · obtain rfl : i = j + 1 := Nat.le_antisymm hij (Nat.gt_of_not_le hij')
      simpa using Function.injective_id

/-- `SeqDirectSystem.trans φ` forms a Mathlib `DirectedSystem` over `ℕ`. -/
instance instDirectedSystem (φ : ∀ n, G n →* G (n + 1)) :
    DirectedSystem G (fun i j hij ↦ trans φ i j hij) where
  map_self i x := DFunLike.congr_fun (trans_refl φ i) x
  map_map {_ _ _} hij hjk x := trans_trans_apply φ hij hjk x
end SeqDirectSystem

/-- Sequential direct limit $\varinjlim_{n \in \mathbb{N}} G_n$ along `φ n : G n →* G (n + 1)`. -/
def SeqDirectLimit (G : ℕ → Type u) [∀ n, Group (G n)] (φ : ∀ n, G n →* G (n + 1)) : Type u :=
  DirectLimit G (fun i j hij ↦ SeqDirectSystem.trans φ i j hij)

theorem SeqDirectLimit_def (G : ℕ → Type u) [∀ n, Group (G n)] (φ : ∀ n, G n →* G (n + 1)) :
    SeqDirectLimit G φ = DirectLimit G (fun i j hij ↦ SeqDirectSystem.trans φ i j hij) := by rfl

namespace SeqDirectLimit
section Basic
variable {G : ℕ → Type u} [∀ n, Group (G n)] {φ : ∀ n, G n →* G (n + 1)}
/-- Group structure on `SeqDirectLimit G φ`. -/
noncomputable instance instGroup (G : ℕ → Type u) [∀ n, Group (G n)]
    (φ : ∀ n, G n →* G (n + 1)) : Group (SeqDirectLimit G φ) :=
  inferInstanceAs (Group (DirectLimit G (fun i j hij ↦ SeqDirectSystem.trans φ i j hij)))

/-- Canonical homomorphism from the `i`-th stage `G i` into `SeqDirectLimit G φ`. -/
noncomputable def of (G : ℕ → Type u) [∀ n, Group (G n)] (φ : ∀ n, G n →* G (n + 1))
    (i : ℕ) : G i →* SeqDirectLimit G φ where
  toFun x := (⟦⟨i, x⟩⟧ : DirectLimit G (fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn))
  map_one' := (DirectLimit.one_def (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) i).symm
  map_mul' x y :=
    (DirectLimit.mul_def (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) i x y).symm

/-- Applying `of` after `SeqDirectSystem.trans φ i j hij` agrees with `of G φ i`. -/
theorem of_trans_apply {i j : ℕ} (hij : i ≤ j) (x : G i) :
    of G φ j (SeqDirectSystem.trans φ i j hij x) = of G φ i x := DirectLimit.mk_apply i j x hij

@[simp] theorem of_comp_step (i : ℕ) : (of G φ (i + 1)).comp (φ i) = of G φ i :=
  MonoidHom.ext fun x ↦ by simpa using of_trans_apply (φ := φ) (Nat.le_succ i) x

@[simp, grind =] theorem of_step_apply (i : ℕ) (x : G i) :
    of G φ (i + 1) (φ i x) = of G φ i x := DFunLike.congr_fun (of_comp_step i) x

/-- Every element of `SeqDirectLimit G φ` comes from some stage `G i`. -/
theorem exists_of (z : SeqDirectLimit G φ) : ∃ i x, of G φ i x = z := by
  obtain ⟨i, x, rfl⟩ :=
    DirectLimit.exists_eq_mk (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) z
  exact ⟨i, x, rfl⟩

private theorem exists_of₂ (z₁ z₂ : SeqDirectLimit G φ) :
    ∃ i x₁ x₂, of G φ i x₁ = z₁ ∧ of G φ i x₂ = z₂ := by
  obtain ⟨i, x₁, x₂, rfl, rfl⟩ :=
    DirectLimit.exists_eq_mk₂ (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) z₁ z₂
  exact ⟨i, x₁, x₂, rfl, rfl⟩

/-- Any finite family of elements in `SeqDirectLimit G φ` lifts simultaneously to a single stage. -/
theorem exists_finset_of {α : Type*} [Finite α] (f : α → SeqDirectLimit G φ) :
    ∃ i : ℕ, ∃ g : α → G i, ∀ a, of G φ i (g a) = f a := by
  classical
  cases nonempty_fintype α; choose idx val hval using fun a ↦ exists_of (f a)
  exact ⟨Finset.univ.sup idx, fun a ↦ SeqDirectSystem.trans φ (idx a) (Finset.univ.sup idx)
    (Finset.le_sup (Finset.mem_univ a)) (val a), fun a ↦ by rw [of_trans_apply, hval]⟩

/-- If every step homomorphism `φ n` is injective, then every `of G φ i` is injective. -/
theorem of_injective (hinj : ∀ n, Function.Injective (φ n)) (i : ℕ) :
    Function.Injective (of G φ i) :=
  DirectLimit.mk_injective (fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn)
    (fun _ _ hij ↦ SeqDirectSystem.trans_injective hinj hij) i

/-- Under injective step maps, `of G φ i x = of G φ j y` (`i ≤ j`) iff `trans` maps `x` to `y`. -/
theorem of_eq_of_iff_of_injective (hinj : ∀ n, Function.Injective (φ n)) {i j : ℕ} (hij : i ≤ j)
    {x : G i} {y : G j} : of G φ i x = of G φ j y ↔ SeqDirectSystem.trans φ i j hij x = y := by
  rw [← of_trans_apply hij x]; exact (of_injective hinj j).eq_iff

/-- Homomorphisms out of `SeqDirectLimit G φ` are determined on `of G φ n`. -/
theorem hom_ext {H : Type*} [Group H] {g₁ g₂ : SeqDirectLimit G φ →* H}
    (h : ∀ n, g₁.comp (of G φ n) = g₂.comp (of G φ n)) : g₁ = g₂ := by
  ext z; obtain ⟨n, x, rfl⟩ := exists_of z; exact DFunLike.congr_fun (h n) x

private theorem compat_trans_of_step {H : Type*} [Group H] (f : ∀ n, G n →* H)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) {i j : ℕ} (hij : i ≤ j) (x : G i) :
    f i x = f j (SeqDirectSystem.trans φ i j hij x) := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; simp
  | succ j ih =>
    by_cases hij' : i ≤ j
    · simp only [SeqDirectSystem.trans, hij', ↓reduceDIte, MonoidHom.coe_comp, Function.comp_apply]
      rw [hf, ih hij']
    · obtain rfl : i = j + 1 := Nat.le_antisymm hij (Nat.gt_of_not_le hij'); simp

/-- Universal colimit property of `SeqDirectLimit`: compatible homomorphisms induce a lift. -/
noncomputable def lift {H : Type*} [Group H] (f : ∀ n, G n →* H)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) : SeqDirectLimit G φ →* H where
  toFun := DirectLimit.lift (fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) (fun n x ↦ f n x)
    (fun _ _ hij x ↦ compat_trans_of_step f hf hij x)
  map_one' := DirectLimit.lift_one (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) f _
  map_mul' := DirectLimit.lift_mul (f := fun m n hmn ↦ SeqDirectSystem.trans φ m n hmn) f _

@[simp, grind =] theorem lift_of {H : Type*} [Group H] (f : ∀ n, G n →* H)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) (i : ℕ) (x : G i) :
    lift f hf (of G φ i x) = f i x := by rfl

@[simp] theorem lift_comp_of {H : Type*} [Group H] (f : ∀ n, G n →* H)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) (i : ℕ) : (lift f hf).comp (of G φ i) = f i :=
  MonoidHom.ext (lift_of f hf i)

/-- Uniqueness in the universal property of `SeqDirectLimit`. -/
theorem lift_unique {H : Type*} [Group H] (f : ∀ n, G n →* H)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) {F : SeqDirectLimit G φ →* H}
    (hF : ∀ n, F.comp (of G φ n) = f n) : F = lift f hf :=
  hom_ext fun n ↦ (hF n).trans (lift_comp_of f hf n).symm

/-- Countability of `SeqDirectLimit G φ` when every stage `G n` is countable. -/
instance instCountable [∀ n, Countable (G n)] : Countable (SeqDirectLimit G φ) :=
  inferInstanceAs (Countable (Quotient _))

/-- Local finiteness of `SeqDirectLimit G φ` when every stage `G n` is locally finite. -/
instance instIsLocallyFinite [∀ n, TauCeti.Group.IsLocallyFinite (G n)] :
    TauCeti.Group.IsLocallyFinite (SeqDirectLimit G φ) :=
  ⟨fun s hs ↦ by
    have := hs.to_subtype; obtain ⟨i, g, hg⟩ := exists_finset_of (fun x : s ↦ x.val)
    have himg : of G φ i '' Set.range g = s := Set.ext fun y ↦
      ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [hg]; exact x.property,
       fun hy ↦ ⟨g ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hg _⟩⟩
    have := TauCeti.Group.IsLocallyFinite.finite_closure (Set.range g) (Set.finite_range g)
    have hcoe : (Subgroup.closure s : Set (SeqDirectLimit G φ)) =
        of G φ i '' (Subgroup.closure (Set.range g) : Set (G i)) := by
      rw [← Subgroup.coe_map, MonoidHom.map_closure, himg]
    exact (hcoe ▸ (Set.toFinite (Subgroup.closure (Set.range g) : Set (G i))).image
      (of G φ i)).to_subtype⟩
end Basic

section Functoriality
variable {G : ℕ → Type u} {G' : ℕ → Type v} [∀ n, Group (G n)] [∀ n, Group (G' n)]
  {φ : ∀ n, G n →* G (n + 1)} {φ' : ∀ n, G' n →* G' (n + 1)}
/-- Functorial homomorphism `SeqDirectLimit G φ →* SeqDirectLimit G' φ'`. -/
noncomputable def mapHom (f : ∀ n, G n →* G' n)
    (hf : ∀ n x, f (n + 1) (φ n x) = φ' n (f n x)) : SeqDirectLimit G φ →* SeqDirectLimit G' φ' :=
  lift (fun n ↦ (of G' φ' n).comp (f n)) fun n x ↦ by
    simp only [MonoidHom.coe_comp, Function.comp_apply, hf, of_step_apply]

@[simp, grind =] theorem mapHom_of (f : ∀ n, G n →* G' n)
    (hf : ∀ n x, f (n + 1) (φ n x) = φ' n (f n x)) (i : ℕ) (x : G i) :
    mapHom f hf (of G φ i x) = of G' φ' i (f i x) := by rfl

/-- Functoriality on identity: `mapHom` of the identity family is `MonoidHom.id`. -/
@[simp] theorem mapHom_id
    (h : ∀ n x, MonoidHom.id (G (n + 1)) (φ n x) = φ n (MonoidHom.id (G n) x)) :
    mapHom (fun n ↦ MonoidHom.id (G n)) h = MonoidHom.id (SeqDirectLimit G φ) :=
  hom_ext fun _ ↦ by ext _; rfl

/-- Functoriality on composition: `mapHom` respects stagewise composition of compatible maps. -/
theorem mapHom_comp {G'' : ℕ → Type*} [∀ n, Group (G'' n)] {φ'' : ∀ n, G'' n →* G'' (n + 1)}
    (g : ∀ n, G' n →* G'' n) (hg : ∀ n x, g (n + 1) (φ' n x) = φ'' n (g n x))
    (f : ∀ n, G n →* G' n) (hf : ∀ n x, f (n + 1) (φ n x) = φ' n (f n x))
    (hgf : ∀ n x, ((g (n + 1)).comp (f (n + 1))) (φ n x) = φ'' n (((g n).comp (f n)) x)) :
    mapHom (fun n ↦ (g n).comp (f n)) hgf = (mapHom g hg).comp (mapHom f hf) :=
  hom_ext fun _ ↦ by ext _; rfl

/-- Functorial group isomorphism `SeqDirectLimit G φ ≃* SeqDirectLimit G' φ'`. -/
noncomputable def mapMulEquiv (e : ∀ n, G n ≃* G' n)
    (he : ∀ n x, e (n + 1) (φ n x) = φ' n (e n x)) : SeqDirectLimit G φ ≃* SeqDirectLimit G' φ' :=
  have he_symm : ∀ n y, (e (n + 1)).symm (φ' n y) = φ n ((e n).symm y) := fun n y ↦
    (e (n + 1)).injective (by simp [he])
  MonoidHom.toMulEquiv (mapHom (fun n ↦ (e n).toMonoidHom) he)
    (mapHom (fun n ↦ (e n).symm.toMonoidHom) he_symm)
    (hom_ext fun n ↦ by ext x; simp) (hom_ext fun n ↦ by ext y; simp)

@[simp, grind =] theorem mapMulEquiv_of (e : ∀ n, G n ≃* G' n)
    (he : ∀ n x, e (n + 1) (φ n x) = φ' n (e n x)) (i : ℕ) (x : G i) :
    mapMulEquiv e he (of G φ i x) = of G' φ' i (e i x) := by rfl

@[simp, grind =] theorem mapMulEquiv_symm_of (e : ∀ n, G n ≃* G' n)
    (he : ∀ n x, e (n + 1) (φ n x) = φ' n (e n x)) (i : ℕ) (y : G' i) :
    (mapMulEquiv e he).symm (of G' φ' i y) = of G φ i ((e i).symm y) := by rfl
end Functoriality

section Aut
variable (G : ℕ → Type u) [∀ n, Group (G n)] (φ : ∀ n, G n →* G (n + 1))
/-- Canonical automorphism of `SeqDirectLimit G φ` induced by compatible stage automorphisms. -/
noncomputable def mapMulAut (h : ∀ n, MulAut (G n))
    (hh : ∀ n x, h (n + 1) (φ n x) = φ n (h n x)) : MulAut (SeqDirectLimit G φ) :=
  mapMulEquiv h hh

theorem mapMulAut_of (h : ∀ n, MulAut (G n)) (hh : ∀ n x, h (n + 1) (φ n x) = φ n (h n x))
    (i : ℕ) (x : G i) : mapMulAut G φ h hh (of G φ i x) = of G φ i (h i x) := by rfl

theorem mapMulAut_symm_of (h : ∀ n, MulAut (G n)) (hh : ∀ n x, h (n + 1) (φ n x) = φ n (h n x))
    (i : ℕ) (x : G i) : (mapMulAut G φ h hh).symm (of G φ i x) = of G φ i ((h i).symm x) := by rfl

/-- Compatibility with identity: lifting the trivial automorphism at every stage gives `1`. -/
@[simp] theorem mapMulAut_one
    (hh : ∀ n x, (1 : MulAut (G (n + 1))) (φ n x) = φ n ((1 : MulAut (G n)) x)) :
    mapMulAut G φ (fun _ ↦ 1) hh = 1 :=
  MulEquiv.ext fun z ↦ by obtain ⟨n, x, rfl⟩ := exists_of z; rfl

/-- Compatibility with multiplication: `mapMulAut` respects stagewise products. -/
theorem mapMulAut_mul (h₁ h₂ : ∀ n, MulAut (G n))
    (hh₁ : ∀ n x, h₁ (n + 1) (φ n x) = φ n (h₁ n x))
    (hh₂ : ∀ n x, h₂ (n + 1) (φ n x) = φ n (h₂ n x))
    (hh₁₂ : ∀ n x, (h₁ (n + 1) * h₂ (n + 1)) (φ n x) = φ n ((h₁ n * h₂ n) x)) :
    mapMulAut G φ (fun n ↦ h₁ n * h₂ n) hh₁₂ =
      mapMulAut G φ h₁ hh₁ * mapMulAut G φ h₂ hh₂ :=
  MulEquiv.ext fun z ↦ by obtain ⟨n, x, rfl⟩ := exists_of z; rfl
end Aut
end SeqDirectLimit

/-! ### 4. Finite Universality, Ultrahomogeneity, and Weak Homogeneity -/

private noncomputable def mulEquivRange {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩

@[simp] private theorem coe_mulEquivRange_apply {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (x : G) : (mulEquivRange f hf x : H) = f x := by rfl

private noncomputable def comapMulEquivOfSubsetRange {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (H : Subgroup B)
    (hH : ∀ y : H, ∃ a : A, f a = y.val) : H.comap f ≃* H :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨f a.val, a.property⟩, map_one' := Subtype.ext (map_one f)
       map_mul' := fun a b ↦ Subtype.ext (map_mul f a.val b.val) } : H.comap f →* H)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congr_arg Subtype.val h)),
     fun y ↦
       let ⟨a, ha⟩ := hH y
       ⟨⟨a, by change f a ∈ H; rw [ha]; exact y.property⟩, Subtype.ext ha⟩⟩

/-- A group `G` is **universal for finite groups** if every finite group `F` embeds into `G`. -/
def IsUniversalForFiniteGroups (G : Type*) [Group G] : Prop :=
  ∀ (F : Type) [Group F] [Finite F], Nonempty (F ↪* G)

theorem isUniversalForFiniteGroups_def (G : Type*) [Group G] :
    IsUniversalForFiniteGroups G = ∀ (F : Type) [Group F] [Finite F], Nonempty (F ↪* G) := by rfl

theorem isUniversalForFiniteGroups_iff {G : Type*} [Group G] :
    IsUniversalForFiniteGroups G ↔ ∀ (F : Type) [Group F] [Finite F], Nonempty (F ↪* G) := by rfl

private theorem exists_mulEmbedding_perm_fin (F : Type v) [Group F] [Finite F] :
    Nonempty (F ↪* Equiv.Perm (Fin (Nat.card F))) := by
  have hreg : Function.Injective (MulAction.toPermHom F F) := fun _ _ hxy ↦ by
    simpa [MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul] using
      Equiv.congr_fun hxy 1
  let tr : Equiv.Perm F ≃* Equiv.Perm (Fin (Nat.card F)) :=
    { toEquiv := Equiv.permCongr (Finite.equivFin F)
      map_mul' := fun _ _ ↦ by ext i; simp [Equiv.permCongr_apply] }
  exact ⟨(MulEmbedding.ofInjective (MulAction.toPermHom F F) hreg).trans
    (MulEmbedding.ofMulEquiv tr)⟩

/-- Universe-polymorphic elimination: every finite group `F : Type v` embeds into `G`. -/
theorem IsUniversalForFiniteGroups.nonempty_mulEmbedding {G : Type*} [Group G]
    (hG : IsUniversalForFiniteGroups G) (F : Type v) [Group F] [Finite F] :
    Nonempty (F ↪* G) := by
  obtain ⟨e₁⟩ := exists_mulEmbedding_perm_fin F
  obtain ⟨e₂⟩ := hG (Equiv.Perm (Fin (Nat.card F))); exact ⟨e₁.trans e₂⟩

/-- `IsUniversalForFiniteGroups` transfers along a multiplicative equivalence. -/
theorem IsUniversalForFiniteGroups.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsUniversalForFiniteGroups G) (e : G ≃* H) : IsUniversalForFiniteGroups H :=
  fun F _ _ ↦ let ⟨f⟩ := hG F; ⟨f.trans (MulEmbedding.ofMulEquiv e)⟩

/-- Equivalence invariance of `IsUniversalForFiniteGroups`. -/
theorem MulEquiv.isUniversalForFiniteGroups_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsUniversalForFiniteGroups G ↔ IsUniversalForFiniteGroups H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every group that is universal for finite groups is infinite. -/
theorem IsUniversalForFiniteGroups.infinite {G : Type*} [Group G]
    (hG : IsUniversalForFiniteGroups G) : Infinite G := by
  rw [← not_finite_iff_infinite]; intro hfin
  let m : ℕ := Nat.card G + 1; have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨emb⟩ := hG (Multiplicative (ZMod m))
  have hle := Nat.card_le_card_of_injective emb emb.injective
  have hcard : Nat.card (Multiplicative (ZMod m)) = m := by simp [Nat.card_eq_fintype_card]
  omega

/-- No finite group is universal for finite groups. -/
theorem not_isUniversalForFiniteGroups_of_finite {G : Type*} [Group G] [Finite G] :
    ¬ IsUniversalForFiniteGroups G := fun hG ↦ by have := hG.infinite; exact not_finite G

/-- Every group that is universal for finite groups is non-commutative. -/
theorem IsUniversalForFiniteGroups.not_isMulCommutative {G : Type*} [Group G]
    (hG : IsUniversalForFiniteGroups G) : ¬ IsMulCommutative G := by
  intro hcomm; obtain ⟨emb⟩ := hG (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have heq : σ * τ = τ * σ := emb.injective (by
    rw [map_mul, map_mul, hcomm.is_comm.comm (emb σ) (emb τ)])
  exact (by decide : (σ * τ) (0 : Fin 3) ≠ (τ * σ) (0 : Fin 3)) (Equiv.congr_fun heq 0)

/-- A group `G` is **ultrahomogeneous for finite subgroups** if every isomorphism between finite
subgroups of `G` is induced by inner conjugation in `G`. -/
def IsUltrahomogeneousForFinite (G : Type*) [Group G] : Prop :=
  ∀ (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂),
    ∃ g : G, ∀ x : H₁, g * x.val * g⁻¹ = (e x).val

theorem isUltrahomogeneousForFinite_def (G : Type*) [Group G] :
    IsUltrahomogeneousForFinite G = ∀ (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂),
      ∃ g : G, ∀ x : H₁, g * x.val * g⁻¹ = (e x).val := by rfl

theorem isUltrahomogeneousForFinite_iff {G : Type*} [Group G] :
    IsUltrahomogeneousForFinite G ↔ ∀ (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂),
      ∃ g : G, ∀ x : H₁, g * x.val * g⁻¹ = (e x).val := by rfl

/-- `IsUltrahomogeneousForFinite` transfers along a multiplicative equivalence. -/
theorem IsUltrahomogeneousForFinite.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsUltrahomogeneousForFinite G) (f : G ≃* H) : IsUltrahomogeneousForFinite H := by
  intro H₁ H₂ _ _ e
  let e₁ := comapMulEquivOfSubsetRange f.toMonoidHom f.injective H₁
    fun y ↦ ⟨f.symm y.val, f.apply_symm_apply y.val⟩
  let e₂ := comapMulEquivOfSubsetRange f.toMonoidHom f.injective H₂
    fun y ↦ ⟨f.symm y.val, f.apply_symm_apply y.val⟩
  have : Finite (H₁.comap f.toMonoidHom) := Finite.of_equiv H₁ e₁.symm.toEquiv
  have : Finite (H₂.comap f.toMonoidHom) := Finite.of_equiv H₂ e₂.symm.toEquiv
  obtain ⟨g, hg⟩ := hG _ _ (e₁.trans (e.trans e₂.symm)); refine ⟨f g, fun x ↦ ?_⟩
  have hx := congr_arg f (hg (e₁.symm x))
  have hl : f (e₁.symm x).val = x.val := congr_arg Subtype.val (e₁.apply_symm_apply x)
  have hr : f (e₂.symm (e x)).val = (e x).val := congr_arg Subtype.val (e₂.apply_symm_apply (e x))
  simp only [map_mul, map_inv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at hx
  rwa [hl, hr] at hx

/-- Equivalence invariance of `IsUltrahomogeneousForFinite`. -/
theorem MulEquiv.isUltrahomogeneousForFinite_iff {G H : Type*} [Group G] [Group H]
    (f : G ≃* H) : IsUltrahomogeneousForFinite G ↔ IsUltrahomogeneousForFinite H :=
  ⟨fun h ↦ h.of_mulEquiv f, fun h ↦ h.of_mulEquiv f.symm⟩

private def rightCosetSetoid {F : Type*} [Group F] (A : Subgroup F) : Setoid F where
  r x y := x * y⁻¹ ∈ A
  iseqv := ⟨fun x ↦ by simp, fun h ↦ by simpa using inv_mem h,
    fun h₁ h₂ ↦ by simpa [mul_assoc] using mul_mem h₁ h₂⟩

private noncomputable def subgroupRightCosetEquiv {F : Type*} [Group F] (A : Subgroup F) :
    A × Quotient (rightCosetSetoid A) ≃ F where
  toFun p := p.1.val * p.2.out
  invFun x := (⟨x * (⟦x⟧ : Quotient (rightCosetSetoid A)).out⁻¹,
    Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient (rightCosetSetoid A))).symm⟩, ⟦x⟧)
  left_inv := fun ⟨a, q⟩ ↦ by
    have hq : (⟦a.val * q.out⟧ : Quotient (rightCosetSetoid A)) = q := by
      conv_rhs => rw [← Quotient.out_eq q]
      exact Quotient.sound
        (show (a.val * q.out) * q.out⁻¹ ∈ A by rw [mul_inv_cancel_right]; exact a.property)
    ext; · dsimp only; rw [hq, mul_inv_cancel_right]
    · exact hq
  right_inv x := inv_mul_cancel_right x _

/-- **Philip Hall's Cayley conjugacy lemma**: any isomorphism `e : A ≃* B` between subgroups of a
finite group `F` is realized by conjugation in `Equiv.Perm F` on left regular actions. -/
theorem exists_conj_toPerm_of_mulEquiv {F : Type*} [Group F] [Finite F] {A B : Subgroup F}
    (e : A ≃* B) : ∃ τ : Equiv.Perm F, ∀ a : A,
      τ * MulAction.toPerm (a : F) * τ⁻¹ = MulAction.toPerm (e a : F) := by
  let αA := subgroupRightCosetEquiv A; let αB := subgroupRightCosetEquiv B
  have hcA : Nat.card A * Nat.card (Quotient (rightCosetSetoid A)) = Nat.card F := by
    rw [← Nat.card_prod, Nat.card_congr αA]
  have hcB : Nat.card B * Nat.card (Quotient (rightCosetSetoid B)) = Nat.card F := by
    rw [← Nat.card_prod, Nat.card_congr αB]
  have hAB : Nat.card A = Nat.card B := Nat.card_congr e.toEquiv
  have hQ : Nat.card (Quotient (rightCosetSetoid A)) = Nat.card (Quotient (rightCosetSetoid B)) :=
    Nat.mul_left_cancel (Nat.card_pos (α := B)) ((hAB ▸ hcA).trans hcB.symm)
  let γ := (Finite.equivFin (Quotient (rightCosetSetoid A))).trans
    ((finCongr hQ).trans (Finite.equivFin (Quotient (rightCosetSetoid B))).symm)
  let τ : Equiv.Perm F := αA.symm.trans ((Equiv.prodCongr e.toEquiv γ).trans αB)
  refine ⟨τ, fun a ↦ Equiv.ext fun y ↦ ?_⟩
  obtain ⟨⟨a₁, q⟩, rfl⟩ := (αA.trans τ).surjective y
  have hmA : (a : F) * αA (a₁, q) = αA (a * a₁, q) := by
    simp [αA, subgroupRightCosetEquiv, mul_assoc]
  have hmB : (e a : F) * αB (e a₁, γ q) = αB (e a * e a₁, γ q) := by
    simp [αB, subgroupRightCosetEquiv, mul_assoc]
  simp only [Equiv.trans_apply, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
    τ.symm_apply_apply, MulAction.toPerm_apply, smul_eq_mul, hmA]
  simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply]
  change αB (e (a * a₁), γ q) = (e a : F) * αB (e a₁, γ q); rw [map_mul, hmB]

/-- A group `G` is **weakly homogeneous for finite groups** if injective maps from finite groups
into `G` extend along injective homomorphisms between finite groups. -/
def IsWeaklyHomogeneousForFinite (G : Type*) [Group G] : Prop :=
  ∀ (F K : Type) [Group F] [Finite F] [Group K] [Finite K] (φ : F →* G) (i : F →* K),
    Function.Injective φ → Function.Injective i → ∃ Φ : K →* G, Function.Injective Φ ∧ Φ.comp i = φ

theorem isWeaklyHomogeneousForFinite_def (G : Type*) [Group G] :
    IsWeaklyHomogeneousForFinite G =
      ∀ (F K : Type) [Group F] [Finite F] [Group K] [Finite K] (φ : F →* G) (i : F →* K),
        Function.Injective φ → Function.Injective i →
          ∃ Φ : K →* G, Function.Injective Φ ∧ Φ.comp i = φ := by rfl

theorem isWeaklyHomogeneousForFinite_iff_forall {G : Type*} [Group G] :
    IsWeaklyHomogeneousForFinite G ↔
      ∀ (F K : Type) [Group F] [Finite F] [Group K] [Finite K] (φ : F →* G) (i : F →* K),
        Function.Injective φ → Function.Injective i →
          ∃ Φ : K →* G, Function.Injective Φ ∧ Φ.comp i = φ := by rfl

/-- Universe-polymorphic extension property for `IsWeaklyHomogeneousForFinite`. -/
theorem IsWeaklyHomogeneousForFinite.exists_extension.{u₁, u₂} {G : Type*} [Group G]
    (hG : IsWeaklyHomogeneousForFinite G) {F : Type u₁} {K : Type u₂} [Group F]
    [Group K] [Finite K] (φ : F →* G) (i : F →* K) (hφ : Function.Injective φ)
    (hi : Function.Injective i) : ∃ Φ : K →* G, Function.Injective Φ ∧ Φ.comp i = φ := by
  have : Finite F := Finite.of_injective i hi
  obtain ⟨embK⟩ := exists_mulEmbedding_perm_fin K
  let K₀ : Subgroup (Equiv.Perm (Fin (Nat.card K))) := embK.toMonoidHom.range
  let eK : K ≃* K₀ := mulEquivRange embK.toMonoidHom embK.injective
  let j : F →* K₀ := eK.toMonoidHom.comp i
  let eF : F ≃* j.range := mulEquivRange j (eK.injective.comp hi)
  let φ₀ : j.range →* G := φ.comp eF.symm.toMonoidHom
  obtain ⟨Φ₀, hΦ₀_inj, hΦ₀_comp⟩ := hG j.range K₀ φ₀ j.range.subtype
    (hφ.comp eF.symm.injective) j.range.subtype_injective
  refine ⟨Φ₀.comp eK.toMonoidHom, hΦ₀_inj.comp eK.injective, MonoidHom.ext fun x ↦ ?_⟩
  have hcomp : Φ₀ (j.range.subtype (eF x)) = φ₀ (eF x) := DFunLike.congr_fun hΦ₀_comp (eF x)
  simpa [show j.range.subtype (eF x) = eK (i x) from rfl, show φ₀ (eF x) = φ x by simp [φ₀]]
    using hcomp

/-- `IsWeaklyHomogeneousForFinite` transfers along a multiplicative equivalence. -/
theorem IsWeaklyHomogeneousForFinite.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsWeaklyHomogeneousForFinite G) (e : G ≃* H) : IsWeaklyHomogeneousForFinite H := by
  intro F K _ _ _ _ φ i hφ hi
  obtain ⟨Φ, hΦ_inj, hΦ_comp⟩ :=
    hG F K (e.symm.toMonoidHom.comp φ) i (e.symm.injective.comp hφ) hi
  exact ⟨e.toMonoidHom.comp Φ, e.injective.comp hΦ_inj,
    MonoidHom.ext fun x ↦ by simpa using congr_arg e (DFunLike.congr_fun hΦ_comp x)⟩

/-- Equivalence invariance of `IsWeaklyHomogeneousForFinite`. -/
theorem MulEquiv.isWeaklyHomogeneousForFinite_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsWeaklyHomogeneousForFinite G ↔ IsWeaklyHomogeneousForFinite H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every group that is weakly homogeneous for finite groups is universal for finite groups. -/
theorem IsWeaklyHomogeneousForFinite.isUniversalForFiniteGroups {G : Type*} [Group G]
    (hG : IsWeaklyHomogeneousForFinite G) : IsUniversalForFiniteGroups G := fun F _ _ ↦ by
  obtain ⟨Φ, hΦ, _⟩ := hG PUnit F 1 1 (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨MulEmbedding.ofInjective Φ hΦ⟩

/-- Any group that is universal for finite groups and ultrahomogeneous for finite subgroups is
weakly homogeneous for finite groups. -/
theorem IsWeaklyHomogeneousForFinite.of_universal_and_ultrahomogeneous {G : Type*} [Group G]
    (huniv : IsUniversalForFiniteGroups G) (hultra : IsUltrahomogeneousForFinite G) :
    IsWeaklyHomogeneousForFinite G := by
  intro F K _ _ _ _ φ i hφ hi; obtain ⟨ψ⟩ := huniv K
  let f₁ : F →* G := ψ.toMonoidHom.comp i
  let e₁ := mulEquivRange f₁ (ψ.injective.comp hi); let e₂ := mulEquivRange φ hφ
  have : Finite f₁.range := Finite.of_equiv F e₁.toEquiv
  have : Finite φ.range := Finite.of_equiv F e₂.toEquiv
  obtain ⟨g, hg⟩ := hultra f₁.range φ.range (e₁.symm.trans e₂)
  exact ⟨(MulAut.conj g).toMonoidHom.comp ψ.toMonoidHom,
    (MulAut.conj g).injective.comp ψ.injective,
    MonoidHom.ext fun x ↦ by simpa [e₁, e₂, f₁, MulAut.conj_apply] using hg (e₁ x)⟩

/-- Every locally finite weakly homogeneous group is ultrahomogeneous for finite subgroups. -/
theorem IsWeaklyHomogeneousForFinite.isUltrahomogeneousForFinite {G : Type*} [Group G]
    [TauCeti.Group.IsLocallyFinite G] (hG : IsWeaklyHomogeneousForFinite G) :
    IsUltrahomogeneousForFinite G := by
  intro H₁ H₂ _ _ e
  let F : Subgroup G := Subgroup.closure ((H₁ : Set G) ∪ (H₂ : Set G))
  have : Finite F := TauCeti.Group.IsLocallyFinite.finite_closure _
    ((Set.toFinite (H₁ : Set G)).union (Set.toFinite (H₂ : Set G)))
  have hle₁ : H₁ ≤ F := fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)
  have hle₂ : H₂ ≤ F := fun _ hx ↦ Subgroup.subset_closure (Or.inr hx)
  let eA := mulEquivRange (Subgroup.inclusion hle₁) (Subgroup.inclusion_injective hle₁)
  let eB := mulEquivRange (Subgroup.inclusion hle₂) (Subgroup.inclusion_injective hle₂)
  obtain ⟨τ, hτ⟩ := exists_conj_toPerm_of_mulEquiv (eA.symm.trans (e.trans eB))
  have hreg : Function.Injective (MulAction.toPermHom F F) := fun _ _ hxy ↦ by
    simpa [MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul] using
      Equiv.congr_fun hxy 1
  obtain ⟨Φ, _, hΦ_comp⟩ := hG.exists_extension F.subtype (MulAction.toPermHom F F)
    F.subtype_injective hreg
  have hΦ : ∀ z : F, Φ (MulAction.toPerm z) = z.val := fun z ↦ DFunLike.congr_fun hΦ_comp z
  refine ⟨Φ τ, fun x ↦ ?_⟩
  have hconj := congr_arg Φ (hτ (eA x))
  simp only [map_mul, map_inv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at hconj
  rwa [show Φ (MulAction.toPerm ((eA x : (Subgroup.inclusion hle₁).range) : F)) = x.val from
      hΦ (Subgroup.inclusion hle₁ x),
    show Φ (MulAction.toPerm ((eB (e x) : (Subgroup.inclusion hle₂).range) : F)) = (e x).val from
      hΦ (Subgroup.inclusion hle₂ (e x))] at hconj

/-- On any locally finite group `G`, weak homogeneity for finite groups is equivalent to finite
universality together with finite ultrahomogeneity. -/
theorem isWeaklyHomogeneousForFinite_iff (G : Type*) [Group G] [TauCeti.Group.IsLocallyFinite G] :
    IsWeaklyHomogeneousForFinite G ↔
      IsUniversalForFiniteGroups G ∧ IsUltrahomogeneousForFinite G :=
  ⟨fun h ↦ ⟨h.isUniversalForFiniteGroups, h.isUltrahomogeneousForFinite⟩,
   fun ⟨h₁, h₂⟩ ↦ IsWeaklyHomogeneousForFinite.of_universal_and_ultrahomogeneous h₁ h₂⟩

/-! ### 5. Countable Locally Finite Embedding, Back-and-Forth Uniqueness, and Simplicity -/

private noncomputable def seqDirectLimitSubgroupMulEquiv {G : Type u} [Group G]
    (K : ℕ → Subgroup G) (hmono : ∀ n, K n ≤ K (n + 1)) (hexh : ∀ x : G, ∃ n, x ∈ K n) :
    SeqDirectLimit (fun n ↦ K n) (fun n ↦ Subgroup.inclusion (hmono n)) ≃* G := by
  have hsub : ∀ n (x : K n),
      (K (n + 1)).subtype (Subgroup.inclusion (hmono n) x) = (K n).subtype x := fun _ _ ↦ rfl
  let L := SeqDirectLimit.lift (G := fun n ↦ K n) (φ := fun n ↦ Subgroup.inclusion (hmono n))
    (fun n ↦ (K n).subtype) hsub
  refine MulEquiv.ofBijective L ⟨fun z₁ z₂ hz ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨n, x₁, x₂, rfl, rfl⟩ := SeqDirectLimit.exists_of₂ z₁ z₂
    exact congr_arg _ (Subtype.ext
      (((rfl : L (SeqDirectLimit.of _ _ n x₁) = x₁.val).symm.trans hz).trans rfl))
  · obtain ⟨n, hn⟩ := hexh x; exact ⟨SeqDirectLimit.of _ _ n ⟨x, hn⟩, rfl⟩

/-- Every countable locally finite group `L` embeds into any weakly homogeneous group `G`. -/
theorem IsWeaklyHomogeneousForFinite.nonempty_mulEmbedding_of_countable_isLocallyFinite
    {G : Type u} [Group G] (hG : IsWeaklyHomogeneousForFinite G) (L : Type v) [Group L]
    [Countable L] [TauCeti.Group.IsLocallyFinite L] : Nonempty (L ↪* G) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat L
  let K : ℕ → Subgroup L := fun n ↦ Subgroup.closure (((Finset.range n).image enum : Finset L))
  have hK : ∀ n, K n ≤ K (n + 1) := fun n ↦ Subgroup.closure_mono (by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem enum
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))))
  let chain : ∀ n : ℕ, { φ : K n →* G // Function.Injective φ } := Nat.rec
    ⟨1, fun x y _ ↦ Subtype.ext <| by
      have hx : x.val ∈ (⊥ : Subgroup L) := by simpa [K] using x.property
      have hy : y.val ∈ (⊥ : Subgroup L) := by simpa [K] using y.property
      rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]⟩
    fun n p ↦
      let ext := hG.exists_extension p.val (Subgroup.inclusion (hK n)) p.property
        (Subgroup.inclusion_injective (hK n))
      ⟨ext.choose, ext.choose_spec.1⟩
  have hcompat : ∀ n (x : K n), (chain (n + 1)).val (Subgroup.inclusion (hK n) x) =
    (chain n).val x :=
    fun n x ↦ DFunLike.congr_fun (hG.exists_extension (chain n).val (Subgroup.inclusion (hK n))
      (chain n).property (Subgroup.inclusion_injective (hK n))).choose_spec.2 x
  let Ψ := SeqDirectLimit.lift (G := fun n ↦ K n) (φ := fun n ↦ Subgroup.inclusion (hK n))
    (fun n ↦ (chain n).val) hcompat
  have hΨ : Function.Injective Ψ := fun z₁ z₂ hz ↦ by
    obtain ⟨n, x₁, x₂, rfl, rfl⟩ := SeqDirectLimit.exists_of₂ z₁ z₂
    exact congr_arg _ ((chain n).property
      (((rfl : Ψ (SeqDirectLimit.of _ _ n x₁) = (chain n).val x₁).symm.trans hz).trans rfl))
  have hexh : ∀ x : L, ∃ n, x ∈ K n := fun x ↦ by
    obtain ⟨n, rfl⟩ := henum x; exact ⟨n + 1, Subgroup.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem enum (Finset.mem_range.mpr (Nat.lt_succ_self n))))⟩
  exact ⟨(MulEmbedding.ofMulEquiv (seqDirectLimitSubgroupMulEquiv K hK hexh).symm).trans
    (MulEmbedding.ofInjective Ψ hΨ)⟩

private structure PartialFinIso (G₁ : Type u) (G₂ : Type v) [Group G₁] [Group G₂] where
  (dom : Subgroup G₁) (cod : Subgroup G₂)
  (finite_dom : Finite dom) (finite_cod : Finite cod) (equiv : dom ≃* cod)

private def PartialFinIso.symm {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (p : PartialFinIso G₁ G₂) : PartialFinIso G₂ G₁ :=
  ⟨p.cod, p.dom, p.finite_cod, p.finite_dom, p.equiv.symm⟩

private noncomputable def PartialFinIso.extendLeft {G₁ : Type u} {G₂ : Type v} [Group G₁]
    [Group G₂] [TauCeti.Group.IsLocallyFinite G₁] (hG₂ : IsWeaklyHomogeneousForFinite G₂)
    (p : PartialFinIso G₁ G₂) (a : G₁) :
    { q : PartialFinIso G₁ G₂ // p.dom ≤ q.dom ∧ a ∈ q.dom ∧ p.cod ≤ q.cod ∧
        ∀ x : p.dom, ∀ hx : x.val ∈ q.dom, (q.equiv ⟨x.val, hx⟩).val = (p.equiv x).val } := by
  have := p.finite_dom; have := p.finite_cod
  let dom' : Subgroup G₁ := Subgroup.closure ((p.dom : Set G₁) ∪ {a})
  have : Finite dom' := TauCeti.Group.IsLocallyFinite.finite_closure _
    ((Set.toFinite (p.dom : Set G₁)).union (Set.finite_singleton a))
  have hle_dom : p.dom ≤ dom' := fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)
  let φ : p.dom →* G₂ := p.cod.subtype.comp p.equiv.toMonoidHom
  let ext := hG₂.exists_extension φ (Subgroup.inclusion hle_dom)
    (p.cod.subtype_injective.comp p.equiv.injective) (Subgroup.inclusion_injective hle_dom)
  let equiv' : dom' ≃* ext.choose.range := mulEquivRange ext.choose ext.choose_spec.1
  have : Finite ext.choose.range := Finite.of_equiv dom' equiv'.toEquiv
  have hle_cod : p.cod ≤ ext.choose.range := fun y hy ↦
    ⟨Subgroup.inclusion hle_dom (p.equiv.symm ⟨y, hy⟩), by
      simpa [φ] using DFunLike.congr_fun ext.choose_spec.2 (p.equiv.symm ⟨y, hy⟩)⟩
  exact ⟨⟨dom', ext.choose.range, inferInstance, inferInstance, equiv'⟩, hle_dom,
    Subgroup.subset_closure (Or.inr rfl), hle_cod, fun x _ ↦ DFunLike.congr_fun ext.choose_spec.2 x⟩

/-- **Cantor–Fraïssé back-and-forth uniqueness**: any two countable locally finite groups that are
weakly homogeneous for finite groups are isomorphic. -/
theorem IsWeaklyHomogeneousForFinite.nonempty_mulEquiv {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] [Countable G₁] [Countable G₂] [TauCeti.Group.IsLocallyFinite G₁]
    [TauCeti.Group.IsLocallyFinite G₂] (hG₁ : IsWeaklyHomogeneousForFinite G₁)
    (hG₂ : IsWeaklyHomogeneousForFinite G₂) : Nonempty (G₁ ≃* G₂) := by
  obtain ⟨e₁, he₁⟩ := exists_surjective_nat G₁; obtain ⟨e₂, he₂⟩ := exists_surjective_nat G₂
  let base : PartialFinIso G₁ G₂ := ⟨⊥, ⊥, inferInstance, inferInstance,
    { toFun := fun _ ↦ ⟨1, one_mem _⟩, invFun := fun _ ↦ ⟨1, one_mem _⟩
      left_inv := fun x ↦ Subtype.ext (Subgroup.mem_bot.mp x.property).symm
      right_inv := fun y ↦ Subtype.ext (Subgroup.mem_bot.mp y.property).symm
      map_mul' := fun _ _ ↦ Subtype.ext (mul_one 1).symm }⟩
  let nextStep : ∀ (p : PartialFinIso G₁ G₂) (n : ℕ),
      { q : PartialFinIso G₁ G₂ // p.dom ≤ q.dom ∧ e₁ n ∈ q.dom ∧ p.cod ≤ q.cod ∧ e₂ n ∈ q.cod ∧
          ∀ x : p.dom, ∀ hx : x.val ∈ q.dom, (q.equiv ⟨x.val, hx⟩).val = (p.equiv x).val } :=
            fun p n ↦ by
    obtain ⟨mid, hdom₁, he₁_mem, hcod₁, hcompat₁⟩ := p.extendLeft hG₂ (e₁ n)
    obtain ⟨rev, hcod₂, he₂_mem, hdom₂, hcompat₂⟩ := mid.symm.extendLeft hG₁ (e₂ n)
    refine ⟨rev.symm, hdom₁.trans hdom₂, hdom₂ he₁_mem, hcod₁.trans hcod₂, he₂_mem, fun x hx ↦ ?_⟩
    let x_mid : mid.dom := ⟨x.val, hdom₁ x.property⟩; let y_mid : mid.cod := mid.equiv x_mid
    have hback : (rev.equiv ⟨y_mid.val, hcod₂ y_mid.property⟩).val = x.val :=
      (hcompat₂ y_mid (hcod₂ y_mid.property)).trans
        (congr_arg Subtype.val (mid.equiv.symm_apply_apply x_mid))
    let x_rev : rev.cod := ⟨x.val, hx⟩
    have hfwd : rev.equiv.symm x_rev = ⟨y_mid.val, hcod₂ y_mid.property⟩ := by
      rw [← (Subtype.ext hback : rev.equiv ⟨y_mid.val, hcod₂ y_mid.property⟩ = x_rev),
        MulEquiv.symm_apply_apply]
    exact (congr_arg Subtype.val hfwd).trans (hcompat₁ x (hdom₁ x.property))
  let tower : ℕ → PartialFinIso G₁ G₂ := Nat.rec base fun n p ↦ (nextStep p n).val
  have hdom_mono : ∀ n, (tower n).dom ≤ (tower (n + 1)).dom :=
    fun n ↦ (nextStep (tower n) n).property.1
  have hcod_mono : ∀ n, (tower n).cod ≤ (tower (n + 1)).cod :=
    fun n ↦ (nextStep (tower n) n).property.2.2.1
  have hcompat : ∀ n (x : (tower n).dom),
      (tower (n + 1)).equiv (Subgroup.inclusion (hdom_mono n) x) =
        Subgroup.inclusion (hcod_mono n) ((tower n).equiv x) :=
    fun n x ↦ Subtype.ext ((nextStep (tower n) n).property.2.2.2.2 x (hdom_mono n x.property))
  have hexh₁ : ∀ x : G₁, ∃ n, x ∈ (tower n).dom := fun x ↦ by
    obtain ⟨n, rfl⟩ := he₁ x; exact ⟨n + 1, (nextStep (tower n) n).property.2.1⟩
  have hexh₂ : ∀ y : G₂, ∃ n, y ∈ (tower n).cod := fun y ↦ by
    obtain ⟨n, rfl⟩ := he₂ y; exact ⟨n + 1, (nextStep (tower n) n).property.2.2.2.1⟩
  exact ⟨(seqDirectLimitSubgroupMulEquiv (fun n ↦ (tower n).dom) hdom_mono hexh₁).symm.trans
    ((SeqDirectLimit.mapMulEquiv (fun n ↦ (tower n).equiv) hcompat).trans
      (seqDirectLimitSubgroupMulEquiv (fun n ↦ (tower n).cod) hcod_mono hexh₂))⟩

/-- Every locally finite group `G` that is weakly homogeneous for finite groups is simple. -/
theorem IsWeaklyHomogeneousForFinite.isSimpleGroup {G : Type*} [Group G]
    [TauCeti.Group.IsLocallyFinite G] (hG : IsWeaklyHomogeneousForFinite G) : IsSimpleGroup G := by
  have : Infinite G := hG.isUniversalForFiniteGroups.infinite
  refine { eq_bot_or_eq_top_of_normal := fun N _ ↦ ?_ }
  rw [or_iff_not_imp_left]; intro hN_ne_bot
  obtain ⟨g, hgN, hg_ne⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall; push Not at hall; exact hN_ne_bot (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  rw [eq_top_iff]; intro x _; classical
  let K : Subgroup G := Subgroup.closure ({g, x} : Set G)
  have : Finite K := TauCeti.Group.IsLocallyFinite.finite_closure _ (by simp)
  cases nonempty_fintype K; let Ω := (K ⊕ K) ⊕ Fin 5
  have hcardΩ : 5 ≤ Nat.card Ω := by
    simp only [Ω, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]; omega
  have : IsSimpleGroup (alternatingGroup Ω) := alternatingGroup.isSimpleGroup hcardΩ
  let d₁ : K →* Equiv.Perm K × Equiv.Perm K :=
    MonoidHom.prod (MulAction.toPermHom K K) (MulAction.toPermHom K K)
  let diagPerm : K →* Equiv.Perm Ω := (Equiv.Perm.sumCongrHom (K ⊕ K) (Fin 5)).comp
    ((MonoidHom.inl _ _).comp ((Equiv.Perm.sumCongrHom K K).comp d₁))
  have hmem_alt : ∀ k : K, diagPerm k ∈ alternatingGroup Ω := fun k ↦ by
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign
      (Equiv.Perm.sumCongr (Equiv.Perm.sumCongr (MulAction.toPerm k) (MulAction.toPerm k)) 1) = 1
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, Int.units_mul_self, map_one, one_mul]
  let ψ : K →* alternatingGroup Ω := diagPerm.codRestrict (alternatingGroup Ω) hmem_alt
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    have h := Equiv.congr_fun (congr_arg Subtype.val hab) (Sum.inl (Sum.inl (1 : K)))
    change (((MulAction.toPerm a : Equiv.Perm K).sumCongr
        (MulAction.toPerm a : Equiv.Perm K)).sumCongr (1 : Equiv.Perm (Fin 5)))
        (Sum.inl (Sum.inl (1 : K))) =
      (((MulAction.toPerm b : Equiv.Perm K).sumCongr
        (MulAction.toPerm b : Equiv.Perm K)).sumCongr (1 : Equiv.Perm (Fin 5)))
        (Sum.inl (Sum.inl (1 : K))) at h
    simpa [Equiv.sumCongr_apply, MulAction.toPerm_apply, smul_eq_mul] using h
  obtain ⟨Φ, _, hΦ_comp⟩ := hG.exists_extension K.subtype ψ K.subtype_injective hψ_inj
  let M : Subgroup (alternatingGroup Ω) := N.comap Φ
  let gK : K := ⟨g, Subgroup.subset_closure (by simp)⟩
  let xK : K := ⟨x, Subgroup.subset_closure (by simp)⟩
  have hgM : ψ gK ∈ M := by
    change Φ (ψ gK) ∈ N; rw [show Φ (ψ gK) = g from DFunLike.congr_fun hΦ_comp gK]; exact hgN
  have hψg_ne : ψ gK ≠ 1 := fun h1 ↦
    hg_ne (congr_arg Subtype.val (hψ_inj (h1.trans (map_one ψ).symm)))
  have hM_top : M = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top M).resolve_left
    fun hbot ↦ hψg_ne (Subgroup.mem_bot.mp (hbot ▸ hgM))
  have hxM : ψ xK ∈ M := by rw [hM_top]; trivial
  change Φ (ψ xK) ∈ N at hxM; rwa [show Φ (ψ xK) = x from DFunLike.congr_fun hΦ_comp xK] at hxM

/-! ### 6. Construction and Properties of Philip Hall's Universal Group `HallGroup` -/
/-- Recursive finite permutation stage groups in Philip Hall's construction of $\mathbb{H}$. -/
@[expose] def HallStage : ℕ → Type
  | 0 => Equiv.Perm (Fin 3)
  | n + 1 => Equiv.Perm (HallStage n × Equiv.Perm (Fin (n + 1)))

/-- Group structure on each finite stage `HallStage n`. -/
instance instGroupHallStage : ∀ n : ℕ, Group (HallStage n)
  | 0 => inferInstanceAs (Group (Equiv.Perm (Fin 3)))
  | n + 1 => let _ := instGroupHallStage n
             inferInstanceAs (Group (Equiv.Perm (HallStage n × Equiv.Perm (Fin (n + 1)))))

/-- Finiteness of each stage `HallStage n`. -/
instance instFiniteHallStage : ∀ n : ℕ, Finite (HallStage n)
  | 0 => inferInstanceAs (Finite (Equiv.Perm (Fin 3)))
  | n + 1 => let _ := instFiniteHallStage n
             inferInstanceAs (Finite (Equiv.Perm (HallStage n × Equiv.Perm (Fin (n + 1)))))

/-- Left regular Cayley step embedding `HallStage n →* HallStage (n + 1)`. -/
def hallStep (n : ℕ) : HallStage n →* HallStage (n + 1) :=
  (MulAction.toPermHom _ _).comp (MonoidHom.inl (HallStage n) (Equiv.Perm (Fin (n + 1))))

theorem hallStep_apply (n : ℕ) (x : HallStage n) :
    hallStep n x = MulAction.toPerm (x, (1 : Equiv.Perm (Fin (n + 1)))) := by rfl

private theorem hallStep_injective (n : ℕ) : Function.Injective (hallStep n) := fun x y hxy ↦ by
  have h :
      ((x, (1 : Equiv.Perm (Fin (n + 1)))) * (1 : HallStage n × Equiv.Perm (Fin (n + 1)))).1 =
        ((y, (1 : Equiv.Perm (Fin (n + 1)))) * (1 : HallStage n × Equiv.Perm (Fin (n + 1)))).1 :=
    congr_arg Prod.fst (Equiv.congr_fun hxy 1)
  simpa using h

private def hallPermEmbed (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* HallStage (n + 1) :=
  (MulAction.toPermHom _ _).comp (MonoidHom.inr (HallStage n) (Equiv.Perm (Fin (n + 1))))

private theorem hallPermEmbed_injective (n : ℕ) : Function.Injective (hallPermEmbed n) :=
  fun σ τ hστ ↦ by
    have h : (((1 : HallStage n), σ) * (1 : HallStage n × Equiv.Perm (Fin (n + 1)))).2 =
        (((1 : HallStage n), τ) * (1 : HallStage n × Equiv.Perm (Fin (n + 1)))).2 :=
      congr_arg Prod.snd (Equiv.congr_fun hστ 1)
    simpa using h

/-- **Philip Hall's universal locally finite group** $\mathbb{H}$. -/
def HallGroup : Type := SeqDirectLimit HallStage hallStep

theorem HallGroup_def : HallGroup = SeqDirectLimit HallStage hallStep := by rfl

namespace HallGroup
/-- Group structure on `HallGroup`. -/
noncomputable instance instGroup : Group HallGroup :=
  inferInstanceAs (Group (SeqDirectLimit HallStage hallStep))

/-- `HallGroup` is countable. -/
instance instCountable : Countable HallGroup :=
  inferInstanceAs (Countable (SeqDirectLimit HallStage hallStep))

/-- `HallGroup` is locally finite (`TauCeti.Group.IsLocallyFinite HallGroup`). -/
instance instIsLocallyFinite : TauCeti.Group.IsLocallyFinite HallGroup :=
  inferInstanceAs (TauCeti.Group.IsLocallyFinite (SeqDirectLimit HallStage hallStep))

/-- `HallGroup` is universal for finite groups: every finite group embeds into `HallGroup`. -/
theorem isUniversalForFiniteGroups : IsUniversalForFiniteGroups HallGroup := by
  intro F _ _; let m : ℕ := Nat.card F; obtain ⟨embF⟩ := exists_mulEmbedding_perm_fin F
  let eFin : Equiv.Perm (Fin m) ≃* Equiv.Perm (Fin (m - 1 + 1)) :=
    { toEquiv := Equiv.permCongr (finCongr (Nat.sub_add_cancel Nat.card_pos).symm)
      map_mul' := fun _ _ ↦ by ext i; simp [Equiv.permCongr_apply] }
  let intoStage : Equiv.Perm (Fin (m - 1 + 1)) ↪* HallGroup := MulEmbedding.ofInjective
    ((SeqDirectLimit.of HallStage hallStep (m - 1 + 1)).comp (hallPermEmbed (m - 1)))
    ((SeqDirectLimit.of_injective hallStep_injective (m - 1 + 1)).comp
      (hallPermEmbed_injective (m - 1)))
  exact ⟨embF.trans ((MulEmbedding.ofMulEquiv eFin).trans intoStage)⟩

/-- `HallGroup` is infinite. -/
instance instInfinite : Infinite HallGroup := isUniversalForFiniteGroups.infinite

/-- `HallGroup` is nontrivial. -/
instance instNontrivial : Nontrivial HallGroup := inferInstance

/-- `HallGroup` is ultrahomogeneous for finite subgroups. -/
theorem isUltrahomogeneousForFinite : IsUltrahomogeneousForFinite HallGroup := by
  intro H₁ H₂ _ _ e
  obtain ⟨n, liftMap, hlift⟩ := SeqDirectLimit.exists_finset_of
    (G := HallStage) (φ := hallStep) (Sum.elim (fun x : H₁ ↦ x.val) (fun y : H₂ ↦ y.val))
  let ιn : HallStage n →* HallGroup := SeqDirectLimit.of HallStage hallStep n
  let ιsucc : Equiv.Perm (HallStage n × Equiv.Perm (Fin (n + 1))) →* HallGroup :=
    SeqDirectLimit.of HallStage hallStep (n + 1)
  have hιn : Function.Injective ιn := SeqDirectLimit.of_injective hallStep_injective n
  let e₁ := comapMulEquivOfSubsetRange ιn hιn H₁ fun x ↦ ⟨liftMap (Sum.inl x), hlift (Sum.inl x)⟩
  let e₂ := comapMulEquivOfSubsetRange ιn hιn H₂ fun y ↦ ⟨liftMap (Sum.inr y), hlift (Sum.inr y)⟩
  let inlHom := MonoidHom.inl (HallStage n) (Equiv.Perm (Fin (n + 1)))
  have hinl : Function.Injective inlHom := fun _ _ h ↦ congr_arg Prod.fst h
  let f₁ := (H₁.comap ιn).equivMapOfInjective inlHom hinl
  let f₂ := (H₂.comap ιn).equivMapOfInjective inlHom hinl
  obtain ⟨τ, hτ⟩ := exists_conj_toPerm_of_mulEquiv
    (f₁.symm.trans (e₁.trans (e.trans (e₂.symm.trans f₂))))
  refine ⟨ιsucc τ, fun x ↦ ?_⟩; let a := e₁.symm x
  have hstep_a : ιsucc (MulAction.toPerm ((f₁ a : (H₁.comap ιn).map inlHom) :
      HallStage n × Equiv.Perm (Fin (n + 1)))) = x.val :=
    (SeqDirectLimit.of_step_apply (G := HallStage) (φ := hallStep) n a.val).trans
      (congr_arg Subtype.val (e₁.apply_symm_apply x))
  have hstep_b : ιsucc (MulAction.toPerm ((f₂ (e₂.symm (e x)) : (H₂.comap ιn).map inlHom) :
      HallStage n × Equiv.Perm (Fin (n + 1)))) = (e x).val :=
    (SeqDirectLimit.of_step_apply (G := HallStage) (φ := hallStep) n (e₂.symm (e x)).val).trans
      (congr_arg Subtype.val (e₂.apply_symm_apply (e x)))
  have htarget : (f₁.symm.trans (e₁.trans (e.trans (e₂.symm.trans f₂)))) (f₁ a) =
      f₂ (e₂.symm (e x)) := by simp [a]
  have happ := congr_arg ιsucc (hτ (f₁ a))
  rw [map_mul, map_mul, map_inv, htarget, hstep_a, hstep_b] at happ; exact happ

/-- `HallGroup` is weakly homogeneous for finite groups. -/
theorem isWeaklyHomogeneousForFinite : IsWeaklyHomogeneousForFinite HallGroup :=
  IsWeaklyHomogeneousForFinite.of_universal_and_ultrahomogeneous
    isUniversalForFiniteGroups isUltrahomogeneousForFinite

/-- **Countable locally finite universality**: every countable locally finite group embeds in
`HallGroup`. -/
theorem nonempty_mulEmbedding {L : Type*} [Group L] [Countable L]
    [TauCeti.Group.IsLocallyFinite L] : Nonempty (L ↪* HallGroup) :=
  isWeaklyHomogeneousForFinite.nonempty_mulEmbedding_of_countable_isLocallyFinite L

/-- **Back-and-forth uniqueness**: every countable locally finite weakly homogeneous group is
isomorphic to `HallGroup`. -/
theorem nonempty_mulEquiv_of_isWeaklyHomogeneousForFinite {G : Type*} [Group G] [Countable G]
    [TauCeti.Group.IsLocallyFinite G] (hG : IsWeaklyHomogeneousForFinite G) :
    Nonempty (G ≃* HallGroup) := hG.nonempty_mulEquiv isWeaklyHomogeneousForFinite

/-- Characterization of `HallGroup` up to group isomorphism. -/
theorem nonempty_mulEquiv_iff {G : Type*} [Group G] :
    Nonempty (G ≃* HallGroup) ↔
      Countable G ∧ TauCeti.Group.IsLocallyFinite G ∧ IsWeaklyHomogeneousForFinite G :=
  ⟨fun ⟨e⟩ ↦ ⟨Function.Injective.countable e.injective,
    IsLocallyFinite.of_mulEquiv e.symm,
    isWeaklyHomogeneousForFinite.of_mulEquiv e.symm⟩,
   fun ⟨_, _, hG⟩ ↦ nonempty_mulEquiv_of_isWeaklyHomogeneousForFinite hG⟩

/-- `HallGroup` is a simple group. -/
instance instIsSimpleGroup : IsSimpleGroup HallGroup := isWeaklyHomogeneousForFinite.isSimpleGroup

/-- `HallGroup` is non-commutative. -/
theorem not_isMulCommutative : ¬ IsMulCommutative HallGroup :=
  isUniversalForFiniteGroups.not_isMulCommutative

/-- The center of `HallGroup` is trivial (`⊥`). -/
theorem center_eq_bot : Subgroup.center HallGroup = ⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center HallGroup) with hbot | htop
  · exact hbot
  · exfalso; refine not_isMulCommutative ⟨⟨fun a b ↦ ?_⟩⟩
    exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a
end HallGroup
end Group
end PaperLib
