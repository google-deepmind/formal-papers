module

public import PaperLib.GroupTheory.Finite.UpperPSeries

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Atoms.Finite
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Formations, Simple Subquotients, Simple-Subquotient Classes, and Minimal Non-Class Groups

This module establishes the foundational definitions and basic API for group classes, formations,
formation functions and simple-group formation functions, simple subquotients, group classes
defined by non-abelian simple subquotients (sections $H / K$ with $K \trianglelefteq H \le G$, as
distinct from Jordan–Hölder composition factors), formation residuals and products, and minimal
non-class groups, reusing `Group.IsPSolvable` and `Group.IsPNilpotent` from
`PaperLib.GroupTheory.Finite.UpperPSeries`, under standard Lean axioms.

## Main declarations

- `PaperLib.IsSimpleSubquotient`, `PaperLib.isSimpleSubquotient_iff_exists_surjective`,
  `PaperLib.IsSimpleSubquotient.or_of_normal`, `PaperLib.isSimpleSubquotient_iff_of_normal`,
  `PaperLib.exists_normal_isSimpleGroup_quotient`,
  `PaperLib.isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative`: simple subquotients and the
  simple-subquotient characterization of finite solvable groups.
- `PaperLib.GroupClass`, `PaperLib.IsGroupClass`, `PaperLib.IsSubgroupClosed`,
  `PaperLib.IsQuotientClosed`, `PaperLib.IsSubdirectClosed`, `PaperLib.IsExtensionClosed`,
  `PaperLib.IsFormation`, `PaperLib.Formation`, `PaperLib.Formation.ofOption`,
  `PaperLib.FormationFunction`, `PaperLib.IsSimpleGroupFormationFunction`,
  `PaperLib.SimpleGroupFormationFunction`: group classes, closure predicates, the meet-semilattice
  with top of bundled formations, and local/simple-group formation functions (allowing empty classes
  via `Option Formation.{u}` and preserving the `Group` instance with isomorphism invariance).
- `PaperLib.nonAbelianSimpleSubquotientClass`, `PaperLib.nonAbelianSimpleSubquotients`,
  `PaperLib.simpleSubquotientExtensionClass`, `PaperLib.solvableClass`, `PaperLib.pSolvableClass`:
  group classes determined by non-abelian simple subquotients, together with the solvable and
  $p$-solvable group classes.
- `PaperLib.formationResidual`, `PaperLib.HasResidualQuotient`, `PaperLib.formationProduct`,
  `PaperLib.extFormationProduct`: formation residuals $G^{\mathfrak{C}}$ and formation/extension
  products.
- `PaperLib.Group.IsMinimalNonClass`, `PaperLib.Group.IsMinimalNonNilpotent`,
  `PaperLib.Group.IsMinimalNonSolvable`, `PaperLib.Group.IsMinimalNonPSolvable`: minimal
  non-$\mathfrak{C}$, minimal non-nilpotent, minimal non-solvable, and minimal non-$p$-solvable
  groups with `IsCoatom` characterizations and `MulEquiv` invariance.

## References

- A. Ballester-Bolinches and L. M. Ezquerro, *Classes of Finite Groups*, Mathematics and Its
  Applications 584, Springer, Dordrecht, 2006, `doi:10.1007/1-4020-4719-3`.
- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992, `doi:10.1515/9783110870138`.
- W. Gaschütz, *Zur Theorie der endlichen auflösbaren Gruppen*, Math. Z. 80 (1963), 300–305,
  `doi:10.1007/bf01162386`.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134,
  Springer-Verlag, Berlin, 1967, `doi:10.1007/978-3-642-64981-3`.
* M. Shahryari, M. Rostami, *On profinite polyadic groups*, arXiv:2102.00694 (2021) (source
  licensed under CC0 1.0).
-/

public section

open scoped IsMulCommutative commutatorElement

universe u

namespace PaperLib

/-! ### 1. Simple subquotients -/

section SimpleSubquotients

private lemma isSimpleGroup_isSolvable_iff_isMulCommutative {A : Type*} [Group A]
    [IsSimpleGroup A] : Group.IsSolvable A ↔ IsMulCommutative A :=
  ⟨fun h ↦ ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩, fun _ ↦ inferInstance⟩

private lemma mulEquiv_isSolvable {G H : Type*} [Group G] [Group H]
    [Group.IsSolvable G] (e : G ≃* H) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

/-- A group $A$ is a *simple subquotient* of $G$ if $A$ is simple and $A \cong H / K$ for some
$H \le G$ and $K \trianglelefteq H$. -/
def IsSimpleSubquotient (A : Type*) [Group A] (G : Type*) [Group G] : Prop :=
  IsSimpleGroup A ∧ ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), Nonempty (A ≃* (H ⧸ K))

section
variable {A A' G G' M Q : Type*} [Group A] [Group A'] [Group G] [Group G'] [Group M] [Group Q]

/-- Characterization of `PaperLib.IsSimpleSubquotient` by existence of a subquotient $H / K$
isomorphic to $A$. -/
theorem isSimpleSubquotient_iff :
    IsSimpleSubquotient A G ↔
      IsSimpleGroup A ∧
        ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), Nonempty (A ≃* (H ⧸ K)) := Iff.rfl

/-- $A$ is a simple subquotient of $G$ iff $A$ is simple and some $H \le G$ surjects onto $A$. -/
theorem isSimpleSubquotient_iff_exists_surjective :
    IsSimpleSubquotient A G ↔
      IsSimpleGroup A ∧ ∃ (H : Subgroup G) (f : H →* A), Function.Surjective f := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨H, K, _, ⟨e⟩⟩
    exact ⟨H, e.symm.toMonoidHom.comp (QuotientGroup.mk' K),
      e.symm.surjective.comp (QuotientGroup.mk'_surjective K)⟩
  · rintro ⟨H, f, hf⟩
    exact ⟨H, f.ker, f.normal_ker, ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm⟩⟩

/-- If $A$ is a simple subquotient of $G$, then $A$ is a simple group. -/
theorem IsSimpleSubquotient.isSimpleGroup (h : IsSimpleSubquotient A G) : IsSimpleGroup A := h.1

/-- A surjective homomorphism $G \to^* A$ onto a simple group exhibits $A$ as a simple
subquotient of $G$. -/
theorem isSimpleSubquotient_of_surjective [IsSimpleGroup A] {f : G →* A}
    (hf : Function.Surjective f) : IsSimpleSubquotient A G := by
  rw [isSimpleSubquotient_iff_exists_surjective]
  refine ⟨‹_›, ⊤, f.comp (⊤ : Subgroup G).subtype, fun a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf a; exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩

variable (G) in
/-- Every simple group is a simple subquotient of itself. -/
theorem IsSimpleSubquotient.self [IsSimpleGroup G] : IsSimpleSubquotient G G :=
  isSimpleSubquotient_of_surjective (f := MonoidHom.id G) Function.surjective_id

/-- Simple subquotients push forward along injective homomorphisms. -/
theorem IsSimpleSubquotient.of_injective {f : M →* G} (hf : Function.Injective f)
    (h : IsSimpleSubquotient A M) : IsSimpleSubquotient A G := by
  rw [isSimpleSubquotient_iff_exists_surjective] at h ⊢
  obtain ⟨hA, H, ψ, hψ⟩ := h
  exact ⟨hA, H.map f, ψ.comp (H.equivMapOfInjective f hf).symm.toMonoidHom,
    hψ.comp (H.equivMapOfInjective f hf).symm.surjective⟩

/-- Simple subquotients transport along group isomorphisms in the ambient group. -/
theorem IsSimpleSubquotient.of_mulEquiv_right (e : M ≃* G) (h : IsSimpleSubquotient A M) :
    IsSimpleSubquotient A G := h.of_injective (f := e.toMonoidHom) e.injective

/-- Every simple subquotient of a subgroup $H \le G$ is a simple subquotient of $G$. -/
theorem IsSimpleSubquotient.of_subgroup (H : Subgroup G) (h : IsSimpleSubquotient A H) :
    IsSimpleSubquotient A G := h.of_injective H.subtype_injective

/-- Simple subquotients pull back along surjective homomorphisms. -/
theorem IsSimpleSubquotient.of_surjective {f : G →* Q} (hf : Function.Surjective f)
    (h : IsSimpleSubquotient A Q) : IsSimpleSubquotient A G := by
  rw [isSimpleSubquotient_iff_exists_surjective] at h ⊢
  obtain ⟨hA, H, ψ, hψ⟩ := h
  let g : H.comap f →* H := (f.domRestrict (H.comap f)).codRestrict H fun x ↦ x.property
  have hg : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf y; exact ⟨⟨x, hy⟩, rfl⟩
  exact ⟨hA, H.comap f, ψ.comp g, hψ.comp hg⟩

/-- Every simple subquotient of a quotient $G / N$ is a simple subquotient of $G$. -/
theorem IsSimpleSubquotient.of_quotient (N : Subgroup G) [N.Normal]
    (h : IsSimpleSubquotient A (G ⧸ N)) : IsSimpleSubquotient A G :=
  h.of_surjective (QuotientGroup.mk'_surjective N)

/-- `IsSimpleSubquotient` is invariant under group isomorphisms in the first argument. -/
theorem IsSimpleSubquotient.congr_left (e : A ≃* A') :
    IsSimpleSubquotient A G ↔ IsSimpleSubquotient A' G := by
  simp_rw [isSimpleSubquotient_iff_exists_surjective, e.isSimpleGroup_congr]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨H, f, hf⟩ ↦ ⟨H, e.toMonoidHom.comp f, e.surjective.comp hf⟩,
     fun ⟨H, f, hf⟩ ↦ ⟨H, e.symm.toMonoidHom.comp f, e.symm.surjective.comp hf⟩⟩

/-- `IsSimpleSubquotient` is invariant under group isomorphisms in the second argument. -/
theorem IsSimpleSubquotient.congr_right (e : G ≃* G') :
    IsSimpleSubquotient A G ↔ IsSimpleSubquotient A G' :=
  ⟨fun h ↦ h.of_mulEquiv_right e, fun h ↦ h.of_mulEquiv_right e.symm⟩

/-- **Normal subgroup dichotomy**: for $N \trianglelefteq G$, every simple subquotient of $G$ is
a simple subquotient of $N$ or of $G / N$. -/
theorem IsSimpleSubquotient.or_of_normal (N : Subgroup G) [N.Normal]
    (h : IsSimpleSubquotient A G) :
    IsSimpleSubquotient A N ∨ IsSimpleSubquotient A (G ⧸ N) := by
  rw [isSimpleSubquotient_iff_exists_surjective] at h
  obtain ⟨hA, H, ψ, hψ⟩ := h
  have : IsSimpleGroup A := hA
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have : (φ.ker.map ψ).Normal := Subgroup.Normal.map inferInstance ψ hψ
  rcases hA.eq_bot_or_eq_top_of_normal (φ.ker.map ψ) with hbot | htop
  · right
    have hle : φ.ker ≤ ψ.ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker, ← Subgroup.mem_bot, ← hbot]; exact ⟨x, hx, rfl⟩
    have hlift : Function.Surjective (QuotientGroup.lift φ.ker ψ hle) := fun a ↦ by
      obtain ⟨x, rfl⟩ := hψ a; exact ⟨QuotientGroup.mk x, rfl⟩
    exact (isSimpleSubquotient_of_surjective hlift).of_injective
      (QuotientGroup.kerLift_injective φ)
  · left
    have hrest : Function.Surjective (ψ.domRestrict φ.ker) := fun a ↦ by
      obtain ⟨x, hx, rfl⟩ : a ∈ φ.ker.map ψ := htop.symm ▸ Subgroup.mem_top a
      exact ⟨⟨x, hx⟩, rfl⟩
    let ι : φ.ker →* N :=
      (H.subtype.domRestrict φ.ker).codRestrict N fun x ↦
          (QuotientGroup.eq_one_iff x.val.val).mp x.property
    have hι : Function.Injective ι := fun _ _ hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ z.val) hxy))
    exact (isSimpleSubquotient_of_surjective hrest).of_injective hι

/-- For $N \trianglelefteq G$, $A$ is a simple subquotient of $G$ iff it is a simple subquotient of
$N$ or of $G / N$. -/
theorem isSimpleSubquotient_iff_of_normal (N : Subgroup G) [N.Normal] :
    IsSimpleSubquotient A G ↔ IsSimpleSubquotient A N ∨ IsSimpleSubquotient A (G ⧸ N) :=
  ⟨fun h ↦ h.or_of_normal N, fun h ↦ h.elim (fun hN ↦ hN.of_subgroup N) (fun hQ ↦ hQ.of_quotient N)⟩

/-- A subsingleton group has no simple subquotients. -/
theorem not_isSimpleSubquotient_of_subsingleton [Subsingleton G] : ¬ IsSimpleSubquotient A G := by
  rw [isSimpleSubquotient_iff_exists_surjective]
  rintro ⟨_, _, f, hf⟩
  have : Subsingleton A := Function.Surjective.subsingleton hf
  exact false_of_nontrivial_of_subsingleton A

/-- Every simple subquotient of a finite group is finite. -/
theorem IsSimpleSubquotient.finite [Finite G] (h : IsSimpleSubquotient A G) : Finite A := by
  rw [isSimpleSubquotient_iff_exists_surjective] at h
  obtain ⟨_, _, f, hf⟩ := h; exact Finite.of_surjective f hf

/-- If $A$ is a simple subquotient of $G$, then $|A| \mid |G|$ in $\mathbb{N}$. -/
theorem IsSimpleSubquotient.card_dvd_card (h : IsSimpleSubquotient A G) :
    Nat.card A ∣ Nat.card G := by
  obtain ⟨_, H, K, _, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv]
  exact dvd_trans ⟨Nat.card K, Subgroup.card_eq_card_quotient_mul_card_subgroup K⟩
    (Subgroup.card_subgroup_dvd_card H)

end

/-- Every nontrivial finite group admits a proper normal subgroup $N$ with $G / N$ simple and
$|N| < |G|$. -/
theorem exists_normal_isSimpleGroup_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) ∧ Nat.card N < Nat.card G := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ N < ⊤}
  obtain ⟨N, ⟨hN_norm, hN_lt⟩, hN_max⟩ := S.toFinite.exists_maximal ⟨⊥, inferInstance, bot_lt_top⟩
  refine ⟨N, hN_norm, ?_,
    (Subgroup.card_lt_of_lt hN_lt).trans_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)⟩
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_lt.ne
  refine ⟨fun M hM ↦ ?_⟩
  have hle : N ≤ M.comap (QuotientGroup.mk' N) := fun x hx ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact M.one_mem
  rcases eq_or_lt_of_le (le_top : M.comap (QuotientGroup.mk' N) ≤ ⊤) with htop | hlt
  · right; rw [← Subgroup.comap_top (QuotientGroup.mk' N)] at htop
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N) htop
  · left; have hEq : M.comap (QuotientGroup.mk' N) = N :=
      le_antisymm (hN_max ⟨inferInstance, hlt⟩ hle) hle
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
      (hEq.trans (QuotientGroup.ker_mk' N).symm)

/-- A finite group $G$ is solvable iff every simple subquotient of $G$ is abelian. -/
theorem isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative {G : Type u} [Group G]
    [Finite G] :
    Group.IsSolvable G ↔
      ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → IsMulCommutative A := by
  constructor
  · intro hG A _ hA
    have : IsSimpleGroup A := hA.isSimpleGroup
    rw [isSimpleSubquotient_iff_exists_surjective] at hA
    obtain ⟨_, _, f, hf⟩ := hA
    exact isSimpleGroup_isSolvable_iff_isMulCommutative.mp (Group.isSolvable_of_surjective hf)
  · intro hall
    suffices ∀ (n : ℕ) (M : Subgroup G), Nat.card M = n →
        (∀ (A : Type u) [Group A], IsSimpleSubquotient A M → IsMulCommutative A) →
        Group.IsSolvable M by
      have : Group.IsSolvable (⊤ : Subgroup G) :=
        this (Nat.card (⊤ : Subgroup G)) ⊤ rfl fun A _ hA ↦ hall A (hA.of_subgroup ⊤)
      exact mulEquiv_isSolvable Subgroup.topEquiv
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M hcard hM
      rcases subsingleton_or_nontrivial M with hsub | _
      · exact Group.isSolvable_of_comm fun a b ↦ hsub.elim _ _
      · obtain ⟨N, _, _, hN_lt⟩ := exists_normal_isSimpleGroup_quotient M
        have hQ_comm : IsMulCommutative (M ⧸ N) :=
          hM (M ⧸ N) ((IsSimpleSubquotient.self (M ⧸ N)).of_quotient N)
        have hQ_solv : Group.IsSolvable (M ⧸ N) := Group.isSolvable_of_comm hQ_comm.is_comm.comm
        let eN := N.equivMapOfInjective M.subtype M.subtype_injective
        have hMap_solv : Group.IsSolvable (N.map M.subtype) :=
          ih (Nat.card N) (hcard ▸ hN_lt) (N.map M.subtype) (Nat.card_congr eN.toEquiv).symm
            fun A _ hA ↦ hM A ((hA.of_mulEquiv_right eN.symm).of_subgroup N)
        have hN_solv : Group.IsSolvable N := @mulEquiv_isSolvable _ _ _ _ hMap_solv eN.symm
        exact @Group.isSolvable_of_subgroup_quotient _ _ N _ hN_solv hQ_solv

end SimpleSubquotients

/-! ### 2. Group classes, closure predicates, and bundled formations -/

section GroupClassesAndFormations

/-- A *group class* in universe `u`: a predicate on groups `(G : Type u) [Group G]`. -/
abbrev GroupClass : Type (u + 1) := ∀ (G : Type u) [Group G], Prop

variable {ℭ ℭ₁ ℭ₂ : GroupClass.{u}}

/-- Pointwise order characterization on `GroupClass`. -/
theorem GroupClass.le_iff : ℭ₁ ≤ ℭ₂ ↔ ∀ (G : Type u) [Group G], ℭ₁ G → ℭ₂ G := Iff.rfl

/-- Apply a group-class inclusion `ℭ₁ ≤ ℭ₂` to a group `G`. -/
theorem GroupClass.apply_le (hle : ℭ₁ ≤ ℭ₂) (G : Type u) [Group G] (hG : ℭ₁ G) : ℭ₂ G :=
  hle G ‹_› hG

/-- A `GroupClass` is *isomorphism-closed* if it contains all subsingleton groups and is closed
under group isomorphisms. -/
def IsGroupClass (ℭ : GroupClass.{u}) : Prop :=
  (∀ (G : Type u) [Group G] [Subsingleton G], ℭ G) ∧
    ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → ℭ G → ℭ H

/-- Characterization of `PaperLib.IsGroupClass`. -/
theorem isGroupClass_iff :
    IsGroupClass ℭ ↔ (∀ (G : Type u) [Group G] [Subsingleton G], ℭ G) ∧
      ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → ℭ G → ℭ H := Iff.rfl

/-- An isomorphism-closed group class contains every subsingleton group. -/
theorem IsGroupClass.of_subsingleton (hℭ : IsGroupClass ℭ) (G : Type u) [Group G]
    [Subsingleton G] : ℭ G := hℭ.1 G

/-- An isomorphism-closed group class is preserved by group isomorphisms. -/
theorem IsGroupClass.of_mulEquiv (hℭ : IsGroupClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (hG : ℭ G) : ℭ H := hℭ.2 e hG

/-- Membership in an isomorphism-closed group class is invariant under `MulEquiv`. -/
theorem IsGroupClass.congr (hℭ : IsGroupClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : ℭ G ↔ ℭ H := ⟨hℭ.of_mulEquiv e, hℭ.of_mulEquiv e.symm⟩

/-- Intersection of two isomorphism-closed group classes is isomorphism-closed. -/
theorem IsGroupClass.inf (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) : IsGroupClass (ℭ₁ ⊓ ℭ₂) :=
  ⟨fun G _ _ ↦ ⟨h₁.of_subsingleton G, h₂.of_subsingleton G⟩,
    fun e ⟨hG₁, hG₂⟩ ↦ ⟨h₁.of_mulEquiv e hG₁, h₂.of_mulEquiv e hG₂⟩⟩

/-- The universal group class $\top$ is isomorphism-closed. -/
theorem isGroupClass_top : IsGroupClass (⊤ : GroupClass.{u}) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- A `GroupClass` is *subgroup-closed* ($S$-closed) if $G \in \mathfrak{C} \implies H \in
\mathfrak{C}$ for every $H \le G$. -/
def IsSubgroupClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (H : Subgroup G), ℭ G → ℭ H

/-- Characterization of `PaperLib.IsSubgroupClosed`. -/
theorem isSubgroupClosed_iff :
    IsSubgroupClosed ℭ ↔ ∀ (G : Type u) [Group G] (H : Subgroup G), ℭ G → ℭ H := Iff.rfl

/-- Intersection of two subgroup-closed group classes is subgroup-closed. -/
theorem IsSubgroupClosed.inf (h₁ : IsSubgroupClosed ℭ₁) (h₂ : IsSubgroupClosed ℭ₂) :
    IsSubgroupClosed (ℭ₁ ⊓ ℭ₂) := fun G _ H ⟨hG₁, hG₂⟩ ↦ ⟨h₁ G H hG₁, h₂ G H hG₂⟩

/-- The universal group class $\top$ is subgroup-closed. -/
theorem isSubgroupClosed_top : IsSubgroupClosed (⊤ : GroupClass.{u}) := fun _ _ _ _ ↦ trivial

/-- A `GroupClass` is *quotient-closed* ($Q$-closed) if $G \in \mathfrak{C} \implies G / N \in
\mathfrak{C}$ for every $N \trianglelefteq G$. -/
def IsQuotientClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ G → ℭ (G ⧸ N)

/-- Characterization of `PaperLib.IsQuotientClosed`. -/
theorem isQuotientClosed_iff :
    IsQuotientClosed ℭ ↔
      ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ G → ℭ (G ⧸ N) := Iff.rfl

/-- Intersection of two quotient-closed group classes is quotient-closed. -/
theorem IsQuotientClosed.inf (h₁ : IsQuotientClosed ℭ₁) (h₂ : IsQuotientClosed ℭ₂) :
    IsQuotientClosed (ℭ₁ ⊓ ℭ₂) := fun G _ N _ ⟨hG₁, hG₂⟩ ↦ ⟨h₁ G N hG₁, h₂ G N hG₂⟩

/-- The universal group class $\top$ is quotient-closed. -/
theorem isQuotientClosed_top : IsQuotientClosed (⊤ : GroupClass.{u}) := fun _ _ _ _ _ ↦ trivial

/-- A `GroupClass` is *subdirect-product-closed* ($R_0$-closed) if $G / N_1, G / N_2 \in
\mathfrak{C} \implies G / (N_1 \sqcap N_2) \in \mathfrak{C}$. -/
def IsSubdirectClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
    ℭ (G ⧸ N₁) → ℭ (G ⧸ N₂) → ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G))

/-- Characterization of `PaperLib.IsSubdirectClosed`. -/
theorem isSubdirectClosed_iff :
    IsSubdirectClosed ℭ ↔
      ∀ (G : Type u) [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        ℭ (G ⧸ N₁) → ℭ (G ⧸ N₂) → ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G)) := Iff.rfl

/-- Intersection of two subdirect-product-closed group classes is subdirect-product-closed. -/
theorem IsSubdirectClosed.inf (h₁ : IsSubdirectClosed ℭ₁) (h₂ : IsSubdirectClosed ℭ₂) :
    IsSubdirectClosed (ℭ₁ ⊓ ℭ₂) :=
  fun G _ N₁ N₂ _ _ ⟨h₁₁, h₁₂⟩ ⟨h₂₁, h₂₂⟩ ↦ ⟨h₁ G N₁ N₂ h₁₁ h₂₁, h₂ G N₁ N₂ h₁₂ h₂₂⟩

/-- The universal group class $\top$ is subdirect-product-closed. -/
theorem isSubdirectClosed_top : IsSubdirectClosed (⊤ : GroupClass.{u}) :=
  fun _ _ _ _ _ _ _ _ ↦ trivial

/-- A `GroupClass` is *extension-closed* if $N, G / N \in \mathfrak{C} \implies G \in
\mathfrak{C}$ for every $N \trianglelefteq G$. -/
def IsExtensionClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ N → ℭ (G ⧸ N) → ℭ G

/-- Characterization of `PaperLib.IsExtensionClosed`. -/
theorem isExtensionClosed_iff :
    IsExtensionClosed ℭ ↔
      ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ N → ℭ (G ⧸ N) → ℭ G := Iff.rfl

/-- Intersection of two extension-closed group classes is extension-closed. -/
theorem IsExtensionClosed.inf (h₁ : IsExtensionClosed ℭ₁) (h₂ : IsExtensionClosed ℭ₂) :
    IsExtensionClosed (ℭ₁ ⊓ ℭ₂) :=
  fun G _ N _ ⟨hN₁, hN₂⟩ ⟨hQ₁, hQ₂⟩ ↦ ⟨h₁ G N hN₁ hQ₁, h₂ G N hN₂ hQ₂⟩

/-- The universal group class $\top$ is extension-closed. -/
theorem isExtensionClosed_top : IsExtensionClosed (⊤ : GroupClass.{u}) :=
  fun _ _ _ _ _ _ ↦ trivial

/-- A `GroupClass` is a *formation* if it is isomorphism-, quotient-, and $R_0$-closed. -/
def IsFormation (ℭ : GroupClass.{u}) : Prop :=
  IsGroupClass ℭ ∧ IsQuotientClosed ℭ ∧ IsSubdirectClosed ℭ

/-- Characterization of `PaperLib.IsFormation`. -/
theorem isFormation_iff :
    IsFormation ℭ ↔ IsGroupClass ℭ ∧ IsQuotientClosed ℭ ∧ IsSubdirectClosed ℭ := Iff.rfl

/-- Intersection of two formations is a formation. -/
theorem IsFormation.inf (h₁ : IsFormation ℭ₁) (h₂ : IsFormation ℭ₂) : IsFormation (ℭ₁ ⊓ ℭ₂) :=
  ⟨h₁.1.inf h₂.1, h₁.2.1.inf h₂.2.1, h₁.2.2.inf h₂.2.2⟩

/-- The universal group class $\top$ is a formation. -/
theorem isFormation_top : IsFormation (⊤ : GroupClass.{u}) :=
  ⟨isGroupClass_top, isQuotientClosed_top, isSubdirectClosed_top⟩

/-- A bundled *formation* of groups in universe `u`. -/
@[expose] def Formation : Type (u + 1) :=
  { ℭ : GroupClass.{u} // IsFormation ℭ }

/-- The underlying group class of a bundled `Formation`. -/
@[expose] def Formation.carrier (F : Formation.{u}) : GroupClass.{u} := F.val

/-- Proof that the underlying group class of a bundled `Formation` is a formation. -/
theorem Formation.isFormation (F : Formation.{u}) : IsFormation F.carrier := F.property

/-- Construct a bundled `Formation` from a `GroupClass` and a proof that it is a formation. -/
@[expose] def Formation.mk (carrier : GroupClass.{u}) (h : IsFormation carrier) :
    Formation.{u} :=
  ⟨carrier, h⟩

/-- Coercion from a bundled `Formation` to its underlying `GroupClass`. -/
instance instCoeFormationGroupClass : Coe Formation.{u} GroupClass.{u} := ⟨Formation.carrier⟩

/-- Extensionality for bundled formations via their underlying group classes. -/
@[ext] theorem Formation.ext {F₁ F₂ : Formation.{u}}
    (h : (F₁ : GroupClass.{u}) = (F₂ : GroupClass.{u})) : F₁ = F₂ :=
  Subtype.ext h

/-- Bundled formations are partially ordered by inclusion of underlying group classes. -/
instance instPartialOrderFormation : PartialOrder Formation.{u} where
  le F₁ F₂ := F₁.carrier ≤ F₂.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Formation.ext (le_antisymm h₁ h₂)

/-- Bundled formations form a meet-semilattice under intersection. -/
instance instSemilatticeInfFormation : SemilatticeInf Formation.{u} where
  inf F₁ F₂ := ⟨F₁.carrier ⊓ F₂.carrier, F₁.isFormation.inf F₂.isFormation⟩
  inf_le_left _ _ := inf_le_left (α := GroupClass.{u})
  inf_le_right _ _ := inf_le_right (α := GroupClass.{u})
  le_inf _ _ _ h₁ h₂ := le_inf (α := GroupClass.{u}) h₁ h₂

/-- The universal formation $\top$ is the top element of `Formation`. -/
instance instOrderTopFormation : OrderTop Formation.{u} where
  top := ⟨⊤, isFormation_top⟩
  le_top _ _ _ _ := trivial

/-- Order characterization for bundled formations via their underlying group classes. -/
theorem Formation.le_iff {F₁ F₂ : Formation.{u}} :
    F₁ ≤ F₂ ↔ (F₁ : GroupClass.{u}) ≤ (F₂ : GroupClass.{u}) := Iff.rfl

/-- Coercion of a binary infimum of bundled formations to `GroupClass`. -/
@[simp] theorem Formation.coe_inf (F₁ F₂ : Formation.{u}) :
    ((F₁ ⊓ F₂ : Formation.{u}) : GroupClass.{u}) = (F₁ : GroupClass.{u}) ⊓ (F₂ : GroupClass.{u}) :=
  rfl

/-- Coercion of the top formation `⊤` to `GroupClass`. -/
@[simp] theorem Formation.coe_top :
    ((⊤ : Formation.{u}) : GroupClass.{u}) = (⊤ : GroupClass.{u}) := rfl

/-- Underlying `GroupClass` of an optional formation `Option Formation.{u}`, interpreting `none`
as the empty class `⊥` and `some F` as the formation `(F : GroupClass.{u})`. -/
@[expose] def Formation.ofOption (F? : Option Formation.{u}) : GroupClass.{u} :=
  match F? with
  | none => ⊥
  | some F => (F : GroupClass.{u})

/-- Evaluating `Formation.ofOption none` yields the empty group class `⊥`. -/
@[simp] theorem Formation.ofOption_none : Formation.ofOption (none : Option Formation.{u}) = ⊥ :=
  rfl

/-- Evaluating `Formation.ofOption (some F)` yields the underlying group class of `F`. -/
@[simp] theorem Formation.ofOption_some (F : Formation.{u}) :
    Formation.ofOption (some F) = (F : GroupClass.{u}) := rfl

/-- Monotonicity of `Formation.ofOption` under pointwise `Option` inclusion. -/
theorem Formation.ofOption_mono {F₁? F₂? : Option Formation.{u}}
    (h : ∀ F₁, F₁? = some F₁ → ∃ F₂, F₂? = some F₂ ∧ F₁ ≤ F₂) :
    Formation.ofOption F₁? ≤ Formation.ofOption F₂? := by
  cases F₁? with
  | none => exact bot_le
  | some F₁ =>
    obtain ⟨F₂, rfl, hle⟩ := h F₁ rfl
    exact hle

/-- A *formation function* assigns an optional formation (`none` representing the empty class
$\emptyset$) to every prime number $p$. -/
abbrev FormationFunction : Type (u + 1) := {p : ℕ // p.Prime} → Option Formation.{u}

/-- Isomorphism invariance for functions assigning optional formations to simple groups
`(A : Type u) [Group A] [IsSimpleGroup A]`. -/
def IsSimpleGroupFormationFunction
    (f : ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u}) : Prop :=
  ∀ {A B : Type u} [Group A] [Group B] [IsSimpleGroup A] [IsSimpleGroup B],
    (A ≃* B) → f A = f B

/-- Characterization of `PaperLib.IsSimpleGroupFormationFunction`. -/
theorem isSimpleGroupFormationFunction_iff
    {f : ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u}} :
    IsSimpleGroupFormationFunction f ↔
      ∀ {A B : Type u} [Group A] [Group B] [IsSimpleGroup A] [IsSimpleGroup B],
        (A ≃* B) → f A = f B := Iff.rfl

/-- A *simple-group formation function* assigns an isomorphism-invariant optional formation
(`none` representing the empty class $\emptyset$) to every simple group `(A : Type u) [Group A]
[IsSimpleGroup A]`. -/
@[expose] def SimpleGroupFormationFunction : Type (u + 1) :=
  { f : ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u} //
      IsSimpleGroupFormationFunction f }

/-- Underlying function of a `SimpleGroupFormationFunction`, preserving both the carrier type and
its `Group` structure. -/
@[expose] def SimpleGroupFormationFunction.toFun (f : SimpleGroupFormationFunction.{u})
    (A : Type u) [Group A] [IsSimpleGroup A] : Option Formation.{u} :=
  f.val A

/-- Coercion from a `SimpleGroupFormationFunction` to a function on simple groups. -/
instance instCoeFunSimpleGroupFormationFunction :
    CoeFun SimpleGroupFormationFunction.{u}
      (fun _ ↦ ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u}) :=
  ⟨SimpleGroupFormationFunction.toFun⟩

/-- Construct a `SimpleGroupFormationFunction` from a function on simple groups and a proof of
isomorphism invariance. -/
@[expose] def SimpleGroupFormationFunction.mk
    (toFun : ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u})
    (map_mulEquiv' : IsSimpleGroupFormationFunction toFun) :
    SimpleGroupFormationFunction.{u} :=
  ⟨toFun, map_mulEquiv'⟩

/-- Beta-reduction for `SimpleGroupFormationFunction.mk`. -/
@[simp] theorem SimpleGroupFormationFunction.mk_apply
    (toFun : ∀ (A : Type u) [Group A] [IsSimpleGroup A], Option Formation.{u})
    (map_mulEquiv' : IsSimpleGroupFormationFunction toFun)
    (A : Type u) [Group A] [IsSimpleGroup A] :
    (SimpleGroupFormationFunction.mk toFun map_mulEquiv') A = toFun A := rfl

/-- Isomorphism invariance of a `SimpleGroupFormationFunction`. -/
theorem SimpleGroupFormationFunction.map_mulEquiv (f : SimpleGroupFormationFunction.{u})
    {A B : Type u} [Group A] [Group B] [IsSimpleGroup A] [IsSimpleGroup B]
    (e : A ≃* B) : f A = f B :=
  f.property e

/-- Extensionality for `SimpleGroupFormationFunction`. -/
@[ext] theorem SimpleGroupFormationFunction.ext {f₁ f₂ : SimpleGroupFormationFunction.{u}}
    (h : ∀ (A : Type u) [Group A] [IsSimpleGroup A], f₁ A = f₂ A) : f₁ = f₂ :=
  Subtype.ext <| funext fun A ↦ funext fun _ ↦ funext fun _ ↦ h A

end GroupClassesAndFormations

/-! ### 3. Simple-subquotient classes, solvable and $p$-solvable classes -/

section SimpleSubquotientClasses

/-- The group class `PaperLib.nonAbelianSimpleSubquotientClass s` consists of all groups $G$
whose every non-abelian simple subquotient (section $H / K$ with $K \trianglelefteq H \le G$, as
distinct from Jordan–Hölder composition factors) belongs to $s$. -/
def nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → ¬ IsMulCommutative A → s A

/-- Membership characterization for `PaperLib.nonAbelianSimpleSubquotientClass`. -/
theorem nonAbelianSimpleSubquotientClass_apply (s : GroupClass.{u}) (G : Type u) [Group G] :
    nonAbelianSimpleSubquotientClass s G ↔
      ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → ¬ IsMulCommutative A → s A := Iff.rfl

/-- Equivalent characterization of `PaperLib.nonAbelianSimpleSubquotientClass` using non-solvable
simple subquotients. -/
theorem nonAbelianSimpleSubquotientClass_iff_not_isSolvable (s : GroupClass.{u})
    (G : Type u) [Group G] :
    nonAbelianSimpleSubquotientClass s G ↔
      ∀ (A : Type u) [Group A], IsSimpleSubquotient A G → ¬ Group.IsSolvable A → s A := by
  refine forall₂_congr fun A _ ↦ forall_congr' fun hA ↦ ?_
  have : IsSimpleGroup A := hA.isSimpleGroup
  rw [isSimpleGroup_isSolvable_iff_isMulCommutative]

/-- The operator `PaperLib.nonAbelianSimpleSubquotientClass` is monotone. -/
theorem nonAbelianSimpleSubquotientClass_mono :
    Monotone nonAbelianSimpleSubquotientClass.{u} :=
  fun _ _ hle _ _ hG A _ hSub hNA ↦ hle A _ (hG A hSub hNA)

/-- The group class `PaperLib.nonAbelianSimpleSubquotients ℭ` of all non-abelian simple groups
occurring as simple subquotients (sections $H / K$ with $K \trianglelefteq H \le G$) of groups in
$\mathfrak{C}$. -/
def nonAbelianSimpleSubquotients (ℭ : GroupClass.{u}) : GroupClass.{u} :=
  fun A _ ↦ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧
    ∃ (G : Type u) (_ : Group G), ℭ G ∧ IsSimpleSubquotient A G

/-- Membership characterization for `PaperLib.nonAbelianSimpleSubquotients`. -/
theorem nonAbelianSimpleSubquotients_apply (ℭ : GroupClass.{u}) (A : Type u) [Group A] :
    nonAbelianSimpleSubquotients ℭ A ↔ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧
      ∃ (G : Type u) (_ : Group G), ℭ G ∧ IsSimpleSubquotient A G := Iff.rfl

/-- The operator `PaperLib.nonAbelianSimpleSubquotients` is monotone with respect to class
inclusion. -/
theorem nonAbelianSimpleSubquotients_mono : Monotone nonAbelianSimpleSubquotients.{u} :=
  fun _ _ hle _ _ ⟨hS, hNA, G, inst, hG, hSub⟩ ↦ ⟨hS, hNA, G, inst, hle G inst hG, hSub⟩

/-- The *simple-subquotient extension class* generated by $\mathfrak{C}$: groups whose every
non-abelian simple subquotient (section $H / K$ with $K \trianglelefteq H \le G$) occurs as a
simple subquotient of some group in $\mathfrak{C}$. -/
def simpleSubquotientExtensionClass (ℭ : GroupClass.{u}) : GroupClass.{u} :=
  nonAbelianSimpleSubquotientClass (nonAbelianSimpleSubquotients ℭ)

/-- Membership characterization for `PaperLib.simpleSubquotientExtensionClass`. -/
theorem simpleSubquotientExtensionClass_apply (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    simpleSubquotientExtensionClass ℭ G ↔
      nonAbelianSimpleSubquotientClass (nonAbelianSimpleSubquotients ℭ) G := Iff.rfl

/-- The group class $\mathfrak{S}$ of all solvable groups in universe `u`. -/
def solvableClass : GroupClass.{u} := fun G _ ↦ Group.IsSolvable G

/-- Membership characterization for `PaperLib.solvableClass`. -/
@[simp] theorem solvableClass_apply (G : Type u) [Group G] :
    solvableClass G ↔ Group.IsSolvable G := Iff.rfl

/-- The group class $\mathfrak{S}_p$ of all $p$-solvable groups (`Group.IsPSolvable p`). -/
def pSolvableClass (p : ℕ) : GroupClass.{u} := fun G _ ↦ Group.IsPSolvable p G

/-- Membership characterization for `PaperLib.pSolvableClass`. -/
@[simp] theorem pSolvableClass_apply (p : ℕ) (G : Type u) [Group G] :
    pSolvableClass p G ↔ Group.IsPSolvable p G := Iff.rfl

end SimpleSubquotientClasses

/-! ### 4. Formation residuals and formation products -/

section FormationResidualAndProduct

/-- The *$\mathfrak{C}$-residual* $G^{\mathfrak{C}} = \bigcap \{N \trianglelefteq G \mid G / N \in
\mathfrak{C}\}$. -/
def formationResidual (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | ∃ (_ : N.Normal), ℭ (G ⧸ N)}

/-- Definitional expansion of `PaperLib.formationResidual`. -/
theorem formationResidual_def (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    formationResidual ℭ G = sInf {N : Subgroup G | ∃ (_ : N.Normal), ℭ (G ⧸ N)} := by rfl

/-- Membership characterization for the formation residual $G^{\mathfrak{C}}$. -/
theorem mem_formationResidual_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {g : G} :
    g ∈ formationResidual ℭ G ↔ ∀ (N : Subgroup G) [N.Normal], ℭ (G ⧸ N) → g ∈ N := by
  simp only [formationResidual_def, Subgroup.mem_sInf, Set.mem_ofPred_eq, forall_exists_index]

/-- For any group class $\mathfrak{C}$, the residual $G^{\mathfrak{C}}$ is normal in $G$. -/
instance instNormalFormationResidual (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    (formationResidual ℭ G).Normal :=
  ⟨fun n hn g ↦ mem_formationResidual_iff.mpr fun N hN hQ ↦
    hN.conj_mem n (mem_formationResidual_iff.mp hn N hQ) g⟩

/-- If $N \trianglelefteq G$ satisfies $G / N \in \mathfrak{C}$, then $G^{\mathfrak{C}} \le N$. -/
theorem formationResidual_le_of_normal {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hQ : ℭ (G ⧸ N)) : formationResidual ℭ G ≤ N :=
  sInf_le ⟨‹_›, hQ⟩

/-- Characterization of subgroups contained in $G^{\mathfrak{C}}$. -/
theorem le_formationResidual_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {K : Subgroup G} :
    K ≤ formationResidual ℭ G ↔ ∀ (N : Subgroup G) [N.Normal], ℭ (G ⧸ N) → K ≤ N := by
  rw [formationResidual_def, le_sInf_iff]
  simp only [Set.mem_ofPred_eq, forall_exists_index]

/-- The formation residual $G^{\mathfrak{C}}$ is antitone in $\mathfrak{C}$. -/
theorem formationResidual_anti {ℭ₁ ℭ₂ : GroupClass.{u}} (hle : ℭ₁ ≤ ℭ₂) (G : Type u) [Group G] :
    formationResidual ℭ₂ G ≤ formationResidual ℭ₁ G :=
  le_formationResidual_iff.mpr fun N _ hQ ↦ formationResidual_le_of_normal N (hle (G ⧸ N) _ hQ)

/-- On any subsingleton group, the formation residual vanishes. -/
@[simp] theorem formationResidual_eq_bot_of_subsingleton {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    [Subsingleton G] : formationResidual ℭ G = ⊥ := Subsingleton.elim _ _

/-- Predicate asserting that the residual quotient $G / G^{\mathfrak{C}}$ lies in $\mathfrak{C}$. -/
def HasResidualQuotient (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Prop :=
  ℭ (G ⧸ formationResidual ℭ G)

/-- Characterization of `PaperLib.HasResidualQuotient`. -/
@[simp] theorem hasResidualQuotient_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] :
    HasResidualQuotient ℭ G ↔ ℭ (G ⧸ formationResidual ℭ G) := Iff.rfl

/-- The *formation product* $\mathfrak{C}_1 \mathfrak{C}_2 = \{G \mid G^{\mathfrak{C}_2} \in
\mathfrak{C}_1\}$. -/
def formationProduct (ℭ₁ ℭ₂ : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ ℭ₁ (formationResidual ℭ₂ G)

/-- Membership characterization for `PaperLib.formationProduct`. -/
@[simp] theorem formationProduct_apply (ℭ₁ ℭ₂ : GroupClass.{u}) (G : Type u) [Group G] :
    formationProduct ℭ₁ ℭ₂ G ↔ ℭ₁ (formationResidual ℭ₂ G) := Iff.rfl

/-- The *extension product* $\mathfrak{C}_1 \ast \mathfrak{C}_2 = \{G \mid \exists N \trianglelefteq
G,\, N \in \mathfrak{C}_1 \land G / N \in \mathfrak{C}_2\}$. -/
def extFormationProduct (ℭ₁ ℭ₂ : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ ∃ (N : Subgroup G) (_ : N.Normal), ℭ₁ N ∧ ℭ₂ (G ⧸ N)

/-- Membership characterization for `PaperLib.extFormationProduct`. -/
theorem extFormationProduct_apply (ℭ₁ ℭ₂ : GroupClass.{u}) (G : Type u) [Group G] :
    extFormationProduct ℭ₁ ℭ₂ G ↔
      ∃ (N : Subgroup G) (_ : N.Normal), ℭ₁ N ∧ ℭ₂ (G ⧸ N) := Iff.rfl

end FormationResidualAndProduct

/-! ### 5. Minimal non-class groups -/

section MinimalNonClasses

private lemma comap_equiv_lt_top {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {M : Subgroup H} (hM : M < ⊤) : M.comap e.toMonoidHom < ⊤ := by
  rw [lt_top_iff_ne_top] at hM ⊢
  rwa [← Subgroup.comap_top e.toMonoidHom, (Subgroup.comap_injective e.surjective).ne_iff]

private noncomputable def subgroupComapEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (M : Subgroup H) : M.comap e.toMonoidHom ≃* M :=
  ((M.comap e.toMonoidHom).equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective e.surjective M))

private lemma upperPSeries_subgroupOf_le {p : ℕ} {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (n : ℕ) :
    (Subgroup.upperPSeries p G n).subgroupOf K ≤ Subgroup.upperPSeries p K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let U := Subgroup.upperPSeries p G n; let V := Subgroup.upperPSeries p K n
    let N := (Subgroup.upperPSeries p G (n + 1)).subgroupOf K
    let φ : N →* G ⧸ U := (QuotientGroup.mk' U).comp (K.subtype.comp N.subtype)
    let ψ : N →* K ⧸ V := (QuotientGroup.mk' V).comp N.subtype
    have hker_le : φ.ker ≤ ψ.ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker] at hx ⊢
      exact (QuotientGroup.eq_one_iff (x : K)).mpr (ih ((QuotientGroup.eq_one_iff (x : G)).mp hx))
    let q : (N ⧸ φ.ker) →* N.map (QuotientGroup.mk' V) :=
      QuotientGroup.lift φ.ker (ψ.codRestrict _ fun x ↦ ⟨x.val, x.property, rfl⟩) (fun x hx ↦ by
        rw [MonoidHom.mem_ker, Subgroup.mk_eq_one]; exact hker_le hx)
    have hq_surj : Function.Surjective q := fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩
    have : (N.map (QuotientGroup.mk' V)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective V)
    rw [Subgroup.upperPSeries_succ p K n]
    split_ifs with hmod
    · rw [← Subgroup.map_le_iff_le_comap]
      refine Subgroup.le_piCore_of_isPiGroup ?_
      have hrange : φ.range ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ U) := by
        rintro _ ⟨x, rfl⟩
        have hx := x.property
        rw [Subgroup.mem_subgroupOf, Subgroup.upperPSeries_succ p G n] at hx
        simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
        exact hx
      exact (((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ U)).of_injective
        (Subgroup.inclusion hrange) (Subgroup.inclusion_injective hrange)).of_equiv
        (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective q hq_surj
    · rw [← Subgroup.map_le_iff_le_comap]
      refine Subgroup.le_pCore_of_normal_of_isPGroup ?_
      have hrange : φ.range ≤ Subgroup.pCore p (G ⧸ U) := by
        rintro _ ⟨x, rfl⟩
        have hx := x.property
        rw [Subgroup.mem_subgroupOf, Subgroup.upperPSeries_succ p G n] at hx
        simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
        exact hx
      exact (((Subgroup.isPGroup_pCore p (G ⧸ U)).of_injective
        (Subgroup.inclusion hrange) (Subgroup.inclusion_injective hrange)).of_equiv
        (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective q hq_surj

private lemma isPSolvable_subgroup_of_finite {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hG : _root_.Group.IsPSolvable p G) (K : Subgroup G) : _root_.Group.IsPSolvable p K := by
  obtain ⟨n, hn⟩ := (_root_.Group.isPSolvable_iff p G).mp hG
  exact (_root_.Group.isPSolvable_iff p K).mpr ⟨n, top_unique <| calc
    (⊤ : Subgroup K) = (Subgroup.upperPSeries p G n).subgroupOf K := by rw [hn]; rfl
    _ ≤ Subgroup.upperPSeries p K n := upperPSeries_subgroupOf_le K n⟩

private lemma forall_lt_top_iff_isCoatom {G : Type*} [Group G] [Finite G]
    {P : Subgroup G → Prop} (hdown : ∀ {H M : Subgroup G}, H ≤ M → P M → P H) :
    (∀ H : Subgroup G, H < ⊤ → P H) ↔ ∀ M : Subgroup G, IsCoatom M → P M := by
  refine ⟨fun h M hM ↦ h M (lt_top_iff_ne_top.mpr hM.1), fun h H hH ↦ ?_⟩
  rcases eq_top_or_exists_le_coatom H with rfl | ⟨M, hM, hHM⟩
  · exact (lt_irrefl ⊤ hH).elim
  · exact hdown hHM (h M hM)

namespace Group

/-- A group $G$ is *minimal non-$\mathfrak{C}$* if $G \notin \mathfrak{C}$ and every proper
subgroup $H < \top$ belongs to $\mathfrak{C}$. -/
def IsMinimalNonClass (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Prop :=
  ¬ ℭ G ∧ ∀ (H : Subgroup G), H < ⊤ → ℭ H

/-- Characterization of `PaperLib.Group.IsMinimalNonClass`. -/
theorem isMinimalNonClass_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] :
    IsMinimalNonClass ℭ G ↔ ¬ ℭ G ∧ ∀ (H : Subgroup G), H < ⊤ → ℭ H := Iff.rfl

/-- On finite groups, for an isomorphism- and subgroup-closed class $\mathfrak{C}$, being minimal
non-$\mathfrak{C}$ is equivalent to $G \notin \mathfrak{C}$ and every maximal subgroup in
$\mathfrak{C}$. -/
theorem isMinimalNonClass_iff_isCoatom {ℭ : GroupClass.{u}} (hSub : IsSubgroupClosed ℭ)
    (hG : IsGroupClass ℭ) {G : Type u} [Group G] [Finite G] :
    IsMinimalNonClass ℭ G ↔ ¬ ℭ G ∧ ∀ (M : Subgroup G), IsCoatom M → ℭ M :=
  and_congr_right fun _ ↦ forall_lt_top_iff_isCoatom fun hHM hM ↦
    hG.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hHM) (hSub _ _ hM)

/-- `PaperLib.Group.IsMinimalNonClass` is preserved by `MulEquiv` when $\mathfrak{C}$ is
isomorphism-closed. -/
theorem IsMinimalNonClass.of_mulEquiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) (hG : IsMinimalNonClass ℭ G) :
    IsMinimalNonClass ℭ H :=
  ⟨fun hH ↦ hG.1 (hℭ.of_mulEquiv e.symm hH), fun M hM ↦
    hℭ.of_mulEquiv (subgroupComapEquiv e M) (hG.2 _ (comap_equiv_lt_top e hM))⟩

/-- A group $G$ is *minimal non-nilpotent* if it is not nilpotent and every proper subgroup is
nilpotent. -/
def IsMinimalNonNilpotent (G : Type*) [Group G] : Prop :=
  ¬ _root_.Group.IsNilpotent G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsNilpotent H

/-- Characterization of `PaperLib.Group.IsMinimalNonNilpotent`. -/
theorem isMinimalNonNilpotent_iff {G : Type*} [Group G] :
    IsMinimalNonNilpotent G ↔
      ¬ _root_.Group.IsNilpotent G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsNilpotent H :=
  Iff.rfl

/-- A finite group is minimal non-nilpotent iff it is not nilpotent and every maximal subgroup is
nilpotent. -/
theorem isMinimalNonNilpotent_iff_isCoatom {G : Type*} [Group G] [Finite G] :
    IsMinimalNonNilpotent G ↔
      ¬ _root_.Group.IsNilpotent G ∧
        ∀ (M : Subgroup G), IsCoatom M → _root_.Group.IsNilpotent M :=
  and_congr_right fun _ ↦ forall_lt_top_iff_isCoatom fun hHM hM ↦ by
    have : _root_.Group.IsNilpotent _ := hM
    exact (_root_.Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hHM)).mp inferInstance

/-- `PaperLib.Group.IsMinimalNonNilpotent` is preserved by group isomorphisms. -/
theorem IsMinimalNonNilpotent.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsMinimalNonNilpotent G) : IsMinimalNonNilpotent H :=
  ⟨fun hNil ↦ hG.1 ((_root_.Group.isNilpotent_congr e).mpr hNil), fun M hM ↦ by
    have : _root_.Group.IsNilpotent (M.comap e.toMonoidHom) :=
      hG.2 _ (comap_equiv_lt_top e hM)
    exact (_root_.Group.isNilpotent_congr (subgroupComapEquiv e M)).mp inferInstance⟩

/-- A group $G$ is *minimal non-solvable* if it is not solvable and every proper subgroup is
solvable. -/
def IsMinimalNonSolvable (G : Type*) [Group G] : Prop :=
  ¬ _root_.Group.IsSolvable G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsSolvable H

/-- Characterization of `PaperLib.Group.IsMinimalNonSolvable`. -/
theorem isMinimalNonSolvable_iff {G : Type*} [Group G] :
    IsMinimalNonSolvable G ↔
      ¬ _root_.Group.IsSolvable G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsSolvable H :=
  Iff.rfl

/-- A finite group is minimal non-solvable iff it is not solvable and every maximal subgroup is
solvable. -/
theorem isMinimalNonSolvable_iff_isCoatom {G : Type*} [Group G] [Finite G] :
    IsMinimalNonSolvable G ↔
      ¬ _root_.Group.IsSolvable G ∧ ∀ (M : Subgroup G), IsCoatom M → _root_.Group.IsSolvable M :=
  and_congr_right fun _ ↦ forall_lt_top_iff_isCoatom fun hHM hM ↦ by
    have : _root_.Group.IsSolvable _ := hM
    exact mulEquiv_isSolvable (Subgroup.subgroupOfEquivOfLe hHM)

/-- `PaperLib.Group.IsMinimalNonSolvable` is preserved by group isomorphisms. -/
theorem IsMinimalNonSolvable.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsMinimalNonSolvable G) : IsMinimalNonSolvable H :=
  ⟨fun hSolv ↦ hG.1 (@mulEquiv_isSolvable _ _ _ _ hSolv e.symm), fun M hM ↦
    @mulEquiv_isSolvable _ _ _ _ (hG.2 _ (comap_equiv_lt_top e hM)) (subgroupComapEquiv e M)⟩

/-- A group $G$ is *minimal non-$p$-solvable* if it is not $p$-solvable (`Group.IsPSolvable p`)
and every proper subgroup is $p$-solvable. -/
def IsMinimalNonPSolvable (p : ℕ) (G : Type*) [Group G] : Prop :=
  ¬ _root_.Group.IsPSolvable p G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsPSolvable p H

/-- Characterization of `PaperLib.Group.IsMinimalNonPSolvable`. -/
theorem isMinimalNonPSolvable_iff {p : ℕ} {G : Type*} [Group G] :
    IsMinimalNonPSolvable p G ↔
      ¬ _root_.Group.IsPSolvable p G ∧ ∀ (H : Subgroup G), H < ⊤ → _root_.Group.IsPSolvable p H :=
  Iff.rfl

/-- A finite group is minimal non-$p$-solvable iff it is not $p$-solvable and every maximal
subgroup is $p$-solvable. -/
theorem isMinimalNonPSolvable_iff_isCoatom {p : ℕ} {G : Type*} [Group G] [Finite G] :
    IsMinimalNonPSolvable p G ↔
      ¬ _root_.Group.IsPSolvable p G ∧
        ∀ (M : Subgroup G), IsCoatom M → _root_.Group.IsPSolvable p M :=
  and_congr_right fun _ ↦ forall_lt_top_iff_isCoatom fun hHM hM ↦
    (Subgroup.subgroupOfEquivOfLe hHM).isPSolvable_congr.mp (isPSolvable_subgroup_of_finite hM _)

/-- `PaperLib.Group.IsMinimalNonPSolvable` is preserved by group isomorphisms. -/
theorem IsMinimalNonPSolvable.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsMinimalNonPSolvable p G) : IsMinimalNonPSolvable p H :=
  ⟨fun hP ↦ hG.1 (e.isPSolvable_congr.mpr hP), fun M hM ↦
    (subgroupComapEquiv e M).isPSolvable_congr.mp (hG.2 _ (comap_equiv_lt_top e hM))⟩

end Group

namespace MulEquiv

/-- `PaperLib.Group.IsMinimalNonClass` is invariant under group isomorphisms. -/
theorem isMinimalNonClass_congr {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    Group.IsMinimalNonClass ℭ G ↔ Group.IsMinimalNonClass ℭ H :=
  ⟨fun h ↦ h.of_mulEquiv hℭ e, fun h ↦ h.of_mulEquiv hℭ e.symm⟩

/-- `PaperLib.Group.IsMinimalNonNilpotent` is invariant under group isomorphisms. -/
theorem isMinimalNonNilpotent_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsMinimalNonNilpotent G ↔ Group.IsMinimalNonNilpotent H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- `PaperLib.Group.IsMinimalNonSolvable` is invariant under group isomorphisms. -/
theorem isMinimalNonSolvable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsMinimalNonSolvable G ↔ Group.IsMinimalNonSolvable H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- `PaperLib.Group.IsMinimalNonPSolvable` is invariant under group isomorphisms. -/
theorem isMinimalNonPSolvable_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsMinimalNonPSolvable p G ↔ Group.IsMinimalNonPSolvable p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end MulEquiv

end MinimalNonClasses

/-! ### 6. Concrete `[Nontrivial]` separation witnesses -/

section ConcreteWitnesses

private lemma isSolvable_of_card_two_mul_prime {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ 2) (hc : Nat.card H = 2 * p) : _root_.Group.IsSolvable H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  have hPcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hc, Nat.factorization_mul (by decide) hp.ne_zero,
      add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, hp.factorization_self,
      zero_add, pow_one]
  have hPidx : (P : Subgroup H).index = 2 := by
    have hm := (P : Subgroup H).card_mul_index
    rw [hPcard, hc] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have : (P : Subgroup H).Normal := Subgroup.normal_of_index_eq_two hPidx
  have : IsCyclic P := isCyclic_of_prime_card hPcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (H ⧸ (P : Subgroup H)) := isCyclic_of_prime_card hPidx
  exact _root_.Group.isSolvable_of_subgroup_quotient (P : Subgroup H)

private lemma isSolvable_of_card_mem {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
      Nat.card H = 5 ∨ Nat.card H = 6 ∨ Nat.card H = 10 ∨ Nat.card H = 12) :
    _root_.Group.IsSolvable H := by
  rcases hcard with h | h | h | h | h | h | h | h
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1; infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 H := IsPGroup.iff_card.mpr ⟨2, by omega⟩
    have : _root_.Group.IsNilpotent H := hP.isNilpotent; infer_instance
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · exact isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) h
  · exact isSolvable_of_card_two_mul_prime Nat.prime_five (by decide) h
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P⟩ : Nonempty (Sylow 2 H) := inferInstance
    have hPcard : Nat.card P = 4 := by
      rw [P.card_eq_multiplicity, h, show (12 : ℕ) = 2 ^ 2 * 3 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
      decide
    have hPidx : (P : Subgroup H).index = 3 := by
      have hm := (P : Subgroup H).card_mul_index; rw [hPcard, h] at hm; omega
    let φ : H →* Equiv.Perm (H ⧸ (P : Subgroup H)) := MulAction.toPermHom H (H ⧸ (P : Subgroup H))
    have hker_le : φ.ker ≤ (P : Subgroup H) := fun x hx ↦ by
      have h1 : φ x (QuotientGroup.mk (1 : H)) = QuotientGroup.mk (1 : H) := by
        rw [MonoidHom.mem_ker.mp hx]; rfl
      simpa [φ] using (QuotientGroup.eq.mp h1)
    have : _root_.Group.IsNilpotent φ.ker :=
      (P.isPGroup.of_injective (Subgroup.inclusion hker_le)
        (Subgroup.inclusion_injective hker_le)).isNilpotent
    have hcard_perm : Nat.card (Equiv.Perm (H ⧸ (P : Subgroup H))) = 6 := by
      rw [Nat.card_perm, ← Subgroup.index_eq_card, hPidx]; decide
    have : _root_.Group.IsSolvable (Equiv.Perm (H ⧸ (P : Subgroup H))) :=
      isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) hcard_perm
    have : _root_.Group.IsSolvable (H ⧸ φ.ker) :=
      mulEquiv_isSolvable (QuotientGroup.quotientKerEquivRange φ).symm
    exact _root_.Group.isSolvable_of_subgroup_quotient φ.ker

private theorem witness_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      IsSimpleSubquotient (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ∧
      solvableClass (Multiplicative (ZMod 2)) ∧
      nonAbelianSimpleSubquotientClass ⊥ (Multiplicative (ZMod 2)) ∧
      ¬ Group.IsMinimalNonNilpotent (Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
      ZMod.card]
  have : IsSimpleGroup (Multiplicative (ZMod 2)) := isSimpleGroup_of_prime_card hcard
  refine ⟨inferInstance, IsSimpleSubquotient.self _, (solvableClass_apply _).mpr inferInstance,
    fun A _ hA hNA ↦ hNA (isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative.mp
      inferInstance A hA), fun h ↦ h.1 inferInstance⟩

private lemma card_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
  rw [Nat.card_perm, Nat.card_fin] at h2
  change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at h2; omega

private theorem witness_dihedralGroup_three :
    Nontrivial (DihedralGroup 3) ∧
      Group.IsMinimalNonNilpotent (DihedralGroup 3) ∧
      solvableClass (DihedralGroup 3) ∧
      ¬ Group.IsMinimalNonSolvable (DihedralGroup 3) ∧
      ¬ IsSimpleSubquotient (alternatingGroup (Fin 5)) (DihedralGroup 3) := by
  have hcardD3 : Nat.card (DihedralGroup 3) = 6 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hSolv : _root_.Group.IsSolvable (DihedralGroup 3) :=
    isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) hcardD3
  have hNotNil : ¬ _root_.Group.IsNilpotent (DihedralGroup 3) := by
    intro hNil
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hNil
    have hmem : ∀ k, DihedralGroup.r (1 : ZMod 3) ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (DihedralGroup 3)) k := by
      intro k
      induction k with
      | zero => exact Subgroup.mem_top _
      | succ k ih =>
        have hcomm : ⁅(DihedralGroup.r (1 : ZMod 3))⁻¹, DihedralGroup.sr (0 : ZMod 3)⁆ =
            DihedralGroup.r (1 : ZMod 3) := by decide
        rw [← hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ ih) (Subgroup.mem_top _)
    have hbot := hmem n; rw [hn, Subgroup.mem_bot] at hbot
    exact absurd hbot (by decide)
  have hMinNil : Group.IsMinimalNonNilpotent (DihedralGroup 3) := by
    refine ⟨hNotNil, fun H hH ↦ ?_⟩
    have hdvd : Nat.card H ∣ 6 := hcardD3 ▸ Subgroup.card_subgroup_dvd_card H
    have hlt : Nat.card H < 6 := by
      have := Subgroup.card_lt_of_lt hH
      rwa [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardD3] at this
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
      have : Nat.card H ≤ 5 := by omega
      interval_cases h : Nat.card H <;> simp_all
    rcases hcases with h1 | h2 | h3
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1; infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic H := isCyclic_of_prime_card h2; infer_instance
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsCyclic H := isCyclic_of_prime_card h3; infer_instance
  refine ⟨⟨1, DihedralGroup.sr 0, by decide⟩, hMinNil, hSolv, fun h ↦ h.1 hSolv, fun hSub ↦ ?_⟩
  have hdvd := hSub.card_dvd_card
  rw [card_alternatingGroup_fin_five, hcardD3] at hdvd; exact absurd hdvd (by decide)

private theorem witness_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      Group.IsMinimalNonSolvable (alternatingGroup (Fin 5)) ∧
      ¬ solvableClass (alternatingGroup (Fin 5)) ∧
      ¬ pSolvableClass 2 (alternatingGroup (Fin 5)) ∧
      ¬ nonAbelianSimpleSubquotientClass ⊥ (alternatingGroup (Fin 5)) ∧
      nonAbelianSimpleSubquotients ⊤ (alternatingGroup (Fin 5)) ∧
      formationResidual solvableClass (alternatingGroup (Fin 5)) = ⊤ := by
  let A5 := alternatingGroup (Fin 5)
  have hSimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hcardA5 : Nat.card A5 = 60 := card_alternatingGroup_fin_five
  have hNotComm : ¬ IsMulCommutative A5 := by
    intro hC
    let σ : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let τ : A5 := ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    exact absurd (congrArg Subtype.val (mul_comm' σ τ)) (by decide)
  have hNotSolv : ¬ _root_.Group.IsSolvable A5 :=
    fun h ↦ hNotComm (isSimpleGroup_isSolvable_iff_isMulCommutative.mp h)
  have hMinSolv : Group.IsMinimalNonSolvable A5 := by
    refine ⟨hNotSolv, fun H hH ↦ ?_⟩
    have hidx_gt : 1 < H.index := Subgroup.one_lt_index_of_ne_top hH.ne
    have hidx_ge5 : 5 ≤ H.index := by
      by_contra hlt5
      let φ : A5 →* Equiv.Perm (A5 ⧸ H) := MulAction.toPermHom A5 (A5 ⧸ H)
      have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hH.ne <| eq_top_iff.mpr fun x _ ↦ by
        have h1 : φ x (QuotientGroup.mk (1 : A5)) = QuotientGroup.mk (1 : A5) := by
          rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top x)]; rfl
        simpa [φ] using (QuotientGroup.eq.mp h1)
      have hker_bot : φ.ker = ⊥ :=
        (hSimple.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
      have hle_perm : Nat.card A5 ≤ Nat.card (Equiv.Perm (A5 ⧸ H)) :=
        Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hker_bot)
      rw [hcardA5, Nat.card_perm, ← Subgroup.index_eq_card] at hle_perm
      have hidx_le4 : H.index ≤ 4 := by omega
      interval_cases H.index <;> exact absurd hle_perm (by decide)
    have hm := H.card_mul_index; rw [hcardA5] at hm
    have hHle12 : Nat.card H ≤ 12 := by nlinarith
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hHdvd : Nat.card H ∣ 60 := ⟨H.index, hm.symm⟩
    refine isSolvable_of_card_mem ?_
    interval_cases hc : Nat.card H <;> simp_all
  have hRes : formationResidual solvableClass A5 = ⊤ := by
    rw [eq_top_iff, le_formationResidual_iff]
    intro N _ hQ
    rcases hSimple.eq_bot_or_eq_top_of_normal N with rfl | rfl
    · exfalso; exact hNotSolv (@mulEquiv_isSolvable _ _ _ _ hQ QuotientGroup.quotientBot)
    · exact le_rfl
  refine ⟨inferInstance, hMinSolv, hNotSolv,
    _root_.Group.not_isPSolvable_two_alternatingGroup_fin_five,
    fun h ↦ h A5 (IsSimpleSubquotient.self A5) hNotComm,
    ⟨hSimple, hNotComm, A5, inferInstance, trivial, IsSimpleSubquotient.self A5⟩, hRes⟩

private theorem witness_formationFunction :
    ∃ f : FormationFunction.{0},
      f ⟨2, Nat.prime_two⟩ = none ∧
      f ⟨3, Nat.prime_three⟩ = some ⊤ ∧
      ¬ Formation.ofOption (f ⟨2, Nat.prime_two⟩) (Multiplicative (ZMod 2)) ∧
      Formation.ofOption (f ⟨3, Nat.prime_three⟩) (Multiplicative (ZMod 2)) := by
  refine ⟨fun p ↦ if p.val = 2 then none else some ⊤, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma rat_sq_ne_two (t : ℚ) : t ^ 2 ≠ 2 := by
  intro ht
  have hq : (t.num : ℚ) ^ 2 = 2 * (t.den : ℚ) ^ 2 := by
    have hden : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    have hrat : (t.num : ℚ) / t.den = t := Rat.num_div_den t
    calc (t.num : ℚ) ^ 2 = ((t.num : ℚ) / t.den * t.den) ^ 2 := by rw [div_mul_cancel₀ _ hden]
      _ = (t * t.den) ^ 2 := by rw [hrat]
      _ = t ^ 2 * (t.den : ℚ) ^ 2 := by ring
      _ = 2 * (t.den : ℚ) ^ 2 := by rw [ht]
  have hz : t.num ^ 2 = 2 * (t.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : t.num.natAbs ^ 2 = 2 * t.den ^ 2 := by
    zify
    simpa [sq_abs] using hz
  have h2num : 2 ∣ t.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨t.den ^ 2, hn⟩
  rcases h2num with ⟨k, hk⟩
  have hn' : 2 * k ^ 2 = t.den ^ 2 := by
    rw [hk, mul_pow] at hn
    linarith
  have h2den : 2 ∣ t.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hn'.symm⟩
  exact Nat.Prime.not_dvd_one Nat.prime_two (t.reduced ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) h2den)

private lemma psl2Rat_pow_four_eq_one_imp {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ}
    (hg4 : g ^ 4 = 1) : g ^ 2 = 1 := by
  rcases QuotientGroup.mk_surjective g with ⟨A, rfl⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hg4 ⊢
  let e12 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 1; 0, 1], by norm_num⟩
  let e21 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 0; 1, 1], by norm_num⟩
  have h12 : (A ^ 4).val * e12.val = e12.val * (A ^ 4).val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hg4 e12).symm
  have h21 : (A ^ 4).val * e21.val = e21.val * (A ^ 4).val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hg4 e21).symm
  have hz10 : (A ^ 4).val 1 0 = 0 := by
    have h := congrFun (congrFun h12 1) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_pow] at h
    norm_num [e12] at h
    rw [Matrix.SpecialLinearGroup.coe_pow]
    exact h
  have hz00_11 : (A ^ 4).val 0 0 = (A ^ 4).val 1 1 := by
    have h := congrFun (congrFun h12 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_pow] at h
    norm_num [e12] at h
    rw [Matrix.SpecialLinearGroup.coe_pow]
    linarith
  have hz01 : (A ^ 4).val 0 1 = 0 := by
    have h := congrFun (congrFun h21 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_pow] at h
    norm_num [e21] at h
    rw [Matrix.SpecialLinearGroup.coe_pow]
    exact h
  set a := A.val 0 0
  set b := A.val 0 1
  set c := A.val 1 0
  set d := A.val 1 1
  have hdet : a * d - b * c = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    exact h
  let t := a + d
  have hA2_eq : A.val ^ 2 = t • A.val - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        first
        | (norm_num; exact show a * a + b * c = (a + d) * a - 1 by linear_combination -hdet)
        | (norm_num; exact show a * b + b * d = (a + d) * b by ring)
        | (norm_num; exact show c * a + d * c = (a + d) * c by ring)
        | (norm_num; exact show c * b + d * d = (a + d) * d - 1 by linear_combination -hdet)
  have hpow4 : (A ^ 4).val = A.val ^ 4 := Matrix.SpecialLinearGroup.coe_pow A 4
  have hA4_eq : (A ^ 4).val = (t * (t ^ 2 - 2)) • A.val - (t ^ 2 - 1) • 1 := by
    rw [hpow4, show (4 : ℕ) = 2 + 2 by rfl, pow_add, hA2_eq]
    calc (t • A.val - 1) * (t • A.val - 1)
        = (t ^ 2) • A.val ^ 2 - (2 * t) • A.val + 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, sq]
          fin_cases i <;> fin_cases j <;> norm_num <;> ring
      _ = (t ^ 2) • (t • A.val - 1) - (2 * t) • A.val + 1 := by rw [hA2_eq]
      _ = (t * (t ^ 2 - 2)) • A.val - (t ^ 2 - 1) • 1 := by
          ext i j; simp [smul_eq_mul]; ring
  have h01_eq : (A ^ 4).val 0 1 = t * (t ^ 2 - 2) * b := by
    rw [hA4_eq]
    simp [b]
  have h10_eq : (A ^ 4).val 1 0 = t * (t ^ 2 - 2) * c := by
    rw [hA4_eq]
    simp [c]
  have h00_11_eq : (A ^ 4).val 0 0 - (A ^ 4).val 1 1 = t * (t ^ 2 - 2) * (a - d) := by
    rw [hA4_eq]
    simp [a, d]
    ring
  by_cases ht : t = 0
  · have hA2 : (A ^ 2).val = -1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, hA2_eq, ht, zero_smul, zero_sub]
    rw [Subgroup.mem_center_iff]
    intro B
    ext i j
    simp [Matrix.SpecialLinearGroup.coe_mul, hA2]
  · have hc_ne : t * (t ^ 2 - 2) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr (rat_sq_ne_two t))
    have hb0 : b = 0 := (mul_eq_zero.mp (h01_eq ▸ hz01)).resolve_left hc_ne
    have hc0 : c = 0 := (mul_eq_zero.mp (h10_eq ▸ hz10)).resolve_left hc_ne
    have had : a = d :=
      sub_eq_zero.mp ((mul_eq_zero.mp (h00_11_eq ▸ (sub_eq_zero.mpr hz00_11))).resolve_left hc_ne)
    have hA_scalar : A.val = a • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, Matrix.one_apply]
      · rfl
      · exact hb0
      · exact hc0
      · exact had.symm
    have hA_center : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℚ) := by
      rw [Subgroup.mem_center_iff]
      intro B
      ext i j
      simp [Matrix.SpecialLinearGroup.coe_mul, hA_scalar]
    exact pow_mem hA_center 2

private lemma psl3Rat_exists_order_four :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 3) ℚ, g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
  let B : Matrix.SpecialLinearGroup (Fin 3) ℚ :=
    ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  let e13 : Matrix.SpecialLinearGroup (Fin 3) ℚ :=
    ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  refine ⟨QuotientGroup.mk B, ?_, ?_⟩
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have hB4 : B ^ 4 = 1 := by
      apply Subtype.ext
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      fin_cases i <;> fin_cases j <;>
        · simp only [B, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]
          norm_num [Matrix.one_apply]
    rw [hB4]
    exact Subgroup.one_mem _
  · intro h
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    have hcomm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℚ ↦ M.val 0 2)
      (Subgroup.mem_center_iff.mp h e13)
    simp only [Matrix.SpecialLinearGroup.coe_mul, sq,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue] at hcomm
    norm_num [B, e13] at hcomm

private lemma psl2Rat_infinite :
    Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) := by
  let u : ℚ → Matrix.SpecialLinearGroup (Fin 2) ℚ :=
    fun q ↦ ⟨!![1, q; 0, 1], by rw [Matrix.det_fin_two]; norm_num⟩
  let d : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
    ⟨!![2, 0; 0, 2⁻¹], by rw [Matrix.det_fin_two]; norm_num⟩
  refine Infinite.of_injective (fun k : ℕ ↦ QuotientGroup.mk (u k)) fun a b hab ↦ ?_
  rw [QuotientGroup.eq] at hab
  have hinv_mul : (u a)⁻¹ * u b = u ((b : ℚ) - a) := by
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        norm_num [u]
  rw [hinv_mul] at hab
  have hcomm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ ↦ M.val 0 1)
    (Subgroup.mem_center_iff.mp hab d)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue] at hcomm
  norm_num [u, d] at hcomm
  exact_mod_cast show (a : ℚ) = b by linarith

private lemma psl3Rat_infinite :
    Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 3) ℚ) := by
  let u : ℚ → Matrix.SpecialLinearGroup (Fin 3) ℚ :=
    fun q ↦ ⟨!![1, 0, q; 0, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  let d : Matrix.SpecialLinearGroup (Fin 3) ℚ :=
    ⟨!![2, 0, 0; 0, 1, 0; 0, 0, 2⁻¹], by rw [Matrix.det_fin_three]; norm_num⟩
  refine Infinite.of_injective (fun k : ℕ ↦ QuotientGroup.mk (u k)) fun a b hab ↦ ?_
  rw [QuotientGroup.eq] at hab
  have hinv_mul : (u a)⁻¹ * u b = u ((b : ℚ) - a) := by
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        norm_num [u]
  rw [hinv_mul] at hab
  have hcomm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℚ ↦ M.val 0 2)
    (Subgroup.mem_center_iff.mp hab d)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.isValue] at hcomm
  norm_num [u, d] at hcomm
  exact_mod_cast show (a : ℚ) = b by linarith

private lemma psl2Rat_not_mulEquiv_psl3Rat :
    IsEmpty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin 3) ℚ) := ⟨fun ψ ↦ by
  obtain ⟨g, hg4, hg2⟩ := psl3Rat_exists_order_four
  have h4 : (ψ.symm g) ^ 4 = 1 := by rw [← map_pow, hg4, map_one]
  have h2 : (ψ.symm g) ^ 2 = 1 := psl2Rat_pow_four_eq_one_imp h4
  exact hg2 (ψ.symm.injective (by rw [map_pow, h2, map_one]))⟩

private theorem witness_simpleGroupFormationFunction :
    ∃ (f : SimpleGroupFormationFunction.{0}) (A : Type)
      (inst₁ inst₂ : Group A) (_ : @IsSimpleGroup A inst₁) (_ : @IsSimpleGroup A inst₂),
      IsEmpty (@MulEquiv A A inst₁.toMul inst₂.toMul) ∧
      @SimpleGroupFormationFunction.toFun f A inst₁ _ ≠
        @SimpleGroupFormationFunction.toFun f A inst₂ _ := by
  let G₁ := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ
  let G₂ := Matrix.ProjectiveSpecialLinearGroup (Fin 3) ℚ
  have : Infinite G₁ := psl2Rat_infinite
  have : Infinite G₂ := psl3Rat_infinite
  have : Countable (Matrix.SpecialLinearGroup (Fin 2) ℚ) :=
    Function.Injective.countable
      (f := fun (M : Matrix.SpecialLinearGroup (Fin 2) ℚ) (i j : Fin 2) ↦ M.val i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  have : Countable (Matrix.SpecialLinearGroup (Fin 3) ℚ) :=
    Function.Injective.countable
      (f := fun (M : Matrix.SpecialLinearGroup (Fin 3) ℚ) (i j : Fin 3) ↦ M.val i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  have : Countable G₁ := QuotientGroup.mk_surjective.countable
  have : Countable G₂ := QuotientGroup.mk_surjective.countable
  have hS₁ : IsSimpleGroup G₁ :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one (a := (2 : ℚ))
      (by norm_num) (by norm_num)
  have hS₂ : IsSimpleGroup G₂ :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one (a := (2 : ℚ))
      (by norm_num) (by norm_num)
  have hcard : Cardinal.mk G₁ = Cardinal.mk G₂ :=
    (Cardinal.mk_eq_aleph0 G₁).trans (Cardinal.mk_eq_aleph0 G₂).symm
  obtain ⟨e⟩ : Nonempty (G₁ ≃ G₂) := Cardinal.eq.mp hcard
  let inst₁ : Group G₁ := inferInstance
  let inst₂ : Group G₁ := e.group
  let iso₂ : @MulEquiv G₁ G₂ inst₂.toMul _ :=
    { toEquiv := e, map_mul' := fun x y ↦ Equiv.apply_symm_apply e _ }
  have hSimp₁ : @IsSimpleGroup G₁ inst₁ := hS₁
  have hSimp₂ : @IsSimpleGroup G₁ inst₂ := @MulEquiv.isSimpleGroup G₁ inst₂ G₂ _ _ iso₂
  let P : ∀ (X : Type) [Group X], Prop := fun X _ ↦ ∃ g : X, g ^ 4 = 1 ∧ g ^ 2 ≠ 1
  classical
  let f : SimpleGroupFormationFunction.{0} :=
    SimpleGroupFormationFunction.mk
      (fun X _ _ ↦ if P X then some ⊤ else none)
      (by
        intro X Y _ _ _ _ φ
        have hiff : P X ↔ P Y :=
          ⟨fun ⟨g, hg4, hg2⟩ ↦ ⟨φ g, by rw [← map_pow, hg4, map_one],
              fun h ↦ hg2 (φ.injective (by rw [map_pow, h, map_one]))⟩,
            fun ⟨g, hg4, hg2⟩ ↦ ⟨φ.symm g, by rw [← map_pow, hg4, map_one],
              fun h ↦ hg2 (φ.symm.injective (by rw [map_pow, h, map_one]))⟩⟩
        simp only [hiff])
  have hnot : ¬ @P G₁ inst₁ :=
    fun ⟨g, hg4, hg2⟩ ↦ hg2 (@psl2Rat_pow_four_eq_one_imp g hg4)
  obtain ⟨g, hg4, hg2⟩ := psl3Rat_exists_order_four
  have hyes : @P G₁ inst₂ :=
    ⟨iso₂.symm g, by rw [← map_pow, hg4, map_one],
      fun h ↦ hg2 (iso₂.symm.injective (by rw [map_pow, h, map_one]))⟩
  refine ⟨f, G₁, inst₁, inst₂, hSimp₁, hSimp₂,
    ⟨fun φ ↦ psl2Rat_not_mulEquiv_psl3Rat.false
      (@MulEquiv.trans _ _ _ inst₁.toMul inst₂.toMul _ φ iso₂)⟩, ?_⟩
  intro heq
  change (if @P G₁ inst₁ then some ⊤ else none) =
      (if @P G₁ inst₂ then some ⊤ else none) at heq
  simp only [hnot, hyes, ↓reduceIte] at heq
  cases heq

end ConcreteWitnesses

end PaperLib
