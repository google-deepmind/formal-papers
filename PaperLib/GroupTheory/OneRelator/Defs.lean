module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PresentedGroup

/-!
# One-Relator Groups, Normal Generator Rank, and Finite One-Relator Groups

This module under standard Lean axioms introduces the core definitions and structural foundations
for one-relator groups and minimal normal generator counts:

1. **One-relator presentations and one-relator groups**: the predicate
   `PresentedGroup.IsOneRelatorPresentation` for singleton relator sets and the mixin class
   `Group.IsOneRelatorGroup` characterizing groups isomorphic to a presented group
   $\langle \alpha \mid r \rangle$ on a single relator, together with universe-polymorphic
   isomorphism invariance (`Group.IsOneRelatorGroup.of_mulEquiv`, `Group.isOneRelatorGroup_congr`),
   small-alphabet transport (`Group.IsOneRelatorGroup.of_mulEquiv_presentedGroup_small`), and free
   group membership (`Group.isOneRelatorGroup_freeGroup`).
2. **Minimal normal generator rank**: `Subgroup.HasNormalGenRankLE` and the extended-natural-valued
   normal generator rank `Subgroup.normalGenRank : Subgroup G → ℕ∞`, which equals $\infty$ (`⊤`)
   precisely when a normal subgroup is not finitely normally generated, avoiding finite-valued
   defaults. We prove its exact characterization, equivalence with one-relator quotients at rank
   $\le 1$, and the lower bound $2 \le d_F(N)$ whenever $F / N$ fails to be a one-relator group
   (with exact equality $d_F(N) = 2$ when $N = \langle\!\langle r_1, r_2 \rangle\!\rangle$).
3. **Finite one-relator groups are cyclic**: a complete proof under standard Lean axioms of
   `Group.isCyclic_of_isOneRelatorGroup_of_finite`, combining free-factor projections off the finite
   relator support with Baumslag's positive-deficiency theorem
   (`PresentedGroup.infinite_of_pos_deficiency`).

## Main declarations

* `PresentedGroup.IsOneRelatorPresentation`, `PresentedGroup.isOneRelatorPresentation_def`,
  `PresentedGroup.isOneRelatorPresentation_iff`,
  `PresentedGroup.isOneRelatorPresentation_singleton`,
  `PresentedGroup.not_isOneRelatorPresentation_empty`,
  `PresentedGroup.isOneRelatorPresentation_image_freeGroupCongr_iff`.
* `Group.IsOneRelatorGroup`, `Group.isOneRelatorGroup_iff`,
  `Group.IsOneRelatorGroup.of_mulEquiv_presentedGroup_small`,
  `Group.IsOneRelatorGroup.of_mulEquiv`, `Group.isOneRelatorGroup_congr`,
  `Group.isOneRelatorGroup_presentedGroup_singleton`,
  `Group.IsOneRelatorGroup.of_isOneRelatorPresentation`,
  `Group.isOneRelatorGroup_freeGroup`,
  `Group.IsOneRelatorGroup.of_mulEquiv_quotient_normalClosure_singleton`.
* `Subgroup.HasNormalGenRankLE`, `Subgroup.hasNormalGenRankLE_def`,
  `Subgroup.hasNormalGenRankLE_iff`, `Subgroup.HasNormalGenRankLE.mono`,
  `Subgroup.hasNormalGenRankLE_bot`, `Subgroup.hasNormalGenRankLE_zero_iff`,
  `Subgroup.normalGenRank`, `Subgroup.normalGenRank_def`,
  `Subgroup.normalGenRank_le_coe_iff`, `Subgroup.normalGenRank_eq_coe_iff`,
  `Subgroup.normalGenRank_bot`, `Subgroup.normalGenRank_eq_zero_iff`,
  `Subgroup.normalGenRank_normalClosure_le`,
  `Subgroup.normalGenRank_normalClosure_singleton_le_one`,
  `Subgroup.normalGenRank_le_one_iff_exists_normalClosure_singleton`,
  `Subgroup.normalGenRank_ne_top_iff`, `Subgroup.normalGenRank_map_mulEquiv`.
* `FreeGroup.isOneRelatorGroup_quotient_of_normalGenRank_le_one`,
  `FreeGroup.two_le_normalGenRank_of_not_isOneRelatorGroup`,
  `FreeGroup.not_hasNormalGenRankLE_one_of_not_isOneRelatorGroup`,
  `FreeGroup.normalGenRank_eq_two_of_eq_normalClosure_pair`.
* `Group.isCyclic_of_isOneRelatorGroup_of_finite`,
  `Group.not_isOneRelatorGroup_of_finite_of_not_isCyclic`.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. One-relator presentations -/

namespace PresentedGroup

/-- A relator set `R : Set (FreeGroup α)` is a **one-relator presentation** if it consists of a
single relator `r : FreeGroup α`, i.e., `R = {r}`. -/
def IsOneRelatorPresentation {α : Type u} (R : Set (FreeGroup α)) : Prop :=
  ∃ r : FreeGroup α, R = {r}

/-- Unfolding lemma for `PresentedGroup.IsOneRelatorPresentation`. -/
theorem isOneRelatorPresentation_def {α : Type u} (R : Set (FreeGroup α)) :
    IsOneRelatorPresentation R ↔ ∃ r : FreeGroup α, R = {r} := Iff.rfl

/-- Characterization of `PresentedGroup.IsOneRelatorPresentation` as a singleton relator set. -/
theorem isOneRelatorPresentation_iff {α : Type u} {R : Set (FreeGroup α)} :
    IsOneRelatorPresentation R ↔ ∃ r : FreeGroup α, R = {r} := Iff.rfl

/-- Every singleton relator set `{r}` is a one-relator presentation. -/
@[simp]
theorem isOneRelatorPresentation_singleton {α : Type u} (r : FreeGroup α) :
    IsOneRelatorPresentation ({r} : Set (FreeGroup α)) :=
  ⟨r, rfl⟩

/-- The empty relator set is not a singleton, hence not a one-relator presentation. -/
@[simp]
theorem not_isOneRelatorPresentation_empty {α : Type u} :
    ¬ IsOneRelatorPresentation (∅ : Set (FreeGroup α)) := by
  rintro ⟨r, hr⟩
  exact (Set.singleton_nonempty r).ne_empty hr.symm

/-- Reindexing generators along an equivalence `e : α ≃ β` preserves one-relator presentations. -/
theorem isOneRelatorPresentation_image_freeGroupCongr_iff {α : Type u} {β : Type v}
    (e : α ≃ β) {R : Set (FreeGroup α)} :
    IsOneRelatorPresentation (FreeGroup.freeGroupCongr e '' R) ↔ IsOneRelatorPresentation R := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(FreeGroup.freeGroupCongr e).symm s, ?_⟩
    ext w
    have hmem : FreeGroup.freeGroupCongr e w ∈ FreeGroup.freeGroupCongr e '' R ↔ w ∈ R :=
      (FreeGroup.freeGroupCongr e).injective.mem_set_image
    rw [← hmem, hs, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact (FreeGroup.freeGroupCongr e).toEquiv.eq_symm_apply.symm
  · rintro ⟨r, rfl⟩
    exact ⟨FreeGroup.freeGroupCongr e r, Set.image_singleton⟩

end PresentedGroup

/-! ### 2. Relator support and one-relator groups -/

private lemma freeGroup_lift_eq_one_of_forall_toWord {α : Type*} [DecidableEq α]
    {G : Type*} [Group G] (f : α → G) (r : FreeGroup α) (h : ∀ p ∈ r.toWord, f p.1 = 1) :
    FreeGroup.lift f r = 1 := by
  rw [← FreeGroup.mk_toWord (x := r)]
  have haux : ∀ L : List (α × Bool), (∀ p ∈ L, f p.1 = 1) →
      FreeGroup.lift f (FreeGroup.mk L) = 1 := by
    intro L
    induction L with
    | nil =>
      intro _
      change FreeGroup.lift f 1 = 1
      exact map_one _
    | cons p t ih =>
      intro hL
      have hp : f p.1 = 1 := hL p List.mem_cons_self
      have ht : FreeGroup.lift f (FreeGroup.mk t) = 1 :=
        ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
      have hcons : FreeGroup.mk (p :: t) =
          (cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
        cases p with
        | mk a b =>
          cases b <;> rfl
      rw [hcons, map_mul, ht, mul_one]
      cases p.2 <;> simp [hp]
  exact haux r.toWord h

private lemma exists_hom_int_of_notMem_relator_support {α : Type*} [DecidableEq α]
    (r : FreeGroup α) {a : α} (ha : a ∉ r.toWord.map Prod.fst) :
    ∃ φ : PresentedGroup ({r} : Set (FreeGroup α)) →* Multiplicative ℤ,
      φ (PresentedGroup.of a) = Multiplicative.ofAdd 1 ∧
      ∀ b : α, b ≠ a → φ (PresentedGroup.of b) = 1 := by
  let f : α → Multiplicative ℤ := fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1
  have hf : ∀ w ∈ ({r} : Set (FreeGroup α)), FreeGroup.lift f w = 1 := by
    rintro w rfl
    refine freeGroup_lift_eq_one_of_forall_toWord f w fun p hp ↦ ?_
    have hne : p.1 ≠ a := fun hpa ↦ ha (List.mem_map.mpr ⟨p, hp, hpa⟩)
    simp [f, hne]
  refine ⟨PresentedGroup.toGroup hf, ?_, fun b hb ↦ ?_⟩
  · rw [PresentedGroup.toGroup.of]
    simp [f]
  · rw [PresentedGroup.toGroup.of]
    simp [f, hb]

private lemma small_alphabet_of_mulEquiv_presentedGroup_singleton {G : Type u} [Group G]
    {α : Type v} {r : FreeGroup α} (e : G ≃* PresentedGroup ({r} : Set (FreeGroup α))) :
    Small.{u} α := by
  classical
  let supp : Finset α := (r.toWord.map Prod.fst).toFinset
  have hinj : Function.Injective
      (fun x : {a : α // a ∉ supp} ↦ e.symm (PresentedGroup.of (rels := {r}) x.val)) := by
    intro x y hxy
    have hof : (PresentedGroup.of (rels := {r}) x.val : PresentedGroup ({r} : Set (FreeGroup α))) =
        PresentedGroup.of y.val := e.symm.injective hxy
    have hx : x.val ∉ r.toWord.map Prod.fst := by
      simpa [supp] using x.property
    obtain ⟨φ, hφx, hφne⟩ := exists_hom_int_of_notMem_relator_support r hx
    by_contra hne
    have hval : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have h1 : φ (PresentedGroup.of x.val) = φ (PresentedGroup.of y.val) := congrArg φ hof
    rw [hφx, hφne y.val hval.symm] at h1
    exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1
  have hsmall_compl : Small.{u} {a : α // a ∉ supp} := small_of_injective hinj
  have hsmall_supp : Small.{u} {a : α // a ∈ supp} := inferInstance
  let splitEquiv : α ≃ {a : α // a ∈ supp} ⊕ {a : α // a ∉ supp} :=
    (Equiv.sumCompl (· ∈ supp)).symm
  exact small_of_injective splitEquiv.injective

namespace Group

/-- A group `G` is a **one-relator group** if it is isomorphic to `PresentedGroup {r}` for some
generator alphabet `α` (in the same universe as `G`) and single relator `r : FreeGroup α`. -/
class IsOneRelatorGroup (G : Type u) [Group G] : Prop where
  /-- Existence of a one-relator presentation `G ≃* ⟨α | r⟩`. -/
  exists_equiv_presentedGroup :
    ∃ (α : Type u) (r : FreeGroup α),
      Nonempty (G ≃* PresentedGroup ({r} : Set (FreeGroup α)))

/-- Unfolding characterization of `Group.IsOneRelatorGroup`. -/
theorem isOneRelatorGroup_iff {G : Type u} [Group G] :
    IsOneRelatorGroup G ↔
      ∃ (α : Type u) (r : FreeGroup α),
        Nonempty (G ≃* PresentedGroup ({r} : Set (FreeGroup α))) :=
  ⟨fun h ↦ h.exists_equiv_presentedGroup, fun h ↦ ⟨h⟩⟩

/-- A group isomorphic to a one-relator presented group over a `Small.{u}` generator alphabet is a
one-relator group. -/
theorem IsOneRelatorGroup.of_mulEquiv_presentedGroup_small {G : Type u} [Group G]
    {α : Type v} [Small.{u} α] {r : FreeGroup α}
    (e : G ≃* PresentedGroup ({r} : Set (FreeGroup α))) :
    IsOneRelatorGroup G := by
  let eα : α ≃ Shrink.{u} α := equivShrink α
  let r' : FreeGroup (Shrink.{u} α) := FreeGroup.freeGroupCongr eα r
  have hnorm : Subgroup.normalClosure (FreeGroup.freeGroupCongr eα '' ({r} : Set (FreeGroup α))) =
      Subgroup.normalClosure ({r'} : Set (FreeGroup (Shrink.{u} α))) := by
    rw [Set.image_singleton]
  let e₁ : PresentedGroup ({r} : Set (FreeGroup α)) ≃*
      PresentedGroup ({r'} : Set (FreeGroup (Shrink.{u} α))) :=
    (PresentedGroup.equivPresentedGroup ({r} : Set (FreeGroup α)) eα).trans
      (PresentedGroup.equivOfNormalClosureEq hnorm)
  exact ⟨⟨Shrink.{u} α, r', ⟨e.trans e₁⟩⟩⟩

/-- Being a one-relator group is invariant under group isomorphisms (across arbitrary universes). -/
theorem IsOneRelatorGroup.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [IsOneRelatorGroup G] (e : G ≃* H) : IsOneRelatorGroup H := by
  obtain ⟨α, r, ⟨eG⟩⟩ := IsOneRelatorGroup.exists_equiv_presentedGroup (G := G)
  have eH : H ≃* PresentedGroup ({r} : Set (FreeGroup α)) := e.symm.trans eG
  have : Small.{v} α := small_alphabet_of_mulEquiv_presentedGroup_singleton eH
  exact IsOneRelatorGroup.of_mulEquiv_presentedGroup_small eH

/-- Universe-polymorphic isomorphism invariance of `Group.IsOneRelatorGroup`. -/
theorem isOneRelatorGroup_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsOneRelatorGroup G ↔ IsOneRelatorGroup H :=
  ⟨fun _ ↦ IsOneRelatorGroup.of_mulEquiv e, fun _ ↦ IsOneRelatorGroup.of_mulEquiv e.symm⟩

/-- Every presented group on a singleton relator set `{r}` is a one-relator group. -/
theorem isOneRelatorGroup_presentedGroup_singleton {α : Type u} (r : FreeGroup α) :
    IsOneRelatorGroup (PresentedGroup ({r} : Set (FreeGroup α))) :=
  ⟨⟨α, r, ⟨MulEquiv.refl _⟩⟩⟩

/-- Every presented group whose relator set satisfies `PresentedGroup.IsOneRelatorPresentation` is
a one-relator group. -/
theorem IsOneRelatorGroup.of_isOneRelatorPresentation {α : Type u} {R : Set (FreeGroup α)}
    (hR : PresentedGroup.IsOneRelatorPresentation R) :
    IsOneRelatorGroup (PresentedGroup R) := by
  obtain ⟨r, rfl⟩ := hR
  exact isOneRelatorGroup_presentedGroup_singleton r

/-- Every free group `FreeGroup α` is a one-relator group (presented by the trivial relator `1`). -/
theorem isOneRelatorGroup_freeGroup (α : Type u) :
    IsOneRelatorGroup (FreeGroup α) := by
  have hnorm : Subgroup.normalClosure (∅ : Set (FreeGroup α)) =
      Subgroup.normalClosure ({(1 : FreeGroup α)} : Set (FreeGroup α)) := by
    apply le_antisymm
    · exact Subgroup.normalClosure_mono (Set.empty_subset _)
    · exact Subgroup.normalClosure_le_normal fun x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact one_mem _
  let e : FreeGroup α ≃* PresentedGroup ({(1 : FreeGroup α)} : Set (FreeGroup α)) :=
    (PresentedGroup.emptyEquivFreeGroup (α := α)).symm.trans
      (PresentedGroup.equivOfNormalClosureEq hnorm)
  exact ⟨⟨α, 1, ⟨e⟩⟩⟩

/-- A group isomorphic to a quotient of a free group on a `Small.{u}` alphabet by the normal
closure of a single element is a one-relator group. -/
theorem IsOneRelatorGroup.of_mulEquiv_quotient_normalClosure_singleton {G : Type u} [Group G]
    {α : Type v} [Small.{u} α] {r : FreeGroup α}
    (e : G ≃* FreeGroup α ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup α))) :
    IsOneRelatorGroup G :=
  IsOneRelatorGroup.of_mulEquiv_presentedGroup_small (r := r) e

end Group

/-! ### 3. Minimal normal generator rank -/

namespace Subgroup

/-- A subgroup `N : Subgroup G` has **normal generator rank at most `n`** if `N` is the normal
closure in `G` of a finite subset of cardinality at most `n`. -/
def HasNormalGenRankLE {G : Type*} [Group G] (N : Subgroup G) (n : ℕ) : Prop :=
  ∃ s : Finset G, s.card ≤ n ∧ Subgroup.normalClosure (s : Set G) = N

/-- Unfolding lemma for `Subgroup.HasNormalGenRankLE`. -/
theorem hasNormalGenRankLE_def {G : Type*} [Group G] (N : Subgroup G) (n : ℕ) :
    N.HasNormalGenRankLE n ↔
      ∃ s : Finset G, s.card ≤ n ∧ Subgroup.normalClosure (s : Set G) = N := Iff.rfl

/-- Characterization of `Subgroup.HasNormalGenRankLE`. -/
theorem hasNormalGenRankLE_iff {G : Type*} [Group G] {N : Subgroup G} {n : ℕ} :
    N.HasNormalGenRankLE n ↔
      ∃ s : Finset G, s.card ≤ n ∧ Subgroup.normalClosure (s : Set G) = N := Iff.rfl

/-- Monotonicity of `Subgroup.HasNormalGenRankLE` in the upper bound `n`. -/
theorem HasNormalGenRankLE.mono {G : Type*} [Group G] {N : Subgroup G} {m n : ℕ}
    (h : N.HasNormalGenRankLE m) (hmn : m ≤ n) : N.HasNormalGenRankLE n := by
  obtain ⟨s, hs, hcl⟩ := h
  exact ⟨s, hs.trans hmn, hcl⟩

/-- The trivial subgroup `⊥` has normal generator rank at most `n` for every `n : ℕ`. -/
@[simp]
theorem hasNormalGenRankLE_bot {G : Type*} [Group G] (n : ℕ) :
    (⊥ : Subgroup G).HasNormalGenRankLE n := by
  refine ⟨∅, Nat.zero_le n, ?_⟩
  simp

/-- A subgroup has normal generator rank at most `0` if and only if it is trivial. -/
theorem hasNormalGenRankLE_zero_iff {G : Type*} [Group G] {N : Subgroup G} :
    N.HasNormalGenRankLE 0 ↔ N = ⊥ := by
  constructor
  · rintro ⟨s, hcard, hcl⟩
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [← hcl, hs]
    simp
  · rintro rfl
    exact hasNormalGenRankLE_bot 0

/-- The **minimal normal generator rank** $d_G(N) \in \mathbb{N} \cup \{\infty\}$ of a subgroup
`N : Subgroup G`: the infimum of the cardinalities of finite subsets of `G` whose normal closure
in `G` equals `N` (equal to `⊤` when `N` is not finitely normally generated). -/
noncomputable def normalGenRank {G : Type*} [Group G] (N : Subgroup G) : ℕ∞ :=
  ⨅ (s : Finset G) (_ : Subgroup.normalClosure (s : Set G) = N), (s.card : ℕ∞)

/-- Unfolding lemma for `Subgroup.normalGenRank`. -/
theorem normalGenRank_def {G : Type*} [Group G] (N : Subgroup G) :
    N.normalGenRank =
      ⨅ (s : Finset G) (_ : Subgroup.normalClosure (s : Set G) = N), (s.card : ℕ∞) := by
  rw [normalGenRank]

/-- `N.normalGenRank ≤ n` holds if and only if `N` is the normal closure of a finite subset of size
at most `n`. -/
theorem normalGenRank_le_coe_iff {G : Type*} [Group G] {N : Subgroup G} {n : ℕ} :
    N.normalGenRank ≤ (n : ℕ∞) ↔ N.HasNormalGenRankLE n := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : ∀ s : Finset G, Subgroup.normalClosure (s : Set G) = N → n + 1 ≤ s.card := by
      intro s hs
      by_contra hlt
      exact hnot ⟨s, Nat.lt_succ_iff.mp (Nat.not_le.mp hlt), hs⟩
    have hbound : ((n + 1 : ℕ) : ℕ∞) ≤ N.normalGenRank := by
      rw [normalGenRank_def]
      exact le_iInf fun s ↦ le_iInf fun hs ↦ Nat.cast_le.mpr (hgt s hs)
    have hcontra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hbound.trans hle
    exact Nat.not_succ_le_self n (Nat.cast_le.mp hcontra)
  · rintro ⟨s, hcard, hcl⟩
    rw [normalGenRank_def]
    exact (iInf₂_le s hcl).trans (Nat.cast_le.mpr hcard)

/-- `N.normalGenRank = n` holds if and only if `N` has a normal generating set of size at most `n`
and no normal generating set of strictly smaller size. -/
theorem normalGenRank_eq_coe_iff {G : Type*} [Group G] {N : Subgroup G} {n : ℕ} :
    N.normalGenRank = (n : ℕ∞) ↔
      N.HasNormalGenRankLE n ∧ ∀ m < n, ¬ N.HasNormalGenRankLE m := by
  constructor
  · intro heq
    refine ⟨normalGenRank_le_coe_iff.mp heq.le, fun m hmn hm ↦ ?_⟩
    have hle : N.normalGenRank ≤ (m : ℕ∞) := normalGenRank_le_coe_iff.mpr hm
    rw [heq] at hle
    exact (Nat.not_le_of_gt hmn) (Nat.cast_le.mp hle)
  · rintro ⟨hle, hmin⟩
    apply le_antisymm (normalGenRank_le_coe_iff.mpr hle)
    rw [normalGenRank_def]
    refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact hmin s.card (Nat.not_le.mp hlt) ⟨s, le_rfl, hs⟩

/-- The trivial subgroup `⊥` has normal generator rank `0`. -/
@[simp]
theorem normalGenRank_bot {G : Type*} [Group G] :
    (⊥ : Subgroup G).normalGenRank = 0 := by
  have hle : (⊥ : Subgroup G).normalGenRank ≤ (0 : ℕ) :=
    normalGenRank_le_coe_iff.mpr (hasNormalGenRankLE_bot 0)
  exact le_antisymm hle bot_le

/-- A subgroup has normal generator rank `0` if and only if it is trivial. -/
@[simp]
theorem normalGenRank_eq_zero_iff {G : Type*} [Group G] {N : Subgroup G} :
    N.normalGenRank = 0 ↔ N = ⊥ := by
  constructor
  · intro h
    exact hasNormalGenRankLE_zero_iff.mp (normalGenRank_le_coe_iff.mp (by simpa using h.le))
  · rintro rfl
    exact normalGenRank_bot

/-- The normal closure of a finite subset `s` has normal generator rank at most `s.card`. -/
theorem normalGenRank_normalClosure_le {G : Type*} [Group G] (s : Finset G) :
    (Subgroup.normalClosure (s : Set G)).normalGenRank ≤ (s.card : ℕ∞) :=
  normalGenRank_le_coe_iff.mpr ⟨s, le_rfl, rfl⟩

/-- The normal closure of a single element `g` has normal generator rank at most `1`. -/
theorem normalGenRank_normalClosure_singleton_le_one {G : Type*} [Group G] (g : G) :
    (Subgroup.normalClosure ({g} : Set G)).normalGenRank ≤ 1 := by
  have h := normalGenRank_normalClosure_le ({g} : Finset G)
  simpa using h

/-- A subgroup has normal generator rank at most `1` if and only if it is the normal closure of a
single element. -/
theorem normalGenRank_le_one_iff_exists_normalClosure_singleton {G : Type*} [Group G]
    {N : Subgroup G} :
    N.normalGenRank ≤ 1 ↔ ∃ g : G, Subgroup.normalClosure ({g} : Set G) = N := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, normalGenRank_le_coe_iff]
  constructor
  · rintro ⟨s, hcard, hcl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1'
    · have hs : s = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨1, ?_⟩
      rw [← hcl, hs]
      apply le_antisymm
      · exact Subgroup.normalClosure_le_normal fun x hx ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact one_mem _
      · simp
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1'
      exact ⟨g, by simpa using hcl⟩
  · rintro ⟨g, hg⟩
    exact ⟨{g}, by simp, by simpa using hg⟩

/-- A subgroup has finite normal generator rank if and only if it is the normal closure of some
finite subset. -/
theorem normalGenRank_ne_top_iff {G : Type*} [Group G] {N : Subgroup G} :
    N.normalGenRank ≠ ⊤ ↔ ∃ s : Finset G, Subgroup.normalClosure (s : Set G) = N := by
  constructor
  · intro hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨s, -, hcl⟩ := normalGenRank_le_coe_iff.mp hn.symm.le
    exact ⟨s, hcl⟩
  · rintro ⟨s, hcl⟩
    have hle : N.normalGenRank ≤ (s.card : ℕ∞) := normalGenRank_le_coe_iff.mpr ⟨s, le_rfl, hcl⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top s.card) hle

/-- Group isomorphisms preserve `Subgroup.normalGenRank`. -/
theorem normalGenRank_map_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (N : Subgroup G) :
    (N.map e.toMonoidHom).normalGenRank = N.normalGenRank := by
  classical
  have hle_iff (n : ℕ) :
      (N.map e.toMonoidHom).HasNormalGenRankLE n ↔ N.HasNormalGenRankLE n := by
    constructor
    · rintro ⟨t, hcard, hcl⟩
      refine ⟨t.image e.symm, (Finset.card_image_le).trans hcard, ?_⟩
      have himg : ((t.image e.symm : Finset G) : Set G) = e.symm.toMonoidHom '' (t : Set H) := by
        simp
      rw [himg, ← Subgroup.map_normalClosure (t : Set H) e.symm.toMonoidHom e.symm.surjective, hcl,
        Subgroup.map_map]
      have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
        ext x; simp
      rw [hcomp, Subgroup.map_id]
    · rintro ⟨s, hcard, hcl⟩
      refine ⟨s.image e, (Finset.card_image_le).trans hcard, ?_⟩
      have himg : ((s.image e : Finset H) : Set H) = e.toMonoidHom '' (s : Set G) := by
        simp
      rw [himg, ← Subgroup.map_normalClosure (s : Set G) e.toMonoidHom e.surjective, hcl]
  by_cases htop : N.normalGenRank = ⊤
  · rw [htop]
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hN : N.normalGenRank ≤ (n : ℕ∞) :=
      normalGenRank_le_coe_iff.mpr ((hle_iff n).mp (normalGenRank_le_coe_iff.mp hn.symm.le))
    rw [htop] at hN
    exact ENat.natCast_ne_top n (top_unique hN)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hchar := normalGenRank_eq_coe_iff.mp hn.symm
    exact normalGenRank_eq_coe_iff.mpr
      ⟨(hle_iff n).mpr hchar.1, fun m hmn hm ↦ hchar.2 m hmn ((hle_iff m).mp hm)⟩

end Subgroup

/-! ### 4. Normal generator rank bounds from failure of one-relatority -/

namespace FreeGroup

/-- If a normal subgroup `N` of `FreeGroup α` has normal generator rank at most `1`, then the
quotient `FreeGroup α ⧸ N` is a one-relator group. -/
theorem isOneRelatorGroup_quotient_of_normalGenRank_le_one {α : Type u}
    (N : Subgroup (FreeGroup α)) [N.Normal] (hN : N.normalGenRank ≤ 1) :
    Group.IsOneRelatorGroup (FreeGroup α ⧸ N) := by
  obtain ⟨r, hr⟩ := Subgroup.normalGenRank_le_one_iff_exists_normalClosure_singleton.mp hN
  let e : (FreeGroup α ⧸ N) ≃* PresentedGroup ({r} : Set (FreeGroup α)) :=
    QuotientGroup.quotientMulEquivOfEq hr.symm
  exact ⟨⟨α, r, ⟨e⟩⟩⟩

/-- If `FreeGroup α ⧸ N` is not a one-relator group, then `N` cannot be normally generated by at
most one element: `2 ≤ N.normalGenRank`. -/
theorem two_le_normalGenRank_of_not_isOneRelatorGroup {α : Type u}
    (N : Subgroup (FreeGroup α)) [N.Normal]
    (hN : ¬ Group.IsOneRelatorGroup (FreeGroup α ⧸ N)) :
    2 ≤ N.normalGenRank := by
  by_contra hlt
  have hlt' : N.normalGenRank < ((2 : ℕ) : ℕ∞) := lt_of_not_ge hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt')
  rw [← hn] at hlt'
  have hn2 : n < 2 := Nat.cast_lt.mp hlt'
  have hle1 : N.normalGenRank ≤ 1 := by
    rw [← hn]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ hn2)
  exact hN (isOneRelatorGroup_quotient_of_normalGenRank_le_one N hle1)

/-- If `FreeGroup α ⧸ N` is not a one-relator group, then `¬ N.HasNormalGenRankLE 1`. -/
theorem not_hasNormalGenRankLE_one_of_not_isOneRelatorGroup {α : Type u}
    (N : Subgroup (FreeGroup α)) [N.Normal]
    (hN : ¬ Group.IsOneRelatorGroup (FreeGroup α ⧸ N)) :
    ¬ N.HasNormalGenRankLE 1 := by
  intro hle
  exact hN (isOneRelatorGroup_quotient_of_normalGenRank_le_one N
    (Subgroup.normalGenRank_le_coe_iff.mpr hle))

/-- If `N = Subgroup.normalClosure {r₁, r₂}` is normally generated by two relators and
`FreeGroup α ⧸ N` is not a one-relator group, then `N.normalGenRank = 2`. -/
theorem normalGenRank_eq_two_of_eq_normalClosure_pair {α : Type u}
    (N : Subgroup (FreeGroup α)) [N.Normal]
    (hN : ¬ Group.IsOneRelatorGroup (FreeGroup α ⧸ N))
    {r₁ r₂ : FreeGroup α}
    (hpair : N = Subgroup.normalClosure ({r₁, r₂} : Set (FreeGroup α))) :
    N.normalGenRank = 2 := by
  classical
  apply le_antisymm _ (two_le_normalGenRank_of_not_isOneRelatorGroup N hN)
  have hset : (({r₁, r₂} : Finset (FreeGroup α)) : Set (FreeGroup α)) = {r₁, r₂} := by
    simp
  have hle2 : N.HasNormalGenRankLE 2 :=
    ⟨{r₁, r₂}, Finset.card_le_two, by rw [hset, hpair]⟩
  exact Subgroup.normalGenRank_le_coe_iff.mpr hle2

end FreeGroup

/-! ### 5. Finite one-relator groups are cyclic -/

private lemma isCyclic_freeGroup_of_subsingleton {α : Type*} [Subsingleton α] :
    IsCyclic (FreeGroup α) := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    refine ⟨⟨FreeGroup.of a₀, fun x ↦ ?_⟩⟩
    have hrange : Set.range (FreeGroup.of : α → FreeGroup α) = {FreeGroup.of a₀} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        rw [Subsingleton.elim a a₀]
      · rintro rfl
        exact ⟨a₀, rfl⟩
    have hmem : x ∈ Subgroup.zpowers (FreeGroup.of a₀) := by
      rw [Subgroup.zpowers_eq_closure, ← hrange, FreeGroup.closure_range_of]
      trivial
    exact Subgroup.mem_zpowers_iff.mp hmem
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have : Subsingleton (FreeGroup α) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x.toWord = [] := by
        cases hw : x.toWord with
        | nil => rfl
        | cons p _ => exact IsEmpty.elim this p.1
      have hy : y.toWord = [] := by
        cases hw : y.toWord with
        | nil => rfl
        | cons p _ => exact IsEmpty.elim this p.1
      rw [FreeGroup.toWord_eq_nil_iff.mp hx, FreeGroup.toWord_eq_nil_iff.mp hy]
    exact isCyclic_of_subsingleton

namespace Group

/-- **Finiteness Theorem for One-Relator Groups** (under standard Lean axioms): every finite
one-relator group is cyclic. -/
theorem isCyclic_of_isOneRelatorGroup_of_finite {G : Type u} [Group G]
    [IsOneRelatorGroup G] [Finite G] : IsCyclic G := by
  classical
  obtain ⟨α, r, ⟨e⟩⟩ := IsOneRelatorGroup.exists_equiv_presentedGroup (G := G)
  have hfinP : Finite (PresentedGroup ({r} : Set (FreeGroup α))) :=
    Finite.of_equiv G e.toEquiv
  let supp : Finset α := (r.toWord.map Prod.fst).toFinset
  have hcov : ∀ a : α, a ∈ supp := by
    intro a
    by_contra ha
    have ha' : a ∉ r.toWord.map Prod.fst := by simpa [supp] using ha
    obtain ⟨φ, hφa, -⟩ := exists_hom_int_of_notMem_relator_support r ha'
    have hsurj : Function.Surjective φ := by
      intro z
      refine ⟨PresentedGroup.of a ^ z.toAdd, ?_⟩
      rw [map_zpow, hφa, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
    have hinfZ : Infinite (Multiplicative ℤ) :=
      Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
    have hinfP : Infinite (PresentedGroup ({r} : Set (FreeGroup α))) :=
      Infinite.of_surjective φ hsurj
    exact not_finite (PresentedGroup ({r} : Set (FreeGroup α)))
  have hfinα : Finite α :=
    Finite.of_injective (fun a : α ↦ (⟨a, hcov a⟩ : supp)) fun a b h ↦ congrArg Subtype.val h
  have hcard_le : Nat.card α ≤ 1 := by
    by_contra hgt
    have : Finite α := hfinα
    have hge2 : 1 < Nat.card α := Nat.lt_of_not_ge hgt
    have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp hge2
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let eaHom : FreeGroup α →* Multiplicative ℤ :=
      FreeGroup.lift fun x ↦ if x = a then Multiplicative.ofAdd (1 : ℤ) else 1
    let ebHom : FreeGroup α →* Multiplicative ℤ :=
      FreeGroup.lift fun x ↦ if x = b then Multiplicative.ofAdd (1 : ℤ) else 1
    have hlift_comb (u v : ℤ) (w : FreeGroup α) :
        FreeGroup.lift (fun x ↦ if x = a then Multiplicative.ofAdd u else
          if x = b then Multiplicative.ofAdd v else 1) w =
          Multiplicative.ofAdd
            (u * Multiplicative.toAdd (eaHom w) + v * Multiplicative.toAdd (ebHom w)) := by
      induction w using FreeGroup.induction_on with
      | one => simp
      | of x =>
        by_cases hxa : x = a
        · subst hxa; simp [eaHom, ebHom, hab]
        · by_cases hxb : x = b
          · subst hxb; simp [eaHom, ebHom, hxa]
          · simp [eaHom, ebHom, hxa, hxb]
      | inv_of x ih =>
        rw [MonoidHom.map_inv, eaHom.map_inv, ebHom.map_inv, ih, toAdd_inv, toAdd_inv, ← ofAdd_neg]
        congr 1; ring
      | mul w₁ w₂ ih₁ ih₂ =>
        rw [MonoidHom.map_mul, eaHom.map_mul, ebHom.map_mul, ih₁, ih₂, toAdd_mul, toAdd_mul,
          ← ofAdd_add]
        congr 1; ring
    have hex_nontriv : ∃ (u v : ℤ), (u ≠ 0 ∨ v ≠ 0) ∧
        u * Multiplicative.toAdd (eaHom r) + v * Multiplicative.toAdd (ebHom r) = 0 := by
      by_cases hea : Multiplicative.toAdd (eaHom r) = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hea]⟩
      · exact ⟨Multiplicative.toAdd (ebHom r), -Multiplicative.toAdd (eaHom r),
          Or.inr (neg_ne_zero.mpr hea), by ring⟩
    obtain ⟨u, v, huv, hzero⟩ := hex_nontriv
    let f : α → Multiplicative ℤ :=
      fun x ↦ if x = a then Multiplicative.ofAdd u else
        if x = b then Multiplicative.ofAdd v else 1
    have hf : ∀ w ∈ ({r} : Set (FreeGroup α)), FreeGroup.lift f w = 1 := by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hlift_comb u v r, hzero]
      rfl
    let φ : PresentedGroup ({r} : Set (FreeGroup α)) →* Multiplicative ℤ :=
      PresentedGroup.toGroup hf
    have hinfP : Infinite (PresentedGroup ({r} : Set (FreeGroup α))) := by
      rcases huv with hu | hv
      · refine Infinite.of_injective (fun k : ℤ ↦ PresentedGroup.of a ^ k) fun k₁ k₂ hk ↦ ?_
        have h1 := congrArg (fun x ↦ Multiplicative.toAdd (φ x)) hk
        simp only [map_zpow, φ, PresentedGroup.toGroup.of, f, ite_true, toAdd_zpow, toAdd_ofAdd,
          zsmul_eq_mul] at h1
        exact mul_right_cancel₀ hu h1
      · refine Infinite.of_injective (fun k : ℤ ↦ PresentedGroup.of b ^ k) fun k₁ k₂ hk ↦ ?_
        have h1 := congrArg (fun x ↦ Multiplicative.toAdd (φ x)) hk
        simp only [map_zpow, φ, PresentedGroup.toGroup.of, f, hab.symm, ite_false, ite_true,
          toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at h1
        exact mul_right_cancel₀ hv h1
    exact not_finite (PresentedGroup ({r} : Set (FreeGroup α)))
  have hsub : Subsingleton α :=
    Finite.card_le_one_iff_subsingleton.mp hcard_le
  have hcycF : IsCyclic (FreeGroup α) := isCyclic_freeGroup_of_subsingleton
  have hcycP : IsCyclic (PresentedGroup ({r} : Set (FreeGroup α))) :=
    isCyclic_of_surjective (PresentedGroup.mk ({r} : Set (FreeGroup α)))
      (PresentedGroup.mk_surjective _)
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Contrapositive form of `Group.isCyclic_of_isOneRelatorGroup_of_finite`: no finite non-cyclic
group is a one-relator group. -/
theorem not_isOneRelatorGroup_of_finite_of_not_isCyclic {G : Type u} [Group G]
    [Finite G] (hnc : ¬ IsCyclic G) : ¬ IsOneRelatorGroup G :=
  fun _ ↦ hnc (isCyclic_of_isOneRelatorGroup_of_finite (G := G))

end Group

end
