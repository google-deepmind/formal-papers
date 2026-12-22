module

public import PaperLib.SetTheory.Descriptive.PrunedTree

import PaperLib.SetTheory.Descriptive.BernsteinSet
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Sacks (Perfect) Descriptive Trees, Splitting Speeds, and Pinned Subtrees

This module develops Sacks forcing trees (`Descriptive.Tree.IsSacksTree`), local cone subtrees,
additive tree translations, splitting-level speed functions, nowhere-density criteria, and
even-coordinate pinned subtrees on `Descriptive.tree A`, organized into six sections:

1. **`SacksBasics`**: `IsSplittingNode`, `IsSacksTree`, `isSacksTree_top`, and `coneSubtree` with
   `body_coneSubtree` and `IsSacksTree.coneSubtree`.
2. **`PerfectCorrespondence`**: `IsSacksTree.perfect_body`,
   `isSacksTree_prefixTree_of_perfect_nonempty`, the canonical order isomorphism
   `sacksTreeOrderIsoPerfectNonempty` with nonempty perfect subsets of `ℕ → A`, and the
   Cantor–Bendixson compatibility criteria `exists_isSacksTree_le_and_le_iff_not_countable_inter`
   and `not_exists_isSacksTree_le_and_le_iff_countable_inter`.
3. **`Translation`**: additive group translation `translate t T` over `[AddGroup A]`, preserving
   `IsPruned`, `IsSacksTree`, and commuting with `coneSubtree` and `body`.
4. **`SplittingSpeeds`**: splitting-predecessor counts and speed functions `splittingPredCount`,
   `minSplitLevel`, and `maxSplitLevel`, translation invariance `minSplitLevel_translate` and
   `maxSplitLevel_translate`, and the finite-alphabet bounds `minSplitLevel_le_maxSplitLevel` and
   `two_mul_le_maxSplitLevel`.
5. **`NowhereDenseAndPinned`**: subtree density predicates `IsSomewhereDenseIn` and
   `IsNowhereDenseIn`, subspace characterization `isNowhereDenseIn_iff_isNowhereDense_body`,
   splitting-speed criterion `isNowhereDenseIn_of_not_eventually_le_splitLevel`, and
   `evenPinnedSubtree` with arithmetic recovery `recover_evenPinnedSubtree` via `nthSplitLen`.
6. **`Witnesses`**: domain-authentic `[Nontrivial]` witnesses `isSacksTree_top_zmod2`,
   `not_isSacksTree_prefixTree_singleton_zmod2`, and
   `isSomewhereDenseIn_top_and_isNowhereDenseIn_cones_zmod2` on `tree (ZMod 2)`.

## Main declarations

- `Descriptive.Tree.IsSplittingNode`, `Descriptive.Tree.IsSacksTree`,
  `Descriptive.Tree.coneSubtree`, `Descriptive.Tree.sacksTreeOrderIsoPerfectNonempty`,
  `Descriptive.Tree.exists_isSacksTree_le_and_le_iff_not_countable_inter`,
  `Descriptive.Tree.not_exists_isSacksTree_le_and_le_iff_countable_inter`.
- `Descriptive.Tree.translate`, `Descriptive.Tree.mem_body_translate_iff`,
  `Descriptive.Tree.body_translate_eq_image_add`, `Descriptive.Tree.isSacksTree_translate_iff`,
  `Descriptive.Tree.coneSubtree_translate`.
- `Descriptive.Tree.splittingPredCount`, `Descriptive.Tree.minSplitLevel`,
  `Descriptive.Tree.maxSplitLevel`, `Descriptive.Tree.le_minSplitLevel_iff`,
  `Descriptive.Tree.minSplitLevel_le_maxSplitLevel`,
  `Descriptive.Tree.two_mul_le_maxSplitLevel`, `Descriptive.Tree.minSplitLevel_translate`,
  `Descriptive.Tree.maxSplitLevel_translate`.
- `Descriptive.Tree.IsSomewhereDenseIn`, `Descriptive.Tree.IsNowhereDenseIn`,
  `Descriptive.Tree.isNowhereDenseIn_iff_isNowhereDense_body`,
  `Descriptive.Tree.isNowhereDenseIn_of_not_eventually_le_splitLevel`.
- `Descriptive.Tree.minSplitExt`, `Descriptive.Tree.splitEmbed`,
  `Descriptive.Tree.evenPinnedSubtree`, `Descriptive.Tree.evenPinnedSubtree_le`,
  `Descriptive.Tree.IsSacksTree.evenPinnedSubtree`, `Descriptive.Tree.nthSplitLen`,
  `Descriptive.Tree.recover_evenPinnedSubtree`.
- `Descriptive.Tree.isSacksTree_top_zmod2`,
  `Descriptive.Tree.not_isSacksTree_prefixTree_singleton_zmod2`,
  `Descriptive.Tree.isSomewhereDenseIn_top_and_isNowhereDenseIn_cones_zmod2`.

## References

* Joerg Brendle, Wolfgang Wohofsky, *Borel Conjecture for the Marczewski ideal*,
  arXiv:2401.04300 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace Descriptive.Tree

private lemma prefix_of_prefix_of_length_le {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (hle : a.length ≤ b.length) : a <+: b := by
  obtain ⟨r, rfl⟩ := hb
  have ha' := congrArg (List.take a.length) (List.prefix_iff_eq_take.mp ha)
  rw [List.take_length, List.take_take, min_self, List.take_append_of_le_length hle] at ha'
  exact List.prefix_iff_eq_take.mpr ha'

private lemma eq_of_prefix_of_prefix_of_length_eq {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (heq : a.length = b.length) : a = b :=
  (prefix_of_prefix_of_length_le ha hb heq.le).eq_of_length heq

section SacksBasics

variable {A : Type*} {S T : tree A}

/-- A node `u` is a **splitting node** of `T` if `u ∈ T` and `u` admits at least two distinct
immediate extensions `u ++ [a]` and `u ++ [b]` in `T`. -/
def IsSplittingNode (T : tree A) (u : List A) : Prop :=
  u ∈ T ∧ ∃ a b : A, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T

lemma isSplittingNode_def (T : tree A) (u : List A) :
    IsSplittingNode T u = (u ∈ T ∧ ∃ a b : A, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T) := rfl

@[simp, grind =]
lemma isSplittingNode_iff {u : List A} :
    IsSplittingNode T u ↔ u ∈ T ∧ ∃ a b : A, a ≠ b ∧ u ++ [a] ∈ T ∧ u ++ [b] ∈ T := Iff.rfl

/-- Splitting nodes persist to larger descriptive trees. -/
lemma IsSplittingNode.mono (hST : S ≤ T) {u : List A} (hu : IsSplittingNode S u) :
    IsSplittingNode T u :=
  ⟨hST hu.1, let ⟨a, b, hab, ha, hb⟩ := hu.2; ⟨a, b, hab, hST ha, hST hb⟩⟩

/-- Membership of a splitting node in its tree. -/
lemma IsSplittingNode.mem {u : List A} (hu : IsSplittingNode T u) : u ∈ T := hu.1

/-- A descriptive tree `T : Descriptive.tree A` is a **Sacks (perfect) tree** if `[] ∈ T`, `T` is
pruned, and every node `u ∈ T` extends to a splitting node of `T`. -/
def IsSacksTree (T : tree A) : Prop :=
  [] ∈ T ∧ IsPruned T ∧ ∀ ⦃u : List A⦄, u ∈ T → ∃ v : List A, u <+: v ∧ IsSplittingNode T v

lemma isSacksTree_def (T : tree A) :
    IsSacksTree T =
      ([] ∈ T ∧ IsPruned T ∧
        ∀ ⦃u : List A⦄, u ∈ T → ∃ v : List A, u <+: v ∧ IsSplittingNode T v) := rfl

lemma isSacksTree_iff :
    IsSacksTree T ↔
      [] ∈ T ∧ IsPruned T ∧
        ∀ ⦃u : List A⦄, u ∈ T → ∃ v : List A, u <+: v ∧ IsSplittingNode T v := Iff.rfl

lemma IsSacksTree.nil_mem (hT : IsSacksTree T) : [] ∈ T := hT.1

lemma IsSacksTree.isPruned (hT : IsSacksTree T) : IsPruned T := hT.2.1

lemma IsSacksTree.exists_isSplittingNode (hT : IsSacksTree T) {u : List A} (hu : u ∈ T) :
    ∃ v : List A, u <+: v ∧ IsSplittingNode T v := hT.2.2 hu

/-- A descriptive tree is a Sacks tree iff it contains `[]` and every node extends to a splitting
node (prunedness follows automatically). -/
theorem isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode :
    IsSacksTree T ↔
      [] ∈ T ∧ ∀ ⦃u : List A⦄, u ∈ T → ∃ v : List A, u <+: v ∧ IsSplittingNode T v := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h0, hsplit⟩ ↦ ⟨h0, fun u hu ↦ ?_, hsplit⟩⟩
  obtain ⟨v, ⟨w, rfl⟩, _, a, _, _, ha, _⟩ := hsplit hu
  cases w with
  | nil => exact ⟨a, by simpa using ha⟩
  | cons c cs => exact ⟨c, mem_of_prefix ⟨cs ++ [a], by simp [List.append_assoc]⟩ ha⟩

/-- Over any nontrivial alphabet `A`, the full tree `⊤ : tree A` is a Sacks tree. -/
theorem isSacksTree_top [Nontrivial A] : IsSacksTree (⊤ : tree A) := by
  rw [isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode]
  refine ⟨trivial, fun u _ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨u, List.prefix_refl u, trivial, a, b, hab, trivial, trivial⟩

/-- The empty tree `⊥` is not a Sacks tree. -/
theorem not_isSacksTree_bot : ¬ IsSacksTree (⊥ : tree A) := fun h ↦ h.nil_mem

/-- The root-only tree `rootOnlyTree A` is not a Sacks tree. -/
theorem not_isSacksTree_rootOnlyTree (A : Type*) : ¬ IsSacksTree (rootOnlyTree A) :=
  fun h ↦ not_isPruned_rootOnlyTree A h.isPruned

/-- The **local cone subtree** `coneSubtree T s` of `T` compatible with `s`. -/
def coneSubtree (T : tree A) (s : List A) : tree A where
  val := {t ∈ T | t <+: s ∨ s <+: t}
  property := by
    rintro u a ⟨huT, hus | hsu⟩
    · exact ⟨mem_of_append huT, Or.inl ((List.prefix_append u [a]).trans hus)⟩
    · rcases le_or_gt s.length u.length with hle | hlt
      · exact ⟨mem_of_append huT,
          Or.inr (prefix_of_prefix_of_length_le hsu (List.prefix_append u [a]) hle)⟩
      · have hlen : s.length = (u ++ [a]).length := by
          have := hsu.length_le; simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        rw [hsu.eq_of_length hlen]; exact ⟨mem_of_append huT, Or.inl (List.prefix_append u [a])⟩

lemma coneSubtree_def (T : tree A) (s : List A) :
    (coneSubtree T s : Set (List A)) = {t ∈ T | t <+: s ∨ s <+: t} := rfl

@[simp, grind =]
lemma mem_coneSubtree_iff {s t : List A} :
    t ∈ coneSubtree T s ↔ t ∈ T ∧ (t <+: s ∨ s <+: t) := Iff.rfl

lemma coneSubtree_le (T : tree A) (s : List A) : coneSubtree T s ≤ T := fun _ ht ↦ ht.1

/-- The body of `coneSubtree T s` is `body T ∩ PiNat.wordCylinder s`. -/
@[simp]
theorem body_coneSubtree (T : tree A) (s : List A) :
    PaperLib.SetTheory.Descriptive.body
      (coneSubtree T s) = PaperLib.SetTheory.Descriptive.body T ∩ wordCylinder s := by
  ext x
  simp only [mem_body_iff, mem_coneSubtree_iff, mem_inter_iff, mem_wordCylinder_iff_seqPrefix_eq]
  refine ⟨fun h ↦ ⟨fun n ↦ (h n).1, ?_⟩, fun ⟨hxT, hxs⟩ n ↦ ⟨hxT n, ?_⟩⟩
  · rcases (h s.length).2 with h₁ | h₂
    · exact h₁.eq_of_length (by simp)
    · exact (h₂.eq_of_length (by simp)).symm
  · rcases le_or_gt n s.length with hns | hsn
    · exact Or.inl (hxs ▸ seqPrefix_prefix_of_le x hns)
    · exact Or.inr (hxs ▸ seqPrefix_prefix_of_le x hsn.le)

/-- Every local cone subtree `coneSubtree T s` at `s ∈ T` of a pruned tree `T` is pruned. -/
lemma IsPruned.coneSubtree (hT : IsPruned T) {s : List A} (hs : s ∈ T) :
    IsPruned (Tree.coneSubtree T s) := by
  intro u hu
  rcases mem_coneSubtree_iff.mp hu with ⟨huT, hus | hsu⟩
  · by_cases hus_eq : u = s
    · subst hus_eq; obtain ⟨a, ha⟩ := hT hs; exact ⟨a, ha, Or.inr (List.prefix_append u [a])⟩
    · obtain ⟨w, hw⟩ := hus
      cases w with
      | nil => exact absurd (by simpa using hw) hus_eq
      | cons a ws =>
        have hua : u ++ [a] <+: s := ⟨ws, by simpa [List.append_assoc] using hw⟩
        exact ⟨a, mem_of_prefix hua hs, Or.inl hua⟩
  · obtain ⟨a, ha⟩ := hT huT; exact ⟨a, ha, Or.inr (hsu.trans (List.prefix_append u [a]))⟩

/-- Every local cone subtree `coneSubtree T s` at `s ∈ T` of a Sacks tree `T` is a Sacks tree. -/
theorem IsSacksTree.coneSubtree (hT : IsSacksTree T) {s : List A} (hs : s ∈ T) :
    IsSacksTree (Tree.coneSubtree T s) := by
  rw [isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode]
  refine ⟨⟨hT.nil_mem, Or.inl List.nil_prefix⟩, fun u hu ↦ ?_⟩
  rcases mem_coneSubtree_iff.mp hu with ⟨huT, hus | hsu⟩
  · obtain ⟨v, hsv, hvT, a, b, hab, ha, hb⟩ := hT.exists_isSplittingNode hs
    exact ⟨v, hus.trans hsv, ⟨hvT, Or.inr hsv⟩, a, b, hab,
      ⟨ha, Or.inr (hsv.trans (List.prefix_append v [a]))⟩,
      ⟨hb, Or.inr (hsv.trans (List.prefix_append v [b]))⟩⟩
  · obtain ⟨v, huv, hvT, a, b, hab, ha, hb⟩ := hT.exists_isSplittingNode huT
    have hsv := hsu.trans huv
    exact ⟨v, huv, ⟨hvT, Or.inr hsv⟩, a, b, hab,
      ⟨ha, Or.inr (hsv.trans (List.prefix_append v [a]))⟩,
      ⟨hb, Or.inr (hsv.trans (List.prefix_append v [b]))⟩⟩

end SacksBasics

section PerfectCorrespondence

variable {A : Type*} {S T : tree A}

/-- Over a discrete alphabet `A`, `body T` is a perfect set in `ℕ → A` for every Sacks tree `T`. -/
theorem IsSacksTree.perfect_body [TopologicalSpace A] [DiscreteTopology A]
    (hT : IsSacksTree T) : Perfect (PaperLib.SetTheory.Descriptive.body T) := by
  refine ⟨PaperLib.SetTheory.Descriptive.isClosed_body T, preperfect_iff_nhds.mpr fun x hx U hU ↦
    ?_⟩
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hVopen hxV
  obtain ⟨v, huv, -, a, b, hab, ha, hb⟩ := hT.exists_isSplittingNode (hx n)
  let c : A := by classical exact if x v.length = a then b else a
  have hc_ne : c ≠ x v.length := by
    dsimp [c]; split_ifs with hxa; exacts [fun h ↦ hab (hxa.symm.trans h.symm), Ne.symm hxa]
  have hvc : v ++ [c] ∈ T := by dsimp [c]; split_ifs <;> assumption
  obtain ⟨z, hz⟩ := (hT.isPruned.subAt (v ++ [c])).nonempty_body (by simpa using hvc)
  rw [body_subAt] at hz
  let y := prependWord (v ++ [c]) z
  have hy_cyl : y ∈ wordCylinder (seqPrefix x n) :=
    (huv.trans (List.prefix_append v [c])).wordCylinder_subset (prependWord_mem_wordCylinder _ _)
  refine ⟨y, ⟨hVU (hn hy_cyl), hz⟩, fun hyx ↦ hc_ne ?_⟩
  have hy_at : y v.length = c := by
    simpa [y] using prependWord_apply_of_lt (w := v ++ [c]) (x := z) (n := v.length) (by simp)
  rw [← hy_at, hyx]

/-- Every Sacks tree has a nonempty body. -/
theorem IsSacksTree.nonempty_body (hT : IsSacksTree T) : (PaperLib.SetTheory.Descriptive.body
  T).Nonempty :=
  hT.isPruned.nonempty_body hT.nil_mem

/-- Over a finite discrete alphabet `A`, the body of every Sacks tree is compact in `ℕ → A`. -/
theorem IsSacksTree.isCompact_body [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (hT : IsSacksTree T) : IsCompact (PaperLib.SetTheory.Descriptive.body T) :=
      hT.perfect_body.isClosed.isCompact

/-- Over a discrete alphabet `A`, `prefixTree P` of any nonempty perfect set `P` is a Sacks tree. -/
theorem isSacksTree_prefixTree_of_perfect_nonempty [TopologicalSpace A] [DiscreteTopology A]
    {P : Set (ℕ → A)} (hP : Perfect P) (hne : P.Nonempty) : IsSacksTree (prefixTree P) := by
  refine ⟨let ⟨x, hx⟩ := hne; ⟨x, hx, 0, by simp⟩, isPruned_prefixTree P, fun u hu ↦ ?_⟩
  obtain ⟨x, hxP, hxu⟩ := mem_prefixTree_iff_length.mp hu
  have hx_cyl : x ∈ wordCylinder u := mem_wordCylinder_iff_seqPrefix_eq.mpr hxu
  obtain ⟨y, ⟨hy_cyl, hyP⟩, hyx⟩ :=
    preperfect_iff_nhds.mp hP.preperfect x hxP (wordCylinder u)
        ((isOpen_wordCylinder u).mem_nhds hx_cyl)
  have hne_coord : ∃ k : ℕ, y k ≠ x k := Function.ne_iff.mp hyx
  classical
  let k := Nat.find hne_coord
  have hk_ne : y k ≠ x k := Nat.find_spec hne_coord
  have huk : u.length ≤ k := by
    by_contra! hlt
    exact hk_ne ((mem_wordCylinder_iff.mp hy_cyl k hlt).trans
      (mem_wordCylinder_iff.mp hx_cyl k hlt).symm)
  have hvy : seqPrefix x k = seqPrefix y k := List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [length_seqPrefix] at hi; simp only [getElem_seqPrefix]
    exact (not_not.mp (Nat.find_min hne_coord hi)).symm
  exact ⟨seqPrefix x k, hxu ▸ seqPrefix_prefix_of_le x huk, ⟨x, hxP, k, rfl⟩,
    x k, y k, hk_ne.symm, ⟨x, hxP, k + 1, seqPrefix_succ x k⟩,
    ⟨y, hyP, k + 1, by rw [hvy, seqPrefix_succ]⟩⟩

/-- Over a discrete alphabet `A`, `body (prefixTree P) = P` for every perfect set `P`. -/
theorem body_prefixTree_eq_of_perfect [TopologicalSpace A] [DiscreteTopology A]
    {P : Set (ℕ → A)} (hP : Perfect P) : PaperLib.SetTheory.Descriptive.body (prefixTree P) = P :=
  body_prefixTree_eq_of_isClosed hP.isClosed

/-- For any pruned tree `S` and arbitrary tree `T`, `S ≤ T ↔ body S ⊆ body T`. -/
theorem IsPruned.le_iff_body_subset (hS : IsPruned S) : S ≤ T ↔ PaperLib.SetTheory.Descriptive.body
  S ⊆ PaperLib.SetTheory.Descriptive.body T :=
  ⟨PaperLib.SetTheory.Descriptive.body_mono, fun h ↦ by
    rwa [← prefixTree_body_eq_of_isPruned hS, prefixTree_le_iff_subset_body]⟩

/-- For a Sacks tree `S` and any tree `T`, `S ≤ T ↔ body S ⊆ body T`. -/
theorem IsSacksTree.le_iff_body_subset (hS : IsSacksTree S) : S ≤ T
  ↔ PaperLib.SetTheory.Descriptive.body S ⊆ PaperLib.SetTheory.Descriptive.body T :=
  hS.isPruned.le_iff_body_subset

/-- **Canonical order isomorphism between Sacks trees on a discrete alphabet `A` and nonempty
perfect subsets of `ℕ → A`**. -/
def sacksTreeOrderIsoPerfectNonempty (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    {T : tree A // IsSacksTree T} ≃o {P : Set (ℕ → A) // Perfect P ∧ P.Nonempty} where
  toFun T := ⟨PaperLib.SetTheory.Descriptive.body T.val, T.property.perfect_body,
    T.property.nonempty_body⟩
  invFun P := ⟨prefixTree P.val, isSacksTree_prefixTree_of_perfect_nonempty P.property.1
      P.property.2⟩
  left_inv T := Subtype.ext (prefixTree_body_eq_of_isPruned T.property.isPruned)
  right_inv P := Subtype.ext (body_prefixTree_eq_of_isClosed P.property.1.isClosed)
  map_rel_iff' {T₁ _} := T₁.property.le_iff_body_subset.symm

@[simp, grind =]
lemma coe_sacksTreeOrderIsoPerfectNonempty_apply [TopologicalSpace A] [DiscreteTopology A]
    (T : {T : tree A // IsSacksTree T}) :
    ((sacksTreeOrderIsoPerfectNonempty A T : {P : Set (ℕ → A) // Perfect P ∧ P.Nonempty}) :
      Set (ℕ → A)) = PaperLib.SetTheory.Descriptive.body T.val := rfl

@[simp, grind =]
lemma coe_sacksTreeOrderIsoPerfectNonempty_symm_apply [TopologicalSpace A] [DiscreteTopology A]
    (P : {P : Set (ℕ → A) // Perfect P ∧ P.Nonempty}) :
    ((sacksTreeOrderIsoPerfectNonempty A).symm P).val = prefixTree P.val := rfl

/-- **Sacks forcing compatibility criterion**: over a countable discrete alphabet `A`, two trees
`S` and `T` admit a common Sacks subtree iff `body S ∩ body T` is uncountable. -/
theorem exists_isSacksTree_le_and_le_iff_not_countable_inter [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] :
    (∃ R : tree A, IsSacksTree R ∧ R ≤ S ∧ R ≤ T) ↔ ¬ (PaperLib.SetTheory.Descriptive.body S ∩
      PaperLib.SetTheory.Descriptive.body T).Countable := by
  refine ⟨fun ⟨R, hR, hRS, hRT⟩ hcnt ↦
      not_countable_of_perfect_nonempty hR.perfect_body hR.nonempty_body
        (hcnt.mono (subset_inter (PaperLib.SetTheory.Descriptive.body_mono hRS)
          (PaperLib.SetTheory.Descriptive.body_mono hRT))),
    fun hnc ↦ ?_⟩
  obtain ⟨P, hP, hne, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    ((PaperLib.SetTheory.Descriptive.isClosed_body
      S).inter (PaperLib.SetTheory.Descriptive.isClosed_body T)) hnc
  exact ⟨prefixTree P, isSacksTree_prefixTree_of_perfect_nonempty hP hne,
    prefixTree_le_iff_subset_body.mpr (hsub.trans inter_subset_left),
    prefixTree_le_iff_subset_body.mpr (hsub.trans inter_subset_right)⟩

/-- **Sacks forcing incompatibility criterion**: over a countable discrete alphabet `A`, `S` and
`T` are Sacks-incompatible iff `body S ∩ body T` is countable. -/
theorem not_exists_isSacksTree_le_and_le_iff_countable_inter [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] :
    (¬ ∃ R : tree A, IsSacksTree R ∧ R ≤ S ∧ R ≤ T) ↔ (PaperLib.SetTheory.Descriptive.body S ∩
      PaperLib.SetTheory.Descriptive.body T).Countable := by
  rw [exists_isSacksTree_le_and_le_iff_not_countable_inter, not_not]

end PerfectCorrespondence

section Translation

variable {A : Type*}

private lemma ofFn_sub_append_singleton [AddGroup A] (t : ℕ → A) (u : List A) (a : A) :
    List.ofFn (fun i : Fin (u ++ [a]).length ↦ (u ++ [a])[i] - t i) =
      List.ofFn (fun i : Fin u.length ↦ u[i] - t i) ++ [a - t u.length] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_ofFn, List.length_append, List.length_singleton] at hi
  rw [List.getElem_ofFn]; simp only [Fin.getElem_fin]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · rw [List.getElem_append_right le_rfl, List.getElem_append_right (by simp)]; simp

/-- Shift a descriptive tree `T` on `[AddGroup A]` by `t : ℕ → A` (`u ∈ translate t T` iff
`(u[i] - t i)_{i < |u|} ∈ T`; on branches this is right addition `(· + t)`). -/
def translate [AddGroup A] (t : ℕ → A) (T : tree A) : tree A where
  val := {u : List A | List.ofFn (fun i : Fin u.length ↦ u[i] - t i) ∈ T}
  property := fun u a hmem ↦ by
    change List.ofFn (fun i : Fin (u ++ [a]).length ↦ (u ++ [a])[i] - t i) ∈ T at hmem
    rw [ofFn_sub_append_singleton] at hmem; exact mem_of_append hmem

lemma translate_def [AddGroup A] (t : ℕ → A) (T : tree A) :
    (translate t T : Set (List A)) =
      {u : List A | List.ofFn (fun i : Fin u.length ↦ u[i] - t i) ∈ T} := rfl

@[simp, grind =]
lemma mem_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} {u : List A} :
    u ∈ translate t T ↔ List.ofFn (fun i : Fin u.length ↦ u[i] - t i) ∈ T := Iff.rfl

@[simp]
lemma translate_zero [AddGroup A] (T : tree A) : translate (0 : ℕ → A) T = T := by
  ext u; simp [List.ofFn_getElem]

/-- Composition law for `translate` over `[AddGroup A]`. -/
lemma translate_translate [AddGroup A] (s t : ℕ → A) (T : tree A) :
    translate t (translate s T) = translate (s + t) T := by
  ext u; simp only [mem_translate_iff, List.length_ofFn, Pi.add_apply]
  exact iff_of_eq (congrArg (· ∈ T) (List.ext_getElem (by simp) fun i _ _ ↦ by
    simp [sub_add_eq_sub_sub_swap]))

/-- Additive composition law for `translate` over `[AddCommGroup A]`. -/
lemma translate_add [AddCommGroup A] (s t : ℕ → A) (T : tree A) :
    translate (s + t) T = translate s (translate t T) := by rw [add_comm s t, translate_translate]

@[simp]
lemma translate_neg_translate [AddGroup A] (t : ℕ → A) (T : tree A) :
    translate (-t) (translate t T) = T := by
  rw [translate_translate, add_neg_cancel, translate_zero]

@[simp]
lemma translate_translate_neg [AddGroup A] (t : ℕ → A) (T : tree A) :
    translate t (translate (-t) T) = T := by
  rw [translate_translate, neg_add_cancel, translate_zero]

@[gcongr]
lemma translate_mono [AddGroup A] (t : ℕ → A) {S T : tree A} (hST : S ≤ T) :
    translate t S ≤ translate t T :=
  fun _ hu ↦ mem_translate_iff.mpr (hST (mem_translate_iff.mp hu))

/-- Membership in `body (translate t T)` is equivalent to `x - t ∈ body T`. -/
theorem mem_body_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} {x : ℕ → A} :
    x ∈ PaperLib.SetTheory.Descriptive.body (translate t T) ↔ x - t ∈
      PaperLib.SetTheory.Descriptive.body T := by
  simp only [mem_body_iff, mem_translate_iff]
  exact forall_congr' fun n ↦ iff_of_eq (congrArg (· ∈ T)
    (List.ext_getElem (by simp) fun i _ _ ↦ by simp))

/-- The body of `translate t T` is `(· + t) '' body T`. -/
theorem body_translate_eq_image_add [AddGroup A] (t : ℕ → A) (T : tree A) :
    PaperLib.SetTheory.Descriptive.body
      (translate t T) = (· + t) '' PaperLib.SetTheory.Descriptive.body T := by
  ext x; simp only [mem_body_translate_iff, mem_image]
  exact ⟨fun h ↦ ⟨x - t, h, sub_add_cancel x t⟩,
    fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, add_sub_cancel_right] using hy⟩

/-- Over `[AddCommGroup A]`, `body (translate t T) = (t + ·) '' body T`. -/
theorem body_translate_eq_image_add_left [AddCommGroup A] (t : ℕ → A) (T : tree A) :
    PaperLib.SetTheory.Descriptive.body
      (translate t T) = (t + ·) '' PaperLib.SetTheory.Descriptive.body T := by
  simpa [add_comm t] using body_translate_eq_image_add t T

/-- Splitting nodes of `translate t T` correspond bijectively via word shifting to those of `T`. -/
theorem isSplittingNode_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} {u : List A} :
    IsSplittingNode (translate t T) u ↔
      IsSplittingNode T (List.ofFn (fun i : Fin u.length ↦ u[i] - t i)) := by
  simp only [isSplittingNode_iff, mem_translate_iff, ofFn_sub_append_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨a, b, hab, ha, hb⟩ ↦
      ⟨a - t u.length, b - t u.length, fun h ↦ hab (sub_left_inj.mp h), ha, hb⟩,
     fun ⟨a, b, hab, ha, hb⟩ ↦
      ⟨a + t u.length, b + t u.length, fun h ↦ hab (add_right_cancel h),
        by simpa [add_sub_cancel_right] using ha, by simpa [add_sub_cancel_right] using hb⟩⟩

lemma isPruned_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} :
    IsPruned (translate t T) ↔ IsPruned T := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (u := List.ofFn (fun i : Fin u.length ↦ u[i] + t i))
      (by rw [mem_translate_iff]; simpa [add_sub_cancel_right, List.ofFn_getElem] using hu)
    rw [mem_translate_iff, ofFn_sub_append_singleton] at ha
    exact ⟨a - t u.length, by simpa [add_sub_cancel_right, List.ofFn_getElem] using ha⟩
  · obtain ⟨a, ha⟩ := h (mem_translate_iff.mp hu)
    exact ⟨a + t u.length, by
      rw [mem_translate_iff, ofFn_sub_append_singleton]; simpa [add_sub_cancel_right] using ha⟩

/-- Translation preserves `IsSacksTree`. -/
@[simp]
theorem isSacksTree_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} :
    IsSacksTree (translate t T) ↔ IsSacksTree T := by
  have hfwd : ∀ (x : ℕ → A) (S : tree A), IsSacksTree S → IsSacksTree (translate x S) := by
    intro x S hS
    refine ⟨by simpa using hS.nil_mem, isPruned_translate_iff.mpr hS.isPruned, fun u hu ↦ ?_⟩
    obtain ⟨v, huv, hv⟩ := hS.exists_isSplittingNode (mem_translate_iff.mp hu)
    have huv_len : u.length ≤ v.length := by simpa using huv.length_le
    let v' : List A := List.ofFn (fun i : Fin v.length ↦ v[i] + x i)
    refine ⟨v', List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [v', huv_len])
      fun i hi _ ↦ ?_), ?_⟩
    · rw [List.getElem_take]
      have hget := huv.getElem (i := i) (by simpa using hi)
      simp only [List.getElem_ofFn, Fin.getElem_fin] at hget
      simpa [v'] using (sub_eq_iff_eq_add.mp hget)
    · rw [isSplittingNode_translate_iff]
      simpa [v', add_sub_cancel_right, List.ofFn_getElem] using hv
  exact ⟨fun h ↦ by simpa using hfwd (-t) (translate t T) h, hfwd t T⟩

/-- Local cone subtrees commute with translation via shifted cone stems. -/
theorem coneSubtree_translate [AddGroup A] (t : ℕ → A) (T : tree A) (s : List A) :
    coneSubtree (translate t T) s =
      translate t (coneSubtree T (List.ofFn (fun i : Fin s.length ↦ s[i] - t i))) := by
  have hshift_pref (u w : List A) :
      List.ofFn (fun i : Fin u.length ↦ u[i] - t i) <+:
        List.ofFn (fun i : Fin w.length ↦ w[i] - t i) ↔ u <+: w := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hlen : u.length ≤ w.length := by simpa using h.length_le
      exact List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        rw [List.getElem_take]; have hget := h.getElem (i := i) (by simpa using hi)
        simp only [List.getElem_ofFn, sub_left_inj] at hget; exact hget)
    · have hlen : u.length ≤ w.length := h.length_le
      exact List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_take, List.getElem_ofFn, Fin.getElem_fin, h.getElem hi])
  ext u; simp only [mem_coneSubtree_iff, mem_translate_iff, hshift_pref]

end Translation

section SplittingSpeeds

variable {A : Type*}

/-- Number of strict prefixes `s.take k` (`k < s.length`) of `s` that are splitting nodes of `T`.
-/
noncomputable def splittingPredCount (T : tree A) (s : List A) : ℕ :=
  by classical exact ((Finset.range s.length).filter (fun k ↦ IsSplittingNode T (s.take k))).card

lemma splittingPredCount_def (T : tree A) (s : List A) :
    splittingPredCount T s = by
      classical
      exact ((Finset.range s.length).filter (fun k ↦ IsSplittingNode T (s.take k))).card := rfl

@[simp]
lemma splittingPredCount_nil (T : tree A) : splittingPredCount T [] = 0 := by
  classical simp [splittingPredCount]

/-- Appending `a` to `s` increments `splittingPredCount T` by `1` iff `s` splits in `T`. -/
lemma splittingPredCount_append_singleton (T : tree A) (s : List A) (a : A) :
    splittingPredCount T (s ++ [a]) =
      splittingPredCount T s + @ite ℕ (IsSplittingNode T s) (Classical.propDecidable _) 1 0 := by
  classical
  dsimp only [splittingPredCount]
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
  have hnot : s.length ∉ (Finset.range s.length).filter (fun k ↦ IsSplittingNode T (s.take k)) := by
    simp
  have hsub : (Finset.range s.length).filter (fun k ↦ IsSplittingNode T ((s ++ [a]).take k)) =
      (Finset.range s.length).filter (fun k ↦ IsSplittingNode T (s.take k)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hk ↦ by rw [List.take_append_of_le_length hk.le]
  rw [(by simp : (s ++ [a]).take s.length = s), hsub]
  split_ifs
  · rw [Finset.card_insert_of_notMem hnot]
  · simp

private lemma splittingPredCount_append_singleton_of_split {T : tree A} {s : List A}
    (hs : IsSplittingNode T s) (a : A) :
    splittingPredCount T (s ++ [a]) = splittingPredCount T s + 1 := by
  rw [splittingPredCount_append_singleton]; simp only [hs, ↓reduceIte]

lemma splittingPredCount_le_length (T : tree A) (s : List A) :
    splittingPredCount T s ≤ s.length := by
  classical exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range s.length)

@[gcongr]
lemma splittingPredCount_mono_tree {S T : tree A} (hST : S ≤ T) (s : List A) :
    splittingPredCount S s ≤ splittingPredCount T s := by
  classical
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨hk.1, hk.2.mono hST⟩

lemma splittingPredCount_mono_prefix {T : tree A} {u v : List A} (huv : u <+: v) :
    splittingPredCount T u ≤ splittingPredCount T v := by
  classical
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; obtain ⟨w, rfl⟩ := huv
  exact ⟨lt_of_lt_of_le hk.1 (by simp), by rw [List.take_append_of_le_length hk.1.le]; exact hk.2⟩

lemma splittingPredCount_eq_add_card_Ico {R : tree A} {u v : List A} (huv : u <+: v) :
    splittingPredCount R v = splittingPredCount R u +
      (by classical exact
        ((Finset.Ico u.length v.length).filter (fun k ↦ IsSplittingNode R (v.take k))).card) := by
  classical
  have hle := huv.length_le
  have hunion : Finset.range v.length = Finset.range u.length ∪ Finset.Ico u.length v.length := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range u.length) (Finset.Ico u.length v.length) := by
    rw [Finset.disjoint_left]; intro k h₁ h₂
    simp only [Finset.mem_range, Finset.mem_Ico] at h₁ h₂; omega
  have hsub : (Finset.range u.length).filter (fun k ↦ IsSplittingNode R (v.take k)) =
      (Finset.range u.length).filter (fun k ↦ IsSplittingNode R (u.take k)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hk ↦ by
      obtain ⟨w, rfl⟩ := huv; rw [List.take_append_of_le_length hk.le]
  dsimp only [splittingPredCount]
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)), hsub]

lemma splittingPredCount_eq_take_of_forall {T : tree A} {s : List A} {L : ℕ}
    (h : ∀ j, L ≤ j → j < s.length → ¬ IsSplittingNode T (s.take j)) :
    splittingPredCount T s = splittingPredCount T (s.take L) := by
  classical
  rw [splittingPredCount_eq_add_card_Ico (s.take_prefix L)]
  suffices h0 : ((Finset.Ico (s.take L).length s.length).filter
      (fun k ↦ IsSplittingNode T (s.take k))) = ∅ by rw [h0]; simp
  rw [Finset.filter_eq_empty_iff]
  intro k hk; rw [Finset.mem_Ico, List.length_take] at hk
  exact h k (by omega) hk.2

private lemma splittingPredCount_diff_le_of_prefix {S T : tree A} {u v : List A} (huv : u <+: v)
    (h : ∀ k, u.length ≤ k → k < v.length → IsSplittingNode T (v.take k) →
      IsSplittingNode S (v.take k)) :
    splittingPredCount T v - splittingPredCount T u ≤
      splittingPredCount S v - splittingPredCount S u := by
  classical
  rw [splittingPredCount_eq_add_card_Ico huv, splittingPredCount_eq_add_card_Ico huv,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨hk.1, h k hk.1.1 hk.1.2 hk.2⟩

lemma splittingPredCount_translate [AddGroup A] (t : ℕ → A) (T : tree A) (s : List A) :
    splittingPredCount (translate t T) s =
      splittingPredCount T (List.ofFn (fun i : Fin s.length ↦ s[i] - t i)) := by
  classical
  dsimp only [splittingPredCount]; simp only [List.length_ofFn]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_range]; refine and_congr_right fun _ ↦ ?_
  rw [isSplittingNode_translate_iff]
  have heq : List.ofFn (fun i : Fin (s.take k).length ↦ (s.take k)[i] - t i) =
      (List.ofFn (fun i : Fin s.length ↦ s[i] - t i)).take k :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp [List.getElem_take]
  rw [heq]

/-- Minimal length `k` of a node `s ∈ T` having at least `n` splitting predecessors in `T`. -/
noncomputable def minSplitLevel (T : tree A) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s ∈ T, s.length = k ∧ n ≤ splittingPredCount T s}

lemma minSplitLevel_def (T : tree A) (n : ℕ) :
    minSplitLevel T n = sInf {k : ℕ | ∃ s ∈ T, s.length = k ∧ n ≤ splittingPredCount T s} := rfl

/-- Minimal length `k` such that every `s ∈ T` of length `k` has `≥ 2 * n` splitting predecessors.
-/
noncomputable def maxSplitLevel (T : tree A) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ s ∈ T, s.length = k → 2 * n ≤ splittingPredCount T s}

lemma maxSplitLevel_def (T : tree A) (n : ℕ) :
    maxSplitLevel T n = sInf {k : ℕ | ∀ s ∈ T, s.length = k → 2 * n ≤ splittingPredCount T s} := rfl

private lemma nonempty_minSplitLevel_set {T : tree A} (hT : IsSacksTree T) (n : ℕ) :
    {k : ℕ | ∃ s ∈ T, s.length = k ∧ n ≤ splittingPredCount T s}.Nonempty := by
  suffices ∃ s ∈ T, n ≤ splittingPredCount T s from
    let ⟨s, hsT, hsn⟩ := this; ⟨s.length, s, hsT, rfl, hsn⟩
  induction n with
  | zero => exact ⟨[], hT.nil_mem, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u, huT, hu_cnt⟩ := ih
    obtain ⟨v, huv, hv_mem, a, b, hab, ha, hb⟩ := hT.exists_isSplittingNode huT
    refine ⟨v ++ [a], ha, ?_⟩
    rw [splittingPredCount_append_singleton_of_split ⟨hv_mem, a, b, hab, ha, hb⟩]
    have := splittingPredCount_mono_prefix (T := T) huv; omega

lemma exists_mem_length_minSplitLevel {T : tree A} (hT : IsSacksTree T) (n : ℕ) :
    ∃ s ∈ T, s.length = minSplitLevel T n ∧ n ≤ splittingPredCount T s :=
  Nat.sInf_mem (nonempty_minSplitLevel_set hT n)

lemma minSplitLevel_le_length_of_le {T : tree A} {s : List A} (hs : s ∈ T) {n : ℕ}
    (hn : n ≤ splittingPredCount T s) : minSplitLevel T n ≤ s.length :=
  Nat.sInf_le ⟨s, hs, rfl, hn⟩

/-- For any Sacks tree `T`, `m ≤ minSplitLevel T n` iff every node `s ∈ T` with at least `n`
splitting predecessors has length at least `m`. -/
theorem le_minSplitLevel_iff {T : tree A} (hT : IsSacksTree T) {m n : ℕ} :
    m ≤ minSplitLevel T n ↔ ∀ s ∈ T, n ≤ splittingPredCount T s → m ≤ s.length :=
  ⟨fun hm _ hs hcnt ↦ hm.trans (minSplitLevel_le_length_of_le hs hcnt),
    fun h ↦ le_csInf (nonempty_minSplitLevel_set hT n) fun _ ⟨s, hs, hk, hcnt⟩ ↦ hk ▸ h s hs hcnt⟩

lemma splittingPredCount_lt_of_lt_minSplitLevel {T : tree A} {s : List A} (hs : s ∈ T) {n : ℕ}
    (hlen : s.length < minSplitLevel T n) : splittingPredCount T s < n := by
  by_contra! hge; exact hlen.not_ge (minSplitLevel_le_length_of_le hs hge)

private lemma exists_splitting_prefix_ge_of_mem_body {T : tree A} (hT : IsSacksTree T)
    {x : ℕ → A} (hx : x ∈ PaperLib.SetTheory.Descriptive.body T) (m : ℕ) : ∃ j ≥ m,
      IsSplittingNode T (seqPrefix x j) := by
  obtain ⟨v, huv, hv⟩ := hT.exists_isSplittingNode (hx m)
  by_cases hvx : v = seqPrefix x v.length
  · exact ⟨v.length, by simpa using huv.length_le, hvx ▸ hv⟩
  · have hdiff : ∃ j : ℕ, ∃ _ : j < v.length, v[j] ≠ x j := by
      by_contra! hall; apply hvx
      exact List.ext_getElem (by simp) fun j hj _ ↦ by
        rw [getElem_seqPrefix]; exact hall j (by simpa using hj)
    classical
    let j := Nat.find hdiff
    obtain ⟨hj_lt, hj_ne⟩ := Nat.find_spec hdiff
    have hmj : m ≤ j := by
      by_contra! hjm; have hget := huv.getElem (by simpa using hjm)
      rw [getElem_seqPrefix] at hget; exact hj_ne hget.symm
    have hv_take : seqPrefix x j = v.take j := List.ext_getElem
      (by simp only [length_seqPrefix, List.length_take, left_eq_inf]; exact hj_lt.le)
      fun i hi _ ↦ by
        simp only [length_seqPrefix] at hi; rw [getElem_seqPrefix, List.getElem_take]
        by_contra hne; exact Nat.find_min hdiff hi ⟨lt_trans hi hj_lt, fun h ↦ hne h.symm⟩
    refine ⟨j, hmj, hx j, x j, v[j]'hj_lt, hj_ne.symm,
      by rw [← seqPrefix_succ]; exact hx (j + 1), ?_⟩
    have htake1 : seqPrefix x j ++ [v[j]'hj_lt] = v.take (j + 1) := by
      rw [hv_take, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
    exact htake1 ▸ mem_of_prefix (List.take_prefix (j + 1) v) hv.mem

private lemma nonempty_maxSplitLevel_set [Finite A] {T : tree A} (hT : IsSacksTree T) (n : ℕ) :
    {k : ℕ | ∀ s ∈ T, s.length = k → 2 * n ≤ splittingPredCount T s}.Nonempty := by
  by_contra! hne
  have hlevel (k : ℕ) : ∃ s ∈ T, s.length = k ∧ splittingPredCount T s < 2 * n := by
    simpa using Set.eq_empty_iff_forall_notMem.mp hne k
  let R : tree A :=
    { val := {s : List A | s ∈ T ∧ splittingPredCount T s < 2 * n}
      property := fun u a ⟨huT, hucnt⟩ ↦
        ⟨mem_of_append huT,
          lt_of_le_of_lt (splittingPredCount_mono_prefix (List.prefix_append u [a])) hucnt⟩ }
  have hR_body : PaperLib.SetTheory.Descriptive.body R = ∅ := eq_empty_iff_forall_notMem.mpr fun x
    hx ↦ by
    have hbranch : ∀ N : ℕ, ∃ L : ℕ, N ≤ splittingPredCount T (seqPrefix x L) := fun N ↦ by
      induction N with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ N ih =>
        obtain ⟨L, hL⟩ := ih
        obtain ⟨j, hjL, hjsp⟩ := exists_splitting_prefix_ge_of_mem_body hT (fun m ↦ (hx m).1) L
        refine ⟨j + 1, ?_⟩
        rw [seqPrefix_succ, splittingPredCount_append_singleton_of_split hjsp]
        have := splittingPredCount_mono_prefix (T := T) (seqPrefix_prefix_of_le x hjL); omega
    obtain ⟨L, hL⟩ := hbranch (2 * n); exact (hx L).2.not_ge hL
  obtain ⟨_, -, -, a₀, _, _, _, _⟩ := hT.exists_isSplittingNode hT.nil_mem
  have : Nonempty A := ⟨a₀⟩
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let F : ℕ → Set (ℕ → A) :=
    fun k ↦ ⋃ u ∈ {w : List A | w ∈ R ∧ w.length = k}, wordCylinder u
  have hF_closed (k : ℕ) : IsClosed (F k) :=
    (finite_level_of_finitelyBranching (fun _ _ ↦ toFinite _) k).isClosed_biUnion
      fun u _ ↦ isClosed_wordCylinder u
  have hF_anti : Antitone F := fun k₁ k₂ hk₁₂ x hx ↦ by
    simp only [F, mem_iUnion, mem_ofPred_eq, exists_prop] at hx ⊢
    obtain ⟨u, ⟨huR, hu_len⟩, hxu⟩ := hx
    exact ⟨u.take k₁, ⟨mem_of_prefix (u.take_prefix k₁) huR, by simp [hu_len, hk₁₂]⟩,
      (u.take_prefix k₁).wordCylinder_subset hxu⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed
    (by rw [← body_eq_iInter_biUnion_wordCylinder R, hR_body]; simp)
  obtain ⟨s, hsT, hslen, hscnt⟩ := hlevel (I.sup id)
  obtain ⟨x, hx⟩ := wordCylinder_nonempty s
  have hxFK : x ∈ F (I.sup id) := by
    simp only [F, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨s, ⟨⟨hsT, hscnt⟩, hslen⟩, hx⟩
  exact Set.disjoint_iff.mp hI ⟨Set.mem_univ x,
    Set.mem_iInter₂.mpr fun i hi ↦ hF_anti (Finset.le_sup (f := id) hi) hxFK⟩

lemma forall_le_splittingPredCount_of_length_eq_maxSplitLevel [Finite A] {T : tree A}
    (hT : IsSacksTree T) (n : ℕ) :
    ∀ s ∈ T, s.length = maxSplitLevel T n → 2 * n ≤ splittingPredCount T s :=
  Nat.sInf_mem (nonempty_maxSplitLevel_set hT n)

lemma maxSplitLevel_le_of_forall {T : tree A} {n k : ℕ}
    (hk : ∀ s ∈ T, s.length = k → 2 * n ≤ splittingPredCount T s) :
    maxSplitLevel T n ≤ k := Nat.sInf_le hk

private lemma exists_mem_length_of_isPruned {T : tree A} (hT : IsPruned T) {u : List A}
    (hu : u ∈ T) (k : ℕ) (huk : u.length ≤ k) : ∃ s ∈ T, u <+: s ∧ s.length = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huk; subst hd
  induction d with
  | zero => exact ⟨u, hu, List.prefix_refl u, rfl⟩
  | succ d ih =>
    obtain ⟨s, hsT, hus, hslen⟩ := ih (Nat.le_add_right _ _); obtain ⟨a, ha⟩ := hT hsT
    exact ⟨s ++ [a], ha, hus.trans (List.prefix_append s [a]), by simp [hslen]; omega⟩

/-- On a finite alphabet, `minSplitLevel T n ≤ maxSplitLevel T n` for every Sacks tree `T`. -/
theorem minSplitLevel_le_maxSplitLevel [Finite A] {T : tree A} (hT : IsSacksTree T) (n : ℕ) :
    minSplitLevel T n ≤ maxSplitLevel T n := by
  obtain ⟨s, hsT, -, hslen⟩ :=
    exists_mem_length_of_isPruned hT.isPruned hT.nil_mem (maxSplitLevel T n) (Nat.zero_le _)
  have h2n := forall_le_splittingPredCount_of_length_eq_maxSplitLevel hT n s hsT hslen
  exact hslen ▸ minSplitLevel_le_length_of_le hsT (le_trans (by omega) h2n)

/-- On a finite alphabet, `2 * n ≤ maxSplitLevel T n` for every Sacks tree `T`. -/
theorem two_mul_le_maxSplitLevel [Finite A] {T : tree A} (hT : IsSacksTree T) (n : ℕ) :
    2 * n ≤ maxSplitLevel T n := by
  obtain ⟨s, hsT, -, hslen⟩ :=
    exists_mem_length_of_isPruned hT.isPruned hT.nil_mem (maxSplitLevel T n) (Nat.zero_le _)
  exact (forall_le_splittingPredCount_of_length_eq_maxSplitLevel hT n s hsT hslen).trans
    ((splittingPredCount_le_length T s).trans_eq hslen)

/-- Translation preserves `minSplitLevel`. -/
theorem minSplitLevel_translate [AddGroup A] (x : ℕ → A) (T : tree A) :
    minSplitLevel (translate x T) = minSplitLevel T := by
  funext n; dsimp only [minSplitLevel]; congr 1; ext k
  refine ⟨fun ⟨s, hs, hl, hcnt⟩ ↦ ⟨List.ofFn (fun i : Fin s.length ↦ s[i] - x i),
      mem_translate_iff.mp hs, by simp [hl], by rwa [← splittingPredCount_translate]⟩,
    fun ⟨s, hs, hl, hcnt⟩ ↦ ?_⟩
  let s' := List.ofFn (fun i : Fin s.length ↦ s[i] + x i)
  refine ⟨s', by rw [mem_translate_iff]; simpa [s', add_sub_cancel_right, List.ofFn_getElem] using
      hs, by simp [s', hl], ?_⟩
  rw [splittingPredCount_translate]; simpa [s', add_sub_cancel_right, List.ofFn_getElem] using hcnt

/-- Translation preserves `maxSplitLevel`. -/
theorem maxSplitLevel_translate [AddGroup A] (x : ℕ → A) (T : tree A) :
    maxSplitLevel (translate x T) = maxSplitLevel T := by
  funext n; dsimp only [maxSplitLevel]; congr 1; ext k
  refine ⟨fun h s hs hlen ↦ ?_, fun h s hs hlen ↦ ?_⟩
  · let s' := List.ofFn (fun i : Fin s.length ↦ s[i] + x i)
    have hcnt := h s'
      (by rw [mem_translate_iff]; simpa [s', add_sub_cancel_right, List.ofFn_getElem] using hs)
      (by simp [s', hlen])
    rw [splittingPredCount_translate] at hcnt
    simpa [s', add_sub_cancel_right, List.ofFn_getElem] using hcnt
  · have hcnt := h _ (mem_translate_iff.mp hs) (by simpa using hlen)
    rwa [← splittingPredCount_translate] at hcnt

end SplittingSpeeds

section NowhereDenseAndPinned

variable {A : Type*}

/-- A tree `S` is **somewhere dense in** `T` if `∃ s ∈ T, coneSubtree T s ≤ S`. -/
def IsSomewhereDenseIn (S T : tree A) : Prop := ∃ s ∈ T, coneSubtree T s ≤ S

lemma isSomewhereDenseIn_def (S T : tree A) :
    IsSomewhereDenseIn S T = (∃ s ∈ T, coneSubtree T s ≤ S) := rfl

@[simp, grind =]
lemma isSomewhereDenseIn_iff {S T : tree A} :
    IsSomewhereDenseIn S T ↔ ∃ s ∈ T, coneSubtree T s ≤ S := Iff.rfl

/-- A tree `S` is **nowhere dense in** `T` if `∀ s ∈ T, ¬ coneSubtree T s ≤ S`. -/
def IsNowhereDenseIn (S T : tree A) : Prop := ∀ s ∈ T, ¬ coneSubtree T s ≤ S

lemma isNowhereDenseIn_def (S T : tree A) :
    IsNowhereDenseIn S T = (∀ s ∈ T, ¬ coneSubtree T s ≤ S) := rfl

@[simp, grind =]
lemma isNowhereDenseIn_iff {S T : tree A} :
    IsNowhereDenseIn S T ↔ ∀ s ∈ T, ¬ coneSubtree T s ≤ S := Iff.rfl

lemma isNowhereDenseIn_iff_not_isSomewhereDenseIn {S T : tree A} :
    IsNowhereDenseIn S T ↔ ¬ IsSomewhereDenseIn S T := by
  simp [IsNowhereDenseIn, IsSomewhereDenseIn]

/-- Over a discrete alphabet `A` with `IsPruned T`, `S` is nowhere dense in `T` iff
`(Subtype.val : body T → ℕ → A) ⁻¹' body S` is nowhere dense in `body T`. -/
theorem isNowhereDenseIn_iff_isNowhereDense_body [TopologicalSpace A] [DiscreteTopology A]
    {S T : tree A} (hT : IsPruned T) :
    IsNowhereDenseIn S T ↔
      IsNowhereDense ((Subtype.val : PaperLib.SetTheory.Descriptive.body T → ℕ
        → A) ⁻¹' PaperLib.SetTheory.Descriptive.body S) := by
  have hcl : IsClosed ((Subtype.val : PaperLib.SetTheory.Descriptive.body T → ℕ
    → A) ⁻¹' PaperLib.SetTheory.Descriptive.body S) :=
    (PaperLib.SetTheory.Descriptive.isClosed_body S).preimage continuous_subtypeVal
  rw [IsNowhereDense, hcl.closure_eq]
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h s hs hsub ↦ ?_⟩
  · obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hV_open hxU
    have hbody_sub : PaperLib.SetTheory.Descriptive.body (coneSubtree T
      (seqPrefix x.val n)) ⊆ PaperLib.SetTheory.Descriptive.body S := by
      rw [body_coneSubtree]; rintro y ⟨hyT, hys⟩
      exact hU_sub (show (⟨y, hyT⟩ : PaperLib.SetTheory.Descriptive.body T) ∈ Subtype.val ⁻¹' V from
        hn hys)
    exact h _ (x.property n) ((hT.coneSubtree (x.property n)).le_iff_body_subset.mpr hbody_sub)
  · obtain ⟨x, hxs, hxT⟩ := hT.mem_iff_nonempty_wordCylinder_inter_body.mp hs
    have hx_int : (⟨x, hxT⟩ : PaperLib.SetTheory.Descriptive.body T) ∈
        interior ((Subtype.val : PaperLib.SetTheory.Descriptive.body T → ℕ
          → A) ⁻¹' PaperLib.SetTheory.Descriptive.body S) :=
      mem_interior.mpr ⟨(Subtype.val : PaperLib.SetTheory.Descriptive.body T → ℕ
        → A) ⁻¹' wordCylinder s,
        fun ⟨y, hyT⟩ hy_cyl ↦ PaperLib.SetTheory.Descriptive.body_mono hsub
          (by rw [body_coneSubtree]; exact ⟨hyT, hy_cyl⟩),
        (isOpen_wordCylinder s).preimage continuous_subtypeVal, hxs⟩
    rw [h] at hx_int; exact hx_int

/-- **Splitting-speed nowhere-density criterion**: on a finite alphabet `A`, if `IsSacksTree T` and
`¬ (minSplitLevel S ≤ᶠ[Filter.atTop] maxSplitLevel T)`, then `S` is nowhere dense in `T`. -/
theorem isNowhereDenseIn_of_not_eventually_le_splitLevel [Finite A] {S T : tree A}
    (hT : IsSacksTree T) (hnot : ¬ (minSplitLevel S ≤ᶠ[Filter.atTop] maxSplitLevel T)) :
    IsNowhereDenseIn S T := by
  intro s hs hsub
  have hfreq : ∃ᶠ n in Filter.atTop, maxSplitLevel T n < minSplitLevel S n := by
    rw [Filter.EventuallyLE, Filter.not_eventually] at hnot; simpa only [not_le] using hnot
  obtain ⟨n, hn_ge, hn_lt⟩ :=
    Filter.frequently_atTop.mp hfreq (max s.length (splittingPredCount T s))
  have hs_le_n : s.length ≤ n := (le_max_left _ _).trans hn_ge
  have hcnt_le_n : splittingPredCount T s ≤ n := (le_max_right _ _).trans hn_ge
  obtain ⟨s', hs'T, hss', hs'_len⟩ := exists_mem_length_of_isPruned hT.isPruned hs
    (maxSplitLevel T n)
    (hs_le_n.trans ((by omega : n ≤ 2 * n).trans (two_mul_le_maxSplitLevel hT n)))
  by_cases hs'S : s' ∈ S
  · have hT_ge := forall_le_splittingPredCount_of_length_eq_maxSplitLevel hT n s' hs'T hs'_len
    have hS_lt := splittingPredCount_lt_of_lt_minSplitLevel hs'S (hs'_len ▸ hn_lt)
    have hS_mono := splittingPredCount_mono_prefix (T := S) hss'
    have hT_mono := splittingPredCount_mono_prefix (T := T) hss'
    have hdiff_lt : splittingPredCount S s' - splittingPredCount S s <
        splittingPredCount T s' - splittingPredCount T s := by omega
    have hex : ∃ k : ℕ, s.length ≤ k ∧ k < s'.length ∧
        IsSplittingNode T (s'.take k) ∧ ¬ IsSplittingNode S (s'.take k) := by
      by_contra! hall; exact hdiff_lt.not_ge (splittingPredCount_diff_le_of_prefix hss' hall)
    obtain ⟨k, hsk, hk_len, ⟨_, a, b, hab, haT, hbT⟩, hnotS⟩ := hex
    let t := s'.take k
    have hst : s <+: t := prefix_of_prefix_of_length_le hss' (s'.take_prefix k)
      (by dsimp [t]; rw [List.length_take]; exact le_min hsk hss'.length_le)
    have htS : t ∈ S := mem_of_prefix (s'.take_prefix k) hs'S
    by_cases haS : t ++ [a] ∈ S
    · exact (fun hbS ↦ hnotS ⟨htS, a, b, hab, haS, hbS⟩)
        (hsub ⟨hbT, Or.inr (hst.trans (List.prefix_append t [b]))⟩)
    · exact haS (hsub ⟨haT, Or.inr (hst.trans (List.prefix_append t [a]))⟩)
  · exact hs'S (hsub ⟨hs'T, Or.inr hss'⟩)

/-- Minimal splitting extension of `u` in `T` (or `u` if none exists). -/
noncomputable def minSplitExt (T : tree (ZMod 2)) (u : List (ZMod 2)) : List (ZMod 2) :=
  by classical exact
    if h : ∃ v : List (ZMod 2), u <+: v ∧ IsSplittingNode T v then
      let hex : ∃ k : ℕ, ∃ v : List (ZMod 2),
          v.length = k ∧ u <+: v ∧ IsSplittingNode T v :=
        let ⟨v, hv⟩ := h; ⟨v.length, v, rfl, hv⟩
      (Nat.find_spec hex).choose
    else u

private lemma minSplitExt_spec {T : tree (ZMod 2)} (hT : IsSacksTree T) {u : List (ZMod 2)}
    (hu : u ∈ T) :
    u <+: minSplitExt T u ∧ IsSplittingNode T (minSplitExt T u) ∧
      ∀ w : List (ZMod 2), u <+: w → w.length < (minSplitExt T u).length →
        ¬ IsSplittingNode T w := by
  classical
  have h : ∃ v : List (ZMod 2), u <+: v ∧ IsSplittingNode T v := hT.exists_isSplittingNode hu
  have hex : ∃ k : ℕ, ∃ v : List (ZMod 2),
      v.length = k ∧ u <+: v ∧ IsSplittingNode T v :=
    let ⟨v, hv⟩ := h; ⟨v.length, v, rfl, hv⟩
  have hdef : minSplitExt T u = (Nat.find_spec hex).choose := by
    simp only [minSplitExt, h, ↓reduceDIte]
  have hspec := (Nat.find_spec hex).choose_spec; rw [← hdef] at hspec
  exact ⟨hspec.2.1, hspec.2.2, fun w huw hwlen hwsplit ↦
    Nat.find_min hex (hspec.1 ▸ hwlen) ⟨w, rfl, huw, hwsplit⟩⟩

private lemma zmod2_mem_pair {a b c : ZMod 2} (hab : a ≠ b) : c = a ∨ c = b := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 c with rfl | rfl <;> rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hab

/-- Canonical binary embedding of finite codes `w : List (ZMod 2)` onto splitting nodes of `T`. -/
noncomputable def splitEmbed (T : tree (ZMod 2)) (w : List (ZMod 2)) : List (ZMod 2) :=
  w.foldl (fun v c ↦ minSplitExt T (v ++ [c])) (minSplitExt T [])

lemma splitEmbed_def (T : tree (ZMod 2)) (w : List (ZMod 2)) :
    splitEmbed T w = w.foldl (fun v c ↦ minSplitExt T (v ++ [c])) (minSplitExt T []) := rfl

lemma splitEmbed_nil (T : tree (ZMod 2)) : splitEmbed T [] = minSplitExt T [] := rfl

@[simp]
lemma splitEmbed_append_singleton (T : tree (ZMod 2)) (w : List (ZMod 2)) (c : ZMod 2) :
    splitEmbed T (w ++ [c]) = minSplitExt T (splitEmbed T w ++ [c]) := by
  simp [splitEmbed]

private lemma splitEmbed_props {T : tree (ZMod 2)} (hT : IsSacksTree T) :
    (∀ w, IsSplittingNode T (splitEmbed T w)) ∧
    (∀ w c, splitEmbed T w ++ [c] <+: splitEmbed T (w ++ [c])) := by
  have hsp : ∀ w, IsSplittingNode T (splitEmbed T w) := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => exact (minSplitExt_spec hT hT.nil_mem).2.1
    | append_singleton w c ih =>
      simp only [splitEmbed, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨_, a, b, hab, ha, hb⟩ := ih
      have hmem : splitEmbed T w ++ [c] ∈ T := by
        rcases zmod2_mem_pair (c := c) hab with rfl | rfl <;> assumption
      exact (minSplitExt_spec hT hmem).2.1
  refine ⟨hsp, fun w c ↦ ?_⟩
  simp only [splitEmbed, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨_, a, b, hab, ha, hb⟩ := hsp w
  have hmem : splitEmbed T w ++ [c] ∈ T := by
    rcases zmod2_mem_pair (c := c) hab with rfl | rfl <;> assumption
  exact (minSplitExt_spec hT hmem).1

private lemma splitEmbed_mono_prefix {T : tree (ZMod 2)} (hT : IsSacksTree T)
    {w₁ w₂ : List (ZMod 2)} (h : w₁ <+: w₂) : splitEmbed T w₁ <+: splitEmbed T w₂ := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r c ih =>
    rw [← List.append_assoc]
    exact ih.trans ((List.prefix_append _ [c]).trans ((splitEmbed_props hT).2 _ c))

private lemma splitEmbed_prefix_iff {T : tree (ZMod 2)} (hT : IsSacksTree T)
    {w₁ w₂ : List (ZMod 2)} : splitEmbed T w₁ <+: splitEmbed T w₂ ↔ w₁ <+: w₂ := by
  refine ⟨fun h ↦ ?_, splitEmbed_mono_prefix hT⟩; by_contra hnot
  by_cases hdiff : ∃ k : ℕ, ∃ _ : k < w₁.length, ∃ _ : k < w₂.length, w₁[k] ≠ w₂[k]
  · classical
    let k := Nat.find hdiff; obtain ⟨hk₁, hk₂, hk_ne⟩ := Nat.find_spec hdiff
    let u := w₁.take k
    have htake : u = w₂.take k := List.ext_getElem
      (by dsimp [u]; rw [List.length_take, List.length_take, min_eq_left hk₁.le,
        min_eq_left hk₂.le]) fun i hi _ ↦ by
        have hik : i < k := by dsimp [u] at hi; rw [List.length_take] at hi; omega
        rw [List.getElem_take, List.getElem_take]; by_contra hne
        exact Nat.find_min hdiff hik ⟨lt_trans hik hk₁, lt_trans hik hk₂, hne⟩
    have hu₁ : u ++ [w₁[k]] <+: w₁ := by
      simpa [u, List.take_add_one, hk₁] using w₁.take_prefix (k + 1)
    have hu₂ : u ++ [w₂[k]] <+: w₂ := by
      simpa [htake, List.take_add_one, hk₂] using w₂.take_prefix (k + 1)
    have hp₁ := ((splitEmbed_props hT).2 u w₁[k]).trans ((splitEmbed_mono_prefix hT hu₁).trans h)
    have hp₂ := ((splitEmbed_props hT).2 u w₂[k]).trans (splitEmbed_mono_prefix hT hu₂)
    have heq1 : (splitEmbed T w₂)[(splitEmbed T u).length]'(by
        have := hp₁.length_le
        simp only [List.length_append, List.length_singleton] at this; omega) =
        w₁[k] := by rw [← hp₁.getElem (by simp)]; simp
    have heq2 : (splitEmbed T w₂)[(splitEmbed T u).length]'(by
        have := hp₂.length_le
        simp only [List.length_append, List.length_singleton] at this; omega) =
        w₂[k] := by rw [← hp₂.getElem (by simp)]; simp
    exact hk_ne (heq1.symm.trans heq2)
  · have hlt : w₂.length < w₁.length := by
      by_contra! hle; apply hnot; rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp [hle]) fun i hi _ ↦ ?_
      rw [List.getElem_take]; by_contra hne; exact hdiff ⟨i, hi, lt_of_lt_of_le hi hle, hne⟩
    have hw₂₁ : w₂ <+: w₁ := List.prefix_iff_eq_take.mpr
      (List.ext_getElem (by simp [hlt.le]) fun i hi _ ↦ by
        rw [List.getElem_take]; by_contra hne
        exact hdiff ⟨i, lt_of_lt_of_le hi hlt.le, hi, fun h ↦ hne h.symm⟩)
    have hstep : w₂ ++ [w₁[w₂.length]] <+: w₁ := by
      rw [List.prefix_iff_eq_take] at hw₂₁ ⊢
      rw [List.length_append, List.length_singleton, List.take_add_one,
        List.getElem?_eq_getElem hlt, ← hw₂₁]; simp
    have hlen_lt := ((splitEmbed_props hT).2 w₂ w₁[w₂.length]).length_le
    have hlen_le := (splitEmbed_mono_prefix hT hstep).length_le
    have hlen_h := h.length_le
    simp only [List.length_append, List.length_singleton] at hlen_lt; omega

private lemma splitEmbed_take_isSplittingNode {T : tree (ZMod 2)} (hT : IsSacksTree T)
    (w : List (ZMod 2)) {L : ℕ} (hL : L ≤ (splitEmbed T w).length)
    (hsplit : IsSplittingNode T ((splitEmbed T w).take L)) :
    ∃ j ≤ w.length, L = (splitEmbed T (w.take j)).length := by
  induction w using List.reverseRecOn generalizing L with
  | nil =>
    have hmin := (minSplitExt_spec hT hT.nil_mem).2.2 ((splitEmbed T []).take L) List.nil_prefix
    by_cases hlt : L < (splitEmbed T []).length
    · exact False.elim (hmin (by rw [List.length_take_of_le hlt.le]; exact hlt) hsplit)
    · exact ⟨0, le_rfl, by simp; omega⟩
  | append_singleton w c ih =>
    rcases le_or_gt L (splitEmbed T w).length with hle | hgt
    · have htake : (splitEmbed T (w ++ [c])).take L = (splitEmbed T w).take L := by
        obtain ⟨r, hr⟩ := (List.prefix_append (splitEmbed T w) [c]).trans
          ((splitEmbed_props hT).2 w c)
        rw [← hr, List.take_append_of_le_length hle]
      obtain ⟨j, hj, rfl⟩ := ih hle (htake ▸ hsplit)
      exact ⟨j, hj.trans (by simp), by rw [List.take_append_of_le_length hj]⟩
    · rcases eq_or_lt_of_le hL with rfl | hlt
      · exact ⟨w.length + 1, by simp, by rw [List.take_of_length_le (by simp)]⟩
      · exfalso
        have hpref := (splitEmbed_props hT).2 w c
        have hmem : splitEmbed T w ++ [c] ∈ T :=
          mem_of_prefix hpref ((splitEmbed_props hT).1 _).mem
        have hsub : splitEmbed T w ++ [c] <+: (splitEmbed T (w ++ [c])).take L :=
          prefix_of_prefix_of_length_le hpref (List.take_prefix L _) (by
            rw [List.length_take_of_le hL]; simp only [List.length_append, List.length_singleton]
            omega)
        have hlen : ((splitEmbed T (w ++ [c])).take L).length <
            (minSplitExt T (splitEmbed T w ++ [c])).length := by
          have : splitEmbed T (w ++ [c]) = minSplitExt T (splitEmbed T w ++ [c]) := by
            simp [splitEmbed]
          rw [← this, List.length_take_of_le hlt.le]; exact hlt
        exact (minSplitExt_spec hT hmem).2.2 _ hsub hlen hsplit

/-- **Canonical even-coordinate pinned subtree** of a Sacks tree `T : Descriptive.tree (ZMod 2)`
parameterized by `f : ℕ → ZMod 2`. -/
noncomputable def evenPinnedSubtree (T : tree (ZMod 2)) (f : ℕ → ZMod 2) : tree (ZMod 2) :=
  by classical exact
    if IsSacksTree T then
      { val := {u : List (ZMod 2) |
          ∃ w : List (ZMod 2), (∀ i (hi : i < w.length), Even i → w[i] = f (i / 2)) ∧
            u <+: splitEmbed T w}
        property := fun u a hmem ↦ by
          rcases hmem with ⟨w, hw, hua⟩
          exact ⟨w, hw, (List.prefix_append u [a]).trans hua⟩ }
    else ⊥

@[simp, grind =]
lemma mem_evenPinnedSubtree_iff {T : tree (ZMod 2)} {f : ℕ → ZMod 2} {u : List (ZMod 2)} :
    u ∈ evenPinnedSubtree T f ↔ IsSacksTree T ∧
      ∃ w : List (ZMod 2), (∀ i (hi : i < w.length), Even i → w[i] = f (i / 2)) ∧
        u <+: splitEmbed T w := by
  classical
  dsimp only [evenPinnedSubtree]; split_ifs with hT
  · exact ⟨fun h ↦ ⟨hT, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ False.elim h, fun h ↦ absurd h.1 hT⟩

/-- Every even-coordinate pinned subtree `evenPinnedSubtree T f` is a subtree of `T`. -/
theorem evenPinnedSubtree_le (T : tree (ZMod 2)) (f : ℕ → ZMod 2) :
    evenPinnedSubtree T f ≤ T := fun _ hu ↦ by
  obtain ⟨hT, w, -, huw⟩ := mem_evenPinnedSubtree_iff.mp hu
  exact mem_of_prefix huw ((splitEmbed_props hT).1 w).mem

/-- The even-coordinate pinned subtree `evenPinnedSubtree T f` of any Sacks tree `T` on `ZMod 2` is
a Sacks tree. -/
theorem IsSacksTree.evenPinnedSubtree {T : tree (ZMod 2)} (hT : IsSacksTree T)
    (f : ℕ → ZMod 2) : IsSacksTree (Tree.evenPinnedSubtree T f) := by
  rw [isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode]
  refine ⟨mem_evenPinnedSubtree_iff.mpr
      ⟨hT, [], fun _ hi _ ↦ absurd hi (Nat.not_lt_zero _), List.nil_prefix⟩,
    fun u hu ↦ ?_⟩
  obtain ⟨-, w, hw, huw⟩ := mem_evenPinnedSubtree_iff.mp hu
  let w' : List (ZMod 2) := by classical exact if Even w.length then w ++ [f (w.length / 2)] else w
  have hw' : ∀ i (hi : i < w'.length), Even i → w'[i] = f (i / 2) := by
    dsimp only [w']; split_ifs with heven
    · intro i hi hieven; simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simpa [List.getElem_append_left hlt] using hw i hlt hieven
      · simp
    · exact hw
  have hw'_odd : ¬ Even w'.length := by
    dsimp only [w']; split_ifs with heven
    · simp only [List.length_append, List.length_singleton]
      exact Nat.not_even_iff_odd.mpr (Even.add_one heven)
    · exact heven
  have hw'_ext (c : ZMod 2) :
      ∀ i (hi : i < (w' ++ [c]).length), Even i → (w' ++ [c])[i] = f (i / 2) := fun i hi hev ↦ by
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hw' i hlt hev
    · exact absurd hev hw'_odd
  have hww' : w <+: w' := by
    dsimp only [w']; split_ifs; exacts [List.prefix_append w _, List.prefix_refl w]
  exact ⟨splitEmbed T w', huw.trans (splitEmbed_mono_prefix hT hww'),
    mem_evenPinnedSubtree_iff.mpr ⟨hT, w', hw', List.prefix_refl _⟩, 0, 1, by decide,
    mem_evenPinnedSubtree_iff.mpr ⟨hT, w' ++ [0], hw'_ext 0, (splitEmbed_props hT).2 w' 0⟩,
    mem_evenPinnedSubtree_iff.mpr ⟨hT, w' ++ [1], hw'_ext 1, (splitEmbed_props hT).2 w' 1⟩⟩

/-- Length of the `m`-th (`0`-indexed) splitting prefix `seqPrefix y L` of `y` in `T`. -/
noncomputable def nthSplitLen (T : tree (ZMod 2)) (y : ℕ → ZMod 2) : ℕ → ℕ
  | 0 => sInf {L : ℕ | IsSplittingNode T (seqPrefix y L)}
  | m + 1 => sInf {L : ℕ | nthSplitLen T y m < L ∧ IsSplittingNode T (seqPrefix y L)}

@[simp]
lemma nthSplitLen_zero (T : tree (ZMod 2)) (y : ℕ → ZMod 2) :
    nthSplitLen T y 0 = sInf {L : ℕ | IsSplittingNode T (seqPrefix y L)} := rfl

@[simp]
lemma nthSplitLen_succ (T : tree (ZMod 2)) (y : ℕ → ZMod 2) (m : ℕ) :
    nthSplitLen T y (m + 1) =
      sInf {L : ℕ | nthSplitLen T y m < L ∧ IsSplittingNode T (seqPrefix y L)} := rfl

/-- **Explicit recovery of `f` from any branch `y ∈ body (evenPinnedSubtree T f)` and `T`**:
evaluating `y` at `nthSplitLen T y (2 * k)` recovers `f k`. -/
theorem recover_evenPinnedSubtree {T : tree (ZMod 2)} {f : ℕ → ZMod 2} {y : ℕ → ZMod 2}
    (hy : y ∈ PaperLib.SetTheory.Descriptive.body (evenPinnedSubtree T f)) (k : ℕ) : y
      (nthSplitLen T y (2 * k)) = f k := by
  let Pinned (w : List (ZMod 2)) : Prop := ∀ i (hi : i < w.length), Even i → w[i] = f (i / 2)
  have hT : IsSacksTree T := (mem_evenPinnedSubtree_iff.mp (hy 0)).1
  have hymem (n : ℕ) : ∃ w : List (ZMod 2), Pinned w ∧ seqPrefix y n <+: splitEmbed T w :=
    (mem_evenPinnedSubtree_iff.mp (hy n)).2
  let z : ℕ → ZMod 2 := fun j ↦ y (nthSplitLen T y j)
  have hinv : ∀ m : ℕ, Pinned (seqPrefix z m) ∧
      nthSplitLen T y m = (splitEmbed T (seqPrefix z m)).length ∧
      seqPrefix y (nthSplitLen T y m) = splitEmbed T (seqPrefix z m) := by
    intro m; induction m with
    | zero =>
      let L₀ := (splitEmbed T []).length
      obtain ⟨w, -, hpref⟩ := hymem (L₀ + 1)
      have hyL₀ : seqPrefix y L₀ = splitEmbed T [] := eq_of_prefix_of_prefix_of_length_eq
        ((seqPrefix_prefix_of_le y (Nat.le_succ L₀)).trans hpref)
        (splitEmbed_mono_prefix hT w.nil_prefix) (by simp [L₀])
      have hmin : nthSplitLen T y 0 = L₀ := by
        refine le_antisymm (Nat.sInf_le (show IsSplittingNode T (seqPrefix y L₀) from
            hyL₀ ▸ (splitEmbed_props hT).1 []))
          (le_csInf ⟨L₀, show IsSplittingNode T (seqPrefix y L₀) from
            hyL₀ ▸ (splitEmbed_props hT).1 []⟩ fun L hL ↦ ?_)
        by_contra! hlt
        have htake : seqPrefix y L = (splitEmbed T []).take L := by
          rw [← hyL₀, List.prefix_iff_eq_take.mp (seqPrefix_prefix_of_le y hlt.le)]; simp [L₀]
        obtain ⟨j, hj0, hlen⟩ := splitEmbed_take_isSplittingNode hT [] hlt.le (htake ▸ hL)
        cases Nat.eq_zero_of_le_zero hj0; simp [L₀] at hlt hlen; omega
      exact ⟨fun _ hi _ ↦ absurd hi (by simp), hmin, hmin ▸ hyL₀⟩
    | succ m ih =>
      obtain ⟨-, hlen_m, hseq_m⟩ := ih
      let wm := seqPrefix z m
      have hlen_wm : nthSplitLen T y m = (splitEmbed T wm).length := hlen_m
      let M := max (splitEmbed T (wm ++ [0])).length (splitEmbed T (wm ++ [1])).length
      have hL₁_le_M : (splitEmbed T wm).length + 1 ≤ M := by
        have h0 := ((splitEmbed_props hT).2 wm 0).length_le
        simp only [List.length_append, List.length_singleton] at h0
        exact h0.trans (le_max_left _ _)
      obtain ⟨w', hw', hpref'⟩ := hymem M
      have hm_le_M : nthSplitLen T y m ≤ M := by
        rw [hlen_wm]; exact (Nat.le_succ _).trans hL₁_le_M
      have hwm_w' : wm <+: w' := (splitEmbed_prefix_iff hT).mp
        (hseq_m ▸ (seqPrefix_prefix_of_le y hm_le_M).trans hpref')
      have hlt_w' : wm.length < w'.length := by
        by_contra! hle
        have heq := hwm_w'.eq_of_length (le_antisymm hwm_w'.length_le hle)
        have := hpref'.length_le; rw [length_seqPrefix, ← heq] at this; omega
      let c := w'[wm.length]
      have hwc' : wm ++ [c] <+: w' := by
        rw [List.prefix_iff_eq_take] at hwm_w' ⊢
        rw [List.length_append, List.length_singleton, List.take_add_one,
          List.getElem?_eq_getElem hlt_w', ← hwm_w']; rfl
      have hL₂_le_M : (splitEmbed T (wm ++ [c])).length ≤ M := by
        have hc01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hc01 c with hc0 | hc1
        · rw [hc0]; exact le_max_left _ _
        · rw [hc1]; exact le_max_right _ _
      have hy_at : y (nthSplitLen T y m) = c := by
        have hp_w' := ((splitEmbed_props hT).2 wm c).trans (splitEmbed_mono_prefix hT hwc')
        have h1 : (splitEmbed T wm ++ [c])[(splitEmbed T wm).length]'(by simp) =
            (splitEmbed T w')[(splitEmbed T wm).length]'(by
              have := hp_w'.length_le
              simp only [List.length_append, List.length_singleton] at this; omega) :=
          hp_w'.getElem (by simp)
        have h2 := ((seqPrefix_prefix_of_le y hL₁_le_M).trans hpref').getElem
          (i := (splitEmbed T wm).length) (by simp only [length_seqPrefix]; omega)
        simp only [getElem_seqPrefix] at h2; rw [hlen_wm, h2, ← h1]; simp
      have hwm_succ : seqPrefix z (m + 1) = wm ++ [c] := by
        rw [seqPrefix_succ]; simp [wm, z, hy_at]
      have hw_succ_mem : Pinned (seqPrefix z (m + 1)) := by
        rw [hwm_succ]; exact fun i hi hev ↦ by
          rw [hwc'.getElem hi]; exact hw' i (lt_of_lt_of_le hi hwc'.length_le) hev
      let L₂ := (splitEmbed T (wm ++ [c])).length
      have hyL₂ : seqPrefix y L₂ = splitEmbed T (wm ++ [c]) :=
        eq_of_prefix_of_prefix_of_length_eq ((seqPrefix_prefix_of_le y hL₂_le_M).trans hpref')
          (splitEmbed_mono_prefix hT hwc') (by simp [L₂])
      have hL_lt : nthSplitLen T y m < L₂ := by
        have h0 := ((splitEmbed_props hT).2 wm c).length_le
        simp only [List.length_append, List.length_singleton] at h0; rwa [hlen_wm]
      have hsplit_L₂ : nthSplitLen T y m < L₂ ∧ IsSplittingNode T (seqPrefix y L₂) :=
        ⟨hL_lt, by rw [hyL₂]; exact (splitEmbed_props hT).1 (wm ++ [c])⟩
      have hmin : nthSplitLen T y (m + 1) = L₂ := by
        refine le_antisymm (Nat.sInf_le hsplit_L₂)
          (le_csInf ⟨L₂, hsplit_L₂⟩ fun L ⟨hLm, hL⟩ ↦ ?_)
        by_contra! hlt
        have htake : seqPrefix y L = (splitEmbed T (wm ++ [c])).take L := by
          rw [← hyL₂, List.prefix_iff_eq_take.mp (seqPrefix_prefix_of_le y hlt.le)]; simp [L₂]
        obtain ⟨j, hj, hlen⟩ :=
          splitEmbed_take_isSplittingNode hT (wm ++ [c]) hlt.le (htake ▸ hL)
        rcases eq_or_lt_of_le hj with rfl | hj_lt
        · rw [List.take_length] at hlen; exact absurd hlen hlt.ne
        · have hj_le : j ≤ wm.length := by
            simp only [List.length_append, List.length_singleton] at hj_lt; omega
          have hle_m : (splitEmbed T ((wm ++ [c]).take j)).length ≤ (splitEmbed T wm).length := by
            rw [List.take_append_of_le_length hj_le]
            exact (splitEmbed_mono_prefix hT (wm.take_prefix j)).length_le
          rw [hlen_wm] at hLm; omega
      exact ⟨hw_succ_mem, hmin.trans (by rw [hwm_succ]), hmin ▸ hwm_succ ▸ hyL₂⟩
  simpa [z] using (hinv (2 * k + 1)).1 (2 * k) (by simp) (even_two_mul k)

end NowhereDenseAndPinned

section Witnesses

/-- Positive `[Nontrivial]` witness: on `ZMod 2`, the full binary tree `⊤ : tree (ZMod 2)` is a
Sacks tree. -/
theorem isSacksTree_top_zmod2 : IsSacksTree (⊤ : tree (ZMod 2)) :=
  isSacksTree_top

/-- Negative `[Nontrivial]` witness: on `ZMod 2`, `prefixTree {(fun _ ↦ (0 : ZMod 2))}` is
nonempty and pruned, yet is not a Sacks tree. -/
theorem not_isSacksTree_prefixTree_singleton_zmod2 :
    [] ∈ prefixTree {(fun _ ↦ (0 : ZMod 2))} ∧
      IsPruned (prefixTree {(fun _ ↦ (0 : ZMod 2))}) ∧
      ¬ IsSacksTree (prefixTree {(fun _ ↦ (0 : ZMod 2))}) := by
  refine ⟨⟨fun _ ↦ 0, rfl, 0, by simp⟩, isPruned_prefixTree _, fun hSacks ↦ ?_⟩
  obtain ⟨v, -, _, a, b, hab, ⟨x, hx0, n, hxn⟩, ⟨y, hy0, m, hym⟩⟩ :=
    hSacks.exists_isSplittingNode (u := []) ⟨fun _ ↦ 0, rfl, 0, by simp⟩
  have hlen : (v ++ [a]).length = (v ++ [b]).length := by simp
  rw [← hxn, ← hym] at hlen; have hmn : n = m := by simpa using hlen
  subst hmn; subst hx0; subst hy0; exact hab (by simpa using hxn.symm.trans hym)

/-- Non-tautology `[Nontrivial]` witness for `IsSomewhereDenseIn` and `IsNowhereDenseIn` on
`tree (ZMod 2)`. -/
theorem isSomewhereDenseIn_top_and_isNowhereDenseIn_cones_zmod2 :
    IsSomewhereDenseIn (⊤ : tree (ZMod 2)) ⊤ ∧
      IsNowhereDenseIn (coneSubtree (⊤ : tree (ZMod 2)) [1])
        (coneSubtree (⊤ : tree (ZMod 2)) [0]) := by
  refine ⟨⟨[], trivial, fun _ _ ↦ trivial⟩, fun s hs hle ↦ ?_⟩
  have hs0 : s ∈ coneSubtree (⊤ : tree (ZMod 2)) [0] := hs
  rcases hs0.2 with hpref | hpref
  · have h0 : [(0 : ZMod 2)] ∈ coneSubtree (coneSubtree (⊤ : tree (ZMod 2)) [0]) s :=
      ⟨⟨trivial, Or.inr (List.prefix_refl _)⟩, Or.inr hpref⟩
    rcases (hle h0).2 with h1 | h1 <;> simp at h1
  · rcases (hle ⟨hs, Or.inr (List.prefix_refl s)⟩).2 with h1 | h1
    · have : [(0 : ZMod 2)] <+: [1] := hpref.trans h1; simp at this
    · have hlen := hpref.length_le; have h1len := h1.length_le
      have hget : s[0]'(by simp at hlen; omega) = (0 : ZMod 2) := by
        simpa using (hpref.getElem (i := 0) (by simp)).symm
      have hget1 : s[0]'(by simp at h1len; omega) = (1 : ZMod 2) := by
        simpa using (h1.getElem (i := 0) (by simp)).symm
      exact absurd (hget.symm.trans hget1) (by decide)

end Witnesses

end Descriptive.Tree
