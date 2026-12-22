module
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff
/-!
# Pruned-Tree Games, $k$-Coverings, and Inverse Limits

Infrastructure for Martin's 1985 proof of Borel determinacy via tree coverings (Kechris §20.B):
1. **Pruned game trees and subtree strategies**: `Descriptive.PrunedTree`,
   `Descriptive.StrategyOne`, `Descriptive.StrategyTwo`, and the full Baire tree
   `Descriptive.baireTree` (staying strictly in `Type 0` across iterated powersets and countable
   inverse limits).
2. **Tree-intrinsic topology**: `Descriptive.IsOpenIn`, `Descriptive.IsClosedIn`, and
   `Descriptive.IsClopenIn` on the body `Tree.body T.tree`, avoiding ambient `TopologicalSpace`
   instances on arbitrary alphabets.
3. **$k$-coverings and inverse limits**: `Descriptive.Covering`, identity/monotonicity/composition,
   and `Descriptive.exists_invLimCovering` constructing the inverse limit of a sequence of
   `(k + n)`-coverings.
4. **Open determinacy on pruned trees**: `Descriptive.isDetermined_of_isOpenIn` deduced directly
   from `IsOpenBooleanComb.isDetermined` in `GaleStewart`, together with the bridge
   `Descriptive.isDetermined_of_baireTree` back to `Descriptive.IsDetermined`.

## Main declarations
* `Descriptive.PrunedTree`, `Descriptive.baireTree`, `Descriptive.StrategyOne`,
  `Descriptive.StrategyTwo`, `Descriptive.IsOpenIn`, `Descriptive.IsClosedIn`,
  `Descriptive.IsClopenIn`, `Descriptive.IsClosedIn.eq_body_prefixTree`.
* `Descriptive.Covering`, `Descriptive.Covering.id`, `Descriptive.Covering.mono`,
  `Descriptive.Covering.comp`, `Descriptive.Covering.determinacy`, `Descriptive.invLimTree`,
  `Descriptive.invLimProj`, `Descriptive.exists_invLimCovering`.
* `Descriptive.isDeterminedIn_of_isDetermined_extension`, `Descriptive.isDetermined_of_isOpenIn`,
  `Descriptive.isDetermined_of_baireTree`.
-/

public section

open Function PiNat Set TopologicalSpace Topology

namespace Descriptive

section PrunedTreesAndStrategies

/-- A nonempty pruned descriptive tree whose alphabet lives in `Type 0`. Staying in `Type 0`
allows arbitrary iterated powerset constructions and countable inverse limits without universe
blowup. -/
structure PrunedTree : Type 1 where
  /-- Alphabet of moves (in `Type 0`). -/
  Alpha : Type 0
  /-- Underlying descriptive tree on `Alpha`. -/
  tree : Descriptive.tree Alpha
  pruned : Tree.IsPruned tree
  nonempty : [] ∈ tree

/-- The full Baire tree `⊤ : Descriptive.tree ℕ`. -/
abbrev baireTree : PrunedTree where
  Alpha := ℕ
  tree := ⊤
  pruned := Tree.isPruned_top
  nonempty := trivial

/-- A deterministic strategy for Player I on a pruned tree `T`, represented as a subtree `σ ≤ T`
with a unique legal extension at every even-length node and all legal `T`-extensions at every
odd-length node. -/
@[ext]
structure StrategyOne (T : PrunedTree) : Type 0 where
  /-- Underlying subtree of positions consistent with the strategy. -/
  tree : Descriptive.tree T.Alpha
  sub : tree ≤ T.tree
  nonempty : [] ∈ tree
  even_unique :
    ∀ ⦃u : List T.Alpha⦄, u ∈ tree → Even u.length → ∃! a : T.Alpha, u ++ [a] ∈ tree
  odd_all :
    ∀ ⦃u : List T.Alpha⦄, u ∈ tree → Odd u.length →
      ∀ a : T.Alpha, u ++ [a] ∈ T.tree → u ++ [a] ∈ tree

/-- A deterministic strategy for Player II on a pruned tree `T`, represented as a subtree `τ ≤ T`
with all legal `T`-extensions at every even-length node and a unique legal extension at every
odd-length node. -/
@[ext]
structure StrategyTwo (T : PrunedTree) : Type 0 where
  /-- Underlying subtree of positions consistent with the strategy. -/
  tree : Descriptive.tree T.Alpha
  sub : tree ≤ T.tree
  nonempty : [] ∈ tree
  even_all :
    ∀ ⦃u : List T.Alpha⦄, u ∈ tree → Even u.length →
      ∀ a : T.Alpha, u ++ [a] ∈ T.tree → u ++ [a] ∈ tree
  odd_unique :
    ∀ ⦃u : List T.Alpha⦄, u ∈ tree → Odd u.length → ∃! a : T.Alpha, u ++ [a] ∈ tree

/-- Every Player I strategy on a pruned tree is itself pruned. -/
lemma StrategyOne.isPruned {T : PrunedTree} (σ : StrategyOne T) : Tree.IsPruned σ.tree := by
  intro u hu
  rcases Nat.even_or_odd u.length with he | ho
  · obtain ⟨a, ha, _⟩ := σ.even_unique hu he
    exact ⟨a, ha⟩
  · obtain ⟨a, ha⟩ := T.pruned (σ.sub hu)
    exact ⟨a, σ.odd_all hu ho a ha⟩

/-- Every Player II strategy on a pruned tree is itself pruned. -/
lemma StrategyTwo.isPruned {T : PrunedTree} (τ : StrategyTwo T) : Tree.IsPruned τ.tree := by
  intro u hu
  rcases Nat.even_or_odd u.length with he | ho
  · obtain ⟨a, ha⟩ := T.pruned (τ.sub hu)
    exact ⟨a, τ.even_all hu he a ha⟩
  · obtain ⟨a, ha, _⟩ := τ.odd_unique hu ho
    exact ⟨a, ha⟩

/-- Tree-intrinsic openness of `A ⊆ (ℕ → T.Alpha)` relative to `Tree.body T.tree`. -/
@[expose]
def IsOpenIn (T : PrunedTree) (A : Set (ℕ → T.Alpha)) : Prop :=
  ∀ x ∈ PaperLib.SetTheory.Descriptive.body T.tree, x ∈ A →
    ∃ n : ℕ, ∀ y ∈ PaperLib.SetTheory.Descriptive.body T.tree, seqPrefix y n = seqPrefix x n → y ∈ A

/-- Tree-intrinsic closedness of `A ⊆ (ℕ → T.Alpha)` relative to `Tree.body T.tree`. -/
@[expose]
def IsClosedIn (T : PrunedTree) (A : Set (ℕ → T.Alpha)) : Prop :=
  IsOpenIn T Aᶜ

/-- Tree-intrinsic clopenness of `A ⊆ (ℕ → T.Alpha)` relative to `Tree.body T.tree`. -/
@[expose]
def IsClopenIn (T : PrunedTree) (A : Set (ℕ → T.Alpha)) : Prop :=
  IsOpenIn T A ∧ IsClosedIn T A

@[simp] lemma isClosedIn_compl_iff {T : PrunedTree} {A : Set (ℕ → T.Alpha)} :
    IsClosedIn T Aᶜ ↔ IsOpenIn T A := by
  simp [IsClosedIn]

@[simp] lemma isClopenIn_compl_iff {T : PrunedTree} {A : Set (ℕ → T.Alpha)} :
    IsClopenIn T Aᶜ ↔ IsClopenIn T A := by
  simp [IsClopenIn, IsClosedIn, and_comm]

/-- Arbitrary unions of tree-intrinsically open sets are tree-intrinsically open. -/
lemma isOpenIn_iUnion {T : PrunedTree} {ι : Sort*} {F : ι → Set (ℕ → T.Alpha)}
    (hF : ∀ i, IsOpenIn T (F i)) : IsOpenIn T (⋃ i, F i) := by
  intro x hxT hxU
  rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
  obtain ⟨n, hn⟩ := hF i x hxT hxi
  exact ⟨n, fun y hyT hpref ↦ mem_iUnion.mpr ⟨i, hn y hyT hpref⟩⟩

/-- Every open subset of Baire space `ℕ → ℕ` is tree-intrinsically open on `baireTree`. -/
lemma isOpenIn_of_isOpen_baire {A : Set (ℕ → ℕ)} (hA : IsOpen A) : IsOpenIn baireTree A := by
  intro x _ hxA
  obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hA hxA
  exact ⟨n, fun y _ hpref ↦
    hn (mem_wordCylinder_iff_seqPrefix_eq.mpr (by rw [length_seqPrefix]; exact hpref))⟩

/-- A subset that is `IsClosedIn T` coincides on `Tree.body T.tree` with the body of its prefix
tree. -/
lemma IsClosedIn.eq_body_prefixTree {T : PrunedTree} {A : Set (ℕ → T.Alpha)}
    (hA : IsClosedIn T A) :
    PaperLib.SetTheory.Descriptive.body T.tree ∩ A = PaperLib.SetTheory.Descriptive.body
      (Tree.prefixTree (PaperLib.SetTheory.Descriptive.body T.tree ∩ A)) := by
  refine Subset.antisymm (Tree.subset_body_prefixTree _) fun x hx ↦ ?_
  have hsub : Tree.prefixTree (PaperLib.SetTheory.Descriptive.body T.tree ∩ A) ≤ T.tree :=
    Tree.prefixTree_le_iff_subset_body.mpr inter_subset_left
  have
    hxT : x ∈ PaperLib.SetTheory.Descriptive.body T.tree := PaperLib.SetTheory.Descriptive.body_mono
    hsub hx
  refine ⟨hxT, ?_⟩
  by_contra hxA
  obtain ⟨n, hn⟩ := hA x hxT hxA
  obtain ⟨y, ⟨hyT, hyA⟩, hpref⟩ := Tree.mem_prefixTree_iff_length.mp (hx n)
  rw [length_seqPrefix] at hpref
  exact hn y hyT hpref hyA

end PrunedTreesAndStrategies

section Coverings

/-- A letter-by-letter `k`-covering of a pruned tree `T₀` by a pruned tree `T₁` (Kechris Def. 20.4):
`List.map proj` maps `T₁` into `T₀`, restricts to a bijection on nodes of length `≤ 2 * k`, and
is equipped with strategy-pushforward maps `pushOne` and `pushTwo` that lift plays, agree with
`List.map proj` up to length `2 * k`, and depend Lipschitz-locally on finite initial segments. -/
structure Covering (T₁ T₀ : PrunedTree) (k : ℕ) : Type 0 where
  /-- Letter-by-letter projection from `T₁.Alpha` to `T₀.Alpha`. -/
  proj : T₁.Alpha → T₀.Alpha
  map_mem : ∀ ⦃s : List T₁.Alpha⦄, s ∈ T₁.tree → s.map proj ∈ T₀.tree
  inj_le : ∀ ⦃s₁ s₂ : List T₁.Alpha⦄,
    s₁ ∈ T₁.tree → s₂ ∈ T₁.tree → s₁.length ≤ 2 * k → s₁.map proj = s₂.map proj → s₁ = s₂
  surj_le : ∀ ⦃t : List T₀.Alpha⦄,
    t ∈ T₀.tree → t.length ≤ 2 * k → ∃ s ∈ T₁.tree, s.map proj = t
  /-- Pushforward of Player I strategies from `T₁` to `T₀`. -/
  pushOne : StrategyOne T₁ → StrategyOne T₀
  /-- Pushforward of Player II strategies from `T₁` to `T₀`. -/
  pushTwo : StrategyTwo T₁ → StrategyTwo T₀
  lift_one : ∀ (σ : StrategyOne T₁) ⦃x : ℕ → T₀.Alpha⦄,
    x ∈ PaperLib.SetTheory.Descriptive.body (pushOne σ).tree → ∃ y ∈
      PaperLib.SetTheory.Descriptive.body σ.tree, proj ∘ y = x
  lift_two : ∀ (τ : StrategyTwo T₁) ⦃x : ℕ → T₀.Alpha⦄,
    x ∈ PaperLib.SetTheory.Descriptive.body (pushTwo τ).tree → ∃ y ∈
      PaperLib.SetTheory.Descriptive.body τ.tree, proj ∘ y = x
  pushOne_agree_le : ∀ (σ : StrategyOne T₁) ⦃s : List T₁.Alpha⦄,
    s ∈ T₁.tree → s.length ≤ 2 * k → (s.map proj ∈ (pushOne σ).tree ↔ s ∈ σ.tree)
  pushTwo_agree_le : ∀ (τ : StrategyTwo T₁) ⦃s : List T₁.Alpha⦄,
    s ∈ T₁.tree → s.length ≤ 2 * k → (s.map proj ∈ (pushTwo τ).tree ↔ s ∈ τ.tree)
  pushOne_lipschitz : ∀ ⦃σ₁ σ₂ : StrategyOne T₁⦄ ⦃m : ℕ⦄,
    (∀ s, s.length ≤ m → (s ∈ σ₁.tree ↔ s ∈ σ₂.tree)) →
      ∀ t, t.length ≤ m → (t ∈ (pushOne σ₁).tree ↔ t ∈ (pushOne σ₂).tree)
  pushTwo_lipschitz : ∀ ⦃τ₁ τ₂ : StrategyTwo T₁⦄ ⦃m : ℕ⦄,
    (∀ s, s.length ≤ m → (s ∈ τ₁.tree ↔ s ∈ τ₂.tree)) →
      ∀ t, t.length ≤ m → (t ∈ (pushTwo τ₁).tree ↔ t ∈ (pushTwo τ₂).tree)

private lemma map_seqPrefix_eq {α β : Type*} (f : α → β) (x : ℕ → α) (n : ℕ) :
    (seqPrefix x n).map f = seqPrefix (f ∘ x) n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- The letter projection of a covering maps `Tree.body T₁.tree` into `Tree.body T₀.tree`. -/
lemma Covering.map_body {T₁ T₀ : PrunedTree} {k : ℕ} (c : Covering T₁ T₀ k)
    {x : ℕ → T₁.Alpha} (hx : x ∈ PaperLib.SetTheory.Descriptive.body T₁.tree) : c.proj ∘ x ∈
      PaperLib.SetTheory.Descriptive.body T₀.tree := by
  intro n
  rw [← map_seqPrefix_eq]
  exact c.map_mem (hx n)

/-- Continuous pullback of `IsOpenIn` along a covering projection. -/
lemma Covering.preimage_isOpenIn {T₁ T₀ : PrunedTree} {k : ℕ} (c : Covering T₁ T₀ k)
    {A : Set (ℕ → T₀.Alpha)} (hA : IsOpenIn T₀ A) :
    IsOpenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A) := by
  intro x hxT hxA
  obtain ⟨n, hn⟩ := hA (c.proj ∘ x) (c.map_body hxT) hxA
  refine ⟨n, fun y hyT hpref ↦ hn (c.proj ∘ y) (c.map_body hyT) ?_⟩
  rw [← map_seqPrefix_eq, ← map_seqPrefix_eq, hpref]

/-- Continuous pullback of `IsClosedIn` along a covering projection. -/
lemma Covering.preimage_isClosedIn {T₁ T₀ : PrunedTree} {k : ℕ} (c : Covering T₁ T₀ k)
    {A : Set (ℕ → T₀.Alpha)} (hA : IsClosedIn T₀ A) :
    IsClosedIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A) :=
  c.preimage_isOpenIn hA

/-- Continuous pullback of `IsClopenIn` along a covering projection. -/
lemma Covering.preimage_isClopenIn {T₁ T₀ : PrunedTree} {k : ℕ} (c : Covering T₁ T₀ k)
    {A : Set (ℕ → T₀.Alpha)} (hA : IsClopenIn T₀ A) :
    IsClopenIn T₁ ((fun x ↦ c.proj ∘ x) ⁻¹' A) :=
  ⟨c.preimage_isOpenIn hA.1, c.preimage_isClosedIn hA.2⟩

/-- Identity `k`-covering of any pruned tree `T`. -/
@[expose]
def Covering.id (T : PrunedTree) (k : ℕ) : Covering T T k where
  proj := _root_.id
  map_mem _ hs := by simpa using hs
  inj_le _ _ _ _ _ h := by simpa using h
  surj_le t ht _ := ⟨t, ht, by simp⟩
  pushOne := _root_.id
  pushTwo := _root_.id
  lift_one _ x hx := ⟨x, hx, rfl⟩
  lift_two _ x hx := ⟨x, hx, rfl⟩
  pushOne_agree_le _ _ _ _ := by simp
  pushTwo_agree_le _ _ _ _ := by simp
  pushOne_lipschitz _ _ _ h t ht := h t ht
  pushTwo_lipschitz _ _ _ h t ht := h t ht

@[simp] lemma Covering.id_proj (T : PrunedTree) (k : ℕ) : (Covering.id T k).proj = _root_.id := rfl

@[simp] lemma Covering.id_pushOne (T : PrunedTree) (k : ℕ) :
    (Covering.id T k).pushOne = _root_.id := rfl

@[simp] lemma Covering.id_pushTwo (T : PrunedTree) (k : ℕ) :
    (Covering.id T k).pushTwo = _root_.id := rfl

/-- Monotonicity of coverings in the agreement depth `k`. -/
@[expose]
def Covering.mono {T₁ T₀ : PrunedTree} {k₁ k₂ : ℕ} (c : Covering T₁ T₀ k₂) (h : k₁ ≤ k₂) :
    Covering T₁ T₀ k₁ where
  proj := c.proj
  map_mem := c.map_mem
  inj_le _ _ h₁ h₂ hl := c.inj_le h₁ h₂ (by omega)
  surj_le _ ht hl := c.surj_le ht (by omega)
  pushOne := c.pushOne
  pushTwo := c.pushTwo
  lift_one := c.lift_one
  lift_two := c.lift_two
  pushOne_agree_le σ _ hs hl := c.pushOne_agree_le σ hs (by omega)
  pushTwo_agree_le τ _ hs hl := c.pushTwo_agree_le τ hs (by omega)
  pushOne_lipschitz := c.pushOne_lipschitz
  pushTwo_lipschitz := c.pushTwo_lipschitz

@[simp] lemma Covering.mono_proj {T₁ T₀ : PrunedTree} {k₁ k₂ : ℕ} (c : Covering T₁ T₀ k₂)
    (h : k₁ ≤ k₂) : (c.mono h).proj = c.proj := rfl

@[simp] lemma Covering.mono_pushOne {T₁ T₀ : PrunedTree} {k₁ k₂ : ℕ} (c : Covering T₁ T₀ k₂)
    (h : k₁ ≤ k₂) : (c.mono h).pushOne = c.pushOne := rfl

@[simp] lemma Covering.mono_pushTwo {T₁ T₀ : PrunedTree} {k₁ k₂ : ℕ} (c : Covering T₁ T₀ k₂)
    (h : k₁ ≤ k₂) : (c.mono h).pushTwo = c.pushTwo := rfl

/-- Composition of `k`-coverings `T₂ → T₁ → T₀`. -/
@[expose]
def Covering.comp {T₂ T₁ T₀ : PrunedTree} {k : ℕ}
    (c₁ : Covering T₂ T₁ k) (c₀ : Covering T₁ T₀ k) : Covering T₂ T₀ k where
  proj := c₀.proj ∘ c₁.proj
  map_mem _ hs := by
    rw [← List.map_map]
    exact c₀.map_mem (c₁.map_mem hs)
  inj_le s₁ s₂ h₁ h₂ hl hmap := by
    rw [← List.map_map, ← List.map_map] at hmap
    have hmid : s₁.map c₁.proj = s₂.map c₁.proj :=
      c₀.inj_le (c₁.map_mem h₁) (c₁.map_mem h₂) (by simpa using hl) hmap
    exact c₁.inj_le h₁ h₂ hl hmid
  surj_le t ht hl := by
    obtain ⟨u, hu, rfl⟩ := c₀.surj_le ht hl
    obtain ⟨s, hs, rfl⟩ := c₁.surj_le hu (by simpa using hl)
    exact ⟨s, hs, by simp [List.map_map]⟩
  pushOne := c₀.pushOne ∘ c₁.pushOne
  pushTwo := c₀.pushTwo ∘ c₁.pushTwo
  lift_one σ x hx := by
    obtain ⟨z, hz, rfl⟩ := c₀.lift_one (c₁.pushOne σ) hx
    obtain ⟨y, hy, rfl⟩ := c₁.lift_one σ hz
    exact ⟨y, hy, rfl⟩
  lift_two τ x hx := by
    obtain ⟨z, hz, rfl⟩ := c₀.lift_two (c₁.pushTwo τ) hx
    obtain ⟨y, hy, rfl⟩ := c₁.lift_two τ hz
    exact ⟨y, hy, rfl⟩
  pushOne_agree_le σ s hs hl := by
    rw [← List.map_map]
    exact (c₀.pushOne_agree_le (c₁.pushOne σ) (c₁.map_mem hs) (by simpa using hl)).trans
      (c₁.pushOne_agree_le σ hs hl)
  pushTwo_agree_le τ s hs hl := by
    rw [← List.map_map]
    exact (c₀.pushTwo_agree_le (c₁.pushTwo τ) (c₁.map_mem hs) (by simpa using hl)).trans
      (c₁.pushTwo_agree_le τ hs hl)
  pushOne_lipschitz _ _ _ h := c₀.pushOne_lipschitz (c₁.pushOne_lipschitz h)
  pushTwo_lipschitz _ _ _ h := c₀.pushTwo_lipschitz (c₁.pushTwo_lipschitz h)

@[simp] lemma Covering.comp_proj {T₂ T₁ T₀ : PrunedTree} {k : ℕ}
    (c₁ : Covering T₂ T₁ k) (c₀ : Covering T₁ T₀ k) :
    (c₁.comp c₀).proj = c₀.proj ∘ c₁.proj := rfl

@[simp] lemma Covering.comp_pushOne {T₂ T₁ T₀ : PrunedTree} {k : ℕ}
    (c₁ : Covering T₂ T₁ k) (c₀ : Covering T₁ T₀ k) (σ : StrategyOne T₂) :
    (c₁.comp c₀).pushOne σ = c₀.pushOne (c₁.pushOne σ) := rfl

@[simp] lemma Covering.comp_pushTwo {T₂ T₁ T₀ : PrunedTree} {k : ℕ}
    (c₁ : Covering T₂ T₁ k) (c₀ : Covering T₁ T₀ k) (τ : StrategyTwo T₂) :
    (c₁.comp c₀).pushTwo τ = c₀.pushTwo (c₁.pushTwo τ) := rfl

/-- Determinacy pushes forward along any covering. -/
theorem Covering.determinacy {T₁ T₀ : PrunedTree} {k : ℕ} (c : Covering T₁ T₀ k)
    {A : Set (ℕ → T₀.Alpha)}
    (hdet : (∃ σ : StrategyOne T₁, PaperLib.SetTheory.Descriptive.body σ.tree ⊆ (fun x ↦
      c.proj ∘ x) ⁻¹' A) ∨
      (∃ τ : StrategyTwo T₁, PaperLib.SetTheory.Descriptive.body τ.tree ⊆ ((fun x ↦
        c.proj ∘ x) ⁻¹' A)ᶜ)) :
    (∃ σ : StrategyOne T₀, PaperLib.SetTheory.Descriptive.body σ.tree ⊆ A) ∨
      (∃ τ : StrategyTwo T₀, PaperLib.SetTheory.Descriptive.body τ.tree ⊆ Aᶜ) := by
  rcases hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · refine Or.inl ⟨c.pushOne σ, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := c.lift_one σ hx
    exact hσ hy
  · refine Or.inr ⟨c.pushTwo τ, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := c.lift_two τ hx
    exact hτ hy

end Coverings

section InverseLimit

variable {k : ℕ} {T : ℕ → PrunedTree}

/-- Iterated `(k + n)`-covering from `T m` down to `T n` for `n ≤ m`. -/
@[expose]
def iterCovering (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ) :
    ∀ (m : ℕ), n ≤ m → Covering (T m) (T n) (k + n)
  | 0, h => by
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact Covering.id (T 0) (k + 0)
  | m + 1, h =>
    if hlt : n ≤ m then
      ((C m).mono (by omega)).comp (iterCovering C n m hlt)
    else by
      obtain rfl : n = m + 1 := by omega
      exact Covering.id (T (m + 1)) (k + (m + 1))

private lemma iterCovering_self (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ) :
    iterCovering C n n le_rfl = Covering.id (T n) (k + n) := by
  cases n with
  | zero => rfl
  | succ m => simp [iterCovering]

private lemma iterCovering_succ_right (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n ≤ m) :
    iterCovering C n (m + 1) (Nat.le_succ_of_le h) =
      ((C m).mono (by omega)).comp (iterCovering C n m h) := by
  simp [iterCovering, h]

private lemma iterCovering_proj_comp (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n ≤ m) (a : (T (m + 1)).Alpha) :
    (iterCovering C n (m + 1) (Nat.le_succ_of_le h)).proj a =
      (iterCovering C n m h).proj ((C m).proj a) := by
  rw [iterCovering_succ_right C h]; rfl

private lemma iterCovering_pushOne_succ_left (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n + 1 ≤ m) (σ : StrategyOne (T m)) :
    (iterCovering C n m (Nat.le_of_succ_le h)).pushOne σ =
      (C n).pushOne ((iterCovering C (n + 1) m h).pushOne σ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le h with hEq | hlt
    · obtain rfl : n = m := Nat.succ.inj hEq
      rw [iterCovering_succ_right C le_rfl, iterCovering_self, iterCovering_self]
      simp
    · have hle : n + 1 ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_succ_right C (Nat.le_of_succ_le hle),
        iterCovering_succ_right C hle]
      simp only [Covering.comp_pushOne, Covering.mono_pushOne]
      exact ih hle ((C m).pushOne σ)

private lemma iterCovering_pushTwo_succ_left (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n + 1 ≤ m) (τ : StrategyTwo (T m)) :
    (iterCovering C n m (Nat.le_of_succ_le h)).pushTwo τ =
      (C n).pushTwo ((iterCovering C (n + 1) m h).pushTwo τ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le h with hEq | hlt
    · obtain rfl : n = m := Nat.succ.inj hEq
      rw [iterCovering_succ_right C le_rfl, iterCovering_self, iterCovering_self]
      simp
    · have hle : n + 1 ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_succ_right C (Nat.le_of_succ_le hle),
        iterCovering_succ_right C hle]
      simp only [Covering.comp_pushTwo, Covering.mono_pushTwo]
      exact ih hle ((C m).pushTwo τ)

private lemma iterCovering_proj_succ_left (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n + 1 ≤ m) (a : (T m).Alpha) :
    (iterCovering C n m (Nat.le_of_succ_le h)).proj a =
      (C n).proj ((iterCovering C (n + 1) m h).proj a) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le h with hEq | hlt
    · obtain rfl : n = m := Nat.succ.inj hEq
      rw [iterCovering_succ_right C le_rfl, iterCovering_self, iterCovering_self]
      rfl
    · have hle : n + 1 ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_proj_comp C (Nat.le_of_succ_le hle),
        iterCovering_proj_comp C hle]
      exact ih hle ((C m).proj a)

/-- Alphabet of the inverse limit of `(T n, C n)`: coherent sequences of letters in `Type 0`. -/
abbrev InvLimAlpha (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) : Type 0 :=
  { a : ∀ n : ℕ, (T n).Alpha // ∀ n : ℕ, (C n).proj (a (n + 1)) = a n }

/-- Projection from the inverse-limit alphabet to level `n`. -/
@[expose]
def invLimProj (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ)
    (a : InvLimAlpha C) : (T n).Alpha :=
  a.val n

@[simp] lemma invLimProj_coh (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (n : ℕ) (a : InvLimAlpha C) :
    (C n).proj (invLimProj C (n + 1) a) = invLimProj C n a :=
  a.property n

private lemma iterCovering_proj_invLimProj (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n m : ℕ} (h : n ≤ m) (a : InvLimAlpha C) :
    (iterCovering C n m h).proj (invLimProj C m a) = invLimProj C n a := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    rw [iterCovering_self]; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [iterCovering_self]; rfl
    · have hle : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_proj_comp C hle, invLimProj_coh, ih hle]

/-- Underlying descriptive tree of the inverse limit. -/
@[expose]
def invLimRawTree (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) :
    Descriptive.tree (InvLimAlpha C) where
  val := { s : List (InvLimAlpha C) | ∀ n : ℕ, s.map (invLimProj C n) ∈ (T n).tree }
  property := fun s a hs n ↦ by
    have h := hs n
    rw [List.map_append] at h
    exact Tree.mem_of_append h

@[simp] lemma mem_invLimRawTree_iff (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {s : List (InvLimAlpha C)} :
    s ∈ invLimRawTree C ↔ ∀ n : ℕ, s.map (invLimProj C n) ∈ (T n).tree :=
  Iff.rfl

private lemma invLimRawTree_inj_le (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ)
    {s₁ s₂ : List (InvLimAlpha C)} (h₁ : s₁ ∈ invLimRawTree C) (h₂ : s₂ ∈ invLimRawTree C)
    (hlen : s₁.length ≤ 2 * (k + n))
    (hmap : s₁.map (invLimProj C n) = s₂.map (invLimProj C n)) : s₁ = s₂ := by
  have hlenEq : s₁.length = s₂.length := by
    have := congrArg List.length hmap
    simpa using this
  have hall (r : ℕ) : s₁.map (invLimProj C r) = s₂.map (invLimProj C r) := by
    rcases le_total r n with hrn | hnr
    · have hproj (s : List (InvLimAlpha C)) :
          s.map (invLimProj C r) = (s.map (invLimProj C n)).map (iterCovering C r n hrn).proj := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ ↦ (iterCovering_proj_invLimProj C hrn a).symm
      rw [hproj s₁, hproj s₂, hmap]
    · have hproj (s : List (InvLimAlpha C)) :
          (s.map (invLimProj C r)).map (iterCovering C n r hnr).proj = s.map (invLimProj C n) := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ ↦ iterCovering_proj_invLimProj C hnr a
      refine (iterCovering C n r hnr).inj_le (h₁ r) (h₂ r) (by simpa using hlen) ?_
      rw [hproj s₁, hproj s₂, hmap]
  refine List.ext_getElem hlenEq fun i hi₁ hi₂ ↦ Subtype.ext (funext fun r ↦ ?_)
  have hr := congrArg (fun l ↦ l[i]?) (hall r)
  simpa [List.getElem?_eq_getElem, hi₁, hi₂, invLimProj] using hr

private lemma invLimRawTree_surj_le (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ)
    {t : List (T n).Alpha} (ht : t ∈ (T n).tree) (hlen : t.length ≤ 2 * (k + n)) :
    ∃ s ∈ invLimRawTree C, s.map (invLimProj C n) = t := by
  classical
  let u : ∀ r : ℕ, { w : List (T r).Alpha // w ∈ (T r).tree ∧ w.length = t.length } := fun r ↦
    if hrn : r ≤ n then
      ⟨t.map (iterCovering C r n hrn).proj, (iterCovering C r n hrn).map_mem ht, by simp⟩
    else
      have hnr : n ≤ r := by omega
      let hex := (iterCovering C n r hnr).surj_le ht hlen
      ⟨hex.choose, hex.choose_spec.1, by
        rw [← List.length_map (iterCovering C n r hnr).proj, hex.choose_spec.2]⟩
  have hu_n : (u n).val = t := by
    dsimp only [u]; split_ifs with h
    · simp [iterCovering_self]
    · exact absurd le_rfl h
  have hu_coh (r : ℕ) : (u (r + 1)).val.map (C r).proj = (u r).val := by
    by_cases hlt : r + 1 ≤ n
    · have hrn : r ≤ n := Nat.le_of_succ_le hlt
      dsimp only [u]; split_ifs
      rw [List.map_map]
      exact List.map_congr_left fun a _ ↦ (iterCovering_proj_succ_left C hlt a).symm
    · have hnr : n ≤ r := by omega
      have hnr1 : n ≤ r + 1 := Nat.le_succ_of_le hnr
      have h1 : (u (r + 1)).val.map (iterCovering C n (r + 1) hnr1).proj = t := by
        dsimp only [u]; split_ifs
        exact ((iterCovering C n (r + 1) hnr1).surj_le ht hlen).choose_spec.2
      have h2 : (u r).val.map (iterCovering C n r hnr).proj = t := by
        rcases eq_or_lt_of_le hnr with rfl | hgt
        · rw [hu_n, iterCovering_self]; simp
        · have hnot : ¬ r ≤ n := by omega
          dsimp only [u]; split_ifs
          exact ((iterCovering C n r hnr).surj_le ht hlen).choose_spec.2
      refine (iterCovering C n r hnr).inj_le ((C r).map_mem (u (r + 1)).property.1) (u r).property.1
        (by simpa [(u (r + 1)).property.2] using hlen) ?_
      calc
        ((u (r + 1)).val.map (C r).proj).map (iterCovering C n r hnr).proj
            = (u (r + 1)).val.map ((iterCovering C n r hnr).proj ∘ (C r).proj) := List.map_map
        _ = (u (r + 1)).val.map (iterCovering C n (r + 1) hnr1).proj :=
            List.map_congr_left fun a _ ↦ (iterCovering_proj_comp C hnr a).symm
        _ = t := h1
        _ = (u r).val.map (iterCovering C n r hnr).proj := h2.symm
  let s : List (InvLimAlpha C) := List.ofFn fun i : Fin t.length ↦
    ⟨fun r ↦ (u r).val[i.val]'(by rw [(u r).property.2]; exact i.isLt), fun r ↦ by
      have hc := congrArg (fun l ↦ l[i.val]?) (hu_coh r)
      have hlen1 : i.val < (u (r + 1)).val.length := by rw [(u (r + 1)).property.2]; exact i.isLt
      have hlen0 : i.val < (u r).val.length := by rw [(u r).property.2]; exact i.isLt
      simpa [List.getElem?_eq_getElem, hlen1, hlen0] using hc⟩
  have hs_map (r : ℕ) : s.map (invLimProj C r) = (u r).val :=
    List.ext_getElem (by simp [s, (u r).property.2]) fun i hi₁ hi₂ ↦ by simp [s, invLimProj]
  refine ⟨s, fun r ↦ by rw [hs_map r]; exact (u r).property.1, ?_⟩
  rw [hs_map n, hu_n]

private lemma eq_append_getElem_of_take {α : Type*} {s s' : List α}
    (hlen : s'.length = s.length + 1) (htake : s'.take s.length = s) :
    s ++ [s'[s.length]'(by omega)] = s' := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hi₂)) with h | rfl
  · rw [List.getElem_append_left h]
    have h1 := congrArg (fun l ↦ l[i]?) htake
    simp only [List.getElem?_eq_getElem, h, List.length_take,
      show i < min s.length s'.length by omega, List.getElem_take] at h1
    exact (Option.some.inj h1).symm
  · rw [List.getElem_append_right le_rfl]
    simp

/-- The inverse-limit raw tree is pruned. -/
lemma invLimRawTree_isPruned (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) :
    Tree.IsPruned (invLimRawTree C) := by
  intro s hs
  let n : ℕ := s.length + 1
  have hlen : (s.map (invLimProj C n)).length + 1 ≤ 2 * (k + n) := by simp [n]; omega
  obtain ⟨a, ha⟩ := (T n).pruned (hs n)
  obtain ⟨s', hs', hmap⟩ := invLimRawTree_surj_le C n ha (by simpa using hlen)
  have hs'_len : s'.length = s.length + 1 := by
    rw [← List.length_map (invLimProj C n), hmap]; simp
  have htake_eq : s'.take s.length = s := by
    refine invLimRawTree_inj_le C n (Tree.mem_of_prefix (List.take_prefix _ _) hs') hs
      (by simp [hs'_len, n]; omega) ?_
    rw [List.map_take, hmap]
    exact List.take_left' (List.length_map _)
  exact ⟨s'[s.length]'(by omega),
    (eq_append_getElem_of_take hs'_len htake_eq).symm ▸ hs'⟩

/-- The pruned inverse-limit tree `invLimTree C` of a sequence of `(k + n)`-coverings. -/
abbrev invLimTree (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) : PrunedTree where
  Alpha := InvLimAlpha C
  tree := invLimRawTree C
  nonempty := fun n ↦ by simpa using (T n).nonempty
  pruned := invLimRawTree_isPruned C

private noncomputable def truncExtendOne (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) (N : ℕ) : StrategyOne (T N) := by
  classical
  let M : ℕ := 2 * (k + N)
  let pick : List (T N).Alpha → (T N).Alpha := fun u ↦
    if hu : u ∈ (T N).tree then ((T N).pruned hu).choose else ((T N).pruned (T N).nonempty).choose
  have hpick_mem {u : List (T N).Alpha} (hu : u ∈ (T N).tree) : u ++ [pick u] ∈ (T N).tree := by
    dsimp only [pick]; split_ifs
    exact ((T N).pruned hu).choose_spec
  let mem : Set (List (T N).Alpha) :=
    { t : List (T N).Alpha | t ∈ (T N).tree ∧
        (∃ s ∈ σ.tree, s.map (invLimProj C N) = t.take M) ∧
        (∀ j : ℕ, M ≤ 2 * j → (hj : 2 * j < t.length) → t[2 * j] = pick (t.take (2 * j))) }
  have htree : ∀ ⦃u : List (T N).Alpha⦄ ⦃a : (T N).Alpha⦄, u ++ [a] ∈ mem → u ∈ mem := by
    intro u a ⟨huaT, ⟨s, hs, hmap⟩, hstep⟩
    refine ⟨Tree.mem_of_append huaT, ?_, fun j hM hj ↦ ?_⟩
    · rcases le_or_gt M u.length with hle | hlt
      · exact ⟨s, hs, by rwa [List.take_append_of_le_length hle] at hmap⟩
      · refine ⟨s.take u.length, Tree.mem_of_prefix (List.take_prefix _ _) hs, ?_⟩
        rw [List.map_take, hmap, List.take_take, Nat.min_eq_left hlt.le,
          List.take_left, List.take_of_length_le hlt.le]
    · have h1 := hstep j hM (by simp; omega)
      rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
      exact h1
  refine
    { tree := ⟨mem, htree⟩
      sub := fun _ h ↦ h.1
      nonempty := ⟨(T N).nonempty, ⟨[], σ.nonempty, by simp⟩, fun _ _ hj ↦ absurd hj (by simp)⟩
      even_unique := ?_
      odd_all := ?_ }
  · intro u ⟨huT, ⟨s, hs, hmap⟩, hstep⟩ heven
    rcases lt_or_ge u.length M with hlt | hge
    · have hmap_u : s.map (invLimProj C N) = u := by
        rwa [List.take_of_length_le hlt.le] at hmap
      have hs_len : s.length = u.length := by
        rw [← List.length_map (invLimProj C N), hmap_u]
      obtain ⟨b, hb, huniq⟩ := σ.even_unique hs (hs_len ▸ heven)
      refine ⟨invLimProj C N b, ⟨?_, ⟨s ++ [b], hb, ?_⟩, fun j hM hj ↦ by simp at hj; omega⟩, ?_⟩
      · have h1 := σ.sub hb N
        simpa [hmap_u] using h1
      · rw [List.take_of_length_le (by simp; omega), List.map_append, hmap_u, List.map_singleton]
      · intro a ⟨_, ⟨s', hs', hmap'⟩, _⟩
        rw [List.take_of_length_le (by simp; omega)] at hmap'
        have hs'_len : s'.length = s.length + 1 := by
          rw [← List.length_map (invLimProj C N), hmap']; simp [hs_len]
        have htake : s'.take s.length = s := by
          refine invLimRawTree_inj_le C N (Tree.mem_of_prefix (List.take_prefix _ _) (σ.sub hs'))
            (σ.sub hs) (by simp [hs'_len]; omega) ?_
          rw [List.map_take, hmap', hs_len, List.take_left, hmap_u]
        have hs'_eq := eq_append_getElem_of_take hs'_len htake
        have hmem_s : s ++ [s'[s.length]'(by omega)] ∈ σ.tree := by
          rw [hs'_eq]; exact hs'
        have hbeq : s'[s.length]'(by omega) = b := huniq _ hmem_s
        have hlast := congrArg (fun l ↦ l[s.length]?) hmap'
        have h1 : (s'.map (invLimProj C N))[s.length]? = some (invLimProj C N b) := by
          rw [List.getElem?_eq_getElem (by simp [hs'_len]), List.getElem_map, hbeq]
        have h2 : (u ++ [a])[s.length]? = some a := by simp [hs_len]
        rw [h1, h2] at hlast
        exact (Option.some.inj hlast).symm
    · refine ⟨pick u, ⟨hpick_mem huT, ⟨s, hs, by rwa [List.take_append_of_le_length hge]⟩,
        fun j hM hj ↦ ?_⟩, fun a ⟨_, _, hstep'⟩ ↦ ?_⟩
      · rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt' | heq
        · rw [List.getElem_append_left hlt', List.take_append_of_le_length hlt'.le]
          exact hstep j hM hlt'
        · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]
      · rcases heven with ⟨r, hr⟩
        have hlen_u : u.length = 2 * r := by omega
        have h1 := hstep' r (by omega) (by simp; omega)
        rw [List.getElem_append_right (by omega), List.getElem_singleton,
          ← hlen_u, List.take_left] at h1
        exact h1
  · intro u ⟨huT, ⟨s, hs, hmap⟩, hstep⟩ hodd a huaT
    rcases lt_or_ge u.length M with hlt | hge
    · have hmap_u : s.map (invLimProj C N) = u := by
        rwa [List.take_of_length_le hlt.le] at hmap
      have hs_len : s.length = u.length := by
        rw [← List.length_map (invLimProj C N), hmap_u]
      obtain ⟨s', hs'T, hmap'⟩ := invLimRawTree_surj_le C N huaT (by simp [M] at hlt ⊢; omega)
      have hs'_len : s'.length = s.length + 1 := by
        rw [← List.length_map (invLimProj C N), hmap']; simp [hs_len]
      have htake : s'.take s.length = s := by
        refine invLimRawTree_inj_le C N (Tree.mem_of_prefix (List.take_prefix _ _) hs'T)
          (σ.sub hs) (by simp [hs'_len]; omega) ?_
        rw [List.map_take, hmap', hs_len, List.take_left, hmap_u]
      have hs'_eq := eq_append_getElem_of_take hs'_len htake
      have hs'σ : s' ∈ σ.tree :=
        hs'_eq ▸ σ.odd_all hs (hs_len ▸ hodd) _ (hs'_eq.symm ▸ hs'T)
      refine ⟨huaT, ⟨s', hs'σ, by rw [List.take_of_length_le (by simp; omega)]; exact hmap'⟩,
        fun j hM hj ↦ by simp at hj; omega⟩
    · refine ⟨huaT, ⟨s, hs, by rwa [List.take_append_of_le_length hge]⟩, fun j hM hj ↦ ?_⟩
      have hlt' : 2 * j < u.length := by
        rcases hodd with ⟨r, hr⟩
        simp only [List.length_append, List.length_singleton] at hj
        omega
      rw [List.getElem_append_left hlt', List.take_append_of_le_length hlt'.le]
      exact hstep j hM hlt'

private lemma mem_truncExtendOne_le (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) (N : ℕ) {s : List (InvLimAlpha C)}
    (hs : s ∈ invLimRawTree C) (hlen : s.length ≤ 2 * (k + N)) :
    s.map (invLimProj C N) ∈ (truncExtendOne C σ N).tree ↔ s ∈ σ.tree := by
  have htake : (s.map (invLimProj C N)).take (2 * (k + N)) = s.map (invLimProj C N) :=
    List.take_of_length_le (by simpa using hlen)
  refine ⟨fun h ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨s', hs', hmap'⟩ := h.2.1
    rw [htake] at hmap'
    have hs'_len : s'.length ≤ 2 * (k + N) := by
      rw [← List.length_map (invLimProj C N), hmap', List.length_map]; exact hlen
    exact (invLimRawTree_inj_le C N (σ.sub hs') hs hs'_len hmap') ▸ hs'
  · exact ⟨hs N, ⟨s, hσ, htake.symm⟩, fun j hM hj ↦ by simp at hj; omega⟩

private noncomputable def truncExtendTwo (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) (N : ℕ) : StrategyTwo (T N) := by
  classical
  let M : ℕ := 2 * (k + N)
  let pick : List (T N).Alpha → (T N).Alpha := fun u ↦
    if hu : u ∈ (T N).tree then ((T N).pruned hu).choose else ((T N).pruned (T N).nonempty).choose
  have hpick_mem {u : List (T N).Alpha} (hu : u ∈ (T N).tree) : u ++ [pick u] ∈ (T N).tree := by
    dsimp only [pick]; split_ifs
    exact ((T N).pruned hu).choose_spec
  let mem : Set (List (T N).Alpha) :=
    { t : List (T N).Alpha | t ∈ (T N).tree ∧
        (∃ s ∈ τ.tree, s.map (invLimProj C N) = t.take M) ∧
        (∀ j : ℕ, M ≤ 2 * j + 1 → (hj : 2 * j + 1 < t.length) →
          t[2 * j + 1] = pick (t.take (2 * j + 1))) }
  have htree : ∀ ⦃u : List (T N).Alpha⦄ ⦃a : (T N).Alpha⦄, u ++ [a] ∈ mem → u ∈ mem := by
    intro u a ⟨huaT, ⟨s, hs, hmap⟩, hstep⟩
    refine ⟨Tree.mem_of_append huaT, ?_, fun j hM hj ↦ ?_⟩
    · rcases le_or_gt M u.length with hle | hlt
      · exact ⟨s, hs, by rwa [List.take_append_of_le_length hle] at hmap⟩
      · refine ⟨s.take u.length, Tree.mem_of_prefix (List.take_prefix _ _) hs, ?_⟩
        rw [List.map_take, hmap, List.take_take, Nat.min_eq_left hlt.le,
          List.take_left, List.take_of_length_le hlt.le]
    · have h1 := hstep j hM (by simp; omega)
      rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
      exact h1
  refine
    { tree := ⟨mem, htree⟩
      sub := fun _ h ↦ h.1
      nonempty := ⟨(T N).nonempty, ⟨[], τ.nonempty, by simp⟩, fun _ _ hj ↦ absurd hj (by simp)⟩
      even_all := ?_
      odd_unique := ?_ }
  · intro u ⟨huT, ⟨s, hs, hmap⟩, hstep⟩ heven a huaT
    rcases lt_or_ge u.length M with hlt | hge
    · have hmap_u : s.map (invLimProj C N) = u := by
        rwa [List.take_of_length_le hlt.le] at hmap
      have hs_len : s.length = u.length := by
        rw [← List.length_map (invLimProj C N), hmap_u]
      obtain ⟨s', hs'T, hmap'⟩ := invLimRawTree_surj_le C N huaT (by simp [M] at hlt ⊢; omega)
      have hs'_len : s'.length = s.length + 1 := by
        rw [← List.length_map (invLimProj C N), hmap']; simp [hs_len]
      have htake : s'.take s.length = s := by
        refine invLimRawTree_inj_le C N (Tree.mem_of_prefix (List.take_prefix _ _) hs'T)
          (τ.sub hs) (by simp [hs'_len]; omega) ?_
        rw [List.map_take, hmap', hs_len, List.take_left, hmap_u]
      have hs'_eq := eq_append_getElem_of_take hs'_len htake
      have hs'τ : s' ∈ τ.tree :=
        hs'_eq ▸ τ.even_all hs (hs_len ▸ heven) _ (hs'_eq.symm ▸ hs'T)
      refine ⟨huaT, ⟨s', hs'τ, by rw [List.take_of_length_le (by simp; omega)]; exact hmap'⟩,
        fun j hM hj ↦ by simp at hj; omega⟩
    · refine ⟨huaT, ⟨s, hs, by rwa [List.take_append_of_le_length hge]⟩, fun j hM hj ↦ ?_⟩
      have hlt' : 2 * j + 1 < u.length := by
        rcases heven with ⟨r, hr⟩
        simp only [List.length_append, List.length_singleton] at hj
        omega
      rw [List.getElem_append_left hlt', List.take_append_of_le_length hlt'.le]
      exact hstep j hM hlt'
  · intro u ⟨huT, ⟨s, hs, hmap⟩, hstep⟩ hodd
    rcases lt_or_ge u.length M with hlt | hge
    · have hmap_u : s.map (invLimProj C N) = u := by
        rwa [List.take_of_length_le hlt.le] at hmap
      have hs_len : s.length = u.length := by
        rw [← List.length_map (invLimProj C N), hmap_u]
      obtain ⟨b, hb, huniq⟩ := τ.odd_unique hs (hs_len ▸ hodd)
      refine ⟨invLimProj C N b, ⟨?_, ⟨s ++ [b], hb, ?_⟩, fun j hM hj ↦ by simp at hj; omega⟩, ?_⟩
      · have h1 := τ.sub hb N
        simpa [hmap_u] using h1
      · rw [List.take_of_length_le (by simp; omega), List.map_append, hmap_u, List.map_singleton]
      · intro a ⟨_, ⟨s', hs', hmap'⟩, _⟩
        rw [List.take_of_length_le (by simp; omega)] at hmap'
        have hs'_len : s'.length = s.length + 1 := by
          rw [← List.length_map (invLimProj C N), hmap']; simp [hs_len]
        have htake : s'.take s.length = s := by
          refine invLimRawTree_inj_le C N (Tree.mem_of_prefix (List.take_prefix _ _) (τ.sub hs'))
            (τ.sub hs) (by simp [hs'_len]; omega) ?_
          rw [List.map_take, hmap', hs_len, List.take_left, hmap_u]
        have hs'_eq := eq_append_getElem_of_take hs'_len htake
        have hmem_s : s ++ [s'[s.length]'(by omega)] ∈ τ.tree := by
          rw [hs'_eq]; exact hs'
        have hbeq : s'[s.length]'(by omega) = b := huniq _ hmem_s
        have hlast := congrArg (fun l ↦ l[s.length]?) hmap'
        have h1 : (s'.map (invLimProj C N))[s.length]? = some (invLimProj C N b) := by
          rw [List.getElem?_eq_getElem (by simp [hs'_len]), List.getElem_map, hbeq]
        have h2 : (u ++ [a])[s.length]? = some a := by simp [hs_len]
        rw [h1, h2] at hlast
        exact (Option.some.inj hlast).symm
    · refine ⟨pick u, ⟨hpick_mem huT, ⟨s, hs, by rwa [List.take_append_of_le_length hge]⟩,
        fun j hM hj ↦ ?_⟩, fun a ⟨_, _, hstep'⟩ ↦ ?_⟩
      · rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt' | heq
        · rw [List.getElem_append_left hlt', List.take_append_of_le_length hlt'.le]
          exact hstep j hM hlt'
        · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]
      · rcases hodd with ⟨r, hr⟩
        have h1 := hstep' r (by omega) (by simp; omega)
        rw [List.getElem_append_right (by omega), List.getElem_singleton,
          ← hr, List.take_left] at h1
        exact h1

private lemma mem_truncExtendTwo_le (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) (N : ℕ) {s : List (InvLimAlpha C)}
    (hs : s ∈ invLimRawTree C) (hlen : s.length ≤ 2 * (k + N)) :
    s.map (invLimProj C N) ∈ (truncExtendTwo C τ N).tree ↔ s ∈ τ.tree := by
  have htake : (s.map (invLimProj C N)).take (2 * (k + N)) = s.map (invLimProj C N) :=
    List.take_of_length_le (by simpa using hlen)
  refine ⟨fun h ↦ ?_, fun hτ ↦ ?_⟩
  · obtain ⟨s', hs', hmap'⟩ := h.2.1
    rw [htake] at hmap'
    have hs'_len : s'.length ≤ 2 * (k + N) := by
      rw [← List.length_map (invLimProj C N), hmap', List.length_map]; exact hlen
    exact (invLimRawTree_inj_le C N (τ.sub hs') hs hs'_len hmap') ▸ hs'
  · exact ⟨hs N, ⟨s, hτ, htake.symm⟩, fun j hM hj ↦ by simp at hj; omega⟩

private lemma iterCovering_pushOne_trans (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂) (σ : StrategyOne (T N₂)) :
    (iterCovering C n N₂ (hn.trans hN)).pushOne σ =
      (iterCovering C n N₁ hn).pushOne ((iterCovering C N₁ N₂ hN).pushOne σ) := by
  induction N₂ with
  | zero =>
    obtain rfl : N₁ = 0 := Nat.le_zero.mp hN
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    simp [iterCovering_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt
    · rw [iterCovering_self]; rfl
    · have hle : N₁ ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_succ_right C (hn.trans hle), iterCovering_succ_right C hle]
      simp only [Covering.comp_pushOne, Covering.mono_pushOne]
      exact ih hle ((C m).pushOne σ)

private lemma iterCovering_pushTwo_trans (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂) (τ : StrategyTwo (T N₂)) :
    (iterCovering C n N₂ (hn.trans hN)).pushTwo τ =
      (iterCovering C n N₁ hn).pushTwo ((iterCovering C N₁ N₂ hN).pushTwo τ) := by
  induction N₂ with
  | zero =>
    obtain rfl : N₁ = 0 := Nat.le_zero.mp hN
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    simp [iterCovering_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt
    · rw [iterCovering_self]; rfl
    · have hle : N₁ ≤ m := Nat.lt_succ_iff.mp hlt
      rw [iterCovering_succ_right C (hn.trans hle), iterCovering_succ_right C hle]
      simp only [Covering.comp_pushTwo, Covering.mono_pushTwo]
      exact ih hle ((C m).pushTwo τ)

private lemma approxOne_stabilize (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂)
    {t : List (T n).Alpha} (hlen : t.length ≤ 2 * (k + N₁)) :
    t ∈ ((iterCovering C n N₁ hn).pushOne (truncExtendOne C σ N₁)).tree ↔
      t ∈ ((iterCovering C n N₂ (hn.trans hN)).pushOne (truncExtendOne C σ N₂)).tree := by
  rw [iterCovering_pushOne_trans C hn hN]
  refine (iterCovering C n N₁ hn).pushOne_lipschitz (m := 2 * (k + N₁)) ?_ t hlen
  intro u huLen
  by_cases huT : u ∈ (T N₁).tree
  · obtain ⟨s, hsT, hmap⟩ := invLimRawTree_surj_le C N₁ huT huLen
    have hslen : s.length ≤ 2 * (k + N₁) := by
      rw [← List.length_map (invLimProj C N₁), hmap]; exact huLen
    have hmap2 : (s.map (invLimProj C N₂)).map (iterCovering C N₁ N₂ hN).proj = u := by
      rw [List.map_map, ← hmap]
      exact List.map_congr_left fun a _ ↦ iterCovering_proj_invLimProj C hN a
    rw [← hmap, mem_truncExtendOne_le C σ N₁ hsT hslen, hmap, ← hmap2,
      (iterCovering C N₁ N₂ hN).pushOne_agree_le _ (hsT N₂) (by simpa using hslen),
      mem_truncExtendOne_le C σ N₂ hsT (by omega)]
  · exact iff_of_false (fun h ↦ huT ((truncExtendOne C σ N₁).sub h))
      (fun h ↦ huT (((iterCovering C N₁ N₂ hN).pushOne (truncExtendOne C σ N₂)).sub h))

private lemma approxTwo_stabilize (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) {n N₁ N₂ : ℕ} (hn : n ≤ N₁) (hN : N₁ ≤ N₂)
    {t : List (T n).Alpha} (hlen : t.length ≤ 2 * (k + N₁)) :
    t ∈ ((iterCovering C n N₁ hn).pushTwo (truncExtendTwo C τ N₁)).tree ↔
      t ∈ ((iterCovering C n N₂ (hn.trans hN)).pushTwo (truncExtendTwo C τ N₂)).tree := by
  rw [iterCovering_pushTwo_trans C hn hN]
  refine (iterCovering C n N₁ hn).pushTwo_lipschitz (m := 2 * (k + N₁)) ?_ t hlen
  intro u huLen
  by_cases huT : u ∈ (T N₁).tree
  · obtain ⟨s, hsT, hmap⟩ := invLimRawTree_surj_le C N₁ huT huLen
    have hslen : s.length ≤ 2 * (k + N₁) := by
      rw [← List.length_map (invLimProj C N₁), hmap]; exact huLen
    have hmap2 : (s.map (invLimProj C N₂)).map (iterCovering C N₁ N₂ hN).proj = u := by
      rw [List.map_map, ← hmap]
      exact List.map_congr_left fun a _ ↦ iterCovering_proj_invLimProj C hN a
    rw [← hmap, mem_truncExtendTwo_le C τ N₁ hsT hslen, hmap, ← hmap2,
      (iterCovering C N₁ N₂ hN).pushTwo_agree_le _ (hsT N₂) (by simpa using hslen),
      mem_truncExtendTwo_le C τ N₂ hsT (by omega)]
  · exact iff_of_false (fun h ↦ huT ((truncExtendTwo C τ N₁).sub h))
      (fun h ↦ huT (((iterCovering C N₁ N₂ hN).pushTwo (truncExtendTwo C τ N₂)).sub h))

private noncomputable def invLimStratOne (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) (n : ℕ) : StrategyOne (T n) :=
  let mem : Set (List (T n).Alpha) :=
    { t | t ∈ ((iterCovering C n (max n t.length) (le_max_left _ _)).pushOne
        (truncExtendOne C σ (max n t.length))).tree }
  have hiff (t : List (T n).Alpha) (N : ℕ) (hnN : n ≤ N) (htN : t.length ≤ 2 * (k + N)) :
      t ∈ mem ↔ t ∈ ((iterCovering C n N hnN).pushOne (truncExtendOne C σ N)).tree := by
    have h1 := approxOne_stabilize C σ (le_max_left n t.length) (le_max_right N _)
      (t := t) (by omega)
    have h2 := approxOne_stabilize C σ hnN (le_max_left N (max n t.length))
      (t := t) htN
    exact h1.trans h2.symm
  { tree :=
      ⟨mem, fun u a hua ↦ by
        let N := max n (u ++ [a]).length
        have hua' := (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mp hua
        exact (hiff u N (le_max_left _ _) (by simp [N]; omega)).mpr (Tree.mem_of_append hua')⟩
    sub := fun t ht ↦ ((iterCovering C n _ _).pushOne _).sub ht
    nonempty := by
      have h0 : ([] : List (T n).Alpha) ∈
          ((iterCovering C n n le_rfl).pushOne (truncExtendOne C σ n)).tree :=
        ((iterCovering C n n le_rfl).pushOne _).nonempty
      exact (hiff [] n le_rfl (by simp)).mpr h0
    even_unique := fun u hu heven ↦ by
      let N := max n (u.length + 1)
      have hu' := (hiff u N (le_max_left _ _) (by simp [N]; omega)).mp hu
      obtain ⟨a, ha, huniq⟩ := ((iterCovering C n N _).pushOne _).even_unique hu' heven
      refine ⟨a, (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mpr ha, fun b hb ↦ ?_⟩
      exact huniq b ((hiff (u ++ [b]) N (le_max_left _ _) (by simp [N]; omega)).mp hb)
    odd_all := fun u hu hodd a huaT ↦ by
      let N := max n (u.length + 1)
      have hu' := (hiff u N (le_max_left _ _) (by simp [N]; omega)).mp hu
      have ha' := ((iterCovering C n N _).pushOne _).odd_all hu' hodd a huaT
      exact (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mpr ha' }

private lemma mem_invLimStratOne_iff (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) {n N : ℕ} (hnN : n ≤ N) {t : List (T n).Alpha}
    (htN : t.length ≤ 2 * (k + N)) :
    t ∈ (invLimStratOne C σ n).tree ↔
      t ∈ ((iterCovering C n N hnN).pushOne (truncExtendOne C σ N)).tree := by
  have h1 := approxOne_stabilize C σ (le_max_left n t.length) (le_max_right N _)
    (t := t) (by omega)
  have h2 := approxOne_stabilize C σ hnN (le_max_left N (max n t.length)) (t := t) htN
  exact h1.trans h2.symm

private lemma pushOne_invLimStratOne_succ (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) (n : ℕ) :
    (C n).pushOne (invLimStratOne C σ (n + 1)) = invLimStratOne C σ n := by
  ext t
  let N := max (n + 1) t.length
  have hagree : ∀ s : List (T (n + 1)).Alpha, s.length ≤ t.length →
      (s ∈ (invLimStratOne C σ (n + 1)).tree ↔
        s ∈ ((iterCovering C (n + 1) N (le_max_left _ _)).pushOne
          (truncExtendOne C σ N)).tree) := fun s hs ↦
    mem_invLimStratOne_iff C σ (le_max_left _ _) (by omega)
  rw [(C n).pushOne_lipschitz hagree t le_rfl,
    ← iterCovering_pushOne_succ_left C (le_max_left _ _),
    ← mem_invLimStratOne_iff C σ (by omega) (by omega)]

private noncomputable def invLimStratTwo (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) (n : ℕ) : StrategyTwo (T n) :=
  let mem : Set (List (T n).Alpha) :=
    { t | t ∈ ((iterCovering C n (max n t.length) (le_max_left _ _)).pushTwo
        (truncExtendTwo C τ (max n t.length))).tree }
  have hiff (t : List (T n).Alpha) (N : ℕ) (hnN : n ≤ N) (htN : t.length ≤ 2 * (k + N)) :
      t ∈ mem ↔ t ∈ ((iterCovering C n N hnN).pushTwo (truncExtendTwo C τ N)).tree := by
    have h1 := approxTwo_stabilize C τ (le_max_left n t.length) (le_max_right N _)
      (t := t) (by omega)
    have h2 := approxTwo_stabilize C τ hnN (le_max_left N (max n t.length))
      (t := t) htN
    exact h1.trans h2.symm
  { tree :=
      ⟨mem, fun u a hua ↦ by
        let N := max n (u ++ [a]).length
        have hua' := (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mp hua
        exact (hiff u N (le_max_left _ _) (by simp [N]; omega)).mpr (Tree.mem_of_append hua')⟩
    sub := fun t ht ↦ ((iterCovering C n _ _).pushTwo _).sub ht
    nonempty := by
      have h0 : ([] : List (T n).Alpha) ∈
          ((iterCovering C n n le_rfl).pushTwo (truncExtendTwo C τ n)).tree :=
        ((iterCovering C n n le_rfl).pushTwo _).nonempty
      exact (hiff [] n le_rfl (by simp)).mpr h0
    even_all := fun u hu heven a huaT ↦ by
      let N := max n (u.length + 1)
      have hu' := (hiff u N (le_max_left _ _) (by simp [N]; omega)).mp hu
      have ha' := ((iterCovering C n N _).pushTwo _).even_all hu' heven a huaT
      exact (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mpr ha'
    odd_unique := fun u hu hodd ↦ by
      let N := max n (u.length + 1)
      have hu' := (hiff u N (le_max_left _ _) (by simp [N]; omega)).mp hu
      obtain ⟨a, ha, huniq⟩ := ((iterCovering C n N _).pushTwo _).odd_unique hu' hodd
      refine ⟨a, (hiff (u ++ [a]) N (le_max_left _ _) (by simp [N]; omega)).mpr ha, fun b hb ↦ ?_⟩
      exact huniq b ((hiff (u ++ [b]) N (le_max_left _ _) (by simp [N]; omega)).mp hb) }

private lemma mem_invLimStratTwo_iff (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) {n N : ℕ} (hnN : n ≤ N) {t : List (T n).Alpha}
    (htN : t.length ≤ 2 * (k + N)) :
    t ∈ (invLimStratTwo C τ n).tree ↔
      t ∈ ((iterCovering C n N hnN).pushTwo (truncExtendTwo C τ N)).tree := by
  have h1 := approxTwo_stabilize C τ (le_max_left n t.length) (le_max_right N _)
    (t := t) (by omega)
  have h2 := approxTwo_stabilize C τ hnN (le_max_left N (max n t.length)) (t := t) htN
  exact h1.trans h2.symm

private lemma pushTwo_invLimStratTwo_succ (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) (n : ℕ) :
    (C n).pushTwo (invLimStratTwo C τ (n + 1)) = invLimStratTwo C τ n := by
  ext t
  let N := max (n + 1) t.length
  have hagree : ∀ s : List (T (n + 1)).Alpha, s.length ≤ t.length →
      (s ∈ (invLimStratTwo C τ (n + 1)).tree ↔
        s ∈ ((iterCovering C (n + 1) N (le_max_left _ _)).pushTwo
          (truncExtendTwo C τ N)).tree) := fun s hs ↦
    mem_invLimStratTwo_iff C τ (le_max_left _ _) (by omega)
  rw [(C n).pushTwo_lipschitz hagree t le_rfl,
    ← iterCovering_pushTwo_succ_left C (le_max_left _ _),
    ← mem_invLimStratTwo_iff C τ (by omega) (by omega)]

private noncomputable def invLimLiftOne (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (σ : StrategyOne (invLimTree C)) (x₀ : ℕ → (T 0).Alpha)
    (hx₀ : x₀ ∈ PaperLib.SetTheory.Descriptive.body (invLimStratOne C σ 0).tree) :
    ∀ n : ℕ, { x : ℕ → (T n).Alpha // x ∈ PaperLib.SetTheory.Descriptive.body
      (invLimStratOne C σ n).tree }
  | 0 => ⟨x₀, hx₀⟩
  | n + 1 =>
    let prev := invLimLiftOne C σ x₀ hx₀ n
    have hprev : prev.val ∈ PaperLib.SetTheory.Descriptive.body ((C n).pushOne (invLimStratOne C σ
      (n + 1))).tree := by
      rw [pushOne_invLimStratOne_succ C σ n]; exact prev.property
    let hex := (C n).lift_one (invLimStratOne C σ (n + 1)) hprev
    ⟨hex.choose, hex.choose_spec.1⟩

private noncomputable def invLimLiftTwo (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n))
    (τ : StrategyTwo (invLimTree C)) (x₀ : ℕ → (T 0).Alpha)
    (hx₀ : x₀ ∈ PaperLib.SetTheory.Descriptive.body (invLimStratTwo C τ 0).tree) :
    ∀ n : ℕ, { x : ℕ → (T n).Alpha // x ∈ PaperLib.SetTheory.Descriptive.body
      (invLimStratTwo C τ n).tree }
  | 0 => ⟨x₀, hx₀⟩
  | n + 1 =>
    let prev := invLimLiftTwo C τ x₀ hx₀ n
    have hprev : prev.val ∈ PaperLib.SetTheory.Descriptive.body ((C n).pushTwo (invLimStratTwo C τ
      (n + 1))).tree := by
      rw [pushTwo_invLimStratTwo_succ C τ n]; exact prev.property
    let hex := (C n).lift_two (invLimStratTwo C τ (n + 1)) hprev
    ⟨hex.choose, hex.choose_spec.1⟩

/-- **Inverse Limit of Coverings** (Kechris Lemma 20.6): given a sequence of `(k + n)`-coverings
`C n : Covering (T (n + 1)) (T n) (k + n)`, the inverse limit `invLimTree C` forms a
`k`-covering of `T 0` with projection `invLimProj C 0`. -/
theorem exists_invLimCovering (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) :
    ∃ c : Covering (invLimTree C) (T 0) k, c.proj = invLimProj C 0 := by
  refine ⟨{
    proj := invLimProj C 0
    map_mem := fun _ hs ↦ hs 0
    inj_le := fun _ _ h₁ h₂ hl ↦ invLimRawTree_inj_le C 0 h₁ h₂ (by omega)
    surj_le := fun _ ht hl ↦ invLimRawTree_surj_le C 0 ht (by omega)
    pushOne := fun σ ↦ invLimStratOne C σ 0
    pushTwo := fun τ ↦ invLimStratTwo C τ 0
    lift_one := fun σ x₀ hx₀ ↦ by
      let liftSeq := invLimLiftOne C σ x₀ hx₀
      have hcoh (n : ℕ) (i : ℕ) : (C n).proj ((liftSeq (n + 1)).val i) = (liftSeq n).val i := by
        have hprev : (liftSeq n).val ∈ PaperLib.SetTheory.Descriptive.body ((C n).pushOne
          (invLimStratOne C σ (n +
            1))).tree :=
          by rw [pushOne_invLimStratOne_succ C σ n]; exact (liftSeq n).property
        dsimp only [liftSeq, invLimLiftOne]
        exact congrFun ((C n).lift_one (invLimStratOne C σ (n + 1)) hprev).choose_spec.2 i
      let y : ℕ → InvLimAlpha C := fun i ↦ ⟨fun n ↦ (liftSeq n).val i, fun n ↦ hcoh n i⟩
      refine ⟨y, fun m ↦ ?_, rfl⟩
      have hymT : seqPrefix y m ∈ invLimRawTree C := fun n ↦ by
        rw [map_seqPrefix_eq]
        exact (invLimStratOne C σ n).sub ((liftSeq n).property m)
      have hmapM : (seqPrefix y m).map (invLimProj C m) = seqPrefix (liftSeq m).val m :=
        map_seqPrefix_eq _ _ _
      have hm_in : (seqPrefix y m).map (invLimProj C m) ∈ (invLimStratOne C σ m).tree := by
        rw [hmapM]; exact (liftSeq m).property m
      rw [mem_invLimStratOne_iff C σ le_rfl (by simp; omega), iterCovering_self,
        Covering.id_pushOne, id_eq, mem_truncExtendOne_le C σ m hymT (by simp; omega)] at hm_in
      exact hm_in
    lift_two := fun τ x₀ hx₀ ↦ by
      let liftSeq := invLimLiftTwo C τ x₀ hx₀
      have hcoh (n : ℕ) (i : ℕ) : (C n).proj ((liftSeq (n + 1)).val i) = (liftSeq n).val i := by
        have hprev : (liftSeq n).val ∈ PaperLib.SetTheory.Descriptive.body ((C n).pushTwo
          (invLimStratTwo C τ (n +
            1))).tree :=
          by rw [pushTwo_invLimStratTwo_succ C τ n]; exact (liftSeq n).property
        dsimp only [liftSeq, invLimLiftTwo]
        exact congrFun ((C n).lift_two (invLimStratTwo C τ (n + 1)) hprev).choose_spec.2 i
      let y : ℕ → InvLimAlpha C := fun i ↦ ⟨fun n ↦ (liftSeq n).val i, fun n ↦ hcoh n i⟩
      refine ⟨y, fun m ↦ ?_, rfl⟩
      have hymT : seqPrefix y m ∈ invLimRawTree C := fun n ↦ by
        rw [map_seqPrefix_eq]
        exact (invLimStratTwo C τ n).sub ((liftSeq n).property m)
      have hmapM : (seqPrefix y m).map (invLimProj C m) = seqPrefix (liftSeq m).val m :=
        map_seqPrefix_eq _ _ _
      have hm_in : (seqPrefix y m).map (invLimProj C m) ∈ (invLimStratTwo C τ m).tree := by
        rw [hmapM]; exact (liftSeq m).property m
      rw [mem_invLimStratTwo_iff C τ le_rfl (by simp; omega), iterCovering_self,
        Covering.id_pushTwo, id_eq, mem_truncExtendTwo_le C τ m hymT (by simp; omega)] at hm_in
      exact hm_in
    pushOne_agree_le := fun σ s hs hl ↦ by
      rw [mem_invLimStratOne_iff C σ (Nat.zero_le 0) (by simp; omega), iterCovering_self,
        Covering.id_pushOne, id_eq, mem_truncExtendOne_le C σ 0 hs (by omega)]
    pushTwo_agree_le := fun τ s hs hl ↦ by
      rw [mem_invLimStratTwo_iff C τ (Nat.zero_le 0) (by simp; omega), iterCovering_self,
        Covering.id_pushTwo, id_eq, mem_truncExtendTwo_le C τ 0 hs (by omega)]
    pushOne_lipschitz := fun σ₁ σ₂ m hagree t ht ↦ by
      rw [mem_invLimStratOne_iff C σ₁ (Nat.zero_le m) (by omega),
        mem_invLimStratOne_iff C σ₂ (Nat.zero_le m) (by omega)]
      refine (iterCovering C 0 m (Nat.zero_le m)).pushOne_lipschitz (m := m) ?_ t ht
      intro u hu
      by_cases huT : u ∈ (T m).tree
      · obtain ⟨s, hsT, hmap⟩ := invLimRawTree_surj_le C m huT (by omega)
        have hslen : s.length ≤ m := by
          rw [← List.length_map (invLimProj C m), hmap]; exact hu
        rw [← hmap, mem_truncExtendOne_le C σ₁ m hsT (by omega),
          mem_truncExtendOne_le C σ₂ m hsT (by omega)]
        exact hagree s hslen
      · exact iff_of_false (fun h ↦ huT ((truncExtendOne C σ₁ m).sub h))
          (fun h ↦ huT ((truncExtendOne C σ₂ m).sub h))
    pushTwo_lipschitz := fun τ₁ τ₂ m hagree t ht ↦ by
      rw [mem_invLimStratTwo_iff C τ₁ (Nat.zero_le m) (by omega),
        mem_invLimStratTwo_iff C τ₂ (Nat.zero_le m) (by omega)]
      refine (iterCovering C 0 m (Nat.zero_le m)).pushTwo_lipschitz (m := m) ?_ t ht
      intro u hu
      by_cases huT : u ∈ (T m).tree
      · obtain ⟨s, hsT, hmap⟩ := invLimRawTree_surj_le C m huT (by omega)
        have hslen : s.length ≤ m := by
          rw [← List.length_map (invLimProj C m), hmap]; exact hu
        rw [← hmap, mem_truncExtendTwo_le C τ₁ m hsT (by omega),
          mem_truncExtendTwo_le C τ₂ m hsT (by omega)]
        exact hagree s hslen
      · exact iff_of_false (fun h ↦ huT ((truncExtendTwo C τ₁ m).sub h))
          (fun h ↦ huT ((truncExtendTwo C τ₂ m).sub h))
  }, rfl⟩

/-- The level-`n` projection `invLimProj C n` pulls back `IsOpenIn (T n)` sets to
`IsOpenIn (invLimTree C)`. -/
lemma invLimProj_preimage_isOpenIn (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ)
    {A : Set (ℕ → (T n).Alpha)} (hA : IsOpenIn (T n) A) :
    IsOpenIn (invLimTree C) ((fun x ↦ invLimProj C n ∘ x) ⁻¹' A) := by
  intro x hxT hxA
  have hxn : invLimProj C n ∘ x ∈ PaperLib.SetTheory.Descriptive.body (T n).tree := fun m ↦ by
    rw [← map_seqPrefix_eq]; exact hxT m n
  obtain ⟨m, hm⟩ := hA (invLimProj C n ∘ x) hxn hxA
  refine ⟨m, fun y hyT hpref ↦ hm (invLimProj C n ∘ y) (fun r ↦ by
    rw [← map_seqPrefix_eq]; exact hyT r n) ?_⟩
  rw [← map_seqPrefix_eq, ← map_seqPrefix_eq, hpref]

/-- Every level-`n` projection factors `invLimProj C 0` through `iterCovering C 0 n`. -/
lemma invLimProj_zero_eq (C : ∀ n : ℕ, Covering (T (n + 1)) (T n) (k + n)) (n : ℕ)
    (x : ℕ → InvLimAlpha C) :
    invLimProj C 0 ∘ x = (iterCovering C 0 n (Nat.zero_le n)).proj ∘ (invLimProj C n ∘ x) :=
  funext fun i ↦ (iterCovering_proj_invLimProj C (Nat.zero_le n) (x i)).symm

end InverseLimit

section OpenDeterminacyOnTrees

/-- Transfer determinacy of an extended full-space payoff `X : Set (ℕ → T.Alpha)`—where Player I
wins whenever Player II first exits `T.tree`, Player II wins whenever Player I first exits
`T.tree`, and `X` agrees with `A` on `Tree.body T.tree`—to subtree-strategy determinacy on `T`.
-/
theorem isDeterminedIn_of_isDetermined_extension (T : PrunedTree)
    {A X : Set (ℕ → T.Alpha)}
    (hE₂ : ∀ x : ℕ → T.Alpha, ∀ r : ℕ,
      seqPrefix x (2 * r + 1) ∈ T.tree → seqPrefix x (2 * r + 2) ∉ T.tree → x ∈ X)
    (hE₁ : ∀ x : ℕ → T.Alpha, ∀ r : ℕ,
      seqPrefix x (2 * r) ∈ T.tree → seqPrefix x (2 * r + 1) ∉ T.tree → x ∉ X)
    (hagree : ∀ x ∈ PaperLib.SetTheory.Descriptive.body T.tree, x ∈ X ↔ x ∈ A)
    (hdet : IsDetermined X) :
    (∃ σ : StrategyOne T, PaperLib.SetTheory.Descriptive.body σ.tree ⊆ A) ∨
      (∃ τ : StrategyTwo T, PaperLib.SetTheory.Descriptive.body τ.tree ⊆ Aᶜ) := by
  rcases exists_tree_preserving_strategy_of_isDetermined_extension
      T.pruned T.nonempty hE₂ hE₁ hdet with ⟨σ, hT, hwin⟩ | ⟨τ, hT, hwin⟩
  · let S₁ : Set (List T.Alpha) :=
      { u : List T.Alpha | u ∈ T.tree ∧
          ∀ j : ℕ, (hj : 2 * j < u.length) →
            u[2 * j] = σ ⟨u.take (2 * j), ⟨j, by
              rw [List.length_take, Nat.min_eq_left hj.le, two_mul]⟩⟩ }
    have hS₁_tree : ∀ ⦃u : List T.Alpha⦄ ⦃a : T.Alpha⦄, u ++ [a] ∈ S₁ → u ∈ S₁ := by
      intro u a ⟨huaT, hstep⟩
      refine ⟨Tree.mem_of_append huaT, fun j hj ↦ ?_⟩
      have h1 := hstep j (by simp; omega)
      rw [List.getElem_append_left hj] at h1
      simpa [List.take_append_of_le_length hj.le] using h1
    let σT : StrategyOne T :=
      { tree := ⟨S₁, hS₁_tree⟩
        sub := fun _ hu ↦ hu.1
        nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
        even_unique := fun u hu he ↦ by
          refine ⟨σ ⟨u, he⟩, ⟨hT ⟨u, he⟩ hu.1, fun j hj ↦ ?_⟩, fun b' hb' ↦ ?_⟩
          · rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt | heq
            · rw [List.getElem_append_left hlt]
              simpa [List.take_append_of_le_length hlt.le] using hu.2 j hlt
            · rw [List.getElem_append_right (by omega), List.getElem_singleton]
              exact congrArg σ (Subtype.ext (by simp [heq]))
          · rcases he with ⟨r, hr⟩
            have hstep := hb'.2 r (by simp; omega)
            have hlen_u : u.length = 2 * r := by omega
            rw [List.getElem_append_right (by omega), List.getElem_singleton] at hstep
            exact hstep.trans (congrArg σ (Subtype.ext (by simp [hlen_u])))
        odd_all := fun u hu ho _ hubT ↦ by
          refine ⟨hubT, fun j hj ↦ ?_⟩
          have hlt : 2 * j < u.length := by
            rcases ho with ⟨r, _⟩; simp only [List.length_append, List.length_singleton] at hj
            omega
          rw [List.getElem_append_left hlt]
          simpa [List.take_append_of_le_length hlt.le] using hu.2 j hlt }
    refine Or.inl ⟨σT, fun x hx ↦ ?_⟩
    have hxT : x ∈ PaperLib.SetTheory.Descriptive.body T.tree := fun n ↦ σT.sub (hx n)
    have hx_fol : FollowsOne σ x := fun j ↦ by
      have h2j := (hx (2 * j + 1)).2 j (by simp)
      simpa using h2j
    exact (hagree x hxT).mp (hwin x hxT hx_fol)
  · let S₂ : Set (List T.Alpha) :=
      { u : List T.Alpha | u ∈ T.tree ∧
          ∀ j : ℕ, (hj : 2 * j + 1 < u.length) →
            u[2 * j + 1] = τ ⟨u.take (2 * j + 1), ⟨j, by
              rw [List.length_take, Nat.min_eq_left hj.le]⟩⟩ }
    have hS₂_tree : ∀ ⦃u : List T.Alpha⦄ ⦃a : T.Alpha⦄, u ++ [a] ∈ S₂ → u ∈ S₂ := by
      intro u a ⟨huaT, hstep⟩
      refine ⟨Tree.mem_of_append huaT, fun j hj ↦ ?_⟩
      have h1 := hstep j (by simp; omega)
      rw [List.getElem_append_left hj] at h1
      simpa [List.take_append_of_le_length hj.le] using h1
    let τT : StrategyTwo T :=
      { tree := ⟨S₂, hS₂_tree⟩
        sub := fun _ hu ↦ hu.1
        nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
        even_all := fun u hu he _ huaT ↦ by
          refine ⟨huaT, fun j hj ↦ ?_⟩
          have hlt : 2 * j + 1 < u.length := by
            rcases he with ⟨r, _⟩; simp only [List.length_append, List.length_singleton] at hj
            omega
          rw [List.getElem_append_left hlt]
          simpa [List.take_append_of_le_length hlt.le] using hu.2 j hlt
        odd_unique := fun u hu ho ↦ by
          refine ⟨τ ⟨u, ho⟩, ⟨hT ⟨u, ho⟩ hu.1, fun j hj ↦ ?_⟩, fun b' hb' ↦ ?_⟩
          · rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt | heq
            · rw [List.getElem_append_left hlt]
              simpa [List.take_append_of_le_length hlt.le] using hu.2 j hlt
            · rw [List.getElem_append_right (by omega), List.getElem_singleton]
              exact congrArg τ (Subtype.ext (by simp [heq]))
          · rcases ho with ⟨r, hr⟩
            have hstep := hb'.2 r (by simp; omega)
            rw [List.getElem_append_right (by omega), List.getElem_singleton] at hstep
            exact hstep.trans (congrArg τ (Subtype.ext (by simp [hr]))) }
    refine Or.inr ⟨τT, fun x hx hxA ↦ ?_⟩
    have hxT : x ∈ PaperLib.SetTheory.Descriptive.body T.tree := fun n ↦ τT.sub (hx n)
    have hx_fol : FollowsTwo τ x := fun j ↦ by
      have h2j1 := (hx (2 * j + 2)).2 j (by simp)
      simpa using h2j1
    exact hwin x hxT hx_fol ((hagree x hxT).mpr hxA)

/-- **Open Determinacy on arbitrary pruned trees**: every `IsOpenIn T` payoff on a pruned tree `T`
is determined via subtree strategies `StrategyOne T` / `StrategyTwo T`. -/
theorem isDetermined_of_isOpenIn (T : PrunedTree) {A : Set (ℕ → T.Alpha)} (hA : IsOpenIn T A) :
    (∃ σ : StrategyOne T, PaperLib.SetTheory.Descriptive.body σ.tree ⊆ A) ∨
      (∃ τ : StrategyTwo T, PaperLib.SetTheory.Descriptive.body τ.tree ⊆ Aᶜ) := by
  let : TopologicalSpace T.Alpha := ⊥
  have : DiscreteTopology T.Alpha := ⟨rfl⟩
  let E₂ : Set (ℕ → T.Alpha) :=
    ⋃ (s : List T.Alpha) (_ : Odd s.length) (_ : s ∈ T.tree) (b : T.Alpha) (_ : s ++ [b] ∉ T.tree),
      wordCylinder (s ++ [b])
  have hE₂_open : IsOpen E₂ :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder _
  let U : Set (ℕ → T.Alpha) :=
    ⋃ (s : List T.Alpha) (_ : s ∈ T.tree)
      (_ : ∀ y ∈ PaperLib.SetTheory.Descriptive.body T.tree, seqPrefix y s.length = s → y ∈ A),
      wordCylinder s
  have hU_open : IsOpen U :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder _
  let X : Set (ℕ → T.Alpha) := E₂ ∪ (PaperLib.SetTheory.Descriptive.body T.tree ∩ U)
  have hX_obc : IsOpenBooleanComb X :=
    hE₂_open.isOpenBooleanComb.union
      ((PaperLib.SetTheory.Descriptive.isClosed_body T.tree).isOpenBooleanComb.inter
        hU_open.isOpenBooleanComb)
  have hE₂_step : ∀ x : ℕ → T.Alpha, ∀ r : ℕ,
      seqPrefix x (2 * r + 1) ∈ T.tree → seqPrefix x (2 * r + 2) ∉ T.tree → x ∈ E₂ := by
    intro x r hin hout
    simp only [E₂, mem_iUnion]
    refine ⟨seqPrefix x (2 * r + 1), odd_length_seqPrefix_two_mul_add_one x r, hin,
      x (2 * r + 1), ?_, ?_⟩
    · rwa [← seqPrefix_succ]
    · rw [← seqPrefix_succ]; exact self_mem_wordCylinder_seqPrefix x (2 * r + 2)
  refine isDeterminedIn_of_isDetermined_extension T
    (fun x r hin hout ↦ Or.inl (hE₂_step x r hin hout))
    (fun x r hin hout hxX ↦ ?_) (fun x hxT ↦ ?_) hX_obc.isDetermined
  · rcases hxX with hxE₂ | ⟨hxBody, _⟩
    · simp only [E₂, mem_iUnion] at hxE₂
      rcases hxE₂ with ⟨s, hsOdd, hsIn, b, hsOut, hcyl⟩
      have hpref := mem_wordCylinder_iff_seqPrefix_eq.mp hcyl
      rcases le_or_gt (s ++ [b]).length (2 * r) with hle | hgt
      · exact hsOut (hpref ▸ Tree.mem_of_prefix (seqPrefix_prefix_of_le x hle) hin)
      · have hge : 2 * r + 1 ≤ s.length := by
          rcases hsOdd with ⟨j, hj⟩
          simp only [List.length_append, List.length_singleton] at hgt; omega
        have hpref_s : seqPrefix x s.length = s := by
          have h1 := congrArg (List.take s.length) hpref
          rwa [take_seqPrefix, Nat.min_eq_left (by simp), List.take_left] at h1
        rw [← hpref_s] at hsIn
        exact hout (Tree.mem_of_prefix (seqPrefix_prefix_of_le x hge) hsIn)
    · exact hout (hxBody (2 * r + 1))
  · refine ⟨fun hxX ↦ ?_, fun hxA ↦ ?_⟩
    · rcases hxX with hxE₂ | ⟨_, hxU⟩
      · simp only [E₂, mem_iUnion] at hxE₂
        rcases hxE₂ with ⟨s, _, _, b, hsOut, hcyl⟩
        exact absurd ((mem_wordCylinder_iff_seqPrefix_eq.mp hcyl) ▸ hxT (s ++ [b]).length) hsOut
      · simp only [U, mem_iUnion] at hxU
        rcases hxU with ⟨s, _, hsA, hxs⟩
        exact hsA x hxT (mem_wordCylinder_iff_seqPrefix_eq.mp hxs)
    · obtain ⟨n, hn⟩ := hA x hxT hxA
      refine Or.inr ⟨hxT, ?_⟩
      simp only [U, mem_iUnion]
      exact ⟨seqPrefix x n, hxT n, fun y hyT hpref ↦ hn y hyT (by simpa using hpref),
        self_mem_wordCylinder_seqPrefix x n⟩

/-- Bridge from subtree-strategy determinacy on `baireTree` to `Descriptive.IsDetermined`. -/
theorem isDetermined_of_baireTree {A : Set (ℕ → ℕ)}
    (hdet : (∃ σ : StrategyOne baireTree, PaperLib.SetTheory.Descriptive.body σ.tree ⊆ A) ∨
      (∃ τ : StrategyTwo baireTree, PaperLib.SetTheory.Descriptive.body τ.tree ⊆ Aᶜ)) :
    IsDetermined A := by
  classical
  rcases hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · let f : PlayerOneStrategy ℕ := fun s ↦
      if hs : s.val ∈ σ.tree then (σ.even_unique hs s.property).choose else 0
    refine Or.inl ⟨f, fun x hx ↦ hσ fun n ↦ ?_⟩
    induction n with
    | zero => simpa using σ.nonempty
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have hfx := hx j
        simp only [f, ih, dite_true] at hfx
        rw [hfx]
        exact (σ.even_unique ih (even_length_seqPrefix_two_mul x j)).choose_spec.1
      · exact σ.odd_all ih (odd_length_seqPrefix_two_mul_add_one x j) (x (2 * j + 1)) trivial
  · let g : PlayerTwoStrategy ℕ := fun s ↦
      if hs : s.val ∈ τ.tree then (τ.odd_unique hs s.property).choose else 0
    refine Or.inr ⟨g, fun x hx ↦ hτ fun n ↦ ?_⟩
    induction n with
    | zero => simpa using τ.nonempty
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact τ.even_all ih (even_length_seqPrefix_two_mul x j) (x (2 * j)) trivial
      · have hgx := hx j
        simp only [g, ih, dite_true] at hgx
        rw [hgx]
        exact (τ.odd_unique ih (odd_length_seqPrefix_two_mul_add_one x j)).choose_spec.1

end OpenDeterminacyOnTrees

end Descriptive
