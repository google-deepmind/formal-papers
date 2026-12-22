module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Steiner Triple Designs, Subsystem Closure, Isomorphisms, and Admissible Orders

Steiner triple designs (`IsSteinerTriple`) on finite block families `blocks : Finset (Finset V)`,
their associated linear `3`-uniform hypergraphs (`SteinerTriple.toHypergraph`), incident block
pencils (`SteinerTriple.blocksContaining`), canonical third-point operations
(`SteinerTriple.third`), subsystems (`SteinerTriple.IsSubsystem`), bundled subsystem
`ClosureOperator` (`SteinerTriple.closure`), restricted block families
(`SteinerTriple.restrictBlocks`), unique blocks through pairs (`SteinerTriple.blockOfPair`),
transport along equivalences (`SteinerTriple.map`), bundled isomorphisms (`SteinerTriple.Iso`) and
automorphism groups (`SteinerTriple.Aut`), admissible orders (`SteinerTriple.IsAdmissibleOrder`),
bidirectional bridges with `(v, 3, 1)`-BIBDs (`Finset.IsBIBD`) and
`Configuration.IsSteinerTwoDesign`, point-pencil and block counting identities, order-`3`
characterization and uniqueness (`STS(3)`), and concrete order-`3` and order-`7` (Fano plane)
witnesses.

## Main declarations

- `IsSteinerTriple`, `isSteinerTriple_iff`: `Prop`-valued mixin class asserting that every block in
  `blocks` has cardinality `3` and every pair of distinct points lies in a unique block.
- `SteinerTriple.toHypergraph`, `SteinerTriple.isLinear_toHypergraph`: undirected `3`-uniform
  `Hypergraph` associated to `blocks` and its linearity.
- `SteinerTriple.blockOfPair`, `SteinerTriple.blocksContaining`, `SteinerTriple.thirdCandidates`,
  `SteinerTriple.third`: unique block through a pair, incident block pencil, candidate third
  points, and canonical third-point operation with self-cancellation laws.
- `SteinerTriple.IsSubsystem`, `SteinerTriple.closure`, `SteinerTriple.restrictBlocks`: subsystems
  closed under `SteinerTriple.third`, bundled `ClosureOperator (Set V)` for subsystem closure, and
  restricted block family on `Z : Set V`.
- `SteinerTriple.map`, `SteinerTriple.Iso`, `SteinerTriple.Aut`, `SteinerTriple.instGroupAut`:
  equivalence transport, bundled block-preserving isomorphisms, and the automorphism group under
  composition.
- `SteinerTriple.IsAdmissibleOrder`, `SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD`,
  `SteinerTriple.two_mul_card_blocksContaining`, `SteinerTriple.three_mul_card_blocks`,
  `SteinerTriple.isAdmissibleOrder_card`, `SteinerTriple.three_le_card_of_one_lt`,
  `SteinerTriple.blocks_eq_singleton_univ_of_card_eq_three`,
  `SteinerTriple.isoFinThreeBlocksOfEquiv`, `SteinerTriple.nonempty_iso_of_card_eq_three`,
  `SteinerTriple.finThreeBlocks`, `SteinerTriple.fanoBlocks`,
  `SteinerTriple.not_isSteinerTriple_empty_fin_three`: BIBD and `Configuration` bridges, counting
  and admissibility theorems, characterization and uniqueness of `STS(3)`, and `[Nontrivial]`
  witnesses on `Fin 3` and `Fin 7`.
-/

@[expose] public section

open Finset

section SteinerTripleDefs

/-- A finite family `blocks : Finset (Finset V)` on `V` is a *Steiner triple design*
(`IsSteinerTriple`) if every block has cardinality `3` and every pair of distinct points `x ≠ y` in
`V` lies in a unique block of `blocks`. -/
class IsSteinerTriple {V : Type*} (blocks : Finset (Finset V)) : Prop where
  /-- Every block in `blocks` has cardinality `3`. -/
  card_eq_three : ∀ B ∈ blocks, #B = 3
  /-- Every pair of distinct points in `V` belongs to a unique block in `blocks`. -/
  existsUnique_block : ∀ ⦃x y : V⦄, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- Explicit characterization of `IsSteinerTriple`. -/
@[simp, grind =] lemma isSteinerTriple_iff {V : Type*} (blocks : Finset (Finset V)) :
    IsSteinerTriple blocks ↔
      (∀ B ∈ blocks, #B = 3) ∧ ∀ ⦃x y : V⦄, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B :=
  ⟨fun h ↦ ⟨h.card_eq_three, h.existsUnique_block⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace SteinerTriple

variable {V : Type*}

/-- Two blocks of a Steiner triple design sharing two distinct points are equal. -/
lemma eq_of_mem_of_mem {blocks : Finset (Finset V)} [hS : IsSteinerTriple blocks]
    {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocks) (hB₂ : B₂ ∈ blocks) {x y : V} (hxy : x ≠ y)
    (hx₁ : x ∈ B₁) (hy₁ : y ∈ B₁) (hx₂ : x ∈ B₂) (hy₂ : y ∈ B₂) : B₁ = B₂ :=
  (hS.existsUnique_block hxy).unique ⟨hB₁, hx₁, hy₁⟩ ⟨hB₂, hx₂, hy₂⟩

/-- Every block `B ∈ blocks` in a Steiner triple design has cardinality `3`. -/
lemma card_of_mem {blocks : Finset (Finset V)} [hS : IsSteinerTriple blocks]
    {B : Finset V} (hB : B ∈ blocks) : #B = 3 := hS.card_eq_three B hB

/-- Every block of a Steiner triple design is nonempty. -/
lemma nonempty_of_mem {blocks : Finset (Finset V)} [IsSteinerTriple blocks]
    {B : Finset V} (hB : B ∈ blocks) : B.Nonempty :=
  card_pos.mp (by rw [card_of_mem hB]; decide)

/-- The undirected `Hypergraph V` on `Set.univ` whose hyperedges are the underlying sets of
`blocks`. -/
def toHypergraph (blocks : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun B : Finset V ↦ (B : Set V)) '' (blocks : Set (Finset V))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `SteinerTriple.toHypergraph blocks` is `Set.univ`. -/
@[simp] lemma toHypergraph_vertexSet (blocks : Finset (Finset V)) :
    (toHypergraph blocks).vertexSet = Set.univ := rfl

/-- The edge set of `SteinerTriple.toHypergraph blocks` consists of the coerced blocks. -/
@[simp] lemma toHypergraph_edgeSet (blocks : Finset (Finset V)) :
    (toHypergraph blocks).edgeSet =
      (fun B : Finset V ↦ (B : Set V)) '' (blocks : Set (Finset V)) := rfl

/-- Definitional unfolding of `SteinerTriple.toHypergraph`. -/
lemma toHypergraph_def (blocks : Finset (Finset V)) :
    toHypergraph blocks =
      { vertexSet := Set.univ
        edgeSet := (fun B : Finset V ↦ (B : Set V)) '' (blocks : Set (Finset V))
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The hypergraph `SteinerTriple.toHypergraph` of a Steiner triple design is linear. -/
theorem isLinear_toHypergraph (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    (toHypergraph blocks).IsLinear := by
  rw [Hypergraph.isLinear_def]
  rintro e₁ ⟨B₁, hB₁, rfl⟩ e₂ ⟨B₂, hB₂, rfl⟩ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  by_contra hxy
  exact hne (congrArg SetLike.coe (eq_of_mem_of_mem hB₁ hB₂ hxy hx₁ hy₁ hx₂ hy₂))

/-- Unique block in `blocks` containing distinct points `a ≠ b`. -/
noncomputable def blockOfPair (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : Finset V := (hS.existsUnique_block hab).choose

/-- Definitional unfolding of `SteinerTriple.blockOfPair`. -/
lemma blockOfPair_def (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : blockOfPair blocks hab = (hS.existsUnique_block hab).choose := rfl

/-- `SteinerTriple.blockOfPair blocks hab` belongs to `blocks`. -/
@[simp] lemma blockOfPair_mem (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : blockOfPair blocks hab ∈ blocks :=
  (hS.existsUnique_block hab).choose_spec.1.1

/-- The first point `a` belongs to `SteinerTriple.blockOfPair blocks hab`. -/
@[simp] lemma fst_mem_blockOfPair (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : a ∈ blockOfPair blocks hab :=
  (hS.existsUnique_block hab).choose_spec.1.2.1

/-- The second point `b` belongs to `SteinerTriple.blockOfPair blocks hab`. -/
@[simp] lemma snd_mem_blockOfPair (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : b ∈ blockOfPair blocks hab :=
  (hS.existsUnique_block hab).choose_spec.1.2.2

/-- Every block `SteinerTriple.blockOfPair blocks hab` has cardinality `3`. -/
@[simp, grind =] lemma card_blockOfPair (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : #(blockOfPair blocks hab) = 3 :=
  card_of_mem (blockOfPair_mem blocks hab)

/-- Any block `B ∈ blocks` containing two distinct points `a ≠ b` equals `blockOfPair`. -/
lemma eq_blockOfPair {blocks : Finset (Finset V)} [hS : IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) {B : Finset V} (hB : B ∈ blocks) (ha : a ∈ B) (hb : b ∈ B) :
    B = blockOfPair blocks hab := (hS.existsUnique_block hab).choose_spec.2 B ⟨hB, ha, hb⟩

/-- For any block `B ∈ blocks` and distinct `a, b ∈ B`, there exists `c ∈ B` distinct from `a` and
`b` with `(B : Set V) = {a, b, c}`. -/
lemma exists_eq_triple_of_mem {blocks : Finset (Finset V)} [IsSteinerTriple blocks]
    {B : Finset V} (hB : B ∈ blocks) {a b : V} (hab : a ≠ b) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ (B : Set V) = {a, b, c} := by
  classical
  have hcard : #((B.erase b).erase a) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab, ha⟩), card_erase_of_mem hb, card_of_mem hB]
  obtain ⟨c, hc⟩ := card_eq_one.mp hcard
  have hmem : c ∈ (B.erase b).erase a := hc ▸ mem_singleton_self c
  rw [mem_erase, mem_erase] at hmem
  refine ⟨c, hmem.1, hmem.2.1, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hx' : x ∈ (B.erase b).erase a := mem_erase.mpr ⟨hxa, mem_erase.mpr ⟨hxb, hx⟩⟩
        rw [hc, mem_singleton] at hx'; exact Or.inr (Or.inr hx')
  · rintro (rfl | rfl | rfl); exacts [ha, hb, hmem.2.2]

variable [DecidableEq V]

/-- Finset of blocks in `blocks` containing `x : V`. -/
def blocksContaining (blocks : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  blocks.filter (x ∈ ·)

/-- Definitional unfolding of `SteinerTriple.blocksContaining`. -/
lemma blocksContaining_def (blocks : Finset (Finset V)) (x : V) :
    blocksContaining blocks x = blocks.filter (x ∈ ·) := rfl

/-- A block `B` lies in `SteinerTriple.blocksContaining blocks x` iff `B ∈ blocks` and
`x ∈ B`. -/
@[simp, grind =] lemma mem_blocksContaining {blocks : Finset (Finset V)} {x : V} {B : Finset V} :
    B ∈ blocksContaining blocks x ↔ B ∈ blocks ∧ x ∈ B := mem_filter

/-- Candidate third points for `x, y : V` in `blocks`. -/
def thirdCandidates (blocks : Finset (Finset V)) (x y : V) : Finset V :=
  (blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)).biUnion (fun B ↦ (B.erase y).erase x)

/-- Definitional unfolding of `SteinerTriple.thirdCandidates`. -/
lemma thirdCandidates_def (blocks : Finset (Finset V)) (x y : V) :
    thirdCandidates blocks x y =
      (blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B)).biUnion (fun B ↦ (B.erase y).erase x) := rfl

/-- Membership characterization for `SteinerTriple.thirdCandidates`. -/
@[simp, grind =] lemma mem_thirdCandidates_iff {blocks : Finset (Finset V)} {x y z : V} :
    z ∈ thirdCandidates blocks x y ↔ z ≠ x ∧ z ≠ y ∧ ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B := by
  simp only [thirdCandidates, mem_biUnion, mem_filter, mem_erase]
  exact ⟨fun ⟨B, ⟨hB, hx, hy⟩, hzx, hzy, hzB⟩ ↦ ⟨hzx, hzy, B, hB, hx, hy, hzB⟩,
    fun ⟨hzx, hzy, B, hB, hx, hy, hzB⟩ ↦ ⟨B, ⟨hB, hx, hy⟩, hzx, hzy, hzB⟩⟩

private lemma thirdCandidates_comm (blocks : Finset (Finset V)) (x y : V) :
    thirdCandidates blocks x y = thirdCandidates blocks y x := by
  ext z; simp only [mem_thirdCandidates_iff]; tauto

private lemma card_thirdCandidates_of_ne (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks]
    {x y : V} (hxy : x ≠ y) : #(thirdCandidates blocks x y) = 1 := by
  obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := hS.existsUnique_block hxy
  have hfilt : blocks.filter (fun B' ↦ x ∈ B' ∧ y ∈ B') = {B} := by
    ext B'; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hB', hx', hy'⟩ ↦ eq_of_mem_of_mem hB' hB hxy hx' hy' hx hy,
      fun h ↦ h ▸ ⟨hB, hx, hy⟩⟩
  rw [thirdCandidates, hfilt, singleton_biUnion,
    card_erase_of_mem (mem_erase.mpr ⟨hxy, hx⟩), card_erase_of_mem hy, hS.card_eq_three B hB]

/-- Canonical third-point operation associated to `blocks` on `V`: `x` when `x = y`, the unique
element of `thirdCandidates blocks x y` when that candidate finset has cardinality `1`, and `x`
otherwise. -/
def third (blocks : Finset (Finset V)) (x y : V) : V :=
  if x = y then x
  else if hs : #(thirdCandidates blocks x y) = 1 then
    (thirdCandidates blocks x y).choose (fun _ ↦ True)
      (let ⟨a, ha⟩ := card_eq_one.mp hs
       ⟨a, ⟨ha ▸ mem_singleton_self a, trivial⟩, fun _ ⟨hb, _⟩ ↦ mem_singleton.mp (ha ▸ hb)⟩)
  else x

/-- Definitional unfolding of `SteinerTriple.third`. -/
lemma third_def (blocks : Finset (Finset V)) (x y : V) :
    third blocks x y =
      if x = y then x
      else if hs : #(thirdCandidates blocks x y) = 1 then
        (thirdCandidates blocks x y).choose (fun _ ↦ True)
          (let ⟨a, ha⟩ := card_eq_one.mp hs
           ⟨a, ⟨ha ▸ mem_singleton_self a, trivial⟩, fun _ ⟨hb, _⟩ ↦ mem_singleton.mp (ha ▸ hb)⟩)
      else x := rfl

/-- `SteinerTriple.third` is idempotent: `third blocks x x = x`. -/
@[simp, grind =] lemma third_self (blocks : Finset (Finset V)) (x : V) :
    third blocks x x = x := by simp [third]

private lemma third_mem_thirdCandidates_of_ne (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    {x y : V} (hxy : x ≠ y) : third blocks x y ∈ thirdCandidates blocks x y := by
  have hcard := card_thirdCandidates_of_ne blocks hxy
  simp only [third, hxy, ↓reduceIte, hcard, ↓reduceDIte]
  exact choose_mem (fun _ ↦ True) _ _

private lemma third_eq_iff_mem_thirdCandidates_of_ne {blocks : Finset (Finset V)}
    [IsSteinerTriple blocks] {x y z : V} (hxy : x ≠ y) :
    third blocks x y = z ↔ z ∈ thirdCandidates blocks x y := by
  obtain ⟨w, hw⟩ := card_eq_one.mp (card_thirdCandidates_of_ne blocks hxy)
  have hmem := hw ▸ third_mem_thirdCandidates_of_ne blocks hxy
  rw [mem_singleton] at hmem; rw [hw, ← hmem, mem_singleton, eq_comm]

/-- Commutativity of `SteinerTriple.third` in a Steiner triple design. -/
lemma third_comm (blocks : Finset (Finset V)) [IsSteinerTriple blocks] (x y : V) :
    third blocks x y = third blocks y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [third_eq_iff_mem_thirdCandidates_of_ne hxy, thirdCandidates_comm]
    exact third_mem_thirdCandidates_of_ne blocks hxy.symm

/-- Left self-cancellation `third blocks x (third blocks x y) = y`. -/
@[simp, grind =] lemma third_third_left (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    (x y : V) : third blocks x (third blocks x y) = y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases mem_thirdCandidates_iff.mp (third_mem_thirdCandidates_of_ne blocks hxy) with
      ⟨hzx, hzy, B, hB, hxB, hyB, hzB⟩
    rw [third_eq_iff_mem_thirdCandidates_of_ne hzx.symm, mem_thirdCandidates_iff]
    exact ⟨hxy.symm, hzy.symm, B, hB, hxB, hzB, hyB⟩

/-- Right self-cancellation `third blocks (third blocks x y) y = x`. -/
@[simp, grind =] lemma third_third_right (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    (x y : V) : third blocks (third blocks x y) y = x := by
  rw [third_comm blocks (third blocks x y) y, third_comm blocks x y, third_third_left]

/-- For distinct `a ≠ b` in a Steiner triple design, `(blockOfPair blocks hab : Set V) =
{a, b, third blocks a b}`. -/
lemma coe_blockOfPair_eq_insert_third (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    {a b : V} (hab : a ≠ b) : (blockOfPair blocks hab : Set V) = {a, b, third blocks a b} := by
  obtain ⟨c, hca, hcb, hset⟩ := exists_eq_triple_of_mem (blockOfPair_mem blocks hab) hab
    (fst_mem_blockOfPair blocks hab) (snd_mem_blockOfPair blocks hab)
  have hcB : c ∈ blockOfPair blocks hab := by rw [← mem_coe, hset]; simp
  have hthird : third blocks a b = c := by
    rw [third_eq_iff_mem_thirdCandidates_of_ne hab, mem_thirdCandidates_iff]
    exact ⟨hca, hcb, blockOfPair blocks hab, blockOfPair_mem blocks hab,
      fst_mem_blockOfPair blocks hab, snd_mem_blockOfPair blocks hab, hcB⟩
  rw [hthird, hset]

/-- A subset `Z ⊆ V` is a *subsystem* with respect to `blocks` if it is closed under `third`. -/
class IsSubsystem (blocks : Finset (Finset V)) (Z : Set V) : Prop where
  /-- Closure of `Z` under `SteinerTriple.third`. -/
  third_mem : ∀ ⦃x : V⦄, x ∈ Z → ∀ ⦃y : V⦄, y ∈ Z → third blocks x y ∈ Z

/-- Explicit characterization of `SteinerTriple.IsSubsystem`. -/
@[simp, grind =] lemma isSubsystem_iff (blocks : Finset (Finset V)) (Z : Set V) :
    IsSubsystem blocks Z ↔ ∀ ⦃x : V⦄, x ∈ Z → ∀ ⦃y : V⦄, y ∈ Z → third blocks x y ∈ Z :=
  ⟨fun h ↦ h.third_mem, fun h ↦ ⟨h⟩⟩

/-- `∅` is a subsystem with respect to `blocks`. -/
instance isSubsystem_empty (blocks : Finset (Finset V)) : IsSubsystem blocks (∅ : Set V) :=
  ⟨fun _ hx ↦ False.elim hx⟩

/-- `{x}` is a subsystem with respect to `blocks`. -/
instance isSubsystem_singleton (blocks : Finset (Finset V)) (x : V) :
    IsSubsystem blocks ({x} : Set V) :=
  ⟨by rintro _ rfl _ rfl; simp⟩

/-- `Set.univ` is a subsystem with respect to `blocks`. -/
instance isSubsystem_univ (blocks : Finset (Finset V)) : IsSubsystem blocks (Set.univ : Set V) :=
  ⟨fun _ _ _ _ ↦ Set.mem_univ _⟩

namespace IsSubsystem

/-- Binary intersection of subsystems is a subsystem. -/
instance inter {blocks : Finset (Finset V)} {Z₁ Z₂ : Set V}
    [h₁ : IsSubsystem blocks Z₁] [h₂ : IsSubsystem blocks Z₂] : IsSubsystem blocks (Z₁ ∩ Z₂) :=
  ⟨fun _ hx _ hy ↦ ⟨h₁.third_mem hx.1 hy.1, h₂.third_mem hx.2 hy.2⟩⟩

end IsSubsystem

/-- Arbitrary intersection of subsystems is a subsystem. -/
lemma isSubsystem_sInter {blocks : Finset (Finset V)} {𝒞 : Set (Set V)}
    (h𝒞 : ∀ Z ∈ 𝒞, IsSubsystem blocks Z) : IsSubsystem blocks (⋂₀ 𝒞) :=
  ⟨fun _ hx _ hy Z hZ ↦ (h𝒞 Z hZ).third_mem (hx Z hZ) (hy Z hZ)⟩

/-- Every collinear triple `{x, y, third blocks x y}` is a subsystem. -/
instance isSubsystem_triple_third (blocks : Finset (Finset V)) [IsSteinerTriple blocks] (x y : V) :
    IsSubsystem blocks ({x, y, third blocks x y} : Set V) where
  third_mem {a} ha {b} hb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact Or.inl (third_self blocks _)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (third_third_left blocks _ _))
    · exact Or.inr (Or.inr (third_comm blocks _ _))
    · exact Or.inr (Or.inl (third_self blocks _))
    · rw [third_comm blocks x a]; exact Or.inl (third_third_left blocks _ _)
    · rw [third_comm blocks (third blocks b y) b]
      exact Or.inr (Or.inl (third_third_left blocks _ _))
    · exact Or.inl (third_third_right blocks _ _)
    · exact Or.inr (Or.inr (third_self blocks _))

/-- Bundled subsystem `ClosureOperator` on `Set V` for `blocks`. -/
def closure (blocks : Finset (Finset V)) : ClosureOperator (Set V) :=
  ClosureOperator.ofPred (fun A ↦ ⋂₀ {Z : Set V | A ⊆ Z ∧ IsSubsystem blocks Z})
    (IsSubsystem blocks)
    (fun _ _ hx _ hZ ↦ hZ.1 hx) (fun _ ↦ isSubsystem_sInter fun _ hZ ↦ hZ.2)
    (fun _ _ hAZ hZ ↦ Set.sInter_subset_of_mem ⟨hAZ, hZ⟩)

/-- Definitional unfolding of `SteinerTriple.closure`. -/
lemma closure_def (blocks : Finset (Finset V)) (A : Set V) :
    closure blocks A = ⋂₀ {Z : Set V | A ⊆ Z ∧ IsSubsystem blocks Z} := rfl

/-- Membership characterization for `SteinerTriple.closure`. -/
@[simp, grind =] lemma mem_closure_iff {blocks : Finset (Finset V)} {A : Set V} {x : V} :
    x ∈ closure blocks A ↔ ∀ Z : Set V, A ⊆ Z → IsSubsystem blocks Z → x ∈ Z := by
  simp only [closure_def, Set.mem_sInter, Set.mem_ofPred, and_imp]

/-- A set is closed under `SteinerTriple.closure blocks` iff it is a subsystem. -/
@[simp, grind =] lemma closure_isClosed_iff {blocks : Finset (Finset V)} {Z : Set V} :
    (closure blocks).IsClosed Z ↔ IsSubsystem blocks Z := Iff.rfl

/-- Every subset `A ⊆ V` is contained in its subsystem closure `closure blocks A`. -/
lemma subset_closure (blocks : Finset (Finset V)) (A : Set V) : A ⊆ closure blocks A :=
  (closure blocks).le_closure A

/-- The closure of any subset `A ⊆ V` is a subsystem with respect to `blocks`. -/
instance isSubsystem_closure (blocks : Finset (Finset V)) (A : Set V) :
    IsSubsystem blocks (closure blocks A) := (closure blocks).isClosed_closure A

/-- Minimality of `SteinerTriple.closure` with respect to subsystem supersets. -/
lemma closure_minimal (blocks : Finset (Finset V)) {A Z : Set V}
    (hAZ : A ⊆ Z) (hZ : IsSubsystem blocks Z) : closure blocks A ⊆ Z :=
  (closure blocks).closure_min hAZ hZ

/-- A subsystem equals its own subsystem closure. -/
lemma IsSubsystem.closure_eq {blocks : Finset (Finset V)} {Z : Set V} (hZ : IsSubsystem blocks Z) :
    closure blocks Z = Z := ClosureOperator.IsClosed.closure_eq hZ

/-- The subsystem closure of the empty set is empty. -/
@[simp, grind =] lemma closure_empty (blocks : Finset (Finset V)) : closure blocks ∅ = ∅ :=
  (isSubsystem_empty blocks).closure_eq

/-- The subsystem closure of a singleton `{x}` is `{x}`. -/
@[simp, grind =] lemma closure_singleton (blocks : Finset (Finset V)) (x : V) :
    closure blocks {x} = {x} := (isSubsystem_singleton blocks x).closure_eq

/-- The subsystem closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =] lemma closure_univ (blocks : Finset (Finset V)) :
    closure blocks Set.univ = Set.univ := (isSubsystem_univ blocks).closure_eq

omit [DecidableEq V] in
/-- Restricted block family on a subset `Z : Set V`, consisting of all `B : Finset Z` whose image in
`V` under `Function.Embedding.subtype (· ∈ Z)` belongs to `blocks`. -/
noncomputable def restrictBlocks (blocks : Finset (Finset V)) (Z : Set V) : Finset (Finset Z) :=
  blocks.preimage (Finset.map (Function.Embedding.subtype (· ∈ Z)))
    ((Finset.mapEmbedding (Function.Embedding.subtype (· ∈ Z))).injective.injOn)

omit [DecidableEq V] in
/-- Definitional unfolding of `SteinerTriple.restrictBlocks`. -/
lemma restrictBlocks_def (blocks : Finset (Finset V)) (Z : Set V) :
    restrictBlocks blocks Z =
      blocks.preimage (Finset.map (Function.Embedding.subtype (· ∈ Z)))
        ((Finset.mapEmbedding (Function.Embedding.subtype (· ∈ Z))).injective.injOn) := rfl

omit [DecidableEq V] in
/-- A block `B : Finset Z` lies in `SteinerTriple.restrictBlocks blocks Z` iff its image under the
subtype embedding lies in `blocks`. -/
@[simp, grind =] lemma mem_restrictBlocks_iff {blocks : Finset (Finset V)} {Z : Set V}
    {B : Finset Z} :
    B ∈ restrictBlocks blocks Z ↔ B.map (Function.Embedding.subtype (· ∈ Z)) ∈ blocks :=
  Finset.mem_preimage

end SteinerTriple

end SteinerTripleDefs

section MapIsoAndCounting

namespace SteinerTriple

variable {X Y Z : Type*}

/-- Transport a finite block family along an equivalence `e : X ≃ Y`. -/
def map (e : X ≃ Y) (blocks : Finset (Finset X)) : Finset (Finset Y) :=
  blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

/-- Definitional unfolding of `SteinerTriple.map`. -/
lemma map_def (e : X ≃ Y) (blocks : Finset (Finset X)) :
    map e blocks = blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := rfl

/-- A block `B : Finset Y` lies in `SteinerTriple.map e blocks` iff its preimage under `e` lies in
`blocks`. -/
@[simp, grind =] lemma mem_map_iff {e : X ≃ Y} {blocks : Finset (Finset X)} {B : Finset Y} :
    B ∈ map e blocks ↔ B.map e.symm.toEmbedding ∈ blocks := by
  simp only [map, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  exact ⟨fun ⟨A, hA, hAB⟩ ↦ by
      rw [← hAB, ← Equiv.finsetCongr_apply e, ← Equiv.finsetCongr_apply e.symm,
        ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply]
      exact hA,
    fun hB ↦ ⟨B.map e.symm.toEmbedding, hB, e.finsetCongr.apply_symm_apply B⟩⟩

/-- The image of a block `B : Finset X` under `e` lies in `SteinerTriple.map e blocks` iff
`B ∈ blocks`. -/
lemma map_mem_map_iff {e : X ≃ Y} {blocks : Finset (Finset X)} {B : Finset X} :
    B.map e.toEmbedding ∈ map e blocks ↔ B ∈ blocks := by
  rw [mem_map_iff, ← Equiv.finsetCongr_apply e, ← Equiv.finsetCongr_apply e.symm,
    ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply]

/-- `SteinerTriple.map e` preserves the number of blocks. -/
@[simp, grind =] lemma card_map (e : X ≃ Y) (blocks : Finset (Finset X)) :
    #(map e blocks) = #blocks := Finset.card_map _

/-- Transporting a Steiner triple design along `e : X ≃ Y` yields a Steiner triple design on `Y`. -/
instance instIsSteinerTripleMap (e : X ≃ Y) (blocks : Finset (Finset X))
    [hS : IsSteinerTriple blocks] : IsSteinerTriple (map e blocks) where
  card_eq_three B hB := by rw [mem_map_iff] at hB; simpa using hS.card_eq_three _ hB
  existsUnique_block {a b} hab := by
    obtain ⟨B, ⟨hB, ha, hb⟩, huniq⟩ := hS.existsUnique_block (e.symm.injective.ne hab)
    refine ⟨B.map e.toEmbedding, ⟨map_mem_map_iff.mpr hB, mem_map.mpr ⟨e.symm a, ha, by simp⟩,
      mem_map.mpr ⟨e.symm b, hb, by simp⟩⟩, ?_⟩
    rintro B' ⟨hB', ha', hb'⟩
    have hEq := huniq _ ⟨mem_map_iff.mp hB', mem_map.mpr ⟨a, ha', rfl⟩, mem_map.mpr ⟨b, hb', rfl⟩⟩
    rw [← hEq]
    exact (e.finsetCongr.apply_symm_apply B').symm

/-- Bundled isomorphism between two finite block families `blocks₁` on `X` and `blocks₂` on `Y`. -/
structure Iso (blocks₁ : Finset (Finset X)) (blocks₂ : Finset (Finset Y)) where
  /-- The underlying equivalence of point types. -/
  toEquiv : X ≃ Y
  /-- Preservation and reflection of block membership. -/
  map_mem_iff : ∀ {B : Finset X}, B.map toEquiv.toEmbedding ∈ blocks₂ ↔ B ∈ blocks₁

namespace Iso

/-- Two isomorphisms of block families are equal if their underlying point equivalences agree. -/
@[ext (iff := false)]
theorem ext {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    {x y : Iso blocks₁ blocks₂} (h : x.toEquiv = y.toEquiv) : x = y := by
  cases x; cases y; cases h; rfl

/-- Two isomorphisms of block families are equal iff their underlying point equivalences agree. -/
theorem ext_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    {x y : Iso blocks₁ blocks₂} : x = y ↔ x.toEquiv = y.toEquiv :=
  ⟨congrArg Iso.toEquiv, Iso.ext⟩

/-- `EquivLike` instance for `SteinerTriple.Iso`. -/
instance instEquivLike {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)} :
    EquivLike (Iso blocks₁ blocks₂) X Y where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' _ _ h _ := Iso.ext (Equiv.coe_fn_injective h)

/-- An isomorphism `f : SteinerTriple.Iso blocks₁ blocks₂` preserves and reflects blocks. -/
@[simp, grind =] lemma map_mem {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) {B : Finset X} :
    B.map f.toEquiv.toEmbedding ∈ blocks₂ ↔ B ∈ blocks₁ := f.map_mem_iff

/-- The inverse of `f : SteinerTriple.Iso blocks₁ blocks₂` preserves and reflects blocks. -/
@[simp, grind =] lemma symm_map_mem {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) {B : Finset Y} :
    B.map f.toEquiv.symm.toEmbedding ∈ blocks₁ ↔ B ∈ blocks₂ := by
  rw [← f.map_mem_iff, ← Equiv.finsetCongr_apply f.toEquiv.symm, ← Equiv.finsetCongr_symm,
    ← Equiv.finsetCongr_apply f.toEquiv, f.toEquiv.finsetCongr.apply_symm_apply]

/-- Identity isomorphism of a block family. -/
def refl (blocks : Finset (Finset X)) : Iso blocks blocks := ⟨Equiv.refl X, by simp⟩

/-- The underlying equivalence of `SteinerTriple.Iso.refl blocks` is `Equiv.refl X`. -/
@[simp] lemma refl_toEquiv (blocks : Finset (Finset X)) :
    (Iso.refl blocks).toEquiv = Equiv.refl X := rfl

/-- Inverse of an isomorphism of block families. -/
def symm {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : Iso blocks₂ blocks₁ := ⟨f.toEquiv.symm, f.symm_map_mem⟩

/-- The underlying equivalence of `f.symm` is `f.toEquiv.symm`. -/
@[simp] lemma symm_toEquiv {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : f.symm.toEquiv = f.toEquiv.symm := rfl

/-- Composition of isomorphisms of block families. -/
def trans {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    {blocks₃ : Finset (Finset Z)} (f : Iso blocks₁ blocks₂) (g : Iso blocks₂ blocks₃) :
    Iso blocks₁ blocks₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_mem_iff {B} := by
    have hcomp : B.map (f.toEquiv.trans g.toEquiv).toEmbedding =
        (B.map f.toEquiv.toEmbedding).map g.toEquiv.toEmbedding := by rw [Finset.map_map]; rfl
    rw [hcomp, g.map_mem_iff, f.map_mem_iff]

/-- The underlying equivalence of `f.trans g` is `f.toEquiv.trans g.toEquiv`. -/
@[simp] lemma trans_toEquiv {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    {blocks₃ : Finset (Finset Z)} (f : Iso blocks₁ blocks₂) (g : Iso blocks₂ blocks₃) :
    (f.trans g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

/-- Canonical isomorphism `Iso blocks (map e blocks)` along `e : X ≃ Y`. -/
def ofMap (e : X ≃ Y) (blocks : Finset (Finset X)) : Iso blocks (map e blocks) :=
  ⟨e, map_mem_map_iff⟩

/-- The underlying equivalence of `SteinerTriple.Iso.ofMap e blocks` is `e`. -/
@[simp] lemma ofMap_toEquiv (e : X ≃ Y) (blocks : Finset (Finset X)) :
    (Iso.ofMap e blocks).toEquiv = e := rfl

/-- Bijection between block subtypes induced by `SteinerTriple.Iso`. -/
def blocksEquiv {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : blocks₁ ≃ blocks₂ where
  toFun B := ⟨B.val.map f.toEquiv.toEmbedding, f.map_mem.mpr B.property⟩
  invFun B := ⟨B.val.map f.toEquiv.symm.toEmbedding, f.symm_map_mem.mpr B.property⟩
  left_inv B := Subtype.ext (by ext x; simp)
  right_inv B := Subtype.ext (by ext y; simp)

/-- Forward block action of `SteinerTriple.Iso.blocksEquiv`. -/
@[simp] lemma blocksEquiv_apply_coe {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) (B : blocks₁) :
    (f.blocksEquiv B : Finset Y) = B.val.map f.toEquiv.toEmbedding := rfl

/-- Inverse block action of `SteinerTriple.Iso.blocksEquiv`. -/
@[simp] lemma blocksEquiv_symm_apply_coe {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} (f : Iso blocks₁ blocks₂) (B : blocks₂) :
    (f.blocksEquiv.symm B : Finset X) = B.val.map f.toEquiv.symm.toEmbedding := rfl

/-- Isomorphic block families have equal cardinality. -/
lemma card_blocks_eq {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : #blocks₁ = #blocks₂ := by
  have hmap : blocks₂ = map f.toEquiv blocks₁ := by ext B; rw [mem_map_iff, f.symm_map_mem]
  rw [hmap, card_map]

/-- An isomorphism of block families preserves and reflects `IsSteinerTriple`. -/
lemma isSteinerTriple_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : IsSteinerTriple blocks₁ ↔ IsSteinerTriple blocks₂ := by
  have hmap : blocks₂ = map f.toEquiv blocks₁ := by ext B; rw [mem_map_iff, f.symm_map_mem]
  have hsymm : blocks₁ = map f.toEquiv.symm blocks₂ := by ext B; rw [mem_map_iff]; simp
  exact ⟨fun _ ↦ hmap ▸ inferInstance, fun _ ↦ hsymm ▸ inferInstance⟩

end Iso

/-- Automorphism group of a finite block family `blocks` (`Iso blocks blocks`). -/
abbrev Aut (blocks : Finset (Finset X)) : Type _ := Iso blocks blocks

/-- Group structure on `SteinerTriple.Aut blocks` under composition (`(f * g) x = f (g x)`). -/
instance instGroupAut {blocks : Finset (Finset X)} : Group (Aut blocks) where
  one := Iso.refl blocks
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel f := by ext x; exact f.toEquiv.symm_apply_apply x

/-- The identity automorphism acts as the identity on points. -/
@[simp, grind =] lemma Aut.one_apply {blocks : Finset (Finset X)} (x : X) :
    (1 : Aut blocks) x = x := rfl

/-- Product of automorphisms acts by composition on points. -/
@[simp, grind =] lemma Aut.mul_apply {blocks : Finset (Finset X)} (f g : Aut blocks) (x : X) :
    (f * g) x = f (g x) := rfl

/-- The inverse automorphism acts as `f.symm` on points. -/
@[simp, grind =] lemma Aut.inv_apply {blocks : Finset (Finset X)} (f : Aut blocks) (x : X) :
    f⁻¹ x = f.symm x := rfl

/-- A natural number `n` is an *admissible order* if `n % 6 = 1 ∨ n % 6 = 3`. -/
def IsAdmissibleOrder (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 3

/-- Characterization of `SteinerTriple.IsAdmissibleOrder` modulo `6`. -/
@[simp, grind =] lemma isAdmissibleOrder_iff {n : ℕ} :
    IsAdmissibleOrder n ↔ n % 6 = 1 ∨ n % 6 = 3 := Iff.rfl

variable [Fintype X]

/-- Every Steiner triple design on `X` is a `(Fintype.card X, 3, 1)`-BIBD. -/
theorem isBIBD (blocks : Finset (Finset X)) [hS : IsSteinerTriple blocks] :
    blocks.IsBIBD (Fintype.card X) 3 1 := by
  classical
  rw [Finset.isBIBD_iff]
  refine ⟨rfl, Nat.one_pos, hS.card_eq_three, fun T hT ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT
  obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := hS.existsUnique_block hxy
  refine card_eq_one.mpr ⟨B₀, eq_singleton_iff_unique_mem.mpr ⟨?_, fun β hβ ↦ ?_⟩⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hB₀, hx₀, hy₀⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hβ
    exact huniq β ⟨hβ.1, hβ.2.1, hβ.2.2⟩

/-- Every `(v, 3, 1)`-BIBD on `X` is a Steiner triple design. -/
theorem ofIsBIBD {v : ℕ} {blocks : Finset (Finset X)} (hB : blocks.IsBIBD v 3 1) :
    IsSteinerTriple blocks where
  card_eq_three _ hβ := hB.card_block hβ
  existsUnique_block {x y} hxy := by
    classical
    obtain ⟨B₀, hB₀⟩ := card_eq_one.mp (hB.card_filter_subset_eq (card_pair hxy))
    have hmem : B₀ ∈ blocks.filter ({x, y} ⊆ ·) := hB₀ ▸ mem_singleton_self B₀
    rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hmem
    refine ⟨B₀, ⟨hmem.1, hmem.2.1, hmem.2.2⟩, fun β ⟨hβ, hx, hy⟩ ↦ ?_⟩
    have hβ_mem : β ∈ blocks.filter ({x, y} ⊆ ·) := by
      rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hβ, hx, hy⟩
    rwa [hB₀, mem_singleton] at hβ_mem

/-- Equivalence between `IsSteinerTriple blocks` and `blocks.IsBIBD (Fintype.card X) 3 1`. -/
theorem isSteinerTriple_iff_isBIBD (blocks : Finset (Finset X)) :
    IsSteinerTriple blocks ↔ blocks.IsBIBD (Fintype.card X) 3 1 :=
  ⟨fun _ ↦ isBIBD blocks, ofIsBIBD⟩

/-- Equivalence between `IsSteinerTriple blocks ∧ Fintype.card X = v` and `blocks.IsBIBD v 3 1`. -/
theorem isSteinerTriple_and_card_eq_iff_isBIBD {v : ℕ} {blocks : Finset (Finset X)} :
    IsSteinerTriple blocks ∧ Fintype.card X = v ↔ blocks.IsBIBD v 3 1 :=
  ⟨fun ⟨_, hv⟩ ↦ hv ▸ isBIBD blocks, fun hB ↦ ⟨ofIsBIBD hB, hB.card_ground⟩⟩

omit [Fintype X] in
/-- Every Steiner triple design on `X` induces `Configuration.IsSteinerTwoDesign X blocks 3`. -/
theorem configurationIsSteinerTwoDesign (blocks : Finset (Finset X))
    [hS : IsSteinerTriple blocks] : Configuration.IsSteinerTwoDesign X blocks 3 := by
  rw [Configuration.isSteinerTwoDesign_iff]
  refine ⟨fun β ↦ (Finset.pointCount_blockSubtype blocks β).trans
      (hS.card_eq_three β.val β.property),
    fun {p₁ p₂} hne ↦ ?_, by decide⟩
  rw [Configuration.pairLineCount_def, Nat.card_eq_one_iff_exists]
  obtain ⟨B, ⟨hB, hp₁, hp₂⟩, huniq⟩ := hS.existsUnique_block hne
  exact ⟨⟨⟨B, hB⟩, hp₁, hp₂⟩, fun ⟨C, hc₁, hc₂⟩ ↦
    Subtype.ext (Subtype.ext (huniq C.val ⟨C.property, hc₁, hc₂⟩))⟩

/-- In a finite Steiner triple design, `2 * #(blocksContaining blocks x) = Fintype.card X - 1`. -/
theorem two_mul_card_blocksContaining [DecidableEq X] (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (x : X) :
    2 * #(blocksContaining blocks x) = Fintype.card X - 1 := by
  simpa [blocksContaining_def, Nat.mul_comm] using
    (isBIBD blocks).card_filter_mem_mul_eq (by decide) x

/-- For `[Nonempty X]`, `2 ∣ Fintype.card X - 1`. -/
theorem two_dvd_card_sub_one [Nonempty X] (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    2 ∣ Fintype.card X - 1 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨#(blocksContaining blocks x), (two_mul_card_blocksContaining blocks x).symm⟩

/-- In a finite Steiner triple design, `3 * #blocks = (Fintype.card X).choose 2`. -/
theorem three_mul_card_blocks (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    3 * #blocks = (Fintype.card X).choose 2 := by
  simpa [Nat.mul_comm] using (isBIBD blocks).card_mul_choose_eq

/-- Divisibility `3 ∣ (Fintype.card X).choose 2` for a finite Steiner triple design. -/
theorem three_dvd_choose_two_card (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    3 ∣ (Fintype.card X).choose 2 := ⟨#blocks, (three_mul_card_blocks blocks).symm⟩

/-- Block count `#blocks = (Fintype.card X).choose 2 / 3`. -/
theorem card_blocks (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    #blocks = (Fintype.card X).choose 2 / 3 := by have := three_mul_card_blocks blocks; omega

/-- Non-block count `#((univ.powersetCard 3) \ blocks) = ((Fintype.card X).choose 2 / 3) *
(Fintype.card X - 3)`. -/
theorem card_powersetCard_three_sdiff_blocks_eq_mul [DecidableEq X] (blocks : Finset (Finset X))
    [hS : IsSteinerTriple blocks] :
    #((univ : Finset X).powersetCard 3 \ blocks) =
      ((Fintype.card X).choose 2 / 3) * (Fintype.card X - 3) := by
  have hsub : blocks ⊆ univ.powersetCard 3 :=
    fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hS.card_eq_three B hB⟩
  rw [card_sdiff_of_subset hsub, card_powersetCard, card_univ, ← card_blocks blocks]
  set n := Fintype.card X
  set k := #blocks
  have h3 : 3 * k = n.choose 2 := three_mul_card_blocks blocks
  have hchoose3 : n.choose 3 * 3 = k * (n - 2) * 3 := by
    calc n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
      _ = (3 * k) * (n - 2) := by rw [← h3]
      _ = k * (n - 2) * 3 := by ring
  rw [Nat.eq_of_mul_eq_mul_right (by decide) hchoose3]
  rcases le_or_gt 3 n with hle | hgt
  · rw [show n - 2 = (n - 3) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  · have hn2 : n.choose 2 < 3 := by
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with h | h | h <;> rw [h] <;> decide
    have hk : k = 0 := by omega
    simp [hk]

/-- Every finite Steiner triple design on `[Nonempty X]` has admissible order. -/
theorem isAdmissibleOrder_card [Nonempty X] (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    IsAdmissibleOrder (Fintype.card X) := by
  rw [isAdmissibleOrder_iff]
  set n := Fintype.card X
  have hn_pos : 0 < n := Fintype.card_pos
  obtain ⟨k, hk⟩ := two_dvd_card_sub_one blocks
  have h3 : 3 * #blocks = n.choose 2 := three_mul_card_blocks blocks
  have hchoose2 : n.choose 2 = n * k := by
    rw [Nat.choose_two_right, hk, Nat.mul_comm 2 k, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide)]
  have hmod : (n % 3) * (k % 3) % 3 = 0 := by
    rw [← Nat.mul_mod, ← hchoose2, ← h3, Nat.mul_mod_right]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn <;>
    rw [hn] at hmod <;> omega

/-- Every finite Steiner triple design with `1 < Fintype.card X` has `3 ≤ Fintype.card X`. -/
theorem three_le_card_of_one_lt (blocks : Finset (Finset X)) [IsSteinerTriple blocks]
    (hgt : 1 < Fintype.card X) : 3 ≤ Fintype.card X := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hadm := isAdmissibleOrder_iff.mp (isAdmissibleOrder_card blocks)
  omega

omit [Fintype X] in
/-- On any subsingleton type `X`, `∅` is a Steiner triple design. -/
instance instIsSteinerTripleEmpty (X : Type*) [Subsingleton X] :
    IsSteinerTriple (∅ : Finset (Finset X)) where
  card_eq_three _ hB := False.elim (notMem_empty _ hB)
  existsUnique_block {a b} hab := False.elim (hab (Subsingleton.elim a b))

/-- The unique `1`-block Steiner triple design `{ {0, 1, 2} }` on `Fin 3`. -/
def finThreeBlocks : Finset (Finset (Fin 3)) := {{0, 1, 2}}

/-- Definitional unfolding of `SteinerTriple.finThreeBlocks`. -/
lemma finThreeBlocks_def : finThreeBlocks = {{0, 1, 2}} := rfl

/-- A block `B` lies in `SteinerTriple.finThreeBlocks` iff `B = {0, 1, 2}`. -/
@[simp, grind =] lemma mem_finThreeBlocks {B : Finset (Fin 3)} :
    B ∈ finThreeBlocks ↔ B = {0, 1, 2} := mem_singleton

/-- `SteinerTriple.finThreeBlocks` is a Steiner triple design of order `3`. -/
instance instIsSteinerTripleFinThreeBlocks : IsSteinerTriple finThreeBlocks where
  card_eq_three := by decide
  existsUnique_block {x y} _ :=
    have hmem3 : ∀ z : Fin 3, z ∈ ({0, 1, 2} : Finset (Fin 3)) :=
      fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => by simp [Fin.ext_iff]
    ⟨{0, 1, 2}, ⟨mem_singleton_self _, hmem3 x, hmem3 y⟩, fun _ ⟨hB, _, _⟩ ↦ mem_singleton.mp hB⟩

/-- Any Steiner triple design on a `3`-element type `X` equals `{Finset.univ}`. -/
theorem blocks_eq_singleton_univ_of_card_eq_three (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (hcard : Fintype.card X = 3) :
    blocks = {Finset.univ} := by
  ext B
  rw [mem_singleton]
  refine ⟨fun hB ↦ eq_univ_of_card B ((card_of_mem hB).trans hcard.symm), fun hB ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := card_pos.mp (by rw [card_blocks blocks, hcard]; decide : 0 < #blocks)
  rwa [hB, ← eq_univ_of_card B₀ ((card_of_mem hB₀).trans hcard.symm)]

/-- Every bijection `e : X ≃ Fin 3` lifts to an isomorphism `Iso blocks finThreeBlocks` when
`blocks` is a Steiner triple design on a `3`-element type `X`. -/
def isoFinThreeBlocksOfEquiv (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (e : X ≃ Fin 3) : Iso blocks finThreeBlocks where
  toEquiv := e
  map_mem_iff {B} := by
    have hcard : Fintype.card X = 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
    have huniv3 : ({0, 1, 2} : Finset (Fin 3)) = univ := by decide
    rw [mem_finThreeBlocks, huniv3, blocks_eq_singleton_univ_of_card_eq_three blocks hcard,
      mem_singleton, ← card_eq_iff_eq_univ, ← card_eq_iff_eq_univ, Finset.card_map,
      Fintype.card_fin, hcard]

/-- The underlying equivalence of `SteinerTriple.isoFinThreeBlocksOfEquiv blocks e` is `e`. -/
@[simp] lemma isoFinThreeBlocksOfEquiv_toEquiv (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (e : X ≃ Fin 3) :
    (isoFinThreeBlocksOfEquiv blocks e).toEquiv = e := rfl

/-- Chosen isomorphism between a Steiner triple design `blocks` of order `3` and `finThreeBlocks`.
-/
noncomputable def isoFinThreeBlocksOfCardEqThree (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (hcard : Fintype.card X = 3) : Iso blocks finThreeBlocks :=
  isoFinThreeBlocksOfEquiv blocks (Fintype.equivFinOfCardEq hcard)

/-- Chosen isomorphism between any two Steiner triple designs of order `3`. -/
noncomputable def isoOfCardEqThree [Fintype Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 3) : Iso blocks₁ blocks₂ :=
  (isoFinThreeBlocksOfCardEqThree blocks₁ hX).trans
    (isoFinThreeBlocksOfCardEqThree blocks₂ hY).symm

/-- Uniqueness of `STS(3)` up to isomorphism. -/
theorem nonempty_iso_of_card_eq_three [Fintype Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 3) : Nonempty (Iso blocks₁ blocks₂) :=
  ⟨isoOfCardEqThree blocks₁ blocks₂ hX hY⟩

/-- The `7`-block cyclic Fano plane family on `Fin 7`. -/
def fanoBlocks : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- Definitional unfolding of `SteinerTriple.fanoBlocks`. -/
lemma fanoBlocks_def :
    fanoBlocks =
      {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} := rfl

/-- The Fano plane block family `SteinerTriple.fanoBlocks` has cardinality `7`. -/
@[simp, grind =] lemma card_fanoBlocks : #fanoBlocks = 7 := by decide

attribute [local instance 2000] Finset.decidableDforallFinset List.decidableBAll in
/-- `SteinerTriple.fanoBlocks` is a Steiner triple design of order `7`. -/
instance instIsSteinerTripleFanoBlocks : IsSteinerTriple fanoBlocks where
  card_eq_three := by decide
  existsUnique_block {x y} hxy := by
    obtain ⟨B, hB⟩ := card_eq_one.mp ((by decide :
      ∀ a ∈ (univ : Finset (Fin 7)), ∀ b ∈ (univ : Finset (Fin 7)),
        a ≠ b → #(fanoBlocks.filter (fun B ↦ a ∈ B ∧ b ∈ B)) = 1) x (mem_univ x) y (mem_univ y) hxy)
    have hm : ∀ C, C ∈ fanoBlocks ∧ x ∈ C ∧ y ∈ C ↔ C = B := fun C ↦ by
      rw [← mem_singleton (a := B), ← hB, mem_filter]
    exact ⟨B, (hm B).mpr rfl, fun C hC ↦ (hm C).mp hC⟩

/-- Negative `[Nontrivial]` witness: `∅` on `Fin 3` is not a Steiner triple design. -/
theorem not_isSteinerTriple_empty_fin_three :
    ¬ IsSteinerTriple (∅ : Finset (Finset (Fin 3))) := by
  intro h
  obtain ⟨B, ⟨hB, _, _⟩, _⟩ := h.existsUnique_block (by decide : (0 : Fin 3) ≠ 1)
  exact notMem_empty B hB

/-- Positive `[Nontrivial]` witness for `IsSteinerTriple` on `Fin 7`. -/
theorem exists_nontrivial_isSteinerTriple :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (blocks : Finset (Finset V)),
      IsSteinerTriple blocks :=
  ⟨Fin 7, inferInstance, inferInstance, fanoBlocks, inferInstance⟩

/-- Negative `[Nontrivial]` witness for `IsSteinerTriple` on `Fin 3`. -/
theorem exists_nontrivial_not_isSteinerTriple :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (blocks : Finset (Finset V)),
      ¬ IsSteinerTriple blocks :=
  ⟨Fin 3, inferInstance, inferInstance, ∅, not_isSteinerTriple_empty_fin_three⟩

/-- Negative `[Nontrivial]` witness for `SteinerTriple.IsSubsystem`: `{0, 1}` is not a subsystem in
`finThreeBlocks`. -/
theorem exists_nontrivial_not_isSubsystem :
    ∃ (V : Type) (_ : Nontrivial V) (_ : DecidableEq V) (blocks : Finset (Finset V))
      (_ : IsSteinerTriple blocks) (Z : Set V), ¬ IsSubsystem blocks Z := by
  refine ⟨Fin 3, inferInstance, inferInstance, finThreeBlocks, inferInstance, {0, 1}, fun h ↦ ?_⟩
  have hmem : third finThreeBlocks 0 1 ∈ ({0, 1} : Set (Fin 3)) := h.third_mem (by simp) (by simp)
  have hcand := mem_thirdCandidates_iff.mp
    (third_mem_thirdCandidates_of_ne finThreeBlocks (by decide : (0 : Fin 3) ≠ 1))
  rcases hmem with h0 | h1
  · exact hcand.1 h0
  · exact hcand.2.1 (Set.mem_singleton_iff.mp h1)

end SteinerTriple

end MapIsoAndCounting
