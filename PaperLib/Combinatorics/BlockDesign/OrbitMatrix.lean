module

public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orbit Matrices, Prime-Field Rank Invariance, and Transitive Action `1`-Designs

Orbit matrices `O : Matrix S J ℕ` directly on `(blocks, P_orb, B_orb, O)` without proxy wrappers,
subgroup-orbit construction for `G : Subgroup (BlockIncidence.Aut blocks)`, general and uniform
orbit double-counting (row sums, weighted column sums, and local intersection counts) and modular
row dot-product identities, Euclidean self-orthogonal and self-dual orbit codes (and exact
`[O_F | c 1]` dimension `O_F.rank`) over commutative rings and fields of characteristic `p` (and
`ZMod 2`), prime-field `p`-rank equality for `O.map Nat.cast` and `(O.map Nat.cast).generatedBy`
via `TauCeti`'s `Matrix.rank_map`, and transitive finite group action `1`-designs
(`BlockIncidence.orbitBlocks G Δ`) with stabilizer-orbit reciprocity
`#(BlockIncidence.stabilizerOrbit G α δ) = #(BlockIncidence.stabilizerOrbit G δ α)`.

## Main declarations

- `BlockIncidence.IsOrbitMatrix`, `BlockIncidence.subgroupOrbitMatrix`,
  `BlockIncidence.isOrbitMatrix_subgroupOrbitMatrix`: orbit-matrix relation on
  `(blocks, P_orb, B_orb, O)` and canonical subgroup-orbit construction for
  `G : Subgroup (BlockIncidence.Aut blocks)`.
- `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_row_eq_card_block`,
  `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_mul_card_blockOrbit_eq`,
  `BlockIncidence.IsOrbitMatrix.sum_card_inter_blockOrbit_inter_pointOrbit`,
  `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_mul_mul_card_blockOrbit`,
  `BlockIncidence.IsOrbitMatrix.row_dotProduct_eq_of_ne_of_uniform`,
  `BlockIncidence.IsOrbitMatrix.row_dotProduct_self_eq_of_uniform`: orbit row-sum, weighted
  column-sum, local double-counting, and uniform-orbit modular row dot-product formulas.
- `BlockIncidence.IsOrbitMatrix.isSelfOrthogonal_span_of_dvd`,
  `BlockIncidence.IsOrbitMatrix.isSelfOrthogonal_generatedBy_of_dvd`,
  `BlockIncidence.IsOrbitMatrix.isSelfOrthogonal_extendOnesRight_of_uniform`,
  `BlockIncidence.IsOrbitMatrix.finrank_extendOnesRight_of_uniform`,
  `BlockIncidence.IsOrbitMatrix.isSelfOrthogonal_extendIdLeft_of_dvd`,
  `BlockIncidence.IsOrbitMatrix.isSelfDual_extendIdLeft_of_dvd`,
  `BlockIncidence.IsOrbitMatrix.isSelfOrthogonal_extendIdLeftOnesRight_of_uniform`: self-orthogonal
  and self-dual orbit codes (and `[O_F | c 1]` rank formula) over `[CommRing R] [CharP R p]`,
  `[Field F] [CharP F p]`, and `ZMod 2`.
- `Matrix.rank_map_natCast_eq_zmod`, `Matrix.finrank_generatedBy_map_natCast_eq_rank_zmod`:
  prime-field `p`-rank equality for natural matrices and their generated codes.
- `BlockIncidence.orbitBlocks`, `BlockIncidence.stabilizerOrbit`,
  `BlockIncidence.card_orbitBlocks_mul_natCard_stabilizer`,
  `BlockIncidence.card_mul_natCard_stabilizer`, `BlockIncidence.isOneDesign_orbitBlocks`,
  `BlockIncidence.card_stabilizerOrbit_comm`: transitive group action `1`-designs and
  stabilizer-orbit reciprocity.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace BlockIncidence

section SubgroupAndOrbitMatrix

variable {P B S J : Type*}

/-- If `P₀ ⊆ P` is invariant under `G ≤ Aut blocks`, every `g ∈ G` preserves `#(blocks b ∩ P₀)`. -/
theorem card_inter_pointOrbit_eq_of_mem_subgroup [DecidableEq P] (blocks : B → Finset P)
    (G : Subgroup (Aut blocks)) {P₀ : Finset P} (hP : ∀ g ∈ G, ∀ x ∈ P₀, g.pointEquiv x ∈ P₀)
    {g : Aut blocks} (hg : g ∈ G) (b : B) :
    (blocks (Aut.blockEquiv g b) ∩ P₀).card = (blocks b ∩ P₀).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ g.pointEquiv x) ?_ (fun _ _ _ _ h ↦ g.pointEquiv.injective h) ?_
  · intro x hx
    rw [Finset.mem_inter] at hx ⊢
    exact ⟨(Aut.mem_blocks_iff g x b).mpr hx.1, hP g hg x hx.2⟩
  · intro y hy
    rw [Finset.mem_inter] at hy
    exact ⟨g.pointEquiv.symm y,
      Finset.mem_inter.mpr ⟨(Aut.mem_blocks_symm_iff g y b).mpr hy.1,
        hP g⁻¹ (G.inv_mem hg) y hy.2⟩,
      g.pointEquiv.apply_symm_apply y⟩

/-- Dually, if `B₀ ⊆ B` is `G`-invariant, every `g ∈ G` preserves `#(B₀.filter (x ∈ blocks ·))`. -/
theorem card_filter_blockOrbit_eq_of_mem_subgroup (blocks : B → Finset P)
    (G : Subgroup (Aut blocks)) {B₀ : Finset B}
    (hB : ∀ g ∈ G, ∀ i ∈ B₀, Aut.blockEquiv g i ∈ B₀)
    {g : Aut blocks} (hg : g ∈ G) (x : P) [DecidablePred (x ∈ blocks ·)]
    [DecidablePred (g.pointEquiv x ∈ blocks ·)] :
    (B₀.filter (g.pointEquiv x ∈ blocks ·)).card = (B₀.filter (x ∈ blocks ·)).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ Aut.blockEquiv g i) ?_
    (fun _ _ _ _ h ↦ (Aut.blockEquiv g).injective h) ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hB g hg i hi.1, (Aut.mem_blocks_iff g x i).mpr hi.2⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(Aut.blockEquiv g).symm j,
      Finset.mem_filter.mpr ⟨by simpa [Aut.inv_blockEquiv] using hB g⁻¹ (G.inv_mem hg) j hj.1, ?_⟩,
      (Aut.blockEquiv g).apply_symm_apply j⟩
    have hmem := (Aut.mem_blocks_iff g x ((Aut.blockEquiv g).symm j)).mp
    rw [(Aut.blockEquiv g).apply_symm_apply] at hmem
    exact hmem hj.2

private lemma sum_card_inter_eq_sum_card_filter [DecidableEq P] (blocks : B → Finset P)
    (B₀ : Finset B) (P₀ : Finset P) :
    ∑ i ∈ B₀, (blocks i ∩ P₀).card = ∑ x ∈ P₀, (B₀.filter (x ∈ blocks ·)).card := by
  calc ∑ i ∈ B₀, (blocks i ∩ P₀).card
      = ∑ i ∈ B₀, ∑ x ∈ P₀, if x ∈ blocks i then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.card_filter, Finset.inter_comm, Finset.filter_mem_eq_inter]
    _ = ∑ x ∈ P₀, ∑ i ∈ B₀, if x ∈ blocks i then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ P₀, (B₀.filter (x ∈ blocks ·)).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

/-- Predicate asserting that `O : Matrix S J ℕ` is an orbit matrix of `blocks : B → Finset P` with
respect to point partition `P_orb : J → Finset P` and block partition `B_orb : S → Finset B`. -/
def IsOrbitMatrix [Fintype P] [Fintype B] [Fintype S] [Fintype J] [DecidableEq P] [DecidableEq B]
    (blocks : B → Finset P) (P_orb : J → Finset P) (B_orb : S → Finset B)
    (O : Matrix S J ℕ) : Prop :=
  (∀ j : J, (P_orb j).Nonempty) ∧
    (Set.univ : Set J).PairwiseDisjoint P_orb ∧
    Finset.univ.biUnion P_orb = Finset.univ ∧
    (∀ s : S, (B_orb s).Nonempty) ∧
    (Set.univ : Set S).PairwiseDisjoint B_orb ∧
    Finset.univ.biUnion B_orb = Finset.univ ∧
    (∀ (s : S) (j : J), ∀ i ∈ B_orb s, (blocks i ∩ P_orb j).card = O s j) ∧
    ∀ (s : S) (j : J), ∀ x ∈ P_orb j,
      ((B_orb s).filter (x ∈ blocks ·)).card * (P_orb j).card = O s j * (B_orb s).card

/-- Unfolded conjunction characterization of `IsOrbitMatrix blocks P_orb B_orb O`. -/
@[simp, grind =]
lemma isOrbitMatrix_iff [Fintype P] [Fintype B] [Fintype S] [Fintype J] [DecidableEq P]
    [DecidableEq B] (blocks : B → Finset P) (P_orb : J → Finset P) (B_orb : S → Finset B)
    (O : Matrix S J ℕ) :
    IsOrbitMatrix blocks P_orb B_orb O ↔
      (∀ j : J, (P_orb j).Nonempty) ∧
        (Set.univ : Set J).PairwiseDisjoint P_orb ∧
        Finset.univ.biUnion P_orb = Finset.univ ∧
        (∀ s : S, (B_orb s).Nonempty) ∧
        (Set.univ : Set S).PairwiseDisjoint B_orb ∧
        Finset.univ.biUnion B_orb = Finset.univ ∧
        (∀ (s : S) (j : J), ∀ i ∈ B_orb s, (blocks i ∩ P_orb j).card = O s j) ∧
        ∀ (s : S) (j : J), ∀ x ∈ P_orb j,
          ((B_orb s).filter (x ∈ blocks ·)).card * (P_orb j).card = O s j * (B_orb s).card :=
  Iff.rfl

/-- Canonical `S × J` orbit matrix induced by point and block orbit families `P_orb` and `B_orb`,
evaluating `#(blocks i ∩ P_orb j)` at a chosen representative `i ∈ B_orb s` (`0` if empty). -/
noncomputable def subgroupOrbitMatrix [DecidableEq P] (blocks : B → Finset P)
    (P_orb : J → Finset P) (B_orb : S → Finset B) : Matrix S J ℕ :=
  Matrix.of fun s j ↦
    if h : (B_orb s).Nonempty then (blocks h.choose ∩ P_orb j).card else 0

/-- Definitional expansion of `subgroupOrbitMatrix blocks P_orb B_orb`. -/
lemma subgroupOrbitMatrix_def [DecidableEq P] (blocks : B → Finset P) (P_orb : J → Finset P)
    (B_orb : S → Finset B) :
    subgroupOrbitMatrix blocks P_orb B_orb = Matrix.of fun s j ↦
      if h : (B_orb s).Nonempty then (blocks h.choose ∩ P_orb j).card else 0 := rfl

/-- Representative independence: under `G ≤ Aut blocks`, `subgroupOrbitMatrix` evaluates to
`#(blocks i ∩ P_orb j)` at every `i ∈ B_orb s`. -/
theorem subgroupOrbitMatrix_apply_of_mem [DecidableEq P] (blocks : B → Finset P)
    (G : Subgroup (Aut blocks)) (P_orb : J → Finset P) (B_orb : S → Finset B) {s : S} {j : J}
    (hP_inv : ∀ g ∈ G, ∀ x ∈ P_orb j, g.pointEquiv x ∈ P_orb j)
    (hB_trans : ∀ i₁ ∈ B_orb s, ∀ i₂ ∈ B_orb s, ∃ g ∈ G, Aut.blockEquiv g i₁ = i₂)
    {i : B} (hi : i ∈ B_orb s) :
    subgroupOrbitMatrix blocks P_orb B_orb s j = (blocks i ∩ P_orb j).card := by
  have hne : (B_orb s).Nonempty := ⟨i, hi⟩
  simp only [subgroupOrbitMatrix_def, Matrix.of_apply, hne, ↓reduceDIte]
  obtain ⟨g, hg, rfl⟩ := hB_trans hne.choose hne.choose_spec i hi
  exact (card_inter_pointOrbit_eq_of_mem_subgroup blocks G hP_inv hg hne.choose).symm

/-- Subgroup-orbit theorem: any partition of `P` and `B` into nonempty `G`-invariant,
`G`-transitive orbits under `G : Subgroup (Aut blocks)` satisfies `IsOrbitMatrix` with
`subgroupOrbitMatrix blocks P_orb B_orb`. -/
theorem isOrbitMatrix_subgroupOrbitMatrix [Fintype P] [Fintype B] [Fintype S] [Fintype J]
    [DecidableEq P] [DecidableEq B] (blocks : B → Finset P) (G : Subgroup (Aut blocks))
    (P_orb : J → Finset P) (B_orb : S → Finset B)
    (hP_ne : ∀ j : J, (P_orb j).Nonempty)
    (hP_disj : (Set.univ : Set J).PairwiseDisjoint P_orb)
    (hP_cov : Finset.univ.biUnion P_orb = Finset.univ)
    (hP_inv : ∀ j : J, ∀ g ∈ G, ∀ x ∈ P_orb j, g.pointEquiv x ∈ P_orb j)
    (hP_trans : ∀ j : J, ∀ x ∈ P_orb j, ∀ y ∈ P_orb j, ∃ g ∈ G, g.pointEquiv x = y)
    (hB_ne : ∀ s : S, (B_orb s).Nonempty)
    (hB_disj : (Set.univ : Set S).PairwiseDisjoint B_orb)
    (hB_cov : Finset.univ.biUnion B_orb = Finset.univ)
    (hB_inv : ∀ s : S, ∀ g ∈ G, ∀ i ∈ B_orb s, Aut.blockEquiv g i ∈ B_orb s)
    (hB_trans : ∀ s : S, ∀ i₁ ∈ B_orb s, ∀ i₂ ∈ B_orb s, ∃ g ∈ G, Aut.blockEquiv g i₁ = i₂) :
    IsOrbitMatrix blocks P_orb B_orb (subgroupOrbitMatrix blocks P_orb B_orb) := by
  refine ⟨hP_ne, hP_disj, hP_cov, hB_ne, hB_disj, hB_cov,
    fun s j i hi ↦ (subgroupOrbitMatrix_apply_of_mem blocks G P_orb B_orb (hP_inv j)
      (hB_trans s) hi).symm,
    fun s j x hx ↦ ?_⟩
  have hsum := sum_card_inter_eq_sum_card_filter blocks (B_orb s) (P_orb j)
  have hL : ∑ i ∈ B_orb s, (blocks i ∩ P_orb j).card =
      subgroupOrbitMatrix blocks P_orb B_orb s j * (B_orb s).card := by
    rw [Finset.sum_congr rfl fun i hi ↦
      (subgroupOrbitMatrix_apply_of_mem blocks G P_orb B_orb (hP_inv j) (hB_trans s) hi).symm,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : ∑ y ∈ P_orb j, ((B_orb s).filter (y ∈ blocks ·)).card =
      ((B_orb s).filter (x ∈ blocks ·)).card * (P_orb j).card := by
    have hconst : ∀ y ∈ P_orb j, ((B_orb s).filter (y ∈ blocks ·)).card =
        ((B_orb s).filter (x ∈ blocks ·)).card := fun y hy ↦ by
      obtain ⟨g, hg, rfl⟩ := hP_trans j x hx y hy
      exact card_filter_blockOrbit_eq_of_mem_subgroup blocks G (hB_inv s) hg x
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end SubgroupAndOrbitMatrix

namespace IsOrbitMatrix

section DoubleCountingAndCodes

variable {P B S J : Type*} [Fintype P] [Fintype B] [Fintype S] [Fintype J]
  [DecidableEq P] [DecidableEq B]
  {blocks : B → Finset P} {P_orb : J → Finset P} {B_orb : S → Finset B} {O : Matrix S J ℕ}

/-- Every point orbit `P_orb j` in an orbit decomposition has positive cardinality. -/
theorem card_pointOrbit_pos (hO : IsOrbitMatrix blocks P_orb B_orb O) (j : J) :
    0 < (P_orb j).card := Finset.card_pos.mpr (hO.1 j)

/-- Every block orbit `B_orb s` in an orbit decomposition has positive cardinality. -/
theorem card_blockOrbit_pos (hO : IsOrbitMatrix blocks P_orb B_orb O) (s : S) :
    0 < (B_orb s).card := Finset.card_pos.mpr (hO.2.2.2.1 s)

private lemma card_eq_sum_card_inter_pointOrbits (hO : IsOrbitMatrix blocks P_orb B_orb O)
    (A : Finset P) : A.card = ∑ j : J, (A ∩ P_orb j).card := by
  have hA : A = Finset.univ.biUnion (fun j : J ↦ A ∩ P_orb j) := by
    rw [← Finset.inter_biUnion, hO.2.2.1, Finset.inter_univ]
  conv_lhs => rw [hA]
  exact Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
    (hO.2.1 (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
      Finset.inter_subset_right Finset.inter_subset_right

private lemma card_eq_sum_card_inter_blockOrbits (hO : IsOrbitMatrix blocks P_orb B_orb O)
    (C : Finset B) : C.card = ∑ s : S, (C ∩ B_orb s).card := by
  have hC : C = Finset.univ.biUnion (fun s : S ↦ C ∩ B_orb s) := by
    rw [← Finset.inter_biUnion, hO.2.2.2.2.2.1, Finset.inter_univ]
  conv_lhs => rw [hC]
  exact Finset.card_biUnion fun s₁ _ s₂ _ hne ↦
    (hO.2.2.2.2.1 (Set.mem_univ s₁) (Set.mem_univ s₂) hne).mono
      Finset.inter_subset_right Finset.inter_subset_right

/-- Row-sum identity: for every `i ∈ B_orb s`, `∑ j, O s j = #(blocks i)`. -/
theorem sum_orbitEntry_row_eq_card_block (hO : IsOrbitMatrix blocks P_orb B_orb O) (s : S)
    {i : B} (hi : i ∈ B_orb s) : ∑ j : J, O s j = (blocks i).card := by
  rw [hO.card_eq_sum_card_inter_pointOrbits (blocks i)]
  exact Finset.sum_congr rfl fun j _ ↦ (hO.2.2.2.2.2.2.1 s j i hi).symm

/-- Weighted column-sum identity: for every `j : J` and `x ∈ P_orb j`,
`∑ s : S, O s j * #(B_orb s) = #(pointPencil blocks x) * #(P_orb j)`. -/
theorem sum_orbitEntry_mul_card_blockOrbit_eq (hO : IsOrbitMatrix blocks P_orb B_orb O) (j : J)
    {x : P} (hx : x ∈ P_orb j) :
    ∑ s : S, O s j * (B_orb s).card = (pointPencil blocks x).card * (P_orb j).card := by
  rw [hO.card_eq_sum_card_inter_blockOrbits (pointPencil blocks x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfilter : pointPencil blocks x ∩ B_orb s = (B_orb s).filter (x ∈ blocks ·) :=
    Finset.ext fun i ↦ by simp [and_comm]
  rw [hfilter, (hO.2.2.2.2.2.2.2 s j x hx).symm]

/-- Filter-form weighted column-sum identity: for every `j : J` and `x ∈ P_orb j`,
`∑ s : S, O s j * #(B_orb s) = #(Finset.univ.filter (fun i : B ↦ x ∈ blocks i)) * #(P_orb j)`. -/
theorem sum_orbitEntry_mul_card_blockOrbit_eq_filter (hO : IsOrbitMatrix blocks P_orb B_orb O)
    (j : J) {x : P} (hx : x ∈ P_orb j) [DecidablePred (x ∈ blocks ·)] :
    ∑ s : S, O s j * (B_orb s).card =
      (Finset.univ.filter (fun i : B ↦ x ∈ blocks i)).card * (P_orb j).card := by
  rw [hO.sum_orbitEntry_mul_card_blockOrbit_eq j hx]
  exact congrArg (· * (P_orb j).card) (congrArg Finset.card (Finset.ext fun i ↦ by simp))

/-- Local orbit double-counting identity: for `i ∈ B_orb s`,
`(∑ i' ∈ B_orb t, #(blocks i ∩ P_orb j ∩ blocks i')) * #(P_orb j) = O s j * O t j * #(B_orb t)`. -/
theorem sum_card_inter_blockOrbit_inter_pointOrbit
    (hO : IsOrbitMatrix blocks P_orb B_orb O) (s t : S) (j : J) {i : B} (hi : i ∈ B_orb s) :
    (∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card) * (P_orb j).card =
      O s j * O t j * (B_orb t).card := by
  have hswap : ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card =
      ∑ x ∈ blocks i ∩ P_orb j, ((B_orb t).filter (x ∈ blocks ·)).card := by
    rw [← sum_card_inter_eq_sum_card_filter blocks (B_orb t) (blocks i ∩ P_orb j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.inter_comm]
  rw [hswap, Finset.sum_mul,
    Finset.sum_congr rfl (g := fun _ ↦ O t j * (B_orb t).card)
      (fun x hx ↦ hO.2.2.2.2.2.2.2 t j x (Finset.mem_inter.mp hx).2),
    Finset.sum_const, smul_eq_mul, hO.2.2.2.2.2.2.1 s j i hi, mul_assoc]

/-- Point-uniform orbit identity: when `#(P_orb j) = w` for all `j` and `i ∈ B_orb s`,
`(∑ j, O s j * O t j) * #(B_orb t) = (∑ i' ∈ B_orb t, #(blocks i ∩ blocks i')) * w`. -/
theorem sum_orbitEntry_mul_mul_card_blockOrbit
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ} (hw : ∀ j : J, (P_orb j).card = w)
    (s t : S) {i : B} (hi : i ∈ B_orb s) :
    (∑ j : J, O s j * O t j) * (B_orb t).card =
      (∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card) * w := by
  have hdecomp : ∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card =
      ∑ j : J, ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card := by
    calc ∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card
        = ∑ i' ∈ B_orb t, ∑ j : J, ((blocks i ∩ blocks i') ∩ P_orb j).card :=
          Finset.sum_congr rfl fun i' _ ↦
            hO.card_eq_sum_card_inter_pointOrbits (blocks i ∩ blocks i')
      _ = ∑ j : J, ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.inter_right_comm]
  rw [hdecomp, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul := hO.sum_card_inter_blockOrbit_inter_pointOrbit s t j hi
  rwa [hw j, eq_comm] at hmul

private lemma sum_orbitEntry_mul_eq_sum_card_inter_of_uniform
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {w : ℕ} (hw_pos : 0 < w)
    (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (s t : S) {i : B} (hi : i ∈ B_orb s) :
    ∑ j : J, O s j * O t j = ∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card := by
  have hmul := hO.sum_orbitEntry_mul_mul_card_blockOrbit hP s t hi
  rw [hB t] at hmul
  exact Nat.eq_of_mul_eq_mul_right hw_pos hmul

/-- Off-diagonal modular row dot-product formula for uniform orbits (`#(P_orb j) = w`,
`#(B_orb s) = w`, `0 < w`) over `[CommRing R] [CharP R p]`:
`(O.map Nat.cast s) ⬝ᵥ (O.map Nat.cast t) = w * d` for `s ≠ t`. -/
theorem row_dotProduct_eq_of_ne_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) (R : Type*) [CommRing R] [CharP R p]
    {s t : S} (hst : s ≠ t) :
    O.map (Nat.cast : ℕ → R) s ⬝ᵥ O.map (Nat.cast : ℕ → R) t = (w : R) * (d : R) := by
  obtain ⟨i, hi⟩ := hO.2.2.2.1 s
  have hdisj := hO.2.2.2.2.1 (Set.mem_univ s) (Set.mem_univ t) hst
  have hcast : O.map (Nat.cast : ℕ → R) s ⬝ᵥ O.map (Nat.cast : ℕ → R) t =
      ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card : ℕ) : R) := by
    rw [← hO.sum_orbitEntry_mul_eq_sum_card_inter_of_uniform hw_pos hP hB s t hi]
    simp [dotProduct]
  rw [hcast, Nat.cast_sum,
    Finset.sum_congr rfl (g := fun _ ↦ (d : R)) fun i' hi' ↦ CharP.natCast_eq_natCast' R p
      (hmod.2 fun h : i = i' ↦ Finset.disjoint_left.mp hdisj hi (h.symm ▸ hi')),
    Finset.sum_const, nsmul_eq_mul, hB t]

/-- Diagonal modular row dot-product formula for uniform orbits (`#(P_orb j) = w`,
`#(B_orb s) = w`, `0 < w`) over `[CommRing R] [CharP R p]`:
`(O.map Nat.cast s) ⬝ᵥ (O.map Nat.cast s) = a - d + w * d`. -/
theorem row_dotProduct_self_eq_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) (R : Type*) [CommRing R] [CharP R p] (s : S) :
    O.map (Nat.cast : ℕ → R) s ⬝ᵥ O.map (Nat.cast : ℕ → R) s =
      (a : R) - (d : R) + (w : R) * (d : R) := by
  obtain ⟨i, hi⟩ := hO.2.2.2.1 s
  have hcast : O.map (Nat.cast : ℕ → R) s ⬝ᵥ O.map (Nat.cast : ℕ → R) s =
      ((∑ i' ∈ B_orb s, (blocks i ∩ blocks i').card : ℕ) : R) := by
    rw [← hO.sum_orbitEntry_mul_eq_sum_card_inter_of_uniform hw_pos hP hB s s hi]
    simp [dotProduct]
  rw [hcast, ← Finset.add_sum_erase _ _ hi, Nat.cast_add, Nat.cast_sum, Finset.inter_self,
    CharP.natCast_eq_natCast' R p (hmod.1 i),
    Finset.sum_congr rfl (g := fun _ ↦ (d : R)) fun i' hi' ↦
      CharP.natCast_eq_natCast' R p (hmod.2 (Finset.ne_of_mem_erase hi').symm),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hB s,
    Nat.cast_sub hw_pos, Nat.cast_one]
  ring

/-- Over `[CommRing R] [CharP R p]`, if `p ∣ w` and `(a : R) = (d : R)`, the row span of
`O.map (Nat.cast : ℕ → R)` is Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_span_of_dvd (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) (R : Type*) [CommRing R] [CharP R p]
    (had : (a : R) = (d : R)) (hpw : p ∣ w) :
    (Submodule.span R (Set.range (O.map (Nat.cast : ℕ → R)).row)).IsSelfOrthogonal := by
  classical
  have hw0 : (w : R) = 0 := (CharP.cast_eq_zero_iff R p w).mpr hpw
  refine Matrix.isSelfOrthogonal_span_range_row_of_dotProduct _ fun s t ↦ ?_
  rcases eq_or_ne s t with rfl | hst
  · rw [hO.row_dotProduct_self_eq_of_uniform hw_pos hP hB hmod R s, had, hw0]; ring
  · rw [hO.row_dotProduct_eq_of_ne_of_uniform hw_pos hP hB hmod R hst, hw0, zero_mul]

/-- Self-orthogonality of the row span of `[O_R | c 1]` over `[CommRing R] [CharP R p]` for uniform
orbits. -/
theorem isSelfOrthogonal_span_extendOnesRight_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w p a d : ℕ} (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w)
    (hB : ∀ s : S, (B_orb s).card = w) (hmod : HasBlockInterMod blocks p a d)
    {R : Type*} [CommRing R] [CharP R p] (had : (a : R) = (d : R))
    {c : R} (hc : (w : R) * (d : R) + c ^ 2 = 0) :
    (Submodule.span R
      (Set.range (Matrix.extendOnesRight c (O.map (Nat.cast : ℕ → R))).row)).IsSelfOrthogonal := by
  classical
  refine Matrix.isSelfOrthogonal_span_extendOnesRight c _ fun s t ↦ ?_
  rcases eq_or_ne s t with rfl | hst
  · rw [hO.row_dotProduct_self_eq_of_uniform hw_pos hP hB hmod R s, had, sub_self, zero_add, hc]
  · rw [hO.row_dotProduct_eq_of_ne_of_uniform hw_pos hP hB hmod R hst, hc]

/-- Self-orthogonality of the row span of `[c I_S | O_R]` over `[CommRing R] [CharP R p]` when
`p ∣ w` and `c ^ 2 = d - a`. -/
theorem isSelfOrthogonal_span_extendIdLeft_of_dvd (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w p a d : ℕ} (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w)
    (hB : ∀ s : S, (B_orb s).card = w) (hmod : HasBlockInterMod blocks p a d)
    {R : Type*} [CommRing R] [CharP R p] (hpw : p ∣ w) {c : R} (hc : c ^ 2 = (d : R) - (a : R)) :
    (Submodule.span R
      (Set.range (Matrix.extendIdLeft c (O.map (Nat.cast : ℕ → R))).row)).IsSelfOrthogonal := by
  have hw0 : (w : R) = 0 := (CharP.cast_eq_zero_iff R p w).mpr hpw
  exact Matrix.isSelfOrthogonal_span_extendIdLeft c _
    (fun s ↦ by rw [hO.row_dotProduct_self_eq_of_uniform hw_pos hP hB hmod R s, hc, hw0]; ring)
    (fun _ _ hst ↦ by
      rw [hO.row_dotProduct_eq_of_ne_of_uniform hw_pos hP hB hmod R hst, hw0, zero_mul])

/-- Self-orthogonality of the row span of `[c₁ I_S | O_R | c₂ 1]` over `[CommRing R] [CharP R p]`
for uniform orbits. -/
theorem isSelfOrthogonal_span_extendIdLeftOnesRight_of_uniform
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ} (hw_pos : 0 < w)
    (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) {R : Type*} [CommRing R] [CharP R p]
    {c₁ c₂ : R} (hc₁ : c₁ ^ 2 = (d : R) - (a : R)) (hc₂ : (w : R) * (d : R) + c₂ ^ 2 = 0) :
    (Submodule.span R (Set.range
      (Matrix.extendIdLeftOnesRight c₁ c₂ (O.map (Nat.cast : ℕ → R))).row)).IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_span_extendIdLeftOnesRight c₁ c₂ _
    (fun s ↦ by
      rw [hO.row_dotProduct_self_eq_of_uniform hw_pos hP hB hmod R s, hc₁]
      calc (d : R) - a + (a - d + w * d) + c₂ ^ 2 = w * d + c₂ ^ 2 := by ring
        _ = 0 := hc₂)
    (fun _ _ hst ↦ by rw [hO.row_dotProduct_eq_of_ne_of_uniform hw_pos hP hB hmod R hst, hc₂])

/-- Over `[Field F] [CharP F p]`, if `p ∣ w` and `(a : F) = (d : F)`, `(O.map Nat.cast).generatedBy`
is Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_generatedBy_of_dvd (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) (F : Type*) [Field F] [CharP F p]
    (had : (a : F) = (d : F)) (hpw : p ∣ w) :
    (O.map (Nat.cast : ℕ → F)).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]
  exact hO.isSelfOrthogonal_span_of_dvd hw_pos hP hB hmod F had hpw

/-- Self-orthogonality of `[O | c 1]` over `[Field F] [CharP F p]` for uniform orbits. -/
theorem isSelfOrthogonal_extendOnesRight_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w p a d : ℕ} (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w)
    (hB : ∀ s : S, (B_orb s).card = w) (hmod : HasBlockInterMod blocks p a d)
    {F : Type*} [Field F] [CharP F p] (had : (a : F) = (d : F))
    {c : F} (hc : (w : F) * (d : F) + c ^ 2 = 0) :
    (Matrix.extendOnesRight c (O.map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]
  exact hO.isSelfOrthogonal_span_extendOnesRight_of_uniform hw_pos hP hB hmod had hc

/-- Dimension formula for `[O_F | c 1]` over `[Field F] [CharP F p]`: when `(a : F) = (d : F)` and
`(w : F) * (d : F) + c ^ 2 = 0`, the code generated by `[O_F | c 1]` has dimension `O_F.rank`. -/
theorem finrank_extendOnesRight_of_uniform (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hmod : HasBlockInterMod blocks p a d) {F : Type*} [Field F] [CharP F p]
    (had : (a : F) = (d : F)) {c : F} (hc : (w : F) * (d : F) + c ^ 2 = 0) :
    Module.finrank F (Matrix.extendOnesRight c (O.map (Nat.cast : ℕ → F))).generatedBy =
      (O.map (Nat.cast : ℕ → F)).rank := by
  have hrow : ∀ s : S, ∑ j : J, (O.map (Nat.cast : ℕ → F)) s j = (a : F) := fun s ↦ by
    obtain ⟨i, hi⟩ := hO.2.2.2.1 s
    calc ∑ j : J, (O.map (Nat.cast : ℕ → F)) s j
        = ((∑ j : J, O s j : ℕ) : F) := by simp
      _ = ((blocks i).card : F) := by rw [hO.sum_orbitEntry_row_eq_card_block s hi]
      _ = (a : F) := CharP.natCast_eq_natCast' F p (hmod.1 i)
  have hsc : (a : F) = 0 → c = 0 := fun ha0 ↦ by
    have hd0 : (d : F) = 0 := had.symm.trans ha0
    have hc2 : c * c = 0 := by simpa [hd0, sq] using hc
    exact mul_self_eq_zero.mp hc2
  rw [Matrix.finrank_generatedBy_extendOnesRight c _ hrow hsc, Matrix.finrank_generatedBy]

/-- Self-orthogonality of `[c I_S | O]` over `[Field F] [CharP F p]` when `p ∣ w` and
`c ^ 2 = d - a`. -/
theorem isSelfOrthogonal_extendIdLeft_of_dvd (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w p a d : ℕ} (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w)
    (hB : ∀ s : S, (B_orb s).card = w) (hmod : HasBlockInterMod blocks p a d)
    {F : Type*} [Field F] [CharP F p] (hpw : p ∣ w) {c : F} (hc : c ^ 2 = (d : F) - (a : F)) :
    (Matrix.extendIdLeft c (O.map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]
  exact hO.isSelfOrthogonal_span_extendIdLeft_of_dvd hw_pos hP hB hmod hpw hc

/-- Self-duality of `[c I_S | O]` over `[Field F] [CharP F p]` when `|S| = |J|`,
`p ∣ w`, `c ≠ 0`, and `c ^ 2 = d - a`. -/
theorem isSelfDual_extendIdLeft_of_dvd (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ}
    (hw_pos : 0 < w) (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) {F : Type*} [Field F] [CharP F p] (hpw : p ∣ w)
    (hcard : Fintype.card S = Fintype.card J) {c : F} (hc_ne : c ≠ 0)
    (hc : c ^ 2 = (d : F) - (a : F)) :
    (Matrix.extendIdLeft c (O.map (Nat.cast : ℕ → F))).generatedBy.IsSelfDual := by
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq]
  refine ⟨hO.isSelfOrthogonal_extendIdLeft_of_dvd hw_pos hP hB hmod hpw hc, ?_⟩
  rw [Matrix.finrank_generatedBy_extendIdLeft (IsUnit.mk0 c hc_ne), Fintype.card_sum, hcard,
    two_mul]

/-- Self-orthogonality of `[c₁ I_S | O | c₂ 1]` over `[Field F] [CharP F p]` for uniform orbits. -/
theorem isSelfOrthogonal_extendIdLeftOnesRight_of_uniform
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {w p a d : ℕ} (hw_pos : 0 < w)
    (hP : ∀ j : J, (P_orb j).card = w) (hB : ∀ s : S, (B_orb s).card = w)
    (hmod : HasBlockInterMod blocks p a d) {F : Type*} [Field F] [CharP F p]
    {c₁ c₂ : F} (hc₁ : c₁ ^ 2 = (d : F) - (a : F)) (hc₂ : (w : F) * (d : F) + c₂ ^ 2 = 0) :
    (Matrix.extendIdLeftOnesRight c₁ c₂
      (O.map (Nat.cast : ℕ → F))).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]
  exact hO.isSelfOrthogonal_span_extendIdLeftOnesRight_of_uniform hw_pos hP hB hmod hc₁ hc₂

/-- Binary self-duality specialization: over `ZMod 2`, when `w` is even, `|S| = |J|`, and
`(a : ZMod 2) - (d : ZMod 2) = 1`, `[I_S | O]` generates a binary self-dual code. -/
theorem isSelfDual_extendIdLeft_zmod2_of_even (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {w a d : ℕ} (hw_pos : 0 < w) (hw_even : Even w) (hP : ∀ j : J, (P_orb j).card = w)
    (hB : ∀ s : S, (B_orb s).card = w) (hmod : HasBlockInterMod blocks 2 a d)
    (hcard : Fintype.card S = Fintype.card J) (had : (a : ZMod 2) - (d : ZMod 2) = 1) :
    (Matrix.extendIdLeft 1 (O.map (Nat.cast : ℕ → ZMod 2))).generatedBy.IsSelfDual := by
  have hdvd : 2 ∣ w := even_iff_two_dvd.mp hw_even
  have hc : (1 : ZMod 2) ^ 2 = (d : ZMod 2) - (a : ZMod 2) := by
    have hneg : (d : ZMod 2) - (a : ZMod 2) = -((a : ZMod 2) - (d : ZMod 2)) := (neg_sub _ _).symm
    rw [hneg, had]; decide
  exact hO.isSelfDual_extendIdLeft_of_dvd hw_pos hP hB hmod hdvd hcard one_ne_zero hc

end DoubleCountingAndCodes

end IsOrbitMatrix

end BlockIncidence

section RankInvariance

/-- Prime-field `p`-rank identity: for any integer/natural matrix `O : Matrix S J ℕ` and any field
`F` of prime characteristic `p`,
`(O.map (Nat.cast : ℕ → F)).rank = (O.map (Nat.cast : ℕ → ZMod p)).rank`. -/
theorem Matrix.rank_map_natCast_eq_zmod {S J : Type*} [Finite S] [Finite J] {p : ℕ}
    [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (O : Matrix S J ℕ) :
    (O.map (Nat.cast : ℕ → F)).rank = (O.map (Nat.cast : ℕ → ZMod p)).rank := by
  have hmap : O.map (Nat.cast : ℕ → F) =
      (O.map (Nat.cast : ℕ → ZMod p)).map (ZMod.castHom dvd_rfl F) := by
    ext s j; simp
  rw [hmap, Matrix.rank_map]

/-- Dimension of `(O.map (Nat.cast : ℕ → F)).generatedBy` over any characteristic-`p` field `F`
equals the prime-field `p`-rank `(O.map (Nat.cast : ℕ → ZMod p)).rank`. -/
theorem Matrix.finrank_generatedBy_map_natCast_eq_rank_zmod {S J : Type*} [Fintype S] [Finite J]
    {p : ℕ} [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (O : Matrix S J ℕ) :
    Module.finrank F (O.map (Nat.cast : ℕ → F)).generatedBy =
      (O.map (Nat.cast : ℕ → ZMod p)).rank := by
  rw [Matrix.finrank_generatedBy, Matrix.rank_map_natCast_eq_zmod]

end RankInvariance

namespace BlockIncidence

section TransitiveGroupActionDesigns

/-- The finite family of block translates `{g • Δ | g ∈ G}` of a base block `Δ : Finset X` under a
finite group action. -/
def orbitBlocks (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X] [MulAction G X]
    (Δ : Finset X) : Finset (Finset X) :=
  Finset.univ.image (fun g : G ↦ g • Δ)

/-- Definitional expansion of `orbitBlocks G Δ` as `Finset.univ.image (· • Δ)`. -/
lemma orbitBlocks_def (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X] [MulAction G X]
    (Δ : Finset X) : orbitBlocks G Δ = Finset.univ.image (fun g : G ↦ g • Δ) := rfl

/-- Membership in `orbitBlocks G Δ` holds iff the block is `g • Δ` for some `g : G`. -/
@[simp, grind =]
lemma mem_orbitBlocks_iff (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] {Δ B : Finset X} :
    B ∈ orbitBlocks G Δ ↔ ∃ g : G, g • Δ = B := by
  simp [orbitBlocks_def]

/-- Orbit-stabilizer identity for `orbitBlocks G Δ`:
`#(orbitBlocks G Δ) * Nat.card (MulAction.stabilizer G Δ) = Fintype.card G`. -/
theorem card_orbitBlocks_mul_natCard_stabilizer (G : Type*) [Group G] [Fintype G] {X : Type*}
    [DecidableEq X] [MulAction G X] (Δ : Finset X) :
    (orbitBlocks G Δ).card * Nat.card (MulAction.stabilizer G Δ) = Fintype.card G := by
  classical
  let e : orbitBlocks G Δ ≃ MulAction.orbit G Δ :=
    Equiv.subtypeEquivRight fun B ↦ by simp [MulAction.mem_orbit_iff]
  have : Fintype (MulAction.orbit G Δ) := Fintype.ofEquiv _ e
  rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G Δ

/-- Orbit-stabilizer identity for a transitive action of `[Group G] [Fintype G]` on `[Fintype X]`:
`Fintype.card X * Nat.card (MulAction.stabilizer G α) = Fintype.card G`. -/
theorem card_mul_natCard_stabilizer (G : Type*) [Group G] [Fintype G] {X : Type*} [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (α : X) :
    Fintype.card X * Nat.card (MulAction.stabilizer G α) = Fintype.card G := by
  classical
  have hcard : Fintype.card (MulAction.orbit G α) = Fintype.card X :=
    Fintype.card_congr ((Set.equivOfEq (MulAction.orbit_eq_univ G α)).trans (Equiv.Set.univ X))
  rw [← hcard, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G α

/-- Under a transitive finite group action on `X`, for any nonempty `Δ : Finset X`, the
block orbit `fun B : orbitBlocks G Δ ↦ B.1` forms a `1`-design with
`r = #(orbitBlocks G Δ) * #Δ / Fintype.card X` (and `r > 0`). -/
theorem isOneDesign_orbitBlocks (G : Type*) [Group G] [Fintype G] {X : Type*} [Fintype X]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] {Δ : Finset X}
    (hΔ : Δ.Nonempty) :
    IsOneDesign (fun B : orbitBlocks G Δ ↦ B.val) (Fintype.card X) Δ.card
      ((orbitBlocks G Δ).card * Δ.card / Fintype.card X) ∧
      0 < (orbitBlocks G Δ).card * Δ.card / Fintype.card X := by
  have hcard_B : ∀ B : orbitBlocks G Δ, B.val.card = Δ.card := fun ⟨B, hB⟩ ↦ by
    rcases (mem_orbitBlocks_iff G).mp hB with ⟨g, rfl⟩
    exact Finset.card_smul_finset g Δ
  have hpencil_const : ∀ x y : X,
      (pointPencil (fun B : orbitBlocks G Δ ↦ B.val) x).card =
        (pointPencil (fun B : orbitBlocks G Δ ↦ B.val) y).card := by
    intro x y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    refine Finset.card_bij
      (fun B _ ↦ ⟨g • B.val, (mem_orbitBlocks_iff G).mpr
        (let ⟨h, hh⟩ := (mem_orbitBlocks_iff G).mp B.property; ⟨g * h, by rw [mul_smul, hh]⟩)⟩)
      (fun B hB ↦ (mem_pointPencil _).mpr
        (Finset.smul_mem_smul_finset ((mem_pointPencil _).mp hB)))
      (fun B₁ _ B₂ _ heq ↦ Subtype.ext (by
        have hval : g • B₁.val = g • B₂.val := congrArg Subtype.val heq
        simpa using congrArg (g⁻¹ • ·) hval))
      (fun B hB ↦ ⟨⟨g⁻¹ • B.val, (mem_orbitBlocks_iff G).mpr
        (let ⟨h, hh⟩ := (mem_orbitBlocks_iff G).mp B.property; ⟨g⁻¹ * h, by rw [mul_smul, hh]⟩)⟩,
        (mem_pointPencil _).mpr (by
          have hx' := Finset.smul_mem_smul_finset (a := g⁻¹) ((mem_pointPencil _).mp hB)
          rwa [inv_smul_smul] at hx'),
        Subtype.ext (smul_inv_smul g B.val)⟩)
  have hpencil_eq : ∀ x : X,
      (pointPencil (fun B : orbitBlocks G Δ ↦ B.val) x).card =
        (orbitBlocks G Δ).card * Δ.card / Fintype.card X := fun x ↦ by
    have hsum := sum_card_blocks_eq_sum_card_pointPencil (fun B : orbitBlocks G Δ ↦ B.val)
    rw [Finset.sum_congr rfl (fun B _ ↦ hcard_B B), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul,
      Finset.sum_congr rfl (fun y _ ↦ hpencil_const y x), Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [hsum, Nat.mul_div_cancel_left _ hpos]
  obtain ⟨x₀, hx₀⟩ := hΔ
  have hr_pos : 0 < (orbitBlocks G Δ).card * Δ.card / Fintype.card X := by
    rw [← hpencil_eq x₀]
    exact Finset.card_pos.mpr ⟨⟨Δ, (mem_orbitBlocks_iff G).mpr ⟨1, one_smul G Δ⟩⟩,
      (mem_pointPencil _).mpr hx₀⟩
  exact ⟨⟨rfl, hcard_B, hpencil_eq⟩, hr_pos⟩

/-- The point-stabilizer orbit `G_α(δ) = {g • δ | g ∈ G_α}` of `δ : X` under
`MulAction.stabilizer G α`. -/
noncomputable def stabilizerOrbit (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] (α δ : X) : Finset X :=
  (@Finset.filter G (fun g ↦ g • α = α) (fun _ ↦ Classical.propDecidable _)
    Finset.univ).image (fun g : G ↦ g • δ)

/-- Definitional expansion of `stabilizerOrbit G α δ`. -/
lemma stabilizerOrbit_def (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] (α δ : X) :
    stabilizerOrbit G α δ =
      (@Finset.filter G (fun g ↦ g • α = α) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).image (fun g : G ↦ g • δ) := rfl

/-- Membership in `stabilizerOrbit G α δ` holds iff `g • α = α` and `g • δ = x` for some `g : G`. -/
@[simp, grind =]
lemma mem_stabilizerOrbit_iff (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] {α δ x : X} :
    x ∈ stabilizerOrbit G α δ ↔ ∃ g : G, g • α = α ∧ g • δ = x := by
  simp [stabilizerOrbit_def]

/-- Orbit-stabilizer identity for `stabilizerOrbit G α δ`:
`#(stabilizerOrbit G α δ) * Nat.card ↥(MulAction.stabilizer G α ⊓ MulAction.stabilizer G δ) =
  Nat.card (MulAction.stabilizer G α)`. -/
theorem card_stabilizerOrbit_mul_natCard_inf_stabilizer (G : Type*) [Group G] [Fintype G]
    {X : Type*} [DecidableEq X] [MulAction G X] (α δ : X) :
    (stabilizerOrbit G α δ).card *
      Nat.card ↥(MulAction.stabilizer G α ⊓ MulAction.stabilizer G δ) =
      Nat.card (MulAction.stabilizer G α) := by
  classical
  let H := MulAction.stabilizer G α
  let e : stabilizerOrbit G α δ ≃ MulAction.orbit H δ :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp [H, MulAction.mem_orbit_iff, MulAction.mem_stabilizer_iff]
  have : Fintype (MulAction.orbit H δ) := Fintype.ofEquiv _ e
  have hstab : MulAction.stabilizer H δ ≃ ↥(H ⊓ MulAction.stabilizer G δ) :=
    { toFun := fun g ↦ ⟨g.val.val, g.val.property, g.property⟩
      invFun := fun g ↦ ⟨⟨g.val, g.property.1⟩, g.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Fintype.card_congr hstab]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group H δ

/-- **Stabilizer-Orbit Reciprocity**: under a transitive finite group action of `G` on `X`,
`#(stabilizerOrbit G α δ) = #(stabilizerOrbit G δ α)` for all `α, δ : X`. -/
theorem card_stabilizerOrbit_comm (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] [MulAction.IsPretransitive G X] (α δ : X) :
    (stabilizerOrbit G α δ).card = (stabilizerOrbit G δ α).card := by
  let _ : Fintype X := Fintype.ofSurjective (fun g : G ↦ g • α) (MulAction.exists_smul_eq G α)
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨α⟩
  have hstab_eq : Nat.card (MulAction.stabilizer G α) = Nat.card (MulAction.stabilizer G δ) :=
    Nat.eq_of_mul_eq_mul_left hpos
      ((card_mul_natCard_stabilizer G α).trans (card_mul_natCard_stabilizer G δ).symm)
  have hα := card_stabilizerOrbit_mul_natCard_inf_stabilizer G α δ
  have hδ := card_stabilizerOrbit_mul_natCard_inf_stabilizer G δ α
  rw [inf_comm, ← hstab_eq] at hδ
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hα.trans hδ.symm)

end TransitiveGroupActionDesigns

section OrbitWitnesses

/-- Concrete `1 × 2` orbit matrix `[[1, 1]]` of `pairPartitionBlocksFin4` with point orbits
`{0, 2}, {1, 3}` and single block orbit `{0, 1}`. -/
def pairPartitionOrbitMatrix : Matrix (Fin 1) (Fin 2) ℕ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `BlockIncidence.pairPartitionOrbitMatrix`. -/
lemma pairPartitionOrbitMatrix_def :
    pairPartitionOrbitMatrix = Matrix.of fun _ _ ↦ 1 := rfl

/-- Every entry of `BlockIncidence.pairPartitionOrbitMatrix` equals `1`. -/
@[simp, grind =]
lemma pairPartitionOrbitMatrix_apply (s : Fin 1) (j : Fin 2) :
    pairPartitionOrbitMatrix s j = 1 := rfl

/-- Positive `[Nontrivial]` witness for `BlockIncidence.IsOrbitMatrix` on `Fin 4`. -/
theorem isOrbitMatrix_pairPartition :
    IsOrbitMatrix pairPartitionBlocksFin4
      (fun j : Fin 2 ↦ if j = 0 then {0, 2} else {1, 3})
      (fun _ : Fin 1 ↦ {0, 1}) pairPartitionOrbitMatrix := by
  rw [isOrbitMatrix_iff]
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide⟩
  · intro j₁ _ j₂ _ hne; revert j₁ j₂ hne; decide
  · intro s₁ _ s₂ _ hne; exact (hne (Subsingleton.elim s₁ s₂)).elim

/-- Negative non-tautology witness: the zero `1 × 2` matrix is not an orbit matrix of
`pairPartitionBlocksFin4` for those orbits. -/
theorem not_isOrbitMatrix_zero :
    ¬ IsOrbitMatrix pairPartitionBlocksFin4
        (fun j : Fin 2 ↦ if j = 0 then {0, 2} else {1, 3})
        (fun _ : Fin 1 ↦ {0, 1}) (0 : Matrix (Fin 1) (Fin 2) ℕ) := by
  rw [isOrbitMatrix_iff]
  intro h
  have h0 : (pairPartitionBlocksFin4 0 ∩ ({0, 2} : Finset (Fin 4))).card = 0 :=
    h.2.2.2.2.2.2.1 0 0 0 (by decide)
  revert h0; decide

/-- Existential `[Nontrivial]` positive witness for `BlockIncidence.IsOrbitMatrix`. -/
theorem exists_nontrivial_isOrbitMatrix :
    ∃ (P B S J : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype B) (_ : Fintype S)
      (_ : Fintype J) (_ : DecidableEq P) (_ : DecidableEq B) (blocks : B → Finset P)
      (P_orb : J → Finset P) (B_orb : S → Finset B) (O : Matrix S J ℕ),
      IsOrbitMatrix blocks P_orb B_orb O :=
  ⟨Fin 4, Fin 2, Fin 1, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, pairPartitionBlocksFin4,
    fun j : Fin 2 ↦ if j = 0 then {0, 2} else {1, 3}, fun _ : Fin 1 ↦ {0, 1},
    pairPartitionOrbitMatrix, isOrbitMatrix_pairPartition⟩

/-- Existential `[Nontrivial]` negative witness for `BlockIncidence.IsOrbitMatrix`. -/
theorem exists_nontrivial_not_isOrbitMatrix :
    ∃ (P B S J : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype B) (_ : Fintype S)
      (_ : Fintype J) (_ : DecidableEq P) (_ : DecidableEq B) (blocks : B → Finset P)
      (P_orb : J → Finset P) (B_orb : S → Finset B) (O : Matrix S J ℕ),
      ¬ IsOrbitMatrix blocks P_orb B_orb O :=
  ⟨Fin 4, Fin 2, Fin 1, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, pairPartitionBlocksFin4,
    fun j : Fin 2 ↦ if j = 0 then {0, 2} else {1, 3}, fun _ : Fin 1 ↦ {0, 1},
    (0 : Matrix (Fin 1) (Fin 2) ℕ), not_isOrbitMatrix_zero⟩

end OrbitWitnesses

end BlockIncidence
