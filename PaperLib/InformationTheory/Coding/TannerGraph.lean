module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Tanner Graphs, Stopping Sets, Peeling Decoding, and Girth Bounds

This module develops the graph-theoretic and erasure-decoding foundations of parity-check matrices
via their bipartite **Tanner graphs**, **stopping sets**, **peeling decoder**, and the
Tian–Jones–Villasenor–Wesel cycle-in-stopping-set and girth lower bound:

1. **Tanner graph of a matrix**: for any matrix `H : Matrix ρ ι F` over a type with `0`,
   `InformationTheory.tannerGraph H` is the bipartite `SimpleGraph (ι ⊕ ρ)` connecting variable
   node `.inl v` to check node `.inr c` whenever `H c v ≠ 0`. We establish its bipartition
   (`InformationTheory.tannerGraph_isBipartiteWith`), column-permutation graph isomorphism
   (`InformationTheory.tannerGraphSubmatrixIso`), bipartite cycle evenness and length `≥ 4`
   (`InformationTheory.tannerGraph_closedWalk_even_length`,
   `InformationTheory.tannerGraph_isCycle_length_eq_two_mul_ncard`), and the check/variable
   neighborhood and extrinsic message degree (`EMD`) API (`InformationTheory.cnNeighbors`,
   `InformationTheory.vnNeighbors`, `InformationTheory.vnDegreeIn`,
   `InformationTheory.extrinsicMessageDegree`).
2. **Stopping sets and minimum stopping set weight**: a nonempty variable subset `S : Finset ι` is
   a stopping set (`InformationTheory.IsStoppingSet H S`) when every check adjacent to `S` has
   degree at least `2` in `S` (equivalently, `extrinsicMessageDegree H S = 0`). We prove closure
   under unions, invariance under column reindexing, the codeword-support bridge
   (`InformationTheory.support_mem_checkedBy_isStoppingSet`), existence when
   `Fintype.card ρ < Fintype.card ι` over a field
   (`InformationTheory.exists_isStoppingSet_of_card_lt`), and the minimum stopping set weight
   `InformationTheory.minStoppingSetWeight H`.
3. **Peeling decoder termination and correctness**: `InformationTheory.peelStep H E` deletes
   variable nodes adjacent to degree-`1` checks in `E`, and `InformationTheory.peelFix H E`
   iterates `peelStep H` `E.card` times. We prove monotonicity, fixed-point convergence
   (`InformationTheory.peelStep_peelFix`), maximal-stopping-set characterization
   (`InformationTheory.peelFix_eq_empty_iff`), and exact erasure recovery below
   `minStoppingSetWeight H` (`InformationTheory.peelFix_eq_empty_of_card_lt_minStoppingSetWeight`).
4. **Cycle-in-stopping-set theorem and girth bound**: on any simple graph, a nonempty finite
   vertex subset with induced minimum degree `≥ 2` contains a cycle
   (`InformationTheory.exists_isCycle_mem_of_two_le_degree`). Specializing to `tannerGraph H`
   yields `InformationTheory.exists_cycle_subset_of_isStoppingSet`,
   `InformationTheory.girth_le_two_mul_card_of_isStoppingSet`, and
   `InformationTheory.girth_le_two_mul_minStoppingSetWeight`.
5. **Concrete witnesses over `ZMod 2`**: an explicit `4 × 8` binary parity-check matrix
   `InformationTheory.witnessMatrix4x8` of VN degree `3`, rank `4`, minimum stopping set weight
   `2`, and girth `4`, verifying positive, negative, peeling, and girth-tightness witnesses.

## Main declarations

* `InformationTheory.tannerGraph`, `InformationTheory.tannerGraph_isBipartiteWith`,
  `InformationTheory.tannerGraphSubmatrixIso`,
  `InformationTheory.tannerGraph_closedWalk_even_length`,
  `InformationTheory.tannerGraph_isCycle_four_le_length`,
  `InformationTheory.tannerGraph_isCycle_length_eq_two_mul_ncard`,
  `InformationTheory.tannerGraph_isCycle_length_eq_two_mul_card_filter`.
* `InformationTheory.cnNeighbors`, `InformationTheory.vnNeighbors`,
  `InformationTheory.vnDegreeIn`, `InformationTheory.extrinsicMessageDegree`.
* `InformationTheory.IsStoppingSet`,
  `InformationTheory.isStoppingSet_iff_nonempty_and_emd_eq_zero`,
  `InformationTheory.IsStoppingSet.union`,
  `InformationTheory.support_mem_checkedBy_isStoppingSet`,
  `InformationTheory.exists_isStoppingSet_of_card_lt`, `InformationTheory.minStoppingSetWeight`.
* `InformationTheory.peelStep`, `InformationTheory.peelFix`, `InformationTheory.peelStep_peelFix`,
  `InformationTheory.peelFix_isStoppingSet_of_nonempty`,
  `InformationTheory.IsStoppingSet.subset_peelFix`, `InformationTheory.peelFix_eq_empty_iff`,
  `InformationTheory.peelFix_eq_empty_of_card_lt_minStoppingSetWeight`.
* `InformationTheory.exists_isCycle_mem_of_two_le_degree`,
  `InformationTheory.exists_cycle_subset_of_isStoppingSet`,
  `InformationTheory.girth_le_two_mul_card_of_isStoppingSet`,
  `InformationTheory.girth_le_two_mul_minStoppingSetWeight`.
* `InformationTheory.witnessMatrix4x8`, `InformationTheory.witnessMatrix4x8_minStoppingSetWeight`,
  `InformationTheory.witnessMatrix4x8_peelFix_pair_non_stop`,
  `InformationTheory.witnessMatrix4x8_girth_eq_four`.

## References

* Debarnab Mitra, Lev Tauz, Lara Dolecek, *Overcoming Data Availability Attacks in Blockchain
  Systems: Short Code-Length LDPC Code Design for Coded Merkle Tree*, arXiv:2108.13332 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix SimpleGraph

namespace InformationTheory

/-! ### 1. Tanner Graph of a Matrix and Bipartite Cycle Structure -/

section TannerGraph

variable {ρ ι ι' F : Type*} [Zero F]

/-- The bipartite Tanner graph of a matrix `H : Matrix ρ ι F`, with variable nodes `Sum.inl v`
(`v : ι`) and check nodes `Sum.inr c` (`c : ρ`), where `.inl v` and `.inr c` are adjacent
exactly when `H c v ≠ 0`. -/
abbrev tannerGraph (H : Matrix ρ ι F) : SimpleGraph (ι ⊕ ρ) :=
  @PaperLib.InformationTheory.tannerGraph F ι ρ _ H

/-- Decidable adjacency for `tannerGraph H` when `F` has decidable equality. -/
instance instDecidableRelTannerGraphAdj [DecidableEq F] (H : Matrix ρ ι F) :
    DecidableRel (tannerGraph H).Adj
  | .inl v, .inr c => inferInstanceAs (Decidable (H c v ≠ 0))
  | .inr c, .inl v => inferInstanceAs (Decidable (H c v ≠ 0))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Definitional characterization of adjacency in `tannerGraph H`. -/
theorem tannerGraph_def (H : Matrix ρ ι F) (a b : ι ⊕ ρ) :
    (tannerGraph H).Adj a b ↔
      (∃ v c, a = .inl v ∧ b = .inr c ∧ H c v ≠ 0) ∨
        (∃ c v, a = .inr c ∧ b = .inl v ∧ H c v ≠ 0) := by
  rcases a with v | c <;> rcases b with v' | c' <;> simp [tannerGraph]

/-- A variable node `.inl v` and check node `.inr c` are adjacent iff `H c v ≠ 0`. -/
@[grind =]
theorem tannerGraph_adj_inl_inr (H : Matrix ρ ι F) (v : ι) (c : ρ) :
    (tannerGraph H).Adj (.inl v) (.inr c) ↔ H c v ≠ 0 :=
  Iff.rfl

/-- A check node `.inr c` and variable node `.inl v` are adjacent iff `H c v ≠ 0`. -/
@[grind =]
theorem tannerGraph_adj_inr_inl (H : Matrix ρ ι F) (c : ρ) (v : ι) :
    (tannerGraph H).Adj (.inr c) (.inl v) ↔ H c v ≠ 0 :=
  Iff.rfl

/-- No two variable nodes are adjacent in `tannerGraph H`. -/
theorem not_tannerGraph_adj_inl_inl (H : Matrix ρ ι F) (v₁ v₂ : ι) :
    ¬ (tannerGraph H).Adj (.inl v₁) (.inl v₂) :=
  id

/-- No two check nodes are adjacent in `tannerGraph H`. -/
theorem not_tannerGraph_adj_inr_inr (H : Matrix ρ ι F) (c₁ c₂ : ρ) :
    ¬ (tannerGraph H).Adj (.inr c₁) (.inr c₂) :=
  id

/-- `tannerGraph H` is bipartite with variable part `Set.range Sum.inl` and check part
`Set.range Sum.inr`. -/
theorem tannerGraph_isBipartiteWith (H : Matrix ρ ι F) :
    (tannerGraph H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj := by
    rintro (_ | _) (_ | _) h
    · exact False.elim h
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim h

/-- `tannerGraph H` is a bipartite graph (`Colorable 2`). -/
theorem tannerGraph_isBipartite (H : Matrix ρ ι F) : (tannerGraph H).IsBipartite :=
  (tannerGraph_isBipartiteWith H).isBipartite

/-- Reindexing the columns of `H` along `e : ι' ≃ ι` induces a canonical graph isomorphism between
`tannerGraph (H.submatrix id e)` and `tannerGraph H`. -/
@[expose]
def tannerGraphSubmatrixIso (H : Matrix ρ ι F) (e : ι' ≃ ι) :
    tannerGraph (H.submatrix id e) ≃g tannerGraph H where
  toEquiv := Equiv.sumCongr e (Equiv.refl ρ)
  map_rel_iff' := by
    rintro (_ | _) (_ | _) <;> simp [Matrix.submatrix]

@[simp]
theorem tannerGraphSubmatrixIso_apply_inl (H : Matrix ρ ι F) (e : ι' ≃ ι) (v : ι') :
    tannerGraphSubmatrixIso H e (.inl v) = .inl (e v) :=
  rfl

@[simp]
theorem tannerGraphSubmatrixIso_apply_inr (H : Matrix ρ ι F) (e : ι' ≃ ι) (c : ρ) :
    tannerGraphSubmatrixIso H e (.inr c) = .inr c :=
  rfl

@[simp]
theorem tannerGraphSubmatrixIso_symm_apply_inl (H : Matrix ρ ι F) (e : ι' ≃ ι) (v : ι) :
    (tannerGraphSubmatrixIso H e).symm (.inl v) = .inl (e.symm v) :=
  rfl

@[simp]
theorem tannerGraphSubmatrixIso_symm_apply_inr (H : Matrix ρ ι F) (e : ι' ≃ ι) (c : ρ) :
    (tannerGraphSubmatrixIso H e).symm (.inr c) = .inr c :=
  rfl

/-- Mapping a closed walk along `tannerGraphSubmatrixIso` preserves the cycle property. -/
theorem isCycle_map_tannerGraphSubmatrixIso_iff (H : Matrix ρ ι F) (e : ι' ≃ ι)
    {a : ι' ⊕ ρ} (w : (tannerGraph (H.submatrix id e)).Walk a a) :
    (w.map (tannerGraphSubmatrixIso H e).toHom).IsCycle ↔ w.IsCycle :=
  Walk.isCycle_map_iff_of_injective (tannerGraphSubmatrixIso H e).injective

private lemma tannerGraph_adj_isLeft_iff {H : Matrix ρ ι F} {a b : ι ⊕ ρ}
    (h : (tannerGraph H).Adj a b) : a.isLeft ↔ ¬ b.isLeft := by
  rcases a with v | c <;> rcases b with v' | c' <;> simp_all

/-- Any walk in `tannerGraph H` has even length iff its endpoints lie on the same side of the
bipartition. -/
theorem tannerGraph_walk_even_length_iff (H : Matrix ρ ι F) {a b : ι ⊕ ρ}
    (p : (tannerGraph H).Walk a b) : Even p.length ↔ (a.isLeft ↔ b.isLeft) := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    have hside := tannerGraph_adj_isLeft_iff hadj
    simp only [Walk.length_cons, Nat.even_add_one, ih]
    tauto

/-- Every closed walk in `tannerGraph H` has even length. -/
theorem tannerGraph_closedWalk_even_length (H : Matrix ρ ι F) {a : ι ⊕ ρ}
    (w : (tannerGraph H).Walk a a) : Even w.length :=
  (tannerGraph_walk_even_length_iff H w).mpr Iff.rfl

/-- Every cycle in `tannerGraph H` has even length at least `4`. -/
theorem tannerGraph_isCycle_four_le_length (H : Matrix ρ ι F) {a : ι ⊕ ρ}
    {w : (tannerGraph H).Walk a a} (hw : w.IsCycle) : Even w.length ∧ 4 ≤ w.length := by
  have heven : Even w.length := tannerGraph_closedWalk_even_length H w
  have h3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨k, hk⟩ := heven
  exact ⟨⟨k, hk⟩, by omega⟩

private lemma tannerGraph_walk_length_eq_two_mul_countP_dropLast (H : Matrix ρ ι F) :
    ∀ {a b : ι ⊕ ρ} (p : (tannerGraph H).Walk a b),
      Even p.length → p.length = 2 * (p.support.dropLast.countP Sum.isLeft)
  | _, _, .nil, _ => by simp
  | _, _, .cons _ .nil, hp => by
    simp only [Walk.length_cons, Walk.length_nil, zero_add] at hp
    exact False.elim (Nat.not_even_one hp)
  | a, _, .cons (v := u) h₁ (.cons h₂ q), hp => by
    have hq : Even q.length := by
      have hp' : Even (q.length + 2) := hp
      rw [Nat.even_add] at hp'
      exact hp'.mpr even_two
    have ih := tannerGraph_walk_length_eq_two_mul_countP_dropLast H q hq
    have hne : u :: q.support ≠ [] := List.cons_ne_nil _ _
    have hdrop : (Walk.cons h₁ (Walk.cons h₂ q)).support.dropLast =
        a :: u :: q.support.dropLast := by
      simp only [Walk.support_cons]
      rw [List.dropLast_cons_of_ne_nil hne,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
    rw [hdrop, Walk.length_cons, Walk.length_cons]
    have hcount : (a :: u :: q.support.dropLast).countP Sum.isLeft =
        q.support.dropLast.countP Sum.isLeft + 1 := by
      rcases a with v | c <;> rcases u with v' | c'
      · exact False.elim h₁
      · simp [List.countP_cons]
      · simp [List.countP_cons]
      · exact False.elim h₁
    rw [hcount]
    omega

/-- In any cycle of `tannerGraph H`, the cycle length equals twice the cardinality of the
variable-node support `{v : ι | Sum.inl v ∈ w.support}`. -/
theorem tannerGraph_isCycle_length_eq_two_mul_ncard (H : Matrix ρ ι F) {a : ι ⊕ ρ}
    {w : (tannerGraph H).Walk a a} (hw : w.IsCycle) :
    w.length = 2 * {v : ι | Sum.inl v ∈ w.support}.ncard := by
  classical
  have heven := tannerGraph_closedWalk_even_length H w
  have hlen := tannerGraph_walk_length_eq_two_mul_countP_dropLast H w heven
  have hnodup : (w.support.dropLast.filter Sum.isLeft).Nodup :=
    hw.nodup_dropLast_support.filter _
  have hmem_drop : ∀ x : ι ⊕ ρ, x ∈ w.support.dropLast ↔ x ∈ w.support := by
    intro x
    cases w with
    | nil => exact False.elim (hw.ne_nil rfl)
    | @cons _ b _ h p =>
      constructor
      · exact fun hx ↦ List.dropLast_subset _ hx
      · intro hx
        have hlast : (Walk.cons h p).support.getLast (Walk.support_ne_nil _) = a :=
          Walk.getLast_support _
        have hdecomp := List.dropLast_append_getLast (Walk.support_ne_nil (Walk.cons h p))
        rw [hlast] at hdecomp
        have hx' : x ∈ (Walk.cons h p).support.dropLast ++ [a] := by
          rwa [hdecomp]
        rcases List.mem_append.mp hx' with hx1 | hx2
        · exact hx1
        · rw [List.mem_singleton] at hx2
          subst hx2
          simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p)]
  have hset : ((w.support.dropLast.filter Sum.isLeft).toFinset : Set (ι ⊕ ρ)) =
      Sum.inl '' {v : ι | Sum.inl v ∈ w.support} := by
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, hmem_drop, Set.mem_image,
      Set.mem_ofPred_eq]
    rcases x with v | c
    · simp
    · simp
  have hcount_filter : ∀ l : List (ι ⊕ ρ),
      l.countP (fun x ↦ x.isLeft) = (l.filter Sum.isLeft).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a.isLeft = true
      · simp [ha, ih]
      · simp [ha, ih]
  have hcard1 : w.support.dropLast.countP Sum.isLeft =
      (w.support.dropLast.filter Sum.isLeft).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, hcount_filter]
  have hcard2 : ((w.support.dropLast.filter Sum.isLeft).toFinset : Set (ι ⊕ ρ)).ncard =
      (w.support.dropLast.filter Sum.isLeft).toFinset.card :=
    Set.ncard_coe_finset _
  rw [hlen, hcard1, ← hcard2, hset, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Finset-left version of `tannerGraph_isCycle_length_eq_two_mul_ncard` without `Fintype`. -/
theorem tannerGraph_isCycle_length_eq_two_mul_card_toLeft [DecidableEq ι] [DecidableEq ρ]
    (H : Matrix ρ ι F) {a : ι ⊕ ρ} {w : (tannerGraph H).Walk a a} (hw : w.IsCycle) :
    w.length = 2 * w.support.toFinset.toLeft.card := by
  have h := tannerGraph_isCycle_length_eq_two_mul_ncard H hw
  have hset : {v : ι | Sum.inl v ∈ w.support} = (w.support.toFinset.toLeft : Set ι) := by
    ext v
    simp
  rwa [hset, Set.ncard_coe_finset] at h

/-- Filtered-finset version of `tannerGraph_isCycle_length_eq_two_mul_ncard` on finite variable
types. -/
theorem tannerGraph_isCycle_length_eq_two_mul_card_filter [Fintype ι] [DecidableEq ι]
    [DecidableEq ρ] (H : Matrix ρ ι F) {a : ι ⊕ ρ} {w : (tannerGraph H).Walk a a}
    (hw : w.IsCycle) :
    w.length = 2 * (Finset.univ.filter fun v : ι ↦ Sum.inl v ∈ w.support).card := by
  rw [tannerGraph_isCycle_length_eq_two_mul_card_toLeft H hw]
  congr 2
  ext v
  simp

end TannerGraph

/-! ### 2. Check/Variable Neighborhoods, Degrees in `S`, and Extrinsic Message Degree -/

section Neighborhoods

variable {ρ ι ι' F : Type*} [Zero F] [DecidableEq F]

/-- The finset of check nodes adjacent to at least one variable node in `S : Finset ι`. -/
@[expose]
def cnNeighbors [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) : Finset ρ :=
  Finset.univ.filter (fun c ↦ ∃ v : S, H c v.val ≠ 0)

/-- The finset of variable nodes adjacent to check node `c : ρ`. -/
@[expose]
def vnNeighbors [Fintype ι] (H : Matrix ρ ι F) (c : ρ) : Finset ι :=
  Finset.univ.filter (fun v ↦ H c v ≠ 0)

/-- The number of variable nodes in `S : Finset ι` adjacent to check node `c : ρ`. -/
@[expose]
def vnDegreeIn (H : Matrix ρ ι F) (c : ρ) (S : Finset ι) : ℕ :=
  (S.filter (fun v ↦ H c v ≠ 0)).card

/-- The extrinsic message degree (EMD) of `S : Finset ι`: the number of check nodes `c : ρ`
adjacent to a unique variable node in `S`. -/
@[expose]
def extrinsicMessageDegree [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) : ℕ :=
  (Finset.univ.filter (fun c : ρ ↦ vnDegreeIn H c S = 1)).card

theorem cnNeighbors_def [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    cnNeighbors H S = Finset.univ.filter (fun c ↦ ∃ v : S, H c v.val ≠ 0) :=
  rfl

theorem vnNeighbors_def [Fintype ι] (H : Matrix ρ ι F) (c : ρ) :
    vnNeighbors H c = Finset.univ.filter (fun v ↦ H c v ≠ 0) :=
  rfl

theorem vnDegreeIn_def (H : Matrix ρ ι F) (c : ρ) (S : Finset ι) :
    vnDegreeIn H c S = (S.filter (fun v ↦ H c v ≠ 0)).card :=
  rfl

theorem extrinsicMessageDegree_def [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    extrinsicMessageDegree H S = (Finset.univ.filter (fun c : ρ ↦ vnDegreeIn H c S = 1)).card :=
  rfl

@[grind =]
theorem mem_cnNeighbors_iff [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) (c : ρ) :
    c ∈ cnNeighbors H S ↔ ∃ v ∈ S, H c v ≠ 0 := by
  simp [cnNeighbors]

@[simp, grind =]
theorem mem_vnNeighbors_iff [Fintype ι] (H : Matrix ρ ι F) (c : ρ) (v : ι) :
    v ∈ vnNeighbors H c ↔ H c v ≠ 0 := by
  simp [vnNeighbors]

@[simp]
theorem cnNeighbors_empty [Fintype ρ] (H : Matrix ρ ι F) : cnNeighbors H ∅ = ∅ := by
  ext c; simp [mem_cnNeighbors_iff]

theorem cnNeighbors_mono [Fintype ρ] (H : Matrix ρ ι F) {S T : Finset ι} (hST : S ⊆ T) :
    cnNeighbors H S ⊆ cnNeighbors H T := by
  intro c hc
  rw [mem_cnNeighbors_iff] at hc ⊢
  rcases hc with ⟨v, hvS, hne⟩
  exact ⟨v, hST hvS, hne⟩

theorem cnNeighbors_union [Fintype ρ] [DecidableEq ρ] [DecidableEq ι] (H : Matrix ρ ι F)
    (S T : Finset ι) : cnNeighbors H (S ∪ T) = cnNeighbors H S ∪ cnNeighbors H T := by
  ext c
  simp only [mem_cnNeighbors_iff, Finset.mem_union]
  constructor
  · rintro ⟨v, hv | hv, hne⟩
    · exact Or.inl ⟨v, hv, hne⟩
    · exact Or.inr ⟨v, hv, hne⟩
  · rintro (⟨v, hv, hne⟩ | ⟨v, hv, hne⟩)
    · exact ⟨v, Or.inl hv, hne⟩
    · exact ⟨v, Or.inr hv, hne⟩

theorem mem_cnNeighbors_singleton [Fintype ρ] (H : Matrix ρ ι F) (v : ι) (c : ρ) :
    c ∈ cnNeighbors H {v} ↔ H c v ≠ 0 := by
  simp [mem_cnNeighbors_iff]

theorem mem_vnNeighbors_iff_adj [Fintype ι] (H : Matrix ρ ι F) (c : ρ) (v : ι) :
    v ∈ vnNeighbors H c ↔ (tannerGraph H).Adj (.inr c) (.inl v) := by
  simp

@[simp]
theorem vnDegreeIn_empty (H : Matrix ρ ι F) (c : ρ) : vnDegreeIn H c ∅ = 0 := by
  simp [vnDegreeIn]

theorem vnDegreeIn_singleton (H : Matrix ρ ι F) (c : ρ) (v : ι) :
    vnDegreeIn H c {v} = if H c v ≠ 0 then 1 else 0 := by
  by_cases h : H c v ≠ 0 <;> simp [vnDegreeIn, Finset.filter_singleton, h]

theorem vnDegreeIn_mono (H : Matrix ρ ι F) (c : ρ) {S T : Finset ι} (hST : S ⊆ T) :
    vnDegreeIn H c S ≤ vnDegreeIn H c T :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

theorem vnDegreeIn_le_card (H : Matrix ρ ι F) (c : ρ) (S : Finset ι) :
    vnDegreeIn H c S ≤ S.card :=
  Finset.card_filter_le _ _

theorem vnDegreeIn_pos_iff (H : Matrix ρ ι F) (c : ρ) (S : Finset ι) :
    0 < vnDegreeIn H c S ↔ ∃ v ∈ S, H c v ≠ 0 := by
  simp [vnDegreeIn, Finset.card_pos, Finset.Nonempty]

theorem vnDegreeIn_eq_zero_iff (H : Matrix ρ ι F) (c : ρ) (S : Finset ι) :
    vnDegreeIn H c S = 0 ↔ ∀ v ∈ S, H c v = 0 := by
  simp [vnDegreeIn, Finset.filter_eq_empty_iff]

theorem vnDegreeIn_disjUnion (H : Matrix ρ ι F) (c : ρ) (S T : Finset ι) (h : Disjoint S T) :
    vnDegreeIn H c (S.disjUnion T h) = vnDegreeIn H c S + vnDegreeIn H c T := by
  simp only [vnDegreeIn, Finset.filter_disjUnion, Finset.card_disjUnion]

theorem vnDegreeIn_union_of_disjoint [DecidableEq ι] (H : Matrix ρ ι F) (c : ρ) {S T : Finset ι}
    (h : Disjoint S T) :
    vnDegreeIn H c (S ∪ T) = vnDegreeIn H c S + vnDegreeIn H c T := by
  simp only [vnDegreeIn, Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem vnDegreeIn_union_le [DecidableEq ι] (H : Matrix ρ ι F) (c : ρ) (S T : Finset ι) :
    vnDegreeIn H c (S ∪ T) ≤ vnDegreeIn H c S + vnDegreeIn H c T := by
  simp only [vnDegreeIn, Finset.filter_union]
  exact Finset.card_union_le _ _

theorem vnDegreeIn_eq_card_inter [Fintype ι] [DecidableEq ι] (H : Matrix ρ ι F) (c : ρ)
    (S : Finset ι) : vnDegreeIn H c S = (S ∩ vnNeighbors H c).card := by
  rw [vnDegreeIn, vnNeighbors]
  congr 1
  ext v
  simp

theorem vnDegreeIn_submatrix (H : Matrix ρ ι F) (e : ι' ≃ ι) (c : ρ) (S : Finset ι') :
    vnDegreeIn (H.submatrix id e) c S = vnDegreeIn H c (S.map e.toEmbedding) := by
  rw [vnDegreeIn, vnDegreeIn, Finset.filter_map]
  exact (Finset.card_map _).symm

@[simp]
theorem extrinsicMessageDegree_empty [Fintype ρ] (H : Matrix ρ ι F) :
    extrinsicMessageDegree H ∅ = 0 := by
  simp [extrinsicMessageDegree]

theorem extrinsicMessageDegree_eq_zero_iff [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    extrinsicMessageDegree H S = 0 ↔ ∀ c : ρ, vnDegreeIn H c S ≠ 1 := by
  simp [extrinsicMessageDegree, Finset.filter_eq_empty_iff]

theorem extrinsicMessageDegree_pos_iff [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    0 < extrinsicMessageDegree H S ↔ ∃ c : ρ, vnDegreeIn H c S = 1 := by
  simp [extrinsicMessageDegree, Finset.card_pos, Finset.Nonempty]

theorem extrinsicMessageDegree_le_card [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    extrinsicMessageDegree H S ≤ Fintype.card ρ := by
  simpa [extrinsicMessageDegree] using
    Finset.card_filter_le (Finset.univ : Finset ρ) (fun c ↦ vnDegreeIn H c S = 1)

theorem extrinsicMessageDegree_union_le [Fintype ρ] [DecidableEq ι] (H : Matrix ρ ι F)
    (S T : Finset ι) :
    extrinsicMessageDegree H (S ∪ T) ≤
      extrinsicMessageDegree H S + extrinsicMessageDegree H T := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
  have hpos : 0 < vnDegreeIn H c (S ∪ T) := by omega
  obtain ⟨v, hv, hcv⟩ := (vnDegreeIn_pos_iff H c (S ∪ T)).mp hpos
  rcases Finset.mem_union.mp hv with hvS | hvT
  · refine Or.inl ?_
    have h1 : 0 < vnDegreeIn H c S := (vnDegreeIn_pos_iff H c S).mpr ⟨v, hvS, hcv⟩
    have h2 : vnDegreeIn H c S ≤ vnDegreeIn H c (S ∪ T) :=
      vnDegreeIn_mono H c Finset.subset_union_left
    omega
  · refine Or.inr ?_
    have h1 : 0 < vnDegreeIn H c T := (vnDegreeIn_pos_iff H c T).mpr ⟨v, hvT, hcv⟩
    have h2 : vnDegreeIn H c T ≤ vnDegreeIn H c (S ∪ T) :=
      vnDegreeIn_mono H c Finset.subset_union_right
    omega

theorem extrinsicMessageDegree_submatrix [Fintype ρ] (H : Matrix ρ ι F) (e : ι' ≃ ι)
    (S : Finset ι') :
    extrinsicMessageDegree (H.submatrix id e) S =
      extrinsicMessageDegree H (S.map e.toEmbedding) := by
  simp [extrinsicMessageDegree, vnDegreeIn_submatrix]

/-- Neighbor finset of a variable node `.inl v` in `tannerGraph H` is the embedded image of
`cnNeighbors H {v}`. -/
theorem tannerGraph_neighborFinset_inl [Fintype ρ] (H : Matrix ρ ι F) (v : ι)
    [Fintype ((tannerGraph H).neighborSet (.inl v))] :
    (tannerGraph H).neighborFinset (.inl v) = (cnNeighbors H {v}).map .inr := by
  ext x
  rcases x with u | c <;> simp [mem_cnNeighbors_iff]

/-- Degree of variable node `.inl v` in `tannerGraph H` equals `(cnNeighbors H {v}).card`. -/
theorem tannerGraph_degree_inl_eq_card_cnNeighbors [Fintype ρ] (H : Matrix ρ ι F) (v : ι)
    [Fintype ((tannerGraph H).neighborSet (.inl v))] :
    (tannerGraph H).degree (.inl v) = (cnNeighbors H {v}).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tannerGraph_neighborFinset_inl, Finset.card_map]

/-- Neighbor finset of a check node `.inr c` in `tannerGraph H` is the embedded image of
`vnNeighbors H c`. -/
theorem tannerGraph_neighborFinset_inr [Fintype ι] (H : Matrix ρ ι F) (c : ρ)
    [Fintype ((tannerGraph H).neighborSet (.inr c))] :
    (tannerGraph H).neighborFinset (.inr c) = (vnNeighbors H c).map .inl := by
  ext x
  rcases x with v | c' <;> simp

/-- Degree of check node `.inr c` in `tannerGraph H` equals `(vnNeighbors H c).card`. -/
theorem tannerGraph_degree_inr_eq_card_vnNeighbors [Fintype ι] (H : Matrix ρ ι F) (c : ρ)
    [Fintype ((tannerGraph H).neighborSet (.inr c))] :
    (tannerGraph H).degree (.inr c) = (vnNeighbors H c).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tannerGraph_neighborFinset_inr, Finset.card_map]

end Neighborhoods

/-! ### 3. Stopping Sets and Minimum Stopping Set Weight -/

section StoppingSets

variable {ρ ι ι' F : Type*}

section ZeroDecidable

variable [Zero F] [DecidableEq F]

/-- A nonempty finite subset `S : Finset ι` of variable nodes is a **stopping set** of `H` if
every check node adjacent to `S` has at least two neighbors in `S`. -/
@[expose]
def IsStoppingSet (H : Matrix ρ ι F) (S : Finset ι) : Prop :=
  S.Nonempty ∧ ∀ c : ρ, (∃ v ∈ S, H c v ≠ 0) → 2 ≤ vnDegreeIn H c S

theorem isStoppingSet_def (H : Matrix ρ ι F) (S : Finset ι) :
    IsStoppingSet H S =
      (S.Nonempty ∧ ∀ c : ρ, (∃ v ∈ S, H c v ≠ 0) → 2 ≤ vnDegreeIn H c S) :=
  rfl

@[grind =]
theorem isStoppingSet_iff (H : Matrix ρ ι F) (S : Finset ι) :
    IsStoppingSet H S ↔ S.Nonempty ∧ ∀ c : ρ, (∃ v ∈ S, H c v ≠ 0) → 2 ≤ vnDegreeIn H c S :=
  Iff.rfl

theorem isStoppingSet_iff_forall_ne_one (H : Matrix ρ ι F) (S : Finset ι) :
    IsStoppingSet H S ↔ S.Nonempty ∧ ∀ c : ρ, vnDegreeIn H c S ≠ 1 := by
  rw [isStoppingSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h c hex ↦ ?_⟩
  · have hpos : 0 < vnDegreeIn H c S := by omega
    have h2 : 2 ≤ vnDegreeIn H c S := h c ((vnDegreeIn_pos_iff H c S).mp hpos)
    omega
  · have h1 : 1 ≤ vnDegreeIn H c S := (vnDegreeIn_pos_iff H c S).mpr hex
    have hne : vnDegreeIn H c S ≠ 1 := h c
    omega

theorem isStoppingSet_iff_nonempty_and_emd_eq_zero [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    IsStoppingSet H S ↔ S.Nonempty ∧ extrinsicMessageDegree H S = 0 := by
  rw [isStoppingSet_iff_forall_ne_one, extrinsicMessageDegree_eq_zero_iff]

theorem IsStoppingSet.nonempty {H : Matrix ρ ι F} {S : Finset ι} (hS : IsStoppingSet H S) :
    S.Nonempty :=
  hS.1

theorem not_isStoppingSet_empty (H : Matrix ρ ι F) : ¬ IsStoppingSet H ∅ := by
  simp [IsStoppingSet]

/-- The union of two stopping sets is a stopping set. -/
theorem IsStoppingSet.union [DecidableEq ι] {H : Matrix ρ ι F} {S T : Finset ι}
    (hS : IsStoppingSet H S) (hT : IsStoppingSet H T) : IsStoppingSet H (S ∪ T) := by
  refine ⟨hS.1.mono Finset.subset_union_left, fun c ⟨v, hv, hcv⟩ ↦ ?_⟩
  rcases Finset.mem_union.mp hv with hvS | hvT
  · exact (hS.2 c ⟨v, hvS, hcv⟩).trans (vnDegreeIn_mono H c Finset.subset_union_left)
  · exact (hT.2 c ⟨v, hvT, hcv⟩).trans (vnDegreeIn_mono H c Finset.subset_union_right)

/-- Column reindexing preserves stopping sets. -/
theorem isStoppingSet_submatrix_map_iff (H : Matrix ρ ι F) (e : ι' ≃ ι) (S : Finset ι') :
    IsStoppingSet (H.submatrix id e) S ↔ IsStoppingSet H (S.map e.toEmbedding) := by
  simp only [isStoppingSet_iff, Finset.map_nonempty, vnDegreeIn_submatrix]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ imp_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v, hv, hcv⟩
    exact ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hcv⟩
  · rintro ⟨v, hv, hcv⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact ⟨v', hv', hcv⟩

/-- Every variable node adjacent to at least one check node forms a non-stopping singleton. -/
theorem not_isStoppingSet_singleton_of_ne_zero (H : Matrix ρ ι F) (v : ι)
    (hv : ∃ c : ρ, H c v ≠ 0) : ¬ IsStoppingSet H {v} := by
  intro hS
  obtain ⟨c, hcv⟩ := hv
  have h2 : 2 ≤ vnDegreeIn H c {v} := hS.2 c ⟨v, Finset.mem_singleton_self v, hcv⟩
  have hle : vnDegreeIn H c {v} ≤ ({v} : Finset ι).card := vnDegreeIn_le_card H c {v}
  simp at hle
  omega

/-- Any variable node of positive degree in `tannerGraph H` fails to form a singleton stopping
set. -/
theorem not_isStoppingSet_singleton_of_pos_degree (H : Matrix ρ ι F) (v : ι)
    [Fintype ((tannerGraph H).neighborSet (.inl v))]
    (hdeg : 0 < (tannerGraph H).degree (.inl v)) : ¬ IsStoppingSet H {v} := by
  obtain ⟨x, hadj⟩ := (SimpleGraph.degree_pos_iff_exists_adj (tannerGraph H) (.inl v)).mp hdeg
  rcases x with u | c
  · exact False.elim hadj
  · exact not_isStoppingSet_singleton_of_ne_zero H v ⟨c, hadj⟩

/-- Any variable node of degree at least `2` in `tannerGraph H` fails to form a singleton stopping
set. -/
theorem not_isStoppingSet_singleton_of_two_le_degree (H : Matrix ρ ι F) (v : ι)
    [Fintype ((tannerGraph H).neighborSet (.inl v))]
    (hdeg : 2 ≤ (tannerGraph H).degree (.inl v)) : ¬ IsStoppingSet H {v} :=
  not_isStoppingSet_singleton_of_pos_degree H v (by omega)

end ZeroDecidable

section LinearBridge

variable [Field F] [Fintype ι] [DecidableEq F]

/-- The support of any nonzero codeword in `H.checkedBy` is a stopping set of `H`. -/
theorem support_mem_checkedBy_isStoppingSet (H : Matrix ρ ι F) {x : ι → F}
    [Fintype (Function.support x)] (hx : x ∈ H.checkedBy) (hx0 : x ≠ 0) :
    IsStoppingSet H (Function.support x).toFinset := by
  rw [isStoppingSet_iff_forall_ne_one]
  refine ⟨?_, fun c hc1 ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    exact ⟨v, Set.mem_toFinset.mpr hv⟩
  · rw [vnDegreeIn, Finset.card_eq_one] at hc1
    obtain ⟨u₀, hu₀⟩ := hc1
    have hu₀_mem : u₀ ∈ (Function.support x).toFinset.filter (fun v ↦ H c v ≠ 0) :=
      hu₀ ▸ Finset.mem_singleton_self u₀
    simp only [Finset.mem_filter, Set.mem_toFinset, Function.mem_support] at hu₀_mem
    have hmul : (H *ᵥ x) c = 0 := congrFun (Matrix.mem_checkedBy_iff.mp hx) c
    rw [Matrix.mulVec, dotProduct] at hmul
    have hsum : ∑ u : ι, H c u * x u = H c u₀ * x u₀ := by
      refine Finset.sum_eq_single u₀ (fun u _ hu ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ u₀)))
      by_cases hxu : x u = 0
      · simp [hxu]
      · by_cases hcu : H c u = 0
        · simp [hcu]
        · have hmem : u ∈ (Function.support x).toFinset.filter (fun v ↦ H c v ≠ 0) := by
            simp [hxu, hcu]
          rw [hu₀, Finset.mem_singleton] at hmem
          exact False.elim (hu hmem)
    rw [hsum] at hmul
    exact mul_ne_zero hu₀_mem.2 hu₀_mem.1 hmul

/-- Filtered-finset version of `support_mem_checkedBy_isStoppingSet` without requiring a
`Fintype (Function.support x)` instance in the statement. -/
theorem supportFilter_mem_checkedBy_isStoppingSet (H : Matrix ρ ι F) {x : ι → F}
    (hx : x ∈ H.checkedBy) (hx0 : x ≠ 0) :
    IsStoppingSet H (Finset.univ.filter fun v : ι ↦ x v ≠ 0) := by
  classical
  have hsupp : Finset.univ.filter (fun v : ι ↦ x v ≠ 0) = (Function.support x).toFinset := by
    ext v; simp
  rw [hsupp]
  exact support_mem_checkedBy_isStoppingSet H hx hx0

/-- If `H : Matrix ρ ι F` over a field has strictly fewer rows than columns, then `H` admits at
least one stopping set. -/
theorem exists_isStoppingSet_of_card_lt [Fintype ρ] (H : Matrix ρ ι F)
    (hlt : Fintype.card ρ < Fintype.card ι) : ∃ S : Finset ι, IsStoppingSet H S := by
  classical
  have hdim : 0 < Module.finrank F H.checkedBy := by
    rw [Matrix.finrank_checkedBy]
    have hr : H.rank ≤ Fintype.card ρ := H.rank_le_card_height
    omega
  have hne_bot : H.checkedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨(Function.support x).toFinset, support_mem_checkedBy_isStoppingSet H hx hx0⟩

end LinearBridge

section MinStoppingWeight

variable [Zero F] [DecidableEq F]

/-- The minimum cardinality of a stopping set of `H` (or `0` when `H` has no stopping sets). -/
@[expose]
noncomputable def minStoppingSetWeight (H : Matrix ρ ι F) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, IsStoppingSet H S ∧ S.card = k}

theorem minStoppingSetWeight_def (H : Matrix ρ ι F) :
    minStoppingSetWeight H = sInf {k : ℕ | ∃ S : Finset ι, IsStoppingSet H S ∧ S.card = k} :=
  rfl

/-- Whenever `H` admits a stopping set, there exists a stopping set attaining
`minStoppingSetWeight H`. -/
theorem exists_isStoppingSet_card_eq_minStoppingSetWeight (H : Matrix ρ ι F)
    (h : ∃ S : Finset ι, IsStoppingSet H S) :
    ∃ S : Finset ι, IsStoppingSet H S ∧ S.card = minStoppingSetWeight H := by
  obtain ⟨S₀, hS₀⟩ := h
  have hne : ({k : ℕ | ∃ S : Finset ι, IsStoppingSet H S ∧ S.card = k}).Nonempty :=
    ⟨S₀.card, S₀, hS₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Whenever `H` admits a stopping set, `1 ≤ minStoppingSetWeight H`. -/
theorem one_le_minStoppingSetWeight_of_exists (H : Matrix ρ ι F)
    (h : ∃ S : Finset ι, IsStoppingSet H S) : 1 ≤ minStoppingSetWeight H := by
  obtain ⟨S, hS, hcard⟩ := exists_isStoppingSet_card_eq_minStoppingSetWeight H h
  rw [← hcard, Finset.one_le_card]
  exact hS.nonempty

/-- Every stopping set has cardinality at least `minStoppingSetWeight H`. -/
theorem minStoppingSetWeight_le_card {H : Matrix ρ ι F} {S : Finset ι}
    (hS : IsStoppingSet H S) : minStoppingSetWeight H ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- No variable set of cardinality strictly smaller than `minStoppingSetWeight H` is a stopping
set. -/
theorem not_isStoppingSet_of_card_lt_minStoppingSetWeight {H : Matrix ρ ι F} {S : Finset ι}
    (hlt : S.card < minStoppingSetWeight H) : ¬ IsStoppingSet H S :=
  fun hS ↦ Nat.not_le_of_gt hlt (minStoppingSetWeight_le_card hS)

/-- Column reindexing preserves `minStoppingSetWeight`. -/
theorem minStoppingSetWeight_submatrix (H : Matrix ρ ι F) (e : ι' ≃ ι) :
    minStoppingSetWeight (H.submatrix id e) = minStoppingSetWeight H := by
  unfold minStoppingSetWeight
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEmbedding, (isStoppingSet_submatrix_map_iff H e S).mp hS, Finset.card_map _⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.symm.toEmbedding, ?_, Finset.card_map _⟩
    rw [isStoppingSet_submatrix_map_iff]
    simpa [Finset.map_map] using hS

end MinStoppingWeight

end StoppingSets

/-! ### 4. Peeling Decoder Termination and Correctness -/

section PeelingDecoder

variable {ρ ι ι' F : Type*} [Zero F] [DecidableEq F]

/-- One step of the peeling decoder on an erasure set `E : Finset ι`: retain precisely the
variable nodes `v ∈ E` not incident to any degree-`1` check node in `E`. -/
@[expose]
noncomputable def peelStep (H : Matrix ρ ι F) (E : Finset ι) : Finset ι := by
  classical
  exact E.filter (fun v ↦ ¬ ∃ c : ρ, vnDegreeIn H c E = 1 ∧ H c v ≠ 0)

theorem peelStep_def (H : Matrix ρ ι F) (E : Finset ι) :
    peelStep H E = by
      classical
      exact E.filter (fun v ↦ ¬ ∃ c : ρ, vnDegreeIn H c E = 1 ∧ H c v ≠ 0) :=
  rfl

@[grind =]
theorem mem_peelStep_iff (H : Matrix ρ ι F) (E : Finset ι) (v : ι) :
    v ∈ peelStep H E ↔ v ∈ E ∧ ¬ ∃ c : ρ, vnDegreeIn H c E = 1 ∧ H c v ≠ 0 := by
  classical
  simp [peelStep]

@[simp]
theorem peelStep_empty (H : Matrix ρ ι F) : peelStep H ∅ = ∅ := by
  ext v; simp [mem_peelStep_iff]

theorem peelStep_subset (H : Matrix ρ ι F) (E : Finset ι) : peelStep H E ⊆ E := by
  intro v hv
  exact (mem_peelStep_iff H E v).mp hv |>.1

theorem peelStep_mono (H : Matrix ρ ι F) {E₁ E₂ : Finset ι} (hE : E₁ ⊆ E₂) :
    peelStep H E₁ ⊆ peelStep H E₂ := by
  intro v hv
  rw [mem_peelStep_iff] at hv ⊢
  refine ⟨hE hv.1, ?_⟩
  rintro ⟨c, hc2, hcv⟩
  apply hv.2
  refine ⟨c, ?_, hcv⟩
  have h1 : 1 ≤ vnDegreeIn H c E₁ := (vnDegreeIn_pos_iff H c E₁).mpr ⟨v, hv.1, hcv⟩
  have hle : vnDegreeIn H c E₁ ≤ vnDegreeIn H c E₂ := vnDegreeIn_mono H c hE
  omega

/-- Every stopping set is a fixed point of `peelStep H`. -/
theorem IsStoppingSet.peelStep_eq {H : Matrix ρ ι F} {S : Finset ι} (hS : IsStoppingSet H S) :
    peelStep H S = S := by
  refine (peelStep_subset H S).antisymm fun v hv ↦ ?_
  rw [mem_peelStep_iff]
  refine ⟨hv, ?_⟩
  rintro ⟨c, hdeg, _⟩
  exact ((isStoppingSet_iff_forall_ne_one H S).mp hS).2 c hdeg

/-- Any stopping set contained in `E` survives one peeling step. -/
theorem IsStoppingSet.subset_peelStep {H : Matrix ρ ι F} {S E : Finset ι}
    (hS : IsStoppingSet H S) (hSE : S ⊆ E) : S ⊆ peelStep H E := by
  rw [← hS.peelStep_eq]
  exact peelStep_mono H hSE

/-- Iterated peeling decoder on `E : Finset ι`, applying `peelStep H` `E.card` times. -/
@[expose]
noncomputable def peelFix (H : Matrix ρ ι F) (E : Finset ι) : Finset ι :=
  (peelStep H)^[E.card] E

theorem peelFix_def (H : Matrix ρ ι F) (E : Finset ι) :
    peelFix H E = (peelStep H)^[E.card] E :=
  rfl

@[simp]
theorem peelFix_empty (H : Matrix ρ ι F) : peelFix H ∅ = ∅ := by
  simp [peelFix]

theorem peelStep_iterate_subset (H : Matrix ρ ι F) (k : ℕ) (E : Finset ι) :
    (peelStep H)^[k] E ⊆ E := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (peelStep_subset H _).trans ih

theorem peelFix_subset (H : Matrix ρ ι F) (E : Finset ι) : peelFix H E ⊆ E :=
  peelStep_iterate_subset H E.card E

theorem peelStep_iterate_mono (H : Matrix ρ ι F) (k : ℕ) {E₁ E₂ : Finset ι} (hE : E₁ ⊆ E₂) :
    (peelStep H)^[k] E₁ ⊆ (peelStep H)^[k] E₂ := by
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact peelStep_mono H ih

/-- `peelFix H E` is a fixed point of `peelStep H`. -/
theorem peelStep_peelFix (H : Matrix ρ ι F) (E : Finset ι) :
    peelStep H (peelFix H E) = peelFix H E := by
  by_contra hne
  have hstep : ∀ k ≤ E.card, (peelStep H)^[k + 1] E ≠ (peelStep H)^[k] E := by
    intro k hk heq
    have hconst : ∀ m : ℕ, (peelStep H)^[k + m] E = (peelStep H)^[k] E := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using heq
    have h1 : (peelStep H)^[E.card + 1] E = (peelStep H)^[k] E := by
      have := hconst (E.card + 1 - k)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have h2 : (peelStep H)^[E.card] E = (peelStep H)^[k] E := by
      have := hconst (E.card - k)
      rwa [Nat.add_sub_cancel' hk] at this
    apply hne
    rw [peelFix, ← Function.iterate_succ_apply' (peelStep H) E.card E, h1, h2]
  have hcard : ∀ k ≤ E.card + 1, ((peelStep H)^[k] E).card + k ≤ E.card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega)
      have hss : (peelStep H)^[k + 1] E ⊂ (peelStep H)^[k] E := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, hstep k (by omega)⟩
        rw [Function.iterate_succ_apply']
        exact peelStep_subset H _
      have hlt : ((peelStep H)^[k + 1] E).card < ((peelStep H)^[k] E).card :=
        Finset.card_lt_card hss
      omega
  have hcontra := hcard (E.card + 1) le_rfl
  omega

theorem peelStep_iterate_eq_peelFix_of_le (H : Matrix ρ ι F) (E : Finset ι) {k : ℕ}
    (hk : E.card ≤ k) : (peelStep H)^[k] E = peelFix H E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), peelStep_peelFix]

theorem peelFix_mono (H : Matrix ρ ι F) {E₁ E₂ : Finset ι} (hE : E₁ ⊆ E₂) :
    peelFix H E₁ ⊆ peelFix H E₂ := by
  rw [← peelStep_iterate_eq_peelFix_of_le H E₁ (Finset.card_le_card hE)]
  exact peelStep_iterate_mono H E₂.card hE

/-- Any nonempty `peelFix H E` is a stopping set of `H`. -/
theorem peelFix_isStoppingSet_of_nonempty (H : Matrix ρ ι F) (E : Finset ι)
    (hne : (peelFix H E).Nonempty) : IsStoppingSet H (peelFix H E) := by
  rw [isStoppingSet_iff_forall_ne_one]
  refine ⟨hne, fun c hc1 ↦ ?_⟩
  have hpos : 0 < vnDegreeIn H c (peelFix H E) := by omega
  obtain ⟨v, hv, hcv⟩ := (vnDegreeIn_pos_iff H c (peelFix H E)).mp hpos
  have hv' : v ∈ peelStep H (peelFix H E) := by rwa [peelStep_peelFix]
  exact ((mem_peelStep_iff H (peelFix H E) v).mp hv').2 ⟨c, hc1, hcv⟩

/-- Every stopping set is fixed by `peelFix H`. -/
theorem IsStoppingSet.peelFix_eq {H : Matrix ρ ι F} {S : Finset ι} (hS : IsStoppingSet H S) :
    peelFix H S = S := by
  unfold peelFix
  induction S.card with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hS.peelStep_eq]

/-- Every stopping set `S ⊆ E` is contained in `peelFix H E` (hence `peelFix H E` is the unique
maximal stopping set inside `E` whenever nonempty). -/
theorem IsStoppingSet.subset_peelFix {H : Matrix ρ ι F} {S E : Finset ι}
    (hS : IsStoppingSet H S) (hSE : S ⊆ E) : S ⊆ peelFix H E := by
  rw [← hS.peelFix_eq]
  exact peelFix_mono H hSE

/-- The peeling decoder completely recovers an erasure pattern `E` iff `E` contains no stopping
set of `H`. -/
theorem peelFix_eq_empty_iff (H : Matrix ρ ι F) (E : Finset ι) :
    peelFix H E = ∅ ↔ ¬ ∃ S ⊆ E, IsStoppingSet H S := by
  constructor
  · rintro hemp ⟨S, hSE, hS⟩
    have hsub : S ⊆ peelFix H E := hS.subset_peelFix hSE
    rw [hemp, Finset.subset_empty] at hsub
    have := hS.nonempty
    simp [hsub] at this
  · intro hno
    by_contra hne
    have hne' : peelFix H E ≠ ∅ := hne
    rw [Finset.ne_empty_iff_nonempty] at hne'
    exact hno ⟨peelFix H E, peelFix_subset H E, peelFix_isStoppingSet_of_nonempty H E hne'⟩

/-- Exact erasure recovery below the minimum stopping set weight: any erasure pattern `E` with
`E.card < minStoppingSetWeight H` satisfies `peelFix H E = ∅`. -/
theorem peelFix_eq_empty_of_card_lt_minStoppingSetWeight (H : Matrix ρ ι F) {E : Finset ι}
    (hlt : E.card < minStoppingSetWeight H) : peelFix H E = ∅ := by
  rw [peelFix_eq_empty_iff]
  rintro ⟨S, hSE, hS⟩
  have h1 : minStoppingSetWeight H ≤ S.card := minStoppingSetWeight_le_card hS
  have h2 : S.card ≤ E.card := Finset.card_le_card hSE
  omega

/-- If `H` has no stopping sets at all, the peeling decoder recovers every finite erasure set. -/
theorem peelFix_eq_empty_of_not_exists_isStoppingSet (H : Matrix ρ ι F)
    (hno : ¬ ∃ S : Finset ι, IsStoppingSet H S) (E : Finset ι) : peelFix H E = ∅ := by
  rw [peelFix_eq_empty_iff]
  rintro ⟨S, -, hS⟩
  exact hno ⟨S, hS⟩

/-- Column reindexing commutes with `peelStep`. -/
theorem peelStep_submatrix (H : Matrix ρ ι F) (e : ι' ≃ ι) (E : Finset ι') :
    peelStep (H.submatrix id e) E =
      (peelStep H (E.map e.toEmbedding)).preimage e e.injective.injOn := by
  ext v
  rw [Finset.mem_preimage, mem_peelStep_iff, mem_peelStep_iff, Finset.mem_map]
  simp only [Equiv.toEmbedding_apply, Matrix.submatrix_apply, id_eq, vnDegreeIn_submatrix]
  constructor
  · rintro ⟨hv, hno⟩
    exact ⟨⟨v, hv, rfl⟩, hno⟩
  · rintro ⟨⟨v', hv', hveq⟩, hno⟩
    rw [e.injective hveq] at hv'
    exact ⟨hv', hno⟩

end PeelingDecoder

/-! ### 5. Cycle-in-Stopping-Set Theorem and Girth Lower Bound -/

section CycleAndGirth

/-- On any simple graph `G : SimpleGraph V`, a nonempty finite subset `U : Finset V` whose
induced minimum degree is at least `2` contains a cycle of `G`. -/
theorem exists_isCycle_mem_of_two_le_degree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hUne : U.Nonempty) (hUdeg : ∀ u ∈ U, 2 ≤ (U.filter (G.Adj u)).card) :
    ∃ a ∈ U, ∃ w : G.Walk a a, w.IsCycle ∧ ∀ x ∈ w.support, x ∈ U := by
  classical
  let G' : SimpleGraph (U : Set V) := G.induce (U : Set V)
  have hne : Nonempty (U : Set V) := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G'
  have hcard : 1 ≤ ((U.filter (G.Adj u.val)).erase p.snd.val).card := by
    have h2 : 2 ≤ (U.filter (G.Adj u.val)).card := hUdeg u.val u.prop
    have h1 := Finset.pred_card_le_card_erase (s := U.filter (G.Adj u.val)) (a := p.snd.val)
    omega
  obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp hcard
  have hw_ne_snd : w ≠ p.snd.val := (Finset.mem_erase.mp hw_erase).1
  have hw_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hw_erase).2
  have hwU : w ∈ U := hw_filt.1
  have huw : G.Adj u.val w := hw_filt.2
  let w' : (U : Set V) := ⟨w, hwU⟩
  have hadj' : G'.Adj u w' := huw
  have hw'_ne_snd : w' ≠ p.snd := fun h ↦ hw_ne_snd (congrArg Subtype.val h)
  have hw'_supp : w' ∈ p.support := by
    by_contra hnot
    have hp' : (Walk.cons hadj'.symm p).IsPath :=
      (Walk.cons_isPath_iff hadj'.symm p).mpr ⟨hp, hnot⟩
    have hle := hmax w' v (Walk.cons hadj'.symm p) hp'
    simp only [Walk.length_cons] at hle
    omega
  let q : G'.Walk u w' := p.takeUntil w' hw'_supp
  let c : G'.Walk w' w' := Walk.cons hadj'.symm q
  have hq_path : q.IsPath := hp.takeUntil hw'_supp
  have hedge : s(w', u) ∉ q.edges := by
    intro he
    have he' : s(u, w') ∈ q.edges := Sym2.eq_swap ▸ he
    have hep : s(u, w') ∈ p.edges := Walk.edges_takeUntil_subset_edges p hw'_supp he'
    exact hw'_ne_snd (hp.eq_snd_of_mem_edges hep)
  have hc : c.IsCycle := (Walk.cons_isCycle_iff q hadj'.symm).mpr ⟨hq_path, hedge⟩
  let emb : G' ↪g G := SimpleGraph.Embedding.induce (U : Set V)
  have hcm : (c.map emb.toHom).IsCycle := hc.map emb.injective
  have hsupp_map : ∀ x ∈ (c.map emb.toHom).support, x ∈ U := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.prop
  exact ⟨emb w', w'.prop, c.map emb.toHom, hcm, hsupp_map⟩

variable {ρ ι F : Type*} [Zero F] [DecidableEq F]

/-- Tian–Jones–Villasenor–Wesel cycle-in-stopping-set theorem: every stopping set `S` whose
variable nodes all have degree at least `2` in `tannerGraph H` contains the variable-node support
of a cycle in `tannerGraph H`. -/
theorem exists_cycle_subset_of_isStoppingSet (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    {S : Finset ι} (hS : IsStoppingSet H S)
    (hdeg : ∀ v ∈ S, 2 ≤ (tannerGraph H).degree (.inl v)) :
    ∃ (a : ι ⊕ ρ) (w : (tannerGraph H).Walk a a),
      w.IsCycle ∧ ∀ v : ι, Sum.inl v ∈ w.support → v ∈ S := by
  classical
  let U : Finset (ι ⊕ ρ) := S.map .inl ∪ S.biUnion (fun v ↦ (tannerGraph H).neighborFinset (.inl v))
  have hUne : U.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hS.nonempty
    exact ⟨.inl v₀, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩)⟩
  have hUdeg : ∀ u ∈ U, 2 ≤ (U.filter ((tannerGraph H).Adj u)).card := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu_left | hu_right
    · obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hu_left
      have hsub : (tannerGraph H).neighborFinset (.inl v) ⊆
          U.filter ((tannerGraph H).Adj (.inl v)) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨v, hvS, hy⟩
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      have h2 := hdeg v hvS
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
      exact h2.trans (Finset.card_le_card hsub)
    · obtain ⟨v, hvS, hu_nbr⟩ := Finset.mem_biUnion.mp hu_right
      have hadj : (tannerGraph H).Adj (.inl v) u :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu_nbr
      rcases u with v' | c
      · exact False.elim hadj
      · have hcv : H c v ≠ 0 := hadj
        have h2 : 2 ≤ vnDegreeIn H c S := hS.2 c ⟨v, hvS, hcv⟩
        have hsub : (S.filter (fun w ↦ H c w ≠ 0)).map .inl ⊆
            U.filter ((tannerGraph H).Adj (.inr c)) := by
          intro x hx
          obtain ⟨w, hw_filt, rfl⟩ := Finset.mem_map.mp hx
          have hwS : w ∈ S := (Finset.mem_filter.mp hw_filt).1
          have hcw : H c w ≠ 0 := (Finset.mem_filter.mp hw_filt).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hwS, rfl⟩), hcw⟩
        rw [vnDegreeIn] at h2
        calc
          2 ≤ (S.filter (fun w ↦ H c w ≠ 0)).card := h2
          _ = ((S.filter (fun w ↦ H c w ≠ 0)).map .inl).card := (Finset.card_map _).symm
          _ ≤ (U.filter ((tannerGraph H).Adj (.inr c))).card := Finset.card_le_card hsub
  obtain ⟨a, -, w, hw, hsupp⟩ := exists_isCycle_mem_of_two_le_degree (tannerGraph H) hUne hUdeg
  refine ⟨a, w, hw, fun v hv ↦ ?_⟩
  have hvU : Sum.inl v ∈ U := hsupp (.inl v) hv
  rcases Finset.mem_union.mp hvU with hv_left | hv_right
  · obtain ⟨v', hv'S, hveq⟩ := Finset.mem_map.mp hv_left
    exact (Sum.inl.inj hveq) ▸ hv'S
  · obtain ⟨v', -, hv'_nbr⟩ := Finset.mem_biUnion.mp hv_right
    have hadj : (tannerGraph H).Adj (.inl v') (.inl v) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hv'_nbr
    exact False.elim hadj

/-- Under the cycle-in-stopping-set hypotheses, `tannerGraph H` is non-acyclic and has girth at
least `4`. -/
theorem four_le_girth_of_isStoppingSet (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    {S : Finset ι} (hS : IsStoppingSet H S)
    (hdeg : ∀ v ∈ S, 2 ≤ (tannerGraph H).degree (.inl v)) :
    4 ≤ (tannerGraph H).girth := by
  obtain ⟨a, w, hw, -⟩ := exists_cycle_subset_of_isStoppingSet H hS hdeg
  have hnonacyc : ¬ (tannerGraph H).IsAcyclic := fun h ↦ h w hw
  obtain ⟨a', w', hw', hg⟩ := SimpleGraph.exists_girth_eq_length.mpr hnonacyc
  rw [hg]
  exact (tannerGraph_isCycle_four_le_length H hw').2

/-- Girth bound for a stopping set `S`: if `IsStoppingSet H S` and every variable node in `S` has
degree at least `2`, then `(tannerGraph H).girth ≤ 2 * S.card`. -/
theorem girth_le_two_mul_card_of_isStoppingSet (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    {S : Finset ι} (hS : IsStoppingSet H S)
    (hdeg : ∀ v ∈ S, 2 ≤ (tannerGraph H).degree (.inl v)) :
    (tannerGraph H).girth ≤ 2 * S.card := by
  obtain ⟨a, w, hw, hsupp⟩ := exists_cycle_subset_of_isStoppingSet H hS hdeg
  have hg : (tannerGraph H).girth ≤ w.length := hw.girth_le_length
  have hlen : w.length = 2 * {v : ι | Sum.inl v ∈ w.support}.ncard :=
    tannerGraph_isCycle_length_eq_two_mul_ncard H hw
  have hsub : {v : ι | Sum.inl v ∈ w.support} ⊆ (S : Set ι) := fun v hv ↦ hsupp v hv
  have hncard : {v : ι | Sum.inl v ∈ w.support}.ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hsub S.finite_toSet
  omega

/-- Half-girth lower bound on stopping set cardinality. -/
theorem girth_div_two_le_card_of_isStoppingSet (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    {S : Finset ι} (hS : IsStoppingSet H S)
    (hdeg : ∀ v ∈ S, 2 ≤ (tannerGraph H).degree (.inl v)) :
    (tannerGraph H).girth / 2 ≤ S.card := by
  have h := girth_le_two_mul_card_of_isStoppingSet H hS hdeg
  omega

/-- Girth bound on the minimum stopping set weight: when a stopping set exists and every variable
node has degree at least `2`, `(tannerGraph H).girth ≤ 2 * minStoppingSetWeight H`. -/
theorem girth_le_two_mul_minStoppingSetWeight (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    (hex : ∃ S : Finset ι, IsStoppingSet H S)
    (hdeg : ∀ v : ι, 2 ≤ (tannerGraph H).degree (.inl v)) :
    (tannerGraph H).girth ≤ 2 * minStoppingSetWeight H := by
  obtain ⟨S, hS, hcard⟩ := exists_isStoppingSet_card_eq_minStoppingSetWeight H hex
  rw [← hcard]
  exact girth_le_two_mul_card_of_isStoppingSet H hS (fun v _ ↦ hdeg v)

/-- Half-girth lower bound on `minStoppingSetWeight H`. -/
theorem girth_div_two_le_minStoppingSetWeight (H : Matrix ρ ι F)
    [∀ v : ι, Fintype ((tannerGraph H).neighborSet (.inl v))]
    (hex : ∃ S : Finset ι, IsStoppingSet H S)
    (hdeg : ∀ v : ι, 2 ≤ (tannerGraph H).degree (.inl v)) :
    (tannerGraph H).girth / 2 ≤ minStoppingSetWeight H := by
  have h := girth_le_two_mul_minStoppingSetWeight H hex hdeg
  omega

end CycleAndGirth

/-! ### 6. Concrete Nontrivial Witnesses over `ZMod 2` -/

section Witnesses

/-- Concrete `4 × 8` binary parity-check matrix whose column `j : Fin 8` has `0` in row
`j.val / 2` and `1` in all other rows. Every variable node has degree `3`, the matrix has full
rank `4`, rate `4 / 8`, minimum stopping set weight `2`, and girth `4`. -/
@[expose]
def witnessMatrix4x8 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val / 2 then 0 else 1

@[simp]
theorem witnessMatrix4x8_apply (i : Fin 4) (j : Fin 8) :
    witnessMatrix4x8 i j = if i.val = j.val / 2 then 0 else 1 :=
  rfl

/-- Every variable node of `witnessMatrix4x8` has degree `3` in its Tanner graph. -/
theorem witnessMatrix4x8_degree_inl (v : Fin 8) :
    (tannerGraph witnessMatrix4x8).degree (.inl v) = 3 := by
  rw [tannerGraph_degree_inl_eq_card_cnNeighbors, cnNeighbors_def]
  have hsub : (Finset.univ.filter fun c : Fin 4 ↦
      ∃ w : ({v} : Finset (Fin 8)), witnessMatrix4x8 c w.val ≠ 0) =
      Finset.univ.filter fun c : Fin 4 ↦ witnessMatrix4x8 c v ≠ 0 := by
    ext c; simp
  rw [hsub]
  fin_cases v <;> decide

/-- The `4` rows of `witnessMatrix4x8` are linearly independent over `ZMod 2`. -/
theorem witnessMatrix4x8_linearIndependent_row :
    LinearIndependent (ZMod 2) witnessMatrix4x8.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  have h0 := congrFun hsum 0
  have h2 := congrFun hsum 2
  have h4 := congrFun hsum 4
  have h6 := congrFun hsum 6
  simp only [Finset.sum_apply, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply,
    witnessMatrix4x8_apply] at h0 h2 h4 h6
  norm_num at h0 h2 h4 h6
  have htwo : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> rfl
  have hs : (g 1 + g 2 + g 3) + (g 0 + g 2 + g 3) + (g 0 + g 1 + g 3) + (g 0 + g 1 + g 2) =
      ((g 0 + g 0) + g 0) + ((g 1 + g 1) + g 1) + ((g 2 + g 2) + g 2) +
        ((g 3 + g 3) + g 3) := by ring
  have htot : g 0 + g 1 + g 2 + g 3 = 0 := by
    have hz : ((g 0 + g 0) + g 0) + ((g 1 + g 1) + g 1) + ((g 2 + g 2) + g 2) +
        ((g 3 + g 3) + g 3) = 0 := by
      rw [← hs, h0, h2, h4, h6]; ring
    simpa only [htwo, zero_add] using hz
  have hg0 : g 0 = 0 := by
    calc g 0 = (g 0 + g 1 + g 2 + g 3) - (g 1 + g 2 + g 3) := by ring
      _ = 0 := by rw [htot, h0, sub_zero]
  have hg1 : g 1 = 0 := by
    calc g 1 = (g 0 + g 1 + g 2 + g 3) - (g 0 + g 2 + g 3) := by ring
      _ = 0 := by rw [htot, h2, sub_zero]
  have hg2 : g 2 = 0 := by
    calc g 2 = (g 0 + g 1 + g 2 + g 3) - (g 0 + g 1 + g 3) := by ring
      _ = 0 := by rw [htot, h4, sub_zero]
  have hg3 : g 3 = 0 := by
    calc g 3 = (g 0 + g 1 + g 2 + g 3) - (g 0 + g 1 + g 2) := by ring
      _ = 0 := by rw [htot, h6, sub_zero]
  fin_cases i <;> assumption

/-- `witnessMatrix4x8` has full rank `4`. -/
theorem witnessMatrix4x8_rank : witnessMatrix4x8.rank = 4 := by
  rw [witnessMatrix4x8_linearIndependent_row.rank_matrix, Fintype.card_fin]

/-- The binary code checked by `witnessMatrix4x8` has dimension `4` (rate `1/2`). -/
theorem witnessMatrix4x8_checkedBy_finrank :
    Module.finrank (ZMod 2) witnessMatrix4x8.checkedBy = 4 := by
  rw [Matrix.finrank_checkedBy, witnessMatrix4x8_rank, Fintype.card_fin]

/-- Positive witness: `{0, 1}` is a stopping set of `witnessMatrix4x8`. -/
theorem witnessMatrix4x8_pair_isStoppingSet : IsStoppingSet witnessMatrix4x8 {0, 1} := by
  rw [isStoppingSet_iff_forall_ne_one]
  refine ⟨⟨0, by simp⟩, fun c ↦ ?_⟩
  fin_cases c <;> decide

/-- Negative witness: `{0}` is not a stopping set of `witnessMatrix4x8`. -/
theorem witnessMatrix4x8_singleton_not_isStoppingSet : ¬ IsStoppingSet witnessMatrix4x8 {0} :=
  not_isStoppingSet_singleton_of_two_le_degree witnessMatrix4x8 0
    (by rw [witnessMatrix4x8_degree_inl]; omega)

/-- The minimum stopping set weight of `witnessMatrix4x8` is `2`. -/
theorem witnessMatrix4x8_minStoppingSetWeight : minStoppingSetWeight witnessMatrix4x8 = 2 := by
  refine le_antisymm ?_ ?_
  · exact minStoppingSetWeight_le_card witnessMatrix4x8_pair_isStoppingSet
  · obtain ⟨S, hS, hcard⟩ := exists_isStoppingSet_card_eq_minStoppingSetWeight witnessMatrix4x8
      ⟨{0, 1}, witnessMatrix4x8_pair_isStoppingSet⟩
    rw [← hcard]
    by_contra! hlt
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS.nonempty
    have h1 : S.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    exact not_isStoppingSet_singleton_of_two_le_degree witnessMatrix4x8 v
      (by rw [witnessMatrix4x8_degree_inl]; omega) hS

/-- Peeling witness on a non-stopping pair: `peelFix witnessMatrix4x8 {0, 2} = ∅`. -/
theorem witnessMatrix4x8_peelFix_pair_non_stop : peelFix witnessMatrix4x8 {0, 2} = ∅ := by
  have hstep : peelStep witnessMatrix4x8 {0, 2} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_peelStep_iff] at hv
    have hv' : v = 0 ∨ v = 2 := by simpa using hv.1
    rcases hv' with rfl | rfl
    · apply hv.2
      refine ⟨1, ?_, by decide⟩
      decide
    · apply hv.2
      refine ⟨0, ?_, by decide⟩
      decide
  rw [peelFix, show ({0, 2} : Finset (Fin 8)).card = 2 by decide]
  simp [Function.iterate_succ_apply', hstep]

/-- Peeling recovers every single-erasure pattern on `witnessMatrix4x8` directly from the minimum
stopping set weight bound. -/
theorem witnessMatrix4x8_peelFix_singleton : peelFix witnessMatrix4x8 {0} = ∅ :=
  peelFix_eq_empty_of_card_lt_minStoppingSetWeight witnessMatrix4x8
    (by rw [witnessMatrix4x8_minStoppingSetWeight]; decide)

/-- Peeling gets stuck on the stopping set `{0, 1}` of `witnessMatrix4x8`. -/
theorem witnessMatrix4x8_peelFix_pair_stop : peelFix witnessMatrix4x8 {0, 1} = {0, 1} :=
  witnessMatrix4x8_pair_isStoppingSet.peelFix_eq

/-- Cycle-in-stopping-set witness: `tannerGraph witnessMatrix4x8` admits a cycle whose variable
nodes all lie in `{0, 1}`. -/
theorem witnessMatrix4x8_exists_cycle_in_pair :
    ∃ (a : Fin 8 ⊕ Fin 4) (w : (tannerGraph witnessMatrix4x8).Walk a a),
      w.IsCycle ∧ ∀ v : Fin 8, Sum.inl v ∈ w.support → v ∈ ({0, 1} : Finset (Fin 8)) :=
  exists_cycle_subset_of_isStoppingSet witnessMatrix4x8 witnessMatrix4x8_pair_isStoppingSet
    (fun v _ ↦ by rw [witnessMatrix4x8_degree_inl]; omega)

/-- The girth of `tannerGraph witnessMatrix4x8` equals `4`, attaining equality in the girth
bound `girth ≤ 2 * minStoppingSetWeight`. -/
theorem witnessMatrix4x8_girth_eq_four : (tannerGraph witnessMatrix4x8).girth = 4 := by
  refine le_antisymm ?_ ?_
  · calc
      (tannerGraph witnessMatrix4x8).girth
          ≤ 2 * minStoppingSetWeight witnessMatrix4x8 :=
        girth_le_two_mul_minStoppingSetWeight witnessMatrix4x8
          ⟨{0, 1}, witnessMatrix4x8_pair_isStoppingSet⟩
          (fun v ↦ by rw [witnessMatrix4x8_degree_inl]; omega)
      _ = 4 := by rw [witnessMatrix4x8_minStoppingSetWeight]
  · exact four_le_girth_of_isStoppingSet witnessMatrix4x8 witnessMatrix4x8_pair_isStoppingSet
      (fun v _ ↦ by rw [witnessMatrix4x8_degree_inl]; omega)

end Witnesses

end InformationTheory
