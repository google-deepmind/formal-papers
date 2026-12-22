module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.GaleRyser.Basic

import PaperLib.Combinatorics.GaleRyser.Realization
import PaperLib.Data.Fin.DescendingSort
import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray

/-!
# Bigraphic Degree Sequences and the Gale--Ryser Characterization

This module develops the theory of bigraphic (bipartite graphical) degree-sequence pairs
`(p, q)` with `p : Fin m → ℕ` and `q : Fin n → ℕ`, bridging `SimpleGraph.IsBipartiteWith` on
`Fin m ⊕ Fin n` (and on arbitrary ambient vertex types `V`) to `{0, 1}`-valued matrices and the
Gale--Ryser characterization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Definition and realization equivalences (`PaperLib.SimpleGraph.IsBigraphic`)**:
   realization by a bipartite simple graph on `Fin m ⊕ Fin n` (`isBigraphic_def`,
   `isBigraphic_iff`, `isBigraphic_iff_exists_degree`), transport to arbitrary vertex types `V`
   with disjoint vertex enumerations (`isBigraphic_iff_exists_bipartite_simpleGraph`), and
   equivalence with `{0, 1}`-valued matrices of row sums `p` and column sums `q`
   (`isBigraphic_iff_exists_isZeroOneValued`, constructed via `_root_.SimpleGraph.bipartiteOfRel`).
2. **Basic invariances and necessary conditions**:
   all-zero sequences (`isBigraphic_zero`), left-right symmetry (`isBigraphic_swap_iff`),
   permutation invariance on both parts (`isBigraphic_comp_perm_left_iff`,
   `isBigraphic_comp_perm_right_iff`), bipartite handshake equality (`IsBigraphic.sum_eq`),
   part-size bounds (`IsBigraphic.le_right_card`, `IsBigraphic.le_left_card`), and subset-sum
   conjugate inequalities (`IsBigraphic.sum_le_sum_min_right`, `IsBigraphic.sum_le_sum_min_left`).
3. **Gale--Ryser bigraphic characterizations**:
   unsorted discrete majorization (`isBigraphic_iff_natMajorizedBy`), arbitrary subset-sum
   characterization (`isBigraphic_iff_forall_subset_sum_le_sum_min`), and antitone prefix-sum
   characterizations (`isBigraphic_iff_prefixSum_le_sum_min`,
   `isBigraphic_iff_forall_Icc_sum_le_sum_min`).

## Main declarations

* `PaperLib.SimpleGraph.IsBigraphic`, `PaperLib.SimpleGraph.isBigraphic_def`,
  `PaperLib.SimpleGraph.isBigraphic_iff`,
  `PaperLib.SimpleGraph.isBigraphic_iff_exists_degree`,
  `PaperLib.SimpleGraph.isBigraphic_iff_exists_bipartite_simpleGraph`,
  `PaperLib.SimpleGraph.isBigraphic_iff_exists_isZeroOneValued`
* `PaperLib.SimpleGraph.isBigraphic_zero`, `PaperLib.SimpleGraph.isBigraphic_swap_iff`,
  `PaperLib.SimpleGraph.isBigraphic_comp_perm_left_iff`,
  `PaperLib.SimpleGraph.isBigraphic_comp_perm_right_iff`,
  `PaperLib.SimpleGraph.IsBigraphic.sum_eq`,
  `PaperLib.SimpleGraph.IsBigraphic.le_right_card`,
  `PaperLib.SimpleGraph.IsBigraphic.le_left_card`,
  `PaperLib.SimpleGraph.IsBigraphic.sum_le_sum_min_right`,
  `PaperLib.SimpleGraph.IsBigraphic.sum_le_sum_min_left`
* `PaperLib.SimpleGraph.isBigraphic_iff_natMajorizedBy`,
  `PaperLib.SimpleGraph.isBigraphic_iff_forall_subset_sum_le_sum_min`,
  `PaperLib.SimpleGraph.isBigraphic_iff_prefixSum_le_sum_min`,
  `PaperLib.SimpleGraph.isBigraphic_iff_forall_Icc_sum_le_sum_min`

## References

* D. Gale, *A theorem on flows in networks*, Pacific Journal of Mathematics 7 (1957), no. 2,
  1073–1082, doi:10.2140/pjm.1957.7.1073.
* H. J. Ryser, *Combinatorial Properties of Matrices of Zeros and Ones*, Canadian Journal of
  Mathematics 9 (1957), 371–377, doi:10.4153/cjm-1957-044-3.
* M. Krause, *A Simple Proof of the Gale-Ryser Theorem*, The American Mathematical Monthly 103
  (1996), no. 4, 335–337, doi:10.1080/00029890.1996.12004747.
* C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, 1989,
  ISBN:9780444874894, doi:10.1016/s0924-6509(08)x7007-2.
* B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*, Cambridge University Press, 1986, ISBN:0521330599.
* Jiyun Guo, Yuqin Zhang, *Optimal conditions for $(L_1;L_2)$ to be forcibly bigraphic*,
  arXiv:2104.13068 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Definition and realization equivalences -/

section DefinitionAndEquivalences

/-- A pair of degree sequences `(p, q)` with `p : Fin m → ℕ` and `q : Fin n → ℕ` is *bigraphic*
if there exists a simple graph `G` on `Fin m ⊕ Fin n` that is bipartite with parts
`Set.range Sum.inl` and `Set.range Sum.inr`, realizing `p` on the left and `q` on the right. -/
def IsBigraphic {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ i : Fin m, (G.neighborSet (.inl i)).ncard = p i) ∧
      (∀ j : Fin n, (G.neighborSet (.inr j)).ncard = q j)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBigraphic`. -/
lemma isBigraphic_def {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      ∃ G : SimpleGraph (Fin m ⊕ Fin n),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m, (G.neighborSet (.inl i)).ncard = p i) ∧
          (∀ j : Fin n, (G.neighborSet (.inr j)).ncard = q j) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsBigraphic`. -/
@[grind =]
lemma isBigraphic_iff {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      ∃ G : SimpleGraph (Fin m ⊕ Fin n),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m, (G.neighborSet (.inl i)).ncard = p i) ∧
          (∀ j : Fin n, (G.neighborSet (.inr j)).ncard = q j) :=
  Iff.rfl

/-- `IsBigraphic p q` is equivalent to the existence of a bipartite simple graph on
`Fin m ⊕ Fin n` with decidable adjacency whose `_root_.SimpleGraph.degree` equals `p` on the left
and `q` on the right. -/
theorem isBigraphic_iff_exists_degree {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      ∃ (G : SimpleGraph (Fin m ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m, G.degree (.inl i) = p i) ∧
          (∀ j : Fin n, G.degree (.inr j) = q j) := by
  constructor
  · rintro ⟨G, hbip, hp, hq⟩
    classical
    refine ⟨G, inferInstance, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← G.ncard_neighborSet, hp i]
    · rw [← G.ncard_neighborSet, hq j]
  · rintro ⟨G, _, hbip, hp, hq⟩
    refine ⟨G, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [G.ncard_neighborSet, hp i]
    · rw [G.ncard_neighborSet, hq j]

private lemma sum_elim_injective {m n : ℕ} {V : Type*} (x : Fin m ↪ V) (y : Fin n ↪ V)
    (hxy : Disjoint (Set.range x) (Set.range y)) : Function.Injective (Sum.elim x y) := by
  rintro (i₁ | j₁) (i₂ | j₂) h
  · exact congrArg Sum.inl (x.injective h)
  · exfalso
    exact Set.disjoint_left.mp hxy ⟨i₁, rfl⟩ ⟨j₂, h.symm⟩
  · exfalso
    exact Set.disjoint_left.mp hxy ⟨i₂, h.symm⟩ ⟨j₁, rfl⟩
  · exact congrArg Sum.inr (y.injective h)

/-- `IsBigraphic p q` is equivalent to realizability on an arbitrary vertex type `V` equipped with
disjoint injective vertex enumerations `x : Fin m ↪ V` and `y : Fin n ↪ V` via a graph bipartite
between `Set.range x` and `Set.range y`. -/
theorem isBigraphic_iff_exists_bipartite_simpleGraph {m n : ℕ} {V : Type*}
    (x : Fin m ↪ V) (y : Fin n ↪ V) (hxy : Disjoint (Set.range x) (Set.range y))
    (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      ∃ G : SimpleGraph V,
        G.IsBipartiteWith (Set.range x) (Set.range y) ∧
          (∀ i : Fin m, (G.neighborSet (x i)).ncard = p i) ∧
          (∀ j : Fin n, (G.neighborSet (y j)).ncard = q j) := by
  let f : Fin m ⊕ Fin n ↪ V := ⟨Sum.elim x y, sum_elim_injective x y hxy⟩
  have hf_inl : ∀ i : Fin m, f (.inl i) = x i := fun _ ↦ rfl
  have hf_inr : ∀ j : Fin n, f (.inr j) = y j := fun _ ↦ rfl
  constructor
  · rintro ⟨G₀, hbip₀, hp₀, hq₀⟩
    refine ⟨G₀.map f, ⟨hxy, fun u v huv ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [_root_.SimpleGraph.map_adj] at huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := huv
      rcases hbip₀.mem_of_adj hab with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ | ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
    · rw [← hf_inl i, _root_.SimpleGraph.neighborSet_map,
        Set.ncard_image_of_injective _ f.injective, hp₀ i]
    · rw [← hf_inr j, _root_.SimpleGraph.neighborSet_map,
        Set.ncard_image_of_injective _ f.injective, hq₀ j]
  · rintro ⟨G, hbip, hp, hq⟩
    refine ⟨G.comap f, ⟨?_, fun u v huv ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
    · rw [_root_.SimpleGraph.comap_adj] at huv
      cases u with
      | inl i =>
        cases v with
        | inl i' =>
          have hmem : x i' ∈ Set.range y := hbip.mem_of_mem_adj ⟨i, rfl⟩ huv
          exact (Set.disjoint_left.mp hxy ⟨i', rfl⟩ hmem).elim
        | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      | inr j =>
        cases v with
        | inl i => exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
        | inr j' =>
          have hmem : y j' ∈ Set.range x := hbip.mem_of_mem_adj' ⟨j, rfl⟩ huv.symm
          exact (Set.disjoint_right.mp hxy ⟨j', rfl⟩ hmem).elim
    · have himg : f '' (G.comap f).neighborSet (.inl i) = G.neighborSet (x i) := by
        ext w
        simp only [Set.mem_image, _root_.SimpleGraph.mem_neighborSet,
          _root_.SimpleGraph.comap_adj, hf_inl]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hw
          have hmem : w ∈ Set.range y := isBipartiteWith_neighborSet_subset hbip ⟨i, rfl⟩ hw
          obtain ⟨j, rfl⟩ := hmem
          exact ⟨.inr j, hw, rfl⟩
      rw [← Set.ncard_image_of_injective ((G.comap f).neighborSet (.inl i)) f.injective,
        himg, hp i]
    · have himg : f '' (G.comap f).neighborSet (.inr j) = G.neighborSet (y j) := by
        ext w
        simp only [Set.mem_image, _root_.SimpleGraph.mem_neighborSet,
          _root_.SimpleGraph.comap_adj, hf_inr]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hw
          have hmem : w ∈ Set.range x := isBipartiteWith_neighborSet_subset' hbip ⟨j, rfl⟩ hw
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨.inl i, hw, rfl⟩
      rw [← Set.ncard_image_of_injective ((G.comap f).neighborSet (.inr j)) f.injective,
        himg, hq j]

/-- `IsBigraphic p q` holds if and only if there exists a `{0, 1}`-valued `m × n` matrix over `ℕ`
with row sums `p` and column sums `q`. -/
theorem isBigraphic_iff_exists_isZeroOneValued {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      ∃ A : Matrix (Fin m) (Fin n) ℕ,
        A.IsZeroOneValued ∧ A.rowSum = p ∧ A.colSum = q := by
  classical
  constructor
  · rintro ⟨G, hbip, hp, hq⟩
    let A : Matrix (Fin m) (Fin n) ℕ :=
      Matrix.of fun i j ↦ if G.Adj (.inl i) (.inr j) then 1 else 0
    refine ⟨A, fun i j ↦ ?_, ?_, ?_⟩
    · simp only [A, Matrix.of_apply]
      split_ifs <;> simp
    · ext i
      have hset : G.neighborSet (.inl i) =
          Sum.inr '' (↑(univ.filter fun j : Fin n ↦ G.Adj (.inl i) (.inr j)) : Set (Fin n)) := by
        ext w
        simp only [_root_.SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe, mem_filter,
          mem_univ, true_and]
        constructor
        · intro hw
          obtain ⟨j, rfl⟩ := isBipartiteWith_neighborSet_subset hbip ⟨i, rfl⟩ hw
          exact ⟨j, hw, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact hj
      have hcard : (G.neighborSet (.inl i)).ncard =
          (univ.filter fun j : Fin n ↦ G.Adj (.inl i) (.inr j)).card := by
        rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]
      rw [Matrix.rowSum_apply]
      simp only [A, Matrix.of_apply, sum_boole, Nat.cast_id]
      rw [← hcard, hp i]
    · ext j
      have hset : G.neighborSet (.inr j) =
          Sum.inl '' (↑(univ.filter fun i : Fin m ↦ G.Adj (.inl i) (.inr j)) : Set (Fin m)) := by
        ext w
        simp only [_root_.SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe, mem_filter,
          mem_univ, true_and]
        constructor
        · intro hw
          obtain ⟨i, rfl⟩ := isBipartiteWith_neighborSet_subset' hbip ⟨j, rfl⟩ hw
          exact ⟨i, hw.symm, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact hi.symm
      have hcard : (G.neighborSet (.inr j)).ncard =
          (univ.filter fun i : Fin m ↦ G.Adj (.inl i) (.inr j)).card := by
        rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
      rw [Matrix.colSum_apply]
      simp only [A, Matrix.of_apply, sum_boole, Nat.cast_id]
      rw [← hcard, hq j]
  · rintro ⟨A, hA, rfl, rfl⟩
    let G : SimpleGraph (Fin m ⊕ Fin n) :=
      _root_.SimpleGraph.bipartiteOfRel fun i j ↦ A i j = 1
    refine ⟨G, _root_.SimpleGraph.isBipartiteWith_bipartiteOfRel _, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hset : G.neighborSet (.inl i) =
          Sum.inr '' (↑(univ.filter fun j : Fin n ↦ A i j = 1) : Set (Fin n)) := by
        ext w
        cases w with
        | inl i' =>
          simp [G, _root_.SimpleGraph.mem_neighborSet,
            _root_.SimpleGraph.bipartiteOfRel_adj_inl_inl]
        | inr j =>
          simp [G, _root_.SimpleGraph.mem_neighborSet,
            _root_.SimpleGraph.bipartiteOfRel_adj_inl_inr]
      rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
        ← Nat.cast_id (univ.filter fun j : Fin n ↦ A i j = 1).card, ← sum_boole,
        Matrix.rowSum_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      rcases Matrix.isZeroOneValued_iff.mp hA i j with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hset : G.neighborSet (.inr j) =
          Sum.inl '' (↑(univ.filter fun i : Fin m ↦ A i j = 1) : Set (Fin m)) := by
        ext w
        cases w with
        | inl i =>
          simp [G, _root_.SimpleGraph.mem_neighborSet,
            _root_.SimpleGraph.bipartiteOfRel_adj_inr_inl]
        | inr j' =>
          simp [G, _root_.SimpleGraph.mem_neighborSet,
            _root_.SimpleGraph.bipartiteOfRel_adj_inr_inr]
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
        ← Nat.cast_id (univ.filter fun i : Fin m ↦ A i j = 1).card, ← sum_boole,
        Matrix.colSum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rcases Matrix.isZeroOneValued_iff.mp hA i j with h0 | h1
      · simp [h0]
      · simp [h1]

end DefinitionAndEquivalences

/-! ### 2. Basic invariances and necessary conditions -/

section BasicProperties

/-- The all-zero degree sequence pair `(0, 0)` is bigraphic (realized by the empty graph). -/
@[simp]
theorem isBigraphic_zero {m n : ℕ} :
    IsBigraphic (0 : Fin m → ℕ) (0 : Fin n → ℕ) := by
  refine ⟨⊥, ⟨?_, fun _ _ h ↦ False.elim h⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
  exact Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)

/-- Swapping the left and right degree sequences preserves bigraphicity. -/
theorem isBigraphic_swap_iff {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔ IsBigraphic q p := by
  rw [isBigraphic_iff_exists_isZeroOneValued, isBigraphic_iff_exists_isZeroOneValued]
  constructor
  · rintro ⟨A, hA, rfl, rfl⟩
    exact ⟨A.transpose, fun j i ↦ hA i j, rfl, rfl⟩
  · rintro ⟨B, hB, rfl, rfl⟩
    exact ⟨B.transpose, fun i j ↦ hB j i, rfl, rfl⟩

/-- Permuting the left degree sequence preserves bigraphicity. -/
@[simp, grind =]
theorem isBigraphic_comp_perm_left_iff {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) : IsBigraphic (p ∘ σ) q ↔ IsBigraphic p q := by
  rw [isBigraphic_iff_exists_isZeroOneValued, isBigraphic_iff_exists_isZeroOneValued]
  constructor
  · rintro ⟨A, hA, hp, hq⟩
    refine ⟨A.submatrix σ.symm (Equiv.refl (Fin n)), hA.submatrix _ _, ?_, ?_⟩
    · ext i
      rw [Matrix.rowSum_submatrix_equiv, hp]
      simp
    · ext j
      rw [Matrix.colSum_submatrix_equiv, hq]
      rfl
  · rintro ⟨A, hA, hp, hq⟩
    refine ⟨A.submatrix σ (Equiv.refl (Fin n)), hA.submatrix _ _, ?_, ?_⟩
    · ext i
      rw [Matrix.rowSum_submatrix_equiv, hp]
      rfl
    · ext j
      rw [Matrix.colSum_submatrix_equiv, hq]
      rfl

/-- Permuting the right degree sequence preserves bigraphicity. -/
@[simp, grind =]
theorem isBigraphic_comp_perm_right_iff {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) : IsBigraphic p (q ∘ τ) ↔ IsBigraphic p q := by
  rw [isBigraphic_swap_iff, isBigraphic_comp_perm_left_iff, isBigraphic_swap_iff]

/-- Bipartite handshaking lemma: in any bigraphic pair `(p, q)`, the sum of left degrees equals
the sum of right degrees. -/
theorem IsBigraphic.sum_eq {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ} (h : IsBigraphic p q) :
    ∑ i, p i = ∑ j, q j := by
  obtain ⟨A, _, rfl, rfl⟩ := (isBigraphic_iff_exists_isZeroOneValued p q).mp h
  exact Matrix.sum_rowSum_eq_sum_colSum A

/-- Every left degree in a bigraphic pair `(p, q)` is at most the right part size `n`. -/
theorem IsBigraphic.le_right_card {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (h : IsBigraphic p q) (i : Fin m) : p i ≤ n := by
  obtain ⟨A, hA, rfl, _⟩ := (isBigraphic_iff_exists_isZeroOneValued p q).mp h
  simpa using hA.rowSum_le_card i

/-- Every right degree in a bigraphic pair `(p, q)` is at most the left part size `m`. -/
theorem IsBigraphic.le_left_card {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (h : IsBigraphic p q) (j : Fin n) : q j ≤ m :=
  ((isBigraphic_swap_iff p q).mp h).le_right_card j

/-- Necessity inequality on right subsets: for any bigraphic pair `(p, q)` and any subset
`J : Finset (Fin n)` of the right part, `∑ j ∈ J, q j ≤ ∑ i, min (p i) J.card`. -/
theorem IsBigraphic.sum_le_sum_min_right {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (h : IsBigraphic p q) (J : Finset (Fin n)) :
    ∑ j ∈ J, q j ≤ ∑ i, min (p i) J.card := by
  obtain ⟨A, hA, rfl, rfl⟩ := (isBigraphic_iff_exists_isZeroOneValued p q).mp h
  have hAT : A.transpose.IsZeroOneValued := fun j i ↦ hA i j
  have hJ : J.card ≤ n := by simpa using card_le_univ J
  have hle := Matrix.sum_rowSum_le_prefixSum_conjugateTuple hAT J
  rw [Matrix.rowSum_transpose, Matrix.colSum_transpose,
    Matrix.prefixSum_conjugateTuple_eq_sum_min A.rowSum hJ] at hle
  refine hle.trans_eq ?_
  refine sum_congr rfl fun i _ ↦ min_comm _ _

/-- Necessity inequality on left subsets: for any bigraphic pair `(p, q)` and any subset
`I : Finset (Fin m)` of the left part, `∑ i ∈ I, p i ≤ ∑ j, min (q j) I.card`. -/
theorem IsBigraphic.sum_le_sum_min_left {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (h : IsBigraphic p q) (I : Finset (Fin m)) :
    ∑ i ∈ I, p i ≤ ∑ j, min (q j) I.card :=
  ((isBigraphic_swap_iff p q).mp h).sum_le_sum_min_right I

end BasicProperties

/-! ### 3. Gale--Ryser characterizations of bigraphic degree sequences -/

section GaleRyserCharacterizations

/-- **Gale--Ryser Theorem for bigraphic degree sequences (discrete majorization form)**:
`(p, q)` is bigraphic if and only if every `p i ≤ n` and `q` is discretely majorized by the
conjugate tuple `Matrix.conjugateTuple n p`. -/
theorem isBigraphic_iff_natMajorizedBy {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      (∀ i, p i ≤ n) ∧ Matrix.NatMajorizedBy q (Matrix.conjugateTuple n p) := by
  rw [isBigraphic_swap_iff, isBigraphic_iff_exists_isZeroOneValued,
    Matrix.exists_isZeroOneValued_rowSum_colSum_iff]

/-- **Gale--Ryser Theorem for bigraphic degree sequences (antitone prefix-sum form)**:
when `q` is antitone, `(p, q)` is bigraphic if and only if `∑ i, p i = ∑ j, q j` and every
prefix sum `TauCeti.prefixSum r q` (`r ≤ n`) is at most `∑ i, min (p i) r`. -/
theorem isBigraphic_iff_prefixSum_le_sum_min {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (hq : Antitone q) :
    IsBigraphic p q ↔
      (∑ i, p i = ∑ j, q j) ∧
        ∀ r ≤ n, TauCeti.prefixSum r q ≤ ∑ i, min (p i) r := by
  rw [isBigraphic_iff_natMajorizedBy,
    Matrix.natMajorizedBy_iff_of_antitone hq (Matrix.antitone_conjugateTuple n p)]
  constructor
  · rintro ⟨hp, hpref, hsum⟩
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [← Matrix.sum_conjugateTuple hp, hsum]
    · have hle := hpref r hr
      rw [Matrix.prefixSum_conjugateTuple_eq_sum_min p hr] at hle
      refine hle.trans_eq ?_
      exact sum_congr rfl fun i _ ↦ min_comm r (p i)
  · rintro ⟨hsum, hpref⟩
    have hn : ∑ i, p i ≤ ∑ i, min (p i) n := by
      have hle := hpref n le_rfl
      rwa [TauCeti.prefixSum_of_le le_rfl, ← hsum] at hle
    have hmin_eq : ∑ i : Fin m, min (p i) n = ∑ i : Fin m, p i :=
      le_antisymm (sum_le_sum fun i _ ↦ min_le_left (p i) n) hn
    have hp : ∀ i : Fin m, p i ≤ n := fun i ↦ by
      have heq := (sum_eq_sum_iff_of_le (fun i _ ↦ min_le_left (p i) n)).mp hmin_eq i (mem_univ i)
      omega
    refine ⟨hp, fun r hr ↦ ?_, ?_⟩
    · rw [Matrix.prefixSum_conjugateTuple_eq_sum_min p hr]
      refine (hpref r hr).trans_eq ?_
      exact sum_congr rfl fun i _ ↦ min_comm (p i) r
    · rw [Matrix.sum_conjugateTuple hp, hsum]

/-- **Gale--Ryser Theorem for bigraphic degree sequences (interval prefix-sum form)**:
when `q` is antitone, `(p, q)` is bigraphic if and only if `∑ i, p i = ∑ j, q j` and every
prefix sum `TauCeti.prefixSum r q` (`1 ≤ r ≤ n`) is at most `∑ i, min (p i) r`. -/
theorem isBigraphic_iff_forall_Icc_sum_le_sum_min {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (hq : Antitone q) :
    IsBigraphic p q ↔
      (∑ i, p i = ∑ j, q j) ∧
        ∀ r, 1 ≤ r → r ≤ n → TauCeti.prefixSum r q ≤ ∑ i, min (p i) r := by
  rw [isBigraphic_iff_prefixSum_le_sum_min hq]
  refine and_congr_right fun _ ↦ ⟨fun h r _ hrn ↦ h r hrn, fun h r hrn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · exact h r hrpos hrn

/-- **Gale--Ryser Theorem for bigraphic degree sequences (arbitrary subset-sum form)**:
for arbitrary unsorted `(p, q)`, `(p, q)` is bigraphic if and only if `∑ i, p i = ∑ j, q j` and
for every subset `J : Finset (Fin n)`, `∑ j ∈ J, q j ≤ ∑ i, min (p i) J.card`. -/
theorem isBigraphic_iff_forall_subset_sum_le_sum_min {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      (∑ i, p i = ∑ j, q j) ∧
        ∀ J : Finset (Fin n), ∑ j ∈ J, q j ≤ ∑ i, min (p i) J.card := by
  constructor
  · intro h
    exact ⟨h.sum_eq, fun J ↦ h.sum_le_sum_min_right J⟩
  · rintro ⟨hsum, hJ⟩
    rw [← isBigraphic_comp_perm_right_iff p q (Tuple.sortDesc q)]
    change IsBigraphic p (Tuple.descendingSort q)
    rw [isBigraphic_iff_prefixSum_le_sum_min (Tuple.antitone_descendingSort q)]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [Tuple.sum_descendingSort, hsum]
    · let emb : Fin r ↪ Fin n := (Fin.castLEEmb hr).trans (Tuple.sortDesc q).toEmbedding
      let J : Finset (Fin n) := univ.map emb
      have hcard : J.card = r := by simp [J]
      have hsumJ : ∑ j ∈ J, q j = TauCeti.prefixSum r (Tuple.descendingSort q) := by
        rw [TauCeti.prefixSum_eq_sum_castLE hr, sum_map]
        refine sum_congr rfl fun k _ ↦ ?_
        simp [emb, Tuple.descendingSort_apply]
      simpa only [hsumJ, hcard] using hJ J

end GaleRyserCharacterizations

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

example :
    ∃ (p q : Fin 2 → ℕ), p ≠ q ∧ (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧ IsBigraphic p q := by
  let p : Fin 2 → ℕ := ![2, 1]
  let q : Fin 2 → ℕ := ![1, 2]
  refine ⟨p, q, ?_, fun i ↦ by fin_cases i <;> simp [p], fun j ↦ by fin_cases j <;> simp [q], ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp [p, q] at h0
  · rw [isBigraphic_iff_exists_isZeroOneValued]
    let A : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i.val = 0 ∨ j.val = 1 then 1 else 0
    refine ⟨A, fun i j ↦ ?_, ?_, ?_⟩
    · simp only [A, Matrix.of_apply]
      split_ifs <;> simp
    · ext i
      simp only [A, p, Matrix.rowSum_apply, Matrix.of_apply]
      fin_cases i <;> decide
    · ext j
      simp only [A, q, Matrix.colSum_apply, Matrix.of_apply]
      fin_cases j <;> decide

example :
    ∃ (p q : Fin 3 → ℕ),
      Antitone p ∧ Antitone q ∧ p ≠ q ∧ (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧ IsBigraphic p q := by
  let p : Fin 3 → ℕ := ![3, 2, 1]
  let q : Fin 3 → ℕ := ![2, 2, 2]
  have hp : Antitone p := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hq : Antitone q := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [q]
  refine ⟨p, q, hp, hq, ?_, fun i ↦ by fin_cases i <;> simp [p],
    fun j ↦ by fin_cases j <;> simp [q], ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp [p, q] at h0
  · rw [isBigraphic_iff_prefixSum_le_sum_min hq]
    refine ⟨by simp [p, q, Fin.sum_univ_three], fun r hr ↦ ?_⟩
    interval_cases r <;>
      simp [p, q, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]

example :
    let p : Fin 3 → ℕ := ![3, 1, 1]
    let q : Fin 3 → ℕ := ![3, 2, 0]
    Antitone p ∧ Antitone q ∧ (∀ i, p i ≤ 3) ∧ (∀ j, q j ≤ 3) ∧
      (∑ i, p i = ∑ j, q j) ∧ ¬ IsBigraphic p q := by
  dsimp only
  have hp : Antitone (![3, 1, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hq : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hp, hq, fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    by simp [Fin.sum_univ_three], ?_⟩
  rw [isBigraphic_iff_prefixSum_le_sum_min hq]
  intro h
  have h2 := h.2 2 (by omega)
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three] at h2

end Witnesses

end PaperLib.SimpleGraph
