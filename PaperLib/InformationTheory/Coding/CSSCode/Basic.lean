/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.SymmDiff
public import PaperLib.InformationTheory.Coding.TannerGraph
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Calderbank–Shor–Steane (CSS) Quantum Error-Correcting Codes: Foundations

This module formalizes the combinatorial and linear-algebraic foundations of
Calderbank–Shor–Steane (CSS) quantum error-correcting codes over binary check matrices:

1. **Matrix Tanner graphs (`Matrix.tannerGraph`)**: delegates to the canonical bipartite simple
   graph `InformationTheory.tannerGraph` on `ι ⊕ ρ` from
   `PaperLib.InformationTheory.Coding.TannerGraph`, with full adjacency, bipartition,
   neighbor-finset, and degree APIs.
2. **Binary coordinate supports and ordered-monoid even-cardinality sums**:
   `QuantumCoding.CSSCode.support`, `QuantumCoding.CSSCode.ofSupport`, symmetric-difference
   additivity, Hamming-weight correspondence, and
   `QuantumCoding.even_card_sum_nonneg_of_pairwise_add_nonneg` for ordered commutative additive
   monoids.
3. **CSS codes, commutativity, supports, weights, and degrees**:
   `QuantumCoding.CSSCode` (data structure with `hX` and `hZ`), `QuantumCoding.CSSCode.Commutes`,
   check supports (`xSupport`, `zSupport`), qubit check-incidence sets (`xChecksOf`,
   `zChecksOf`), check weights (`xCheckWeight`, `zCheckWeight`), and qubit check degrees
   (`xCheckDegree`, `zCheckDegree`).
4. **Stabilizer/normalizer codes, syndromes, and logical dimension**:
   `xStabilizerCode`, `zStabilizerCode`, `zNormalizerCode`, `xNormalizerCode`, `zSyndrome`,
   `xSyndrome`, `logicalDim`, inclusion under `Commutes`, even-intersection parity laws, rank
   bound `C.hX.rank + C.hZ.rank ≤ Fintype.card Q`, and quotient-dimension identification.
5. **CSS distances in `ℕ∞` and `ℕ`**:
   `zDistENat`, `xDistENat`, `distENat`, `zDist`, `xDist`, `dist`, with `k = 0` (`⊤` distance)
   explicitly guarded, characterization of non-triviality (`zDistENat = ⊤`), lower-bound
   characterizations, positivity when `0 < C.logicalDim`, and degenerate low-weight error
   equivalence.
6. **CSS Tanner graphs**:
   `xTannerGraph`, `zTannerGraph`, and the combined CSS Tanner graph `CSSCode.tannerGraph` on
   `(C_Z ⊕ Q) ⊕ C_X`.

The Hilbert-space realization on `QubitSpace n` and the Steane `[[7, 1, 3]]` witnesses live in
`PaperLib.InformationTheory.Coding.CSSCode.Codespace`.

## Main declarations

* `Matrix.tannerGraph`, `Matrix.tannerGraph_def`, `Matrix.tannerGraph_adj_inl_inr`,
  `Matrix.tannerGraph_adj_inr_inl`, `Matrix.tannerGraph_adj_inl_inl`,
  `Matrix.tannerGraph_adj_inr_inr`, `Matrix.tannerGraph_isBipartiteWith`,
  `Matrix.tannerGraph_neighborFinset_inl`, `Matrix.tannerGraph_neighborFinset_inr`,
  `Matrix.tannerGraph_degree_inl`, `Matrix.tannerGraph_degree_inr`.
* `QuantumCoding.CSSCode.support`, `QuantumCoding.CSSCode.ofSupport`,
  `QuantumCoding.CSSCode.mem_support_iff`, `QuantumCoding.CSSCode.support_ofSupport`,
  `QuantumCoding.CSSCode.ofSupport_support`, `QuantumCoding.CSSCode.support_zero`,
  `QuantumCoding.CSSCode.support_add_eq_symmDiff`,
  `QuantumCoding.CSSCode.card_support_eq_hammingNorm`, `QuantumCoding.CSSCode.card_support_add_le`,
  `QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter`,
  `QuantumCoding.even_card_sum_nonneg_of_pairwise_add_nonneg`.
* `QuantumCoding.CSSCode`, `QuantumCoding.CSSCode.Commutes`, `QuantumCoding.CSSCode.commutes_def`,
  `QuantumCoding.CSSCode.commutes_iff`, `QuantumCoding.CSSCode.xSupport`,
  `QuantumCoding.CSSCode.zSupport`, `QuantumCoding.CSSCode.xChecksOf`,
  `QuantumCoding.CSSCode.zChecksOf`, `QuantumCoding.CSSCode.xCheckWeight`,
  `QuantumCoding.CSSCode.zCheckWeight`, `QuantumCoding.CSSCode.xCheckDegree`,
  `QuantumCoding.CSSCode.zCheckDegree`.
* `QuantumCoding.CSSCode.xStabilizerCode`, `QuantumCoding.CSSCode.zStabilizerCode`,
  `QuantumCoding.CSSCode.zNormalizerCode`, `QuantumCoding.CSSCode.xNormalizerCode`,
  `QuantumCoding.CSSCode.zSyndrome`, `QuantumCoding.CSSCode.xSyndrome`,
  `QuantumCoding.CSSCode.logicalDim`,
  `QuantumCoding.CSSCode.Commutes.zStabilizerCode_le_zNormalizerCode`,
  `QuantumCoding.CSSCode.Commutes.xStabilizerCode_le_xNormalizerCode`,
  `QuantumCoding.CSSCode.Commutes.even_card_xSupport_inter_zSupport`,
  `QuantumCoding.CSSCode.even_card_xSupport_inter_support_of_mem_zNormalizerCode`,
  `QuantumCoding.CSSCode.Commutes.even_card_xSupport_inter_support_of_mem_zStabilizerCode`,
  `QuantumCoding.CSSCode.Commutes.rank_hX_add_rank_hZ_le_card`,
  `QuantumCoding.CSSCode.Commutes.logicalDim_eq_finrank_quotient`.
* `QuantumCoding.CSSCode.zDistENat`, `QuantumCoding.CSSCode.xDistENat`,
  `QuantumCoding.CSSCode.distENat`, `QuantumCoding.CSSCode.zDist`, `QuantumCoding.CSSCode.xDist`,
  `QuantumCoding.CSSCode.dist`,
  `QuantumCoding.CSSCode.Commutes.zNormalizer_sdiff_zStabilizer_nonempty_iff_logicalDim_pos`,
  `QuantumCoding.CSSCode.zDistENat_eq_top_iff`, `QuantumCoding.CSSCode.zDistENat_eq_coe_zDist`,
  `QuantumCoding.CSSCode.zDist_pos_of_logicalDim_pos`, `QuantumCoding.CSSCode.le_zDistENat_iff`,
  `QuantumCoding.CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode`.
* `QuantumCoding.CSSCode.xTannerGraph`, `QuantumCoding.CSSCode.zTannerGraph`,
  `QuantumCoding.CSSCode.tannerGraph`, `QuantumCoding.CSSCode.tannerGraph_isBipartiteWith`.

## References

* Shouzhen Gu, Mehdi Soleimanifar, *Power and Limitations of Linear Programming Decoder for
  Quantum LDPC Codes*, arXiv:2508.04769 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix TauCeti

/-! ### 1. Matrix Tanner Graphs -/

namespace Matrix

section TannerGraph

variable {ι ρ R : Type*} [Zero R]

/-- The bipartite Tanner graph of a check matrix `H : Matrix ρ ι R` on `ι ⊕ ρ`, with variable
nodes `Sum.inl i` and check nodes `Sum.inr j` adjacent when `H j i ≠ 0`. -/
abbrev tannerGraph (H : Matrix ρ ι R) : SimpleGraph (ι ⊕ ρ) :=
  InformationTheory.tannerGraph H

/-- Definitional expansion of `Matrix.tannerGraph`. -/
theorem tannerGraph_def (H : Matrix ρ ι R) :
    H.tannerGraph =
      { Adj := fun
          | .inl i, .inr j => H j i ≠ 0
          | .inr j, .inl i => H j i ≠ 0
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
        loopless := ⟨by rintro (i | j) <;> exact id⟩ } := by
  ext (i | j) (i' | j') <;> rfl

/-- Adjacency between a variable node `inl i` and a check node `inr j` in `H.tannerGraph`. -/
@[grind =]
theorem tannerGraph_adj_inl_inr (H : Matrix ρ ι R) (i : ι) (j : ρ) :
    H.tannerGraph.Adj (.inl i) (.inr j) ↔ H j i ≠ 0 :=
  InformationTheory.tannerGraph_adj_inl_inr H i j

/-- Adjacency between a check node `inr j` and a variable node `inl i` in `H.tannerGraph`. -/
@[grind =]
theorem tannerGraph_adj_inr_inl (H : Matrix ρ ι R) (j : ρ) (i : ι) :
    H.tannerGraph.Adj (.inr j) (.inl i) ↔ H j i ≠ 0 :=
  InformationTheory.tannerGraph_adj_inr_inl H j i

/-- Variable nodes in `H.tannerGraph` are never adjacent to one another. -/
@[grind =]
theorem tannerGraph_adj_inl_inl (H : Matrix ρ ι R) (i₁ i₂ : ι) :
    H.tannerGraph.Adj (.inl i₁) (.inl i₂) ↔ False :=
  iff_false_intro (InformationTheory.not_tannerGraph_adj_inl_inl H i₁ i₂)

/-- Check nodes in `H.tannerGraph` are never adjacent to one another. -/
@[grind =]
theorem tannerGraph_adj_inr_inr (H : Matrix ρ ι R) (j₁ j₂ : ρ) :
    H.tannerGraph.Adj (.inr j₁) (.inr j₂) ↔ False :=
  iff_false_intro (InformationTheory.not_tannerGraph_adj_inr_inr H j₁ j₂)

/-- `H.tannerGraph` is bipartite with parts `Set.range Sum.inl` (variables) and
`Set.range Sum.inr` (checks). -/
theorem tannerGraph_isBipartiteWith (H : Matrix ρ ι R) :
    H.tannerGraph.IsBipartiteWith (Set.range (Sum.inl : ι → ι ⊕ ρ))
      (Set.range (Sum.inr : ρ → ι ⊕ ρ)) :=
  InformationTheory.tannerGraph_isBipartiteWith H

/-- `H.tannerGraph` is bipartite. -/
theorem tannerGraph_isBipartite (H : Matrix ρ ι R) : H.tannerGraph.IsBipartite :=
  InformationTheory.tannerGraph_isBipartite H

/-- The neighbor finset of a variable node `inl i` in `H.tannerGraph` consists of the checks `j`
with `H j i ≠ 0`, embedded via `Sum.inr`. -/
theorem tannerGraph_neighborFinset_inl [Fintype ρ] [DecidableEq R] (H : Matrix ρ ι R) (i : ι)
    [Fintype (H.tannerGraph.neighborSet (.inl i))] :
    H.tannerGraph.neighborFinset (.inl i) =
      (Finset.univ.filter fun j : ρ ↦ H j i ≠ 0).map Function.Embedding.inr := by
  rw [InformationTheory.tannerGraph_neighborFinset_inl]
  congr 1
  ext j
  simp [InformationTheory.mem_cnNeighbors_iff]

/-- The neighbor finset of a check node `inr j` in `H.tannerGraph` consists of the variables `i`
with `H j i ≠ 0`, embedded via `Sum.inl`. -/
theorem tannerGraph_neighborFinset_inr [Fintype ι] [DecidableEq R] (H : Matrix ρ ι R) (j : ρ)
    [Fintype (H.tannerGraph.neighborSet (.inr j))] :
    H.tannerGraph.neighborFinset (.inr j) =
      (Finset.univ.filter fun i : ι ↦ H j i ≠ 0).map Function.Embedding.inl := by
  rw [InformationTheory.tannerGraph_neighborFinset_inr]
  rfl

/-- The degree of a variable node `inl i` in `H.tannerGraph` equals `hammingNorm (H.col i)`. -/
theorem tannerGraph_degree_inl [Fintype ρ] [DecidableEq R] (H : Matrix ρ ι R) (i : ι)
    [Fintype (H.tannerGraph.neighborSet (.inl i))] :
    H.tannerGraph.degree (.inl i) = hammingNorm (H.col i) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tannerGraph_neighborFinset_inl,
    Finset.card_map, hammingNorm]
  rfl

/-- The degree of a check node `inr j` in `H.tannerGraph` equals `hammingNorm (H.row j)`. -/
theorem tannerGraph_degree_inr [Fintype ι] [DecidableEq R] (H : Matrix ρ ι R) (j : ρ)
    [Fintype (H.tannerGraph.neighborSet (.inr j))] :
    H.tannerGraph.degree (.inr j) = hammingNorm (H.row j) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tannerGraph_neighborFinset_inr,
    Finset.card_map, hammingNorm]
  rfl

end TannerGraph

end Matrix

/-! ### 2. Binary Support Bridge and Ordered-Monoid Even-Cardinality Sums -/

namespace QuantumCoding

section EvenCardSum

/-- If a finset `S` of even cardinality satisfies `0 ≤ f a + f b` for all distinct `a, b ∈ S` in
an ordered commutative additive monoid `K`, then `0 ≤ ∑ a ∈ S, f a`. -/
theorem even_card_sum_nonneg_of_pairwise_add_nonneg {α K : Type*}
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {S : Finset α} (hS : Even S.card) (f : α → K)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ f a + f b) :
    0 ≤ ∑ a ∈ S, f a := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset α, T.card = n → Even T.card →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 ≤ f a + f b) → 0 ≤ ∑ a ∈ T, f a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hTeven hTpair
      rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · have hne1 : T.card ≠ 1 := by
          intro h1
          rw [h1] at hTeven
          exact Nat.not_even_one hTeven
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, ha⟩
        have hlt : 1 < T.card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
        let T' := (T.erase x).erase y
        have hy_er : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        have hcard_er : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hx
        have hcard' : T'.card = T.card - 2 := by
          rw [Finset.card_erase_of_mem hy_er, hcard_er]
          omega
        have hlt_n : T'.card < n := by omega
        have hEven' : Even T'.card := by
          rw [hcard']
          obtain ⟨k, hk⟩ := hTeven
          refine ⟨k - 1, ?_⟩
          omega
        have hpair' : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → 0 ≤ f u + f v := by
          intro u hu v hv huv
          exact hTpair u (Finset.erase_subset _ _ (Finset.erase_subset _ _ hu))
            v (Finset.erase_subset _ _ (Finset.erase_subset _ _ hv)) huv
        have hsum' : 0 ≤ ∑ u ∈ T', f u := ih T'.card hlt_n T' rfl hEven' hpair'
        have hsum_eq : ∑ u ∈ T, f u = f x + f y + ∑ u ∈ T', f u := by
          rw [← Finset.add_sum_erase T f hx, ← Finset.add_sum_erase (T.erase x) f hy_er,
            add_assoc]
        rw [hsum_eq]
        exact add_nonneg (hTpair x hx y hy hxy) hsum'
  exact aux S.card S rfl hS hpair

end EvenCardSum

namespace CSSCode

section BinarySupport

variable {Q : Type*}

/-- Coordinate support `Finset` of a binary vector `v : Q → ZMod 2`. -/
@[expose]
def support [Fintype Q] (v : Q → ZMod 2) : Finset Q :=
  Finset.univ.filter fun i ↦ v i ≠ 0

/-- Definitional expansion of `QuantumCoding.CSSCode.support`. -/
theorem support_def [Fintype Q] (v : Q → ZMod 2) :
    support v = Finset.univ.filter fun i ↦ v i ≠ 0 :=
  rfl

/-- Characteristic binary vector of a finset `S : Finset Q`. -/
@[expose]
def ofSupport [DecidableEq Q] (S : Finset Q) : Q → ZMod 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.ofSupport`. -/
theorem ofSupport_def [DecidableEq Q] (S : Finset Q) :
    ofSupport S = fun i ↦ if i ∈ S then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `QuantumCoding.CSSCode.ofSupport`. -/
@[simp, grind =]
theorem ofSupport_apply [DecidableEq Q] (S : Finset Q) (i : Q) :
    ofSupport S i = if i ∈ S then 1 else 0 :=
  rfl

/-- Membership in `support v` means having a nonzero entry at that coordinate. -/
@[simp, grind =]
theorem mem_support_iff [Fintype Q] {v : Q → ZMod 2} {i : Q} :
    i ∈ support v ↔ v i ≠ 0 := by
  simp [support_def]

/-- In `ZMod 2`, membership in `support v` is equivalent to `v i = 1`. -/
theorem mem_support_iff_eq_one [Fintype Q] {v : Q → ZMod 2} {i : Q} :
    i ∈ support v ↔ v i = 1 := by
  rw [mem_support_iff]
  have h : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  exact h (v i)

/-- Taking the support of `ofSupport S` recovers `S`. -/
@[simp, grind =]
theorem support_ofSupport [Fintype Q] [DecidableEq Q] (S : Finset Q) :
    support (ofSupport S) = S := by
  ext i
  simp

/-- Taking `ofSupport` of `support v` recovers `v`. -/
@[simp, grind =]
theorem ofSupport_support [Fintype Q] [DecidableEq Q] (v : Q → ZMod 2) :
    ofSupport (support v) = v := by
  ext i
  simp only [ofSupport_apply, mem_support_iff]
  have h : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
  exact h (v i)

/-- The support of the zero binary vector is empty. -/
@[simp, grind =]
theorem support_zero [Fintype Q] : support (0 : Q → ZMod 2) = ∅ := by
  ext i
  simp

/-- The support of a binary sum is the symmetric difference of the supports. -/
@[simp, grind =]
theorem support_add_eq_symmDiff [Fintype Q] [DecidableEq Q] (u v : Q → ZMod 2) :
    support (u + v) = symmDiff (support u) (support v) := by
  ext i
  simp only [mem_support_iff, Pi.add_apply, Finset.mem_symmDiff]
  have h : ∀ a b : ZMod 2, a + b ≠ 0 ↔ a ≠ 0 ∧ ¬ b ≠ 0 ∨ b ≠ 0 ∧ ¬ a ≠ 0 := by decide
  exact h (u i) (v i)

/-- The cardinality of `support v` equals `hammingNorm v`. -/
@[simp, grind =]
theorem card_support_eq_hammingNorm [Fintype Q] (v : Q → ZMod 2) :
    (support v).card = hammingNorm v :=
  rfl

/-- Subadditivity of binary support cardinality under addition. -/
theorem card_support_add_le [Fintype Q] (u v : Q → ZMod 2) :
    (support (u + v)).card ≤ (support u).card + (support v).card := by
  classical
  rw [support_add_eq_symmDiff]
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

/-- Binary support cardinality and dot product parity bridge. -/
theorem dotProduct_eq_zero_iff_even_card_inter [Fintype Q] [DecidableEq Q] (u v : Q → ZMod 2) :
    u ⬝ᵥ v = 0 ↔ Even (support u ∩ support v).card := by
  have hdot : u ⬝ᵥ v = ((support u ∩ support v).card : ZMod 2) := by
    rw [dotProduct, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Finset.sum_subset (Finset.subset_univ (support u ∩ support v))]
    · refine Finset.sum_congr rfl fun i h ↦ ?_
      rw [Finset.mem_inter, mem_support_iff, mem_support_iff] at h
      obtain ⟨hu, hv⟩ := h
      generalize u i = a at hu ⊢
      generalize v i = b at hv ⊢
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hu | exact absurd rfl hv | decide
    · intro i _ hi
      simp only [Finset.mem_inter, mem_support_iff] at hi
      push Not at hi
      by_cases hu : u i = 0
      · simp [hu]
      · simp [hi hu]
  rw [hdot, ZMod.natCast_eq_zero_iff_even]

end BinarySupport

end CSSCode

end QuantumCoding

/-! ### 3. CSS Codes, Commutativity, Supports, Weights, and Degrees -/

namespace QuantumCoding

/-- A Calderbank–Shor–Steane (CSS) code on qubit index set `Q`, `X`-check index set `C_X`, and
`Z`-check index set `C_Z`, presented by binary parity-check matrices `hX` and `hZ`. -/
@[ext]
structure CSSCode (Q C_X C_Z : Type*) where
  /-- Parity-check matrix whose rows specify the `X`-type stabilizer generators. -/
  hX : Matrix C_X Q (ZMod 2)
  /-- Parity-check matrix whose rows specify the `Z`-type stabilizer generators. -/
  hZ : Matrix C_Z Q (ZMod 2)

namespace CSSCode

section BasicPredicates

variable {Q C_X C_Z : Type*}

/-- A CSS code satisfies the commutativity condition when `C.hX * C.hZᵀ = 0`, equivalently every
`X`-check row and `Z`-check row overlap in an even number of qubits. -/
@[expose]
def Commutes [Fintype Q] (C : CSSCode Q C_X C_Z) : Prop :=
  C.hX * C.hZᵀ = 0

/-- Definitional expansion of `QuantumCoding.CSSCode.Commutes`. -/
theorem commutes_def [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.Commutes ↔ C.hX * C.hZᵀ = 0 :=
  Iff.rfl

/-- Matrix-product characterization of `QuantumCoding.CSSCode.Commutes`. -/
@[simp, grind =]
theorem commutes_iff [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.Commutes ↔ C.hX * C.hZᵀ = 0 :=
  Iff.rfl

/-- Rowwise dot-product characterization of `QuantumCoding.CSSCode.Commutes`. -/
theorem commutes_iff_dotProduct [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.Commutes ↔ ∀ j k, C.hX.row j ⬝ᵥ C.hZ.row k = 0 := by
  rw [commutes_def]
  constructor
  · intro h j k
    have hjk := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, dotProduct] using hjk
  · intro h
    ext j k
    simpa [Matrix.mul_apply, dotProduct] using h j k

/-- Symmetric matrix-product form `C.hZ * C.hXᵀ = 0` of `QuantumCoding.CSSCode.Commutes`. -/
theorem commutes_iff_hZ_mul_hX_transpose [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.Commutes ↔ C.hZ * C.hXᵀ = 0 := by
  rw [commutes_def, ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- If `C.Commutes`, then every `X`-check row is orthogonal to every `Z`-check row. -/
theorem Commutes.dotProduct_row_eq_zero [Fintype Q] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) (j : C_X) (k : C_Z) :
    C.hX.row j ⬝ᵥ C.hZ.row k = 0 :=
  (C.commutes_iff_dotProduct.mp hC) j k

/-- If `C.Commutes`, then `C.hZ * C.hXᵀ = 0`. -/
theorem Commutes.hZ_mul_hX_transpose [Fintype Q] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) : C.hZ * C.hXᵀ = 0 :=
  C.commutes_iff_hZ_mul_hX_transpose.mp hC

/-- Qubit support of the `j`-th `X`-check generator. -/
@[expose]
def xSupport [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) : Finset Q :=
  support (C.hX.row j)

/-- Definitional expansion of `QuantumCoding.CSSCode.xSupport`. -/
theorem xSupport_def [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) :
    C.xSupport j = support (C.hX.row j) :=
  rfl

/-- Qubit support of the `k`-th `Z`-check generator. -/
@[expose]
def zSupport [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) : Finset Q :=
  support (C.hZ.row k)

/-- Definitional expansion of `QuantumCoding.CSSCode.zSupport`. -/
theorem zSupport_def [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) :
    C.zSupport k = support (C.hZ.row k) :=
  rfl

/-- `X`-checks incident to qubit `i`. -/
@[expose]
def xChecksOf [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) : Finset C_X :=
  support (C.hX.col i)

/-- Definitional expansion of `QuantumCoding.CSSCode.xChecksOf`. -/
theorem xChecksOf_def [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.xChecksOf i = support (C.hX.col i) :=
  rfl

/-- `Z`-checks incident to qubit `i`. -/
@[expose]
def zChecksOf [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) : Finset C_Z :=
  support (C.hZ.col i)

/-- Definitional expansion of `QuantumCoding.CSSCode.zChecksOf`. -/
theorem zChecksOf_def [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.zChecksOf i = support (C.hZ.col i) :=
  rfl

/-- Weight of the `j`-th `X`-check generator. -/
@[expose]
def xCheckWeight [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) : ℕ :=
  (C.xSupport j).card

/-- Definitional expansion of `QuantumCoding.CSSCode.xCheckWeight`. -/
theorem xCheckWeight_def [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) :
    C.xCheckWeight j = (C.xSupport j).card :=
  rfl

/-- Weight of the `k`-th `Z`-check generator. -/
@[expose]
def zCheckWeight [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) : ℕ :=
  (C.zSupport k).card

/-- Definitional expansion of `QuantumCoding.CSSCode.zCheckWeight`. -/
theorem zCheckWeight_def [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) :
    C.zCheckWeight k = (C.zSupport k).card :=
  rfl

/-- `X`-check degree of qubit `i`. -/
@[expose]
def xCheckDegree [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) : ℕ :=
  (C.xChecksOf i).card

/-- Definitional expansion of `QuantumCoding.CSSCode.xCheckDegree`. -/
theorem xCheckDegree_def [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.xCheckDegree i = (C.xChecksOf i).card :=
  rfl

/-- `Z`-check degree of qubit `i`. -/
@[expose]
def zCheckDegree [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) : ℕ :=
  (C.zChecksOf i).card

/-- Definitional expansion of `QuantumCoding.CSSCode.zCheckDegree`. -/
theorem zCheckDegree_def [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.zCheckDegree i = (C.zChecksOf i).card :=
  rfl

/-- Membership in `C.xSupport j`. -/
@[simp, grind =]
theorem mem_xSupport_iff [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) (i : Q) :
    i ∈ C.xSupport j ↔ C.hX j i ≠ 0 := by
  simp [xSupport_def]

/-- Membership in `C.zSupport k`. -/
@[simp, grind =]
theorem mem_zSupport_iff [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) (i : Q) :
    i ∈ C.zSupport k ↔ C.hZ k i ≠ 0 := by
  simp [zSupport_def]

/-- Membership in `C.xChecksOf i`. -/
@[simp, grind =]
theorem mem_xChecksOf_iff [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) (j : C_X) :
    j ∈ C.xChecksOf i ↔ C.hX j i ≠ 0 := by
  simp [xChecksOf_def]

/-- Membership in `C.zChecksOf i`. -/
@[simp, grind =]
theorem mem_zChecksOf_iff [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) (k : C_Z) :
    k ∈ C.zChecksOf i ↔ C.hZ k i ≠ 0 := by
  simp [zChecksOf_def]

/-- Incidence symmetry between `xChecksOf` and `xSupport`. -/
theorem mem_xChecksOf_iff_mem_xSupport [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z)
    (i : Q) (j : C_X) :
    j ∈ C.xChecksOf i ↔ i ∈ C.xSupport j := by
  simp

/-- Incidence symmetry between `zChecksOf` and `zSupport`. -/
theorem mem_zChecksOf_iff_mem_zSupport [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z)
    (i : Q) (k : C_Z) :
    k ∈ C.zChecksOf i ↔ i ∈ C.zSupport k := by
  simp

/-- The weight of `X`-check `j` equals the Hamming weight of row `j` of `C.hX`. -/
theorem xCheckWeight_eq_hammingNorm [Fintype Q] (C : CSSCode Q C_X C_Z) (j : C_X) :
    C.xCheckWeight j = hammingNorm (C.hX.row j) := by
  rw [xCheckWeight_def, xSupport_def, card_support_eq_hammingNorm]

/-- The weight of `Z`-check `k` equals the Hamming weight of row `k` of `C.hZ`. -/
theorem zCheckWeight_eq_hammingNorm [Fintype Q] (C : CSSCode Q C_X C_Z) (k : C_Z) :
    C.zCheckWeight k = hammingNorm (C.hZ.row k) := by
  rw [zCheckWeight_def, zSupport_def, card_support_eq_hammingNorm]

/-- The `X`-check degree of qubit `i` equals the Hamming weight of column `i` of `C.hX`. -/
theorem xCheckDegree_eq_hammingNorm [Fintype C_X] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.xCheckDegree i = hammingNorm (C.hX.col i) := by
  rw [xCheckDegree_def, xChecksOf_def, card_support_eq_hammingNorm]

/-- The `Z`-check degree of qubit `i` equals the Hamming weight of column `i` of `C.hZ`. -/
theorem zCheckDegree_eq_hammingNorm [Fintype C_Z] (C : CSSCode Q C_X C_Z) (i : Q) :
    C.zCheckDegree i = hammingNorm (C.hZ.col i) := by
  rw [zCheckDegree_def, zChecksOf_def, card_support_eq_hammingNorm]

/-- Double counting of `X`-check weights and `X`-check degrees. -/
theorem sum_xCheckWeight_eq_sum_xCheckDegree [Fintype Q] [Fintype C_X]
    (C : CSSCode Q C_X C_Z) :
    ∑ j : C_X, C.xCheckWeight j = ∑ i : Q, C.xCheckDegree i := by
  simp only [xCheckWeight_def, xCheckDegree_def, xSupport_def, xChecksOf_def, support_def,
    Finset.card_filter]
  rw [Finset.sum_comm]
  rfl

/-- Double counting of `Z`-check weights and `Z`-check degrees. -/
theorem sum_zCheckWeight_eq_sum_zCheckDegree [Fintype Q] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) :
    ∑ k : C_Z, C.zCheckWeight k = ∑ i : Q, C.zCheckDegree i := by
  simp only [zCheckWeight_def, zCheckDegree_def, zSupport_def, zChecksOf_def, support_def,
    Finset.card_filter]
  rw [Finset.sum_comm]
  rfl

end BasicPredicates

/-! ### 4. Stabilizer/Normalizer Codes, Syndromes, and Logical Dimension -/

section CodesAndLinearAlgebra

variable {Q C_X C_Z : Type*}

/-- Classical binary linear code generated by the rows of `C.hX`. -/
@[expose]
noncomputable def xStabilizerCode [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    LinearCode (ZMod 2) Q :=
  C.hX.generatedBy

/-- Definitional expansion of `QuantumCoding.CSSCode.xStabilizerCode`. -/
theorem xStabilizerCode_def [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    C.xStabilizerCode = C.hX.generatedBy :=
  rfl

/-- Classical binary linear code generated by the rows of `C.hZ`. -/
@[expose]
noncomputable def zStabilizerCode [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    LinearCode (ZMod 2) Q :=
  C.hZ.generatedBy

/-- Definitional expansion of `QuantumCoding.CSSCode.zStabilizerCode`. -/
theorem zStabilizerCode_def [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.zStabilizerCode = C.hZ.generatedBy :=
  rfl

/-- Classical binary linear code checked by `C.hX` (the `Z`-normalizer words). -/
@[expose]
noncomputable def zNormalizerCode [Fintype Q] (C : CSSCode Q C_X C_Z) :
    LinearCode (ZMod 2) Q :=
  C.hX.checkedBy

/-- Definitional expansion of `QuantumCoding.CSSCode.zNormalizerCode`. -/
theorem zNormalizerCode_def [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.zNormalizerCode = C.hX.checkedBy :=
  rfl

/-- Classical binary linear code checked by `C.hZ` (the `X`-normalizer words). -/
@[expose]
noncomputable def xNormalizerCode [Fintype Q] (C : CSSCode Q C_X C_Z) :
    LinearCode (ZMod 2) Q :=
  C.hZ.checkedBy

/-- Definitional expansion of `QuantumCoding.CSSCode.xNormalizerCode`. -/
theorem xNormalizerCode_def [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.xNormalizerCode = C.hZ.checkedBy :=
  rfl

/-- Syndrome of a `Z`-type error `e` against the `X`-checks `C.hX`. -/
@[expose]
def zSyndrome [Fintype Q] (C : CSSCode Q C_X C_Z) (e : Q → ZMod 2) : C_X → ZMod 2 :=
  C.hX *ᵥ e

/-- Definitional expansion of `QuantumCoding.CSSCode.zSyndrome`. -/
theorem zSyndrome_def [Fintype Q] (C : CSSCode Q C_X C_Z) (e : Q → ZMod 2) :
    C.zSyndrome e = C.hX *ᵥ e :=
  rfl

/-- Syndrome of an `X`-type error `e` against the `Z`-checks `C.hZ`. -/
@[expose]
def xSyndrome [Fintype Q] (C : CSSCode Q C_X C_Z) (e : Q → ZMod 2) : C_Z → ZMod 2 :=
  C.hZ *ᵥ e

/-- Definitional expansion of `QuantumCoding.CSSCode.xSyndrome`. -/
theorem xSyndrome_def [Fintype Q] (C : CSSCode Q C_X C_Z) (e : Q → ZMod 2) :
    C.xSyndrome e = C.hZ *ᵥ e :=
  rfl

/-- Membership characterization for `xStabilizerCode`. -/
@[grind =]
theorem mem_xStabilizerCode_iff [Fintype C_X] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.xStabilizerCode ↔ ∃ a : C_X → ZMod 2, a ᵥ* C.hX = v := by
  rw [xStabilizerCode_def, Matrix.mem_generatedBy_iff]

/-- Membership characterization for `zStabilizerCode`. -/
@[grind =]
theorem mem_zStabilizerCode_iff [Fintype C_Z] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.zStabilizerCode ↔ ∃ a : C_Z → ZMod 2, a ᵥ* C.hZ = v := by
  rw [zStabilizerCode_def, Matrix.mem_generatedBy_iff]

/-- Membership characterization for `zNormalizerCode`. -/
@[simp, grind =]
theorem mem_zNormalizerCode_iff [Fintype Q] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.zNormalizerCode ↔ C.hX *ᵥ v = 0 := by
  rw [zNormalizerCode_def, Matrix.mem_checkedBy_iff]

/-- Membership characterization for `xNormalizerCode`. -/
@[simp, grind =]
theorem mem_xNormalizerCode_iff [Fintype Q] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.xNormalizerCode ↔ C.hZ *ᵥ v = 0 := by
  rw [xNormalizerCode_def, Matrix.mem_checkedBy_iff]

/-- Membership in `zNormalizerCode` is vanishing of `zSyndrome`. -/
theorem mem_zNormalizerCode_iff_zSyndrome [Fintype Q] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.zNormalizerCode ↔ C.zSyndrome v = 0 := by
  rw [mem_zNormalizerCode_iff, zSyndrome_def]

/-- Membership in `xNormalizerCode` is vanishing of `xSyndrome`. -/
theorem mem_xNormalizerCode_iff_xSyndrome [Fintype Q] (C : CSSCode Q C_X C_Z) (v : Q → ZMod 2) :
    v ∈ C.xNormalizerCode ↔ C.xSyndrome v = 0 := by
  rw [mem_xNormalizerCode_iff, xSyndrome_def]

/-- Linearity of `zSyndrome` under addition. -/
@[simp]
theorem zSyndrome_add [Fintype Q] (C : CSSCode Q C_X C_Z) (u v : Q → ZMod 2) :
    C.zSyndrome (u + v) = C.zSyndrome u + C.zSyndrome v := by
  simp [zSyndrome_def, Matrix.mulVec_add]

/-- Linearity of `xSyndrome` under addition. -/
@[simp]
theorem xSyndrome_add [Fintype Q] (C : CSSCode Q C_X C_Z) (u v : Q → ZMod 2) :
    C.xSyndrome (u + v) = C.xSyndrome u + C.xSyndrome v := by
  simp [xSyndrome_def, Matrix.mulVec_add]

/-- The `zNormalizerCode` is the Euclidean dual of `xStabilizerCode`. -/
theorem zNormalizerCode_eq_euclideanDual_xStabilizerCode [Fintype Q] [Fintype C_X]
    (C : CSSCode Q C_X C_Z) :
    C.zNormalizerCode = Submodule.euclideanDual C.xStabilizerCode := by
  rw [zNormalizerCode_def, xStabilizerCode_def, Matrix.checkedBy_eq_euclideanDual_generatedBy]

/-- The `xNormalizerCode` is the Euclidean dual of `zStabilizerCode`. -/
theorem xNormalizerCode_eq_euclideanDual_zStabilizerCode [Fintype Q] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) :
    C.xNormalizerCode = Submodule.euclideanDual C.zStabilizerCode := by
  rw [xNormalizerCode_def, zStabilizerCode_def, Matrix.checkedBy_eq_euclideanDual_generatedBy]

/-- Under `C.Commutes`, the `Z`-stabilizer code is contained in the `Z`-normalizer code. -/
theorem Commutes.zStabilizerCode_le_zNormalizerCode [Fintype Q] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.zStabilizerCode ≤ C.zNormalizerCode := by
  rw [zStabilizerCode_def, zNormalizerCode_def, Matrix.generatedBy_le_checkedBy_iff]
  exact hC

/-- Under `C.Commutes`, the `X`-stabilizer code is contained in the `X`-normalizer code. -/
theorem Commutes.xStabilizerCode_le_xNormalizerCode [Fintype Q] [Fintype C_X]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.xStabilizerCode ≤ C.xNormalizerCode := by
  rw [xStabilizerCode_def, xNormalizerCode_def, Matrix.generatedBy_le_checkedBy_iff]
  exact hC.hZ_mul_hX_transpose

/-- Under `C.Commutes`, every `X`-check support and `Z`-check support intersect in an even number
of qubits. -/
theorem Commutes.even_card_xSupport_inter_zSupport [Fintype Q] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) (j : C_X) (k : C_Z) :
    Even (C.xSupport j ∩ C.zSupport k).card := by
  rw [xSupport_def, zSupport_def, ← dotProduct_eq_zero_iff_even_card_inter]
  exact hC.dotProduct_row_eq_zero j k

/-- Any `v ∈ C.zNormalizerCode` overlaps every `X`-check support in an even number of qubits. -/
theorem even_card_xSupport_inter_support_of_mem_zNormalizerCode [Fintype Q] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {v : Q → ZMod 2} (hv : v ∈ C.zNormalizerCode) (j : C_X) :
    Even (C.xSupport j ∩ support v).card := by
  rw [xSupport_def, ← dotProduct_eq_zero_iff_even_card_inter]
  rw [mem_zNormalizerCode_iff] at hv
  have hj := congrFun hv j
  simpa [Matrix.mulVec_apply] using hj

/-- Under `C.Commutes`, any `v ∈ C.zStabilizerCode` overlaps every `X`-check support in an even
number of qubits. -/
theorem Commutes.even_card_xSupport_inter_support_of_mem_zStabilizerCode [Fintype Q]
    [DecidableEq Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) {v : Q → ZMod 2}
    (hv : v ∈ C.zStabilizerCode) (j : C_X) :
    Even (C.xSupport j ∩ support v).card :=
  even_card_xSupport_inter_support_of_mem_zNormalizerCode
    (hC.zStabilizerCode_le_zNormalizerCode hv) j

/-- The number of logical qubits encoded by a CSS code:
`k = |Q| - rank(hX) - rank(hZ)`. -/
@[expose]
noncomputable def logicalDim [Fintype Q] (C : CSSCode Q C_X C_Z) : ℕ :=
  Fintype.card Q - C.hX.rank - C.hZ.rank

/-- Definitional expansion of `QuantumCoding.CSSCode.logicalDim`. -/
theorem logicalDim_def [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.logicalDim = Fintype.card Q - C.hX.rank - C.hZ.rank :=
  rfl

/-- Under `C.Commutes`, the sum of the ranks of `C.hX` and `C.hZ` does not exceed the number of
qubits `Fintype.card Q`. -/
theorem Commutes.rank_hX_add_rank_hZ_le_card [Fintype Q] [Finite C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.hX.rank + C.hZ.rank ≤ Fintype.card Q := by
  cases nonempty_fintype C_Z
  have hle : Module.finrank (ZMod 2) C.zStabilizerCode ≤
      Module.finrank (ZMod 2) C.zNormalizerCode :=
    Submodule.finrank_mono hC.zStabilizerCode_le_zNormalizerCode
  rw [zStabilizerCode_def, zNormalizerCode_def, Matrix.finrank_generatedBy,
    Matrix.finrank_checkedBy] at hle
  have hXle : C.hX.rank ≤ Fintype.card Q := Matrix.rank_le_card_width C.hX
  omega

/-- Under `C.Commutes`, `C.logicalDim` equals the dimension of the `Z`-logical quotient space
`C.zNormalizerCode ⧸ C.zStabilizerCode.comap C.zNormalizerCode.subtype`. -/
theorem Commutes.logicalDim_eq_finrank_quotient [Fintype Q] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.logicalDim =
      Module.finrank (ZMod 2)
        (C.zNormalizerCode ⧸ C.zStabilizerCode.comap C.zNormalizerCode.subtype) := by
  let N : Submodule (ZMod 2) C.zNormalizerCode :=
    C.zStabilizerCode.comap C.zNormalizerCode.subtype
  have hsum : Module.finrank (ZMod 2)
      (C.zNormalizerCode ⧸ C.zStabilizerCode.comap C.zNormalizerCode.subtype) +
      Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) C.zNormalizerCode :=
    Submodule.finrank_quotient_add_finrank N
  have hmap : N.map C.zNormalizerCode.subtype = C.zStabilizerCode := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_of_le_right hC.zStabilizerCode_le_zNormalizerCode]
  have hfinN : Module.finrank (ZMod 2) N = C.hZ.rank := by
    rw [(Submodule.equivMapOfInjective C.zNormalizerCode.subtype
      C.zNormalizerCode.injective_subtype N).finrank_eq, hmap, zStabilizerCode_def,
      Matrix.finrank_generatedBy]
  have hfinZ : Module.finrank (ZMod 2) C.zNormalizerCode = Fintype.card Q - C.hX.rank := by
    rw [zNormalizerCode_def, Matrix.finrank_checkedBy]
  have hrank := hC.rank_hX_add_rank_hZ_le_card
  rw [hfinN, hfinZ] at hsum
  rw [logicalDim_def]
  omega

/-- Symmetric quotient dimension formula on the `X`-logical side. -/
theorem Commutes.logicalDim_eq_finrank_xQuotient [Fintype Q] [Fintype C_X]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.logicalDim =
      Module.finrank (ZMod 2)
        (C.xNormalizerCode ⧸ C.xStabilizerCode.comap C.xNormalizerCode.subtype) := by
  let N : Submodule (ZMod 2) C.xNormalizerCode :=
    C.xStabilizerCode.comap C.xNormalizerCode.subtype
  have hsum : Module.finrank (ZMod 2)
      (C.xNormalizerCode ⧸ C.xStabilizerCode.comap C.xNormalizerCode.subtype) +
      Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) C.xNormalizerCode :=
    Submodule.finrank_quotient_add_finrank N
  have hmap : N.map C.xNormalizerCode.subtype = C.xStabilizerCode := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_of_le_right hC.xStabilizerCode_le_xNormalizerCode]
  have hfinN : Module.finrank (ZMod 2) N = C.hX.rank := by
    rw [(Submodule.equivMapOfInjective C.xNormalizerCode.subtype
      C.xNormalizerCode.injective_subtype N).finrank_eq, hmap, xStabilizerCode_def,
      Matrix.finrank_generatedBy]
  have hfinX : Module.finrank (ZMod 2) C.xNormalizerCode = Fintype.card Q - C.hZ.rank := by
    rw [xNormalizerCode_def, Matrix.finrank_checkedBy]
  have hle : Module.finrank (ZMod 2) C.xStabilizerCode ≤
      Module.finrank (ZMod 2) C.xNormalizerCode :=
    Submodule.finrank_mono hC.xStabilizerCode_le_xNormalizerCode
  rw [xStabilizerCode_def, xNormalizerCode_def, Matrix.finrank_generatedBy,
    Matrix.finrank_checkedBy] at hle
  have hZle : C.hZ.rank ≤ Fintype.card Q := Matrix.rank_le_card_width C.hZ
  rw [hfinN, hfinX] at hsum
  rw [logicalDim_def]
  omega

end CodesAndLinearAlgebra

/-! ### 5. Extended-`ℕ∞` and `ℕ` CSS Distances -/

section Distances

variable {Q C_X C_Z : Type*}

/-- Extended-natural-number `Z`-distance of a CSS code: the infimum of Hamming weights of
vectors in `C.zNormalizerCode \ C.zStabilizerCode` (taking value `⊤` when empty, e.g. `k = 0`). -/
@[expose]
noncomputable def zDistENat [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) : ℕ∞ :=
  sInf ((fun v : Q → ZMod 2 ↦ (hammingNorm v : ℕ∞)) ''
    ((C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode))

/-- Definitional expansion of `QuantumCoding.CSSCode.zDistENat`. -/
theorem zDistENat_def [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.zDistENat = sInf ((fun v : Q → ZMod 2 ↦ (hammingNorm v : ℕ∞)) ''
      ((C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode)) :=
  rfl

/-- Extended-natural-number `X`-distance of a CSS code: the infimum of Hamming weights of
vectors in `C.xNormalizerCode \ C.xStabilizerCode` (taking value `⊤` when empty, e.g. `k = 0`). -/
@[expose]
noncomputable def xDistENat [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) : ℕ∞ :=
  sInf ((fun v : Q → ZMod 2 ↦ (hammingNorm v : ℕ∞)) ''
    ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode))

/-- Definitional expansion of `QuantumCoding.CSSCode.xDistENat`. -/
theorem xDistENat_def [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    C.xDistENat = sInf ((fun v : Q → ZMod 2 ↦ (hammingNorm v : ℕ∞)) ''
      ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode)) :=
  rfl

/-- Extended-natural-number CSS distance `min C.xDistENat C.zDistENat`. -/
@[expose]
noncomputable def distENat [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) : ℕ∞ :=
  min C.xDistENat C.zDistENat

/-- Definitional expansion of `QuantumCoding.CSSCode.distENat`. -/
theorem distENat_def [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.distENat = min C.xDistENat C.zDistENat :=
  rfl

/-- Natural-number `Z`-distance `C.zDistENat.toNat` (taking default `0` when `C.zDistENat = ⊤`). -/
@[expose]
noncomputable def zDist [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) : ℕ :=
  C.zDistENat.toNat

/-- Definitional expansion of `QuantumCoding.CSSCode.zDist`. -/
theorem zDist_def [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.zDist = C.zDistENat.toNat :=
  rfl

/-- Natural-number `X`-distance `C.xDistENat.toNat` (taking default `0` when `C.xDistENat = ⊤`). -/
@[expose]
noncomputable def xDist [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) : ℕ :=
  C.xDistENat.toNat

/-- Definitional expansion of `QuantumCoding.CSSCode.xDist`. -/
theorem xDist_def [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    C.xDist = C.xDistENat.toNat :=
  rfl

/-- Natural-number CSS distance `min C.xDist C.zDist`. -/
@[expose]
noncomputable def dist [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) : ℕ :=
  min C.xDist C.zDist

/-- Definitional expansion of `QuantumCoding.CSSCode.dist`. -/
theorem dist_def [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.dist = min C.xDist C.zDist :=
  rfl

/-- Under `C.Commutes`, nontrivial `Z`-logical operators exist if and only if `0 < C.logicalDim`. -/
theorem Commutes.zNormalizer_sdiff_zStabilizer_nonempty_iff_logicalDim_pos
    [Fintype Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    ((C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode).Nonempty ↔
      0 < C.logicalDim := by
  have hle : C.zStabilizerCode ≤ C.zNormalizerCode := hC.zStabilizerCode_le_zNormalizerCode
  have hne : ((C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode).Nonempty ↔
      ¬ C.zNormalizerCode ≤ C.zStabilizerCode := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, Set.sdiff_eq_empty]
    rfl
  rw [hne]
  constructor
  · intro hnot
    by_contra h0
    have hk0 : C.logicalDim = 0 := Nat.eq_zero_of_not_pos h0
    have hfin : Module.finrank (ZMod 2) C.zNormalizerCode ≤
        Module.finrank (ZMod 2) C.zStabilizerCode := by
      rw [zNormalizerCode_def, zStabilizerCode_def, Matrix.finrank_checkedBy,
        Matrix.finrank_generatedBy]
      rw [logicalDim_def] at hk0
      omega
    exact hnot (Submodule.eq_of_le_of_finrank_le hle hfin).ge
  · intro hpos hsub
    have hfin : Module.finrank (ZMod 2) C.zNormalizerCode ≤
        Module.finrank (ZMod 2) C.zStabilizerCode := Submodule.finrank_mono hsub
    rw [zNormalizerCode_def, zStabilizerCode_def, Matrix.finrank_checkedBy,
      Matrix.finrank_generatedBy] at hfin
    rw [logicalDim_def] at hpos
    omega

/-- Symmetric characterization of nontrivial `X`-logical operators under `C.Commutes`. -/
theorem Commutes.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos
    [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode).Nonempty ↔
      0 < C.logicalDim := by
  have hle : C.xStabilizerCode ≤ C.xNormalizerCode := hC.xStabilizerCode_le_xNormalizerCode
  have hne : ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode).Nonempty ↔
      ¬ C.xNormalizerCode ≤ C.xStabilizerCode := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, Set.sdiff_eq_empty]
    rfl
  rw [hne]
  constructor
  · intro hnot
    by_contra h0
    have hk0 : C.logicalDim = 0 := Nat.eq_zero_of_not_pos h0
    have hfin : Module.finrank (ZMod 2) C.xNormalizerCode ≤
        Module.finrank (ZMod 2) C.xStabilizerCode := by
      rw [xNormalizerCode_def, xStabilizerCode_def, Matrix.finrank_checkedBy,
        Matrix.finrank_generatedBy]
      rw [logicalDim_def] at hk0
      omega
    exact hnot (Submodule.eq_of_le_of_finrank_le hle hfin).ge
  · intro hpos hsub
    have hfin : Module.finrank (ZMod 2) C.xNormalizerCode ≤
        Module.finrank (ZMod 2) C.xStabilizerCode := Submodule.finrank_mono hsub
    rw [xNormalizerCode_def, xStabilizerCode_def, Matrix.finrank_checkedBy,
      Matrix.finrank_generatedBy] at hfin
    rw [logicalDim_def] at hpos
    omega

/-- `C.zDistENat = ⊤` if and only if there are no vectors in
`C.zNormalizerCode \ C.zStabilizerCode`. -/
theorem zDistENat_eq_top_iff [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.zDistENat = ⊤ ↔ (C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode = ∅ := by
  rw [zDistENat_def]
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hle : sInf ((fun w : Q → ZMod 2 ↦ (hammingNorm w : ℕ∞)) ''
        ((C.zNormalizerCode : Set (Q → ZMod 2)) \ C.zStabilizerCode)) ≤ (hammingNorm v : ℕ∞) :=
      sInf_le (Set.mem_image_of_mem _ hv)
    rw [h, top_le_iff] at hle
    exact ENat.natCast_ne_top (hammingNorm v) hle
  · intro hempty
    simp [hempty]

/-- `C.xDistENat = ⊤` if and only if there are no vectors in
`C.xNormalizerCode \ C.xStabilizerCode`. -/
theorem xDistENat_eq_top_iff [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    C.xDistENat = ⊤ ↔ (C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode = ∅ := by
  rw [xDistENat_def]
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hle : sInf ((fun w : Q → ZMod 2 ↦ (hammingNorm w : ℕ∞)) ''
        ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode)) ≤ (hammingNorm v : ℕ∞) :=
      sInf_le (Set.mem_image_of_mem _ hv)
    rw [h, top_le_iff] at hle
    exact ENat.natCast_ne_top (hammingNorm v) hle
  · intro hempty
    simp [hempty]

/-- Lower-bound characterization for `C.zDistENat`. -/
theorem le_zDistENat_iff [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) (d : ℕ∞) :
    d ≤ C.zDistENat ↔
      ∀ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode → d ≤ (hammingNorm v : ℕ∞) := by
  rw [zDistENat_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, forall_exists_index, and_imp]
  constructor
  · intro h v hv1 hv2
    exact h _ v hv1 hv2 rfl
  · rintro h _ v hv1 hv2 rfl
    exact h v hv1 hv2

/-- Lower-bound characterization for `C.xDistENat`. -/
theorem le_xDistENat_iff [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) (d : ℕ∞) :
    d ≤ C.xDistENat ↔
      ∀ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode → d ≤ (hammingNorm v : ℕ∞) := by
  rw [xDistENat_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, forall_exists_index, and_imp]
  constructor
  · intro h v hv1 hv2
    exact h _ v hv1 hv2 rfl
  · rintro h _ v hv1 hv2 rfl
    exact h v hv1 hv2

/-- Upper bound on `C.zDistENat` from a single vector in `C.zNormalizerCode \ C.zStabilizerCode`. -/
theorem zDistENat_le_hammingNorm [Fintype Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    {v : Q → ZMod 2} (hv1 : v ∈ C.zNormalizerCode) (hv2 : v ∉ C.zStabilizerCode) :
    C.zDistENat ≤ (hammingNorm v : ℕ∞) :=
  sInf_le (Set.mem_image_of_mem _ ⟨hv1, hv2⟩)

/-- Upper bound on `C.xDistENat` from a single vector in `C.xNormalizerCode \ C.xStabilizerCode`. -/
theorem xDistENat_le_hammingNorm [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z}
    {v : Q → ZMod 2} (hv1 : v ∈ C.xNormalizerCode) (hv2 : v ∉ C.xStabilizerCode) :
    C.xDistENat ≤ (hammingNorm v : ℕ∞) :=
  sInf_le (Set.mem_image_of_mem _ ⟨hv1, hv2⟩)

/-- Whenever `C.zDistENat ≠ ⊤`, it agrees with `(C.zDist : ℕ∞)`. -/
theorem zDistENat_eq_coe_zDist [Fintype Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (h : C.zDistENat ≠ ⊤) : C.zDistENat = (C.zDist : ℕ∞) := by
  rw [zDist_def, ENat.natCast_toNat h]

/-- Whenever `C.xDistENat ≠ ⊤`, it agrees with `(C.xDist : ℕ∞)`. -/
theorem xDistENat_eq_coe_xDist [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z}
    (h : C.xDistENat ≠ ⊤) : C.xDistENat = (C.xDist : ℕ∞) := by
  rw [xDist_def, ENat.natCast_toNat h]

/-- If `0 < C.logicalDim`, then `C.zDistENat ≠ ⊤` (even without `Commutes`). -/
theorem zDistENat_ne_top_of_logicalDim_pos [Fintype Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (hk : 0 < C.logicalDim) : C.zDistENat ≠ ⊤ := by
  rw [ne_eq, zDistENat_eq_top_iff, Set.sdiff_eq_empty]
  intro hsub
  have hfin : Module.finrank (ZMod 2) C.zNormalizerCode ≤
      Module.finrank (ZMod 2) C.zStabilizerCode := Submodule.finrank_mono hsub
  rw [zNormalizerCode_def, zStabilizerCode_def, Matrix.finrank_checkedBy,
    Matrix.finrank_generatedBy] at hfin
  rw [logicalDim_def] at hk
  omega

/-- If `0 < C.logicalDim`, then `C.xDistENat ≠ ⊤` (even without `Commutes`). -/
theorem xDistENat_ne_top_of_logicalDim_pos [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z}
    (hk : 0 < C.logicalDim) : C.xDistENat ≠ ⊤ := by
  rw [ne_eq, xDistENat_eq_top_iff, Set.sdiff_eq_empty]
  intro hsub
  have hfin : Module.finrank (ZMod 2) C.xNormalizerCode ≤
      Module.finrank (ZMod 2) C.xStabilizerCode := Submodule.finrank_mono hsub
  rw [xNormalizerCode_def, xStabilizerCode_def, Matrix.finrank_checkedBy,
    Matrix.finrank_generatedBy] at hfin
  rw [logicalDim_def] at hk
  omega

/-- Whenever `0 < C.logicalDim`, `C.zDist` is positive (`0 < C.zDist`). -/
theorem zDist_pos_of_logicalDim_pos [Fintype Q] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (hk : 0 < C.logicalDim) : 0 < C.zDist := by
  have hne : C.zDistENat ≠ ⊤ := zDistENat_ne_top_of_logicalDim_pos hk
  have h1 : (1 : ℕ∞) ≤ C.zDistENat := by
    rw [le_zDistENat_iff]
    intro v _ hv2
    have hv0 : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ C.zStabilizerCode.zero_mem)
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hv0))
  rw [zDistENat_eq_coe_zDist hne] at h1
  exact Nat.cast_le.mp h1

/-- Whenever `0 < C.logicalDim`, `C.xDist` is positive (`0 < C.xDist`). -/
theorem xDist_pos_of_logicalDim_pos [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z}
    (hk : 0 < C.logicalDim) : 0 < C.xDist := by
  have hne : C.xDistENat ≠ ⊤ := xDistENat_ne_top_of_logicalDim_pos hk
  have h1 : (1 : ℕ∞) ≤ C.xDistENat := by
    rw [le_xDistENat_iff]
    intro v _ hv2
    have hv0 : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ C.xStabilizerCode.zero_mem)
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hv0))
  rw [xDistENat_eq_coe_xDist hne] at h1
  exact Nat.cast_le.mp h1

/-- Whenever `0 < C.logicalDim`, `C.distENat = (C.dist : ℕ∞)`. -/
theorem distENat_eq_coe_dist_of_logicalDim_pos [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) : C.distENat = (C.dist : ℕ∞) := by
  rw [distENat_def, dist_def, xDistENat_eq_coe_xDist (xDistENat_ne_top_of_logicalDim_pos hk),
    zDistENat_eq_coe_zDist (zDistENat_ne_top_of_logicalDim_pos hk)]
  rcases le_total C.xDist C.zDist with h | h
  · have h' : (C.xDist : ℕ∞) ≤ (C.zDist : ℕ∞) := Nat.cast_le.mpr h
    rw [min_eq_left h', min_eq_left h]
  · have h' : (C.zDist : ℕ∞) ≤ (C.xDist : ℕ∞) := Nat.cast_le.mpr h
    rw [min_eq_right h', min_eq_right h]

/-- Whenever `0 < C.logicalDim`, `C.dist` is positive (`0 < C.dist`). -/
theorem dist_pos_of_logicalDim_pos [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) : 0 < C.dist :=
  lt_min (xDist_pos_of_logicalDim_pos hk) (zDist_pos_of_logicalDim_pos hk)

/-- Any `e ∈ C.zNormalizerCode` of weight strictly less than `C.zDistENat` belongs to
`C.zStabilizerCode`. -/
theorem mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDistENat [Fintype Q] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} {e : Q → ZMod 2} (he : e ∈ C.zNormalizerCode)
    (hlt : (hammingNorm e : ℕ∞) < C.zDistENat) : e ∈ C.zStabilizerCode := by
  by_contra hnot
  exact absurd (zDistENat_le_hammingNorm he hnot) (not_le_of_gt hlt)

/-- **Degenerate `Z`-error equivalence**: if two `Z`-errors `e₁, e₂` have the same `Z`-syndrome
and each has weight strictly less than `C.zDistENat / 2` (`2 * hammingNorm < C.zDistENat`), then
their difference `e₁ - e₂` lies in `C.zStabilizerCode`. -/
theorem two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode [Fintype Q] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} {e₁ e₂ : Q → ZMod 2} (hsyn : C.zSyndrome e₁ = C.zSyndrome e₂)
    (h1 : 2 * (hammingNorm e₁ : ℕ∞) < C.zDistENat)
    (h2 : 2 * (hammingNorm e₂ : ℕ∞) < C.zDistENat) :
    e₁ - e₂ ∈ C.zStabilizerCode := by
  have hker : e₁ - e₂ ∈ C.zNormalizerCode := by
    rw [mem_zNormalizerCode_iff_zSyndrome, zSyndrome_def, Matrix.mulVec_sub,
      ← zSyndrome_def, ← zSyndrome_def, hsyn, sub_self]
  have hsub_eq : e₁ - e₂ = e₁ + e₂ := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    generalize e₁ i = a
    generalize e₂ i = b
    fin_cases a <;> fin_cases b <;> decide
  have hsum_le : hammingNorm (e₁ - e₂) ≤ hammingNorm e₁ + hammingNorm e₂ := by
    rw [hsub_eq, ← card_support_eq_hammingNorm, ← card_support_eq_hammingNorm,
      ← card_support_eq_hammingNorm]
    exact card_support_add_le e₁ e₂
  have hlt : (hammingNorm (e₁ - e₂) : ℕ∞) < C.zDistENat := by
    cases hd : C.zDistENat with
    | top => exact ENat.natCast_lt_top _
    | coe d =>
      rw [hd] at h1 h2
      norm_cast at h1 h2 ⊢
      omega
  exact mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDistENat hker hlt

end Distances

/-! ### 6. CSS Tanner Graphs -/

section CSSTannerGraphs

variable {Q C_X C_Z : Type*}

/-- The `X`-check Tanner graph of a CSS code, on `Q ⊕ C_X`. -/
@[expose]
def xTannerGraph (C : CSSCode Q C_X C_Z) : SimpleGraph (Q ⊕ C_X) :=
  C.hX.tannerGraph

/-- Definitional expansion of `QuantumCoding.CSSCode.xTannerGraph`. -/
theorem xTannerGraph_def (C : CSSCode Q C_X C_Z) :
    C.xTannerGraph = C.hX.tannerGraph :=
  rfl

/-- The `Z`-check Tanner graph of a CSS code, on `Q ⊕ C_Z`. -/
@[expose]
def zTannerGraph (C : CSSCode Q C_X C_Z) : SimpleGraph (Q ⊕ C_Z) :=
  C.hZ.tannerGraph

/-- Definitional expansion of `QuantumCoding.CSSCode.zTannerGraph`. -/
theorem zTannerGraph_def (C : CSSCode Q C_X C_Z) :
    C.zTannerGraph = C.hZ.tannerGraph :=
  rfl

/-- The full CSS Tanner graph on `(C_Z ⊕ Q) ⊕ C_X`, with `Z`-checks `.inl (.inl k)`, qubits
`.inl (.inr i)`, and `X`-checks `.inr j`. -/
@[expose]
def tannerGraph (C : CSSCode Q C_X C_Z) : SimpleGraph ((C_Z ⊕ Q) ⊕ C_X) where
  Adj
    | .inl (.inl k), .inl (.inr i) => C.hZ k i ≠ 0
    | .inl (.inr i), .inl (.inl k) => C.hZ k i ≠ 0
    | .inl (.inr i), .inr j => C.hX j i ≠ 0
    | .inr j, .inl (.inr i) => C.hX j i ≠ 0
    | _, _ => False
  symm := ⟨by rintro ((k₁ | i₁) | j₁) ((k₂ | i₂) | j₂) h <;> exact h⟩
  loopless := ⟨by rintro ((k | i) | j) <;> exact id⟩

/-- Definitional expansion of `QuantumCoding.CSSCode.tannerGraph`. -/
theorem tannerGraph_def (C : CSSCode Q C_X C_Z) :
    C.tannerGraph =
      { Adj := fun
          | .inl (.inl k), .inl (.inr i) => C.hZ k i ≠ 0
          | .inl (.inr i), .inl (.inl k) => C.hZ k i ≠ 0
          | .inl (.inr i), .inr j => C.hX j i ≠ 0
          | .inr j, .inl (.inr i) => C.hX j i ≠ 0
          | _, _ => False
        symm := ⟨by rintro ((k₁ | i₁) | j₁) ((k₂ | i₂) | j₂) h <;> exact h⟩
        loopless := ⟨by rintro ((k | i) | j) <;> exact id⟩ } :=
  rfl

/-- Adjacency between a `Z`-check `.inl (.inl k)` and a qubit `.inl (.inr i)` in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_zCheck_qubit (C : CSSCode Q C_X C_Z) (k : C_Z) (i : Q) :
    C.tannerGraph.Adj (.inl (.inl k)) (.inl (.inr i)) ↔ C.hZ k i ≠ 0 :=
  Iff.rfl

/-- Adjacency between a qubit `.inl (.inr i)` and a `Z`-check `.inl (.inl k)` in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_qubit_zCheck (C : CSSCode Q C_X C_Z) (i : Q) (k : C_Z) :
    C.tannerGraph.Adj (.inl (.inr i)) (.inl (.inl k)) ↔ C.hZ k i ≠ 0 :=
  Iff.rfl

/-- Adjacency between a qubit `.inl (.inr i)` and an `X`-check `.inr j` in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_qubit_xCheck (C : CSSCode Q C_X C_Z) (i : Q) (j : C_X) :
    C.tannerGraph.Adj (.inl (.inr i)) (.inr j) ↔ C.hX j i ≠ 0 :=
  Iff.rfl

/-- Adjacency between an `X`-check `.inr j` and a qubit `.inl (.inr i)` in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_xCheck_qubit (C : CSSCode Q C_X C_Z) (j : C_X) (i : Q) :
    C.tannerGraph.Adj (.inr j) (.inl (.inr i)) ↔ C.hX j i ≠ 0 :=
  Iff.rfl

/-- `Z`-checks are never adjacent to `Z`-checks in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_zCheck_zCheck (C : CSSCode Q C_X C_Z) (k₁ k₂ : C_Z) :
    C.tannerGraph.Adj (.inl (.inl k₁)) (.inl (.inl k₂)) ↔ False :=
  Iff.rfl

/-- Qubits are never adjacent to qubits in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_qubit_qubit (C : CSSCode Q C_X C_Z) (i₁ i₂ : Q) :
    C.tannerGraph.Adj (.inl (.inr i₁)) (.inl (.inr i₂)) ↔ False :=
  Iff.rfl

/-- `X`-checks are never adjacent to `X`-checks in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_xCheck_xCheck (C : CSSCode Q C_X C_Z) (j₁ j₂ : C_X) :
    C.tannerGraph.Adj (.inr j₁) (.inr j₂) ↔ False :=
  Iff.rfl

/-- `Z`-checks are never directly adjacent to `X`-checks in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_zCheck_xCheck (C : CSSCode Q C_X C_Z) (k : C_Z) (j : C_X) :
    C.tannerGraph.Adj (.inl (.inl k)) (.inr j) ↔ False :=
  Iff.rfl

/-- `X`-checks are never directly adjacent to `Z`-checks in `C.tannerGraph`. -/
@[simp, grind =]
theorem tannerGraph_adj_xCheck_zCheck (C : CSSCode Q C_X C_Z) (j : C_X) (k : C_Z) :
    C.tannerGraph.Adj (.inr j) (.inl (.inl k)) ↔ False :=
  Iff.rfl

/-- Decidable adjacency instance for `CSSCode.tannerGraph`. -/
instance instDecidableRelCSSTannerGraphAdj (C : CSSCode Q C_X C_Z) :
    DecidableRel C.tannerGraph.Adj
  | .inl (.inl k), .inl (.inr i) => inferInstanceAs (Decidable (C.hZ k i ≠ 0))
  | .inl (.inr i), .inl (.inl k) => inferInstanceAs (Decidable (C.hZ k i ≠ 0))
  | .inl (.inr i), .inr j => inferInstanceAs (Decidable (C.hX j i ≠ 0))
  | .inr j, .inl (.inr i) => inferInstanceAs (Decidable (C.hX j i ≠ 0))
  | .inl (.inl _), .inl (.inl _) => isFalse id
  | .inl (.inr _), .inl (.inr _) => isFalse id
  | .inl (.inl _), .inr _ => isFalse id
  | .inr _, .inl (.inl _) => isFalse id
  | .inr _, .inr _ => isFalse id

/-- `C.tannerGraph` is bipartite between qubit nodes and check (`Z` or `X`) nodes. -/
theorem tannerGraph_isBipartiteWith (C : CSSCode Q C_X C_Z) :
    C.tannerGraph.IsBipartiteWith
      (Set.range (Sum.inl ∘ Sum.inr : Q → (C_Z ⊕ Q) ⊕ C_X))
      (Set.range (Sum.inl ∘ Sum.inl : C_Z → (C_Z ⊕ Q) ⊕ C_X) ∪
        Set.range (Sum.inr : C_X → (C_Z ⊕ Q) ⊕ C_X)) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ (⟨k, h⟩ | ⟨j, h⟩) <;> cases h
  mem_of_adj := by
    rintro ((k₁ | i₁) | j₁) ((k₂ | i₂) | j₂) hadj
    · exact False.elim ((tannerGraph_adj_zCheck_zCheck C k₁ k₂).mp hadj)
    · exact Or.inr ⟨Or.inl ⟨k₁, rfl⟩, ⟨i₂, rfl⟩⟩
    · exact False.elim ((tannerGraph_adj_zCheck_xCheck C k₁ j₂).mp hadj)
    · exact Or.inl ⟨⟨i₁, rfl⟩, Or.inl ⟨k₂, rfl⟩⟩
    · exact False.elim ((tannerGraph_adj_qubit_qubit C i₁ i₂).mp hadj)
    · exact Or.inl ⟨⟨i₁, rfl⟩, Or.inr ⟨j₂, rfl⟩⟩
    · exact False.elim ((tannerGraph_adj_xCheck_zCheck C j₁ k₂).mp hadj)
    · exact Or.inr ⟨Or.inr ⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩
    · exact False.elim ((tannerGraph_adj_xCheck_xCheck C j₁ j₂).mp hadj)

/-- `C.tannerGraph` is bipartite. -/
theorem tannerGraph_isBipartite (C : CSSCode Q C_X C_Z) : C.tannerGraph.IsBipartite :=
  C.tannerGraph_isBipartiteWith.isBipartite

end CSSTannerGraphs

end CSSCode

end QuantumCoding
