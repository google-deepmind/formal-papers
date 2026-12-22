/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Sachs.Coefficients
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# 5-Way Bipartite Spectral Characterization and Witnesses

This module establishes the 5-way bipartite spectral characterization
(`SimpleGraph.bipartite_charpoly_spectrum_tfae`) and the real characteristic-polynomial
root-multiplicity symmetry characterization
(`SimpleGraph.isBipartite_iff_rootMultiplicity_charpoly_neg`) for arbitrary, not necessarily
connected, finite simple graphs, together with concrete evaluations on `K₃`, `C₅`, `K₃ ⊕ K₁`,
and `C₄ ⊕ K₁`.

## Main declarations

* `SimpleGraph.isBipartite_iff_forall_odd_cycleCount_eq_zero`,
  `SimpleGraph.isBipartite_iff_forall_simpleCycle_even`,
  `SimpleGraph.coeff_charpoly_adjMatrix_eq_zero_of_isBipartite_of_odd`,
  `SimpleGraph.isBipartite_iff_coeff_charpoly_adjMatrix_real_eq_zero`,
  `SimpleGraph.isBipartite_iff_coeff_charpoly_adjMatrix_int_eq_zero`,
  `SimpleGraph.coeff_charpoly_adjMatrix_real_eq_zero_iff_adjEigenvalues_rev`,
  `SimpleGraph.isBipartite_iff_adjEigenvalues_rev`,
  `SimpleGraph.isBipartite_iff_rootMultiplicity_charpoly_neg`,
  `SimpleGraph.bipartite_charpoly_spectrum_tfae`.
* Concrete witnesses:
  `SimpleGraph.coeff_charpoly_completeGraph_fin_three_zero`,
  `SimpleGraph.coeff_charpolyRev_completeGraph_fin_three_three`,
  `SimpleGraph.coeff_charpoly_cycleGraph_five_zero`,
  `SimpleGraph.coeff_charpolyRev_cycleGraph_five_five`,
  `SimpleGraph.not_connected_completeGraph_three_sum_bot_one`,
  `SimpleGraph.not_isBipartite_completeGraph_three_sum_bot_one`,
  `SimpleGraph.cycleCount_three_completeGraph_three_sum_bot_one`,
  `SimpleGraph.coeff_charpoly_completeGraph_three_sum_bot_one_one`,
  `SimpleGraph.exists_adjEigenvalues_rev_ne_neg_completeGraph_three_sum_bot_one`,
  `SimpleGraph.not_connected_cycleGraph_four_sum_bot_one`,
  `SimpleGraph.isBipartite_cycleGraph_four_sum_bot_one`,
  `SimpleGraph.adjEigenvalues_rev_cycleGraph_four_sum_bot_one`.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen **11** (1964), 119–134.
* D. M. Cvetković, M. Doob, and H. Sachs, *Spectra of Graphs: Theory and Applications*,
  Academic Press, 1980.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, 2014.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

/-! ### 4. Bipartite Adjacency Spectral Characterizations -/

section BipartiteCharacterization

variable {V : Type*}

/-- A finite simple graph `G` is bipartite if and only if `G.cycleCount m = 0` for every odd
`m : ℕ`. -/
theorem isBipartite_iff_forall_odd_cycleCount_eq_zero [Fintype V] (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ m : ℕ, Odd m → G.cycleCount m = 0 := by
  classical
  refine ⟨fun hG _ hm ↦ cycleCount_eq_zero_of_isBipartite_of_odd hG hm, fun hzero ↦ ?_⟩
  by_contra hnb
  have hpos := cycleCount_oddGirth_pos hnb
  have hz := hzero G.oddGirth (odd_oddGirth hnb)
  omega

/-- A simple graph `G` (on an arbitrary vertex type) is bipartite if and only if every
`SimpleCycle G` has even length. -/
theorem isBipartite_iff_forall_simpleCycle_even (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ γ : SimpleCycle G, Even γ.length := by
  rw [isBipartite_iff_not_exists_odd_isCycle]
  refine ⟨fun hno γ ↦ Nat.not_odd_iff_even.mp fun hodd ↦ ?_, fun hev ⟨u, c, hc, hodd⟩ ↦ ?_⟩
  · obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hodd
    exact hno ⟨u, c, hc, hodd⟩
  · exact (Nat.not_even_iff_odd.mpr hodd)
      (by simpa using hev (SimpleCycle.ofWalk c hc))

variable [Fintype V] [DecidableEq V]

/-- In any bipartite finite simple graph `G`, every odd-indexed coefficient
`coeff ((G.adjMatrix R).charpoly) (Fintype.card V - k)` (with `Odd k` and `k ≤ Fintype.card V`)
vanishes over every commutative ring `R`. -/
theorem coeff_charpoly_adjMatrix_eq_zero_of_isBipartite_of_odd {G : SimpleGraph V}
    (hG : G.IsBipartite) (R : Type*) [CommRing R] [DecidableRel G.Adj] {k : ℕ} (hk : Odd k)
    (hle : k ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) = 0 := by
  rw [G.coeff_charpoly_adjMatrix_eq_sum_sachs R hle,
    sachsSubgraphs_eq_empty_of_isBipartite_of_odd hG hk, Finset.sum_empty]

/-- A finite simple graph `G` is bipartite if and only if all coefficients of
`(G.adjMatrix ℝ).charpoly` of index `Fintype.card V - k` with odd `k ≤ Fintype.card V` vanish. -/
theorem isBipartite_iff_coeff_charpoly_adjMatrix_real_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ k : ℕ, Odd k → k ≤ Fintype.card V →
        (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) = 0 := by
  refine ⟨fun hG _ hk hle ↦ coeff_charpoly_adjMatrix_eq_zero_of_isBipartite_of_odd hG ℝ hk hle,
    fun hzero ↦ ?_⟩
  by_contra hnb
  have h1 : (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - G.oddGirth) =
      -2 * (G.cycleCount G.oddGirth : ℝ) := G.coeff_charpoly_adjMatrix_oddGirth ℝ hnb
  have h2 : (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - G.oddGirth) = 0 :=
    hzero G.oddGirth (odd_oddGirth hnb) (oddGirth_le_card hnb)
  have hpos : (0 : ℝ) < (G.cycleCount G.oddGirth : ℝ) :=
    Nat.cast_pos.mpr (cycleCount_oddGirth_pos hnb)
  linarith

/-- Integer characterization: a finite simple graph `G` is bipartite if and only if all
coefficients of `(G.adjMatrix ℤ).charpoly` of index `Fintype.card V - k` with odd
`k ≤ Fintype.card V` vanish. -/
theorem isBipartite_iff_coeff_charpoly_adjMatrix_int_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ k : ℕ, Odd k → k ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - k) = 0 := by
  refine ⟨fun hG _ hk hle ↦ coeff_charpoly_adjMatrix_eq_zero_of_isBipartite_of_odd hG ℤ hk hle,
    fun hzero ↦ ?_⟩
  by_contra hnb
  have h1 : (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - G.oddGirth) =
      -2 * (G.cycleCount G.oddGirth : ℤ) := G.coeff_charpoly_adjMatrix_oddGirth ℤ hnb
  have h2 : (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - G.oddGirth) = 0 :=
    hzero G.oddGirth (odd_oddGirth hnb) (oddGirth_le_card hnb)
  have hpos : (0 : ℤ) < (G.cycleCount G.oddGirth : ℤ) :=
    Int.natCast_pos.mpr (cycleCount_oddGirth_pos hnb)
  omega

private theorem coeff_sub_odd_eq_zero_iff_comp_neg_X {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree = n) :
    (∀ k : ℕ, Odd k → k ≤ n → p.coeff (n - k) = 0) ↔
      p.comp (-Polynomial.X) = (-1 : ℝ[X]) ^ n * p := by
  refine ⟨fun hzero ↦ ?_, fun hcomp k hk hle ↦ ?_⟩
  · ext m
    rw [Polynomial.comp_neg_X_coeff,
      show (-1 : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) by simp, Polynomial.coeff_C_mul]
    by_cases hm : m ≤ n
    · by_cases hsame : Even (n - m)
      · have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ n := by
          obtain ⟨j, hj⟩ := hsame
          rw [show n = m + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [hpow]
      · have hodd : Odd (n - m) := Nat.not_even_iff_odd.mp hsame
        have hpc : p.coeff m = 0 := by
          simpa [Nat.sub_sub_self hm] using hzero (n - m) hodd (Nat.sub_le n m)
        rw [hpc, mul_zero, mul_zero]
    · have hgt : p.natDegree < m := hdeg ▸ Nat.lt_of_not_le hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
  · have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (n - k)) hcomp
    rw [Polynomial.comp_neg_X_coeff,
      show (-1 : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) by simp, Polynomial.coeff_C_mul] at hc
    have hpow : (-1 : ℝ) ^ (n - k) = -((-1 : ℝ) ^ n) := by
      have hk_even : (-1 : ℝ) ^ k = -1 := hk.neg_one_pow
      have hprod : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hk_even, mul_neg_one] at hprod
      linarith
    rw [hpow] at hc
    have h2 : (-1 : ℝ) ^ n * p.coeff (n - k) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero n (by norm_num))

private theorem adjEigenvalues_rev_of_map_neg_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hroots :
      Multiset.map (fun i : Fin (Fintype.card V) ↦ -G.adjEigenvalues i) Finset.univ.val =
        Multiset.map G.adjEigenvalues Finset.univ.val) :
    ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i := by
  let n := Fintype.card V
  have hsort :
      ((Multiset.map (fun i : Fin n ↦ -G.adjEigenvalues i) Finset.univ.val).sort (· ≥ ·)) =
        (Multiset.map G.adjEigenvalues Finset.univ.val).sort (· ≥ ·) :=
    congrArg (fun m : Multiset ℝ ↦ m.sort (· ≥ ·)) hroots
  have hleft :
      (Multiset.map (fun i : Fin n ↦ -G.adjEigenvalues i) Finset.univ.val).sort (· ≥ ·) =
        List.ofFn (fun i : Fin n ↦ -G.adjEigenvalues i.rev) := by
    have hmap : Multiset.map (fun i : Fin n ↦ -G.adjEigenvalues i) Finset.univ.val =
        ↑(List.ofFn (fun i : Fin n ↦ -G.adjEigenvalues i.rev)) := by
      have heq : Finset.univ.map Fin.revPerm.toEmbedding = (Finset.univ : Finset (Fin n)) :=
        Finset.map_univ_equiv (Fin.revPerm (n := n))
      have hval : (Finset.univ : Finset (Fin n)).val.map
            (fun i : Fin n ↦ -G.adjEigenvalues i) =
          (Finset.univ : Finset (Fin n)).val.map
            (fun i : Fin n ↦ -G.adjEigenvalues i.rev) := by
        nth_rw 1 [← heq]
        rw [Finset.map_val, Multiset.map_map]
        rfl
      rw [hval, Fin.univ_val_map]
    rw [hmap, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise, List.sortedGE_ofFn_iff]
    intro a b hab
    exact neg_le_neg (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab))
  have hright :
      (Multiset.map G.adjEigenvalues Finset.univ.val).sort (· ≥ ·) =
        List.ofFn G.adjEigenvalues := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise, List.sortedGE_ofFn_iff]
    exact G.adjEigenvalues_antitone
  rw [hleft, hright] at hsort
  have hfn := List.ofFn_inj.mp hsort
  intro i
  have hi := congrFun hfn i.rev
  simpa [Fin.rev_rev] using hi.symm

private theorem comp_neg_X_charpoly_adjMatrix_real_iff_adjEigenvalues_rev (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).charpoly.comp (-Polynomial.X) =
        (-1 : ℝ[X]) ^ Fintype.card V * (G.adjMatrix ℝ).charpoly ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i := by
  let n := Fintype.card V
  refine ⟨fun hcomp ↦ ?_, fun heig ↦ ?_⟩
  · have hprod_eq :
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (-G.adjEigenvalues i)) =
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (G.adjEigenvalues i)) := by
      have h1 := hcomp
      conv_lhs at h1 => rw [G.charpoly_adjMatrix_real_eq_prod]
      conv_rhs at h1 => rw [G.charpoly_adjMatrix_real_eq_prod]
      rw [Polynomial.prod_comp] at h1
      have hfactor : ∀ i : Fin n,
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i)).comp (-Polynomial.X) =
            (-1 : ℝ[X]) * (Polynomial.X - Polynomial.C (-G.adjEigenvalues i)) := fun i ↦ by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
        ring
      rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have hunit : IsUnit ((-1 : ℝ[X]) ^ n) :=
        (isUnit_neg_one (α := ℝ[X])).pow n
      exact hunit.mul_left_cancel h1
    have hroots :
        Multiset.map (fun i : Fin n ↦ -G.adjEigenvalues i) Finset.univ.val =
          Multiset.map G.adjEigenvalues Finset.univ.val := by
      have hr := congrArg Polynomial.roots hprod_eq
      have hne_l : ∏ i : Fin n, (Polynomial.X - Polynomial.C (-G.adjEigenvalues i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      have hne_r : ∏ i : Fin n, (Polynomial.X - Polynomial.C (G.adjEigenvalues i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.roots_prod _ _ hne_l, Polynomial.roots_prod _ _ hne_r] at hr
      simpa [Multiset.bind_map, Polynomial.roots_X_sub_C] using hr
    exact adjEigenvalues_rev_of_map_neg_eq G hroots
  · rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    have hfactor : ∀ i : Fin n,
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i)).comp (-Polynomial.X) =
          (-1 : ℝ[X]) * (Polynomial.X - Polynomial.C (-G.adjEigenvalues i)) := fun i ↦ by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
      ring
    rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp [heig i]

/-- Real adjacency characteristic polynomial symmetry is equivalent to symmetric eigenvalues
`G.adjEigenvalues i.rev = -G.adjEigenvalues i` (with no connectedness assumption). -/
theorem coeff_charpoly_adjMatrix_real_eq_zero_iff_adjEigenvalues_rev (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ k : ℕ, Odd k → k ≤ Fintype.card V →
        (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) = 0) ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i :=
  (coeff_sub_odd_eq_zero_iff_comp_neg_X ((G.adjMatrix ℝ).charpoly_natDegree_eq_dim)).trans
    (comp_neg_X_charpoly_adjMatrix_real_iff_adjEigenvalues_rev G)

/-- A finite simple graph `G` (not necessarily connected) is bipartite if and only if its
real adjacency eigenvalues are symmetric about `0`:
`∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i`. -/
theorem isBipartite_iff_adjEigenvalues_rev (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i :=
  G.isBipartite_iff_coeff_charpoly_adjMatrix_real_eq_zero.trans
    G.coeff_charpoly_adjMatrix_real_eq_zero_iff_adjEigenvalues_rev

private theorem rootMultiplicity_comp_neg_X (p : ℝ[X]) (μ : ℝ) :
    (p.comp (-Polynomial.X)).rootMultiplicity μ = p.rootMultiplicity (-μ) := by
  have h := Polynomial.rootMultiplicity_comp_C_mul_X_add_C p (-1) 0 μ isUnit_neg_one
  have hX : Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C (0 : ℝ) = -Polynomial.X := by
    simp
  have hμ : (-1 : ℝ) * μ + 0 = -μ := by ring
  rwa [hX, hμ] at h

/-- A finite simple graph `G` (not necessarily connected) is bipartite if and only if every real
number `μ` and its negation `-μ` have equal root multiplicity in `(G.adjMatrix ℝ).charpoly`. -/
theorem isBipartite_iff_rootMultiplicity_charpoly_neg (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ μ : ℝ,
        ((G.adjMatrix ℝ).charpoly).rootMultiplicity μ =
          ((G.adjMatrix ℝ).charpoly).rootMultiplicity (-μ) := by
  refine ⟨fun hG μ ↦ ?_, fun hmult ↦ ?_⟩
  · have hcomp :
        (G.adjMatrix ℝ).charpoly.comp (-Polynomial.X) =
          (-1 : ℝ[X]) ^ Fintype.card V * (G.adjMatrix ℝ).charpoly :=
      (comp_neg_X_charpoly_adjMatrix_real_iff_adjEigenvalues_rev G).mpr
        (G.isBipartite_iff_adjEigenvalues_rev.mp hG)
    have h1 :
        ((G.adjMatrix ℝ).charpoly.comp (-Polynomial.X)).rootMultiplicity (-μ) =
          ((G.adjMatrix ℝ).charpoly).rootMultiplicity μ := by
      rw [rootMultiplicity_comp_neg_X, neg_neg]
    rw [← h1, hcomp,
      show (-1 : ℝ[X]) ^ Fintype.card V = Polynomial.C ((-1 : ℝ) ^ Fintype.card V) by simp,
      Polynomial.rootMultiplicity_C_mul (pow_ne_zero (Fintype.card V) (by norm_num))]
  · have hroots_eq :
        ((G.adjMatrix ℝ).charpoly.comp (-Polynomial.X)).roots =
          (G.adjMatrix ℝ).charpoly.roots := by
      ext μ
      rw [Polynomial.count_roots, Polynomial.count_roots, rootMultiplicity_comp_neg_X,
        (hmult μ).symm]
    rw [Polynomial.roots_comp_neg_X, roots_charpoly_adjMatrix_real, Multiset.map_map] at hroots_eq
    exact G.isBipartite_iff_adjEigenvalues_rev.mpr
      (adjEigenvalues_rev_of_map_neg_eq G hroots_eq)

/-- **5-Way Bipartite Spectral Characterization (Sachs)**: for any finite simple graph `G`
(not assumed connected), the following five conditions are equivalent:
1. `G` is bipartite (`G.IsBipartite`);
2. every unoriented simple cycle of `G` has even length (`∀ γ : SimpleCycle G, Even γ.length`);
3. every odd cycle count vanishes (`∀ m : ℕ, Odd m → G.cycleCount m = 0`);
4. every odd-indexed coefficient of `(G.adjMatrix ℝ).charpoly` vanishes
   (`∀ k, Odd k → k ≤ Fintype.card V → (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) = 0`);
5. the real adjacency spectrum of `G` is symmetric about `0`
   (`∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i`). -/
theorem bipartite_charpoly_spectrum_tfae (G : SimpleGraph V) [DecidableRel G.Adj] :
    List.TFAE
      [G.IsBipartite,
       ∀ γ : SimpleCycle G, Even γ.length,
       ∀ m : ℕ, Odd m → G.cycleCount m = 0,
       ∀ k : ℕ, Odd k → k ≤ Fintype.card V →
         (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) = 0,
       ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i] := by
  tfae_have 1 ↔ 2 := G.isBipartite_iff_forall_simpleCycle_even
  tfae_have 1 ↔ 3 := G.isBipartite_iff_forall_odd_cycleCount_eq_zero
  tfae_have 1 ↔ 4 := G.isBipartite_iff_coeff_charpoly_adjMatrix_real_eq_zero
  tfae_have 4 ↔ 5 := G.coeff_charpoly_adjMatrix_real_eq_zero_iff_adjEigenvalues_rev
  tfae_finish

end BipartiteCharacterization

/-! ### 5. Concrete Non-Vacuity and Disconnected Separation Witnesses -/

section Witnesses

/-- On `K₃ = completeGraph (Fin 3)`, the constant term `(0 = 3 - 3)` of `(A(K₃)).charpoly`
over `ℤ` equals `-2 * cycleCount 3 = -2`. -/
theorem coeff_charpoly_completeGraph_fin_three_zero :
    ((completeGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 0 = -2 := by
  have h := (completeGraph (Fin 3)).coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount
    (by decide : Odd 3) le_rfl (fun j _ hlt ↦ cycleCount_eq_zero_of_lt_three _ hlt)
  rw [show Fintype.card (Fin 3) - 3 = 0 by decide, cycleCount_three_completeGraph_fin_three] at h
  simpa using h

/-- On `K₃ = completeGraph (Fin 3)`, `coeff 3 ((A(K₃)).charpolyRev) = -2`. -/
theorem coeff_charpolyRev_completeGraph_fin_three_three :
    ((completeGraph (Fin 3)).adjMatrix ℤ).charpolyRev.coeff 3 = -2 := by
  rw [(completeGraph (Fin 3)).coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount ℤ
      (by decide : Odd 3) (fun j _ hlt ↦ cycleCount_eq_zero_of_lt_three _ hlt),
    cycleCount_three_completeGraph_fin_three]
  norm_num

/-- On the `5`-cycle `cycleGraph 5`, `coeff 0 ((A(C₅)).charpoly) = -2 * cycleCount 5 = -2`. -/
theorem coeff_charpoly_cycleGraph_five_zero :
    ((cycleGraph 5).adjMatrix ℤ).charpoly.coeff 0 = -2 := by
  have h := (cycleGraph 5).coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount
    (by decide : Odd 5) (by simp) fun j hj hlt ↦
      cycleCount_eq_zero_of_odd_lt_oddGirth hj (by rw [oddGirth_cycleGraph_five]; exact hlt)
  rw [Fintype.card_fin, Nat.sub_self, cycleCount_five_cycleGraph_five] at h
  simpa using h

/-- On `cycleGraph 5`, `coeff 5 ((A(C₅)).charpolyRev) = -2`. -/
theorem coeff_charpolyRev_cycleGraph_five_five :
    ((cycleGraph 5).adjMatrix ℤ).charpolyRev.coeff 5 = -2 := by
  rw [(cycleGraph 5).coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount ℤ (by decide : Odd 5)
      fun j hj hlt ↦ cycleCount_eq_zero_of_odd_lt_oddGirth hj
        (by rw [oddGirth_cycleGraph_five]; exact hlt),
    cycleCount_five_cycleGraph_five]
  norm_num

/-- The disconnected non-bipartite graph `K₃ ⊕ K₁` is not connected. -/
theorem not_connected_completeGraph_three_sum_bot_one :
    ¬ (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).Connected :=
  not_connected_sum

/-- The disconnected non-bipartite graph `K₃ ⊕ K₁` is not bipartite. -/
theorem not_isBipartite_completeGraph_three_sum_bot_one :
    ¬ (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).IsBipartite := by
  intro h
  have hc : (completeGraph (Fin 3)).Colorable 2 := (colorable_sum.mp h).1
  obtain ⟨f⟩ := hc
  have f01 : (f 0 : ℕ) ≠ f 1 := by exact Fin.val_ne_of_ne (f.valid (by decide))
  have f12 : (f 1 : ℕ) ≠ f 2 := by exact Fin.val_ne_of_ne (f.valid (by decide))
  have f20 : (f 2 : ℕ) ≠ f 0 := by exact Fin.val_ne_of_ne (f.valid (by decide))
  have h0 : (f 0 : ℕ) < 2 := (f 0).isLt
  have h1 : (f 1 : ℕ) < 2 := (f 1).isLt
  have h2 : (f 2 : ℕ) < 2 := (f 2).isLt
  omega

/-- On `K₃ ⊕ K₁`, `cycleCount 3 = 1`. -/
theorem cycleCount_three_completeGraph_three_sum_bot_one :
    (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).cycleCount 3 = 1 := by
  classical
  let G := completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
  rw [cycleCount_three_eq_card_cliqueFinset_three]
  have hcl : G.cliqueFinset 3 = {{Sum.inl 0, Sum.inl 1, Sum.inl 2}} := by
    ext s
    rw [mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · intro ⟨hs, hcard⟩
      have hsub : s ⊆ {Sum.inl 0, Sum.inl 1, Sum.inl 2} := fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < #s) x
        have hadj : G.Adj x y := hs hx hy hxy.symm
        rcases x with a | a <;> rcases y with b | b
        · fin_cases a <;> simp
        · cases hadj
        · cases hadj
        · cases hadj
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    · rintro rfl
      refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact sum_adj_inl.mpr (by decide)
          · rw [Finset.mem_singleton.mp hy]; exact sum_adj_inl.mpr (by decide)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact sum_adj_inl.mpr (by decide)
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact (hxy rfl).elim
            · rw [Finset.mem_singleton.mp hy]; exact sum_adj_inl.mpr (by decide)
        · rw [Finset.mem_singleton.mp hx]
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact sum_adj_inl.mpr (by decide)
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact sum_adj_inl.mpr (by decide)
            · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
              exact (hxy rfl).elim
  rw [hcl, Finset.card_singleton]

/-- On the disconnected non-bipartite graph `K₃ ⊕ K₁`, the `X`-coefficient
(`4 - 3 = 1`) of `(A(K₃ ⊕ K₁)).charpoly` over `ℝ` equals `-2 ≠ 0`. -/
theorem coeff_charpoly_completeGraph_three_sum_bot_one_one :
    ((completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).adjMatrix ℝ).charpoly.coeff 1 = -2 := by
  let G := completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
  have hcard : Fintype.card (Fin 3 ⊕ Fin 1) = 4 := by decide
  have h := G.coeff_charpoly_adjMatrix_eq_neg_two_mul_cycleCount ℝ (by decide : Odd 3)
    (by omega) (fun j _ hlt ↦ cycleCount_eq_zero_of_lt_three G hlt)
  rw [hcard, show 4 - 3 = 1 by rfl, cycleCount_three_completeGraph_three_sum_bot_one] at h
  simpa using h

/-- On the disconnected non-bipartite graph `K₃ ⊕ K₁`, the real adjacency spectrum fails symmetry
about `0`. -/
theorem exists_adjEigenvalues_rev_ne_neg_completeGraph_three_sum_bot_one :
    ∃ i : Fin (Fintype.card (Fin 3 ⊕ Fin 1)),
      (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).adjEigenvalues i.rev ≠
        -(completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).adjEigenvalues i := by
  by_contra hnone
  push Not at hnone
  exact not_isBipartite_completeGraph_three_sum_bot_one
    ((completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).isBipartite_iff_adjEigenvalues_rev.mpr
      hnone)

/-- The disconnected bipartite graph `C₄ ⊕ K₁` is not connected. -/
theorem not_connected_cycleGraph_four_sum_bot_one :
    ¬ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Connected :=
  not_connected_sum

/-- The disconnected bipartite graph `C₄ ⊕ K₁` is bipartite. -/
theorem isBipartite_cycleGraph_four_sum_bot_one :
    (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).IsBipartite :=
  colorable_sum.mpr ⟨IsBipartite.cycleGraph_of_even (by decide), IsBipartite.bot _⟩

/-- Every odd-indexed coefficient of `(A(C₄ ⊕ K₁)).charpoly` over `ℝ` vanishes, and its real
adjacency spectrum is symmetric about `0`, even though `C₄ ⊕ K₁` is disconnected. -/
theorem adjEigenvalues_rev_cycleGraph_four_sum_bot_one
    (i : Fin (Fintype.card (Fin 4 ⊕ Fin 1))) :
    (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).adjEigenvalues i.rev =
      -(cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).adjEigenvalues i :=
  (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).isBipartite_iff_adjEigenvalues_rev.mp
    isBipartite_cycleGraph_four_sum_bot_one i

end Witnesses

end SimpleGraph
