/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Sachs.Coefficients
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments

import Mathlib.Combinatorics.SimpleGraph.Girth
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Sachs Determinant Formula and Cvetković–Doob–Sachs Spectral Girth

Develops the Sachs adjacency determinant formula (`SimpleGraph.det_adjMatrix_eq_sum_sachs`),
elementary `IsSimpleCycleEdgeSet` bridge lemmas, and the Cvetković–Doob–Sachs spectral
characterizations of odd girth and girth via `SimpleGraph.SachsSubgraph`,
`SimpleGraph.evenMatchingCount`, `SimpleGraph.sachsCycleGap`, and `charpolyRev` coefficients,
together with concrete witnesses for `K₃`, `C₄`, and `C₅` under standard Lean axioms.

## References

* R. Vishnupriya, R. Rajkumar, *New matrices for spectral hypergraph theory, I*,
  arXiv:2411.07214 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Simple Cycle Edge-Set Lemmas and Sachs Determinant Formula -/

section CycleEdgeSetAndDet

/-- Every simple cycle edge set has at least `3` edges. -/
theorem IsSimpleCycleEdgeSet.three_le_card {G : SimpleGraph V} {c : Finset (Sym2 V)}
    (hc : G.IsSimpleCycleEdgeSet c) : 3 ≤ #c :=
  SimpleCycle.three_le_length (⟨c, hc⟩ : SimpleCycle G)

/-- Every edge of a simple cycle edge set belongs to `G.edgeSet`. -/
theorem IsSimpleCycleEdgeSet.edges_subset_edgeSet {G : SimpleGraph V} {c : Finset (Sym2 V)}
    (hc : G.IsSimpleCycleEdgeSet c) {e : Sym2 V} (he : e ∈ c) : e ∈ G.edgeSet :=
  SimpleCycle.edges_subset_edgeSet ⟨c, hc⟩ he

/-- The number of vertices incident to a simple cycle edge set equals its edge count `#c`. -/
theorem IsSimpleCycleEdgeSet.card_biUnion_toFinset [DecidableEq V] {G : SimpleGraph V}
    {c : Finset (Sym2 V)} (hc : G.IsSimpleCycleEdgeSet c) :
    #(c.biUnion Sym2.toFinset) = #c := by
  let γ : SimpleCycle G := ⟨c, hc⟩
  have h := SimpleCycle.card_verts_eq_length γ
  rwa [SimpleCycle.verts_def γ, SimpleCycle.edges_mk, SimpleCycle.length_mk] at h

/-- Every `k`-vertex Sachs subgraph has at most `k` connected components. -/
theorem SachsSubgraph.componentCount_le [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (H : SachsSubgraph G k) : H.componentCount ≤ k := by
  rw [SachsSubgraph.componentCount_def]
  have hcyc : 3 * #H.cycles ≤ ∑ γ ∈ H.cycles, γ.length := by
    calc 3 * #H.cycles = ∑ _γ ∈ H.cycles, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ γ ∈ H.cycles, γ.length := Finset.sum_le_sum fun γ _ ↦ γ.three_le_length
  have hcard := H.card_verts_eq
  omega

/-- **Sachs' Determinant Formula**: for any finite simple graph `G` on `V` and any commutative
ring `R`,
`det(A(G)) = ∑ H ∈ G.sachsSubgraphs (Fintype.card V),
  (-1)^(Fintype.card V - H.componentCount) * 2^H.cycleComponentCount`. -/
theorem det_adjMatrix_eq_sum_sachs [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] :
    (G.adjMatrix R).det =
      ∑ H ∈ G.sachsSubgraphs (Fintype.card V),
        (-1 : R) ^ (Fintype.card V - H.componentCount) * (2 : R) ^ H.cycleComponentCount := by
  have hs := G.coeff_charpoly_adjMatrix_eq_sum_sachs R (le_refl (Fintype.card V))
  rw [Nat.sub_self] at hs
  have hpow : ∀ {n m : ℕ}, m ≤ n → (-1 : R) ^ n * (-1 : R) ^ m = (-1 : R) ^ (n - m) := by
    intro n m hmn
    have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [Matrix.det_eq_sign_charpoly_coeff, hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [← mul_assoc, hpow H.componentCount_le]

end CycleEdgeSetAndDet

/-! ### 2. Cvetković–Doob–Sachs Spectral Characterizations of Odd Girth and Girth -/

section SpectralGirth

variable [Fintype V] [DecidableEq V]

/-- The number `ω_i(G)` of `i`-vertex Sachs subgraphs of `G` with no cycle components
(equivalently, `i`-vertex matchings of `G`). -/
noncomputable def evenMatchingCount (G : SimpleGraph V) (i : ℕ) : ℕ :=
  #((G.sachsSubgraphs i).filter fun H ↦ H.cycles = ∅)

/-- Definitional unfolding of `SimpleGraph.evenMatchingCount`. -/
theorem evenMatchingCount_def (G : SimpleGraph V) (i : ℕ) :
    G.evenMatchingCount i = #((G.sachsSubgraphs i).filter fun H ↦ H.cycles = ∅) := by rfl

/-- For odd `i`, `G.evenMatchingCount i = 0`. -/
theorem evenMatchingCount_eq_zero_of_odd (G : SimpleGraph V) {i : ℕ} (hi : Odd i) :
    G.evenMatchingCount i = 0 := by
  rw [evenMatchingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro H hH
  obtain ⟨_, hc⟩ := Finset.mem_filter.mp hH
  have hsum := H.card_verts_eq
  rw [hc, Finset.sum_empty, add_zero] at hsum
  exact (Nat.not_even_iff_odd.mpr hi) ⟨#H.edges, by omega⟩

/-- The Cvetković–Doob–Sachs cycle-gap invariant `γ_i(G)` over a commutative ring `R`:
`c_i - (-1)^{i/2} ω_i` for even `i`, and `c_i` for odd `i`, where `c_i` is the `i`-th coefficient
of `(G.adjMatrix R).charpolyRev`. -/
noncomputable def sachsCycleGap (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    (i : ℕ) : R :=
  if Even i then
    (G.adjMatrix R).charpolyRev.coeff i - (-1 : R) ^ (i / 2) * (G.evenMatchingCount i : R)
  else (G.adjMatrix R).charpolyRev.coeff i

/-- Definitional unfolding of `SimpleGraph.sachsCycleGap`. -/
theorem sachsCycleGap_def (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    (i : ℕ) :
    G.sachsCycleGap R i =
      if Even i then
        (G.adjMatrix R).charpolyRev.coeff i - (-1 : R) ^ (i / 2) * (G.evenMatchingCount i : R)
      else (G.adjMatrix R).charpolyRev.coeff i := by rfl

@[simp, grind =]
theorem sachsCycleGap_of_even (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    {i : ℕ} (hi : Even i) :
    G.sachsCycleGap R i =
      (G.adjMatrix R).charpolyRev.coeff i - (-1 : R) ^ (i / 2) * (G.evenMatchingCount i : R) := by
  rw [sachsCycleGap_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

@[simp, grind =]
theorem sachsCycleGap_of_odd (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj]
    {i : ℕ} (hi : Odd i) :
    G.sachsCycleGap R i = (G.adjMatrix R).charpolyRev.coeff i := by
  rw [sachsCycleGap_def]; exact ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hi h).elim

/-- Exact Sachs-subgraph expansion of `G.sachsCycleGap R i`: it equals the signed weighted sum
over `i`-vertex Sachs subgraphs containing at least one cycle. -/
theorem sachsCycleGap_eq_sum_nonempty_cycles (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] (i : ℕ) :
    G.sachsCycleGap R i =
      ∑ H ∈ (G.sachsSubgraphs i).filter (fun H ↦ H.cycles ≠ ∅),
        (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount := by
  rw [sachsCycleGap_def, coeff_charpolyRev_adjMatrix_eq_sum_sachs,
    ← Finset.sum_filter_add_sum_filter_not (G.sachsSubgraphs i) (fun H ↦ H.cycles = ∅)]
  have hmatch : ∑ H ∈ (G.sachsSubgraphs i).filter (fun H ↦ H.cycles = ∅),
      (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount =
      if Even i then (-1 : R) ^ (i / 2) * (G.evenMatchingCount i : R) else 0 := by
    rcases Nat.even_or_odd i with hev | hodd
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
      have hconst : ∑ H ∈ (G.sachsSubgraphs i).filter (fun H ↦ H.cycles = ∅),
          (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount =
          ∑ _H ∈ (G.sachsSubgraphs i).filter (fun H ↦ H.cycles = ∅), (-1 : R) ^ (i / 2) := by
        refine Finset.sum_congr rfl fun H hH ↦ ?_
        obtain ⟨_, hce⟩ := Finset.mem_filter.mp hH
        have hsum := H.card_verts_eq
        rw [hce, Finset.sum_empty, add_zero] at hsum
        rw [SachsSubgraph.componentCount_def, SachsSubgraph.cycleComponentCount_def, hce,
          Finset.card_empty, add_zero, show #H.edges = i / 2 by omega, pow_zero, mul_one]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, evenMatchingCount_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hodd h).elim, Finset.sum_eq_zero]
      intro H hH; exfalso
      obtain ⟨_, hce⟩ := Finset.mem_filter.mp hH
      have hsum := H.card_verts_eq
      rw [hce, Finset.sum_empty, add_zero] at hsum
      exact (Nat.not_even_iff_odd.mpr hodd) ⟨#H.edges, by omega⟩
  rw [hmatch]; split_ifs <;> ring

private theorem card_cycles_ne_empty_of_minimal_length {G : SimpleGraph V} {t : ℕ}
    (hmin : ∀ H ∈ (G.sachsSubgraphs t).filter (fun H ↦ H.cycles ≠ ∅),
      ∃ γ ∈ H.cycles, t ≤ γ.length) :
    #(G.cyclesOfLength t) = #((G.sachsSubgraphs t).filter (fun H ↦ H.cycles ≠ ∅)) ∧
      ∀ H ∈ (G.sachsSubgraphs t).filter (fun H ↦ H.cycles ≠ ∅),
        H.componentCount = 1 ∧ H.cycleComponentCount = 1 := by
  have hchar : ∀ H ∈ (G.sachsSubgraphs t).filter (fun H ↦ H.cycles ≠ ∅),
      H.cycles.card = 1 ∧ H.edges = ∅ ∧
        ∃ γ ∈ G.cyclesOfLength t, ∃ hlen : γ.length = t,
          H = SachsSubgraph.ofCycleOfLength γ hlen := by
    intro H hH
    obtain ⟨γ, hγ, hge⟩ := hmin H hH
    have hsum := H.card_verts_eq
    have hcsum_le := Finset.single_le_sum (f := fun γ' : SimpleCycle G ↦ γ'.length)
      (fun _ _ ↦ Nat.zero_le _) hγ
    have hγeq : γ.length = t := by omega
    have hrest0 : ∑ γ' ∈ H.cycles.erase γ, γ'.length = 0 := by
      have := Finset.add_sum_erase H.cycles (fun γ' : SimpleCycle G ↦ γ'.length) hγ; omega
    have hc_sing : H.cycles = {γ} := Finset.ext fun γ' ↦
      ⟨fun hγ' ↦ Finset.mem_singleton.mpr (by
        by_contra hne
        have h3 := γ'.three_le_length
        have hle := Finset.single_le_sum (f := fun γ'' : SimpleCycle G ↦ γ''.length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hγ'⟩)
        omega),
       fun heq ↦ Finset.mem_singleton.mp heq ▸ hγ⟩
    have he_empty : H.edges = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨by rw [hc_sing, Finset.card_singleton], he_empty, γ,
      (mem_cyclesOfLength G t γ).mpr hγeq, hγeq, ?_⟩
    exact SachsSubgraph.ext
      (he_empty.trans (SachsSubgraph.edges_ofCycleOfLength γ hγeq).symm)
      (hc_sing.trans (SachsSubgraph.cycles_ofCycleOfLength γ hγeq).symm)
  refine ⟨Finset.card_bij
    (fun γ hγ ↦ SachsSubgraph.ofCycleOfLength γ ((mem_cyclesOfLength G t γ).mp hγ))
    (fun γ hγ ↦ Finset.mem_filter.mpr ⟨mem_sachsSubgraphs _, by
      rw [SachsSubgraph.cycles_ofCycleOfLength]; exact (Finset.singleton_nonempty _).ne_empty⟩)
    (fun γ₁ h₁ γ₂ h₂ hEq ↦ by
      have hc := congrArg SachsSubgraph.cycles hEq
      rw [SachsSubgraph.cycles_ofCycleOfLength, SachsSubgraph.cycles_ofCycleOfLength] at hc
      exact Finset.singleton_injective hc)
    (fun H hH ↦ let ⟨_, _, γ, hγ, hlen, hEq⟩ := hchar H hH
      ⟨γ, hγ, hEq.symm⟩),
    fun H hH ↦ let ⟨hc1, he0, _⟩ := hchar H hH
      ⟨by rw [SachsSubgraph.componentCount_def, he0, Finset.card_empty, zero_add, hc1],
       by rw [SachsSubgraph.cycleComponentCount_def, hc1]⟩⟩

/-- If `d` is odd and `(d : ℕ∞) < G.eoddGirth`, then `G` has no `d`-vertex Sachs subgraphs. -/
theorem sachsSubgraphs_eq_empty_of_odd_lt_eoddGirth (G : SimpleGraph V) {d : ℕ}
    (hd : Odd d) (hlt : (d : ℕ∞) < G.eoddGirth) : G.sachsSubgraphs d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H _
  obtain ⟨γ, hγ, hγodd⟩ := H.exists_odd_cycle_of_odd hd
  obtain ⟨_, w, hw, hweq⟩ := γ.exists_ofWalk_eq
  have hlen : γ.length = w.length := by rw [← hweq, SimpleCycle.length_ofWalk]
  have hle : γ.length ≤ d := by
    have h1 := Finset.single_le_sum (f := fun γ' : SimpleCycle G ↦ γ'.length)
      (fun _ _ ↦ Nat.zero_le _) hγ
    have := H.card_verts_eq
    omega
  exact not_lt_of_ge ((hw.eoddGirth_le_length (hlen ▸ hγodd)).trans
    (ENat.natCast_le_natCast.mpr (hlen ▸ hle))) hlt

/-- **Cvetković–Doob–Sachs Theorem 3.2.5 (vanishing below odd girth)**: for every odd `d` with
`(d : ℕ∞) < G.eoddGirth`, `(G.adjMatrix R).charpolyRev.coeff d = 0`. -/
theorem coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_eoddGirth (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {d : ℕ} (hd : Odd d) (hlt : (d : ℕ∞) < G.eoddGirth) :
    (G.adjMatrix R).charpolyRev.coeff d = 0 := by
  rw [coeff_charpolyRev_adjMatrix_eq_sum_sachs,
    sachsSubgraphs_eq_empty_of_odd_lt_eoddGirth G hd hlt, Finset.sum_empty]

/-- For every odd `d < G.oddGirth`, `(G.adjMatrix R).charpolyRev.coeff d = 0`. -/
theorem coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_oddGirth (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {d : ℕ} (hd : Odd d) (hlt : d < G.oddGirth) :
    (G.adjMatrix R).charpolyRev.coeff d = 0 :=
  coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_eoddGirth G R hd
    ((ENat.natCast_lt_natCast.mpr hlt).trans_le natCast_oddGirth_le_eoddGirth)

/-- If `G` is bipartite and `d` is odd, then `(G.adjMatrix R).charpolyRev.coeff d = 0`. -/
theorem coeff_charpolyRev_adjMatrix_eq_zero_of_odd_of_isBipartite {G : SimpleGraph V}
    (hG : G.IsBipartite) (R : Type*) [CommRing R] [DecidableRel G.Adj] {d : ℕ} (hd : Odd d) :
    (G.adjMatrix R).charpolyRev.coeff d = 0 :=
  coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_eoddGirth G R hd
    (by rw [eoddGirth_eq_top.mpr hG]; exact ENat.natCast_lt_top d)

/-- **Cvetković–Doob–Sachs Theorem 3.2.5 (leading odd-girth coefficient)**: when `¬ G.IsBipartite`,
`(G.adjMatrix R).charpolyRev.coeff G.oddGirth = -2 * (G.cycleCount G.oddGirth : R)`. -/
theorem coeff_charpolyRev_adjMatrix_oddGirth {G : SimpleGraph V} (hG : ¬ G.IsBipartite)
    (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    (G.adjMatrix R).charpolyRev.coeff G.oddGirth = -2 * (G.cycleCount G.oddGirth : R) :=
  G.coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount R (odd_oddGirth hG)
    fun _ hj hlt ↦ cycleCount_eq_zero_of_odd_lt_oddGirth hj hlt

/-- For a nonbipartite graph `G`, `(G.adjMatrix ℤ).charpolyRev.coeff G.oddGirth < 0`. -/
theorem coeff_charpolyRev_adjMatrix_oddGirth_neg_int {G : SimpleGraph V} (hG : ¬ G.IsBipartite)
    [DecidableRel G.Adj] : (G.adjMatrix ℤ).charpolyRev.coeff G.oddGirth < 0 := by
  rw [coeff_charpolyRev_adjMatrix_oddGirth hG ℤ]; have hpos := cycleCount_oddGirth_pos hG; omega

/-- For a nonbipartite graph `G`, `(G.adjMatrix ℝ).charpolyRev.coeff G.oddGirth < 0`. -/
theorem coeff_charpolyRev_adjMatrix_oddGirth_neg_real {G : SimpleGraph V} (hG : ¬ G.IsBipartite)
    [DecidableRel G.Adj] : (G.adjMatrix ℝ).charpolyRev.coeff G.oddGirth < 0 := by
  rw [coeff_charpolyRev_adjMatrix_oddGirth hG ℝ]
  have hpos : (0 : ℝ) < (G.cycleCount G.oddGirth : ℝ) :=
    Nat.cast_pos.mpr (cycleCount_oddGirth_pos hG)
  linarith

/-- For a nonbipartite graph `G`, `G.cycleCount G.oddGirth = -c_{oddGirth} / 2` over `ℝ`. -/
theorem cycleCount_oddGirth_eq_neg_coeff_div_two {G : SimpleGraph V} (hG : ¬ G.IsBipartite)
    [DecidableRel G.Adj] :
    (G.cycleCount G.oddGirth : ℝ) = -(G.adjMatrix ℝ).charpolyRev.coeff G.oddGirth / 2 := by
  rw [coeff_charpolyRev_adjMatrix_oddGirth hG ℝ]; ring

/-- Unified `ℕ∞` spectral characterization of odd girth: `G.eoddGirth` is the infimum of all
odd indices `d` at which `(G.adjMatrix ℝ).charpolyRev.coeff d ≠ 0`. -/
theorem eoddGirth_eq_iInf_coeff_charpolyRev_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.eoddGirth =
      ⨅ (d : ℕ) (_ : Odd d) (_ : (G.adjMatrix ℝ).charpolyRev.coeff d ≠ 0), (d : ℕ∞) := by
  by_cases hG : G.IsBipartite
  · rw [eoddGirth_eq_top.mpr hG]; symm; simp only [iInf_eq_top]
    exact fun d hd hne ↦
      (hne (coeff_charpolyRev_adjMatrix_eq_zero_of_odd_of_isBipartite hG ℝ hd)).elim
  · refine le_antisymm ?_ ?_
    · rw [le_iInf_iff]; intro d; rw [le_iInf_iff]; intro hd; rw [le_iInf_iff]; intro hne
      by_contra! hlt; exact hne (coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_eoddGirth G ℝ hd hlt)
    · rw [← natCast_oddGirth_eq_eoddGirth hG]
      exact iInf_le_of_le G.oddGirth (iInf_le_of_le (odd_oddGirth hG)
        (iInf_le_of_le (coeff_charpolyRev_adjMatrix_oddGirth_neg_real hG).ne le_rfl))

/-- For a nonbipartite graph `G`, `G.oddGirth` is the least odd `d` with
`(G.adjMatrix ℝ).charpolyRev.coeff d ≠ 0`. -/
theorem oddGirth_eq_sInf_coeff_charpolyRev_ne_zero {G : SimpleGraph V} (hG : ¬ G.IsBipartite)
    [DecidableRel G.Adj] :
    G.oddGirth = sInf {d : ℕ | Odd d ∧ (G.adjMatrix ℝ).charpolyRev.coeff d ≠ 0} := by
  have hmem : G.oddGirth ∈ {d : ℕ | Odd d ∧ (G.adjMatrix ℝ).charpolyRev.coeff d ≠ 0} :=
    ⟨odd_oddGirth hG, (coeff_charpolyRev_adjMatrix_oddGirth_neg_real hG).ne⟩
  refine le_antisymm (le_csInf ⟨G.oddGirth, hmem⟩ ?_) (Nat.sInf_le hmem)
  rintro d ⟨hd, hne⟩; by_contra! hlt
  exact hne (coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_oddGirth G ℝ hd hlt)

omit [DecidableEq V] in
/-- Every non-acyclic finite simple graph has at least one simple cycle of length `G.girth`. -/
theorem cycleCount_girth_pos {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    0 < G.cycleCount G.girth := by
  rw [cycleCount_def, Finset.card_pos]
  obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hG
  exact ⟨SimpleCycle.ofWalk w hw, (mem_cyclesOfLength G G.girth _).mpr (by simp [hlen])⟩

/-- **Cvetković–Doob–Sachs Theorem 3.2.6 (vanishing below girth)**: for every `i` with
`(i : ℕ∞) < G.egirth`, `G.sachsCycleGap R i = 0`. -/
theorem sachsCycleGap_eq_zero_of_lt_egirth (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] {i : ℕ} (hlt : (i : ℕ∞) < G.egirth) :
    G.sachsCycleGap R i = 0 := by
  rw [sachsCycleGap_eq_sum_nonempty_cycles, Finset.sum_eq_zero]; intro H hH; exfalso
  obtain ⟨_, hcne⟩ := Finset.mem_filter.mp hH
  obtain ⟨γ, hγ⟩ := Finset.ne_empty_iff_nonempty.mp hcne
  obtain ⟨_, w, hw, hweq⟩ := γ.exists_ofWalk_eq
  have hlen : γ.length = w.length := by rw [← hweq, SimpleCycle.length_ofWalk]
  have hle : γ.length ≤ i := by
    have h1 := Finset.single_le_sum (f := fun γ' : SimpleCycle G ↦ γ'.length)
      (fun _ _ ↦ Nat.zero_le _) hγ
    have := H.card_verts_eq
    omega
  exact not_lt_of_ge (hw.egirth_le_length.trans (ENat.natCast_le_natCast.mpr (hlen ▸ hle))) hlt

/-- For every `i < G.girth`, `G.sachsCycleGap R i = 0`. -/
theorem sachsCycleGap_eq_zero_of_lt_girth (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {i : ℕ} (hi : i < G.girth) :
    G.sachsCycleGap R i = 0 :=
  sachsCycleGap_eq_zero_of_lt_egirth G R
    ((ENat.natCast_lt_natCast.mpr hi).trans_le SimpleGraph.natCast_girth_le_egirth)

/-- For an acyclic graph `G`, `G.sachsCycleGap R i = 0` for all `i : ℕ`. -/
theorem sachsCycleGap_eq_zero_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] (i : ℕ) :
    G.sachsCycleGap R i = 0 :=
  sachsCycleGap_eq_zero_of_lt_egirth G R
    (by rw [SimpleGraph.egirth_eq_top.mpr hG]; exact ENat.natCast_lt_top i)

/-- **Cvetković–Doob–Sachs Theorem 3.2.6 (leading girth gap)**: for every finite simple graph `G`,
`G.sachsCycleGap R G.girth = -2 * (G.cycleCount G.girth : R)`. -/
theorem sachsCycleGap_girth (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    G.sachsCycleGap R G.girth = -2 * (G.cycleCount G.girth : R) := by
  have hbij := card_cycles_ne_empty_of_minimal_length (G := G) (t := G.girth) fun H hH ↦ by
    obtain ⟨_, hcne⟩ := Finset.mem_filter.mp hH
    obtain ⟨γ, hγ⟩ := Finset.ne_empty_iff_nonempty.mp hcne
    obtain ⟨_, w, hw, hweq⟩ := γ.exists_ofWalk_eq
    have hlen : γ.length = w.length := by rw [← hweq, SimpleCycle.length_ofWalk]
    exact ⟨γ, hγ, hlen ▸ hw.girth_le_length⟩
  rw [sachsCycleGap_eq_sum_nonempty_cycles, cycleCount_def]
  have hsum : ∑ H ∈ (G.sachsSubgraphs G.girth).filter (fun H ↦ H.cycles ≠ ∅),
      (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount =
      ∑ _H ∈ (G.sachsSubgraphs G.girth).filter (fun H ↦ H.cycles ≠ ∅), (-2 : R) :=
    Finset.sum_congr rfl fun H hH ↦ by
      obtain ⟨hw1, hc1⟩ := hbij.2 H hH; rw [hw1, hc1]; norm_num
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← hbij.1]; ring

/-- For a non-acyclic graph `G`, `G.sachsCycleGap ℤ G.girth < 0`. -/
theorem sachsCycleGap_girth_neg_int {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    [DecidableRel G.Adj] : G.sachsCycleGap ℤ G.girth < 0 := by
  rw [sachsCycleGap_girth G ℤ]; have hpos := cycleCount_girth_pos hG; omega

/-- For a non-acyclic graph `G`, `G.sachsCycleGap ℝ G.girth < 0`. -/
theorem sachsCycleGap_girth_neg_real {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    [DecidableRel G.Adj] : G.sachsCycleGap ℝ G.girth < 0 := by
  rw [sachsCycleGap_girth G ℝ]
  have hpos : (0 : ℝ) < (G.cycleCount G.girth : ℝ) := Nat.cast_pos.mpr (cycleCount_girth_pos hG)
  linarith

/-- For every finite simple graph `G`, `G.cycleCount G.girth = -G.sachsCycleGap ℝ G.girth / 2`. -/
theorem cycleCount_girth_eq_neg_sachsCycleGap_div_two (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.cycleCount G.girth : ℝ) = -G.sachsCycleGap ℝ G.girth / 2 := by
  rw [sachsCycleGap_girth G ℝ]; ring

/-- Unified `ℕ∞` spectral characterization of girth: `G.egirth` is the infimum of all `i ≥ 1` at
which `G.sachsCycleGap ℝ i ≠ 0`. -/
theorem egirth_eq_iInf_sachsCycleGap_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.egirth =
      ⨅ (i : ℕ) (_ : 1 ≤ i) (_ : G.sachsCycleGap ℝ i ≠ 0), (i : ℕ∞) := by
  by_cases hG : G.IsAcyclic
  · rw [SimpleGraph.egirth_eq_top.mpr hG]; symm; simp only [iInf_eq_top]
    exact fun i _ hne ↦ (hne (sachsCycleGap_eq_zero_of_isAcyclic hG ℝ i)).elim
  · refine le_antisymm ?_ ?_
    · rw [le_iInf_iff]; intro i; rw [le_iInf_iff]; intro _; rw [le_iInf_iff]; intro hne
      by_contra! hlt; exact hne (sachsCycleGap_eq_zero_of_lt_egirth G ℝ hlt)
    · have heg : (G.girth : ℕ∞) = G.egirth := by
        obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hG
        exact le_antisymm SimpleGraph.natCast_girth_le_egirth
          (by rw [hlen]; exact hw.egirth_le_length)
      rw [← heg]
      have h3 : 1 ≤ G.girth := by linarith [SimpleGraph.three_le_girth hG]
      exact iInf_le_of_le G.girth
        (iInf_le_of_le h3 (iInf_le_of_le (sachsCycleGap_girth_neg_real hG).ne le_rfl))

/-- For a non-acyclic graph `G`, `G.girth` is the least `i ≥ 1` with `G.sachsCycleGap ℝ i ≠ 0`. -/
theorem girth_eq_sInf_sachsCycleGap_ne_zero {G : SimpleGraph V} (hG : ¬ G.IsAcyclic)
    [DecidableRel G.Adj] :
    G.girth = sInf {i : ℕ | 1 ≤ i ∧ G.sachsCycleGap ℝ i ≠ 0} := by
  have h3 : 1 ≤ G.girth := by linarith [SimpleGraph.three_le_girth hG]
  have hmem : G.girth ∈ {i : ℕ | 1 ≤ i ∧ G.sachsCycleGap ℝ i ≠ 0} :=
    ⟨h3, (sachsCycleGap_girth_neg_real hG).ne⟩
  refine le_antisymm (le_csInf ⟨G.girth, hmem⟩ ?_) (Nat.sInf_le hmem)
  rintro i ⟨_, hne⟩; by_contra! hlt
  exact hne (sachsCycleGap_eq_zero_of_lt_girth G ℝ hlt)

end SpectralGirth

/-! ### 3. Concrete Witnesses (`K₃`, `C₄`, `C₅`) -/

section Witnesses

/-- For `K_3`, `det(A(K_3)) = 2` via Sachs' odd-girth coefficient formula. -/
theorem det_adjMatrix_completeGraph_fin_three :
    ((completeGraph (Fin 3)).adjMatrix ℝ).det = 2 := by
  have hnb : ¬ (completeGraph (Fin 3)).IsBipartite := by
    rw [← oddGirth_pos, oddGirth_top_fin_three]; decide
  have hc := coeff_charpoly_adjMatrix_oddGirth ℝ hnb
  rw [oddGirth_top_fin_three, Fintype.card_fin, Nat.sub_self,
    cycleCount_three_completeGraph_fin_three, Nat.cast_one] at hc
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, hc]
  norm_num

/-- For the bipartite `4`-cycle `C_4`, every odd-indexed coefficient of `charpolyRev` vanishes. -/
theorem coeff_charpolyRev_cycleGraph_four_odd {d : ℕ} (hd : Odd d) :
    ((cycleGraph 4).adjMatrix ℝ).charpolyRev.coeff d = 0 :=
  coeff_charpolyRev_adjMatrix_eq_zero_of_odd_of_isBipartite
    (eoddGirth_eq_top.mp eoddGirth_cycleGraph_four) ℝ hd

/-- For `C_4` (girth `4`, `1` cycle of length `4`), `sachsCycleGap ℤ 4 = -2`. -/
theorem sachsCycleGap_cycleGraph_four_four : (cycleGraph 4).sachsCycleGap ℤ 4 = -2 := by
  have hna : ¬ (cycleGraph 4).IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    intro htop; have hle := (cycleGraph.isCycle_cycle (n := 1)).egirth_le_length
    rw [htop, cycleGraph.length_cycle] at hle; exact absurd hle (by decide)
  have hg4 : (cycleGraph 4).girth = 4 := by
    have hle : (cycleGraph 4).girth ≤ 4 := by
      simpa [cycleGraph.length_cycle] using (cycleGraph.isCycle_cycle (n := 1)).girth_le_length
    have h3 : 3 ≤ (cycleGraph 4).girth := SimpleGraph.three_le_girth hna
    have hne3 : (cycleGraph 4).girth ≠ 3 := fun h3eq ↦ by
      obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
      exact (isBipartite_iff_not_exists_odd_isCycle.mp
        (eoddGirth_eq_top.mp eoddGirth_cycleGraph_four))
          ⟨_, w, hw, by rw [← hlen, h3eq]; decide⟩
    omega
  have hc4 : (cycleGraph 4).cycleCount 4 = 1 := by
    have hpos : 0 < (cycleGraph 4).cycleCount 4 := by simpa [hg4] using cycleCount_girth_pos hna
    have hle : (cycleGraph 4).cycleCount 4 ≤ 1 := by
      rw [cycleCount_def, Finset.card_le_one]; intro γ₁ h₁ γ₂ h₂
      rw [mem_cyclesOfLength] at h₁ h₂
      have heq : ∀ γ : SimpleCycle (cycleGraph 4), γ.length = 4 →
          γ.edges = (cycleGraph 4).edgeFinset := fun γ hlen ↦
        Finset.eq_of_subset_of_card_le
          (fun _ he ↦ (cycleGraph 4).mem_edgeFinset.mpr (γ.edges_subset_edgeSet he))
          (by have hcard : (cycleGraph 4).edgeFinset.card = 4 := by decide
              rw [hcard, ← SimpleCycle.length_def, hlen])
      exact SimpleCycle.ext ((heq γ₁ h₁).trans (heq γ₂ h₂).symm)
    omega
  have hg := sachsCycleGap_girth (cycleGraph 4) ℤ; rw [hg4, hc4] at hg; simpa using hg

/-- For `C_5`, the cubic coefficient vanishes and the `5`-th coefficient equals `-2`. -/
theorem coeff_charpolyRev_cycleGraph_five :
    ((cycleGraph 5).adjMatrix ℝ).charpolyRev.coeff 3 = 0 ∧
      ((cycleGraph 5).adjMatrix ℝ).charpolyRev.coeff 5 = -2 := by
  have hnb : ¬ (cycleGraph 5).IsBipartite := by
    rw [← oddGirth_pos, oddGirth_cycleGraph_five]; decide
  have hlt3 : 3 < (cycleGraph 5).oddGirth := by
    rw [oddGirth_cycleGraph_five]; decide
  have hmap : ((cycleGraph 5).adjMatrix ℤ).map (Int.castRingHom ℝ) =
      (cycleGraph 5).adjMatrix ℝ := by
    ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hrev : ((cycleGraph 5).adjMatrix ℝ).charpolyRev =
      ((cycleGraph 5).adjMatrix ℤ).charpolyRev.map (Int.castRingHom ℝ) := by
    rw [← hmap, Matrix.charpolyRev_map]
  have h3 := coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_oddGirth (cycleGraph 5) ℤ
    (by decide : Odd 3) hlt3
  have h5 := coeff_charpolyRev_adjMatrix_oddGirth hnb ℤ
  rw [oddGirth_cycleGraph_five, cycleCount_five_cycleGraph_five, Nat.cast_one, mul_one] at h5
  simp [hrev, h3, h5]

end Witnesses

end SimpleGraph
