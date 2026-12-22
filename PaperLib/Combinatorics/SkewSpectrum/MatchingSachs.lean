/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Matching Polynomials, Elementary Even Subgraphs, and the Skew Sachs Coefficient Theorem

This module develops `k`-vertex matchings, the matching polynomial `m(G, x)`, the complex identity
relating `(-i)^n m(G, ix)` to `Matrix.skewCharpolyCoeff`, even dicycles and their bridge to
`SimpleGraph.IsOddCycleGraph`, elementary even subgraphs (`SimpleGraph.ElemEvenSubgraph`),
routings, cycle signs, and the Hou–Gutman / Cavers et al. skew Sachs coefficient theorem.

## Main declarations

* `SimpleGraph.IsKMatching`, `SimpleGraph.kMatchings`, `SimpleGraph.matchingCount`,
  `SimpleGraph.matchingPoly`, `SimpleGraph.coeff_matchingPoly`,
  `SimpleGraph.neg_I_pow_mul_matchingPoly_comp_I_mul_X`,
  `SimpleGraph.charpoly_map_complex_eq_matchingPoly_iff`,
  `SimpleGraph.IsSkewAdjMatrix.charpoly_map_complex_eq_matchingPoly_iff_even`:
  `k`-vertex matchings, `m_k(G)`, `m(G, x)`, and complex substitution equivalence.
* `SimpleGraph.IsEvenDicycle`, `SimpleGraph.IsEvenDicycle.not_isOddCycleGraph`,
  `SimpleGraph.not_isOddCycleGraph_iff_exists_isEvenDicycle`:
  even dicycles and equivalence with the failure of `SimpleGraph.IsOddCycleGraph`.
* `SimpleGraph.cycleSupport`, `SimpleGraph.ElemEvenSubgraph`, `SimpleGraph.IsElemEvenSubgraph`,
  `SimpleGraph.toElemEvenSubgraph`, `SimpleGraph.ElemEvenSubgraph.cycleCount`,
  `SimpleGraph.dicycleSign`, `SimpleGraph.cycleSign`, `SimpleGraph.ElemEvenSubgraph.posCycleCount`,
  `SimpleGraph.ElemEvenSubgraph.negCycleCount`, `SimpleGraph.routings`,
  `SimpleGraph.elemEvenSubgraphs`:
  elementary even subgraphs `\mathcal{U}_k`, routings, cycle signs, and `c^+(U)`, `c^-(U)`.
* `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even`:
  skew Sachs coefficient theorem for even-indexed coefficients of a skew adjacency matrix.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

variable {V : Type*}

/-! ### `k`-Vertex Matchings and Matching Polynomial -/

section Matchings

variable [DecidableEq V]

/-- A finite set of edges `M : Finset (Sym2 V)` is a *`k`-vertex matching* of `G` if every edge in
`M` belongs to `G.edgeSet`, distinct edges in `M` are vertex-disjoint, and the union of endpoints
of edges in `M` has cardinality `k`. -/
def IsKMatching (G : SimpleGraph V) (k : ℕ) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    #(M.biUnion Sym2.toFinset) = k

/-- Definitional unfolding of `SimpleGraph.IsKMatching`. -/
theorem isKMatching_def (G : SimpleGraph V) (k : ℕ) (M : Finset (Sym2 V)) :
    G.IsKMatching k M =
      ((∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        #(M.biUnion Sym2.toFinset) = k) := rfl

/-- Characterization of `SimpleGraph.IsKMatching`. -/
theorem isKMatching_iff {G : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)} :
    G.IsKMatching k M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        #(M.biUnion Sym2.toFinset) = k := Iff.rfl

namespace IsKMatching

variable {G : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)}

/-- Every edge of a `k`-vertex matching of `G` belongs to `G.edgeSet`. -/
theorem mem_edgeSet (hM : G.IsKMatching k M) {e : Sym2 V} (he : e ∈ M) : e ∈ G.edgeSet := hM.1 e he

/-- Distinct edges of a `k`-vertex matching have disjoint endpoint sets. -/
theorem disjoint (hM : G.IsKMatching k M) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) : Disjoint e₁.toFinset e₂.toFinset :=
  hM.2.1 he₁ he₂ hne

/-- The vertices covered by a `k`-vertex matching form a set of cardinality `k`. -/
theorem card_biUnion (hM : G.IsKMatching k M) : #(M.biUnion Sym2.toFinset) = k := hM.2.2

/-- A `k`-vertex matching has exactly `k / 2` edges, i.e. `2 * #M = k`. -/
theorem two_mul_card_eq (hM : G.IsKMatching k M) : 2 * #M = k := by
  have hpd : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset :=
    fun _ he₁ _ he₂ hne ↦ hM.disjoint he₁ he₂ hne
  have htwo : ∑ e ∈ M, #e.toFinset = ∑ _e ∈ M, 2 :=
    Finset.sum_congr rfl fun e he ↦
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.mem_edgeSet he))
  rw [← hM.card_biUnion, Finset.card_biUnion hpd, htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Any `k`-vertex matching covers an even number of vertices. -/
theorem even (hM : G.IsKMatching k M) : Even k := ⟨#M, by linarith [hM.two_mul_card_eq]⟩

/-- The number of vertices covered by a matching does not exceed `Fintype.card V`. -/
theorem card_le [Fintype V] (hM : G.IsKMatching k M) : k ≤ Fintype.card V :=
  hM.card_biUnion ▸ Finset.card_le_univ _

end IsKMatching

/-- The empty edge set is the unique `0`-vertex matching of any simple graph. -/
@[simp]
theorem isKMatching_zero_iff {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    G.IsKMatching 0 M ↔ M = ∅ :=
  ⟨fun hM ↦ Finset.card_eq_zero.mp (by linarith [hM.two_mul_card_eq]), fun h ↦ h ▸
    ⟨fun _ hm ↦ (Finset.notMem_empty _ hm).elim, fun _ hm ↦ (Finset.notMem_empty _ hm).elim,
      by simp⟩⟩

/-- Positive nontrivial witness on `Fin 2`: `{s(0, 1)}` is a `2`-vertex matching of `⊤` (`K₂`). -/
theorem isKMatching_two_singleton_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsKMatching 2 {s((0 : Fin 2), 1)} :=
  ⟨fun _ he ↦ by rw [Finset.mem_singleton.mp he]; simp,
    fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim, by decide⟩

/-- Negative nontrivial witness on `Fin 2`: the empty set is not a `2`-vertex matching of `⊤`. -/
theorem not_isKMatching_two_empty : ¬ (⊤ : SimpleGraph (Fin 2)).IsKMatching 2 ∅ := fun h ↦ by
  have := h.two_mul_card_eq; simp at this

variable [Fintype V]

/-- The finite set of all `k`-vertex matchings of a finite simple graph `G`. -/
noncomputable def kMatchings (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  @Finset.filter _ (G.IsKMatching k) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SimpleGraph.kMatchings`. -/
theorem kMatchings_def (G : SimpleGraph V) (k : ℕ) :
    G.kMatchings k = @Finset.filter _ (G.IsKMatching k) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `G.kMatchings k` is equivalent to `G.IsKMatching k`. -/
@[simp, grind =]
theorem mem_kMatchings_iff {G : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)} :
    M ∈ G.kMatchings k ↔ G.IsKMatching k M := by simp [kMatchings]

/-- The number `m_k(G)` of `k`-vertex matchings of a finite simple graph `G`. -/
noncomputable def matchingCount (G : SimpleGraph V) (k : ℕ) : ℕ := #(G.kMatchings k)

/-- Definitional unfolding of `SimpleGraph.matchingCount`. -/
theorem matchingCount_def (G : SimpleGraph V) (k : ℕ) :
    G.matchingCount k = #(G.kMatchings k) := rfl

/-- Every finite simple graph has `m_0(G) = 1`. -/
@[simp]
theorem matchingCount_zero (G : SimpleGraph V) : G.matchingCount 0 = 1 := by
  rw [matchingCount_def, show G.kMatchings 0 = {∅} by ext M; simp, Finset.card_singleton]

/-- Every odd-indexed matching count vanishes: `m_k(G) = 0` when `Odd k`. -/
theorem matchingCount_eq_zero_of_odd (G : SimpleGraph V) {k : ℕ} (hk : Odd k) :
    G.matchingCount k = 0 := by
  rw [matchingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun _ hM ↦ Nat.not_even_iff_odd.mpr hk (mem_kMatchings_iff.mp hM).even

/-- Matching counts vanish above the number of vertices: `m_k(G) = 0` when `Fintype.card V < k`. -/
theorem matchingCount_eq_zero_of_gt (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card V < k) :
    G.matchingCount k = 0 := by
  rw [matchingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun _ hM ↦ absurd (mem_kMatchings_iff.mp hM).card_le (Nat.not_le_of_gt hk)

/-- The real matching polynomial
`m(G, x) = ∑_{k = 0}^{|V|} (-1)^{k / 2} m_k(G) x^{|V| - k}` of a finite simple graph `G`. -/
noncomputable def matchingPoly (G : SimpleGraph V) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    Polynomial.monomial (Fintype.card V - k) ((-1 : ℝ) ^ (k / 2) * (G.matchingCount k : ℝ))

/-- Definitional unfolding of `SimpleGraph.matchingPoly`. -/
theorem matchingPoly_def (G : SimpleGraph V) :
    G.matchingPoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.monomial (Fintype.card V - k) ((-1 : ℝ) ^ (k / 2) * (G.matchingCount k : ℝ)) :=
  rfl

/-- Coefficient extraction for `SimpleGraph.matchingPoly`, guarded against `ℕ` subtraction. -/
theorem coeff_matchingPoly (G : SimpleGraph V) (m : ℕ) :
    G.matchingPoly.coeff m =
      if m ≤ Fintype.card V then
        (-1 : ℝ) ^ ((Fintype.card V - m) / 2) * (G.matchingCount (Fintype.card V - m) : ℝ)
      else 0 := by
  rw [matchingPoly_def, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ Fintype.card V
  · simp only [hm, ↓reduceIte]
    refine (Finset.sum_eq_single (Fintype.card V - m) (fun k hk hne ↦ by
      have hk' : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [Polynomial.coeff_monomial, show Fintype.card V - k ≠ m from fun h ↦ hne (by omega)])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))).elim)).trans
      (by simp [Nat.sub_sub_self hm])
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [Polynomial.coeff_monomial, show Fintype.card V - k ≠ m by omega]

/-- Complex substitution identity for the matching polynomial:
`(-i)^n * m(G, i * x) = ∑_{k = 0}^n m_k(G) * x^{n - k}` in `ℂ[X]`. -/
theorem neg_I_pow_mul_matchingPoly_comp_I_mul_X (G : SimpleGraph V) :
    Polynomial.C (-Complex.I) ^ Fintype.card V *
        (G.matchingPoly.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X) =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (G.matchingCount k : ℂ) * Polynomial.X ^ (Fintype.card V - k) := by
  rw [matchingPoly_def, Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.map_monomial, Polynomial.monomial_comp]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
  · have hhalf : (j + j) / 2 = j := by omega
    have hcoeff : (-Complex.I) ^ Fintype.card V *
        ((-1 : ℂ) ^ j * Complex.I ^ (Fintype.card V - (j + j))) = 1 := by
      have hsplit : Fintype.card V = 2 * j + (Fintype.card V - (j + j)) := by omega
      nth_rw 1 [hsplit]; rw [pow_add, pow_mul, neg_sq, Complex.I_sq]
      rw [show (-1 : ℂ) ^ j * (-Complex.I) ^ (Fintype.card V - (j + j)) *
          ((-1 : ℂ) ^ j * Complex.I ^ (Fintype.card V - (j + j))) =
          ((-1 : ℂ) * -1) ^ j * ((-Complex.I) * Complex.I) ^ (Fintype.card V - (j + j)) by
        rw [mul_pow, mul_pow]; ring]
      simp
    have hrearr : Polynomial.C (-Complex.I) ^ Fintype.card V *
        (Polynomial.C ((algebraMap ℝ ℂ) ((-1 : ℝ) ^ j * (G.matchingCount (j + j) : ℝ))) *
          (Polynomial.C Complex.I * Polynomial.X) ^ (Fintype.card V - (j + j))) =
        Polynomial.C ((-Complex.I) ^ Fintype.card V *
          ((-1 : ℂ) ^ j * Complex.I ^ (Fintype.card V - (j + j))) *
          (G.matchingCount (j + j) : ℂ)) * Polynomial.X ^ (Fintype.card V - (j + j)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_pow]; ring
    rw [hhalf, hrearr, hcoeff, one_mul]
  · simp [G.matchingCount_eq_zero_of_odd hodd]

/-- For any real square matrix `S`, `S.charpoly` equals `(-i)^n m(G, ix)` over `ℂ[X]` if and only
if every skew characteristic polynomial coefficient `c_k(S)` (`k ≤ |V|`) equals `m_k(G)`. -/
theorem charpoly_map_complex_eq_matchingPoly_iff (G : SimpleGraph V) (S : Matrix V V ℝ) :
    S.charpoly.map (algebraMap ℝ ℂ) =
        Polynomial.C (-Complex.I) ^ Fintype.card V *
          (G.matchingPoly.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X) ↔
      ∀ k ≤ Fintype.card V, S.skewCharpolyCoeff k = (G.matchingCount k : ℝ) := by
  rw [G.neg_I_pow_mul_matchingPoly_comp_I_mul_X, S.charpoly_eq_sum_skewCharpolyCoeff,
    Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ Finset.sum_congr rfl fun k hk ↦ by
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; simp⟩
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (Fintype.card V - k)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  have hsum : ∀ (f : ℕ → ℂ), ∑ j ∈ Finset.range (Fintype.card V + 1),
      (if Fintype.card V - k = Fintype.card V - j then f j else 0) = f k := fun f ↦
    (Finset.sum_eq_single k (fun j hj hne ↦ by
      have hjle : j ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [show Fintype.card V - k ≠ Fintype.card V - j from fun heq ↦ hne (by omega)])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim)).trans (by simp)
  rw [hsum, hsum] at hcoeff; exact Complex.ofReal_inj.mp hcoeff

/-- For a skew adjacency matrix `S` of `G`, `S.charpoly` equals `(-i)^n m(G, ix)` over `ℂ[X]` if
and only if `c_k(S) = m_k(G)` for all even `k ≤ |V|`. -/
theorem IsSkewAdjMatrix.charpoly_map_complex_eq_matchingPoly_iff_even
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.charpoly.map (algebraMap ℝ ℂ) =
        Polynomial.C (-Complex.I) ^ Fintype.card V *
          (G.matchingPoly.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X) ↔
      ∀ k ≤ Fintype.card V, Even k → S.skewCharpolyCoeff k = (G.matchingCount k : ℝ) := by
  rw [G.charpoly_map_complex_eq_matchingPoly_iff S]
  refine ⟨fun h k hk _ ↦ h k hk, fun h k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact h k hk hev
  · rw [hS.skewCharpolyCoeff_eq_zero_of_odd hodd, G.matchingCount_eq_zero_of_odd hodd,
      Nat.cast_zero]

end Matchings

/-! ### Even Dicycles and Bridge to `IsOddCycleGraph` -/

section EvenDicycles

variable [Fintype V] [DecidableEq V]

/-- A permutation `c : Equiv.Perm V` is an *even dicycle* of `G` if it is a single cycle of even
length at least `4` such that every directed arc `u → c u` on its support is an edge of `G`. -/
def IsEvenDicycle (G : SimpleGraph V) (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 4 ≤ #c.supportFinset ∧ Even #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u)

/-- Definitional unfolding of `SimpleGraph.IsEvenDicycle`. -/
theorem isEvenDicycle_def (G : SimpleGraph V) (c : Equiv.Perm V) :
    G.IsEvenDicycle c =
      (c.IsCycle ∧ 4 ≤ #c.supportFinset ∧ Even #c.supportFinset ∧
          ∀ u ∈ c.supportFinset, G.Adj u (c u)) := rfl

/-- Characterization of `SimpleGraph.IsEvenDicycle`. -/
theorem isEvenDicycle_iff {G : SimpleGraph V} {c : Equiv.Perm V} :
    G.IsEvenDicycle c ↔
      c.IsCycle ∧ 4 ≤ #c.supportFinset ∧ Even #c.supportFinset ∧
          ∀ u ∈ c.supportFinset, G.Adj u (c u) := Iff.rfl

namespace IsEvenDicycle

variable {G : SimpleGraph V} {c : Equiv.Perm V}

/-- An even dicycle is a cycle permutation. -/
theorem isCycle (hc : G.IsEvenDicycle c) : c.IsCycle := hc.1

/-- An even dicycle has support of cardinality at least `4`. -/
theorem four_le_card_support (hc : G.IsEvenDicycle c) : 4 ≤ #c.supportFinset := hc.2.1

/-- An even dicycle has even support cardinality. -/
theorem even_card_support (hc : G.IsEvenDicycle c) : Even #c.supportFinset := hc.2.2.1

/-- Every vertex in the support of an even dicycle is adjacent to its image under `c`. -/
theorem adj_apply (hc : G.IsEvenDicycle c) {u : V} (hu : u ∈ c.supportFinset) : G.Adj u (c u) :=
  hc.2.2.2 u hu

/-- Reversing an even dicycle yields an even dicycle. -/
theorem inv (hc : G.IsEvenDicycle c) : G.IsEvenDicycle c⁻¹ :=
  ⟨hc.isCycle.inv, by simpa using hc.four_le_card_support,
    by simpa using hc.even_card_support, fun u hu ↦ by
      have hcu : c⁻¹ u ∈ c.supportFinset := by
        rw [← Equiv.Perm.supportFinset_inv]; exact Equiv.Perm.apply_mem_supportFinset.mpr hu
      have hadj := hc.adj_apply hcu
      rw [show c (c⁻¹ u) = u by simp] at hadj; exact hadj.symm⟩

/-- An even dicycle is distinct from its inverse (as its length is at least `4`). -/
theorem inv_ne_self (hc : G.IsEvenDicycle c) : c⁻¹ ≠ c := fun h ↦ by
  have hle : #c.supportFinset ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  linarith [hc.four_le_card_support]

/-- No vertex in the support of an even dicycle is mapped back to itself in two steps. -/
theorem apply_apply_ne_self (hc : G.IsEvenDicycle c) {u : V} (hu : u ∈ c.supportFinset) :
    c (c u) ≠ u := fun h ↦ by
  have hle : #c.supportFinset ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one <| (hc.isCycle.pow_eq_one_iff'
        (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr
      (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
  linarith [hc.four_le_card_support]

end IsEvenDicycle

/-- Positive witness on `Fin 4`: `finRotate 4` is an even dicycle of `cycleGraph 4`. -/
theorem isEvenDicycle_finRotate_four : (cycleGraph 4).IsEvenDicycle (finRotate 4) := by
  refine ⟨isCycle_finRotate, by simp [supportFinset_finRotate], ?_, fun u _ ↦ by fin_cases u <;>
      decide⟩
  simp only [supportFinset_finRotate, Nat.reduceAdd, Finset.card_univ, Fintype.card_fin]; exact
      ⟨2, rfl⟩

/-- Negative witness on `Fin 4`: the identity permutation is not an even dicycle of
`cycleGraph 4`. -/
theorem not_isEvenDicycle_one_fin_four :
    ¬ (cycleGraph 4).IsEvenDicycle (1 : Equiv.Perm (Fin 4)) := fun h ↦
  Equiv.Perm.not_isCycle_one h.isCycle

omit [Fintype V] [DecidableEq V] in
private theorem walk_support_eq_cons {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private def permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) :
    ∀ (k : ℕ) (x : V), x ∈ c.supportFinset → G.Walk x ((c ^ k) x)
  | 0, _, _ => Walk.nil
  | k + 1, x, hx => Walk.cons (hadj x hx)
      ((permWalk hadj k (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)).copy rfl
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ]))

private theorem length_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [permWalk, Walk.length_cons, Walk.length_copy, ih]

private theorem support_tail_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).support.tail = (List.range k).map (fun i ↦ (c ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.support_cons, List.tail_cons, Walk.support_copy,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    rw [walk_support_eq_cons, ih (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)]
    exact congrArg (c x :: ·) <|
      List.map_congr_left fun i _ ↦ by rw [← Equiv.Perm.mul_apply, ← pow_succ]

private theorem edges_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.supportFinset, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.supportFinset) :
    (permWalk hadj k x hx).edges =
      (List.range k).map (fun i ↦ s((c ^ i) x, (c ^ (i + 1)) x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.edges_cons, Walk.edges_copy, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [ih (c x) (Equiv.Perm.apply_mem_supportFinset.mpr hx)]
    exact congrArg (s(x, c x) :: ·) <|
      List.map_congr_left fun i _ ↦ by simp only [← Equiv.Perm.mul_apply, ← pow_succ]

/-- Every graph containing an even dicycle fails to be an odd-cycle graph. -/
theorem IsEvenDicycle.not_isOddCycleGraph {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) : ¬ G.IsOddCycleGraph := fun hodd ↦ by
  obtain ⟨u, hu⟩ :=
      Finset.card_pos.mp (by linarith [hc.four_le_card_support] : 0 < #c.supportFinset)
  have hord : orderOf c = #c.supportFinset := hc.isCycle.orderOf
  have hend : (c ^ #c.supportFinset) u = u := by
    rw [← hord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  let w : G.Walk u u := (permWalk (fun x hx ↦ hc.adj_apply hx) #c.supportFinset u hu).copy rfl hend
  have hsub : ∀ a b, a ≤ b → b < #c.supportFinset → (c ^ a) u = (c ^ b) u → a = b := by
    intro a b hab hb hEq
    have hba : (c ^ (b - a)) u = u := (c ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
    have hdvd : #c.supportFinset ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
      ((hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr hba)
    have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hinj : ∀ i < #c.supportFinset, ∀ j < #c.supportFinset, (c ^ i) u = (c ^ j) u → i = j :=
    fun i hi j hj hij ↦ (le_total i j).elim (fun h ↦ hsub i j h hj hij)
      (fun h ↦ (hsub j i h hi hij.symm).symm)
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun hnil ↦ by
      have : w.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_copy, length_permWalk] at this; linarith [hc.four_le_card_support], ?_⟩
    · rw [Walk.edges_copy, edges_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj i hi j hj h1
      · have h1' : (c ^ i) u = c ((c ^ j) u) := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h1
        have h2' : c ((c ^ i) u) = (c ^ j) u := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h2
        exact (hc.apply_apply_ne_self (Equiv.Perm.pow_apply_mem_supportFinset.mpr hu)
            (h1' ▸ h2')).elim
    · rw [Walk.support_copy, support_tail_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      exact hinj i hi j hj (c.injective (by
        simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using heq))
  exact hodd w hw_cyc (by rw [Walk.length_copy, length_permWalk]; exact hc.even_card_support)

/-- A finite simple graph fails to be an odd-cycle graph if and only if it contains an even
dicycle. -/
theorem not_isOddCycleGraph_iff_exists_isEvenDicycle (G : SimpleGraph V) :
    ¬ G.IsOddCycleGraph ↔ ∃ c : Equiv.Perm V, G.IsEvenDicycle c := by
  refine ⟨fun hnot ↦ ?_, fun ⟨_, hc⟩ ↦ hc.not_isOddCycleGraph⟩
  rw [isOddCycleGraph_def] at hnot; push Not at hnot
  obtain ⟨u, w, hw, heven⟩ := hnot
  let L : List V := w.support.tail
  have hnodup : L.Nodup := hw.support_nodup
  have hlen : L.length = w.length := by simp [L, Walk.length_support]
  have h3 : 3 ≤ L.length := hlen ▸ hw.three_le_length
  have hevL : Even L.length := hlen ▸ heven
  have h4 : 4 ≤ L.length := by rcases hevL with ⟨m, hm⟩; omega
  have hcard : #L.formPerm.supportFinset = L.length := by
    rw [List.supportFinset_formPerm_of_nodup L hnodup fun x hx ↦ by
      have : L.length = 1 := hx ▸ rfl; omega, List.toFinset_card_of_nodup hnodup]
  refine ⟨L.formPerm, List.isCycle_formPerm hnodup (by omega), hcard ▸ h4, hcard ▸ hevL, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ :=
    List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_supportFinset_iff.mp hx))
  rw [List.formPerm_apply_getElem L hnodup i hi]
  have hws : w.support = u :: L := walk_support_eq_cons w
  have hchain : (u :: L).IsChain G.Adj := hws ▸ Walk.isChain_adj_support w
  by_cases hlt : i + 1 < L.length
  · rw [show L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt from by
      congr 1; exact Nat.mod_eq_of_lt hlt]
    exact List.isChain_iff_getElem.mp hchain.tail i hlt
  · have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : L[i]'hi = u := by
      have hl := Walk.getLast_support w
      rw [show w.support.getLast (Walk.support_ne_nil w) = L.getLast hneL by
        simp [hws, List.getLast_cons hneL], List.getLast_eq_getElem] at hl
      exact (show L[i]'hi = L[L.length - 1]'(by omega) by congr 1; omega).trans hl
    rw [hlast, show L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) from by
      congr 1; rw [show i + 1 = L.length by omega, Nat.mod_self]]
    exact List.isChain_iff_getElem.mp hchain 0 (by simp; omega)

end EvenDicycles

/-! ### Elementary Even Subgraphs, Routings, and Cycle Signs -/

section ElemEvenSubgraphs

/-- Pure-data representation of an elementary even subgraph, consisting of a finset of undirected
edges (`2`-vertex components) and a finset of undirected even cycles represented as `{c, c⁻¹}`
pairs. -/
@[ext]
structure ElemEvenSubgraph (V : Type*) where
  /-- The undirected edges (`2`-vertex components) of the elementary even subgraph. -/
  edges : Finset (Sym2 V)
  /-- The undirected even cycles (pairs `s(c, c⁻¹)`) of the elementary even subgraph. -/
  cycles : Finset (Sym2 (Equiv.Perm V))

/-- The number of even cycles `c(U)` of an elementary even subgraph `U`. -/
def ElemEvenSubgraph.cycleCount (U : ElemEvenSubgraph V) : ℕ := #U.cycles

/-- Definitional unfolding of `SimpleGraph.ElemEvenSubgraph.cycleCount`. -/
theorem ElemEvenSubgraph.cycleCount_def (U : ElemEvenSubgraph V) : U.cycleCount = #U.cycles := rfl

variable [Fintype V] [DecidableEq V]

/-- Decidable equality on `SimpleGraph.ElemEvenSubgraph V` for finite vertex types with decidable
equality. -/
instance instDecidableEqElemEvenSubgraph : DecidableEq (ElemEvenSubgraph V) :=
  fun U₁ U₂ ↦ decidable_of_iff (U₁.edges = U₂.edges ∧ U₁.cycles = U₂.cycles)
    ⟨fun ⟨h1, h2⟩ ↦ ElemEvenSubgraph.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- The vertex support of an unordered pair of permutations, defined symmetrically via
`Sym2.lift`. For an undirected cycle `s(c, c⁻¹)`, this equals `c.support`. -/
def cycleSupport (C : Sym2 (Equiv.Perm V)) : Finset V :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.cycleSupport`. -/
theorem cycleSupport_def (C : Sym2 (Equiv.Perm V)) :
    cycleSupport C =
      C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩ :=
          rfl

/-- Evaluation of `SimpleGraph.cycleSupport` on an explicit pair `s(c₁, c₂)`. -/
theorem cycleSupport_mk (c₁ c₂ : Equiv.Perm V) :
    cycleSupport s(c₁, c₂) = c₁.supportFinset ∪ c₂.supportFinset := rfl

/-- For an undirected cycle pair `s(c, c⁻¹)`, `SimpleGraph.cycleSupport` equals `c.support`. -/
@[simp]
theorem cycleSupport_pair_inv (c : Equiv.Perm V) : cycleSupport s(c, c⁻¹) = c.supportFinset := by
  simp [cycleSupport_mk, Equiv.Perm.supportFinset_inv]

/-- Predicate characterizing when `U : ElemEvenSubgraph V` is an elementary even subgraph of `G`
covering `k` vertices: its edges belong to `G`, its cycles are undirected even cycles `s(c, c⁻¹)`
of `G`, all components are pairwise vertex-disjoint, and the total covered vertex count is `k`. -/
def IsElemEvenSubgraph (G : SimpleGraph V) (k : ℕ) (U : ElemEvenSubgraph V) : Prop :=
  (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧ (∀ C ∈ U.cycles, ∃ c, G.IsEvenDicycle c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
      Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
    #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport) = k

/-- Definitional unfolding of `SimpleGraph.IsElemEvenSubgraph`. -/
theorem isElemEvenSubgraph_def (G : SimpleGraph V) (k : ℕ) (U : ElemEvenSubgraph V) :
    G.IsElemEvenSubgraph k U =
      ((∀ e ∈ U.edges, e ∈ G.edgeSet) ∧ (∀ C ∈ U.cycles, ∃ c, G.IsEvenDicycle c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
          Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
        #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport) = k) := rfl

/-- Characterization of `SimpleGraph.IsElemEvenSubgraph`. -/
theorem isElemEvenSubgraph_iff {G : SimpleGraph V} {k : ℕ} {U : ElemEvenSubgraph V} :
    G.IsElemEvenSubgraph k U ↔
      (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧ (∀ C ∈ U.cycles, ∃ c, G.IsEvenDicycle c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
          Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
        #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport) = k := Iff.rfl

/-- Extract the underlying elementary even subgraph of a permutation `σ`, sending its `2`-cycles
to undirected edges and its cycles of length `≥ 4` to undirected pairs `s(c, c⁻¹)`. -/
def toElemEvenSubgraph (σ : Equiv.Perm V) : ElemEvenSubgraph V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
    (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u)))
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 4 ≤ #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.toElemEvenSubgraph`. -/
theorem toElemEvenSubgraph_def (σ : Equiv.Perm V) :
    toElemEvenSubgraph σ =
      ⟨(σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
        (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u))),
       (σ.cycleFactorsFinset.filter (fun c ↦ 4 ≤
           #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))⟩ := rfl

/-- The sign product `∏ u ∈ c.support, S u (c u)` of a matrix `S` along a directed cycle `c`. -/
def dicycleSign (S : Matrix V V ℝ) (c : Equiv.Perm V) : ℝ := ∏ u ∈ c.supportFinset, S u (c u)

/-- Definitional unfolding of `SimpleGraph.dicycleSign`. -/
theorem dicycleSign_def (S : Matrix V V ℝ) (c : Equiv.Perm V) :
    dicycleSign S c = ∏ u ∈ c.supportFinset, S u (c u) := rfl

/-- Product formula for `SimpleGraph.dicycleSign`. -/
theorem dicycleSign_eq_prod (S : Matrix V V ℝ) (c : Equiv.Perm V) :
    dicycleSign S c = ∏ u ∈ c.supportFinset, S u (c u) := rfl

/-- For a skew-symmetric matrix (`Sᵀ = -S`), reversing a permutation multiplies its dicycle sign by
`(-1) ^ #c.support`. -/
theorem dicycleSign_inv_of_transpose_eq_neg {S : Matrix V V ℝ} (hS : Sᵀ = -S) (c : Equiv.Perm V) :
    dicycleSign S c⁻¹ = (-1 : ℝ) ^ #c.supportFinset * dicycleSign S c := by
  have hsymm : ∀ i j, S j i = -S i j := fun i j ↦ by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  rw [dicycleSign_eq_prod, dicycleSign_eq_prod, Equiv.Perm.supportFinset_inv,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine (Finset.prod_nbij (fun v ↦ c v) (fun _ hv ↦ Equiv.Perm.apply_mem_supportFinset.mpr hv)
    (fun _ _ _ _ h ↦ c.injective h)
    (fun u hu ↦ ⟨c⁻¹ u, by
      rw [← Equiv.Perm.supportFinset_inv] at hu ⊢
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu, by simp⟩)
    (fun v _ ↦ by simp [hsymm v (c v)])).symm

/-- For a skew adjacency matrix `S` of `G`, every permutation whose arcs lie in `G` has dicycle
sign in `{1, -1}`. -/
theorem dicycleSign_eq_one_or_neg_one {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {c : Equiv.Perm V} (hc : ∀ u ∈ c.supportFinset, G.Adj u (c u)) :
    dicycleSign S c = 1 ∨ dicycleSign S c = -1 := by
  rw [dicycleSign_eq_prod]; refine sq_eq_one_iff.mp ?_; rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun u hu ↦ by
    rcases hS.eq_one_or_neg_one_of_adj (hc u hu) with h | h <;> simp [h]

/-- Symmetric cycle sign of an unordered pair of permutations `C : Sym2 (Equiv.Perm V)` relative to
`S`, defined as the average of the two dicycle signs. For a skew-symmetric matrix `S` and an even
cycle `c`, this coincides with `dicycleSign S c`. -/
noncomputable def cycleSign (S : Matrix V V ℝ) (C : Sym2 (Equiv.Perm V)) : ℝ :=
  C.lift ⟨fun c₁ c₂ ↦ (dicycleSign S c₁ + dicycleSign S c₂) / 2, fun _ _ ↦ by ring⟩

/-- Definitional unfolding of `SimpleGraph.cycleSign`. -/
theorem cycleSign_def (S : Matrix V V ℝ) (C : Sym2 (Equiv.Perm V)) :
    cycleSign S C =
      C.lift ⟨fun c₁ c₂ ↦ (dicycleSign S c₁ + dicycleSign S c₂) / 2, fun _ _ ↦ by ring⟩ := rfl

/-- Evaluation of `SimpleGraph.cycleSign` on an explicit pair `s(c₁, c₂)`. -/
theorem cycleSign_mk (S : Matrix V V ℝ) (c₁ c₂ : Equiv.Perm V) :
    cycleSign S s(c₁, c₂) = (dicycleSign S c₁ + dicycleSign S c₂) / 2 := rfl

/-- For a skew-symmetric matrix `Sᵀ = -S` and any permutation `c` with even support cardinality,
`cycleSign S s(c, c⁻¹) = dicycleSign S c`. -/
theorem cycleSign_pair_inv {S : Matrix V V ℝ} (hS : Sᵀ = -S) {c : Equiv.Perm V}
    (heven : Even #c.supportFinset) : cycleSign S s(c, c⁻¹) = dicycleSign S c := by
  rw [cycleSign_mk, dicycleSign_inv_of_transpose_eq_neg hS c, heven.neg_one_pow, one_mul]; ring

/-- For a skew adjacency matrix `S` and an even dicycle `c` of `G`, the undirected cycle sign
`cycleSign S s(c, c⁻¹)` equals `1` or `-1`. -/
theorem cycleSign_eq_one_or_neg_one {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {c : Equiv.Perm V} (hc : G.IsEvenDicycle c) :
    cycleSign S s(c, c⁻¹) = 1 ∨ cycleSign S s(c, c⁻¹) = -1 := by
  rw [cycleSign_pair_inv hS.transpose_eq_neg hc.even_card_support]
  exact dicycleSign_eq_one_or_neg_one hS (fun u hu ↦ hc.adj_apply hu)

/-- The number `c^+(U)` of positively oriented even cycles of `U` relative to `S`. -/
noncomputable def ElemEvenSubgraph.posCycleCount (S : Matrix V V ℝ) (U : ElemEvenSubgraph V) : ℕ :=
  #(@Finset.filter _ (fun C ↦ cycleSign S C = 1) (Classical.decPred _) U.cycles)

/-- Definitional unfolding of `SimpleGraph.ElemEvenSubgraph.posCycleCount`. -/
theorem ElemEvenSubgraph.posCycleCount_def (S : Matrix V V ℝ) (U : ElemEvenSubgraph V) :
    U.posCycleCount S =
      #(@Finset.filter _ (fun C ↦ cycleSign S C = 1) (Classical.decPred _) U.cycles) := rfl

/-- The number `c^-(U)` of negatively oriented even cycles of `U` relative to `S`. -/
noncomputable def ElemEvenSubgraph.negCycleCount (S : Matrix V V ℝ) (U : ElemEvenSubgraph V) : ℕ :=
  #(@Finset.filter _ (fun C ↦ cycleSign S C = -1) (Classical.decPred _) U.cycles)

/-- Definitional unfolding of `SimpleGraph.ElemEvenSubgraph.negCycleCount`. -/
theorem ElemEvenSubgraph.negCycleCount_def (S : Matrix V V ℝ) (U : ElemEvenSubgraph V) :
    U.negCycleCount S =
      #(@Finset.filter _ (fun C ↦ cycleSign S C = -1) (Classical.decPred _) U.cycles) := rfl

/-- For every valid elementary even subgraph `U` and skew adjacency matrix `S`,
`c^+(U) + c^-(U) = c(U)`. -/
theorem ElemEvenSubgraph.posCycleCount_add_negCycleCount {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {k : ℕ} {U : ElemEvenSubgraph V} (hU : G.IsElemEvenSubgraph k U) :
    U.posCycleCount S + U.negCycleCount S = U.cycleCount := by
  classical
  rw [posCycleCount_def, negCycleCount_def, cycleCount_def]
  have h1 : #(@Finset.filter _ (fun C ↦ cycleSign S C = -1) (Classical.decPred _) U.cycles) =
      #(U.cycles.filter (fun C ↦ ¬ cycleSign S C = 1)) := by
    congr 1; ext C; simp only [Finset.mem_filter, and_congr_right_iff]
    intro hC; obtain ⟨c, hc, rfl⟩ := hU.2.1 C hC
    rcases cycleSign_eq_one_or_neg_one hS hc with h | h <;> (rw [h]; norm_num)
  rw [h1]; exact Finset.card_filter_add_card_filter_not (fun C ↦ cycleSign S C = 1)

/-- The finite set of *routings* of `k`-vertex elementary even subgraphs of `G`: permutations of
support size `k` whose arcs all lie in `G` and whose cycle factors all have even length. -/
noncomputable def routings (G : SimpleGraph V) (k : ℕ) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
    (∀ u ∈ σ.supportFinset, G.Adj u (σ u)) ∧ (∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SimpleGraph.routings`. -/
theorem routings_def (G : SimpleGraph V) (k : ℕ) :
    G.routings k = @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
      (∀ u ∈ σ.supportFinset, G.Adj u (σ u)) ∧ (∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset))
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `SimpleGraph.routings`. -/
@[simp, grind =]
theorem mem_routings_iff {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V} :
    σ ∈ G.routings k ↔ #σ.supportFinset = k ∧ (∀ u ∈ σ.supportFinset, G.Adj u (σ u)) ∧
      (∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset) := by simp [routings]

/-- The finite set `\mathcal{U}_k` of all `k`-vertex elementary even subgraphs of `G`. -/
noncomputable def elemEvenSubgraphs (G : SimpleGraph V) (k : ℕ) : Finset (ElemEvenSubgraph V) :=
  (G.routings k).image toElemEvenSubgraph

/-- Definitional unfolding of `SimpleGraph.elemEvenSubgraphs`. -/
theorem elemEvenSubgraphs_def (G : SimpleGraph V) (k : ℕ) :
    G.elemEvenSubgraphs k = (G.routings k).image toElemEvenSubgraph := rfl

/-! #### Internal Bridge Helpers Between Permutations and `ElemEvenSubgraph` -/

private def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private theorem sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
private theorem not_disjoint_self_of_pos {s : Finset V} (h : 0 < #s) : ¬ Disjoint s s := fun hd ↦
  let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
private theorem isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private theorem support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).supportFinset = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.supportFinset_swap
        (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private theorem card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    #(swapOfEdge e).supportFinset = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private theorem adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).supportFinset) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapOfEdge, Sym2.lift_mk, Equiv.Perm.supportFinset_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapOfEdge] using hab
    · rw [Finset.mem_singleton.mp h]; simpa [swapOfEdge] using hab.symm) e he hu

private theorem isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : #c.supportFinset = 2) {u : V} (hu : u ∈ c.supportFinset) : c = Equiv.swap u (c u) := by
  have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
  exact hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_supportFinset_iff.mp hu)
    (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) u)

private theorem mem_toElemEvenSubgraph_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (toElemEvenSubgraph σ).edges ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toElemEvenSubgraph, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.supportFinset_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  rintro ⟨c, ⟨hm, h2⟩, u, hu, rfl⟩
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm, ?_⟩
  change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
  rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]

private theorem mem_toElemEvenSubgraph_cycles_iff {σ : Equiv.Perm V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ (toElemEvenSubgraph σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 4 ≤ #c.supportFinset ∧ C = s(c, c⁻¹) := by
  simp only [toElemEvenSubgraph, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h4⟩, hEq⟩ ↦ ⟨c, hm, h4, hEq.symm⟩,
    fun ⟨c, hm, h4, hEq⟩ ↦ ⟨c, ⟨hm, h4⟩, hEq.symm⟩⟩

private theorem isElemEvenSubgraph_toElemEvenSubgraph {G : SimpleGraph V} {k : ℕ}
    {σ : Equiv.Perm V} (hσ : σ ∈ G.routings k) :
    G.IsElemEvenSubgraph k (toElemEvenSubgraph σ) := by
  obtain ⟨hcard, hadj, heven⟩ := mem_routings_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.supportFinset, G.Adj u (c u) :=
      fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toElemEvenSubgraph_edges_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨c, hm, h4, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC
    exact ⟨c, ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1, h4, heven c hm, hcadj c hm⟩, rfl⟩
  · obtain ⟨h1, hm₁⟩ := mem_toElemEvenSubgraph_edges_iff.mp he₁
    obtain ⟨h2, hm₂⟩ := mem_toElemEvenSubgraph_edges_iff.mp he₂
    rw [← support_swapOfEdge h1, ← support_swapOfEdge h2]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne <| sym2_eq_of_toFinset_eq <| by
      rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]).disjoint_supportFinset
  · obtain ⟨c₁, hm₁, _, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC₁
    obtain ⟨c₂, hm₂, _, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC₂
    rw [cycleSupport_pair_inv, cycleSupport_pair_inv]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (by rw [hEq])).disjoint_supportFinset
  · obtain ⟨hnd, hme⟩ := mem_toElemEvenSubgraph_edges_iff.mp he
    obtain ⟨c, hmc, h4, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC
    rw [← support_swapOfEdge hnd, cycleSupport_pair_inv]
    exact (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapOfEdge hnd; rw [hEq] at this; omega).disjoint_supportFinset
  · rw [← hcard]; congr 1; ext u
    rw [Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    · rintro (⟨e, he, hu⟩ | ⟨C, hC, hu⟩)
      · obtain ⟨hnd, hme⟩ := mem_toElemEvenSubgraph_edges_iff.mp he
        exact ⟨swapOfEdge e, hme, by rwa [support_swapOfEdge hnd]⟩
      · obtain ⟨c, hmc, _, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC
        exact ⟨c, hmc, by rwa [cycleSupport_pair_inv] at hu⟩
    · have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1
      have h2le := hc_cyc.two_le_card_supportFinset; rcases heven c hmc with ⟨m, hm⟩
      by_cases h2 : #c.supportFinset = 2
      · refine Or.inl ⟨s(u, c u), mem_toElemEvenSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using
            (Equiv.Perm.mem_supportFinset_iff.mp hu).symm, ?_⟩, by simp⟩
        change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
        rwa [← isCycle_eq_swap_of_card_two hc_cyc h2 hu]
      · exact Or.inr ⟨s(c, c⁻¹), mem_toElemEvenSubgraph_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
          by simpa [cycleSupport_pair_inv] using hu⟩

private theorem exists_routing_of_subset {G : SimpleGraph V} {k : ℕ} {U : ElemEvenSubgraph V}
    (hU : G.IsElemEvenSubgraph k U) (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ U.cycles, G.IsEvenDicycle (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ G.routings k,
      σ.cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image orient ∧
        toElemEvenSubgraph σ = U := by
  classical
  let s : Finset (Equiv.Perm V) := U.edges.image swapOfEdge ∪ U.cycles.image orient
  have hnd : ∀ e ∈ U.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hU.1 e he)
  have hsw : ∀ e ∈ U.edges, (swapOfEdge e).supportFinset = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ C ∈ U.cycles, (orient C).supportFinset = cycleSupport C := fun C hC ↦ by
    conv_rhs => rw [(horient C hC).2]
    exact (cycleSupport_pair_inv (orient C)).symm
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact isCycle_swapOfEdge (hnd e he)
    · exact (horient C hC).1.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact hU.2.2.1 he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]; exact hU.2.2.2.2.1 he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]; exact (hU.2.2.2.2.1 he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]; exact hU.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.supportFinset = U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport := by
    ext u; rw [Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset, hcf]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_routings_iff.mpr ⟨by rw [hsupp, hU.2.2.2.2.2], fun u hu ↦ ?_, fun c hc ↦ ?_⟩,
    hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ :=
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]
    rw [hcf] at hc; simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact adj_swapOfEdge (hU.1 e he) huc
    · exact (horient C hC).1.adj_apply huc
  · rw [hcf] at hc; simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · rw [card_support_swapOfEdge (hnd e he)]; exact ⟨1, rfl⟩
    · exact (horient C hC).1.even_card_support
  · ext e
    · rw [mem_toElemEvenSubgraph_edges_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapOfEdge he_nd])) ▸ he'
      · have h2 := card_support_swapOfEdge he_nd
        rw [← hEq] at h2; linarith [(horient C hC).1.four_le_card_support]
    · rw [mem_toElemEvenSubgraph_cycles_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.four_le_card_support, (horient e hC).2⟩⟩
      rintro ⟨c, (⟨e', he', rfl⟩ | ⟨C', hC', rfl⟩), h4, rfl⟩
      · have h2 := card_support_swapOfEdge (hnd e' he'); omega
      · rwa [← (horient C' hC').2]

/-- Membership in `G.elemEvenSubgraphs k` is equivalent to `G.IsElemEvenSubgraph k`. -/
@[simp, grind =]
theorem mem_elemEvenSubgraphs_iff {G : SimpleGraph V} {k : ℕ} {U : ElemEvenSubgraph V} :
    U ∈ G.elemEvenSubgraphs k ↔ G.IsElemEvenSubgraph k U := by
  rw [elemEvenSubgraphs_def, Finset.mem_image]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ isElemEvenSubgraph_toElemEvenSubgraph hσ, fun hU ↦ ?_⟩
  classical
  let orient : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  obtain ⟨σ, hσ, _, hto⟩ := exists_routing_of_subset hU orient fun C hC ↦ by
    simp only [orient, hC, ↓reduceDIte]; exact (hU.2.1 C hC).choose_spec
  exact ⟨σ, hσ, hto⟩

/-- Positive witness on `Fin 4`: the single `4`-cycle of `cycleGraph 4` is a `4`-vertex elementary
even subgraph of `cycleGraph 4`. -/
theorem isElemEvenSubgraph_four_cycle_fin_four :
    (cycleGraph 4).IsElemEvenSubgraph 4 ⟨∅, {s(finRotate 4, (finRotate 4)⁻¹)}⟩ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun C hC ↦ ⟨finRotate 4, isEvenDicycle_finRotate_four, Finset.mem_singleton.mp hC⟩,
    fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [supportFinset_finRotate]⟩

/-- Negative witness on `Fin 4`: the empty elementary subgraph does not cover `4` vertices. -/
theorem not_isElemEvenSubgraph_four_empty_fin_four :
    ¬ (cycleGraph 4).IsElemEvenSubgraph 4 ⟨∅, ∅⟩ := fun h ↦ by
  have := h.2.2.2.2.2; simp at this

end ElemEvenSubgraphs

/-! ### Hou–Gutman / Cavers et al. Skew Sachs Coefficient Theorem -/

section SachsTheorem

variable [Fintype V] [DecidableEq V]

private noncomputable def validPerms (G : SimpleGraph V) (k : ℕ) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
      ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

private theorem mem_validPerms_iff {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V} :
    σ ∈ validPerms G k ↔ #σ.supportFinset = k ∧ ∀ u ∈ σ.supportFinset, G.Adj u (σ u) := by
        simp [validPerms]

private def permWeight (S : Matrix V V ℝ) (σ : Equiv.Perm V) : ℝ :=
  (Equiv.Perm.sign σ : ℝ) * ∏ u ∈ σ.supportFinset, S u (σ u)

private theorem support_eq_biUnion_cycleFactorsFinset (σ : Equiv.Perm V) :
    σ.supportFinset = σ.cycleFactorsFinset.biUnion Equiv.Perm.supportFinset :=
  Finset.ext fun _ ↦ by
    rw [Finset.mem_biUnion,
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]

private theorem permWeight_eq_prod_cycleFactorsFinset (S : Matrix V V ℝ) (σ : Equiv.Perm V) :
    permWeight S σ =
      ∏ c ∈ σ.cycleFactorsFinset, ((Equiv.Perm.sign c : ℝ) * dicycleSign S c) := by
  rw [permWeight, Finset.prod_mul_distrib]; congr 1
  · let φ : Equiv.Perm V →* ℝ :=
      ((Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1; simpa [φ] using h1.symm
  · rw [support_eq_biUnion_cycleFactorsFinset σ, Finset.prod_biUnion fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_supportFinset]
    exact Finset.prod_congr rfl fun c hc ↦ Finset.prod_congr rfl fun u hu ↦ by
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]

private theorem sum_minors_eq_sum_validPerms {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (k : ℕ) :
    ∑ s ∈ Finset.univ.powersetCard k,
        (S.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ ∈ validPerms G k, permWeight S σ := by
  classical
  have hsingle : ∀ s ∈ Finset.univ.powersetCard k,
      (S.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (validPerms G k).filter (fun σ ↦ σ.supportFinset = s), permWeight S σ := fun s hs ↦ by
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]; simp only [transpose_apply, submatrix_apply]
    let T : Finset (Equiv.Perm s) := Finset.univ.filter fun τ ↦ ∀ x : s, G.Adj x.val (τ x).val
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.supportFinset = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_supportFinset_iff]; by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, (G.ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    have hrestrict : ∑ τ : Equiv.Perm s, Equiv.Perm.sign τ • ∏ x : s, S x.val (τ x).val =
        ∑ τ ∈ T, (Equiv.Perm.sign τ : ℝ) * ∏ x : s, S x.val (τ x).val := by
      rw [Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      · intro τ _ hnot
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨x, hx⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (hS.eq_zero_of_not_adj hx), mul_zero]
    rw [hrestrict]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_validPerms_iff.mpr ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by
          rw [hsupp_of τ hτ] at hu; rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
          exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] using
          congrFun (congrArg DFunLike.coe hEq) x.val)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_supportFinset],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_validPerms_iff.mp hval).2 x.val
                (hsuppσ ▸ x.property)⟩), Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_supportFinset_iff.mp (hsuppσ ▸ hx)).symm)
      (fun τ hτ ↦ by
        rw [permWeight, Equiv.Perm.sign_ofSubtype, hsupp_of τ hτ, ← Finset.prod_coe_sort s]
        exact congrArg _ <| Finset.prod_congr rfl fun x _ ↦ by
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.property])
  rw [Finset.sum_congr rfl hsingle]
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_validPerms_iff.mp hσ).1⟩) _

private theorem cycleFactorsFinset_reverseCycleFactor {σ c₀ : Equiv.Perm V}
    (hc : c₀ ∈ σ.cycleFactorsFinset) :
    (c₀⁻¹ * c₀⁻¹ * σ).cycleFactorsFinset = insert c₀⁻¹ (σ.cycleFactorsFinset.erase c₀) ∧
      c₀⁻¹ ∉ σ.cycleFactorsFinset.erase c₀ := by
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hnotMem : c₀⁻¹ ∉ σ.cycleFactorsFinset.erase c₀ := fun hm ↦ by
    obtain ⟨hne, hmc⟩ := Finset.mem_erase.mp hm
    have hd := (hdisj hmc hc hne).disjoint_supportFinset; rw [Equiv.Perm.supportFinset_inv] at hd
    exact not_disjoint_self_of_pos (by linarith [hc_cyc.two_le_card_supportFinset]) hd
  let s' := insert c₀⁻¹ (σ.cycleFactorsFinset.erase c₀)
  have hs'_cyc : ∀ c ∈ s', c.IsCycle := fun c hcm ↦ (Finset.mem_insert.mp hcm).elim
    (fun h ↦ h ▸ hc_cyc.inv)
    (fun hm ↦ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_of_mem_erase hm)).1)
  have hs'_disj : (s' : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun a ha b hb hne ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact (hdisj hc (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm).inv_left
    · exact (hdisj (Finset.mem_of_mem_erase ha') hc (Finset.ne_of_mem_erase ha')).inv_right
    · exact hdisj (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hne
  let P := (σ.cycleFactorsFinset.erase c₀).noncommProd id
    ((Equiv.Perm.cycleFactorsFinset_mem_commute σ).mono (Finset.erase_subset _ _))
  let t : Finset (Equiv.Perm V) := insert c₀ (σ.cycleFactorsFinset.erase c₀)
  have ht : t = σ.cycleFactorsFinset := Finset.insert_erase hc
  have hcomm_ins : (t : Set (Equiv.Perm V)).Pairwise Commute :=
    ht ▸ Equiv.Perm.cycleFactorsFinset_mem_commute σ
  have hprod_σ : c₀ * P = σ :=
    (Finset.noncommProd_insert_of_notMem _ c₀ id hcomm_ins (Finset.notMem_erase c₀ _)).symm.trans
      ((Finset.noncommProd_congr ht (fun _ _ ↦ rfl) hcomm_ins).trans
        (Equiv.Perm.cycleFactorsFinset_noncommProd σ))
  have hprod_s' : s'.noncommProd id (hs'_disj.mono' fun _ _ h ↦ h.commute) = c₀⁻¹ * c₀⁻¹ * σ := by
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnotMem]
    change c₀⁻¹ * P = c₀⁻¹ * c₀⁻¹ * σ; rw [← hprod_σ]; group
  exact ⟨Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hs'_cyc, hs'_disj, hprod_s'⟩, hnotMem⟩

private theorem cycleOf_eq_of_mem_cycleFactorsFinset {σ c : Equiv.Perm V}
    (hc : c ∈ σ.cycleFactorsFinset) {v : V} (hv : v ∈ c.supportFinset) : σ.cycleOf v = c := by
  have hvσ : v ∈ σ.supportFinset := Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc hv
  by_contra hne
  exact Finset.disjoint_left.mp (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
    (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hvσ) hc hne).disjoint_supportFinset
    (Equiv.Perm.mem_supportFinset_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hvσ⟩) hv

private theorem biUnion_support_insert_inv_erase {F : Finset (Equiv.Perm V)} {c₀ : Equiv.Perm V}
    (hc₀ : c₀ ∈ F) (p : ℕ → Prop) [DecidablePred (fun c : Equiv.Perm V ↦ p #c.supportFinset)] :
    ((insert c₀⁻¹ (F.erase c₀)).filter
        (fun c ↦ p #c.supportFinset)).biUnion Equiv.Perm.supportFinset =
      (F.filter (fun c ↦ p #c.supportFinset)).biUnion Equiv.Perm.supportFinset := by
  ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, fun ⟨c, ⟨hc', hp⟩, hu⟩ ↦ ?_⟩
  · rintro ⟨c, ⟨rfl | ⟨_, hc'⟩, hp⟩, hu⟩
    · exact ⟨c₀, ⟨hc₀, by simpa [Equiv.Perm.supportFinset_inv] using hp⟩,
        by simpa [Equiv.Perm.supportFinset_inv] using hu⟩
    · exact ⟨c, ⟨hc', hp⟩, hu⟩
  · by_cases heq : c = c₀
    · rcases heq with rfl
      exact ⟨c⁻¹, ⟨Or.inl rfl, by simpa [Equiv.Perm.supportFinset_inv] using hp⟩,
        by simpa [Equiv.Perm.supportFinset_inv] using hu⟩
    · exact ⟨c, ⟨Or.inr ⟨heq, hc'⟩, hp⟩, hu⟩

private theorem sum_oddCyclePerms_eq_zero {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (k : ℕ) :
    ∑ σ ∈ (validPerms G k).filter (fun σ ↦ ∃ c ∈ σ.cycleFactorsFinset, Odd #c.supportFinset),
        permWeight S σ = 0 := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let oddPerms := (validPerms G k).filter (fun σ ↦ ∃ c ∈ σ.cycleFactorsFinset, Odd #c.supportFinset)
  let oddVerts : Equiv.Perm V → Finset V := fun σ ↦
    (σ.cycleFactorsFinset.filter (fun c ↦ Odd #c.supportFinset)).biUnion Equiv.Perm.supportFinset
  have hne : ∀ σ ∈ oddPerms, (oddVerts σ).Nonempty := fun σ hσ ↦ by
    obtain ⟨c, hc, hodd⟩ := (Finset.mem_filter.mp hσ).2
    have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_supportFinset
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
    exact ⟨u, Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hodd⟩, hu⟩⟩
  let pick : Equiv.Perm V → Equiv.Perm V := fun σ ↦
    if h : (oddVerts σ).Nonempty then σ.cycleOf ((oddVerts σ).min' h) else 1
  have hpick : ∀ σ (hσ : σ ∈ oddPerms), pick σ ∈ σ.cycleFactorsFinset ∧
      Odd #(pick σ).supportFinset ∧
      (oddVerts σ).min' (hne σ hσ) ∈ (pick σ).supportFinset := fun σ hσ ↦ by
    obtain ⟨c, hcf, hv⟩ := Finset.mem_biUnion.mp (Finset.min'_mem _ (hne σ hσ))
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hcf
    have heq : pick σ = c := by
      simp only [pick, hne σ hσ, ↓reduceDIte]; exact cycleOf_eq_of_mem_cycleFactorsFinset hm hv
    exact ⟨heq ▸ hm, heq ▸ ho, heq ▸ hv⟩
  let rev : Equiv.Perm V → Equiv.Perm V := fun σ ↦ (pick σ)⁻¹ * (pick σ)⁻¹ * σ
  have hrev_mem : ∀ σ ∈ oddPerms, rev σ ∈ oddPerms := fun σ hσ ↦ by
    obtain ⟨hc_mem, hc_odd, _⟩ := hpick σ hσ
    obtain ⟨hcard, hadj⟩ := mem_validPerms_iff.mp (Finset.mem_filter.mp hσ).1
    have hcf := (cycleFactorsFinset_reverseCycleFactor hc_mem).1
    have hsupp : (rev σ).supportFinset = σ.supportFinset := by
      have h1 := biUnion_support_insert_inv_erase hc_mem (fun _ ↦ True)
      simp only [Finset.filter_true] at h1
      rw [support_eq_biUnion_cycleFactorsFinset (rev σ), support_eq_biUnion_cycleFactorsFinset σ,
        show rev σ = _ from rfl, hcf, h1]
    refine Finset.mem_filter.mpr ⟨mem_validPerms_iff.mpr ⟨by rw [hsupp, hcard], fun u hu ↦ ?_⟩,
      ⟨(pick σ)⁻¹, by rw [show rev σ = _ from rfl, hcf]; exact Finset.mem_insert_self _ _,
        by simpa [Equiv.Perm.supportFinset_inv] using hc_odd⟩⟩
    obtain ⟨c, hc, huc⟩ :=
        Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc, show rev σ = _ from rfl, hcf] at *
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · have hcu : (pick σ)⁻¹ u ∈ (pick σ).supportFinset := by
        rw [← Equiv.Perm.supportFinset_inv]; exact Equiv.Perm.apply_mem_supportFinset.mpr huc
      have h1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 _ hcu
      have h2 := hadj _ (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc_mem hcu)
      rw [← h1, show pick σ ((pick σ)⁻¹ u) = u by simp] at h2; exact h2.symm
    · have hc'' := Finset.mem_of_mem_erase hc'
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'').2 u huc]
      exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc'' huc)
  have hrev_inv : ∀ σ ∈ oddPerms, rev (rev σ) = σ := fun σ hσ ↦ by
    obtain ⟨hc_mem, _, _⟩ := hpick σ hσ
    have hmin : (oddVerts (rev σ)).min' (hne (rev σ) (hrev_mem σ hσ)) =
        (oddVerts σ).min' (hne σ hσ) := by
      congr 1; simp only [oddVerts, rev, (cycleFactorsFinset_reverseCycleFactor hc_mem).1]
      exact biUnion_support_insert_inv_erase hc_mem Odd
    have hpick_rev : pick (rev σ) = (pick σ)⁻¹ := by
      simp only [pick, hne (rev σ) (hrev_mem σ hσ), ↓reduceDIte, hmin]
      exact cycleOf_eq_of_mem_cycleFactorsFinset
        (by rw [show rev σ = _ from rfl, (cycleFactorsFinset_reverseCycleFactor hc_mem).1]
            exact Finset.mem_insert_self _ _)
        (by rw [Equiv.Perm.supportFinset_inv]; exact (hpick σ hσ).2.2)
    simp only [rev, hpick_rev, inv_inv]; group
  have hrev_wt : ∀ σ ∈ oddPerms, permWeight S (rev σ) = -permWeight S σ := fun σ hσ ↦ by
    obtain ⟨hc_mem, hc_odd, _⟩ := hpick σ hσ
    obtain ⟨hcf, hnotMem⟩ := cycleFactorsFinset_reverseCycleFactor hc_mem
    rw [permWeight_eq_prod_cycleFactorsFinset, permWeight_eq_prod_cycleFactorsFinset,
      show rev σ = _ from rfl, hcf, Finset.prod_insert hnotMem, ← Finset.mul_prod_erase _ _ hc_mem,
      show (Equiv.Perm.sign (pick σ)⁻¹ : ℝ) = (Equiv.Perm.sign (pick σ) : ℝ) by
        rw [map_inv, Int.units_inv_eq_self],
      dicycleSign_inv_of_transpose_eq_neg hS.transpose_eq_neg, hc_odd.neg_one_pow, neg_one_mul]
    ring
  have hsum_eq : ∑ σ ∈ oddPerms, permWeight S σ = ∑ σ ∈ oddPerms, permWeight S (rev σ) :=
    (Finset.sum_nbij rev hrev_mem (fun σ₁ h₁ σ₂ h₂ hEq ↦ by
        have := congrArg rev hEq; rwa [hrev_inv σ₁ h₁, hrev_inv σ₂ h₂] at this)
      (fun σ hσ ↦ ⟨rev σ, hrev_mem σ hσ, hrev_inv σ hσ⟩) (fun _ _ ↦ rfl)).symm
  have hsum_neg : ∑ σ ∈ oddPerms, permWeight S (rev σ) = -∑ σ ∈ oddPerms, permWeight S σ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hrev_wt
  linarith

private theorem permWeight_routing {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {k : ℕ} {σ : Equiv.Perm V} (hσ : σ ∈ G.routings k) :
    permWeight S σ = (-1 : ℝ) ^ ((toElemEvenSubgraph σ).posCycleCount S) := by
  classical
  obtain ⟨_, hadj, heven⟩ := mem_routings_iff.mp hσ
  rw [permWeight_eq_prod_cycleFactorsFinset]
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)
  let F₄ := σ.cycleFactorsFinset.filter (fun c ↦ 4 ≤ #c.supportFinset)
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₄ := by
    ext c; simp only [F₂, F₄, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_supportFinset
    rcases heven c hc with ⟨m, hm⟩
    by_cases h2 : #c.supportFinset = 2
    · exact Or.inl ⟨hc, h2⟩
    · exact Or.inr ⟨hc, by omega⟩
  rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun c h₂ h₄ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₄).2; omega)]
  have hprod₂ : ∏ c ∈ F₂, ((Equiv.Perm.sign c : ℝ) * dicycleSign S c) = 1 :=
    Finset.prod_eq_one fun c hc ↦ by
      obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
      have hcu : c u ≠ u := Equiv.Perm.mem_supportFinset_iff.mp hu
      have hswap := isCycle_eq_swap_of_card_two
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu
      have hadju : G.Adj u (c u) := by
        rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).2 u hu]
        exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hm hu)
      have hsign : (Equiv.Perm.sign c : ℝ) = -1 := by
        rw [hswap, Equiv.Perm.sign_swap hcu.symm]; norm_num
      have hdic : dicycleSign S c = -1 := by
        rw [dicycleSign_eq_prod, show c.supportFinset = {u, c u} from
          by conv_lhs => rw [hswap]; exact Equiv.Perm.supportFinset_swap hcu.symm,
          Finset.prod_pair hcu.symm, show c (c u) = u from by conv_lhs => rw [hswap]; simp,
          hS.mul_symm_of_adj hadju]
      rw [hsign, hdic]; norm_num
  have hprod₄ : ∏ c ∈ F₄, ((Equiv.Perm.sign c : ℝ) * dicycleSign S c) =
      ∏ C ∈ (toElemEvenSubgraph σ).cycles, (-cycleSign S C) :=
    Finset.prod_nbij (fun c ↦ s(c, c⁻¹))
      (fun c hc ↦ mem_toElemEvenSubgraph_cycles_iff.mpr
        ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, rfl⟩)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        by_contra hne
        have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
          (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne).disjoint_supportFinset
        have hsup : c₁.supportFinset = c₂.supportFinset := by
          simpa [cycleSupport_pair_inv] using congrArg cycleSupport hEq
        exact not_disjoint_self_of_pos (by linarith [(Finset.mem_filter.mp hc₂).2]) (hsup ▸ hd))
      (fun C hC ↦ by
        obtain ⟨c, hm, h4, rfl⟩ := mem_toElemEvenSubgraph_cycles_iff.mp hC
        exact ⟨c, Finset.mem_filter.mpr ⟨hm, h4⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hm, _⟩ := Finset.mem_filter.mp hc
        have hsign : (Equiv.Perm.sign c : ℝ) = -1 := by
          rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1.sign,
            Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          push_cast; rw [(heven c hm).neg_one_pow]
        rw [hsign, cycleSign_pair_inv hS.transpose_eq_neg (heven c hm), neg_one_mul])
  rw [hprod₂, one_mul, hprod₄, ← Finset.prod_filter_mul_prod_filter_not
    (toElemEvenSubgraph σ).cycles (fun C ↦ cycleSign S C = 1)]
  have hpos : ∏ C ∈ (toElemEvenSubgraph σ).cycles.filter (fun C ↦ cycleSign S C = 1),
      (-cycleSign S C) = (-1 : ℝ) ^ ((toElemEvenSubgraph σ).posCycleCount S) := by
    rw [Finset.prod_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2], Finset.prod_const]
    rfl
  have hneg : ∏ C ∈ (toElemEvenSubgraph σ).cycles.filter (fun C ↦ ¬ cycleSign S C = 1),
      (-cycleSign S C) = 1 := Finset.prod_eq_one fun C hC ↦ by
    obtain ⟨hCm, hne1⟩ := Finset.mem_filter.mp hC
    obtain ⟨c, hc, rfl⟩ := (isElemEvenSubgraph_toElemEvenSubgraph hσ).2.1 C hCm
    rcases cycleSign_eq_one_or_neg_one hS hc with h | h
    · exact (hne1 h).elim
    · rw [h, neg_neg]
  rw [hpos, hneg, mul_one]

private theorem card_fiber_toElemEvenSubgraph
    {G : SimpleGraph V} {k : ℕ} {U : ElemEvenSubgraph V} (hU : G.IsElemEvenSubgraph k U) :
    #((G.routings k).filter (fun σ ↦ toElemEvenSubgraph σ = U)) = 2 ^ U.cycleCount := by
  classical
  let base : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  have hbase : ∀ C ∈ U.cycles, G.IsEvenDicycle (base C) ∧ C = s(base C, (base C)⁻¹) := fun C hC ↦ by
    simp only [base, hC, ↓reduceDIte]; exact (hU.2.1 C hC).choose_spec
  let orientA : Finset (Sym2 (Equiv.Perm V)) → Sym2 (Equiv.Perm V) → Equiv.Perm V :=
    fun A C ↦ if C ∈ A then (base C)⁻¹ else base C
  have horientA : ∀ A, ∀ C ∈ U.cycles,
      G.IsEvenDicycle (orientA A C) ∧ C = s(orientA A C, (orientA A C)⁻¹) := fun A C hC ↦ by
    by_cases hCA : C ∈ A
    · simp only [orientA, hCA, ↓reduceIte]
      exact ⟨(hbase C hC).1.inv, by rw [inv_inv, Sym2.eq_swap]; exact (hbase C hC).2⟩
    · simp only [orientA, hCA, ↓reduceIte]; exact hbase C hC
  let build : Finset (Sym2 (Equiv.Perm V)) → Equiv.Perm V := fun A ↦
    (exists_routing_of_subset hU (orientA A) (horientA A)).choose
  have hbuild : ∀ A, build A ∈ G.routings k ∧
      (build A).cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image (orientA A) ∧
      toElemEvenSubgraph (build A) = U := fun A ↦
    (exists_routing_of_subset hU (orientA A) (horientA A)).choose_spec
  rw [ElemEvenSubgraph.cycleCount_def, ← Finset.card_powerset U.cycles]; symm
  refine Finset.card_nbij build
    (fun A _ ↦ Finset.mem_filter.mpr ⟨(hbuild A).1, (hbuild A).2.2⟩) ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hmem_iff : ∀ A, ∀ C ∈ U.cycles, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A :=
      fun A C hC ↦ by
        rw [(hbuild A).2.1]; simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hCA ↦ Or.inr ⟨C, hC, by simp [orientA, hCA]⟩⟩
        rintro (⟨e, he, hE⟩ | ⟨C', hC', hE⟩)
        · have h2 := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hU.1 e he))
          rw [hE, Equiv.Perm.supportFinset_inv] at h2; linarith [(hbase C
              hC).1.four_le_card_support]
        · have hCeq : C' = C := by
            by_contra hne
            have hd := hU.2.2.2.1 hC' hC hne
            have h1 : cycleSupport C' = (orientA A C').supportFinset := by
              conv_lhs => rw [(horientA A C' hC').2]; exact cycleSupport_pair_inv _
            have h2 : cycleSupport C = (base C)⁻¹.supportFinset := by
              conv_lhs => rw [(hbase C hC).2]
              rw [cycleSupport_pair_inv, Equiv.Perm.supportFinset_inv]
            rw [h1, h2, hE] at hd
            exact not_disjoint_self_of_pos
              (by rw [Equiv.Perm.supportFinset_inv]; linarith [(hbase C
                  hC).1.four_le_card_support]) hd
          rcases hCeq with rfl; by_contra hnot
          simp only [orientA, hnot, ↓reduceIte] at hE; exact (hbase C' hC').1.inv_ne_self hE.symm
    ext C; by_cases hC : C ∈ U.cycles
    · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
    · simp [show C ∉ A₁ from fun h ↦ hC (Finset.mem_powerset.mp hA₁ h),
        show C ∉ A₂ from fun h ↦ hC (Finset.mem_powerset.mp hA₂ h)]
  · intro σ hσ
    obtain ⟨hσ_mem, hto⟩ := Finset.mem_filter.mp hσ
    let A := U.cycles.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [(hbuild A).2.1]; ext c; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hc ↦ ?_⟩
      · rintro (⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩)
        · exact (mem_toElemEvenSubgraph_edges_iff.mp (hto ▸ he)).2
        · by_cases hCA : C ∈ A
          · simp only [orientA, hCA, ↓reduceIte]; exact (Finset.mem_filter.mp hCA).2
          · simp only [orientA, hCA, ↓reduceIte]
            obtain ⟨c', hc', _, hCeq⟩ := mem_toElemEvenSubgraph_cycles_iff.mp (hto.symm ▸ hC)
            rw [(hbase C hC).2] at hCeq
            rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
            · rwa [h1]
            · exact (hCA (Finset.mem_filter.mpr ⟨hC, h1 ▸ hc'⟩)).elim
      · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have h2le := hcyc.two_le_card_supportFinset
        rcases (mem_routings_iff.mp hσ_mem).2.2 c hc with ⟨m, hm⟩
        by_cases h2 : #c.supportFinset = 2
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
          have hswap : swapOfEdge s(u, c u) = c := (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
          exact Or.inl ⟨s(u, c u), hto ▸ mem_toElemEvenSubgraph_edges_iff.mpr
            ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm,
              hswap.symm ▸ hc⟩, hswap⟩
        · have hC : s(c, c⁻¹) ∈ U.cycles :=
            hto ▸ mem_toElemEvenSubgraph_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
          refine Or.inr ⟨s(c, c⁻¹), hC, ?_⟩
          let b := base s(c, c⁻¹)
          have hb : G.IsEvenDicycle b ∧ s(c, c⁻¹) = s(b, b⁻¹) := hbase _ hC
          rcases Sym2.eq_iff.mp hb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hnot : s(c, c⁻¹) ∉ A := fun hm' ↦ by
              have hinv : b⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm').2
              have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
                hinv hc (by rw [h1]; exact hb.1.inv_ne_self)).disjoint_supportFinset
              rw [Equiv.Perm.supportFinset_inv, ← h1] at hd; exact not_disjoint_self_of_pos
                  (by omega) hd
            simp only [orientA, hnot, ↓reduceIte]; exact h1.symm
          · have hmemA : s(c, c⁻¹) ∈ A := Finset.mem_filter.mpr ⟨hC, h1 ▸ hc⟩
            simp only [orientA, hmemA, ↓reduceIte]; exact h1.symm
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]; congr 1

/-- **Hou–Gutman / Cavers et al. Skew Sachs Coefficient Theorem**: for any skew adjacency matrix `S`
of a finite simple graph `G` and any even `k : ℕ`, the `k`-th skew characteristic polynomial
coefficient equals the `k`-vertex matching count `m_k(G)` plus the signed weighted sum over
`k`-vertex elementary even subgraphs having at least one even cycle:
`c_k(S) = m_k(G) + ∑_{U ∈ \mathcal{U}_k, c(U) > 0} (-1)^{c^+(U)} 2^{c(U)}`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) {k : ℕ} (hk : Even k) :
    S.skewCharpolyCoeff k =
      (G.matchingCount k : ℝ) +
        ∑ U ∈ (G.elemEvenSubgraphs k).filter (fun U ↦ 0 < U.cycleCount),
          (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount := by
  classical
  by_cases hle : k ≤ Fintype.card V
  · rw [Matrix.skewCharpolyCoeff_eq_sum_minors S hle, hk.neg_one_pow, one_mul,
      sum_minors_eq_sum_validPerms hS k, ← Finset.sum_filter_add_sum_filter_not (validPerms G k)
        (fun σ ↦ ∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset)]
    have hodd0 : ∑ σ ∈ (validPerms G k).filter
        (fun σ ↦ ¬ ∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset), permWeight S σ = 0 := by
      refine (Finset.sum_congr (Finset.ext fun σ ↦ by
        simp only [Finset.mem_filter, not_forall, Nat.not_even_iff_odd, exists_prop])
        fun _ _ ↦ rfl).trans (sum_oddCyclePerms_eq_zero hS k)
    have hrt : ∑ σ ∈ (validPerms G k).filter
        (fun σ ↦ ∀ c ∈ σ.cycleFactorsFinset, Even #c.supportFinset),
        permWeight S σ = ∑ σ ∈ G.routings k, permWeight S σ :=
      Finset.sum_congr (Finset.ext fun σ ↦ by
        simp only [Finset.mem_filter, mem_validPerms_iff, mem_routings_iff]; tauto) fun _ _ ↦ rfl
    rw [hodd0, add_zero, hrt, ← Finset.sum_fiberwise_of_maps_to (g := toElemEvenSubgraph)
        (t := G.elemEvenSubgraphs k)
        (fun σ hσ ↦ mem_elemEvenSubgraphs_iff.mpr (isElemEvenSubgraph_toElemEvenSubgraph hσ)),
      Finset.sum_congr rfl fun U hU ↦ by
        rw [Finset.sum_congr rfl fun σ hσ ↦ by
            rw [permWeight_routing hS (Finset.mem_filter.mp hσ).1, (Finset.mem_filter.mp hσ).2],
          Finset.sum_const, nsmul_eq_mul,
          card_fiber_toElemEvenSubgraph (mem_elemEvenSubgraphs_iff.mp hU),
          Nat.cast_pow, Nat.cast_ofNat, mul_comm],
      ← Finset.sum_filter_add_sum_filter_not (G.elemEvenSubgraphs k) (fun U ↦ 0 < U.cycleCount),
      add_comm]
    congr 1
    rw [Finset.sum_congr rfl fun U hU ↦ show (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount
        = 1 by
        have hc0 : U.cycleCount = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hU).2
        have hp0 : U.posCycleCount S = 0 := by
          simp [ElemEvenSubgraph.posCycleCount_def, Finset.card_eq_zero.mp hc0]
        rw [hc0, hp0]; norm_num,
      Finset.sum_const, nsmul_eq_mul, mul_one, matchingCount_def]
    congr 1
    refine Finset.card_nbij (fun U : ElemEvenSubgraph V ↦ U.edges)
      (fun U hU ↦ by
        obtain ⟨hUm, hnc⟩ := Finset.mem_filter.mp hU; have hU' := mem_elemEvenSubgraphs_iff.mp hUm
        have he : U.cycles = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hnc)
        exact mem_kMatchings_iff.mpr ⟨hU'.1, hU'.2.2.1, by simpa [he] using hU'.2.2.2.2.2⟩)
      (fun U₁ hU₁ U₂ hU₂ hEq ↦ ElemEvenSubgraph.ext hEq
        ((Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hU₁).2)).trans
          (Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hU₂).2)).symm))
      (fun M hM ↦ by
        have hM' := mem_kMatchings_iff.mp hM
        refine ⟨⟨M, ∅⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, mem_elemEvenSubgraphs_iff]
        exact ⟨⟨hM'.1, fun _ h ↦ (Finset.notMem_empty _ h).elim, hM'.2.1,
          fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim, by simpa using hM'.2.2⟩,
          by simp [ElemEvenSubgraph.cycleCount_def]⟩)
  · have hgt : Fintype.card V < k := Nat.lt_of_not_le hle
    rw [Matrix.skewCharpolyCoeff_of_gt S hgt, G.matchingCount_eq_zero_of_gt hgt, Nat.cast_zero,
      zero_add]
    exact (Finset.sum_eq_zero fun U hU ↦ by
      have : k ≤ Fintype.card V :=
        (mem_elemEvenSubgraphs_iff.mp (Finset.mem_filter.mp hU).1).2.2.2.2.2 ▸ Finset.card_le_univ _
      omega).symm

end SachsTheorem

end SimpleGraph
