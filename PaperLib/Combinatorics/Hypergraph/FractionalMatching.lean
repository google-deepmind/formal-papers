module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fractional Matchings, Extreme-Point Support Reduction, and Farkas LP Duality

This module develops linear-programming fractional matchings on finite set-based hypergraphs
(`Hypergraph V`), integral indicator embeddings, subhypergraph monotonicity and restriction, weak
and strong Farkas duality between fractional matchings and fractional vertex covers, Carathéodory
extreme-point support reduction to linearly independent tight-vertex incidence vectors (all proved
under standard Lean axioms), and the non-bipartite LP-gap witness on `triangleHypergraphFinThree`.

## Main declarations

- `Hypergraph.IsFracMatching`, `Hypergraph.fracMatchingWeight`, `Hypergraph.vertexLoad`: fractional
  matchings supported on `E(H)` with vertex incident loads at most `1`, and their total hyperedge
  weight over `E(H)`.
- `Hypergraph.IsMatching.isFracMatching_indicator`,
  `Hypergraph.IsMatching.fracMatchingWeight_indicator`,
  `Hypergraph.IsSubhypergraph.isFracMatching`,
  `Hypergraph.IsSubhypergraph.isFracMatching_indicator`: integral matching indicator embedding and
  subhypergraph monotonicity and restriction for fractional matchings.
- `Hypergraph.IsFracMatching.fracMatchingWeight_le_fracVertexCoverCost`,
  `Hypergraph.HasNonemptyEdges.exists_optimal_isFracMatching_and_isFracVertexCover`,
  `Hypergraph.HasNonemptyEdges.exists_isFracVertexCover_cost_le_iff`,
  `Hypergraph.HasNonemptyEdges.exists_isFracMatching_weight_ge_iff`: weak LP duality, skew-symmetric
  Farkas primal-dual attainment, and strong fractional matching-cover duality equivalences.
- `Hypergraph.posEdgesFinset`, `Hypergraph.tightVertsFinset`, `Hypergraph.tightIncVec`,
  `Hypergraph.HasNonemptyEdges.exists_linearIndependent_tightIncVec_of_isFracMatching`,
  `Hypergraph.card_posEdgesFinset_le_card_tightVertsFinset`: positive-weight hyperedges, tight
  vertices, restricted `{0, 1}` incidence vectors, and lexicographic perturbation to linearly
  independent tight incidence support.
- `Hypergraph.triangleHalfMatching`, `Hypergraph.isFracMatching_triangleHalfMatching`,
  `Hypergraph.fracMatchingWeight_triangleHalfMatching`,
  `Hypergraph.matchingNum_lt_fracMatchingWeight_triangleHalfMatching`: uniform `1 / 2` fractional
  matching on `triangleHypergraphFinThree` attaining weight `3 / 2 > 1 = ν(K_3)`.

## Source correspondence

- Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica **1**
  (1981), no. 2, 155–162.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency* (Springer, 2003), Ch. 30 &
  Ch. 77.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Finset Matrix

namespace Hypergraph

private lemma sum_incEdges_eq_sum_edgeSet_ite {V : Type*} [Finite V]
    (H : Hypergraph V) (w : Set V → ℝ) (v : V) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e =
      ∑ e ∈ (Set.toFinite E(H)).toFinset,
        @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [mem_incEdges_iff, and_comm]

section FractionalDefinitions

variable {V : Type*} [Fintype V]

/-- On a finite ground type `V`, a hyperedge weight `w : Set V → ℝ` is a *fractional matching* of
`H` if `w` is nonnegative everywhere, vanishes outside `E(H)`, and assigns total incident weight at
most `1` to every vertex `v : V`. -/
def IsFracMatching' (H : Hypergraph V) (w : Set V → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ E(H) → w e = 0) ∧
    ∀ v : V, ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e ≤ 1

private lemma isFracMatching_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.IsFracMatching' w ↔
      (∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ E(H) → w e = 0) ∧
        ∀ v : V, ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e ≤ 1 := Iff.rfl

@[grind =]
theorem isFracMatching_iff' {H : Hypergraph V} {w : Set V → ℝ} :
    H.IsFracMatching' w ↔
      (∀ e, 0 ≤ w e) ∧ (∀ e, e ∉ E(H) → w e = 0) ∧
        ∀ v : V, ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e ≤ 1 := Iff.rfl

/-- Every fractional matching assigns nonnegative weight to each subset `e : Set V`. -/
theorem IsFracMatching'.nonneg {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) (e : Set V) : 0 ≤ w e := hw.1 e

/-- Every fractional matching vanishes outside `E(H)`. -/
theorem IsFracMatching'.eq_zero_of_notMem {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) {e : Set V} (he : e ∉ E(H)) : w e = 0 := hw.2.1 e he

/-- Every fractional matching assigns incident weight at most `1` at each vertex `v : V`. -/
theorem IsFracMatching'.sum_incEdges_le_one {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) (v : V) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e ≤ 1 := hw.2.2 v

@[simp]
theorem isFracMatching_zero (H : Hypergraph V) : H.IsFracMatching' 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- The *fractional matching weight* of `w : Set V → ℝ` on `H`: the finite sum of `w e` over
`e ∈ E(H)`. -/
noncomputable def fracMatchingWeight (H : Hypergraph V) (w : Set V → ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite E(H)).toFinset, w e

lemma fracMatchingWeight_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.fracMatchingWeight w = ∑ e ∈ (Set.toFinite E(H)).toFinset, w e := by rfl

@[simp]
theorem fracMatchingWeight_zero (H : Hypergraph V) : H.fracMatchingWeight 0 = 0 := by
  simp [fracMatchingWeight_def]

@[simp]
theorem bot_fracMatchingWeight (w : Set V → ℝ) : (⊥ : Hypergraph V).fracMatchingWeight w = 0 := by
  simp [fracMatchingWeight_def]

@[simp]
theorem trivialOn_fracMatchingWeight (s : Set V) (w : Set V → ℝ) :
    (trivialOn s).fracMatchingWeight w = 0 := by
  simp [fracMatchingWeight_def]

/-- Every fractional matching of `H` has nonnegative total weight. -/
theorem IsFracMatching'.fracMatchingWeight_nonneg {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) : 0 ≤ H.fracMatchingWeight w :=
  Finset.sum_nonneg fun e _ ↦ hw.nonneg e

/-- The `{0, 1}`-indicator `M.indicator 1` of any integral matching `M` of `H` is a fractional
matching of `H`. -/
theorem IsMatching.isFracMatching_indicator {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMatching M) : H.IsFracMatching' (M.indicator 1) := by
  classical
  rw [isMatching_iff] at hM
  refine ⟨fun e ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) e,
    fun e he ↦ Set.indicator_of_notMem (fun heM ↦ he (hM.1 heM)) 1, fun v ↦ ?_⟩
  let S : Finset (Set V) := ((Set.toFinite (H.incEdges v)).toFinset).filter (· ∈ M)
  have hcard : S.card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {e₁ e₂} he₁ he₂ ↦ ?_
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, mem_incEdges_iff] at he₁ he₂
    by_contra hne
    exact Set.disjoint_left.mp (hM.2 he₁.2 he₂.2 hne) he₁.1.2 he₂.1.2
  have hsum : ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, M.indicator (1 : Set V → ℝ) e =
      (S.card : ℝ) := by
    calc
      ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, M.indicator (1 : Set V → ℝ) e
        = ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, if e ∈ M then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
      _ = ∑ _ ∈ S, (1 : ℝ) := (Finset.sum_filter _ _).symm
      _ = (S.card : ℝ) := by simp
  rw [hsum]
  exact_mod_cast hcard

/-- The fractional matching weight of the indicator `M.indicator 1` of a matching `M` of `H` equals
`(M.ncard : ℝ)`. -/
theorem IsMatching.fracMatchingWeight_indicator {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMatching M) : H.fracMatchingWeight (M.indicator 1) = (M.ncard : ℝ) := by
  classical
  rw [isMatching_iff] at hM
  have hMf : M.Finite := Set.toFinite M
  rw [fracMatchingWeight_def, Set.ncard_eq_toFinset_card M hMf]
  have heq : ((Set.toFinite E(H)).toFinset.filter (· ∈ M)) = hMf.toFinset := by
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM.1 h, h⟩⟩
  calc
    ∑ e ∈ (Set.toFinite E(H)).toFinset, M.indicator (1 : Set V → ℝ) e
      = ∑ e ∈ (Set.toFinite E(H)).toFinset, if e ∈ M then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
    _ = ∑ _ ∈ (Set.toFinite E(H)).toFinset.filter (· ∈ M), (1 : ℝ) := (Finset.sum_filter _ _).symm
    _ = (hMf.toFinset.card : ℝ) := by rw [heq]; simp

/-- Every fractional matching of a subhypergraph `H₁` of `H₂` is also a fractional matching of `H₂`
with identical total weight. -/
theorem IsSubhypergraph.isFracMatching {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    {w : Set V → ℝ} (hw : H₁.IsFracMatching' w) :
    H₂.IsFracMatching' w ∧ H₂.fracMatchingWeight w = H₁.fracMatchingWeight w := by
  rw [isSubhypergraph_iff] at hsub
  have hsub_fin : (Set.toFinite E(H₁)).toFinset ⊆ (Set.toFinite E(H₂)).toFinset := fun e he ↦
    (Set.Finite.mem_toFinset _).mpr (hsub.2 ((Set.Finite.mem_toFinset _).mp he))
  refine ⟨⟨hw.nonneg, fun e he ↦ hw.eq_zero_of_notMem (fun h1 ↦ he (hsub.2 h1)), fun v ↦ ?_⟩, ?_⟩
  · have hsub_inc :
        (Set.toFinite (H₁.incEdges v)).toFinset ⊆ (Set.toFinite (H₂.incEdges v)).toFinset := by
      intro e he
      rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he ⊢
      exact ⟨hsub.2 he.1, he.2⟩
    have heq : ∑ e ∈ (Set.toFinite (H₂.incEdges v)).toFinset, w e =
        ∑ e ∈ (Set.toFinite (H₁.incEdges v)).toFinset, w e := by
      refine (Finset.sum_subset hsub_inc fun e he₂ he₁ ↦ ?_).symm
      rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he₂ he₁
      exact hw.eq_zero_of_notMem fun h1 ↦ he₁ ⟨h1, he₂.2⟩
    exact heq ▸ hw.sum_incEdges_le_one v
  · rw [fracMatchingWeight_def, fracMatchingWeight_def]
    exact (Finset.sum_subset hsub_fin fun e _ he₁ ↦
      hw.eq_zero_of_notMem ((Set.Finite.mem_toFinset _).not.mp he₁)).symm

/-- Restricting a fractional matching `w` of `H₂` to `E(H₁)` for a subhypergraph `H₁` of `H₂`
produces a fractional matching of `H₁` of weight `∑ e ∈ E(H₁), w e`. -/
theorem IsSubhypergraph.isFracMatching_indicator {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) {w : Set V → ℝ} (hw : H₂.IsFracMatching' w) :
    H₁.IsFracMatching' (E(H₁).indicator w) ∧
      H₁.fracMatchingWeight (E(H₁).indicator w) = ∑ e ∈ (Set.toFinite E(H₁)).toFinset, w e := by
  rw [isSubhypergraph_iff] at hsub
  refine ⟨⟨fun e ↦ Set.indicator_nonneg (fun e' _ ↦ hw.nonneg e') e,
    fun e he ↦ Set.indicator_of_notMem he w, fun v ↦ ?_⟩, ?_⟩
  · calc
      ∑ e ∈ (Set.toFinite (H₁.incEdges v)).toFinset, E(H₁).indicator w e
        = ∑ e ∈ (Set.toFinite (H₁.incEdges v)).toFinset, w e :=
          Finset.sum_congr rfl fun e he ↦ by
            rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he
            exact Set.indicator_of_mem he.1 w
      _ ≤ ∑ e ∈ (Set.toFinite (H₂.incEdges v)).toFinset, w e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ hw.nonneg e
          rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he ⊢
          exact ⟨hsub.2 he.1, he.2⟩
      _ ≤ 1 := hw.sum_incEdges_le_one v
  · rw [fracMatchingWeight_def]
    exact Finset.sum_congr rfl fun e he ↦
      Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp he) w

end FractionalDefinitions

section FractionalDuality

variable {V : Type*} [Fintype V]

/-- **Hypergraph fractional LP weak duality.** On a finite ground type `V`, every fractional
matching `w` of `H` and every fractional vertex cover `y` of `H` satisfy
`H.fracMatchingWeight w ≤ fracVertexCoverCost y`. -/
theorem IsFracMatching'.fracMatchingWeight_le_fracVertexCoverCost {H : Hypergraph V}
    {w : Set V → ℝ} {y : V → ℝ} (hw : H.IsFracMatching' w) (hy : H.IsFracVertexCover y) :
    H.fracMatchingWeight w ≤ fracVertexCoverCost y := by
  classical
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  have h1 : ∀ e ∈ E₀, w e ≤ ∑ v : V, if v ∈ e then w e * y v else 0 := by
    intro e he
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
    have he_eq : (Set.toFinite e).toFinset = Finset.univ.filter (· ∈ e) := by ext v; simp
    have hy1 : 1 ≤ ∑ v : V, if v ∈ e then y v else 0 := by
      have hcov := hy.one_le_sum_toFinset heE
      rwa [he_eq, Finset.sum_filter] at hcov
    calc
      w e = w e * 1 := (mul_one _).symm
      _ ≤ w e * ∑ v : V, if v ∈ e then y v else 0 := mul_le_mul_of_nonneg_left hy1 (hw.nonneg e)
      _ = ∑ v : V, if v ∈ e then w e * y v else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  calc
    H.fracMatchingWeight w = ∑ e ∈ E₀, w e := rfl
    _ ≤ ∑ e ∈ E₀, ∑ v : V, if v ∈ e then w e * y v else 0 := Finset.sum_le_sum h1
    _ = ∑ v : V, ∑ e ∈ E₀, if v ∈ e then w e * y v else 0 := Finset.sum_comm
    _ = ∑ v : V, (∑ e ∈ E₀, if v ∈ e then w e else 0) * y v :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ v : V, (∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e) * y v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [H.sum_incEdges_eq_sum_edgeSet_ite w v]
    _ ≤ ∑ v : V, 1 * y v := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (hw.sum_incEdges_le_one v) (hy.nonneg v)
    _ = fracVertexCoverCost y := by simp [fracVertexCoverCost_def]

/-- **Strong Farkas primal-dual attainment for hypergraph matchings and vertex covers.** On a finite
ground type `V`, if `H` has nonempty hyperedges, there exist a fractional matching `w` of `H` and a
fractional vertex cover `y` of `H` attaining equal objective values
`H.fracMatchingWeight w = fracVertexCoverCost y`. -/
theorem HasNonemptyEdges.exists_optimal_isFracMatching_and_isFracVertexCover {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    ∃ (w : Set V → ℝ) (y : V → ℝ),
      H.IsFracMatching' w ∧ H.IsFracVertexCover y ∧
        H.fracMatchingWeight w = fracVertexCoverCost y := by
  classical
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  let M : Matrix ((V ⊕ ↥E₀) ⊕ Unit) (↥E₀ ⊕ V) ℝ :=
    Matrix.of fun r c ↦
      match r, c with
      | Sum.inl (Sum.inl v), Sum.inl e => if v ∈ e.val then 1 else 0
      | Sum.inl (Sum.inl _), Sum.inr _ => 0
      | Sum.inl (Sum.inr _), Sum.inl _ => 0
      | Sum.inl (Sum.inr e), Sum.inr v => if v ∈ e.val then -1 else 0
      | Sum.inr (), Sum.inl _ => -1
      | Sum.inr (), Sum.inr _ => 1
  let rhs : (V ⊕ ↥E₀) ⊕ Unit → ℝ := Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) (fun _ ↦ 0)
  have hfeas : ∃ x : ↥E₀ ⊕ V → ℝ, 0 ≤ x ∧ M *ᵥ x ≤ rhs := by
    rw [M.exists_nonneg_mulVec_le_iff rhs]
    intro z hz0 hMtz
    let α : V → ℝ := fun v ↦ z (Sum.inl (Sum.inl v))
    let β : ↥E₀ → ℝ := fun e ↦ z (Sum.inl (Sum.inr e))
    let γ : ℝ := z (Sum.inr ())
    have hα0 : ∀ v : V, 0 ≤ α v := fun v ↦ hz0 (Sum.inl (Sum.inl v))
    have hβ0 : ∀ e : ↥E₀, 0 ≤ β e := fun e ↦ hz0 (Sum.inl (Sum.inr e))
    have hγ0 : 0 ≤ γ := hz0 (Sum.inr ())
    have hcol_e : ∀ e : ↥E₀, γ ≤ ∑ v : V, if v ∈ e.val then α v else 0 := fun e ↦ by
      have h := hMtz (Sum.inl e)
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, add_zero] at h
      have h'' : ∑ v : V, (if v ∈ e.val then (1 : ℝ) else 0) * α v =
          ∑ v : V, if v ∈ e.val then α v else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      linarith [show 0 ≤ (∑ v : V, (if v ∈ e.val then (1 : ℝ) else 0) * α v) + -1 * γ from h]
    have hcol_v : ∀ v : V, ∑ e : ↥E₀, (if v ∈ e.val then β e else 0) ≤ γ := fun v ↦ by
      have h := hMtz (Sum.inr v)
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add] at h
      have h'' : ∑ e : ↥E₀, (if v ∈ e.val then (-1 : ℝ) else 0) * β e =
          -(∑ e : ↥E₀, if v ∈ e.val then β e else 0) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      linarith [show 0 ≤ (∑ e : ↥E₀, (if v ∈ e.val then (-1 : ℝ) else 0) * β e) + 1 * γ from h]
    have hdot : rhs ⬝ᵥ z = (∑ v : V, α v) - ∑ e : ↥E₀, β e := by
      simp only [rhs, α, β, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, one_mul, neg_mul, zero_mul, add_zero, Finset.sum_neg_distrib]
      ring
    rw [hdot, sub_nonneg]
    rcases eq_or_lt_of_le hγ0 with hγ_eq | hγ_pos
    · have hβ_zero : ∀ e : ↥E₀, β e = 0 := fun e ↦ by
        obtain ⟨v₀, hv₀⟩ :=
            (hasNonemptyEdges_def H).mp hne e.val ((Set.Finite.mem_toFinset _).mp e.property)
        have hle1 : β e ≤ ∑ e' : ↥E₀, if v₀ ∈ e'.val then β e' else 0 := by
          rw [show β e = if v₀ ∈ e.val then β e else 0 by simp [hv₀]]
          exact Finset.single_le_sum (f := fun e' : ↥E₀ ↦ if v₀ ∈ e'.val then β e' else 0)
            (fun e' _ ↦ by split_ifs; exacts [hβ0 e', le_rfl]) (Finset.mem_univ e)
        linarith [hβ0 e, hcol_v v₀]
      simp only [hβ_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun v _ ↦ hα0 v
    · refine le_of_mul_le_mul_left ?_ hγ_pos
      calc
        γ * ∑ e : ↥E₀, β e = ∑ e : ↥E₀, β e * γ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ e : ↥E₀, β e * ∑ v : V, if v ∈ e.val then α v else 0 :=
            Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hcol_e e) (hβ0 e)
        _ = ∑ e : ↥E₀, ∑ v : V, if v ∈ e.val then β e * α v else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ = ∑ v : V, ∑ e : ↥E₀, if v ∈ e.val then β e * α v else 0 := Finset.sum_comm
        _ = ∑ v : V, (∑ e : ↥E₀, if v ∈ e.val then β e else 0) * α v :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ ≤ ∑ v : V, γ * α v :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hcol_v v) (hα0 v)
        _ = γ * ∑ v : V, α v := (Finset.mul_sum _ _ _).symm
  obtain ⟨x, hx0, hMx⟩ := hfeas
  let w : Set V → ℝ := fun e ↦ if he : e ∈ E₀ then x (Sum.inl ⟨e, he⟩) else 0
  let y : V → ℝ := fun v ↦ x (Sum.inr v)
  have hw : H.IsFracMatching' w := by
    refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [w]; split_ifs with he; exacts [hx0 (Sum.inl ⟨e, he⟩), le_rfl]
    · simp [w, show e ∉ E₀ from fun h ↦ he ((Set.Finite.mem_toFinset _).mp h)]
    · have hrow := hMx (Sum.inl (Sum.inl v))
      simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl] at hrow
      rw [H.sum_incEdges_eq_sum_edgeSet_ite w v]
      have hsum_eq : (∑ e ∈ E₀, if v ∈ e then w e else 0) =
          ∑ e : ↥E₀, (if v ∈ e.val then (1 : ℝ) else 0) * x (Sum.inl e) := by
        rw [← Finset.sum_attach E₀]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [w, e.property, dite_true]; split_ifs <;> ring
      linarith
  have hy : H.IsFracVertexCover y := by
    rw [isFracVertexCover_iff_sum_toFinset]
    refine ⟨fun v ↦ hx0 (Sum.inr v), fun e he ↦ ?_⟩
    let e' : ↥E₀ := ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
    have hrow := hMx (Sum.inl (Sum.inr e'))
    simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inl, Sum.elim_inr] at hrow
    rw [show (Set.toFinite e).toFinset = Finset.univ.filter (· ∈ e) by ext v; simp,
      Finset.sum_filter]
    have hsum_eq : ∑ v : V, (if v ∈ e'.val then (-1 : ℝ) else 0) * x (Sum.inr v) =
        -(∑ v : V, if v ∈ e then y v else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [e', y]; split_ifs <;> ring
    linarith
  have hobj_le : fracVertexCoverCost y ≤ H.fracMatchingWeight w := by
    have hrow := hMx (Sum.inr ())
    simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inr, neg_mul, one_mul, Finset.sum_neg_distrib] at hrow
    have hw_sum : H.fracMatchingWeight w = ∑ e : ↥E₀, x (Sum.inl e) := by
      rw [fracMatchingWeight_def, ← Finset.sum_attach E₀]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [w, e.property]
    rw [fracVertexCoverCost_def, hw_sum]
    linarith
  exact ⟨w, y, hw, hy, le_antisymm (hw.fracMatchingWeight_le_fracVertexCoverCost hy) hobj_le⟩

/-- **Strong Farkas LP duality for fractional vertex covers.** On a finite ground type `V`, if `H`
has nonempty hyperedges, there exists a fractional vertex cover of `H` of cost at most `B` if and
only if every fractional matching of `H` has total weight at most `B`. -/
theorem HasNonemptyEdges.exists_isFracVertexCover_cost_le_iff {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (B : ℝ) :
    (∃ y : V → ℝ, H.IsFracVertexCover y ∧ fracVertexCoverCost y ≤ B) ↔
      ∀ w : Set V → ℝ, H.IsFracMatching' w → H.fracMatchingWeight w ≤ B := by
  refine ⟨fun ⟨y, hy, hyB⟩ w hw ↦ (hw.fracMatchingWeight_le_fracVertexCoverCost hy).trans hyB,
    fun hB ↦ ?_⟩
  obtain ⟨w, y, hw, hy, heq⟩ := hne.exists_optimal_isFracMatching_and_isFracVertexCover
  exact ⟨y, hy, heq.symm.trans_le (hB w hw)⟩

/-- **Strong Farkas LP duality for fractional matchings.** On a finite ground type `V`, if `H` has
nonempty hyperedges, there exists a fractional matching of `H` of total weight at least `B` if and
only if every fractional vertex cover of `H` has cost at least `B`. -/
theorem HasNonemptyEdges.exists_isFracMatching_weight_ge_iff {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (B : ℝ) :
    (∃ w : Set V → ℝ, H.IsFracMatching' w ∧ B ≤ H.fracMatchingWeight w) ↔
      ∀ y : V → ℝ, H.IsFracVertexCover y → B ≤ fracVertexCoverCost y := by
  refine ⟨fun ⟨w, hw, hwB⟩ y hy ↦ hwB.trans (hw.fracMatchingWeight_le_fracVertexCoverCost hy),
    fun hB ↦ ?_⟩
  obtain ⟨w, y, hw, hy, heq⟩ := hne.exists_optimal_isFracMatching_and_isFracVertexCover
  exact ⟨w, hw, (hB y hy).trans_eq heq.symm⟩

end FractionalDuality

section ExtremePointSupport

variable {V : Type*} [Fintype V]

/-- The *incident load* `H.vertexLoad w v` of a hyperedge weight `w : Set V → ℝ` at vertex `v : V`,
equal to the finite sum of `w e` over all incident hyperedges `e ∈ H.incEdges v`. -/
noncomputable def vertexLoad (H : Hypergraph V) (w : Set V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e

lemma vertexLoad_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.vertexLoad w = fun v ↦ ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e := by rfl

@[simp]
theorem vertexLoad_apply (H : Hypergraph V) (w : Set V → ℝ) (v : V) :
    H.vertexLoad w v = ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e := by rfl

/-- The finite set `H.posEdgesFinset w` of hyperedges `e ∈ E(H)` carrying strictly positive weight
`0 < w e`. -/
noncomputable def posEdgesFinset (H : Hypergraph V) (w : Set V → ℝ) : Finset (Set V) :=
  (Set.toFinite E(H)).toFinset.filter fun e ↦ 0 < w e

lemma posEdgesFinset_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.posEdgesFinset w = (Set.toFinite E(H)).toFinset.filter fun e ↦ 0 < w e := by rfl

@[simp, grind =]
theorem mem_posEdgesFinset_iff {H : Hypergraph V} {w : Set V → ℝ} {e : Set V} :
    e ∈ H.posEdgesFinset w ↔ e ∈ E(H) ∧ 0 < w e := by
  simp [posEdgesFinset_def]

/-- The finite set `H.tightVertsFinset w` of vertices `v ∈ V(H)` whose incident load under `w`
equals `1`. -/
noncomputable def tightVertsFinset (H : Hypergraph V) (w : Set V → ℝ) : Finset V :=
  (Set.toFinite V(H)).toFinset.filter fun v ↦ H.vertexLoad w v = 1

lemma tightVertsFinset_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.tightVertsFinset w = (Set.toFinite V(H)).toFinset.filter fun v ↦ H.vertexLoad w v = 1 := by
  rfl

@[simp, grind =]
theorem mem_tightVertsFinset_iff {H : Hypergraph V} {w : Set V → ℝ} {v : V} :
    v ∈ H.tightVertsFinset w ↔ v ∈ V(H) ∧ H.vertexLoad w v = 1 := by
  simp [tightVertsFinset_def]

/-- The restricted `{0, 1}` incidence vector `H.tightIncVec w e : H.tightVertsFinset w → ℝ` of a
positive-weight hyperedge `e : H.posEdgesFinset w` on the tight vertices of `w`. -/
noncomputable def tightIncVec (H : Hypergraph V) (w : Set V → ℝ)
    (e : H.posEdgesFinset w) (v : H.tightVertsFinset w) : ℝ :=
  @ite ℝ ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0

lemma tightIncVec_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.tightIncVec w = fun (e : H.posEdgesFinset w) (v : H.tightVertsFinset w) ↦
      @ite ℝ ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0 := by rfl

@[simp]
theorem tightIncVec_apply (H : Hypergraph V) (w : Set V → ℝ)
    (e : H.posEdgesFinset w) (v : H.tightVertsFinset w) :
    H.tightIncVec w e v = @ite ℝ ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0 := by rfl

private lemma exists_nonneg_sum_ker_of_not_linearIndependent {H : Hypergraph V} {w : Set V → ℝ}
    (hdep : ¬ LinearIndependent ℝ (H.tightIncVec w)) :
    ∃ (c : ↥(H.posEdgesFinset w) → ℝ) (e_nz : ↥(H.posEdgesFinset w)),
      0 ≤ ∑ e, c e ∧ c e_nz ≠ 0 ∧
        ∀ v : ↥(H.tightVertsFinset w),
          ∑ e : ↥(H.posEdgesFinset w),
            @ite ℝ ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) (c e) 0 = 0 := by
  classical
  obtain ⟨c₀, hc₀_sum, e_nz, hc₀_nz⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let Epos := H.posEdgesFinset w
  let c : ↥Epos → ℝ := if 0 ≤ ∑ e : ↥Epos, c₀ e then c₀ else -c₀
  have hv0 : ∀ v : ↥(H.tightVertsFinset w),
      ∑ e : ↥Epos, (if (v : V) ∈ (e : Set V) then c₀ e else 0) = 0 := fun v ↦ by
    have h1 : (∑ e : ↥Epos, if (v : V) ∈ (e : Set V) then c₀ e else 0) =
        ∑ e : ↥Epos, c₀ e * H.tightIncVec w e v :=
      Finset.sum_congr rfl fun _ _ ↦ by simp only [tightIncVec]; split_ifs <;> ring
    exact h1.trans (by simpa [Pi.zero_apply] using congrFun hc₀_sum v)
  refine ⟨c, e_nz, ?_, ?_, fun v ↦ ?_⟩
  · dsimp only [c]; split_ifs with hsum
    · exact hsum
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; linarith
  · dsimp only [c]; split_ifs; exacts [hc₀_nz, neg_ne_zero.mpr hc₀_nz]
  · have hcongr : ∀ f : ↥Epos → ℝ,
        (∑ e : ↥Epos, @ite ℝ ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) (f e) 0) =
          ∑ e : ↥Epos, if (v : V) ∈ (e : Set V) then f e else 0 :=
      fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    rw [hcongr]
    dsimp only [c]; split_ifs
    · exact hv0 v
    · simp only [Pi.neg_apply]
      rw [show (∑ e : ↥Epos, if (v : V) ∈ (e : Set V) then -c₀ e else 0) =
          -(∑ e : ↥Epos, if (v : V) ∈ (e : Set V) then c₀ e else 0) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
      rw [hv0 v, neg_zero]

private lemma exists_perturbation_of_not_linearIndependent {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {w : Set V → ℝ} (hw : H.IsFracMatching' w)
    (hdep : ¬ LinearIndependent ℝ (H.tightIncVec w)) :
    ∃ w' : Set V → ℝ, H.IsFracMatching' w' ∧ H.fracMatchingWeight w ≤ H.fracMatchingWeight w' ∧
      Prod.Lex (· < ·) (· < ·)
        ((H.posEdgesFinset w').card,
          (Set.toFinite V(H)).toFinset.card - (H.tightVertsFinset w').card)
        ((H.posEdgesFinset w).card,
          (Set.toFinite V(H)).toFinset.card - (H.tightVertsFinset w).card) := by
  classical
  let V₀ : Finset V := (Set.toFinite V(H)).toFinset
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  let Epos := H.posEdgesFinset w
  let T := H.tightVertsFinset w
  obtain ⟨c, e_nz, hc_tot, hc_nz, hc_T₀⟩ := exists_nonneg_sum_ker_of_not_linearIndependent hdep
  have hc_T : ∀ v : ↥T, ∑ e : ↥Epos, (if (v : V) ∈ (e : Set V) then c e else 0) = 0 := fun v ↦
    (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans (hc_T₀ v)
  let d : Set V → ℝ := fun e ↦ if he : e ∈ Epos then c ⟨e, he⟩ else 0
  let δ : V → ℝ := fun v ↦ ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, d e
  have hsub_pos : Epos ⊆ E₀ := Finset.filter_subset _ _
  have hδ_eq : ∀ v : V, δ v = ∑ e : ↥Epos, if v ∈ (e : Set V) then c e else 0 := fun v ↦ by
    rw [show δ v = _ from H.sum_incEdges_eq_sum_edgeSet_ite d v,
      ← Finset.sum_subset hsub_pos (fun e _ he_npos ↦ by simp [d, he_npos]),
      ← Finset.sum_attach Epos]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [d, e.property]
  have hδ_T : ∀ v ∈ T, δ v = 0 := fun v hv ↦ (hδ_eq v).trans (hc_T ⟨v, hv⟩)
  let A_edge : Finset ↥Epos := Finset.univ.filter fun e ↦ c e < 0
  let t_edge : ↥Epos → ℝ := fun e ↦ w e.val / (-c e)
  let A_vert : Finset V := (V₀ \ T).filter fun v ↦ 0 < δ v
  let t_vert : V → ℝ := fun v ↦ (1 - H.vertexLoad w v) / δ v
  let S : Finset ℝ := A_edge.image t_edge ∪ A_vert.image t_vert
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.image_eq_empty,
      Finset.image_eq_empty] at hS_emp
    have hc_nonneg : ∀ e : ↥Epos, 0 ≤ c e := fun e ↦ by
      by_contra hlt
      exact Finset.notMem_empty e
        (hS_emp.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, not_le.mp hlt⟩)
    have hc_pos : 0 < c e_nz := lt_of_le_of_ne (hc_nonneg e_nz) hc_nz.symm
    have he_nz_E : e_nz.val ∈ E(H) := (mem_posEdgesFinset_iff.mp e_nz.property).1
    obtain ⟨v₀, hv₀⟩ := (hasNonemptyEdges_def H).mp hne e_nz.val he_nz_E
    have hv₀V : v₀ ∈ V₀ :=
      (Set.Finite.mem_toFinset _).mpr (H.mem_vertexSet_of_mem_edgeSet he_nz_E hv₀)
    have hδ_pos : 0 < δ v₀ := by
      rw [hδ_eq v₀]
      refine lt_of_lt_of_le hc_pos ?_
      rw [show c e_nz = if v₀ ∈ (e_nz : Set V) then c e_nz else 0 by simp [hv₀]]
      exact Finset.single_le_sum (f := fun e : ↥Epos ↦ if v₀ ∈ (e : Set V) then c e else 0)
        (fun e _ ↦ by split_ifs; exacts [hc_nonneg e, le_rfl]) (Finset.mem_univ e_nz)
    have hv₀_notT : v₀ ∉ T := fun hvT ↦ hδ_pos.ne' (hδ_T v₀ hvT)
    exact Finset.notMem_empty v₀
      (hS_emp.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv₀V, hv₀_notT⟩, hδ_pos⟩)
  let t_star : ℝ := S.min' hS_ne
  have ht_pos : 0 < t_star := by
    rcases Finset.mem_union.mp (Finset.min'_mem S hS_ne) with hmem_e | hmem_v
    · obtain ⟨e, heA, ht_eq⟩ := Finset.mem_image.mp hmem_e
      rw [show t_star = t_edge e from ht_eq.symm]
      exact div_pos (mem_posEdgesFinset_iff.mp e.property).2 (neg_pos.mpr
          (Finset.mem_filter.mp heA).2)
    · obtain ⟨v, hvA, ht_eq⟩ := Finset.mem_image.mp hmem_v
      rw [show t_star = t_vert v from ht_eq.symm]
      obtain ⟨hv_sdiff, hδv⟩ := Finset.mem_filter.mp hvA
      obtain ⟨hvV, hv_notT⟩ := Finset.mem_sdiff.mp hv_sdiff
      have hload_lt : H.vertexLoad w v < 1 :=
        lt_of_le_of_ne (hw.sum_incEdges_le_one v)
          fun h1 ↦ hv_notT (Finset.mem_filter.mpr ⟨hvV, h1⟩)
      exact div_pos (sub_pos.mpr hload_lt) hδv
  let w' : Set V → ℝ := fun e ↦ w e + t_star * d e
  have hw'_nonneg : ∀ e : Set V, 0 ≤ w' e := fun e ↦ by
    dsimp only [w', d]; split_ifs with he
    · let e' : ↥Epos := ⟨e, he⟩
      rcases le_or_gt 0 (c e') with hc0 | hclt
      · exact add_nonneg (hw.nonneg e) (mul_nonneg ht_pos.le hc0)
      · have heA : e' ∈ A_edge := Finset.mem_filter.mpr ⟨Finset.mem_univ e', hclt⟩
        have htle : t_star ≤ w e / (-c e') :=
          Finset.min'_le S _ (Finset.mem_union_left _ (Finset.mem_image_of_mem t_edge heA))
        linarith [(le_div_iff₀ (neg_pos.mpr hclt)).mp htle]
    · simp [hw.nonneg e]
  have hw'_out : ∀ e : Set V, e ∉ E(H) → w' e = 0 := fun e he ↦ by
    have he_npos : e ∉ Epos := fun h ↦ he (mem_posEdgesFinset_iff.mp h).1
    simp [w', d, he_npos, hw.eq_zero_of_notMem he]
  have hload_w' : ∀ v : V, H.vertexLoad w' v = H.vertexLoad w v + t_star * δ v := fun v ↦ by
    simp only [vertexLoad, w', δ, Finset.sum_add_distrib, Finset.mul_sum]
  have hw'_load : ∀ v : V, H.vertexLoad w' v ≤ 1 := fun v ↦ by
    by_cases hvV : v ∈ V(H)
    · have hvV₀ : v ∈ V₀ := (Set.Finite.mem_toFinset _).mpr hvV
      by_cases hvT : v ∈ T
      · rw [hload_w' v, (mem_tightVertsFinset_iff.mp hvT).2, hδ_T v hvT, mul_zero, add_zero]
      · rw [hload_w' v]
        rcases le_or_gt (δ v) 0 with hδle | hδgt
        · have hv_le : H.vertexLoad w v ≤ 1 := hw.sum_incEdges_le_one v
          linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hδle]
        · have hvA : v ∈ A_vert := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvV₀, hvT⟩, hδgt⟩
          have htle : t_star ≤ (1 - H.vertexLoad w v) / δ v :=
            Finset.min'_le S _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t_vert hvA))
          linarith [(le_div_iff₀ hδgt).mp htle]
    · simp [vertexLoad, H.incEdges_eq_empty_of_notMem hvV]
  have hweight_le : H.fracMatchingWeight w ≤ H.fracMatchingWeight w' := by
    rw [fracMatchingWeight_def, fracMatchingWeight_def]
    have hsum_d : ∑ e ∈ E₀, d e = ∑ e : ↥Epos, c e := by
      rw [← Finset.sum_subset hsub_pos (fun e _ he_npos ↦ by simp [d, he_npos]),
        ← Finset.sum_attach Epos]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [d, e.property]
    simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_d]; linarith [mul_nonneg ht_pos.le hc_tot]
  have hpos_sub : H.posEdgesFinset w' ⊆ Epos := fun e he' ↦ by
    obtain ⟨heE, hw'pos⟩ := mem_posEdgesFinset_iff.mp he'
    by_contra he_npos
    have hwe_eq : w e = 0 := le_antisymm
      (not_lt.mp fun hpos ↦ he_npos (mem_posEdgesFinset_iff.mpr ⟨heE, hpos⟩)) (hw.nonneg e)
    exact hw'pos.ne' (by simp [w', d, he_npos, hwe_eq])
  have hT_sub : T ⊆ H.tightVertsFinset w' := fun v hvT ↦ by
    obtain ⟨hvV, h1⟩ := mem_tightVertsFinset_iff.mp hvT
    exact mem_tightVertsFinset_iff.mpr ⟨hvV, by rw [hload_w' v, h1, hδ_T v hvT, mul_zero, add_zero]⟩
  refine ⟨w', ⟨hw'_nonneg, hw'_out, hw'_load⟩, hweight_le, ?_⟩
  rcases lt_or_eq_of_le (Finset.card_le_card hpos_sub) with hlt_pos | heq_pos
  · exact Prod.Lex.left _ _ hlt_pos
  · have hpos_eq : H.posEdgesFinset w' = Epos :=
      Finset.eq_of_subset_of_card_le hpos_sub heq_pos.ge
    rcases Finset.mem_union.mp (Finset.min'_mem S hS_ne) with hmem_e | hmem_v
    · obtain ⟨e, heA, ht_eq⟩ := Finset.mem_image.mp hmem_e
      have hce : c e < 0 := (Finset.mem_filter.mp heA).2
      have ht_eq' : t_star = w e.val / (-c e) := ht_eq.symm
      have hw'0 : w' e.val = 0 := by
        have h1 : (w e.val / (-c e)) * (-c e) = w e.val := div_mul_cancel₀ (w e.val) (by linarith)
        have hd_e : d e.val = c e := by simp [d, e.property]
        dsimp only [w']; rw [hd_e, ht_eq']; linarith
      have he_mem' : e.val ∈ H.posEdgesFinset w' := by rw [hpos_eq]; exact e.property
      exact absurd hw'0 (mem_posEdgesFinset_iff.mp he_mem').2.ne'
    · obtain ⟨v, hvA, ht_eq⟩ := Finset.mem_image.mp hmem_v
      obtain ⟨hv_sdiff, hδv⟩ := Finset.mem_filter.mp hvA
      obtain ⟨hvV₀, hv_notT⟩ := Finset.mem_sdiff.mp hv_sdiff
      have ht_eq' : t_star = (1 - H.vertexLoad w v) / δ v := ht_eq.symm
      have hload1 : H.vertexLoad w' v = 1 := by
        rw [hload_w' v, ht_eq']
        linarith [div_mul_cancel₀ (1 - H.vertexLoad w v) hδv.ne']
      have hv_inT' : v ∈ H.tightVertsFinset w' :=
        mem_tightVertsFinset_iff.mpr ⟨(Set.Finite.mem_toFinset _).mp hvV₀, hload1⟩
      have hcard_T : T.card < (H.tightVertsFinset w').card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heqT ↦ hv_notT (heqT ▸ hv_inT')⟩)
      have hcard_V : (H.tightVertsFinset w').card ≤ V₀.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      change Prod.Lex (· < ·) (· < ·)
        ((H.posEdgesFinset w').card, V₀.card - (H.tightVertsFinset w').card)
        (Epos.card, V₀.card - T.card)
      exact heq_pos ▸ Prod.Lex.right _ (by omega)

/-- **Carathéodory extreme-point support reduction for fractional matchings.** On a finite ground
type `V`, if `H` has nonempty hyperedges, every fractional matching `w₀` of `H` can be upgraded
without decreasing total weight to a fractional matching `w` whose restricted `{0, 1}` incidence
vectors `H.tightIncVec w` on tight vertices are `ℝ`-linearly independent. -/
theorem HasNonemptyEdges.exists_linearIndependent_tightIncVec_of_isFracMatching {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {w₀ : Set V → ℝ} (hw₀ : H.IsFracMatching' w₀) :
    ∃ w : Set V → ℝ, H.IsFracMatching' w ∧ H.fracMatchingWeight w₀ ≤ H.fracMatchingWeight w ∧
      LinearIndependent ℝ (H.tightIncVec w) := by
  let rel : (Set V → ℝ) → (Set V → ℝ) → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·)) fun w ↦
      ((H.posEdgesFinset w).card,
        (Set.toFinite V(H)).toFinset.card - (H.tightVertsFinset w).card)
  have hwf : WellFounded rel := InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine hwf.induction
    (C := fun w ↦ H.IsFracMatching' w → ∃ w', H.IsFracMatching' w' ∧
      H.fracMatchingWeight w ≤ H.fracMatchingWeight w' ∧ LinearIndependent ℝ (H.tightIncVec w'))
    w₀ (fun w ih hw ↦ ?_) hw₀
  by_cases hli : LinearIndependent ℝ (H.tightIncVec w)
  · exact ⟨w, hw, le_rfl, hli⟩
  · obtain ⟨w', hw', hwt, hrel⟩ := exists_perturbation_of_not_linearIndependent hne hw hli
    obtain ⟨w'', hw'', hwt', hli''⟩ := ih w' hrel hw'
    exact ⟨w'', hw'', hwt.trans hwt', hli''⟩

/-- When `H.tightIncVec w` is `ℝ`-linearly independent, `w` has at most as many positive-weight
hyperedges as tight vertices. -/
theorem card_posEdgesFinset_le_card_tightVertsFinset {H : Hypergraph V} {w : Set V → ℝ}
    (hli : LinearIndependent ℝ (H.tightIncVec w)) :
    (H.posEdgesFinset w).card ≤ (H.tightVertsFinset w).card := by
  have h1 := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h1

end ExtremePointSupport

section TriangleSharpness

private lemma sum_incEdges_indicator_half_le_one {V : Type*} [Finite V] {H : Hypergraph V} {v : V}
    {a b : Set V} (hab : a ≠ b) (ha : a ∈ E(H)) (hb : b ∈ E(H))
    (hiff : ∀ e ∈ E(H), v ∈ e → e = a ∨ e = b) (hva : v ∈ a) (hvb : v ∈ b) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset,
      E(H).indicator (fun _ ↦ (1 / 2 : ℝ)) e ≤ 1 := by
  classical
  have hinc : (Set.toFinite (H.incEdges v)).toFinset = {a, b} := by
    ext e; simp only [Set.Finite.mem_toFinset, mem_incEdges_iff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨he, hv⟩ ↦ hiff e he hv, by rintro (rfl | rfl); exacts [⟨ha, hva⟩, ⟨hb, hvb⟩]⟩
  rw [hinc, Finset.sum_pair hab, Set.indicator_of_mem ha, Set.indicator_of_mem hb]; norm_num

/-- The uniform `1 / 2` hyperedge weight on `triangleHypergraphFinThree` (`K_3` on `Fin 3`). -/
noncomputable def triangleHalfMatching : Set (Fin 3) → ℝ :=
  E(triangleHypergraphFinThree).indicator fun _ ↦ (1 / 2 : ℝ)

lemma triangleHalfMatching_def :
    triangleHalfMatching = E(triangleHypergraphFinThree).indicator fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp]
theorem triangleHalfMatching_apply (e : Set (Fin 3)) :
    triangleHalfMatching e = E(triangleHypergraphFinThree).indicator (fun _ ↦ (1 / 2 : ℝ)) e := by
  rfl

private lemma triangle_edges_ne :
    ({0, 1} : Set (Fin 3)) ≠ {1, 2} ∧ ({0, 1} : Set (Fin 3)) ≠ {0, 2} ∧
      ({1, 2} : Set (Fin 3)) ≠ {0, 2} :=
  ⟨fun h ↦ by have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ (by simp); simp at this⟩

/-- `triangleHalfMatching` is a fractional matching of `triangleHypergraphFinThree`. -/
theorem isFracMatching_triangleHalfMatching :
    triangleHypergraphFinThree.IsFracMatching' triangleHalfMatching := by
  obtain ⟨h01_12, h01_02, h12_02⟩ := triangle_edges_ne
  refine ⟨fun e ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) e,
    fun e he ↦ Set.indicator_of_notMem he _, fun v ↦ ?_⟩
  rw [triangleHalfMatching_def]; fin_cases v
  · exact sum_incEdges_indicator_half_le_one h01_02 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one h01_12 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one h12_02 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)

/-- On `triangleHypergraphFinThree`, `triangleHalfMatching` has total weight `3 / 2`. -/
@[simp]
theorem fracMatchingWeight_triangleHalfMatching :
    triangleHypergraphFinThree.fracMatchingWeight triangleHalfMatching = 3 / 2 := by
  obtain ⟨h01_12, h01_02, h12_02⟩ := triangle_edges_ne
  have hE : (Set.toFinite E(triangleHypergraphFinThree)).toFinset = {{0, 1}, {1, 2}, {0, 2}} := by
    ext e; simp [triangleHypergraphFinThree_edgeSet]
  rw [fracMatchingWeight_def, hE, Finset.sum_insert (by simp [h01_12, h01_02]),
    Finset.sum_pair h12_02]
  norm_num [triangleHalfMatching_def, triangleHypergraphFinThree_edgeSet]

/-- On `triangleHypergraphFinThree` (`K_3`), the fractional matching weight `3 / 2` of
`triangleHalfMatching` strictly exceeds the integral matching number `ν(K_3) = 1`. -/
theorem matchingNum_lt_fracMatchingWeight_triangleHalfMatching :
    (triangleHypergraphFinThree.matchingNum.toNat : ℝ) <
      triangleHypergraphFinThree.fracMatchingWeight triangleHalfMatching := by
  rw [matchingNum_triangleHypergraphFinThree, fracMatchingWeight_triangleHalfMatching]; norm_num

end TriangleSharpness

end Hypergraph
