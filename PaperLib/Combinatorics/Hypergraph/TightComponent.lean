module

public import PaperLib.Combinatorics.RandomHypergraph.Basic
public import Mathlib.Combinatorics.SetFamily.Shadow

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Tight Components, Fractional Matchings, and Codegree Density in Uniform Hypergraphs

This module develops two-colour edge slices, fractional matchings, tight pseudo-walks, tight
components, and quantitative `(μ, α)`-codegree density for finite `k`-uniform hypergraphs
(`TauCeti.UniformHypergraph k V`), reusing `TauCeti.UniformHypergraph.IsMatching` from
`PaperLib.Combinatorics.RandomHypergraph.Basic`:

1. **Two-colour hyperedge slices**: `TauCeti.UniformHypergraph.colorClass` and partition/symmetry
   lemmas.
2. **Fractional and `1/r`-unit fractional matchings**: `IsFracMatching`, `fracMatchingWeight`,
   `IsUnitFracMatching`, disjoint-support additivity, `(k + 1)`-clique `1/k`-fractional matchings,
   the star-avoiding fractional matching lemma, and standalone hyperedge-family helpers
   (`Combinatorics.matchingVerts`, `Combinatorics.matchingIndicator`,
   `Combinatorics.cliqueFracMatching`).
3. **Tight pseudo-walks and tight components**: `Combinatorics.TightStep`,
   `IsTightPseudoWalk`, `IsClosedTightPseudoWalk`, `TightlyConnected`, `tightComponentOf`,
   `IsTightComponent`, `tightComponents`, pairwise disjointness of edge sets and lower shadows,
   edge and shadow partitions, and monochromatic tight components (`IsMonoTightComponent`).
4. **`(μ, α)`-codegree density**: `IsCodegreeDense`, parameter monotonicity, positive-codegree
   lower bounds, edge-count lower bounds (`IsCodegreeDense.card_edges_ge`), asymptotic codegree
   density of complete uniform hypergraphs (`isCodegreeDense_complete_of_large`), and concrete
   `[Nontrivial]` separation witnesses.

## Main declarations

- `TauCeti.UniformHypergraph.colorClass`, `edges_colorClass_subset`, `disjoint_edges_colorClass`,
  `edges_colorClass_false_union_true`, `card_edges_colorClass_false_add_true`, `colorClass_swap`
- `Combinatorics.matchingVerts`, `Combinatorics.matchingIndicator`,
  `Combinatorics.cliqueFracMatching`, `Combinatorics.TightStep`
- `TauCeti.UniformHypergraph.IsFracMatching`, `fracMatchingWeight`, `IsUnitFracMatching`,
  `card_matchingVerts`, `IsMatching.mul_card_le_card`, `IsFracMatching.le_one`,
  `IsFracMatching.mul_fracMatchingWeight_le_card`, `isUnitFracMatching_one_iff_exists_isMatching`,
  `isUnitFracMatching_of_dvd`, `isUnitFracMatching_cliqueFracMatching`,
  `isUnitFracMatching_starAvoid`
- `TauCeti.UniformHypergraph.IsTightPseudoWalk`, `IsClosedTightPseudoWalk`, `TightlyConnected`,
  `tightComponentOf`, `IsTightComponent`, `tightComponents`, `IsMonoTightComponent`,
  `tightlyConnected_iff_exists_isTightPseudoWalk`, `disjoint_edges_of_ne_tightComponent`,
  `disjoint_shadow_of_ne_tightComponent`, `biUnion_edges_tightComponents`,
  `sum_card_edges_tightComponents`, `sum_card_shadow_tightComponents`,
  `mem_monoTightComponent_of_subset_union_card_succ`
- `TauCeti.UniformHypergraph.IsCodegreeDense`, `IsCodegreeDense.mono`,
  `IsCodegreeDense.codegree_ge_of_subset_edge`, `IsCodegreeDense.card_edges_ge`,
  `TauCeti.UniformHypergraph.isCodegreeDense_complete_of_large`,
  `Combinatorics.exists_nontrivial_tightComponent_witnesses`

## References

* David Conlon, Jacob Fox, Benjamin Gunby, Xiaoyu He, Dhruv Mubayi, et al., *On Off-Diagonal
  Hypergraph Ramsey Numbers*, arXiv:2404.02021 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped FinsetFamily

/-! ### 1. Standalone Hyperedge-Family Helpers -/

namespace Combinatorics

section HyperedgeHelpers

variable {k : ℕ} {V : Type*}

/-- The finite set of vertices covered by a collection of hyperedges `M`. -/
def matchingVerts [DecidableEq V] (M : Finset (Finset V)) : Finset V := M.biUnion id

lemma matchingVerts_def [DecidableEq V] (M : Finset (Finset V)) :
    matchingVerts M = M.biUnion id := by rfl

@[simp, grind =] lemma mem_matchingVerts_iff [DecidableEq V] {M : Finset (Finset V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v ∈ e := by rw [matchingVerts_def, mem_biUnion]; rfl

/-- The indicator function `e ↦ if e ∈ M then 1 else 0` of a collection of hyperedges `M`. -/
def matchingIndicator [DecidableEq V] (M : Finset (Finset V)) : Finset V → ℝ :=
  fun e ↦ if e ∈ M then 1 else 0

lemma matchingIndicator_def [DecidableEq V] (M : Finset (Finset V)) :
    matchingIndicator M = fun e ↦ if e ∈ M then 1 else 0 := by rfl

@[simp, grind =] lemma matchingIndicator_apply [DecidableEq V] (M : Finset (Finset V))
    (e : Finset V) : matchingIndicator M e = if e ∈ M then 1 else 0 := by rfl

/-- The uniform `1/k`-weight assignment supported on all `k`-element subsets of a vertex set `S`. -/
noncomputable def cliqueFracMatching [DecidableEq V] (k : ℕ) (S : Finset V) : Finset V → ℝ :=
  fun e ↦ if e ∈ S.powersetCard k then (1 : ℝ) / (k : ℝ) else 0

lemma cliqueFracMatching_def [DecidableEq V] (k : ℕ) (S : Finset V) :
    cliqueFracMatching k S = fun e ↦ if e ∈ S.powersetCard k then (1 : ℝ) / (k : ℝ) else 0 := by
  rfl

@[simp, grind =] lemma cliqueFracMatching_apply [DecidableEq V] (k : ℕ) (S e : Finset V) :
    cliqueFracMatching k S e = if e ∈ S.powersetCard k then (1 : ℝ) / (k : ℝ) else 0 := by rfl

/-- Two finsets `e₁, e₂ : Finset V` are **tightly adjacent** if they share at least `k - 1`
vertices. -/
def TightStep [DecidableEq V] (k : ℕ) (e₁ e₂ : Finset V) : Prop := k - 1 ≤ #(e₁ ∩ e₂)

lemma tightStep_def [DecidableEq V] (k : ℕ) (e₁ e₂ : Finset V) :
    TightStep k e₁ e₂ = (k - 1 ≤ #(e₁ ∩ e₂)) := by rfl

@[simp, grind =] lemma tightStep_iff [DecidableEq V] {k : ℕ} {e₁ e₂ : Finset V} :
    TightStep k e₁ e₂ ↔ k - 1 ≤ #(e₁ ∩ e₂) := Iff.rfl

lemma tightStep_symm [DecidableEq V] {e₁ e₂ : Finset V} (h : TightStep k e₁ e₂) :
    TightStep k e₂ e₁ := by
  rwa [tightStep_iff, inter_comm]

lemma tightStep_self_of_card [DecidableEq V] {e : Finset V} (he : k - 1 ≤ #e) :
    TightStep k e e := by
  simpa [tightStep_iff] using he

end HyperedgeHelpers

end Combinatorics

namespace TauCeti.UniformHypergraph

open Combinatorics

/-! ### 2. Two-Colour Hyperedge Slices -/

section ColorClass

variable {k : ℕ} {V : Type*}

/-- The Boolean colour class `{e ∈ H.edges | c e = b}` of a `k`-uniform hypergraph `H` under a
two-colouring `c : Finset V → Bool`. -/
def colorClass (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool) :
    UniformHypergraph k V where
  edges := H.edges.filter (fun e ↦ c e = b)
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `H.colorClass c b`. -/
lemma colorClass_def (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool) :
    H.colorClass c b =
      ⟨H.edges.filter (fun e ↦ c e = b), fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by
  rfl

/-- The hyperedge finset of `H.colorClass c b`. -/
lemma edges_colorClass (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool) :
    (H.colorClass c b).edges = H.edges.filter (fun e ↦ c e = b) := by rfl

/-- Membership characterization of `(H.colorClass c b).edges`. -/
@[simp, grind =] lemma mem_edges_colorClass_iff {H : UniformHypergraph k V} {c : Finset V → Bool}
    {b : Bool} {e : Finset V} :
    e ∈ (H.colorClass c b).edges ↔ e ∈ H.edges ∧ c e = b := by
  rw [edges_colorClass, mem_filter]

/-- Every colour class has hyperedges contained in `H.edges`. -/
theorem edges_colorClass_subset (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool) :
    (H.colorClass c b).edges ⊆ H.edges := by
  rw [edges_colorClass]
  exact filter_subset _ _

/-- The `false` and `true` colour classes of `H` have disjoint edge sets. -/
theorem disjoint_edges_colorClass (H : UniformHypergraph k V) (c : Finset V → Bool) :
    Disjoint (H.colorClass c false).edges (H.colorClass c true).edges :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦
    Bool.false_ne_true ((mem_edges_colorClass_iff.mp h0).2.symm.trans
      (mem_edges_colorClass_iff.mp h1).2)

/-- The `false` and `true` colour classes partition `H.edges`. -/
theorem edges_colorClass_false_union_true [DecidableEq V] (H : UniformHypergraph k V)
    (c : Finset V → Bool) :
    (H.colorClass c false).edges ∪ (H.colorClass c true).edges = H.edges := by
  ext e
  simp only [mem_union, mem_edges_colorClass_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    cases hce : c e
    · exact Or.inl ⟨he, rfl⟩
    · exact Or.inr ⟨he, rfl⟩

/-- The hyperedge counts of the `false` and `true` colour classes sum to `#H.edges`. -/
theorem card_edges_colorClass_false_add_true (H : UniformHypergraph k V) (c : Finset V → Bool) :
    #(H.colorClass c false).edges + #(H.colorClass c true).edges = #H.edges := by
  classical
  rw [← card_union_of_disjoint (disjoint_edges_colorClass H c),
    edges_colorClass_false_union_true]

/-- Swapping Boolean colours swaps the colour classes. -/
theorem colorClass_swap (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool) :
    H.colorClass (fun e ↦ !c e) b = H.colorClass c (!b) := by
  ext e
  simp only [mem_edges_colorClass_iff]
  cases c e <;> cases b <;> simp

end ColorClass

/-! ### 3. Matchings and Fractional Matchings -/

section Matchings

variable {k : ℕ} {V : Type*}

/-- A matching `M` in a `k`-uniform hypergraph covers exactly `k * #M` vertices. -/
theorem card_matchingVerts [DecidableEq V] {H : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : H.IsMatching M) : #(matchingVerts M) = k * #M := by
  rw [matchingVerts_def, hM.card_biUnion, mul_comm]

/-- Any matching `M` in a `k`-uniform hypergraph on `V` satisfies `k * #M ≤ Fintype.card V`. -/
theorem IsMatching.mul_card_le_card [Fintype V] {H : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : H.IsMatching M) : k * #M ≤ Fintype.card V := by
  rw [mul_comm]; exact hM.card_mul_le

/-- A weight function `φ : Finset V → ℝ` is a **fractional matching** of `H` if `φ ≥ 0`, `φ`
vanishes outside `H.edges`, and `∑_{e ∈ H, v ∈ e} φ(e) ≤ 1` for every `v : V`. -/
def IsFracMatching [DecidableEq V] (H : UniformHypergraph k V) (φ : Finset V → ℝ) : Prop :=
  (∀ e, 0 ≤ φ e) ∧ (∀ e, e ∉ H.edges → φ e = 0) ∧
    (∀ v : V, ∑ e ∈ H.edges.filter (v ∈ ·), φ e ≤ 1)

lemma isFracMatching_def [DecidableEq V] (H : UniformHypergraph k V) (φ : Finset V → ℝ) :
    H.IsFracMatching φ = ((∀ e, 0 ≤ φ e) ∧ (∀ e, e ∉ H.edges → φ e = 0) ∧
      (∀ v : V, ∑ e ∈ H.edges.filter (v ∈ ·), φ e ≤ 1)) := by rfl

@[simp, grind =] lemma isFracMatching_iff [DecidableEq V] {H : UniformHypergraph k V}
    {φ : Finset V → ℝ} :
    H.IsFracMatching φ ↔ (∀ e, 0 ≤ φ e) ∧ (∀ e, e ∉ H.edges → φ e = 0) ∧
      (∀ v : V, ∑ e ∈ H.edges.filter (v ∈ ·), φ e ≤ 1) := Iff.rfl

/-- When `1 ≤ k`, every hyperedge weight of a fractional matching is at most `1`. -/
theorem IsFracMatching.le_one [DecidableEq V] {H : UniformHypergraph k V} {φ : Finset V → ℝ}
    (hk : 1 ≤ k) (hφ : H.IsFracMatching φ) (e : Finset V) : φ e ≤ 1 := by
  by_cases he : e ∈ H.edges
  · obtain ⟨v, hv⟩ := card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e)
    exact (single_le_sum (fun f _ ↦ hφ.1 f) (mem_filter.mpr ⟨he, hv⟩)).trans (hφ.2.2 v)
  · rw [hφ.2.1 e he]; exact zero_le_one

lemma IsFracMatching.mono [DecidableEq V] {H H' : UniformHypergraph k V} {φ : Finset V → ℝ}
    (hsub : H.edges ⊆ H'.edges) (hφ : H.IsFracMatching φ) : H'.IsFracMatching φ := by
  refine ⟨hφ.1, fun e he ↦ hφ.2.1 e (fun h ↦ he (hsub h)), fun v ↦ ?_⟩
  rw [(sum_subset (filter_subset_filter _ hsub) fun e he hnot ↦
    hφ.2.1 e fun h ↦ hnot (mem_filter.mpr ⟨h, (mem_filter.mp he).2⟩)).symm]
  exact hφ.2.2 v

/-- The total weight `∑ e ∈ H.edges, φ e` of a weight function `φ` on `H`. -/
def fracMatchingWeight (H : UniformHypergraph k V) (φ : Finset V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, φ e

lemma fracMatchingWeight_def (H : UniformHypergraph k V) (φ : Finset V → ℝ) :
    H.fracMatchingWeight φ = ∑ e ∈ H.edges, φ e := by rfl

lemma IsFracMatching.fracMatchingWeight_nonneg [DecidableEq V] {H : UniformHypergraph k V}
    {φ : Finset V → ℝ} (hφ : H.IsFracMatching φ) : 0 ≤ H.fracMatchingWeight φ :=
  sum_nonneg fun e _ ↦ hφ.1 e

lemma IsFracMatching.fracMatchingWeight_mono_eq [DecidableEq V] {H H' : UniformHypergraph k V}
    {φ : Finset V → ℝ} (hsub : H.edges ⊆ H'.edges) (hφ : H.IsFracMatching φ) :
    H'.fracMatchingWeight φ = H.fracMatchingWeight φ :=
  (sum_subset hsub fun e _ he ↦ hφ.2.1 e he).symm

lemma fracMatchingWeight_add (H : UniformHypergraph k V) (φ₁ φ₂ : Finset V → ℝ) :
    H.fracMatchingWeight (fun e ↦ φ₁ e + φ₂ e) =
      H.fracMatchingWeight φ₁ + H.fracMatchingWeight φ₂ := by
  rw [fracMatchingWeight_def, fracMatchingWeight_def, fracMatchingWeight_def, sum_add_distrib]

/-- Double-counting upper bound: `k * H.fracMatchingWeight φ ≤ Fintype.card V`. -/
theorem IsFracMatching.mul_fracMatchingWeight_le_card [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {φ : Finset V → ℝ} (hφ : H.IsFracMatching φ) :
    (k : ℝ) * H.fracMatchingWeight φ ≤ Fintype.card V := by
  rw [fracMatchingWeight_def, mul_sum]
  have hterm : ∀ e ∈ H.edges, (k : ℝ) * φ e = ∑ v : V, if v ∈ e then φ e else 0 := fun e he ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, H.edge_card e he]
  rw [sum_congr rfl hterm, sum_comm]; simp_rw [← sum_filter]
  exact (sum_le_sum fun v _ ↦ hφ.2.2 v).trans_eq (by simp)

/-- A fractional matching `φ` of `H` is a **`1/r`-unit fractional matching** if every hyperedge
`e ∈ H.edges` receives weight `m / r` for some natural number `m ≤ r`. -/
def IsUnitFracMatching [DecidableEq V] (H : UniformHypergraph k V) (r : ℕ) (φ : Finset V → ℝ) :
    Prop :=
  H.IsFracMatching φ ∧ ∀ e ∈ H.edges, ∃ m : ℕ, m ≤ r ∧ φ e = (m : ℝ) / (r : ℝ)

lemma isUnitFracMatching_def [DecidableEq V] (H : UniformHypergraph k V) (r : ℕ)
    (φ : Finset V → ℝ) :
    H.IsUnitFracMatching r φ =
      (H.IsFracMatching φ ∧ ∀ e ∈ H.edges, ∃ m : ℕ, m ≤ r ∧ φ e = (m : ℝ) / (r : ℝ)) := by rfl

@[simp, grind =] lemma isUnitFracMatching_iff [DecidableEq V] {H : UniformHypergraph k V} {r : ℕ}
    {φ : Finset V → ℝ} :
    H.IsUnitFracMatching r φ ↔
      H.IsFracMatching φ ∧ ∀ e ∈ H.edges, ∃ m : ℕ, m ≤ r ∧ φ e = (m : ℝ) / (r : ℝ) := Iff.rfl

lemma IsUnitFracMatching.isFracMatching [DecidableEq V] {H : UniformHypergraph k V} {r : ℕ}
    {φ : Finset V → ℝ} (hφ : H.IsUnitFracMatching r φ) : H.IsFracMatching φ := hφ.1

lemma IsUnitFracMatching.mono [DecidableEq V] {H H' : UniformHypergraph k V} {r : ℕ}
    {φ : Finset V → ℝ} (hsub : H.edges ⊆ H'.edges) (hφ : H.IsUnitFracMatching r φ) :
    H'.IsUnitFracMatching r φ := by
  refine ⟨hφ.1.mono hsub, fun e _ ↦ ?_⟩
  by_cases he : e ∈ H.edges
  · exact hφ.2 e he
  · exact ⟨0, Nat.zero_le r, by simp [hφ.1.2.1 e he]⟩

/-- If `1 ≤ r` and `d ∣ r`, every `1/d`-unit fractional matching is a `1/r`-unit fractional
matching. -/
theorem isUnitFracMatching_of_dvd [DecidableEq V] {H : UniformHypergraph k V} {d r : ℕ}
    (hr : 1 ≤ r) (hdvd : d ∣ r) {φ : Finset V → ℝ}
    (hφ : H.IsUnitFracMatching d φ) : H.IsUnitFracMatching r φ := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 1 ≤ q := by
    by_contra hq0
    have hq' : q = 0 := by omega
    rw [hq', mul_zero] at hr; omega
  refine ⟨hφ.1, fun e he ↦ ?_⟩
  obtain ⟨m, hmd, hmeq⟩ := hφ.2 e he
  refine ⟨m * q, Nat.mul_le_mul_right q hmd, ?_⟩
  rw [hmeq, Nat.cast_mul, Nat.cast_mul]
  exact (mul_div_mul_right (m : ℝ) (d : ℝ) (Nat.cast_ne_zero.mpr (by omega))).symm

/-- The indicator of a matching `M` in `H` is a fractional matching of `H`. -/
theorem isFracMatching_matchingIndicator [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : H.IsMatching M) : H.IsFracMatching (matchingIndicator M) := by
  have hM' := isMatching_iff.mp hM
  refine ⟨fun e ↦ by rw [matchingIndicator_apply]; split_ifs <;> norm_num,
    fun e he ↦ by
      have hnot : e ∉ M := fun h ↦ he (hM'.1 h)
      rw [matchingIndicator_apply]; simp only [hnot, ↓reduceIte],
    fun v ↦ ?_⟩
  have hEq : (H.edges.filter (v ∈ ·)).filter (· ∈ M) = M.filter (v ∈ ·) := by
    ext e; simp only [mem_filter]
    exact ⟨fun ⟨⟨_, hv⟩, heM⟩ ↦ ⟨heM, hv⟩, fun ⟨heM, hv⟩ ↦ ⟨⟨hM'.1 heM, hv⟩, heM⟩⟩
  simp_rw [matchingIndicator_apply]; rw [← sum_filter, hEq, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
    by_contra hne
    exact disjoint_left.mp (hM'.2 (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne)
      (mem_filter.mp h₁).2 (mem_filter.mp h₂).2

/-- For `1 ≤ r`, the indicator of a matching `M` in `H` is a `1/r`-unit fractional matching. -/
theorem isUnitFracMatching_matchingIndicator [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} {r : ℕ} (hr : 1 ≤ r) (hM : H.IsMatching M) :
    H.IsUnitFracMatching r (matchingIndicator M) := by
  refine ⟨isFracMatching_matchingIndicator hM, fun e _ ↦ ?_⟩
  by_cases he : e ∈ M
  · exact ⟨r, le_rfl, by simp [he, Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]⟩
  · exact ⟨0, Nat.zero_le r, by simp [he]⟩

/-- The fractional matching weight of `matchingIndicator M` equals `#M` whenever `M ⊆ H.edges`. -/
theorem fracMatchingWeight_matchingIndicator [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hsub : M ⊆ H.edges) :
    H.fracMatchingWeight (matchingIndicator M) = (#M : ℝ) := by
  rw [fracMatchingWeight_def]; simp_rw [matchingIndicator_apply]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul, mul_one]

/-- `φ` is a `1/1`-unit fractional matching of `H` iff `φ = matchingIndicator M` for a matching
`M` of `H`. -/
theorem isUnitFracMatching_one_iff_exists_isMatching [DecidableEq V] {H : UniformHypergraph k V}
    {φ : Finset V → ℝ} :
    H.IsUnitFracMatching 1 φ ↔
      ∃ M : Finset (Finset V), H.IsMatching M ∧ φ = matchingIndicator M := by
  constructor
  · intro hφ
    let M : Finset (Finset V) := H.edges.filter (fun e ↦ φ e = 1)
    have hval : ∀ e ∈ H.edges, φ e = 0 ∨ φ e = 1 := fun e he ↦ by
      obtain ⟨m, hm1, hmeq⟩ := hφ.2 e he
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact Or.inl (by simpa using hmeq)
      · exact Or.inr (by simpa using hmeq)
    have hM : H.IsMatching M := by
      refine isMatching_iff.mpr ⟨filter_subset _ _, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
      rcases mem_filter.mp (mem_coe.mp h₁) with ⟨he₁, hφ₁⟩
      rcases mem_filter.mp (mem_coe.mp h₂) with ⟨he₂, hφ₂⟩
      rw [Function.onFun, id_eq, disjoint_left]; intro v hv₁ hv₂
      have hpair : ({e₁, e₂} : Finset (Finset V)) ⊆ H.edges.filter (v ∈ ·) := fun e he ↦ by
        rcases mem_insert.mp he with rfl | he'
        · exact mem_filter.mpr ⟨he₁, hv₁⟩
        · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨he₂, hv₂⟩
      have hle := sum_le_sum_of_subset_of_nonneg hpair (fun e _ _ ↦ hφ.1.1 e)
      rw [sum_pair hne, hφ₁, hφ₂] at hle; linarith [hφ.1.2.2 v]
    refine ⟨M, hM, funext fun e ↦ ?_⟩
    rw [matchingIndicator_apply]
    by_cases he : e ∈ H.edges
    · rcases hval e he with h0 | h1
      · have hnot : e ∉ M := by simp [M, h0]
        simp [hnot, h0]
      · have hmem : e ∈ M := mem_filter.mpr ⟨he, h1⟩
        simp [hmem, h1]
    · have hnot : e ∉ M := fun h ↦ he ((isMatching_iff.mp hM).1 h)
      simp [hnot, hφ.1.2.1 e he]
  · rintro ⟨M, hM, rfl⟩; exact isUnitFracMatching_matchingIndicator le_rfl hM

/-- The sum of two fractional matchings with vertex-disjoint supports is a fractional matching. -/
theorem IsFracMatching.add_of_disjoint_support [DecidableEq V] {H : UniformHypergraph k V}
    {φ₁ φ₂ : Finset V → ℝ} (h₁ : H.IsFracMatching φ₁) (h₂ : H.IsFracMatching φ₂)
    (hdisj : ∀ e₁ ∈ H.edges, 0 < φ₁ e₁ → ∀ e₂ ∈ H.edges, 0 < φ₂ e₂ → Disjoint e₁ e₂) :
    H.IsFracMatching (fun e ↦ φ₁ e + φ₂ e) := by
  refine ⟨fun e ↦ add_nonneg (h₁.1 e) (h₂.1 e),
    fun e he ↦ by dsimp only; rw [h₁.2.1 e he, h₂.2.1 e he, add_zero], fun v ↦ ?_⟩
  rw [sum_add_distrib]
  by_cases hv₁ : ∃ e₁ ∈ H.edges.filter (v ∈ ·), 0 < φ₁ e₁
  · obtain ⟨e₁, he₁, hpos₁⟩ := hv₁
    have hzero₂ : ∀ e₂ ∈ H.edges.filter (v ∈ ·), φ₂ e₂ = 0 := fun e₂ he₂ ↦ by
      by_contra hne
      exact disjoint_left.mp
        (hdisj e₁ (mem_filter.mp he₁).1 hpos₁ e₂ (mem_filter.mp he₂).1
          (lt_of_le_of_ne (h₂.1 e₂) (Ne.symm hne)))
        (mem_filter.mp he₁).2 (mem_filter.mp he₂).2
    rw [sum_eq_zero hzero₂, add_zero]; exact h₁.2.2 v
  · push Not at hv₁
    rw [sum_eq_zero fun e₁ he₁ ↦ le_antisymm (hv₁ e₁ he₁) (h₁.1 e₁), zero_add]; exact h₂.2.2 v

/-- When `1 ≤ k`, the sum of two `1/r`-unit fractional matchings with vertex-disjoint supports is
a `1/r`-unit fractional matching. -/
theorem IsUnitFracMatching.add_of_disjoint_support [DecidableEq V] {H : UniformHypergraph k V}
    {r : ℕ} {φ₁ φ₂ : Finset V → ℝ} (hk : 1 ≤ k)
    (h₁ : H.IsUnitFracMatching r φ₁) (h₂ : H.IsUnitFracMatching r φ₂)
    (hdisj : ∀ e₁ ∈ H.edges, 0 < φ₁ e₁ → ∀ e₂ ∈ H.edges, 0 < φ₂ e₂ → Disjoint e₁ e₂) :
    H.IsUnitFracMatching r (fun e ↦ φ₁ e + φ₂ e) := by
  refine ⟨h₁.1.add_of_disjoint_support h₂.1 hdisj, fun e he ↦ ?_⟩
  dsimp only
  by_cases hpos₁ : 0 < φ₁ e
  · have hzero₂ : φ₂ e = 0 := by
      by_contra hne
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e)
      exact disjoint_left.mp
        (hdisj e he hpos₁ e he (lt_of_le_of_ne (h₂.1.1 e) (Ne.symm hne))) hv hv
    rw [hzero₂, add_zero]; exact h₁.2 e he
  · rw [le_antisymm (not_lt.mp hpos₁) (h₁.1.1 e), zero_add]; exact h₂.2 e he

/-- On any `(k + 1)`-element clique `S` (`1 ≤ k`) in `H`, `cliqueFracMatching k S` is a `1/k`-unit
fractional matching of `H`. -/
theorem isUnitFracMatching_cliqueFracMatching [DecidableEq V] {H : UniformHypergraph k V}
    {S : Finset V} (hk : 1 ≤ k) (hS : #S = k + 1) (hsub : S.powersetCard k ⊆ H.edges) :
    H.IsUnitFracMatching k (cliqueFracMatching k S) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨⟨fun e ↦ by rw [cliqueFracMatching_apply]; split_ifs <;> positivity,
    fun e he ↦ by
      have hnot : e ∉ S.powersetCard k := fun h ↦ he (hsub h)
      rw [cliqueFracMatching_apply]; simp only [hnot, ↓reduceIte],
    fun v ↦ ?_⟩, fun e _ ↦ ?_⟩
  · have hfilt : (H.edges.filter (v ∈ ·)).filter (· ∈ S.powersetCard k) =
        (S.powersetCard k).filter (v ∈ ·) := by
      ext e; simp only [mem_filter]
      exact ⟨fun ⟨⟨_, hv⟩, heS⟩ ↦ ⟨heS, hv⟩, fun ⟨heS, hv⟩ ↦ ⟨⟨hsub heS, hv⟩, heS⟩⟩
    simp_rw [cliqueFracMatching_apply]; rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]
    by_cases hv : v ∈ S
    · have hbij : #((S.powersetCard k).filter (v ∈ ·)) = #((S.erase v).powersetCard (k - 1)) := by
        refine card_bij (fun e _ ↦ e.erase v)
          (fun e he ↦ mem_powersetCard.mpr
            ⟨erase_subset_erase v (mem_powersetCard.mp (mem_filter.mp he).1).1, by
              rw [card_erase_of_mem (mem_filter.mp he).2,
                (mem_powersetCard.mp (mem_filter.mp he).1).2]⟩)
          (fun _ h₁ _ h₂ hEq ↦ by
            rw [← insert_erase (mem_filter.mp h₁).2, ← insert_erase (mem_filter.mp h₂).2, hEq])
          (fun f hf ↦ by
            have hvnot : v ∉ f := fun h ↦ notMem_erase v S ((mem_powersetCard.mp hf).1 h)
            refine ⟨insert v f, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv
              ((mem_powersetCard.mp hf).1.trans (erase_subset v S)),
              by rw [card_insert_of_notMem hvnot, (mem_powersetCard.mp hf).2]; omega⟩,
              mem_insert_self v f⟩, erase_insert hvnot⟩)
      rw [hbij, card_powersetCard, card_erase_of_mem hv, hS, Nat.add_sub_cancel]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right, mul_one_div_cancel hkpos.ne']
    · have hemp : (S.powersetCard k).filter (v ∈ ·) = ∅ :=
        filter_eq_empty_iff.mpr fun e he hve ↦ hv ((mem_powersetCard.mp he).1 hve)
      rw [hemp, card_empty, Nat.cast_zero, zero_mul]; exact zero_le_one
  · by_cases heS : e ∈ S.powersetCard k
    · exact ⟨1, hk, by simp [heS]⟩
    · exact ⟨0, Nat.zero_le k, by simp [heS]⟩

/-- The weight of `cliqueFracMatching k S` on a `(k + 1)`-clique `S` (`1 ≤ k`) in `H` is
`1 + 1 / k`. -/
theorem fracMatchingWeight_cliqueFracMatching [DecidableEq V] {H : UniformHypergraph k V}
    {S : Finset V} (hk : 1 ≤ k) (hS : #S = k + 1) (hsub : S.powersetCard k ⊆ H.edges) :
    H.fracMatchingWeight (cliqueFracMatching k S) = 1 + 1 / (k : ℝ) := by
  rw [fracMatchingWeight_def]; simp_rw [cliqueFracMatching_apply]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul,
    card_powersetCard, hS, Nat.choose_succ_self_right]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

/-- **Star-avoiding fractional matching lemma**: if `F ⊆ H.edges` is nonempty, `e₀ ∈ H.edges \ F`,
and no vertex `v : V` lies in every hyperedge of `insert e₀ F`, then assigning weight `1 / #F` on
`insert e₀ F` defines a `1 / #F`-unit fractional matching of weight `1 + 1 / #F` (and a
`1 / k!`-unit fractional matching whenever `#F ≤ k`). -/
theorem isUnitFracMatching_starAvoid [DecidableEq V] {H : UniformHypergraph k V}
    {F : Finset (Finset V)} {e₀ : Finset V}
    (hFsub : F ⊆ H.edges) (hFne : F.Nonempty) (he₀ : e₀ ∈ H.edges) (he₀F : e₀ ∉ F)
    (hnostar : ∀ v : V, ¬ (v ∈ e₀ ∧ ∀ f ∈ F, v ∈ f)) :
    let φ : Finset V → ℝ := fun e ↦ if e ∈ insert e₀ F then (1 : ℝ) / (#F : ℝ) else 0
    H.IsUnitFracMatching (#F) φ ∧
      H.fracMatchingWeight φ = 1 + 1 / (#F : ℝ) ∧
      (#F ≤ k → H.IsUnitFracMatching k.factorial φ) := by
  intro φ
  have hFpos : 1 ≤ #F := card_pos.mpr hFne
  have hFr : (0 : ℝ) < (#F : ℝ) := by exact_mod_cast hFpos
  have hins_sub : insert e₀ F ⊆ H.edges := insert_subset he₀ hFsub
  have hunit : H.IsUnitFracMatching (#F) φ := by
    refine ⟨⟨fun e ↦ by dsimp [φ]; split_ifs <;> positivity,
      fun e he ↦ by
        have hnot : e ∉ insert e₀ F := fun h ↦ he (hins_sub h)
        dsimp only [φ]; simp only [hnot, ↓reduceIte],
      fun v ↦ ?_⟩, fun e _ ↦ ?_⟩
    · have hfilt : (H.edges.filter (v ∈ ·)).filter (· ∈ insert e₀ F) =
          (insert e₀ F).filter (v ∈ ·) := by
        ext e; simp only [mem_filter]
        exact ⟨fun ⟨⟨_, hv⟩, heI⟩ ↦ ⟨heI, hv⟩, fun ⟨heI, hv⟩ ↦ ⟨⟨hins_sub heI, hv⟩, heI⟩⟩
      dsimp only [φ]; rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]
      have hssub : (insert e₀ F).filter (v ∈ ·) ⊂ insert e₀ F := by
        rw [ssubset_iff_of_subset (filter_subset _ _)]
        have hex : ∃ e ∈ insert e₀ F, v ∉ e := by
          by_contra hall; push Not at hall
          exact hnostar v ⟨hall e₀ (mem_insert_self _ _), fun f hf ↦ hall f (mem_insert_of_mem hf)⟩
        obtain ⟨e, heI, hve⟩ := hex; exact ⟨e, heI, fun h ↦ hve (mem_filter.mp h).2⟩
      have hcard_lt : #((insert e₀ F).filter (v ∈ ·)) < #F + 1 := by
        rw [← card_insert_of_notMem he₀F]; exact card_lt_card hssub
      have hcard_le : (#((insert e₀ F).filter (v ∈ ·)) : ℝ) ≤ (#F : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ hcard_lt
      calc (#((insert e₀ F).filter (v ∈ ·)) : ℝ) * ((1 : ℝ) / (#F : ℝ))
          ≤ (#F : ℝ) * ((1 : ℝ) / (#F : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 := mul_one_div_cancel hFr.ne'
    · by_cases heI : e ∈ insert e₀ F
      · exact ⟨1, hFpos, by dsimp only [φ]; simp only [heI, ↓reduceIte, Nat.cast_one]⟩
      · exact ⟨0, Nat.zero_le _, by
          dsimp only [φ]; simp only [heI, ↓reduceIte, Nat.cast_zero, zero_div]⟩
  have hwt : H.fracMatchingWeight φ = 1 + 1 / (#F : ℝ) := by
    rw [fracMatchingWeight_def]; dsimp only [φ]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hins_sub, sum_const, nsmul_eq_mul,
      card_insert_of_notMem he₀F]
    have hFne0 : (#F : ℝ) ≠ 0 := hFr.ne'
    push_cast; field_simp
  exact ⟨hunit, hwt, fun hFk ↦
    isUnitFracMatching_of_dvd (Nat.factorial_pos k) (Nat.dvd_factorial hFpos hFk) hunit⟩

end Matchings

/-! ### 4. Tight Pseudo-Walks and Tight Components -/

section TightComponents

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- A **tight pseudo-walk** in `H` is a nonempty list `L` of hyperedges of `H` in which consecutive
hyperedges satisfy `TightStep k`. -/
def IsTightPseudoWalk (H : UniformHypergraph k V) (L : List (Finset V)) : Prop :=
  L ≠ [] ∧ (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k)

lemma isTightPseudoWalk_def (H : UniformHypergraph k V) (L : List (Finset V)) :
    H.IsTightPseudoWalk L = (L ≠ [] ∧ (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k)) := by rfl

@[simp, grind =] lemma isTightPseudoWalk_iff {H : UniformHypergraph k V} {L : List (Finset V)} :
    H.IsTightPseudoWalk L ↔ L ≠ [] ∧ (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k) := Iff.rfl

lemma IsTightPseudoWalk.ne_nil {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsTightPseudoWalk L) : L ≠ [] := hL.1

lemma IsTightPseudoWalk.head_mem {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsTightPseudoWalk L) : L.head hL.ne_nil ∈ H.edges :=
  hL.2.1 _ (List.head_mem hL.ne_nil)

lemma IsTightPseudoWalk.getLast_mem {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsTightPseudoWalk L) : L.getLast hL.ne_nil ∈ H.edges :=
  hL.2.1 _ (List.getLast_mem hL.ne_nil)

private lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) : ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    have hrev := isChain_reverse_of_symm hsym (List.isChain_cons_cons.mp h).2
    rw [List.reverse_cons]
    refine List.isChain_append.mpr ⟨hrev, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast (by simp), Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy; rw [List.getLast_reverse]; exact hsym a b (List.isChain_cons_cons.mp h).1

/-- Reversing a tight pseudo-walk in `H` yields a tight pseudo-walk in `H`. -/
theorem IsTightPseudoWalk.reverse {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsTightPseudoWalk L) : H.IsTightPseudoWalk L.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr hL.ne_nil, fun e he ↦ hL.2.1 e (List.mem_reverse.mp he),
    isChain_reverse_of_symm (fun _ _ ↦ tightStep_symm) hL.2.2⟩

/-- Concatenating two tight pseudo-walks whose joining endpoints satisfy `TightStep k` yields a
tight pseudo-walk. -/
theorem IsTightPseudoWalk.append {H : UniformHypergraph k V} {L₁ L₂ : List (Finset V)}
    (h₁ : H.IsTightPseudoWalk L₁) (h₂ : H.IsTightPseudoWalk L₂)
    (hjoin : TightStep k (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)) :
    H.IsTightPseudoWalk (L₁ ++ L₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.ne_nil L₂,
    fun e he ↦ (List.mem_append.mp he).elim (h₁.2.1 e) (h₂.2.1 e),
    List.isChain_append.mpr ⟨h₁.2.2, h₂.2.2, fun x hx y hy ↦ ?_⟩⟩
  rw [List.getLast?_eq_some_getLast h₁.ne_nil, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head h₂.ne_nil, Option.mem_some_iff] at hy
  subst hx; subst hy; exact hjoin

private lemma list_nodup_of_card_toFinset_eq_length {α : Type*} [DecidableEq α] {l : List α}
    (h : #l.toFinset = l.length) : l.Nodup := by
  rw [List.card_toFinset] at h
  rw [← (List.dedup_sublist l).eq_of_length h]; exact List.nodup_dedup l

/-- Every vertex list `vs` of length `≥ k` whose contiguous length-`k` windows all lie in `H.edges`
induces a tight pseudo-walk in `H`. -/
theorem IsTightPseudoWalk.of_vertexList {H : UniformHypergraph k V} (vs : List V)
    (hlen : k ≤ vs.length)
    (hwin : ∀ i : ℕ, i + k ≤ vs.length → ((vs.drop i).take k).toFinset ∈ H.edges) :
    H.IsTightPseudoWalk
      ((List.range (vs.length + 1 - k)).map fun i ↦ ((vs.drop i).take k).toFinset) := by
  let f : ℕ → Finset V := fun i ↦ ((vs.drop i).take k).toFinset
  have hne : (List.range (vs.length + 1 - k)).map f ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  have hmem : ∀ e ∈ (List.range (vs.length + 1 - k)).map f, e ∈ H.edges := by
    intro e he; rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    exact hwin i (by rw [List.mem_range] at hi; omega)
  refine ⟨hne, hmem, List.isChain_iff_getElem.mpr fun j hj ↦ ?_⟩
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range]
  have hlen_j : ((vs.drop j).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  have hnodup : ((vs.drop j).take k).Nodup := list_nodup_of_card_toFinset_eq_length
    (by rw [hlen_j]; exact H.edge_card _ (hwin j (by omega)))
  let w : List V := (vs.drop (j + 1)).take (k - 1)
  have htail : ((vs.drop j).take k).tail = w := by
    rcases k with _ | k'
    · simp [w]
    · cases hdrop : vs.drop j with
      | nil =>
        have : (vs.drop j).length = 0 := by rw [hdrop]; rfl
        rw [List.length_drop] at this; omega
      | cons x xs =>
        have hxs : vs.drop (j + 1) = xs := by rw [← List.tail_drop, hdrop]; rfl
        simp [w, hxs]
  have hsub : w.toFinset ⊆ f j ∩ f (j + 1) := fun x hx ↦ by
    rw [List.mem_toFinset] at hx
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_tail (htail.symm ▸ hx)),
      List.mem_toFinset.mpr ((List.take_prefix_take_left (Nat.sub_le k 1)).subset hx)⟩
  rw [tightStep_iff]
  calc k - 1 = w.length := by rw [List.length_take, List.length_drop]; omega
    _ = #w.toFinset := (List.toFinset_card_of_nodup (htail ▸ hnodup.tail)).symm
    _ ≤ #(f j ∩ f (j + 1)) := card_le_card hsub

/-- A **closed tight pseudo-walk** in `H` is a tight pseudo-walk whose first and last hyperedges
also satisfy `TightStep k`. -/
def IsClosedTightPseudoWalk (H : UniformHypergraph k V) (L : List (Finset V)) : Prop :=
  ∃ hne : L ≠ [], (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k) ∧
    TightStep k (L.head hne) (L.getLast hne)

lemma isClosedTightPseudoWalk_def (H : UniformHypergraph k V) (L : List (Finset V)) :
    H.IsClosedTightPseudoWalk L =
      (∃ hne : L ≠ [], (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k) ∧
        TightStep k (L.head hne) (L.getLast hne)) := by rfl

@[simp, grind =] lemma isClosedTightPseudoWalk_iff {H : UniformHypergraph k V}
    {L : List (Finset V)} :
    H.IsClosedTightPseudoWalk L ↔
      ∃ hne : L ≠ [], (∀ e ∈ L, e ∈ H.edges) ∧ L.IsChain (TightStep k) ∧
        TightStep k (L.head hne) (L.getLast hne) := Iff.rfl

lemma IsClosedTightPseudoWalk.isTightPseudoWalk {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsClosedTightPseudoWalk L) : H.IsTightPseudoWalk L := by
  rcases hL with ⟨hne, hmem, hch, _⟩; exact ⟨hne, hmem, hch⟩

/-- Reversing a closed tight pseudo-walk yields a closed tight pseudo-walk. -/
theorem IsClosedTightPseudoWalk.reverse {H : UniformHypergraph k V} {L : List (Finset V)}
    (hL : H.IsClosedTightPseudoWalk L) : H.IsClosedTightPseudoWalk L.reverse := by
  rcases hL with ⟨hne, hmem, hch, hclose⟩
  have hrev := IsTightPseudoWalk.reverse (H := H) ⟨hne, hmem, hch⟩
  refine ⟨hrev.ne_nil, hrev.2.1, hrev.2.2, ?_⟩
  rw [List.head_reverse, List.getLast_reverse]; exact tightStep_symm hclose

/-- Two hyperedges `e₁, e₂ ∈ H.edges` are **tightly connected** in `H` if they are joined by a
finite sequence of tight steps inside `H.edges`. -/
def TightlyConnected (H : UniformHypergraph k V) (e₁ e₂ : Finset V) : Prop :=
  e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧
    Relation.ReflTransGen (fun a b ↦ a ∈ H.edges ∧ b ∈ H.edges ∧ k - 1 ≤ #(a ∩ b)) e₁ e₂

lemma tightlyConnected_def (H : UniformHypergraph k V) (e₁ e₂ : Finset V) :
    H.TightlyConnected e₁ e₂ =
      (e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧
        Relation.ReflTransGen (fun a b ↦ a ∈ H.edges ∧ b ∈ H.edges ∧ k - 1 ≤ #(a ∩ b)) e₁ e₂) := by
  rfl

@[simp, grind =] lemma tightlyConnected_iff {H : UniformHypergraph k V} {e₁ e₂ : Finset V} :
    H.TightlyConnected e₁ e₂ ↔
      e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧
        Relation.ReflTransGen (fun a b ↦ a ∈ H.edges ∧ b ∈ H.edges ∧ k - 1 ≤ #(a ∩ b)) e₁ e₂ :=
  Iff.rfl

lemma TightlyConnected.refl {H : UniformHypergraph k V} {e : Finset V} (he : e ∈ H.edges) :
    H.TightlyConnected e e := ⟨he, he, .refl⟩

lemma TightlyConnected.symm {H : UniformHypergraph k V} {e₁ e₂ : Finset V}
    (h : H.TightlyConnected e₁ e₂) : H.TightlyConnected e₂ e₁ := by
  rcases h with ⟨h₁, h₂, hrtg⟩; refine ⟨h₂, h₁, ?_⟩; clear h₂
  induction hrtg with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, by rw [inter_comm]; exact hstep.2.2⟩ ih

lemma TightlyConnected.trans {H : UniformHypergraph k V} {e₁ e₂ e₃ : Finset V}
    (h₁ : H.TightlyConnected e₁ e₂) (h₂ : H.TightlyConnected e₂ e₃) :
    H.TightlyConnected e₁ e₃ := ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

lemma TightlyConnected.of_tightStep {H : UniformHypergraph k V} {e₁ e₂ : Finset V}
    (h₁ : e₁ ∈ H.edges) (h₂ : e₂ ∈ H.edges) (hstep : TightStep k e₁ e₂) :
    H.TightlyConnected e₁ e₂ := ⟨h₁, h₂, Relation.ReflTransGen.single ⟨h₁, h₂, hstep⟩⟩

/-- Two hyperedges are tightly connected in `H` iff they are the endpoints of a tight pseudo-walk
in `H`. -/
theorem tightlyConnected_iff_exists_isTightPseudoWalk {H : UniformHypergraph k V}
    {e₁ e₂ : Finset V} :
    H.TightlyConnected e₁ e₂ ↔
      ∃ (L : List (Finset V)) (hL : H.IsTightPseudoWalk L),
        L.head hL.ne_nil = e₁ ∧ L.getLast hL.ne_nil = e₂ := by
  constructor
  · rintro ⟨he₁, he₂, hrtg⟩; clear he₂
    induction hrtg with
    | refl =>
      exact ⟨[e₁], ⟨List.cons_ne_nil _ _, fun e he ↦ (List.mem_singleton.mp he) ▸ he₁,
        List.isChain_singleton _⟩, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, hL, hhead, hlast⟩
      have hsingle : H.IsTightPseudoWalk [c] :=
        ⟨List.cons_ne_nil _ _, fun e he ↦ (List.mem_singleton.mp he) ▸ hbc.2.1,
          List.isChain_singleton _⟩
      refine ⟨L ++ [c], hL.append hsingle (by rw [hlast, List.head_cons]; exact hbc.2.2),
        by rw [List.head_append_of_ne_nil hL.ne_nil, hhead], by simp⟩
  · rintro ⟨L, hL, rfl, rfl⟩
    have haux : ∀ (M : List (Finset V)) (hM : H.IsTightPseudoWalk M),
        H.TightlyConnected (M.head hM.ne_nil) (M.getLast hM.ne_nil) := by
      intro M; induction M with
      | nil => intro hM; exact (hM.ne_nil rfl).elim
      | cons a t ih =>
        intro hM; cases t with
        | nil => exact TightlyConnected.refl (hM.2.1 a List.mem_cons_self)
        | cons b ts =>
          have htail : H.IsTightPseudoWalk (b :: ts) :=
            ⟨List.cons_ne_nil _ _, fun e he ↦ hM.2.1 e (List.mem_cons_of_mem a he),
              (List.isChain_cons_cons.mp hM.2.2).2⟩
          exact (TightlyConnected.of_tightStep (hM.2.1 a List.mem_cons_self)
            (hM.2.1 b (List.mem_cons_of_mem a List.mem_cons_self))
            (List.isChain_cons_cons.mp hM.2.2).1).trans (ih htail)
    exact haux L hL

/-- The **tight component** of `H` containing `e`, with hyperedge set
`{f ∈ H.edges | H.TightlyConnected e f}` (empty if `e ∉ H.edges`). -/
noncomputable def tightComponentOf (H : UniformHypergraph k V) (e : Finset V) :
    UniformHypergraph k V where
  edges := @Finset.filter _ (H.TightlyConnected e) (Classical.decPred _) H.edges
  edge_card f hf := by classical exact H.edge_card f (mem_filter.mp hf).1

lemma tightComponentOf_def (H : UniformHypergraph k V) (e : Finset V) :
    H.tightComponentOf e =
      ⟨@Finset.filter _ (H.TightlyConnected e) (Classical.decPred _) H.edges,
        fun f hf ↦ by classical exact H.edge_card f (mem_filter.mp hf).1⟩ := by rfl

lemma edges_tightComponentOf (H : UniformHypergraph k V) (e : Finset V) :
    (H.tightComponentOf e).edges =
      @Finset.filter _ (H.TightlyConnected e) (Classical.decPred _) H.edges := by rfl

@[simp, grind =] lemma mem_edges_tightComponentOf_iff {H : UniformHypergraph k V} {e f : Finset V} :
    f ∈ (H.tightComponentOf e).edges ↔ H.TightlyConnected e f := by
  classical
  rw [edges_tightComponentOf]
  exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨h.2.1, h⟩⟩

lemma edges_tightComponentOf_subset (H : UniformHypergraph k V) (e : Finset V) :
    (H.tightComponentOf e).edges ⊆ H.edges :=
  fun _ hf ↦ (mem_edges_tightComponentOf_iff.mp hf).2.1

lemma tightComponentOf_eq_of_tightlyConnected {H : UniformHypergraph k V} {e₁ e₂ : Finset V}
    (h : H.TightlyConnected e₁ e₂) : H.tightComponentOf e₁ = H.tightComponentOf e₂ := by
  ext f; rw [mem_edges_tightComponentOf_iff, mem_edges_tightComponentOf_iff]
  exact ⟨fun hf ↦ h.symm.trans hf, fun hf ↦ h.trans hf⟩

lemma tightComponentOf_eq_iff {H : UniformHypergraph k V} {e₁ e₂ : Finset V} (h₂ : e₂ ∈ H.edges) :
    H.tightComponentOf e₁ = H.tightComponentOf e₂ ↔ H.TightlyConnected e₁ e₂ := by
  refine ⟨fun hEq ↦ ?_, tightComponentOf_eq_of_tightlyConnected⟩
  have hmem : e₂ ∈ (H.tightComponentOf e₁).edges := by
    rw [hEq, mem_edges_tightComponentOf_iff]; exact TightlyConnected.refl h₂
  exact mem_edges_tightComponentOf_iff.mp hmem

/-- A `k`-uniform hypergraph `T` is a **tight component** of `H` if `T = H.tightComponentOf e` for
some `e ∈ H.edges`. -/
def IsTightComponent (H T : UniformHypergraph k V) : Prop :=
  ∃ e ∈ H.edges, T = H.tightComponentOf e

lemma isTightComponent_def (H T : UniformHypergraph k V) :
    H.IsTightComponent T = ∃ e ∈ H.edges, T = H.tightComponentOf e := by rfl

@[simp, grind =] lemma isTightComponent_iff {H T : UniformHypergraph k V} :
    H.IsTightComponent T ↔ ∃ e ∈ H.edges, T = H.tightComponentOf e := Iff.rfl

lemma IsTightComponent.edges_subset {H T : UniformHypergraph k V} (hT : H.IsTightComponent T) :
    T.edges ⊆ H.edges := by rcases hT with ⟨e, _, rfl⟩; exact H.edges_tightComponentOf_subset e

lemma IsTightComponent.edges_nonempty {H T : UniformHypergraph k V} (hT : H.IsTightComponent T) :
    T.edges.Nonempty := by
  rcases hT with ⟨e, he, rfl⟩
  exact ⟨e, mem_edges_tightComponentOf_iff.mpr (TightlyConnected.refl he)⟩

lemma IsTightComponent.eq_tightComponentOf_of_mem {H T : UniformHypergraph k V}
    (hT : H.IsTightComponent T) {f : Finset V} (hf : f ∈ T.edges) :
    T = H.tightComponentOf f := by
  rcases hT with ⟨e, _, rfl⟩
  exact tightComponentOf_eq_of_tightlyConnected (mem_edges_tightComponentOf_iff.mp hf)

/-- The finite set of all tight components of `H`. -/
noncomputable def tightComponents (H : UniformHypergraph k V) :
    Finset (UniformHypergraph k V) :=
  @Finset.image _ _ (Classical.decEq _) H.tightComponentOf H.edges

lemma tightComponents_def (H : UniformHypergraph k V) :
    H.tightComponents = @Finset.image _ _ (Classical.decEq _) H.tightComponentOf H.edges := by rfl

@[simp, grind =] lemma mem_tightComponents_iff {H T : UniformHypergraph k V} :
    T ∈ H.tightComponents ↔ H.IsTightComponent T := by
  classical
  rw [tightComponents_def, isTightComponent_iff]
  exact ⟨fun h ↦ by rcases mem_image.mp h with ⟨e, he, hEq⟩; exact ⟨e, he, hEq.symm⟩,
    fun ⟨e, he, hEq⟩ ↦ mem_image.mpr ⟨e, he, hEq.symm⟩⟩

/-- Distinct tight components of `H` have disjoint hyperedge sets. -/
theorem disjoint_edges_of_ne_tightComponent {H T₁ T₂ : UniformHypergraph k V}
    (h₁ : H.IsTightComponent T₁) (h₂ : H.IsTightComponent T₂) (hne : T₁ ≠ T₂) :
    Disjoint T₁.edges T₂.edges :=
  disjoint_left.mpr fun _ he₁ he₂ ↦
    hne ((h₁.eq_tightComponentOf_of_mem he₁).trans (h₂.eq_tightComponentOf_of_mem he₂).symm)

/-- Distinct tight components of `H` have disjoint lower shadows `∂ T₁.edges` and `∂ T₂.edges`. -/
theorem disjoint_shadow_of_ne_tightComponent {H T₁ T₂ : UniformHypergraph k V}
    (h₁ : H.IsTightComponent T₁) (h₂ : H.IsTightComponent T₂) (hne : T₁ ≠ T₂) :
    Disjoint (∂ T₁.edges) (∂ T₂.edges) := by
  rw [disjoint_left]; intro s hs₁ hs₂
  rcases mem_shadow_iff.mp hs₁ with ⟨e₁, he₁, v₁, hv₁, rfl⟩
  rcases mem_shadow_iff.mp hs₂ with ⟨e₂, he₂, v₂, hv₂, hEq⟩
  have hstep : TightStep k e₁ e₂ := by
    rw [tightStep_iff]
    calc k - 1 = #e₁ - 1 := by rw [T₁.edge_card e₁ he₁]
      _ = #(e₁.erase v₁) := (card_erase_of_mem hv₁).symm
      _ ≤ #(e₁ ∩ e₂) := card_le_card (subset_inter (erase_subset v₁ e₁) (hEq ▸ erase_subset v₂ e₂))
  have hconn := TightlyConnected.of_tightStep (h₁.edges_subset he₁) (h₂.edges_subset he₂) hstep
  exact hne ((h₁.eq_tightComponentOf_of_mem he₁).trans
    ((tightComponentOf_eq_of_tightlyConnected hconn).trans
      (h₂.eq_tightComponentOf_of_mem he₂).symm))

/-- The tight components of `H` partition `H.edges`. -/
theorem biUnion_edges_tightComponents (H : UniformHypergraph k V) :
    H.tightComponents.biUnion UniformHypergraph.edges = H.edges := by
  ext e; rw [mem_biUnion]
  exact ⟨fun ⟨_, hT, heT⟩ ↦ (mem_tightComponents_iff.mp hT).edges_subset heT,
    fun he ↦ ⟨H.tightComponentOf e, mem_tightComponents_iff.mpr ⟨e, he, rfl⟩,
      mem_edges_tightComponentOf_iff.mpr (TightlyConnected.refl he)⟩⟩

/-- The hyperedge counts of the tight components of `H` sum to `#H.edges`. -/
theorem sum_card_edges_tightComponents (H : UniformHypergraph k V) :
    ∑ T ∈ H.tightComponents, #T.edges = #H.edges := by
  rw [← H.biUnion_edges_tightComponents, card_biUnion]
  intro T₁ hT₁ T₂ hT₂ hne
  exact disjoint_edges_of_ne_tightComponent (mem_tightComponents_iff.mp hT₁)
    (mem_tightComponents_iff.mp hT₂) hne

/-- The lower-shadow cardinalities of the tight components of `H` sum to `#(∂ H.edges)`. -/
theorem sum_card_shadow_tightComponents (H : UniformHypergraph k V) :
    ∑ T ∈ H.tightComponents, #(∂ T.edges) = #(∂ H.edges) := by
  have hshad : H.tightComponents.biUnion (fun T ↦ ∂ T.edges) = ∂ H.edges := by
    ext s; rw [mem_biUnion, mem_shadow_iff]
    constructor
    · rintro ⟨T, hT, hs⟩; rcases mem_shadow_iff.mp hs with ⟨e, heT, v, hv, rfl⟩
      exact ⟨e, (mem_tightComponents_iff.mp hT).edges_subset heT, v, hv, rfl⟩
    · rintro ⟨e, heH, v, hv, rfl⟩
      exact ⟨H.tightComponentOf e, mem_tightComponents_iff.mpr ⟨e, heH, rfl⟩,
        erase_mem_shadow (mem_edges_tightComponentOf_iff.mpr (TightlyConnected.refl heH)) hv⟩
  rw [← hshad, card_biUnion]
  intro T₁ hT₁ T₂ hT₂ hne
  exact disjoint_shadow_of_ne_tightComponent (mem_tightComponents_iff.mp hT₁)
    (mem_tightComponents_iff.mp hT₂) hne

/-- A `k`-uniform hypergraph `T` is a **monochromatic tight component** of `H` in colour `b` under
`c : Finset V → Bool` if `T` is a tight component of `H.colorClass c b`. -/
def IsMonoTightComponent (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool)
    (T : UniformHypergraph k V) : Prop :=
  (H.colorClass c b).IsTightComponent T

lemma isMonoTightComponent_def (H : UniformHypergraph k V) (c : Finset V → Bool) (b : Bool)
    (T : UniformHypergraph k V) :
    H.IsMonoTightComponent c b T = (H.colorClass c b).IsTightComponent T := by rfl

@[simp, grind =] lemma isMonoTightComponent_iff {H : UniformHypergraph k V} {c : Finset V → Bool}
    {b : Bool} {T : UniformHypergraph k V} :
    H.IsMonoTightComponent c b T ↔ (H.colorClass c b).IsTightComponent T := Iff.rfl

/-- If `e₁, e₂ ∈ H.edges` have opposite colours and `#(e₁ ∪ e₂) = k + 1`, every `f ∈ H.edges`
with `f ⊆ e₁ ∪ e₂` belongs to the `false` tight component of `e₁` or the `true` tight component of
`e₂`. -/
theorem mem_monoTightComponent_of_subset_union_card_succ {H : UniformHypergraph k V}
    {c : Finset V → Bool} {e₁ e₂ f : Finset V}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hc₁ : c e₁ = false) (hc₂ : c e₂ = true)
    (hcard : #(e₁ ∪ e₂) = k + 1) (hf : f ∈ H.edges) (hfsub : f ⊆ e₁ ∪ e₂) :
    f ∈ ((H.colorClass c false).tightComponentOf e₁).edges ∨
      f ∈ ((H.colorClass c true).tightComponentOf e₂).edges := by
  have hstep_of : ∀ {e : Finset V}, e ∈ H.edges → e ⊆ e₁ ∪ e₂ → TightStep k e f := by
    intro e he hesub
    have hle : #(e ∪ f) ≤ k + 1 := (card_le_card (union_subset hesub hfsub)).trans_eq hcard
    have hsum := card_union_add_card_inter e f
    rw [H.edge_card e he, H.edge_card f hf] at hsum; rw [tightStep_iff]; omega
  cases hcf : c f
  · exact Or.inl (mem_edges_tightComponentOf_iff.mpr (TightlyConnected.of_tightStep
      (mem_edges_colorClass_iff.mpr ⟨he₁, hc₁⟩) (mem_edges_colorClass_iff.mpr ⟨hf, hcf⟩)
      (hstep_of he₁ subset_union_left)))
  · exact Or.inr (mem_edges_tightComponentOf_iff.mpr (TightlyConnected.of_tightStep
      (mem_edges_colorClass_iff.mpr ⟨he₂, hc₂⟩) (mem_edges_colorClass_iff.mpr ⟨hf, hcf⟩)
      (hstep_of he₂ subset_union_right)))

end TightComponents

/-! ### 5. `(μ, α)`-Codegree Density -/

section CodegreeDense

variable {k : ℕ} {V : Type*}

private lemma nat_mul_choose_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h; linarith

/-- A `k`-uniform hypergraph `H` on `V` is **`(μ, α)`-codegree dense** if for every
`1 ≤ i ≤ k - 1`, every `i`-subset `S ⊆ V` has codegree `0` or `≥ μ * |V|.choose (k - i)`, and at
most `α * |V|.choose i` subsets of size `i` fail this lower bound. -/
def IsCodegreeDense [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (μ α : ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
    (∀ S : Finset V, #S = i →
      H.codegree S = 0 ∨ μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ)) ∧
    (#(((univ : Finset V).powersetCard i).filter fun S ↦
      ¬ (μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) : ℝ) ≤
      α * ((Fintype.card V).choose i : ℝ)

lemma isCodegreeDense_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (μ α : ℝ) :
    H.IsCodegreeDense μ α =
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
        (∀ S : Finset V, #S = i →
          H.codegree S = 0 ∨ μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ)) ∧
        (#(((univ : Finset V).powersetCard i).filter fun S ↦
          ¬ (μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) : ℝ) ≤
          α * ((Fintype.card V).choose i : ℝ)) := by rfl

@[simp, grind =] lemma isCodegreeDense_iff [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {μ α : ℝ} :
    H.IsCodegreeDense μ α ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
        (∀ S : Finset V, #S = i →
          H.codegree S = 0 ∨ μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ)) ∧
        (#(((univ : Finset V).powersetCard i).filter fun S ↦
          ¬ (μ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) : ℝ) ≤
          α * ((Fintype.card V).choose i : ℝ) := Iff.rfl

/-- Parameter monotonicity for `IsCodegreeDense`: lowering `μ` and raising `α` preserves codegree
density. -/
theorem IsCodegreeDense.mono [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {μ₁ μ₂ α₁ α₂ : ℝ} (h : H.IsCodegreeDense μ₁ α₁) (hμ : μ₂ ≤ μ₁) (hα : α₁ ≤ α₂) :
    H.IsCodegreeDense μ₂ α₂ := by
  intro i hi1 hik; rcases h i hi1 hik with ⟨hdich, hbad⟩
  have hch_nonneg : (0 : ℝ) ≤ ((Fintype.card V).choose (k - i) : ℝ) := Nat.cast_nonneg _
  refine ⟨fun S hS ↦ (hdich S hS).imp_right fun hge ↦
    (mul_le_mul_of_nonneg_right hμ hch_nonneg).trans hge, ?_⟩
  have hsub : ((univ : Finset V).powersetCard i).filter
      (fun S ↦ ¬ (μ₂ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) ⊆
      ((univ : Finset V).powersetCard i).filter
      (fun S ↦ ¬ (μ₁ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) :=
    fun S hS ↦ mem_filter.mpr ⟨(mem_filter.mp hS).1, fun hge ↦
      (mem_filter.mp hS).2 ((mul_le_mul_of_nonneg_right hμ hch_nonneg).trans hge)⟩
  calc (#(((univ : Finset V).powersetCard i).filter fun S ↦
          ¬ (μ₂ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) : ℝ)
      ≤ (#(((univ : Finset V).powersetCard i).filter fun S ↦
          ¬ (μ₁ * ((Fintype.card V).choose (k - i) : ℝ) ≤ (H.codegree S : ℝ))) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ α₁ * ((Fintype.card V).choose i : ℝ) := hbad
    _ ≤ α₂ * ((Fintype.card V).choose i : ℝ) := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)

/-- In a `(μ, α)`-codegree dense hypergraph, every proper nonempty subset `S` of a hyperedge
`e ∈ H.edges` has codegree at least `μ * |V|.choose (k - #S)`. -/
theorem IsCodegreeDense.codegree_ge_of_subset_edge [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {μ α : ℝ} (h : H.IsCodegreeDense μ α)
    {e S : Finset V} (he : e ∈ H.edges) (hSe : S ⊆ e) (hS1 : 1 ≤ #S) (hSk : #S ≤ k - 1) :
    μ * ((Fintype.card V).choose (k - #S) : ℝ) ≤ (H.codegree S : ℝ) := by
  have hpos : 0 < H.codegree S := by
    rw [codegree_def]; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hSe⟩⟩
  exact ((h #S hS1 hSk).1 S rfl).resolve_left hpos.ne'

/-- Any `(μ, α)`-codegree dense `k`-uniform hypergraph (`2 ≤ k`, `0 ≤ μ`, `α ≤ 1`) has at least
`(1 - α) * μ * |V|.choose k` hyperedges. -/
theorem IsCodegreeDense.mul_choose_le_card_edges [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {μ α : ℝ} (hk : 2 ≤ k) (hμ : 0 ≤ μ) (hα : α ≤ 1)
    (h : H.IsCodegreeDense μ α) :
    (1 - α) * μ * ((Fintype.card V).choose k : ℝ) ≤ (#H.edges : ℝ) := by
  set n : ℕ := Fintype.card V
  have h1 := (h 1 le_rfl (by omega)).2; rw [Nat.choose_one_right] at h1
  let B := ((univ : Finset V).powersetCard 1).filter fun S ↦
    ¬ (μ * (n.choose (k - 1) : ℝ) ≤ (H.codegree S : ℝ))
  let G := ((univ : Finset V).powersetCard 1).filter fun S ↦
    μ * (n.choose (k - 1) : ℝ) ≤ (H.codegree S : ℝ)
  have hG_ge : (1 - α) * (n : ℝ) ≤ (#G : ℝ) := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset V).powersetCard 1)
      (p := fun S ↦ μ * (n.choose (k - 1) : ℝ) ≤ (H.codegree S : ℝ))
    rw [card_powersetCard, card_univ, Nat.choose_one_right] at hsplit
    have hGB_r : (#G : ℝ) + (#B : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    linarith
  have hsum_one : ∑ S ∈ (univ : Finset V).powersetCard 1, H.codegree S = k * #H.edges := by
    rw [← H.sum_degree_eq_mul_card_edges]
    exact (sum_bij (fun (v : V) _ ↦ ({v} : Finset V))
      (fun v _ ↦ mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
      (fun _ _ _ _ hEq ↦ singleton_injective hEq)
      (fun S hS ↦ by
        obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hS).2
        exact ⟨v, mem_univ v, rfl⟩)
      (fun v _ ↦ (H.codegree_singleton v).symm)).symm
  have hsum_ge : (#G : ℝ) * (μ * (n.choose (k - 1) : ℝ)) ≤ (k : ℝ) * (#H.edges : ℝ) :=
    calc (#G : ℝ) * (μ * (n.choose (k - 1) : ℝ))
        = ∑ _S ∈ G, (μ * (n.choose (k - 1) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ G, (H.codegree S : ℝ) := sum_le_sum fun S hS ↦ (mem_filter.mp hS).2
      _ ≤ ∑ S ∈ (univ : Finset V).powersetCard 1, (H.codegree S : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (k : ℝ) * (#H.edges : ℝ) := by exact_mod_cast hsum_one
  have habs_le : k * n.choose k ≤ n * n.choose (k - 1) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, Nat.choose_eq_zero_of_lt (by omega : 0 < k)]; simp
    · rw [nat_mul_choose_eq n k hn_pos (by omega)]
      exact Nat.mul_le_mul_left n (Nat.choose_le_choose (k - 1) (Nat.sub_le n 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine le_of_mul_le_mul_left ?_ hk_pos
  have habs_r : (k : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) * (n.choose (k - 1) : ℝ) := by
    exact_mod_cast habs_le
  calc (k : ℝ) * ((1 - α) * μ * (n.choose k : ℝ))
      = (1 - α) * μ * ((k : ℝ) * (n.choose k : ℝ)) := by ring
    _ ≤ (1 - α) * μ * ((n : ℝ) * (n.choose (k - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_r (mul_nonneg (sub_nonneg.mpr hα) hμ)
    _ = (1 - α) * (n : ℝ) * (μ * (n.choose (k - 1) : ℝ)) := by ring
    _ ≤ (#G : ℝ) * (μ * (n.choose (k - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hG_ge (mul_nonneg hμ (Nat.cast_nonneg _))
    _ ≤ (k : ℝ) * (#H.edges : ℝ) := hsum_ge

/-- Any `(1 - ε, ε)`-codegree dense `k`-uniform hypergraph (`2 ≤ k`, `ε ≤ 1`) has at least
`(1 - ε) ^ 2 * |V|.choose k` hyperedges. -/
theorem IsCodegreeDense.card_edges_ge [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {ε : ℝ} (hk : 2 ≤ k) (hε1 : ε ≤ 1) (h : H.IsCodegreeDense (1 - ε) ε) :
    (1 - ε) ^ 2 * ((Fintype.card V).choose k : ℝ) ≤ (#H.edges : ℝ) := by
  simpa [sq] using h.mul_choose_le_card_edges hk (sub_nonneg.mpr hε1) hε1

private lemma bernoulli_sub_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_sub_le_pow hx0 hx1 m
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    rw [pow_succ]; push_cast
    have : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma codegree_complete [Fintype V] [DecidableEq V] {S : Finset V} (hSk : #S ≤ k) :
    (complete k V).codegree S = (Fintype.card V - #S).choose (k - #S) := by
  rw [codegree_def]
  have hbij : #((complete k V).edges.filter (S ⊆ ·)) = #((univ \ S).powersetCard (k - #S)) := by
    refine card_bij (fun e _ ↦ e \ S)
      (fun e he ↦ mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) Subset.rfl, by
        rw [card_sdiff_of_subset (mem_filter.mp he).2,
          mem_edges_complete.mp (mem_filter.mp he).1]⟩)
      (fun _ h₁ _ h₂ hEq ↦ by
        rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
          ← union_sdiff_of_subset (mem_filter.mp h₂).2, hEq])
      (fun W hW ↦ by
        have hdisj : Disjoint S W :=
          Disjoint.mono_right (mem_powersetCard.mp hW).1 disjoint_sdiff_self_right
        exact ⟨S ∪ W, mem_filter.mpr ⟨mem_edges_complete.mpr
          (by rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hW).2]; omega),
          subset_union_left⟩, union_sdiff_cancel_left hdisj⟩)
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ]

/-- For `2 ≤ k`, `0 < ε`, and `0 ≤ α`, `complete k V` on any sufficiently large finite vertex type
`V` is `(1 - ε, α)`-codegree dense. -/
theorem isCodegreeDense_complete_of_large.{u} {k : ℕ} (hk : 2 ≤ k) {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → (complete k V).IsCodegreeDense (1 - ε) α := by
  refine ⟨max k (Nat.ceil ((k : ℝ) ^ 2 / ε)), ?_⟩
  intro V _ _ hn₀ i hi1 hik
  set n : ℕ := Fintype.card V
  have hkn : k ≤ n := (le_max_left _ _).trans hn₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk2_le : (k : ℝ) ^ 2 / (n : ℝ) ≤ ε := by
    have hceil : (k : ℝ) ^ 2 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn₀)
    rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hε).mp hceil]
  have hchoose_lb : (1 - ε) * (n.choose (k - i) : ℝ) ≤ ((n - i).choose (k - i) : ℝ) := by
    rw [← Ring.choose_natCast (R := ℝ) n (k - i), ← Ring.choose_natCast (R := ℝ) (n - i) (k - i),
      Ring.choose_real_eq_prod, Ring.choose_real_eq_prod, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hkn_r : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    have hbern := bernoulli_sub_le_pow (by positivity) hkn_r (k - i)
    have h1eps : 1 - ε ≤ (1 - (k : ℝ) / (n : ℝ)) ^ (k - i) := by
      have hki_le : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k i
      have hprod_le : ((k - i : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
        calc ((k - i : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ))
            ≤ (k : ℝ) * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hki_le (by positivity)
          _ = (k : ℝ) ^ 2 / (n : ℝ) := by ring
      linarith
    have hprod_nonneg : 0 ≤ ∏ j ∈ range (k - i), ((n : ℝ) - (j : ℝ)) :=
      prod_nonneg fun j hj ↦ sub_nonneg.mpr
        (by exact_mod_cast (by have := mem_range.mp hj; omega : j ≤ n))
    calc (1 - ε) * ∏ j ∈ range (k - i), ((n : ℝ) - (j : ℝ))
        ≤ (1 - (k : ℝ) / (n : ℝ)) ^ (k - i) * ∏ j ∈ range (k - i), ((n : ℝ) - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right h1eps hprod_nonneg
      _ = ∏ j ∈ range (k - i), ((1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (j : ℝ))) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ ∏ j ∈ range (k - i), (((n - i : ℕ) : ℝ) - (j : ℝ)) := by
          refine prod_le_prod₀ (fun j hj ↦ mul_nonneg (sub_nonneg.mpr hkn_r) (sub_nonneg.mpr ?_))
            (fun j hj ↦ ?_)
          · exact_mod_cast (by have := mem_range.mp hj; omega : j ≤ n)
          · rw [Nat.cast_sub (by omega : i ≤ n)]
            have hle := mul_le_mul_of_nonneg_left
              (show (n : ℝ) - (j : ℝ) ≤ (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
              (sub_nonneg.mpr hkn_r)
            have heq : (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (k : ℝ) := by field_simp
            have hij : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (by have := mem_range.mp hj; omega : i + j ≤ k)
            linarith
  have hall_good : ∀ S : Finset V, #S = i →
      (1 - ε) * (n.choose (k - i) : ℝ) ≤ ((complete k V).codegree S : ℝ) := fun S hS ↦ by
    rw [codegree_complete (by omega : #S ≤ k), hS]; exact hchoose_lb
  refine ⟨fun S hS ↦ Or.inr (hall_good S hS), ?_⟩
  have hemp : ((univ : Finset V).powersetCard i).filter
      (fun S ↦ ¬ ((1 - ε) * (n.choose (k - i) : ℝ) ≤ ((complete k V).codegree S : ℝ))) = ∅ :=
    filter_eq_empty_iff.mpr fun S hS ↦ not_not.mpr (hall_good S (mem_powersetCard.mp hS).2)
  rw [hemp, card_empty, Nat.cast_zero]; exact mul_nonneg hα (Nat.cast_nonneg _)

end CodegreeDense

end TauCeti.UniformHypergraph

/-! ### 6. Non-Vacuity and Separation Witnesses -/

namespace Combinatorics

open TauCeti.UniformHypergraph

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and separation witnesses on `Fin 4`:
1. In `complete 3 (Fin 4)`, `cliqueFracMatching 3 univ` is a `1/3`-unit fractional matching of
   weight `4 / 3`, whereas every integer matching has size at most `1`.
2. On `Fin 4`, `{{0, 1}, {2, 3}}` has two distinct tight components with disjoint lower shadows.
3. `complete 2 (Fin 4)` is `(1/2, 0)`-codegree dense, while the single-edge hypergraph `{{0, 1}}`
   on `Fin 4` is not `(1/2, 1/4)`-codegree dense. -/
theorem exists_nontrivial_tightComponent_witnesses :
    (Nontrivial (Fin 4)) ∧
    ((complete 3 (Fin 4)).IsUnitFracMatching 3 (cliqueFracMatching 3 (univ : Finset (Fin 4))) ∧
      (complete 3 (Fin 4)).fracMatchingWeight (cliqueFracMatching 3 (univ : Finset (Fin 4))) =
        4 / 3 ∧
      ∀ M : Finset (Finset (Fin 4)), (complete 3 (Fin 4)).IsMatching M → #M ≤ 1) ∧
    (∃ H : TauCeti.UniformHypergraph 2 (Fin 4),
      ∃ T₁ T₂ : TauCeti.UniformHypergraph 2 (Fin 4),
        H.IsTightComponent T₁ ∧ H.IsTightComponent T₂ ∧ T₁ ≠ T₂ ∧
        Disjoint (∂ T₁.edges) (∂ T₂.edges)) ∧
    ((complete 2 (Fin 4)).IsCodegreeDense (1 / 2) 0) ∧
    (∃ H : TauCeti.UniformHypergraph 2 (Fin 4), ¬ H.IsCodegreeDense (1 / 2) (1 / 4)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · have hsub : (univ : Finset (Fin 4)).powersetCard 3 ⊆ (complete 3 (Fin 4)).edges :=
      fun e he ↦ by simpa using (mem_powersetCard.mp he).2
    refine ⟨isUnitFracMatching_cliqueFracMatching (by decide) (by decide) hsub, ?_, ?_⟩
    · rw [fracMatchingWeight_cliqueFracMatching (by decide) (by decide) hsub]; norm_num
    · intro M hM; have hle := hM.mul_card_le_card; rw [Fintype.card_fin] at hle; omega
  · let e₁ : Finset (Fin 4) := {0, 1}
    let e₂ : Finset (Fin 4) := {2, 3}
    let H : TauCeti.UniformHypergraph 2 (Fin 4) := ⟨{e₁, e₂}, fun e he ↦ by
      rcases mem_insert.mp he with rfl | he'
      · decide
      · rw [mem_singleton.mp he']; decide⟩
    have he₁ : e₁ ∈ H.edges := mem_insert_self _ _
    have he₂ : e₂ ∈ H.edges := mem_insert_of_mem (mem_singleton_self _)
    have hnot : ¬ H.TightlyConnected e₁ e₂ := fun hconn ↦ by
      have haux : ∀ a b : Finset (Fin 4),
          Relation.ReflTransGen (fun x y ↦ x ∈ H.edges ∧ y ∈ H.edges ∧ 2 - 1 ≤ #(x ∩ y)) a b →
          a = e₁ → b = e₁ := fun a b hrtg ↦ by
        induction hrtg with
        | refl => exact id
        | tail _ hstep ih =>
          intro ha; have hb := ih ha
          rcases mem_insert.mp hstep.2.1 with rfl | hmem
          · rfl
          · rw [mem_singleton.mp hmem, hb] at hstep; exact absurd hstep.2.2 (by decide)
      exact absurd (haux e₁ e₂ hconn.2.2 rfl) (by decide)
    have hne : H.tightComponentOf e₁ ≠ H.tightComponentOf e₂ := fun hEq ↦
      hnot ((tightComponentOf_eq_iff he₂).mp hEq)
    exact ⟨H, H.tightComponentOf e₁, H.tightComponentOf e₂, ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, rfl⟩,
      hne, disjoint_shadow_of_ne_tightComponent ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ hne⟩
  · intro i hi1 hik; obtain rfl : i = 1 := by omega
    have hcodeg : ∀ S : Finset (Fin 4), #S = 1 → (complete 2 (Fin 4)).codegree S = 3 := by
      intro S hS
      rw [codegree_def]
      have hbij : #((complete 2 (Fin 4)).edges.filter (S ⊆ ·)) =
          #((univ \ S).powersetCard (2 - #S)) := by
        refine card_bij (fun e _ ↦ e \ S)
          (fun e he ↦ mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) Subset.rfl, by
            rw [card_sdiff_of_subset (mem_filter.mp he).2,
              mem_edges_complete.mp (mem_filter.mp he).1]⟩)
          (fun _ h₁ _ h₂ hEq ↦ by
            rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
              ← union_sdiff_of_subset (mem_filter.mp h₂).2, hEq])
          (fun W hW ↦ by
            have hdisj : Disjoint S W :=
              Disjoint.mono_right (mem_powersetCard.mp hW).1 disjoint_sdiff_self_right
            exact ⟨S ∪ W, mem_filter.mpr ⟨mem_edges_complete.mpr
              (by rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hW).2]; omega),
              subset_union_left⟩, union_sdiff_cancel_left hdisj⟩)
      rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ,
        Fintype.card_fin, hS]
      decide
    refine ⟨fun S hS ↦ Or.inr (by rw [hcodeg S hS]; norm_num), ?_⟩
    have hemp : ((univ : Finset (Fin 4)).powersetCard 1).filter
        (fun S ↦ ¬ ((1 / 2 : ℝ) * ((Fintype.card (Fin 4)).choose (2 - 1) : ℝ) ≤
          ((complete 2 (Fin 4)).codegree S : ℝ))) = ∅ :=
      filter_eq_empty_iff.mpr fun S hS ↦
        not_not.mpr (by rw [hcodeg S (mem_powersetCard.mp hS).2]; norm_num)
    rw [hemp, card_empty, Nat.cast_zero, zero_mul]
  · let H : TauCeti.UniformHypergraph 2 (Fin 4) :=
      ⟨{({0, 1} : Finset (Fin 4))}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩
    refine ⟨H, fun hd ↦ ?_⟩
    have hbad := (hd 1 le_rfl (by decide)).2
    have hsub : ({({2} : Finset (Fin 4)), {3}} : Finset (Finset (Fin 4))) ⊆
        ((univ : Finset (Fin 4)).powersetCard 1).filter fun S ↦
          ¬ ((1 / 2 : ℝ) * ((Fintype.card (Fin 4)).choose (2 - 1) : ℝ) ≤ (H.codegree S : ℝ)) := by
      intro S hS; rcases mem_insert.mp hS with rfl | hS'
      · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_singleton _⟩, ?_⟩
        rw [show H.codegree ({2} : Finset (Fin 4)) = 0 by rw [codegree_def]; decide]; norm_num
      · rw [mem_singleton.mp hS']
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_singleton _⟩, ?_⟩
        rw [show H.codegree ({3} : Finset (Fin 4)) = 0 by rw [codegree_def]; decide]; norm_num
    have h2le : (2 : ℝ) ≤ (#(((univ : Finset (Fin 4)).powersetCard 1).filter fun S ↦
        ¬ ((1 / 2 : ℝ) * ((Fintype.card (Fin 4)).choose (2 - 1) : ℝ) ≤
          (H.codegree S : ℝ))) : ℝ) := by
      exact_mod_cast (show 2 ≤ #({({2} : Finset (Fin 4)), {3}} : Finset (Finset (Fin 4))) by
        decide).trans (card_le_card hsub)
    have h1 : (1 / 4 : ℝ) * ((Fintype.card (Fin 4)).choose 1 : ℝ) = 1 := by
      rw [Fintype.card_fin, Nat.choose_one_right]; norm_num
    linarith

end Witnesses

end Combinatorics
