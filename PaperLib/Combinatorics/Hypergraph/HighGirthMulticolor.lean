module

public import PaperLib.Combinatorics.Hypergraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Data.Nat.Choose.Cast

/-!
# Hypergraph `k`-Colorability and High-Girth Non-`k`-Colorable Uniform Hypergraphs

This module defines proper `k`-colorability `Hypergraph.IsKColorable` for general hypergraphs and
proves the general Erdős–Hajnal probabilistic alteration theorem: for every uniformity `2 ≤ r`,
palette size `1 ≤ k`, and girth threshold `m : ℕ`, there exists a finite `r`-uniform hypergraph of
Berge girth strictly greater than `m` that is not `k`-colorable. Together with the degenerate
`1`-uniform singleton-edge construction on `Fin 1`, this yields nonempty `r`-uniform
non-`k`-colorable hypergraphs of extended Berge girth at least `q` for all `1 ≤ r`, `1 ≤ k`, and
`q : ℕ`.

## Main declarations

- `Hypergraph.IsKColorable`, `Hypergraph.isKColorable_def`, `Hypergraph.isKColorable_iff`,
  `Hypergraph.isKColorable_two_iff_isTwoColorable`,
  `Hypergraph.IsKColorable.of_isSubhypergraph`, `Hypergraph.IsKColorable.mono`,
  `Hypergraph.isKColorable_of_empty_edges`, `Hypergraph.bot_isKColorable`,
  `Hypergraph.trivialOn_isKColorable`, `Hypergraph.Iso.isKColorable_iff`,
  `Hypergraph.not_isKColorable_zero_of_edgeSet_nonempty`: hypergraph `k`-colorability via proper
  `Fin k`-colorings and its basic structural laws.
- `Hypergraph.exists_uniform_egirth_gt_and_not_isKColorable`: for every `2 ≤ r`, `1 ≤ k`, and
  `m : ℕ`, there exist `1 ≤ n` and an `r`-uniform hypergraph `H : Hypergraph (Fin n)` with
  `V(H) = Set.univ`, `(m : ℕ∞) < H.egirth`, and `¬ H.IsKColorable k`.
- `Hypergraph.exists_uniform_egirth_ge_and_not_isKColorable`: for every `1 ≤ r`, `1 ≤ k`, and
  `q : ℕ`, there exist `1 ≤ n` and an `r`-uniform hypergraph `H : Hypergraph (Fin n)` with
  `V(H) = Set.univ`, `E(H).Nonempty`, `(q : ℕ∞) ≤ H.egirth`, and `¬ H.IsKColorable k`.
- `Hypergraph.exists_twoUniform_isKColorable_three_not_two`,
  `Hypergraph.exists_threeUniform_isKColorable_separation`: `[Nontrivial]` separation witnesses for
  `Hypergraph.IsKColorable` across `r ∈ {2, 3}` and `k ∈ {1, 2, 3}`.

## References

* Maria Axenovich, Patrick Schmitteckert, *Non-isomorphic graphs have distinct vertex-Ramsey
  classes*, arXiv:2610.03704 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section KColorability

variable {V W : Type*}

/-- A hypergraph `H` is *`k`-colorable* if it admits a proper `Fin k`-valued vertex coloring. -/
def IsKColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperColoring c

/-- Definitional unfolding of `Hypergraph.IsKColorable`. -/
lemma isKColorable_def (H : Hypergraph V) (k : ℕ) :
    H.IsKColorable k ↔ ∃ c : V → Fin k, H.IsProperColoring c := Iff.rfl

/-- Characterization of `Hypergraph.IsKColorable` via proper `Fin k`-colorings. -/
@[simp, grind =]
theorem isKColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.IsKColorable k ↔ ∃ c : V → Fin k, H.IsProperColoring c := Iff.rfl

/-- `2`-colorability via `Hypergraph.IsKColorable 2` coincides with `Hypergraph.IsTwoColorable`. -/
theorem isKColorable_two_iff_isTwoColorable {H : Hypergraph V} :
    H.IsKColorable 2 ↔ H.IsTwoColorable :=
  isTwoColorable_iff_fin_two.symm

/-- Any subhypergraph of a `k`-colorable hypergraph is `k`-colorable. -/
theorem IsKColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (h₂ : H₂.IsKColorable k) : H₁.IsKColorable k := by
  obtain ⟨c, hc⟩ := h₂
  exact ⟨c, (isProperColoring_def H₁ c).mpr fun e he ↦
    (isProperColoring_def H₂ c).mp hc e (hsub.2 he)⟩

/-- Monotonicity of `Hypergraph.IsKColorable` in the number of colors: if `H` is `k`-colorable and
`k ≤ k'`, then `H` is `k'`-colorable. -/
theorem IsKColorable.mono {H : Hypergraph V} {k k' : ℕ} (h : H.IsKColorable k) (hk : k ≤ k') :
    H.IsKColorable k' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v ↦ Fin.castLE hk (c v), (isProperColoring_def H _).mpr fun e he ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H c).mp hc e he
  exact ⟨u, hu, v, hv, fun hEq ↦ huv (Fin.castLE_injective hk hEq)⟩

/-- For `1 ≤ k`, every hypergraph with empty hyperedge set is `k`-colorable. -/
theorem isKColorable_of_empty_edges {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) (hE : E(H) = ∅) :
    H.IsKColorable k :=
  ⟨fun _ ↦ ⟨0, by omega⟩, (isProperColoring_def H _).mpr fun _ he ↦ (hE ▸ he).elim⟩

/-- For `1 ≤ k`, the empty hypergraph `⊥` is `k`-colorable. -/
theorem bot_isKColorable {k : ℕ} (hk : 1 ≤ k) : (⊥ : Hypergraph V).IsKColorable k :=
  ⟨fun _ ↦ ⟨0, by omega⟩, bot_isProperColoring _⟩

/-- For `1 ≤ k`, the edgeless hypergraph `trivialOn s` is `k`-colorable. -/
theorem trivialOn_isKColorable (s : Set V) {k : ℕ} (hk : 1 ≤ k) :
    (trivialOn s).IsKColorable k :=
  ⟨fun _ ↦ ⟨0, by omega⟩, trivialOn_isProperColoring s _⟩

private lemma Iso.isKColorable_mp {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {k : ℕ} (hk : 1 ≤ k) (hG : G.IsKColorable k) : H.IsKColorable k := by
  classical
  obtain ⟨c, hc⟩ := hG
  refine ⟨fun y ↦ if hy : y ∈ V(H) then c (φ.toEquiv.symm ⟨y, hy⟩).val else ⟨0, by omega⟩,
    (isProperColoring_def H _).mpr fun f hf ↦ ?_⟩
  rw [← φ.map_edgeSet] at hf
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def G c).mp hc e he
  have huV : u ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he hu
  have hvV : v ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he hv
  let u' := φ.toEquiv ⟨u, huV⟩
  let v' := φ.toEquiv ⟨v, hvV⟩
  refine ⟨u'.val, (val_mem_mapSet_iff φ.toEquiv ⟨u, huV⟩).mpr hu,
    v'.val, (val_mem_mapSet_iff φ.toEquiv ⟨v, hvV⟩).mpr hv, ?_⟩
  rw [dite_eq_left u'.property, dite_eq_left v'.property]
  simpa [u', v'] using huv

/-- Hypergraph isomorphisms preserve `k`-colorability for every `1 ≤ k`. -/
theorem Iso.isKColorable_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {k : ℕ} (hk : 1 ≤ k) :
    G.IsKColorable k ↔ H.IsKColorable k :=
  ⟨φ.isKColorable_mp hk, φ.symm.isKColorable_mp hk⟩

/-- No hypergraph with nonempty hyperedge set is `0`-colorable. -/
theorem not_isKColorable_zero_of_edgeSet_nonempty {H : Hypergraph V} (hne : E(H).Nonempty) :
    ¬ H.IsKColorable 0 := by
  rintro ⟨c, hc⟩
  obtain ⟨e, he⟩ := hne
  obtain ⟨u, _, _⟩ := (isProperColoring_def H c).mp hc e he
  exact Fin.elim0 (c u)

end KColorability

section ErdosHajnalMulticolor

private def uniformHypergraph {n : ℕ} (A : Finset (Finset (Fin n))) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := (fun t : Finset (Fin n) ↦ (t : Set (Fin n))) '' (A : Set (Finset (Fin n)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
private lemma uniformHypergraph_vertexSet {n : ℕ} (A : Finset (Finset (Fin n))) :
    V(uniformHypergraph A) = Set.univ := rfl

private lemma mem_edgeSet_uniformHypergraph_iff {n : ℕ} {A : Finset (Finset (Fin n))}
    {e : Set (Fin n)} :
    e ∈ E(uniformHypergraph A) ↔ ∃ t ∈ A, (t : Set (Fin n)) = e := Iff.rfl

private lemma uniformHypergraph_isUniform {r n : ℕ} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard r) :
    (uniformHypergraph A).IsUniform r := by
  rw [isUniform_def]
  rintro e ⟨t, ht, rfl⟩
  exact ⟨t.finite_toSet, by rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp (hA ht)).2]⟩

private def cycleEdge {r n ℓ : ℕ} (hℓ : 0 < ℓ) (v : Fin ℓ → Fin n)
    (w : Fin ℓ → Fin (r - 2) → Fin n) (i : Fin ℓ) : Finset (Fin n) :=
  {v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩} ∪ Finset.univ.image (w i)

private def cycleEdgeSet {r n ℓ : ℕ} (hℓ : 0 < ℓ) (v : Fin ℓ → Fin n)
    (w : Fin ℓ → Fin (r - 2) → Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (cycleEdge hℓ v w)

private lemma card_cycleEdgeSet_of_inj {r n ℓ : ℕ} (hℓ : 0 < ℓ) {v : Fin ℓ → Fin n}
    {w : Fin ℓ → Fin (r - 2) → Fin n} (hinj : Function.Injective (cycleEdge hℓ v w)) :
    (cycleEdgeSet hℓ v w).card = ℓ := by
  rw [cycleEdgeSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def shortCycleTuples (r n ℓ : ℕ) (hℓ : 0 < ℓ) (A : Finset (Finset (Fin n))) :
    Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin (r - 2) → Fin n)) :=
  Finset.univ.filter fun p ↦
    Function.Injective (cycleEdge hℓ p.1 p.2) ∧
    cycleEdgeSet hℓ p.1 p.2 ⊆ A

private lemma card_shortCycleTuples_expectation_le {r n ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 0 < ℓ)
    {p : ℝ} (hp₀ : 0 ≤ p) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard r
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((shortCycleTuples r n ℓ hℓ A).card : ℝ) ≤
        ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
  intro F
  set P := (Finset.univ : Finset ((Fin ℓ → Fin n) × (Fin ℓ → Fin (r - 2) → Fin n)))
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((shortCycleTuples r n ℓ hℓ A).card : ℝ) =
        ∑ q ∈ P, if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
          then (1 : ℝ) else 0 := by
    intro A
    rw [shortCycleTuples, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ q ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0) ≤ p ^ ℓ := by
    intro q _
    by_cases hvalid : Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ F
    · have hrew : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) =
          if cycleEdgeSet hℓ q.1 q.2 ⊆ A then Finset.bernoulliWeight p F A else 0 := by
        intro A _
        simp [hvalid.1]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
        Finset.sum_bernoulliWeight_filter_subset p hvalid.2, card_cycleEdgeSet_of_inj hℓ hvalid.1]
    · have hzero : ∀ A ∈ F.powerset,
          Finset.bernoulliWeight p F A *
            (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
             then (1 : ℝ) else 0) = 0 := by
        intro A hA
        have hfalse : ¬ (Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A) :=
          fun h ↦ hvalid ⟨h.1, h.2.trans (Finset.mem_powerset.mp hA)⟩
        simp [hfalse]
      rw [Finset.sum_eq_zero hzero]
      exact pow_nonneg hp₀ ℓ
  calc ∑ q ∈ P, ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A *
          (if Function.Injective (cycleEdge hℓ q.1 q.2) ∧ cycleEdgeSet hℓ q.1 q.2 ⊆ A
           then (1 : ℝ) else 0)
      ≤ ∑ _q ∈ P, p ^ ℓ := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * p ^ ℓ := by simp
    _ = ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
        have hr1 : r - 2 + 1 = r - 1 := by omega
        have hcard : P.card = (n ^ (r - 1)) ^ ℓ := by
          calc P.card
              = n ^ ℓ * (n ^ (r - 2)) ^ ℓ := by simp [P]
            _ = (n * n ^ (r - 2)) ^ ℓ := (Nat.mul_pow n (n ^ (r - 2)) ℓ).symm
            _ = (n ^ (r - 2 + 1)) ^ ℓ := by rw [← pow_succ']
            _ = (n ^ (r - 1)) ^ ℓ := by rw [hr1]
        rw [hcard]
        push_cast
        rw [mul_pow]

private def indepUniformSets (r n a : ℕ) (A : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).filter fun S ↦
    Disjoint (S.powersetCard r) A

private lemma card_indepUniformSets_expectation_le {r n a : ℕ} {p : ℝ} (hp₁ : p ≤ 1) :
    let F := (Finset.univ : Finset (Fin n)).powersetCard r
    ∑ A ∈ F.powerset,
      Finset.bernoulliWeight p F A * ((indepUniformSets r n a A).card : ℝ) ≤
        (2 : ℝ) ^ n * Real.exp (- p * (a.choose r : ℝ)) := by
  intro F
  set P := (Finset.univ : Finset (Fin n)).powersetCard a
  have hcast : ∀ A : Finset (Finset (Fin n)),
      ((indepUniformSets r n a A).card : ℝ) =
        ∑ S ∈ P, if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0 := by
    intro A
    rw [indepUniformSets, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS : ∀ S ∈ P,
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0) =
        (1 - p) ^ (a.choose r) := by
    intro S hS
    have hsub : S.powersetCard r ⊆ F :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    have hrew : ∀ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if Disjoint (S.powersetCard r) A then (1 : ℝ) else 0) =
          if Disjoint (S.powersetCard r) A then Finset.bernoulliWeight p F A else 0 := by
      intro A _; split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_disjoint p hsub, Finset.card_powersetCard,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hchoose : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : n.choose a ≤ 2 ^ n := by
      have hle : P.card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
        Finset.card_le_card fun t _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ t)
      simpa [P] using hle
    exact_mod_cast hnat
  have hexp : (1 - p) ^ (a.choose r) ≤ Real.exp (- p * (a.choose r : ℝ)) := calc
    (1 - p) ^ (a.choose r) ≤ (Real.exp (-p)) ^ (a.choose r) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((a.choose r : ℝ) * (-p)) := (Real.exp_natCast_mul (a.choose r) (-p)).symm
    _ = Real.exp (- p * (a.choose r : ℝ)) := by congr 1; ring
  exact mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr hp₁) _) (by positivity)

private lemma exists_cycleTuple_of_isCycle {r n : ℕ} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    {u : Fin n} (w : (uniformHypergraph A).Walk u u) (hw : w.IsCycle) :
    ∃ p ∈ shortCycleTuples r n w.length (by have := hw.1; omega) A,
      p.1 ⟨0, by have := hw.1; omega⟩ = u := by
  classical
  set ℓ := w.length
  have hℓ : 0 < ℓ := by have := hw.1; omega
  have hvert_get : ∀ {x y : Fin n} (q : (uniformHypergraph A).Walk x y) (i : ℕ),
      i < q.length →
      ∃ t ∈ A, q.getVert i ∈ t ∧ q.getVert (i + 1) ∈ t ∧
        q.getVert i ≠ q.getVert (i + 1) ∧ (t : Set (Fin n)) = q.edges.getD i ∅ := by
    intro x y q
    induction q with
    | nil _ => intro i hi; simp at hi
    | @cons a b _ e he ha hb hne q' ih =>
      intro i hi
      cases i with
      | zero =>
        obtain ⟨t, htA, rfl⟩ := mem_edgeSet_uniformHypergraph_iff.mp he
        exact ⟨t, htA, ha, by simpa using hb, by simpa using hne, by simp⟩
      | succ j =>
        simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hi
        obtain ⟨t, htA, h1, h2, hne', heq⟩ := ih j hi
        exact ⟨t, htA, h1, h2, hne', by simpa using heq⟩
  have hget_end : ∀ {x y : Fin n} (q : (uniformHypergraph A).Walk x y),
      q.getVert q.length = y := by
    intro x y q
    induction q with
    | nil _ => rfl
    | cons _ _ _ _ _ _ ih => simpa using ih
  let v : Fin ℓ → Fin n := fun i ↦ w.getVert i.val
  have hstep : ∀ i : Fin ℓ, ∃ t ∈ A,
      v i ∈ t ∧ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t ∧
      v i ≠ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∧
      (t : Set (Fin n)) = w.edges.getD i.val ∅ := fun i ↦ by
    obtain ⟨t, htA, h1, h2, hne, heq⟩ := hvert_get w i.val i.isLt
    have hnext : v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = w.getVert (i.val + 1) := by
      by_cases hlast : i.val + 1 = ℓ
      · have hmod : (i.val + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
        dsimp only [v]
        simp only [hmod, Walk.getVert_zero]
        rw [hlast, hget_end w]
      · have hlt : i.val + 1 < ℓ := by omega
        dsimp only [v]
        rw [Nat.mod_eq_of_lt hlt]
    rw [hnext]
    exact ⟨t, htA, h1, h2, hne, heq⟩
  have hrest : ∀ i : Fin ℓ, ∃ wf : Fin (r - 2) → Fin n,
      ({v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩} : Finset (Fin n)) ∪
        Finset.univ.image wf = (hstep i).choose := fun i ↦ by
    set t := (hstep i).choose
    have htA : t ∈ A := (hstep i).choose_spec.1
    have htr : t.card = r := (Finset.mem_powersetCard.mp (hA htA)).2
    have h1 : v i ∈ t := (hstep i).choose_spec.2.1
    have h2 : v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ ∈ t := (hstep i).choose_spec.2.2.1
    have hne : v i ≠ v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := (hstep i).choose_spec.2.2.2.1
    have hsub : ({v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩} : Finset (Fin n)) ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)
    set R := t \ {v i, v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩}
    have hRcard : R.card = r - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, htr, Finset.card_pair hne]
    let eR : Fin (r - 2) ≃ R := (finCongr hRcard.symm).trans R.equivFin.symm
    refine ⟨fun j ↦ (eR j).val, ?_⟩
    have himg : Finset.univ.image (fun j : Fin (r - 2) ↦ (eR j).val) = R := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eR j).property, fun hx ↦ ⟨eR.symm ⟨x, hx⟩, by simp⟩⟩
    rw [himg]
    exact Finset.union_sdiff_of_subset hsub
  let wf : Fin ℓ → Fin (r - 2) → Fin n := fun i ↦ (hrest i).choose
  have hedge_eq : ∀ i : Fin ℓ, cycleEdge hℓ v wf i = (hstep i).choose := fun i ↦
    (hrest i).choose_spec
  have hinj : Function.Injective (cycleEdge hℓ v wf) := by
    intro i j hij
    have hset : ((hstep i).choose : Set (Fin n)) = ((hstep j).choose : Set (Fin n)) := by
      rw [← hedge_eq i, ← hedge_eq j, hij]
    rw [(hstep i).choose_spec.2.2.2.2, (hstep j).choose_spec.2.2.2.2] at hset
    have hiL : i.val < w.edges.length := by rw [Walk.length_edges]; exact i.isLt
    have hjL : j.val < w.edges.length := by rw [Walk.length_edges]; exact j.isLt
    have hgetD : ∀ (L : List (Set (Fin n))) (idx : ℕ) (hidx : idx < L.length),
        L.getD idx ∅ = L[idx] := by
      intro L idx hidx
      simp [List.getD, List.getElem?_eq_getElem hidx]
    rw [hgetD _ _ hiL, hgetD _ _ hjL] at hset
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw.2.2).mp hset)
  have hsubA : cycleEdgeSet hℓ v wf ⊆ A := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hedge_eq i]
    exact (hstep i).choose_spec.1
  refine ⟨(v, wf), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hsubA⟩, ?_⟩
  simp [v]

private lemma not_isKColorable_of_indepUniformSets_empty {r n a k : ℕ}
    {A : Finset (Finset (Fin n))} (hind : indepUniformSets r n a A = ∅)
    {S : Finset (Fin n)} (hS : k * a < S.card) :
    ¬ ((uniformHypergraph A).induce (S : Set (Fin n))).IsKColorable k := by
  rintro ⟨c, hc⟩
  have hpart : S.card = ∑ i : Fin k, (S.filter fun x ↦ c x = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hex_color : ∃ i : Fin k, a ≤ (S.filter fun x ↦ c x = i).card := by
    by_contra! hlt
    have hle : ∑ i : Fin k, (S.filter fun x ↦ c x = i).card ≤ k * a := calc
      ∑ i : Fin k, (S.filter fun x ↦ c x = i).card
          ≤ ∑ _i : Fin k, a := Finset.sum_le_sum fun i _ ↦ (hlt i).le
      _ = k * a := by simp
    omega
  obtain ⟨i, hi⟩ := hex_color
  obtain ⟨T, hTSi, hTa⟩ := Finset.exists_subset_card_eq hi
  have hTS : T ⊆ S := hTSi.trans (Finset.filter_subset _ _)
  have hnotmem : T ∉ indepUniformSets r n a A := by rw [hind]; simp
  rw [indepUniformSets, Finset.mem_filter, Finset.mem_powersetCard] at hnotmem
  have hnotdisj : ¬ Disjoint (T.powersetCard r) A :=
    fun hd ↦ hnotmem ⟨⟨Finset.subset_univ T, hTa⟩, hd⟩
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨t, htT, htA⟩ := hnotdisj
  have htS : (t : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
    exact_mod_cast (Finset.mem_powersetCard.mp htT).1.trans hTS
  have htE : (t : Set (Fin n)) ∈ E((uniformHypergraph A).induce (S : Set (Fin n))) :=
    mem_induce_edgeSet_iff.mpr ⟨⟨t, htA, rfl⟩, htS⟩
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def _ c).mp hc (t : Set (Fin n)) htE
  have huT : u ∈ T := (Finset.mem_powersetCard.mp htT).1 hu
  have hvT : v ∈ T := (Finset.mem_powersetCard.mp htT).1 hv
  have hcu : c u = i := (Finset.mem_filter.mp (hTSi huT)).2
  have hcv : c v = i := (Finset.mem_filter.mp (hTSi hvT)).2
  exact huv (hcu.trans hcv.symm)

private lemma pow_le_two_pow_mul_factorial_mul_choose {a r : ℕ} (har : 2 * r ≤ a) :
    a ^ r ≤ 2 ^ r * r.factorial * a.choose r := by
  have hdesc : ∀ j : ℕ, 2 * j ≤ a → a ^ j ≤ 2 ^ j * a.descFactorial j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 : a ≤ 2 * (a - j) := by omega
      have h2 : a ^ j ≤ 2 ^ j * a.descFactorial j := ih (by omega)
      calc a ^ (j + 1)
          = a * a ^ j := pow_succ' a j
        _ ≤ (2 * (a - j)) * (2 ^ j * a.descFactorial j) := Nat.mul_le_mul h1 h2
        _ = (2 * 2 ^ j) * ((a - j) * a.descFactorial j) := by ring
        _ = 2 ^ (j + 1) * a.descFactorial (j + 1) := by
            rw [← pow_succ', ← Nat.descFactorial_succ]
  rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact hdesc r har

/-- **Erdős–Hajnal high-girth non-`k`-colorable `r`-uniform hypergraph theorem.** For every
`2 ≤ r`, `1 ≤ k`, and `m : ℕ`, there exist `1 ≤ n` and an `r`-uniform hypergraph
`H : Hypergraph (Fin n)` with `V(H) = Set.univ`, `(m : ℕ∞) < H.egirth`, and `¬ H.IsKColorable k`.
-/
theorem exists_uniform_egirth_gt_and_not_isKColorable {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (m : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      1 ≤ n ∧ V(H) = Set.univ ∧ H.IsUniform r ∧ (m : ℕ∞) < H.egirth ∧ ¬ H.IsKColorable k := by
  set m' : ℕ := max m 2
  set d : ℕ := m' + 1
  set M : ℕ := max (2 * m' + 1) (2 * (4 * k) ^ r * r.factorial + 1)
  set a : ℕ := M ^ d
  set n : ℕ := 2 * k * a
  set p : ℝ := (M : ℝ) / ((n : ℝ) ^ (r - 1))
  set F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have hm_le : m ≤ m' := le_max_left m 2
  have hm'2 : 2 ≤ m' := le_max_right m 2
  have hM_m : 2 * m' + 1 ≤ M := le_max_left _ _
  have hM_k : 2 * (4 * k) ^ r * r.factorial + 1 ≤ M := le_max_right _ _
  have hM_pos : 1 ≤ M := by omega
  have hM_le_a : M ≤ a := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ d := Nat.pow_le_pow_right hM_pos (by omega)
  have ha_pos : 1 ≤ a := hM_pos.trans hM_le_a
  have h2r_le_a : 2 * r ≤ a := by
    have hr_pow : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    have h2_4k : 2 ^ r ≤ (4 * k) ^ r := Nat.pow_le_pow_left (by omega : 2 ≤ 4 * k) r
    have hfac_pos : 1 ≤ r.factorial := Nat.factorial_pos r
    have h2r_M : 2 * r ≤ M := by
      calc 2 * r ≤ 2 * 2 ^ r * 1 := by omega
        _ ≤ 2 * (4 * k) ^ r * r.factorial :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2_4k) hfac_pos
        _ ≤ M := by omega
    exact h2r_M.trans hM_le_a
  have hn_ge2 : 2 ≤ n := by
    calc 2 = 2 * 1 * 1 := by ring
      _ ≤ 2 * k * a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) ha_pos
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := by
    have hM_le_n : M ≤ n := by
      calc M ≤ 1 * a := by simpa using hM_le_a
        _ ≤ (2 * k) * a := Nat.mul_le_mul_right a (by omega : 1 ≤ 2 * k)
        _ = n := rfl
    have hn_pow : n ≤ n ^ (r - 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (r - 1) := Nat.pow_le_pow_right hn_pos (by omega : 1 ≤ r - 1)
    rw [div_le_one (pow_pos hnR (r - 1))]
    exact_mod_cast hM_le_n.trans hn_pow
  let cycCount : Finset (Finset (Fin n)) → ℕ := fun A ↦
    ∑ ℓ ∈ Finset.Icc 2 m',
      if hℓ : 0 < ℓ then (shortCycleTuples r n ℓ hℓ A).card else 0
  have hcyc_exp :
      (2 / (n : ℝ)) *
        (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) < 1 / 2 := by
    have hsum_cyc :
        ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc 2 m', ((n : ℝ) ^ (r - 1) * p) ^ ℓ := by
      have hcast : ∀ A, (cycCount A : ℝ) =
          ∑ ℓ ∈ Finset.Icc 2 m',
            if hℓ : 0 < ℓ then ((shortCycleTuples r n ℓ hℓ A).card : ℝ) else 0 := fun A ↦ by
        dsimp only [cycCount]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hcast, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
      simp only [hℓpos, ↓reduceDIte]
      exact card_shortCycleTuples_expectation_le hr hℓpos hp₀
    have hnp : (n : ℝ) ^ (r - 1) * p = (M : ℝ) :=
      mul_div_cancel₀ (M : ℝ) (pow_ne_zero (r - 1) hnR.ne')
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hbound : ∑ ℓ ∈ Finset.Icc 2 m', ((n : ℝ) ^ (r - 1) * p) ^ ℓ ≤
        (m' : ℝ) * (M : ℝ) ^ m' := by
      rw [hnp]
      calc ∑ ℓ ∈ Finset.Icc 2 m', (M : ℝ) ^ ℓ
          ≤ ∑ _ℓ ∈ Finset.Icc 2 m', (M : ℝ) ^ m' :=
            Finset.sum_le_sum fun ℓ hℓ ↦ pow_le_pow_right₀ hM1 (Finset.mem_Icc.mp hℓ).2
        _ = ((Finset.Icc 2 m').card : ℝ) * (M : ℝ) ^ m' := by simp
        _ ≤ (m' : ℝ) * (M : ℝ) ^ m' := by
            gcongr
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : m' + 1 - 2 ≤ m')
    have hnat_lt : 4 * m' * M ^ m' < n := by
      have h4m_lt : 4 * m' < 2 * k * M := by
        calc 4 * m' = 2 * (2 * m') := by ring
          _ < 2 * M := by omega
          _ = 2 * 1 * M := by ring
          _ ≤ 2 * k * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hk)
      calc 4 * m' * M ^ m'
          < (2 * k * M) * M ^ m' :=
            Nat.mul_lt_mul_of_pos_right h4m_lt (Nat.pow_pos (by omega : 0 < M))
        _ = 2 * k * (M * M ^ m') := by ring
        _ = 2 * k * M ^ (m' + 1) := by rw [← pow_succ']
        _ = n := rfl
    have hreal_lt : 4 * (m' : ℝ) * (M : ℝ) ^ m' < (n : ℝ) := by exact_mod_cast hnat_lt
    calc (2 / (n : ℝ)) *
            (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ))
        ≤ (2 / (n : ℝ)) * ((m' : ℝ) * (M : ℝ) ^ m') :=
          mul_le_mul_of_nonneg_left (hsum_cyc.trans hbound) (by positivity)
      _ < 1 / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hnR]
          linarith
  have hind_exp :
      ∑ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * ((indepUniformSets r n a A).card : ℝ) < 1 / 2 := by
    have h1 := card_indepUniformSets_expectation_le (r := r) (n := n) (a := a) hp₁
    have hnat_ineq : 2 * (n ^ (r - 1) * n) ≤ M * a.choose r := by
      have hcho := pow_le_two_pow_mul_factorial_mul_choose h2r_le_a
      have hnr : n ^ r = n ^ (r - 1) * n := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      calc 2 * (n ^ (r - 1) * n)
          = 2 * n ^ r := by rw [hnr]
        _ = 2 * ((2 * k) ^ r * a ^ r) := by rw [show n = 2 * k * a from rfl, Nat.mul_pow]
        _ ≤ 2 * ((2 * k) ^ r * (2 ^ r * r.factorial * a.choose r)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcho)
        _ = (2 * ((2 * k) ^ r * 2 ^ r) * r.factorial) * a.choose r := by ring
        _ = (2 * (4 * k) ^ r * r.factorial) * a.choose r := by
            rw [← Nat.mul_pow, show 2 * k * 2 = 4 * k by ring]
        _ ≤ M * a.choose r := Nat.mul_le_mul_right _ (by omega)
    have hexp_arg : - p * (a.choose r : ℝ) ≤ - (2 * (n : ℝ)) := by
      have hcast_ineq : 2 * ((n : ℝ) ^ (r - 1) * (n : ℝ)) ≤ (M : ℝ) * (a.choose r : ℝ) := by
        exact_mod_cast hnat_ineq
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hnR (r - 1)
      have hp_ge : 2 * (n : ℝ) ≤ p * (a.choose r : ℝ) := by
        dsimp only [p]
        rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
        linarith
      linarith
    have hexp_le : Real.exp (- p * (a.choose r : ℝ)) ≤ (Real.exp (-2)) ^ n := by
      calc Real.exp (- p * (a.choose r : ℝ))
          ≤ Real.exp (- (2 * (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp ((n : ℝ) * (-2)) := by congr 1; ring
        _ = (Real.exp (-2)) ^ n := Real.exp_natCast_mul n (-2)
    have hbase : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he he (by positivity) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg 2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    calc ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * ((indepUniformSets r n a A).card : ℝ)
        ≤ (2 : ℝ) ^ n * Real.exp (- p * (a.choose r : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ n * (Real.exp (-2)) ^ n :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 : ℝ) * Real.exp (-2)) ^ n := (mul_pow 2 (Real.exp (-2)) n).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_ge2
      _ < 1 / 2 := by norm_num
  let φ : Finset (Finset (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (cycCount A : ℝ) + ((indepUniformSets r n a A).card : ℝ)
  have hsum_φ : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A < 1 := by
    have hsplit : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A =
        (2 / (n : ℝ)) * (∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (cycCount A : ℝ)) +
        ∑ A ∈ F.powerset,
          Finset.bernoulliWeight p F A * ((indepUniformSets r n a A).card : ℝ) := by
      simp_rw [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨A, hAF, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ F hsum_φ
  have hAsub : A ⊆ F := Finset.mem_powerset.mp hAF
  have hind_zero : indepUniformSets r n a A = ∅ := by
    by_contra hne
    have hpos : (1 : ℝ) ≤ ((indepUniformSets r n a A).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    have hcyc0 : (0 : ℝ) ≤ (2 / (n : ℝ)) * (cycCount A : ℝ) := by positivity
    dsimp only [φ] at hφA
    linarith
  have h2cyc_lt_n : 2 * cycCount A < n := by
    have hind0 : ((indepUniformSets r n a A).card : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind0, add_zero, div_mul_eq_mul_div, div_lt_one hnR] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Icc 2 m').biUnion fun ℓ ↦
      if hℓ : 0 < ℓ then (shortCycleTuples r n ℓ hℓ A).image (fun q ↦ q.1 ⟨0, hℓ⟩) else ∅
  have hU_card : U.card ≤ cycCount A := by
    dsimp only [U, cycCount]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    split_ifs
    · exact Finset.card_image_le
    · simp
  set S : Finset (Fin n) := Finset.univ \ U
  have hS_card : k * a < S.card := by
    have h1 : S.card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have hn_eq : n = 2 * (k * a) := by dsimp only [n]; ring
    omega
  set G := (uniformHypergraph A).induce (S : Set (Fin n))
  have hG_unif : G.IsUniform r := by
    rw [isUniform_def]
    intro e he
    exact (isUniform_def _ r).mp (uniformHypergraph_isUniform hAsub) e
      (mem_induce_edgeSet_iff.mp he).1
  have hG_girth : (m : ℕ∞) < G.egirth := by
    rw [lt_egirth]
    intro u w hw
    by_contra hle
    push Not at hle
    have hsubG : G.IsSubhypergraph (uniformHypergraph A) :=
      (uniformHypergraph A).isSubhypergraph_induce (S : Set (Fin n))
    let w' : (uniformHypergraph A).Walk u u := w.ofSubhypergraph hsubG
    have hw' : w'.IsCycle := hw.ofSubhypergraph hsubG
    have hlen' : w'.length = w.length := w.length_ofSubhypergraph hsubG
    obtain ⟨q, hq, hq0⟩ := exists_cycleTuple_of_isCycle hAsub w' hw'
    have hℓ_pos : 0 < w'.length := by have := hw'.1; omega
    have huU : u ∈ U := by
      rw [Finset.mem_biUnion]
      refine ⟨w'.length, Finset.mem_Icc.mpr ⟨hw'.1, by omega⟩, ?_⟩
      simp only [hℓ_pos, ↓reduceDIte, Finset.mem_image]
      exact ⟨q, hq, hq0⟩
    have huS : u ∈ S := (w.start_mem).2
    exact (Finset.mem_sdiff.mp huS).2 huU
  have hG_notK : ¬ G.IsKColorable k :=
    not_isKColorable_of_indepUniformSets_empty hind_zero hS_card
  have hfinG : Fintype V(G) := (Set.toFinite V(G)).fintype
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hneVG : Nonempty V(G) := ⟨⟨x₀, by simp [G, hx₀]⟩⟩
  have hcardG_pos : 1 ≤ Fintype.card V(G) := Fintype.card_pos
  let eV : V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)
  let H := G.transportToUniv eV
  let φIso : G.Iso H := G.transportToUnivIso eV
  refine ⟨Fintype.card V(G), H, hcardG_pos, rfl, φIso.isUniform hG_unif, ?_, ?_⟩
  · rwa [← φIso.egirth_eq]
  · rwa [← φIso.isKColorable_iff hk]

/-- **High-girth non-`k`-colorable `r`-uniform hypergraphs for all `1 ≤ r` and `1 ≤ k`.** For
every `1 ≤ r`, `1 ≤ k`, and `q : ℕ`, there exist `1 ≤ n` and an `r`-uniform hypergraph
`H : Hypergraph (Fin n)` with `V(H) = Set.univ`, `E(H).Nonempty`, `(q : ℕ∞) ≤ H.egirth`, and
`¬ H.IsKColorable k`. -/
theorem exists_uniform_egirth_ge_and_not_isKColorable {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (q : ℕ) :
    ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      1 ≤ n ∧ V(H) = Set.univ ∧ E(H).Nonempty ∧ H.IsUniform r ∧ (q : ℕ∞) ≤ H.egirth ∧
        ¬ H.IsKColorable k := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · let H1 : Hypergraph (Fin 1) :=
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨1, H1, le_rfl, rfl, ⟨Set.univ, Set.mem_singleton _⟩, ?_, ?_, ?_⟩
    · rw [isUniform_def]
      rintro e (rfl : e = Set.univ)
      exact ⟨Set.toFinite _, by simp⟩
    · rw [le_egirth]
      intro u w hw
      cases w with
      | nil _ => simp at hw
      | cons _ _ _ _ hne _ => exact (hne (Subsingleton.elim _ _)).elim
    · rintro ⟨c, hc⟩
      obtain ⟨u, _, v, _, huv⟩ :=
        (isProperColoring_def H1 c).mp hc Set.univ (Set.mem_singleton _)
      exact huv (congrArg c (Subsingleton.elim u v))
  · obtain ⟨n, H, hn, hV, hunif, hgirth, hnotK⟩ :=
      exists_uniform_egirth_gt_and_not_isKColorable hr2 hk q
    have hEne : E(H).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun hE ↦ hnotK (isKColorable_of_empty_edges hk hE)
    exact ⟨n, H, hn, hV, hEne, hunif, hgirth.le, hnotK⟩

end ErdosHajnalMulticolor

section NonVacuityWitnesses

/-- `[Nontrivial]` separation witness on `Fin 3` for `Hypergraph.IsKColorable`: the `2`-uniform
triangle `K_3^{(2)}` is `3`-colorable yet not `2`-colorable. -/
theorem exists_twoUniform_isKColorable_three_not_two :
    Nontrivial (Fin 3) ∧
      ∃ H : Hypergraph (Fin 3),
        V(H) = Set.univ ∧ E(H).Nonempty ∧ H.IsUniform 2 ∧
          H.IsKColorable 3 ∧ ¬ H.IsKColorable 2 := by
  refine ⟨inferInstance, ?_⟩
  let H3 : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {e | e.ncard = 2}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have h01 : ({0, 1} : Set (Fin 3)) ∈ E(H3) := by
    change ({0, 1} : Set (Fin 3)).ncard = 2
    exact Set.ncard_pair (by decide)
  refine ⟨H3, rfl, ⟨{0, 1}, h01⟩, ?_, ?_, ?_⟩
  · rw [isUniform_def]
    exact fun e he ↦ ⟨Set.toFinite e, he⟩
  · refine ⟨id, (isProperColoring_def H3 id).mpr fun e he ↦ ?_⟩
    have he2 : e.ncard = 2 := he
    obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite e)).mp (by omega)
    exact ⟨u, hu, v, hv, huv⟩
  · rintro ⟨c, hc⟩
    have h02 : ({0, 2} : Set (Fin 3)) ∈ E(H3) := Set.ncard_pair (by decide)
    have h12 : ({1, 2} : Set (Fin 3)) ∈ E(H3) := Set.ncard_pair (by decide)
    have hpair : ∀ {a b : Fin 3}, ({a, b} : Set (Fin 3)) ∈ E(H3) → c a ≠ c b := by
      intro a b hab hEq
      obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H3 c).mp hc {a, b} hab
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · exact huv rfl
        · rw [Set.mem_singleton_iff.mp hv'] at huv; exact huv hEq
      · rw [Set.mem_singleton_iff.mp hu'] at huv
        rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · exact huv hEq.symm
        · rw [Set.mem_singleton_iff.mp hv'] at huv; exact huv rfl
    have hne01 := hpair h01
    have hne02 := hpair h02
    have hne12 := hpair h12
    have hinj : Function.Injective c := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> grind
    have hcard := Fintype.card_le_of_injective c hinj
    simp at hcard

/-- `[Nontrivial]` separation witnesses on `Fin 4` and `Fin 5` for `3`-uniform hypergraph
`k`-colorability:
- `K_4^{(3)}` on `Fin 4` is `2`-colorable yet not `1`-colorable;
- `K_5^{(3)}` on `Fin 5` is `3`-colorable yet not `2`-colorable. -/
theorem exists_threeUniform_isKColorable_separation :
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 5) ∧
      (∃ H : Hypergraph (Fin 4),
        V(H) = Set.univ ∧ H.IsUniform 3 ∧ H.IsKColorable 2 ∧ ¬ H.IsKColorable 1) ∧
      (∃ H : Hypergraph (Fin 5),
        V(H) = Set.univ ∧ H.IsUniform 3 ∧ H.IsKColorable 3 ∧ ¬ H.IsKColorable 2) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · let H4 : Hypergraph (Fin 4) :=
      { vertexSet := Set.univ
        edgeSet := {e | e.ncard = 3}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H4, rfl, (isUniform_def H4 3).mpr fun e he ↦ ⟨Set.toFinite e, he⟩, ?_, ?_⟩
    · refine ⟨fun i ↦ ⟨i.val / 2, by omega⟩, (isProperColoring_def H4 _).mpr fun e he ↦ ?_⟩
      by_contra hmono
      push Not at hmono
      have hcard3 : (Set.toFinite e).toFinset.card = 3 := by
        rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]; exact he
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Set.toFinite e).toFinset.card)
      have hxe : x ∈ e := (Set.toFinite e).mem_toFinset.mp hx
      have hsub : (Set.toFinite e).toFinset ⊆
          Finset.univ.filter (fun y : Fin 4 ↦ y.val / 2 = x.val / 2) := by
        intro y hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ y, ?_⟩
        have hEq := hmono y ((Set.toFinite e).mem_toFinset.mp hy) x hxe
        exact congrArg Fin.val hEq
      have hle := Finset.card_le_card hsub
      rw [hcard3] at hle
      fin_cases x <;> revert hle <;> decide
    · rintro ⟨c, hc⟩
      have he : ({0, 1, 2} : Set (Fin 4)) ∈ E(H4) := by
        change ({0, 1, 2} : Set (Fin 4)).ncard = 3
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
      obtain ⟨u, _, v, _, huv⟩ := (isProperColoring_def H4 c).mp hc _ he
      exact huv (Subsingleton.elim (c u) (c v))
  · let H5 : Hypergraph (Fin 5) :=
      { vertexSet := Set.univ
        edgeSet := {e | e.ncard = 3}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H5, rfl, (isUniform_def H5 3).mpr fun e he ↦ ⟨Set.toFinite e, he⟩, ?_, ?_⟩
    · refine ⟨fun i ↦ ⟨i.val / 2, by omega⟩, (isProperColoring_def H5 _).mpr fun e he ↦ ?_⟩
      by_contra hmono
      push Not at hmono
      have hcard3 : (Set.toFinite e).toFinset.card = 3 := by
        rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]; exact he
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Set.toFinite e).toFinset.card)
      have hxe : x ∈ e := (Set.toFinite e).mem_toFinset.mp hx
      have hsub : (Set.toFinite e).toFinset ⊆
          Finset.univ.filter (fun y : Fin 5 ↦ y.val / 2 = x.val / 2) := by
        intro y hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ y, ?_⟩
        have hEq := hmono y ((Set.toFinite e).mem_toFinset.mp hy) x hxe
        exact congrArg Fin.val hEq
      have hle := Finset.card_le_card hsub
      rw [hcard3] at hle
      fin_cases x <;> revert hle <;> decide
    · rw [isKColorable_two_iff_isTwoColorable]
      rintro ⟨c, hc⟩
      set S₁ := Finset.univ.filter (fun x : Fin 5 ↦ c x = true)
      set S₀ := Finset.univ.filter (fun x : Fin 5 ↦ c x = false)
      have hsum : S₁.card + S₀.card = 5 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun x ↦ c x = true)
        have hS0 : Finset.univ.filter (fun x : Fin 5 ↦ ¬ c x = true) = S₀ := by
          ext x; simp [S₀]
        rw [hS0] at hpart
        simpa using hpart
      have hex : ∃ S : Finset (Fin 5), S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, c u = c v := by
        by_cases h1 : 3 ≤ S₁.card
        · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h1
          exact ⟨T, hT3, fun u hu v hv ↦ by
            rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
        · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₀.card)
          exact ⟨T, hT3, fun u hu v hv ↦ by
            rw [(Finset.mem_filter.mp (hTS hu)).2, (Finset.mem_filter.mp (hTS hv)).2]⟩
      obtain ⟨T, hT3, hTmono⟩ := hex
      have hTe : (T : Set (Fin 5)) ∈ E(H5) := by
        change (T : Set (Fin 5)).ncard = 3
        rw [Set.ncard_coe_finset, hT3]
      obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H5 c).mp hc (T : Set (Fin 5)) hTe
      exact huv (hTmono u hu v hv)

end NonVacuityWitnesses

end Hypergraph
