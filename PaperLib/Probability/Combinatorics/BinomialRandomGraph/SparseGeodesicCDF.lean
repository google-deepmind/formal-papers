module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeIndependence
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkPatternBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Quantitative Finite-Graph and Sparse-Ensemble Geodesic CDF Approximation

This module proves unconditional finite-graph and asymptotic sparse-ensemble cumulative
shortest-path distribution approximations for `SimpleGraph.inhomogeneousRandomMeasure`:

1. **Exact edge-set and simple-path probabilities**:
   `measureReal_edgeFinset_subset_inhomogeneousRandomMeasure`,
   `measureReal_pathEdgeEvent_inhomogeneousRandomMeasure`, and
   `measureReal_pathEdgeEvent_inter_inhomogeneousRandomMeasure`.
2. **Simple-path uniqueness and cycle inequality**: distinct injective simple paths between
   distinct vertices `i ≠ j` have distinct edge sets, and their union satisfies `|V| ≤ |E|`
   (`SimpleGraph.card_walkVertexFinset_le_card_walkEdgeFinset_of_ne_simple_paths`).
3. **Geodesic event decomposition and finite Bonferroni bound**: `{G | G.edist i j ≤ s}` is the
   union of `pathEdgeEvent` over injective simple paths of length `1..s`
   (`SimpleGraph.edist_le_eq_iUnion_pathEdgeEvent`), yielding the quantitative finite-graph
   approximation `SimpleGraph.abs_measureReal_edist_le_sub_sum_pow_expectedAdjMatrix_le`.
4. **Asymptotic sparse-ensemble geodesic CDF**: along `IsSparseEnsemble V p` with
   `(max 1 ⟨d_n⟩)^(2s) = o(|V_n|)`, both `∑_{t=1}^s (E[A]^t)_{ij}`
   (`SimpleGraph.sparse_geodesic_cdf_approx`) and `1 - exp(-∑_{t=1}^s (E[A]^t)_{ij})`
   (`SimpleGraph.sparse_geodesic_cdf_exp_approx`) approximate `P(G.edist i j ≤ s)` uniformly
   up to `o(|V_n|⁻¹)`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.measureReal_edgeFinset_subset_inhomogeneousRandomMeasure`,
  `SimpleGraph.card_walkEdgeFinset_of_injective`,
  `SimpleGraph.measureReal_pathEdgeEvent_inhomogeneousRandomMeasure`,
  `SimpleGraph.measureReal_pathEdgeEvent_inter_inhomogeneousRandomMeasure`.
- `SimpleGraph.card_walkVertexFinset_le_card_walkEdgeFinset_of_ne_simple_paths`.
- `SimpleGraph.simplePathFinset`, `SimpleGraph.simplePathFinset_def`,
  `SimpleGraph.mem_simplePathFinset_iff`, `SimpleGraph.edist_le_eq_iUnion_pathEdgeEvent`.
- `SimpleGraph.abs_measureReal_edist_le_sub_sum_pow_expectedAdjMatrix_le`,
  `SimpleGraph.sparse_geodesic_cdf_approx`,
  `SimpleGraph.sparse_geodesic_cdf_exp_approx`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Asymptotics Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Finset Nat NNReal Topology

/-! ### 1. Exact probability of edge-set and simple-path events -/

section EdgeSetProbability

/-- Exact probability that all edges in a non-diagonal edge finset `B` appear in `G` under
`SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem measureReal_edgeFinset_subset_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {B : Finset (Sym2 V)}
    (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet} =
      ∏ e ∈ B, (p e : ℝ) := by
  classical
  let E : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet}
  let w : Sym2 V → Bool → ℝ := fun e b ↦ if e ∈ B then (if b then 1 else 0) else 1
  have hBsub : B ⊆ nonDiagSym2Finset V := fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hB e he)
  have hpoint : ∀ G : SimpleGraph V,
      E.indicator (fun _ ↦ (1 : ℝ)) G =
        ∏ e ∈ nonDiagSym2Finset V,
          w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)) := by
    intro G
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG]
      symm
      refine Finset.prod_eq_one fun e _ ↦ ?_
      by_cases he : e ∈ B
      · have heG : e ∈ G.edgeSet := hG e he
        simp [w, he, heG]
      · simp [w, he]
    · rw [Set.indicator_of_notMem hG]
      have hex : ∃ e ∈ B, e ∉ G.edgeSet := by
        by_contra hall
        push Not at hall
        exact hG hall
      obtain ⟨e, heB, heG⟩ := hex
      symm
      refine Finset.prod_eq_zero (hBsub heB) ?_
      simp [w, heB, heG]
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  calc
    (inhomogeneousRandomMeasure V p).real E
        = ∫ G, E.indicator (fun _ ↦ (1 : ℝ)) G ∂(inhomogeneousRandomMeasure V p) := by
          rw [integral_indicator hmE, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ G, (∏ e ∈ nonDiagSym2Finset V,
            w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)))
          ∂(inhomogeneousRandomMeasure V p) :=
            integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∏ e ∈ nonDiagSym2Finset V, ((p e : ℝ) * w e true + (1 - (p e : ℝ)) * w e false) :=
          integral_prod_edgeFun_inhomogeneousRandomMeasure p w
    _ = ∏ e ∈ B, (p e : ℝ) := by
          rw [← Finset.prod_subset hBsub]
          · refine Finset.prod_congr rfl fun e he ↦ ?_
            simp [w, he]
          · intro e _ heB
            simp only [w, heB, ↓reduceIte, mul_one]
            ring

private lemma walkEdgeFinset_step_injective {α : Type*} {r : ℕ} {v : Fin (r + 1) → α}
    (hv : Function.Injective v) :
    Function.Injective (fun l : Fin r ↦ s(v l.castSucc, v l.succ)) := by
  intro a b hEq
  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (hv h1))
  · have ha : a.val = b.val + 1 := by simpa using congrArg Fin.val (hv h1)
    have hb : a.val + 1 = b.val := by simpa using congrArg Fin.val (hv h2)
    omega

/-- An injective vertex sequence of length `r + 1` traverses exactly `r` distinct edges. -/
theorem card_walkEdgeFinset_of_injective {α : Type*} [DecidableEq α] {r : ℕ}
    {v : Fin (r + 1) → α} (hv : Function.Injective v) :
    (walkEdgeFinset v).card = r := by
  rw [walkEdgeFinset_def, Finset.card_image_of_injective _ (walkEdgeFinset_step_injective hv),
    Finset.card_univ, Fintype.card_fin]

private lemma walkEdgeFinset_nonDiag_of_injective {α : Type*} [DecidableEq α] {r : ℕ}
    {v : Fin (r + 1) → α} (hv : Function.Injective v) :
    ∀ e ∈ walkEdgeFinset v, ¬ e.IsDiag := by
  intro e he
  obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
  rw [Sym2.mk_isDiag_iff]
  intro hEq
  exact Fin.castSucc_lt_succ.ne (hv hEq)

private lemma pathEdgeEvent_eq_edgeFinset_subset {V : Type*} [DecidableEq V] {i j : V} {m : ℕ}
    (f : Fin m → V) :
    pathEdgeEvent (i := i) (j := j) f =
      {G : SimpleGraph V | ∀ e ∈ walkEdgeFinset (pathVertices i j f), e ∈ G.edgeSet} := by
  ext G
  rw [pathEdgeEvent_def]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hadj e he
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp he
    exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hadj l)
  · intro hedge l
    exact (SimpleGraph.mem_edgeSet (G := G)).mp
      (hedge _ ((mem_walkEdgeFinset_iff _).mpr ⟨l, rfl⟩))

/-- Exact probability of a single injective simple-path edge event under
`SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem measureReal_pathEdgeEvent_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} (f : Fin m → V)
    (hf : Function.Injective (pathVertices i j f)) :
    (inhomogeneousRandomMeasure V p).real (pathEdgeEvent (i := i) (j := j) f) =
      pathExpectedEdgeProd p (i := i) (j := j) f := by
  rw [pathEdgeEvent_eq_edgeFinset_subset,
    measureReal_edgeFinset_subset_inhomogeneousRandomMeasure p
      (walkEdgeFinset_nonDiag_of_injective hf),
    walkEdgeFinset_def,
    Finset.prod_image (fun a _ b _ h ↦ walkEdgeFinset_step_injective hf h),
    pathExpectedEdgeProd_def]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hne : pathVertices i j f l.castSucc ≠ pathVertices i j f l.succ := fun hEq ↦
    Fin.castSucc_lt_succ.ne (hf hEq)
  simp [hne]

/-- Exact probability of the intersection of two injective simple-path edge events under
`SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem measureReal_pathEdgeEvent_inter_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {i j : V} {m₁ m₂ : ℕ}
    (f₁ : Fin m₁ → V) (f₂ : Fin m₂ → V)
    (h₁ : Function.Injective (pathVertices i j f₁))
    (h₂ : Function.Injective (pathVertices i j f₂)) :
    (inhomogeneousRandomMeasure V p).real
        (pathEdgeEvent (i := i) (j := j) f₁ ∩ pathEdgeEvent (i := i) (j := j) f₂) =
      ∏ e ∈ walkEdgeFinset (pathVertices i j f₁) ∪ walkEdgeFinset (pathVertices i j f₂),
        (p e : ℝ) := by
  have hinter :
      pathEdgeEvent (i := i) (j := j) f₁ ∩ pathEdgeEvent (i := i) (j := j) f₂ =
        {G : SimpleGraph V |
          ∀ e ∈ walkEdgeFinset (pathVertices i j f₁) ∪ walkEdgeFinset (pathVertices i j f₂),
            e ∈ G.edgeSet} := by
    rw [pathEdgeEvent_eq_edgeFinset_subset f₁, pathEdgeEvent_eq_edgeFinset_subset f₂]
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨ha, hb⟩ e he ↦ he.elim (ha e) (hb e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  rw [hinter]
  refine measureReal_edgeFinset_subset_inhomogeneousRandomMeasure p fun e he ↦ ?_
  rcases Finset.mem_union.mp he with he₁ | he₂
  · exact walkEdgeFinset_nonDiag_of_injective h₁ e he₁
  · exact walkEdgeFinset_nonDiag_of_injective h₂ e he₂

end EdgeSetProbability

/-! ### 2. Simple-path uniqueness and cycle inequality -/

section SimplePathCycle

private lemma injective_walk_prefix_eq {α : Type*} [DecidableEq α]
    {r₁ r₂ : ℕ} {P : Fin (r₁ + 1) → α} {Q : Fin (r₂ + 1) → α}
    (hP : Function.Injective P) (hQ : Function.Injective Q) (h0 : P 0 = Q 0)
    (hE : walkEdgeFinset P = walkEdgeFinset Q) :
    ∀ k : ℕ, (hk₁ : k ≤ r₁) →
      ∃ hk₂ : k ≤ r₂, P ⟨k, Nat.lt_succ_of_le hk₁⟩ = Q ⟨k, Nat.lt_succ_of_le hk₂⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk₁
    cases k with
    | zero =>
      exact ⟨Nat.zero_le r₂, h0⟩
    | succ k =>
      obtain ⟨hk₂, hPk⟩ := ih k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk₁)
      have hedgeP : s(P ⟨k, by omega⟩, P ⟨k + 1, by omega⟩) ∈ walkEdgeFinset Q := by
        rw [← hE, mem_walkEdgeFinset_iff]
        exact ⟨⟨k, hk₁⟩, rfl⟩
      obtain ⟨l, hl⟩ := (mem_walkEdgeFinset_iff Q).mp hedgeP
      have hmemQ : Q ⟨k, Nat.lt_succ_of_le hk₂⟩ ∈ s(Q l.castSucc, Q l.succ) := by
        rw [hl, ← hPk]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmemQ with hEq | hEq
      · have hlk : k = l.val := by simpa using congrArg Fin.val (hQ hEq)
        have hk1₂ : k + 1 ≤ r₂ := by omega
        refine ⟨hk1₂, ?_⟩
        have hstepQ : Q l.castSucc = Q ⟨k, Nat.lt_succ_of_le hk₂⟩ := by
          congr 1; exact Fin.ext hlk.symm
        have hstepQ' : Q l.succ = Q ⟨k + 1, Nat.lt_succ_of_le hk1₂⟩ := by
          congr 1; exact Fin.ext (by simp [← hlk])
        rw [hstepQ, hstepQ', ← hPk] at hl
        exact (Sym2.congr_right.mp hl).symm
      · exfalso
        have hlk : k = l.val + 1 := by simpa using congrArg Fin.val (hQ hEq)
        cases k with
        | zero => omega
        | succ k' =>
          obtain ⟨hk'₂, hPk'⟩ := ih k' (by omega) (by omega)
          have hstepQ : Q l.castSucc = Q ⟨k', Nat.lt_succ_of_le hk'₂⟩ := by
            congr 1; exact Fin.ext (by simp; omega)
          have hstepQ' : Q l.succ = Q ⟨k' + 1, Nat.lt_succ_of_le hk₂⟩ := by
            congr 1; exact Fin.ext (by simp; omega)
          rw [hstepQ, hstepQ', ← hPk', ← hPk] at hl
          have hmem_prev :
              P ⟨k', by omega⟩ ∈ s(P ⟨k' + 1, by omega⟩, P ⟨k' + 2, by omega⟩) := by
            rw [← hl]
            exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hmem_prev with hbad | hbad
          · have : k' = k' + 1 := by simpa using congrArg Fin.val (hP hbad)
            omega
          · have : k' = k' + 2 := by simpa using congrArg Fin.val (hP hbad)
            omega

private lemma sigma_eq_of_injective_walkEdgeFinset_eq {V : Type*} [DecidableEq V]
    {i j : V} {m₁ m₂ : ℕ} (f₁ : Fin m₁ → V) (f₂ : Fin m₂ → V)
    (h₁ : Function.Injective (pathVertices i j f₁))
    (h₂ : Function.Injective (pathVertices i j f₂))
    (hE : walkEdgeFinset (pathVertices i j f₁) = walkEdgeFinset (pathVertices i j f₂)) :
    (⟨m₁, f₁⟩ : Σ m, Fin m → V) = ⟨m₂, f₂⟩ := by
  obtain ⟨hm12, _⟩ := injective_walk_prefix_eq h₁ h₂
    (by simp [pathVertices_zero]) hE (m₁ + 1) le_rfl
  obtain ⟨hm21, _⟩ := injective_walk_prefix_eq h₂ h₁
    (by simp [pathVertices_zero]) hE.symm (m₂ + 1) le_rfl
  have hm : m₁ = m₂ := by omega
  subst hm
  congr 1
  funext s
  obtain ⟨_, hs⟩ := injective_walk_prefix_eq h₁ h₂
    (by simp [pathVertices_zero]) hE (s.val + 1) (by omega)
  have h1 : (⟨s.val + 1, by omega⟩ : Fin (m₁ + 2)) = s.castSucc.succ := Fin.ext rfl
  simpa [h1, pathVertices_inner] using hs

private def concatClosedWalk {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) : Fin (r + t + 1) → V :=
  fun q ↦ if h : q.val ≤ r then v ⟨q.val, by omega⟩ else u ⟨r + t - q.val, by omega⟩

private lemma concatClosedWalk_zero {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u 0 = v 0 := by simp [concatClosedWalk]

private lemma concatClosedWalk_mid {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u ⟨r, by omega⟩ = v (Fin.last r) := by simp [concatClosedWalk, Fin.last]

private lemma concatClosedWalk_last {V : Type*} {r t : ℕ} (ht : 1 ≤ t)
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u (Fin.last (r + t)) = u 0 := by
  have hnot : ¬ r + t ≤ r := by omega
  simp [concatClosedWalk, Fin.last, hnot]

private lemma walkVertexFinset_concatClosedWalk_eq {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t)) :
    walkVertexFinset (concatClosedWalk v u) = walkVertexFinset v ∪ walkVertexFinset u := by
  ext x
  simp only [mem_walkVertexFinset_iff, Finset.mem_union]
  constructor
  · rintro ⟨q, rfl⟩
    by_cases hq : q.val ≤ r
    · left; exact ⟨⟨q.val, by omega⟩, by simp [concatClosedWalk, hq]⟩
    · right; exact ⟨⟨r + t - q.val, by omega⟩, by simp [concatClosedWalk, hq]⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨⟨a.val, by omega⟩, ?_⟩
      simp [concatClosedWalk, Nat.lt_succ_iff.mp a.isLt]
    · by_cases hb : b.val = t
      · refine ⟨⟨r, by omega⟩, ?_⟩
        have hb' : b = Fin.last t := Fin.ext hb
        rw [concatClosedWalk_mid, hmid, hb']
      · refine ⟨⟨r + t - b.val, by omega⟩, ?_⟩
        have hgt : ¬ r + t - b.val ≤ r := by omega
        simp only [concatClosedWalk, hgt, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)

private lemma walkEdgeFinset_concatClosedWalk_eq {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t)) :
    walkEdgeFinset (concatClosedWalk v u) = walkEdgeFinset v ∪ walkEdgeFinset u := by
  ext e
  simp only [Finset.mem_union, mem_walkEdgeFinset_iff]
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hlt : l.val < r
    · left; refine ⟨⟨l.val, hlt⟩, ?_⟩
      have h1 : l.val ≤ r := by omega
      have h2 : l.val + 1 ≤ r := by omega
      simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]; rfl
    · right
      by_cases hEq : l.val = r
      · refine ⟨⟨t - 1, by omega⟩, ?_⟩
        have h1 : l.val ≤ r := by omega
        have h2 : ¬ l.val + 1 ≤ r := by omega
        have ha : (⟨l.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by simp [Fin.last]; omega)
        have hb : (⟨r + t - (l.val + 1), by omega⟩ : Fin (t + 1)) =
            (⟨t - 1, by omega⟩ : Fin t).castSucc := Fin.ext (by simp; omega)
        have hc : (⟨t - 1, by omega⟩ : Fin t).succ = Fin.last t :=
          Fin.ext (by simp [Fin.last]; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte,
          ha, hb, hmid, ← hc]
        exact Sym2.eq_swap
      · refine ⟨⟨r + t - (l.val + 1), by omega⟩, ?_⟩
        have h1 : ¬ l.val ≤ r := by omega
        have h2 : ¬ l.val + 1 ≤ r := by omega
        have ha : (⟨r + t - l.val, by omega⟩ : Fin (t + 1)) =
            (⟨r + t - (l.val + 1), by omega⟩ : Fin t).succ := Fin.ext (by simp; omega)
        have hb : (⟨r + t - (l.val + 1), by omega⟩ : Fin (t + 1)) =
            (⟨r + t - (l.val + 1), by omega⟩ : Fin t).castSucc := Fin.ext (by simp)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, ha, hb]
        exact Sym2.eq_swap
  · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · refine ⟨⟨l.val, by omega⟩, ?_⟩
      have h1 : l.val ≤ r := by omega
      have h2 : l.val + 1 ≤ r := by omega
      simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]; rfl
    · let l' : Fin (r + t) := ⟨r + t - (l.val + 1), by omega⟩
      refine ⟨l', ?_⟩
      by_cases hl : l.val + 1 = t
      · have h1 : l'.val ≤ r := by dsimp [l']; omega
        have h2 : ¬ l'.val + 1 ≤ r := by dsimp [l']; omega
        have ha : (⟨l'.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by dsimp [l', Fin.last]; omega)
        have hb : (⟨r + t - (l'.val + 1), by omega⟩ : Fin (t + 1)) = l.castSucc :=
          Fin.ext (by dsimp [l']; omega)
        have hc : l.succ = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte,
          ha, hb, hmid, ← hc]
        exact Sym2.eq_swap
      · have h1 : ¬ l'.val ≤ r := by dsimp [l']; omega
        have h2 : ¬ l'.val + 1 ≤ r := by dsimp [l']; omega
        have ha : (⟨r + t - l'.val, by omega⟩ : Fin (t + 1)) = l.succ :=
          Fin.ext (by dsimp [l']; omega)
        have hb : (⟨r + t - (l'.val + 1), by omega⟩ : Fin (t + 1)) = l.castSucc :=
          Fin.ext (by dsimp [l']; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, ha, hb]
        exact Sym2.eq_swap

private lemma concatClosedWalk_pair_injective {V : Type*} (i j : V) (m k : ℕ) :
    Function.Injective (fun fg : (Fin m → V) × (Fin k → V) ↦
      concatClosedWalk (pathVertices i j fg.1) (pathVertices i j fg.2)) := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hEq
  ext s
  · have hq := congrFun hEq ⟨s.val + 1, by omega⟩
    have hle : s.val + 1 ≤ m + 1 := by omega
    simp only [concatClosedWalk, hle, ↓reduceDIte] at hq
    have hs : (⟨s.val + 1, by omega⟩ : Fin (m + 2)) = s.castSucc.succ := Fin.ext rfl
    simpa [hs, pathVertices_inner] using hq
  · have hq := congrFun hEq ⟨(m + 1) + (k + 1) - (s.val + 1), by omega⟩
    have hgt : ¬ (m + 1) + (k + 1) - (s.val + 1) ≤ m + 1 := by omega
    simp only [concatClosedWalk, hgt, ↓reduceDIte] at hq
    have hs :
        (⟨(m + 1) + (k + 1) - ((m + 1) + (k + 1) - (s.val + 1)), by omega⟩ : Fin (k + 2)) =
          s.castSucc.succ := Fin.ext (by simp; omega)
    simpa [hs, pathVertices_inner] using hq

/-- Two distinct injective simple paths between `i` and `j` (`i ≠ j`) form a closed walk
containing a cycle, so their union has at most as many vertices as edges: `|V₁ ∪ V₂| ≤
  |E₁ ∪ E₂|`. -/
theorem card_walkVertexFinset_le_card_walkEdgeFinset_of_ne_simple_paths {V : Type*}
    [DecidableEq V] {i j : V} (_hij : i ≠ j) {m₁ m₂ : ℕ}
    (f₁ : Fin m₁ → V) (f₂ : Fin m₂ → V)
    (h₁ : Function.Injective (pathVertices i j f₁))
    (h₂ : Function.Injective (pathVertices i j f₂))
    (hne : (⟨m₁, f₁⟩ : Σ m, Fin m → V) ≠ ⟨m₂, f₂⟩) :
    (walkVertexFinset (pathVertices i j f₁) ∪
        walkVertexFinset (pathVertices i j f₂)).card ≤
      (walkEdgeFinset (pathVertices i j f₁) ∪
        walkEdgeFinset (pathVertices i j f₂)).card := by
  let v₁ := pathVertices i j f₁
  let v₂ := pathVertices i j f₂
  let w := concatClosedWalk v₁ v₂
  have hmid : v₁ (Fin.last (m₁ + 1)) = v₂ (Fin.last (m₂ + 1)) := by simp [v₁, v₂, pathVertices_last]
  have hV : walkVertexFinset w = walkVertexFinset v₁ ∪ walkVertexFinset v₂ :=
    walkVertexFinset_concatClosedWalk_eq v₁ v₂ hmid
  have hE : walkEdgeFinset w = walkEdgeFinset v₁ ∪ walkEdgeFinset v₂ :=
    walkEdgeFinset_concatClosedWalk_eq v₁ v₂ hmid
  rw [← hV, ← hE]
  by_contra hlt
  push Not at hlt
  have htree : (walkEdgeFinset w).card + 1 = (walkVertexFinset w).card := by
    have hle := card_walkVertexFinset_le_card_walkEdgeFinset_add_one w; omega
  have hclosed : w 0 = w (Fin.last ((m₁ + 1) + (m₂ + 1))) := by
    simp [w, concatClosedWalk_zero, concatClosedWalk_last (Nat.succ_pos m₂), v₁, v₂,
      pathVertices_zero]
  have h2e := two_mul_card_walkEdgeFinset_le_of_closed_tree w hclosed htree
  have hc₁ : (walkEdgeFinset v₁).card = m₁ + 1 := card_walkEdgeFinset_of_injective h₁
  have hc₂ : (walkEdgeFinset v₂).card = m₂ + 1 := card_walkEdgeFinset_of_injective h₂
  have hunion := Finset.card_union_add_card_inter (walkEdgeFinset v₁) (walkEdgeFinset v₂)
  rw [← hE, hc₁, hc₂] at hunion
  have hinter_eq : walkEdgeFinset v₁ ∩ walkEdgeFinset v₂ = walkEdgeFinset w :=
    Finset.eq_of_subset_of_card_le
      (by rw [hE]; exact Finset.inter_subset_left.trans Finset.subset_union_left) (by omega)
  have hE_eq : walkEdgeFinset v₁ = walkEdgeFinset v₂ := by
    refine Finset.Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_)
    · have hew : e ∈ walkEdgeFinset w := by rw [hE]; exact Finset.mem_union_left _ he
      rw [← hinter_eq] at hew; exact (Finset.mem_inter.mp hew).2
    · have hew : e ∈ walkEdgeFinset w := by rw [hE]; exact Finset.mem_union_right _ he
      rw [← hinter_eq] at hew; exact (Finset.mem_inter.mp hew).1
  exact hne (sigma_eq_of_injective_walkEdgeFinset_eq f₁ f₂ h₁ h₂ hE_eq)

end SimplePathCycle

/-! ### 3. Event decomposition and finite Bonferroni inequalities -/

section GeodesicDecomp

/-- The finset of all injective simple paths `⟨m, f⟩` from `i` to `j` of length `m + 1 ≤ s`
(i.e. `m < s`). -/
def simplePathFinset {V : Type*} [Fintype V] [DecidableEq V] (i j : V) (s : ℕ) :
    Finset (Σ m : ℕ, Fin m → V) :=
  (Finset.range s).sigma fun m ↦
    Finset.univ.filter fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)

/-- Definitional expansion of `SimpleGraph.simplePathFinset`. -/
theorem simplePathFinset_def {V : Type*} [Fintype V] [DecidableEq V] (i j : V) (s : ℕ) :
    simplePathFinset i j s =
      (Finset.range s).sigma fun m ↦
        Finset.univ.filter fun f : Fin m → V ↦ Function.Injective (pathVertices i j f) := by
  unfold simplePathFinset
  rfl

/-- Membership characterization for `SimpleGraph.simplePathFinset`. -/
@[simp]
theorem mem_simplePathFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (s : ℕ) (x : Σ m : ℕ, Fin m → V) :
    x ∈ simplePathFinset i j s ↔ x.1 < s ∧ Function.Injective (pathVertices i j x.2) := by
  rw [simplePathFinset_def, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
  simp

private lemma pathVertices_succ_eq {V : Type*} (i j : V) {m : ℕ} (f : Fin (m + 1) → V)
    (l : Fin (m + 2)) :
    pathVertices (f 0) j (fun k ↦ f k.succ) l = pathVertices i j f l.succ := by
  refine Fin.cases ?_ (fun r ↦ ?_) l
  · rw [pathVertices_zero, show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ from rfl,
      pathVertices_inner]
  · refine Fin.lastCases ?_ (fun s ↦ ?_) r
    · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, pathVertices_last,
        show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl, pathVertices_last]
    · rw [pathVertices_inner,
        show s.castSucc.succ.succ = s.succ.castSucc.succ from rfl, pathVertices_inner]

private def walkOfPathVertices {V : Type*} (G : SimpleGraph V) :
    ∀ {m : ℕ} {i j : V} (f : Fin m → V),
      (∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)) →
      G.Walk i j
  | 0, i, j, f, hadj =>
    Walk.cons (by
      have h0 := hadj 0
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [Fin.castSucc_zero, pathVertices_zero, hs, pathVertices_last] at h0
      exact h0) Walk.nil
  | m + 1, i, j, f, hadj =>
    Walk.cons (by
      have h0 := hadj 0
      have hs : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ := rfl
      rw [Fin.castSucc_zero, pathVertices_zero, hs, pathVertices_inner] at h0
      exact h0)
      (walkOfPathVertices G (i := f 0) (j := j) (fun k ↦ f k.succ) fun l ↦ by
        have h := hadj l.succ
        have hcast : l.succ.castSucc = l.castSucc.succ := rfl
        rw [hcast] at h
        rw [pathVertices_succ_eq i j f l.castSucc, pathVertices_succ_eq i j f l.succ]
        exact h)

private lemma walkOfPathVertices_length {V : Type*} (G : SimpleGraph V) :
    ∀ {m : ℕ} {i j : V} (f : Fin m → V)
      (hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)),
      (walkOfPathVertices G f hadj).length = m + 1
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, f, hadj => by
    rw [walkOfPathVertices, Walk.length_cons, walkOfPathVertices_length]

/-- For distinct vertices `i ≠ j`, the event `{G | G.edist i j ≤ s}` equals the union of
`pathEdgeEvent` over all injective simple paths `x ∈ simplePathFinset i j s`. -/
theorem edist_le_eq_iUnion_pathEdgeEvent {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (s : ℕ) :
    {G : SimpleGraph V | G.edist i j ≤ (s : ℕ∞)} =
      ⋃ x ∈ simplePathFinset i j s, pathEdgeEvent (i := i) (j := j) x.2 := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_simplePathFinset_iff, exists_prop]
  constructor
  · intro hed
    have hnt : G.edist i j ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top s) hed
    let d : ℕ := (G.edist i j).toNat
    have hd_eq : G.edist i j = (d : ℕ∞) := (ENat.natCast_toNat hnt).symm
    have hd_le : d ≤ s := by
      rw [hd_eq] at hed
      exact_mod_cast hed
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, Nat.cast_zero, edist_eq_zero_iff] at hd_eq
      exact hij hd_eq
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
    rw [hm] at hd_eq hd_le
    obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hd_eq
    let f : Fin m → V := fun k ↦ w.getVert (k.val + 1)
    have hpv : ∀ t : Fin (m + 2), pathVertices i j f t = w.getVert t.val := by
      intro t
      refine Fin.cases ?_ (fun r ↦ ?_) t
      · simp [pathVertices_zero, w.getVert_zero]
      · refine Fin.lastCases ?_ (fun q ↦ ?_) r
        · have hw_last : w.getVert (m + 1) = j := by
            simpa [hw] using w.getVert_length
          have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hlast_eq, pathVertices_last, Fin.val_last, hw_last]
        · simp [pathVertices_inner, f]
    have hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
      intro l
      rw [hpv l.castSucc, hpv l.succ]
      exact w.adj_getVert_succ (by rw [hw]; exact l.isLt)
    exact ⟨⟨m, f⟩, ⟨by dsimp; omega, pathVertices_injective_of_edist_eq G hd_eq f hadj⟩,
      (pathEdgeEvent_def f).symm ▸ hadj⟩
  · rintro ⟨⟨m, f⟩, ⟨hms, _⟩, hmem⟩
    have hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
      rwa [pathEdgeEvent_def] at hmem
    let w := walkOfPathVertices G f hadj
    have hle : G.edist i j ≤ (w.length : ℕ∞) := w.edist_le
    rw [walkOfPathVertices_length] at hle
    exact hle.trans (by exact_mod_cast hms)

private lemma abs_measureReal_biUnion_sub_sum_le {α ι : Type*} [Finite α] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset ι) (A : ι → Set α) :
    |μ.real (⋃ a ∈ S, A a) - ∑ a ∈ S, μ.real (A a)| ≤
      ∑ a ∈ S, ∑ b ∈ S.erase a, μ.real (A a ∩ A b) := by
  classical
  have hmeas : ∀ T : Set α, MeasurableSet T := fun T ↦ (Set.toFinite T).measurableSet
  have hU_eq :
      μ.real (⋃ a ∈ S, A a) =
        ∫ ω, (⋃ a ∈ S, A a).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [integral_indicator (hmeas _), setIntegral_const, smul_eq_mul, mul_one]
  have hS_eq :
      ∑ a ∈ S, μ.real (A a) =
        ∫ ω, (∑ a ∈ S, (A a).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_indicator (hmeas _), setIntegral_const, smul_eq_mul, mul_one]
  have hI_eq :
      ∑ a ∈ S, ∑ b ∈ S.erase a, μ.real (A a ∩ A b) =
        ∫ ω, (∑ a ∈ S, ∑ b ∈ S.erase a,
          (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_indicator (hmeas _), setIntegral_const, smul_eq_mul, mul_one]
  have hpoint_upper : ∀ ω : α,
      (⋃ a ∈ S, A a).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        ∑ a ∈ S, (A a).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ ⋃ a ∈ S, A a
    · rw [Set.indicator_of_mem hω]
      obtain ⟨a₀, ha₀, hωa₀⟩ := Set.mem_iUnion₂.mp hω
      calc
        (1 : ℝ) = (A a₀).indicator (fun _ ↦ (1 : ℝ)) ω :=
          (Set.indicator_of_mem hωa₀ (fun _ ↦ (1 : ℝ))).symm
        _ ≤ ∑ a ∈ S, (A a).indicator (fun _ ↦ (1 : ℝ)) ω :=
          Finset.single_le_sum
            (fun a _ ↦ Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω) ha₀
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun a _ ↦
        Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω
  have hpoint_lower : ∀ ω : α,
      (∑ a ∈ S, (A a).indicator (fun _ ↦ (1 : ℝ)) ω) -
          (∑ a ∈ S, ∑ b ∈ S.erase a, (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
        (⋃ a ∈ S, A a).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    let T : Finset ι := S.filter (fun a ↦ ω ∈ A a)
    have hsum1 : ∑ a ∈ S, (A a).indicator (fun _ ↦ (1 : ℝ)) ω = (T.card : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun a ↦ if ω ∈ A a then (1 : ℝ) else 0) fun a _ ↦ by
        by_cases h : ω ∈ A a <;> simp [h]]
      simp [T, Finset.sum_boole]
    have hsum2 :
        ∑ a ∈ S, ∑ b ∈ S.erase a, (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω =
          (T.card : ℝ) * ((T.card : ℝ) - 1) := by
      have hpair :
          ∑ a ∈ S, ∑ b ∈ S.erase a, (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω =
            ∑ a ∈ T, ((T.erase a).card : ℝ) := by
        have hsum_ite :
            ∑ a ∈ S, ∑ b ∈ S.erase a, (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω =
              ∑ a ∈ S, if ω ∈ A a then ((T.erase a).card : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hωa : ω ∈ A a
          · rw [ite_eq_left_iff.mpr (fun hna ↦ absurd hωa hna)]
            have hinner :
                ∑ b ∈ S.erase a, (A a ∩ A b).indicator (fun _ ↦ (1 : ℝ)) ω =
                  ∑ b ∈ S.erase a, if ω ∈ A b then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hωb : ω ∈ A b <;> simp [hωa, hωb]
            rw [hinner, Finset.sum_boole, Finset.filter_erase]
          · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hωa)]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hωa]
        rw [hsum_ite, ← Finset.sum_filter (p := fun a ↦ ω ∈ A a)
          (f := fun a ↦ ((T.erase a).card : ℝ))]
      rw [hpair]
      have hcard_erase : ∀ a ∈ T, ((T.erase a).card : ℝ) = (T.card : ℝ) - 1 := by
        intro a ha
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, ha⟩
        rw [Finset.card_erase_of_mem ha, Nat.cast_sub hpos, Nat.cast_one]
      rw [Finset.sum_congr rfl hcard_erase, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2]
    by_cases hT : T.Nonempty
    · have hω : ω ∈ ⋃ a ∈ S, A a := by
        obtain ⟨a, ha⟩ := hT
        exact Set.mem_iUnion₂.mpr ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      rw [Set.indicator_of_mem hω]
      have hcard1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
      nlinarith
    · have hT0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hT)
      have hω : ω ∉ ⋃ a ∈ S, A a := by
        intro hmem
        obtain ⟨a, ha, hωa⟩ := Set.mem_iUnion₂.mp hmem
        exact hT ⟨a, Finset.mem_filter.mpr ⟨ha, hωa⟩⟩
      rw [Set.indicator_of_notMem hω, hT0]
      simp
  have hupper : μ.real (⋃ a ∈ S, A a) ≤ ∑ a ∈ S, μ.real (A a) := by
    rw [hU_eq, hS_eq]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint_upper
  have hlower :
      ∑ a ∈ S, μ.real (A a) - ∑ a ∈ S, ∑ b ∈ S.erase a, μ.real (A a ∩ A b) ≤
        μ.real (⋃ a ∈ S, A a) := by
    rw [hS_eq, hI_eq, hU_eq, ← integral_sub Integrable.of_finite Integrable.of_finite]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint_lower
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end GeodesicDecomp

/-! ### 4. Finite-graph quantitative bounds -/

section FiniteGraphBounds

private lemma pow_mul_inv_pow_le {x : ℝ} (hx : 1 ≤ x) {a b k : ℕ} (h : a + k ≤ b) :
    x ^ a * x⁻¹ ^ b ≤ x⁻¹ ^ k := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hba : b = a + (b - a) := by omega
  rw [hba, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow, one_mul]
  exact pow_le_pow_of_le_one (by positivity) hinv_le (by omega)

private lemma prod_expectedAdjMatrix_le_pow {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {B : ℝ}
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ B)
    {r : ℕ} (v : Fin (r + 1) → V) :
    ∏ l : Fin r, expectedAdjMatrix p (v l.castSucc) (v l.succ) ≤ B ^ r := by
  calc
    ∏ l : Fin r, expectedAdjMatrix p (v l.castSucc) (v l.succ)
        ≤ ∏ _l : Fin r, B :=
          Finset.prod_le_prod₀ (fun l _ ↦ expectedAdjMatrix_nonneg p _ _)
            (fun l _ ↦ hle _ _)
    _ = B ^ r := by simp

private lemma prod_prob_le_pow {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {B : ℝ} (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ B)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∏ e ∈ S, (p e : ℝ) ≤ B ^ S.card := by
  calc
    ∏ e ∈ S, (p e : ℝ) ≤ ∏ _e ∈ S, B := by
      refine Finset.prod_le_prod₀ (fun e _ ↦ (p e).property.1) fun e he ↦ ?_
      have hnd := hS e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa using hnd
        have hEq : (p s(u, v) : ℝ) = expectedAdjMatrix p u v := by
          simp [huv]
        rw [hEq]
        exact hle u v
    _ = B ^ S.card := Finset.prod_const B

private lemma pathVertices_injective_fn {V : Type*} (i j : V) (m : ℕ) :
    Function.Injective (pathVertices i j : (Fin m → V) → Fin (m + 2) → V) := by
  intro f₁ f₂ hEq
  funext k
  simpa [pathVertices_inner] using congrFun hEq k.castSucc.succ

private lemma card_walkVertexFinset_lt_of_not_injective {V : Type*} [DecidableEq V]
    {m : ℕ} (v : Fin (m + 2) → V) (hni : ¬ Function.Injective v) :
    (walkVertexFinset v).card ≤ m + 1 := by
  have hle : (walkVertexFinset v).card ≤ m + 2 := by
    rw [walkVertexFinset_def]
    exact Finset.card_image_le.trans_eq (by simp)
  have hne : (walkVertexFinset v).card ≠ m + 2 := by
    intro hEq
    apply hni
    have himg : (Finset.univ.image v).card = (Finset.univ : Finset (Fin (m + 2))).card := by
      rw [← walkVertexFinset_def, hEq, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.card_image_iff.mp himg
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  omega

private lemma two_le_card_walkVertexFinset {V : Type*} [DecidableEq V]
    {r : ℕ} (v : Fin (r + 1) → V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ walkVertexFinset v) (hj : j ∈ walkVertexFinset v) :
    2 ≤ (walkVertexFinset v).card := by
  have hsub : ({i, j} : Finset V) ⊆ walkVertexFinset v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi
    · rwa [Finset.mem_singleton.mp hx']
  calc
    2 = ({i, j} : Finset V).card := (Finset.card_pair hij).symm
    _ ≤ (walkVertexFinset v).card := Finset.card_le_card hsub

private lemma noninj_pathExpectedEdgeProd_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ M / (Fintype.card V : ℝ))
    {i j : V} (hij : i ≠ j) :
    0 ≤ (expectedAdjMatrix p ^ (m + 1)) i j -
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
          pathExpectedEdgeProd p (i := i) (j := j) f ∧
      (expectedAdjMatrix p ^ (m + 1)) i j -
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
          pathExpectedEdgeProd p (i := i) (j := j) f ≤
        ((m + 2 : ℝ) ^ (m + 2)) * M ^ (m + 1) / (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hsplit :
      (expectedAdjMatrix p ^ (m + 1)) i j -
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            pathExpectedEdgeProd p (i := i) (j := j) f =
        ∑ f ∈ Finset.univ.filter
            (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f)),
          pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [pow_succ_eq_sum_pathVertices]
    simp_rw [← pathExpectedEdgeProd_def]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)), add_sub_cancel_left]
  rw [hsplit]
  have hnonneg :
      0 ≤ ∑ f ∈ Finset.univ.filter
          (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f)),
        pathExpectedEdgeProd p (i := i) (j := j) f :=
    Finset.sum_nonneg fun f _ ↦ by
      rw [pathExpectedEdgeProd_def]
      exact Finset.prod_nonneg fun l _ ↦ expectedAdjMatrix_nonneg p _ _
  refine ⟨hnonneg, ?_⟩
  cases m with
  | zero =>
    have hzero :
        Finset.univ.filter (fun f : Fin 0 → V ↦ ¬ Function.Injective (pathVertices i j f)) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have h0 : pathVertices i j f 0 = i := pathVertices_zero i j f
        have h1 : pathVertices i j f 1 = j := pathVertices_last i j f
        exact hij (h0.symm.trans (hab.trans h1))
      · exfalso
        have h0 : pathVertices i j f 0 = i := pathVertices_zero i j f
        have h1 : pathVertices i j f 1 = j := pathVertices_last i j f
        exact hij (h0.symm.trans (hab.symm.trans h1))
      · rfl
    rw [hzero, Finset.sum_empty]
    positivity
  | succ m' =>
    let m := m' + 1
    let n : ℝ := (Fintype.card V : ℝ)
    have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hVpos
    have hn0 : 0 < n := zero_lt_one.trans_le hn1
    let S : Finset (Fin m → V) :=
      Finset.univ.filter (fun f : Fin m → V ↦ ¬ Function.Injective (pathVertices i j f))
    change ∑ f ∈ S, pathExpectedEdgeProd p (i := i) (j := j) f ≤
      ((m + 2 : ℝ) ^ (m + 2)) * M ^ (m + 1) / n ^ 2
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun f : Fin m → V ↦ walkFirstOcc (pathVertices i j f))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hpat : ∀ pat : Fin (m + 2) → Fin (m + 2),
        ∑ f ∈ S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat),
          pathExpectedEdgeProd p (i := i) (j := j) f ≤ M ^ (m + 1) / n ^ 2 := by
      intro pat
      let fib := S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat)
      change ∑ f ∈ fib, pathExpectedEdgeProd p (i := i) (j := j) f ≤ _
      by_cases hfib : fib.Nonempty
      · obtain ⟨f₀, hf₀⟩ := hfib
        have hpat₀ : walkFirstOcc (pathVertices i j f₀) = pat := (Finset.mem_filter.mp hf₀).2
        have hni₀ : ¬ Function.Injective (pathVertices i j f₀) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
        let v₀ := pathVertices i j f₀
        let v_cnt := (walkVertexFinset pat).card
        have hv_eq : (walkVertexFinset v₀).card = v_cnt := by
          rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
        have hv_lt : v_cnt ≤ m + 1 :=
          hv_eq ▸ card_walkVertexFinset_lt_of_not_injective v₀ hni₀
        have hv_ge2 : 2 ≤ v_cnt := by
          rw [← hv_eq]
          exact two_le_card_walkVertexFinset v₀ hij
            ((mem_walkVertexFinset_iff v₀).mpr ⟨0, pathVertices_zero i j f₀⟩)
            ((mem_walkVertexFinset_iff v₀).mpr ⟨Fin.last (m + 1), pathVertices_last i j f₀⟩)
        have hfib_card : fib.card ≤ Fintype.card V ^ (v_cnt - 2) := by
          have hsub : fib.image (pathVertices i j) ⊆
              Finset.univ.filter (fun v : Fin (m + 2) → V ↦
                walkFirstOcc v = pat ∧ v 0 = i ∧ v (Fin.last (m + 1)) = j) := by
            intro v hv
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2,
              pathVertices_zero i j f, pathVertices_last i j f⟩
          calc
            fib.card = (fib.image (pathVertices i j)).card :=
              (Finset.card_image_of_injective _ (pathVertices_injective_fn i j m)).symm
            _ ≤ (Finset.univ.filter (fun v : Fin (m + 2) → V ↦
                walkFirstOcc v = pat ∧ v 0 = i ∧ v (Fin.last (m + 1)) = j)).card :=
              Finset.card_le_card hsub
            _ ≤ Fintype.card V ^ (v_cnt - 2) :=
              card_fiber_walkFirstOcc_fix_two_le pat (q := Fin.last (m + 1)) hij
        have hfibR : (fib.card : ℝ) ≤ n ^ (v_cnt - 2) := by
          dsimp [n]
          exact_mod_cast hfib_card
        have hterm : ∀ f ∈ fib, pathExpectedEdgeProd p (i := i) (j := j) f ≤ (M / n) ^ (m + 1) :=
          fun f _ ↦ by
            rw [pathExpectedEdgeProd_def]
            exact prod_expectedAdjMatrix_le_pow p hle (pathVertices i j f)
        have hn_bd : n ^ (v_cnt - 2) * n⁻¹ ^ (m + 1) ≤ n⁻¹ ^ 2 :=
          pow_mul_inv_pow_le hn1 (a := v_cnt - 2) (b := m + 1) (k := 2) (by omega)
        calc
          ∑ f ∈ fib, pathExpectedEdgeProd p (i := i) (j := j) f
              ≤ ∑ _f ∈ fib, (M / n) ^ (m + 1) := Finset.sum_le_sum hterm
          _ = (fib.card : ℝ) * (M / n) ^ (m + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ n ^ (v_cnt - 2) * (M / n) ^ (m + 1) := by gcongr
          _ = M ^ (m + 1) * (n ^ (v_cnt - 2) * n⁻¹ ^ (m + 1)) := by
              rw [div_eq_mul_inv, mul_pow]; ring
          _ ≤ M ^ (m + 1) * n⁻¹ ^ 2 := by gcongr
          _ = M ^ (m + 1) / n ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]
        positivity
    calc
      ∑ pat : Fin (m + 2) → Fin (m + 2),
          ∑ f ∈ S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat),
            pathExpectedEdgeProd p (i := i) (j := j) f
          ≤ ∑ _pat : Fin (m + 2) → Fin (m + 2), M ^ (m + 1) / n ^ 2 :=
            Finset.sum_le_sum fun pat _ ↦ hpat pat
      _ = ((m + 2 : ℝ) ^ (m + 2)) * M ^ (m + 1) / n ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin]
            push_cast
            ring

private lemma pairwise_pathEdgeEvent_inter_sum_for_lengths_le {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {s m₁ m₂ : ℕ}
    (hm₁ : m₁ < s) (hm₂ : m₂ < s) {M : ℝ} (hM : 1 ≤ M)
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ M / (Fintype.card V : ℝ))
    {i j : V} (hij : i ≠ j) :
    ∑ fg ∈ ((Finset.univ.filter fun f₁ : Fin m₁ → V ↦ Function.Injective (pathVertices i j f₁)) ×ˢ
        (Finset.univ.filter fun f₂ : Fin m₂ → V ↦ Function.Injective (pathVertices i j f₂))).filter
        (fun fg ↦ (⟨m₁, fg.1⟩ : Σ m, Fin m → V) ≠ ⟨m₂, fg.2⟩),
      (inhomogeneousRandomMeasure V p).real
        (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2) ≤
      ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hVpos
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  let G₁ := Finset.univ.filter fun f₁ : Fin m₁ → V ↦ Function.Injective (pathVertices i j f₁)
  let G₂ := Finset.univ.filter fun f₂ : Fin m₂ → V ↦ Function.Injective (pathVertices i j f₂)
  let P := (G₁ ×ˢ G₂).filter fun fg ↦ (⟨m₁, fg.1⟩ : Σ m, Fin m → V) ≠ ⟨m₂, fg.2⟩
  let wOf : (Fin m₁ → V) × (Fin m₂ → V) → Fin ((m₁ + 1) + (m₂ + 1) + 1) → V :=
    fun fg ↦ concatClosedWalk (pathVertices i j fg.1) (pathVertices i j fg.2)
  change ∑ fg ∈ P,
      (inhomogeneousRandomMeasure V p).real
        (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2) ≤
    ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) / n ^ 2
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun fg : (Fin m₁ → V) × (Fin m₂ → V) ↦ walkFirstOcc (wOf fg))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hpat : ∀ pat : Fin ((m₁ + 1) + (m₂ + 1) + 1) → Fin ((m₁ + 1) + (m₂ + 1) + 1),
      ∑ fg ∈ P.filter (fun fg ↦ walkFirstOcc (wOf fg) = pat),
        (inhomogeneousRandomMeasure V p).real
          (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2) ≤
        M ^ (2 * s) / n ^ 2 := by
    intro pat
    let fib := P.filter (fun fg ↦ walkFirstOcc (wOf fg) = pat)
    change ∑ fg ∈ fib, _ ≤ _
    by_cases hfib : fib.Nonempty
    · obtain ⟨fg₀, hfg₀⟩ := hfib
      have hfg₀P := (Finset.mem_filter.mp hfg₀).1
      have hpat₀ : walkFirstOcc (wOf fg₀) = pat := (Finset.mem_filter.mp hfg₀).2
      have hmem₁ := Finset.mem_product.mp (Finset.mem_filter.mp hfg₀P).1
      have hinj₁ : Function.Injective (pathVertices i j fg₀.1) := (Finset.mem_filter.mp hmem₁.1).2
      have hinj₂ : Function.Injective (pathVertices i j fg₀.2) := (Finset.mem_filter.mp hmem₁.2).2
      have hne₀ : (⟨m₁, fg₀.1⟩ : Σ m, Fin m → V) ≠ ⟨m₂, fg₀.2⟩ :=
        (Finset.mem_filter.mp hfg₀P).2
      let v₀ := wOf fg₀
      let v_cnt := (walkVertexFinset pat).card
      let e_cnt := (walkEdgeFinset pat).card
      have hmid₀ : pathVertices i j fg₀.1 (Fin.last (m₁ + 1)) =
          pathVertices i j fg₀.2 (Fin.last (m₂ + 1)) := by
        simp [pathVertices_last]
      have hv_eq : (walkVertexFinset v₀).card = v_cnt := by
        rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
      have he_eq : (walkEdgeFinset v₀).card = e_cnt := by
        rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpat₀]
      have hV_eq : walkVertexFinset v₀ =
          walkVertexFinset (pathVertices i j fg₀.1) ∪
            walkVertexFinset (pathVertices i j fg₀.2) :=
        walkVertexFinset_concatClosedWalk_eq _ _ hmid₀
      have hE_eq : walkEdgeFinset v₀ =
          walkEdgeFinset (pathVertices i j fg₀.1) ∪
            walkEdgeFinset (pathVertices i j fg₀.2) :=
        walkEdgeFinset_concatClosedWalk_eq _ _ hmid₀
      have hv_le_e : v_cnt ≤ e_cnt := by
        rw [← hv_eq, ← he_eq, hV_eq, hE_eq]
        exact card_walkVertexFinset_le_card_walkEdgeFinset_of_ne_simple_paths hij
          fg₀.1 fg₀.2 hinj₁ hinj₂ hne₀
      have he_le : e_cnt ≤ 2 * s := by
        rw [← he_eq, hE_eq]
        calc
          (walkEdgeFinset (pathVertices i j fg₀.1) ∪
              walkEdgeFinset (pathVertices i j fg₀.2)).card
              ≤ (walkEdgeFinset (pathVertices i j fg₀.1)).card +
                  (walkEdgeFinset (pathVertices i j fg₀.2)).card := Finset.card_union_le _ _
          _ = (m₁ + 1) + (m₂ + 1) := by
              rw [card_walkEdgeFinset_of_injective hinj₁, card_walkEdgeFinset_of_injective hinj₂]
          _ ≤ 2 * s := by omega
      have hv_ge2 : 2 ≤ v_cnt := by
        rw [← hv_eq]
        exact two_le_card_walkVertexFinset v₀ hij
          ((mem_walkVertexFinset_iff v₀).mpr
            ⟨0, by simp [v₀, wOf, concatClosedWalk_zero, pathVertices_zero]⟩)
          ((mem_walkVertexFinset_iff v₀).mpr
            ⟨⟨m₁ + 1, by omega⟩, by simp [v₀, wOf, concatClosedWalk_mid, pathVertices_last]⟩)
      have hfib_card : fib.card ≤ Fintype.card V ^ (v_cnt - 2) := by
        have hsub : fib.image wOf ⊆
            Finset.univ.filter (fun w : Fin ((m₁ + 1) + (m₂ + 1) + 1) → V ↦
              walkFirstOcc w = pat ∧ w 0 = i ∧ w ⟨m₁ + 1, by omega⟩ = j) := by
          intro w hw
          obtain ⟨fg, hfg, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfg).2,
            by simp [wOf, concatClosedWalk_zero, pathVertices_zero],
            by simp [wOf, concatClosedWalk_mid, pathVertices_last]⟩
        calc
          fib.card = (fib.image wOf).card :=
            (Finset.card_image_of_injective _ (concatClosedWalk_pair_injective i j m₁ m₂)).symm
          _ ≤ (Finset.univ.filter (fun w : Fin ((m₁ + 1) + (m₂ + 1) + 1) → V ↦
              walkFirstOcc w = pat ∧ w 0 = i ∧ w ⟨m₁ + 1, by omega⟩ = j)).card :=
            Finset.card_le_card hsub
          _ ≤ Fintype.card V ^ (v_cnt - 2) :=
            card_fiber_walkFirstOcc_fix_two_le pat (q := ⟨m₁ + 1, by omega⟩) hij
      have hfibR : (fib.card : ℝ) ≤ n ^ (v_cnt - 2) := by
        dsimp [n]
        exact_mod_cast hfib_card
      have hterm : ∀ fg ∈ fib,
          (inhomogeneousRandomMeasure V p).real
            (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2) ≤
          (M / n) ^ e_cnt := by
        intro fg hfg
        have hfgP := (Finset.mem_filter.mp hfg).1
        have hpatfg : walkFirstOcc (wOf fg) = pat := (Finset.mem_filter.mp hfg).2
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hfgP).1
        have h1 : Function.Injective (pathVertices i j fg.1) := (Finset.mem_filter.mp hmem.1).2
        have h2 : Function.Injective (pathVertices i j fg.2) := (Finset.mem_filter.mp hmem.2).2
        rw [measureReal_pathEdgeEvent_inter_inhomogeneousRandomMeasure p fg.1 fg.2 h1 h2]
        have hnd : ∀ e ∈ walkEdgeFinset (pathVertices i j fg.1) ∪
            walkEdgeFinset (pathVertices i j fg.2), ¬ e.IsDiag := by
          intro e he
          rcases Finset.mem_union.mp he with he₁ | he₂
          · exact walkEdgeFinset_nonDiag_of_injective h1 e he₁
          · exact walkEdgeFinset_nonDiag_of_injective h2 e he₂
        have hc_eq :
            (walkEdgeFinset (pathVertices i j fg.1) ∪
              walkEdgeFinset (pathVertices i j fg.2)).card = e_cnt := by
          rw [← walkEdgeFinset_concatClosedWalk_eq _ _ (by simp [pathVertices_last]),
            card_walkEdgeFinset_eq_card_walkFirstOcc, hpatfg]
        rw [← hc_eq]
        exact prod_prob_le_pow p hle hnd
      have hn_bd : n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt ≤ n⁻¹ ^ 2 :=
        pow_mul_inv_pow_le hn1 (a := v_cnt - 2) (b := e_cnt) (k := 2) (by omega)
      have hM_bd : M ^ e_cnt ≤ M ^ (2 * s) := pow_le_pow_right₀ hM he_le
      calc
        ∑ fg ∈ fib,
            (inhomogeneousRandomMeasure V p).real
              (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2)
            ≤ ∑ _fg ∈ fib, (M / n) ^ e_cnt := Finset.sum_le_sum hterm
        _ = (fib.card : ℝ) * (M / n) ^ e_cnt := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n ^ (v_cnt - 2) * (M / n) ^ e_cnt := by gcongr
        _ = M ^ e_cnt * (n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt) := by
            rw [div_eq_mul_inv, mul_pow]; ring
        _ ≤ M ^ (2 * s) * n⁻¹ ^ 2 := mul_le_mul hM_bd hn_bd (by positivity) (by positivity)
        _ = M ^ (2 * s) / n ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]
      positivity
  have hPcard :
      ((m₁ + 1) + (m₂ + 1) + 1) ^ ((m₁ + 1) + (m₂ + 1) + 1) ≤ (2 * s + 1) ^ (2 * s + 1) := by
    have hle_base : (m₁ + 1) + (m₂ + 1) + 1 ≤ 2 * s + 1 := by omega
    exact Nat.pow_le_pow_left hle_base _ |>.trans (Nat.pow_le_pow_right (by omega) hle_base)
  calc
    ∑ pat : Fin ((m₁ + 1) + (m₂ + 1) + 1) → Fin ((m₁ + 1) + (m₂ + 1) + 1),
        ∑ fg ∈ P.filter (fun fg ↦ walkFirstOcc (wOf fg) = pat),
          (inhomogeneousRandomMeasure V p).real
            (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2)
        ≤ ∑ _pat : Fin ((m₁ + 1) + (m₂ + 1) + 1) → Fin ((m₁ + 1) + (m₂ + 1) + 1),
            M ^ (2 * s) / n ^ 2 := Finset.sum_le_sum fun pat _ ↦ hpat pat
    _ = ((((m₁ + 1) + (m₂ + 1) + 1) ^ ((m₁ + 1) + (m₂ + 1) + 1) : ℕ) : ℝ) *
          (M ^ (2 * s) / n ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
    _ ≤ ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) / n ^ 2 := by
          have hPcardR :
              ((((m₁ + 1) + (m₂ + 1) + 1) ^ ((m₁ + 1) + (m₂ + 1) + 1) : ℕ) : ℝ) ≤
                ((2 * s + 1 : ℝ) ^ (2 * s + 1)) := by
            exact_mod_cast hPcard
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPcardR (by positivity))
            (by positivity)

private lemma pairwise_pathEdgeEvent_inter_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (s : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ M / (Fintype.card V : ℝ))
    {i j : V} (hij : i ≠ j) :
    ∑ x ∈ simplePathFinset i j s, ∑ y ∈ (simplePathFinset i j s).erase x,
        (inhomogeneousRandomMeasure V p).real
          (pathEdgeEvent (i := i) (j := j) x.2 ∩ pathEdgeEvent (i := i) (j := j) y.2) ≤
      (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
  classical
  let S := simplePathFinset i j s
  let f : (Σ m : ℕ, Fin m → V) → (Σ m : ℕ, Fin m → V) → ℝ := fun x y ↦
    if x ≠ y then (inhomogeneousRandomMeasure V p).real
      (pathEdgeEvent (i := i) (j := j) x.2 ∩ pathEdgeEvent (i := i) (j := j) y.2)
    else 0
  have hrewrite :
      ∑ x ∈ S, ∑ y ∈ S.erase x,
          (inhomogeneousRandomMeasure V p).real
            (pathEdgeEvent (i := i) (j := j) x.2 ∩ pathEdgeEvent (i := i) (j := j) y.2) =
        ∑ m₁ ∈ Finset.range s, ∑ m₂ ∈ Finset.range s,
          ∑ fg ∈ ((Finset.univ.filter fun f₁ : Fin m₁ → V ↦
              Function.Injective (pathVertices i j f₁)) ×ˢ
            (Finset.univ.filter fun f₂ : Fin m₂ → V ↦
              Function.Injective (pathVertices i j f₂))).filter
            (fun fg ↦ (⟨m₁, fg.1⟩ : Σ m, Fin m → V) ≠ ⟨m₂, fg.2⟩),
            (inhomogeneousRandomMeasure V p).real
              (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2) := by
    have h1 : ∀ x ∈ S,
        ∑ y ∈ S.erase x,
          (inhomogeneousRandomMeasure V p).real
            (pathEdgeEvent (i := i) (j := j) x.2 ∩ pathEdgeEvent (i := i) (j := j) y.2) =
          ∑ y ∈ S, f x y := by
      intro x hx
      rw [← Finset.add_sum_erase S (f x) hx]
      simp only [f, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      simp [hne]
    rw [Finset.sum_congr rfl h1]
    simp only [S, simplePathFinset_def, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [← Finset.sum_product' (f := fun f₁ f₂ ↦ f ⟨m₁, f₁⟩ ⟨m₂, f₂⟩), Finset.sum_filter]
  rw [hrewrite]
  calc
    ∑ m₁ ∈ Finset.range s, ∑ m₂ ∈ Finset.range s,
        ∑ fg ∈ ((Finset.univ.filter fun f₁ : Fin m₁ → V ↦
            Function.Injective (pathVertices i j f₁)) ×ˢ
          (Finset.univ.filter fun f₂ : Fin m₂ → V ↦
            Function.Injective (pathVertices i j f₂))).filter
          (fun fg ↦ (⟨m₁, fg.1⟩ : Σ m, Fin m → V) ≠ ⟨m₂, fg.2⟩),
          (inhomogeneousRandomMeasure V p).real
            (pathEdgeEvent (i := i) (j := j) fg.1 ∩ pathEdgeEvent (i := i) (j := j) fg.2)
        ≤ ∑ _m₁ ∈ Finset.range s, ∑ _m₂ ∈ Finset.range s,
            ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 :=
          Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦
            pairwise_pathEdgeEvent_inter_sum_for_lengths_le p
              (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) hM hle hij
    _ = (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) /
          (Fintype.card V : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- Quantitative finite-graph Bonferroni approximation of the geodesic CDF `P(G.edist i j ≤ s)`
by the truncated expected adjacency power sum `∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j`
for `i ≠ j` and `1 ≤ s`. -/
theorem abs_measureReal_edist_le_sub_sum_pow_expectedAdjMatrix_le {V : Type*}
    [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) {s : ℕ} (hs : 1 ≤ s)
    {M : ℝ} (hM : 1 ≤ M)
    (hle : ∀ u v : V, expectedAdjMatrix p u v ≤ M / (Fintype.card V : ℝ))
    {i j : V} (hij : i ≠ j) :
    |(inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.edist i j ≤ (s : ℕ∞)} -
        ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j| ≤
      ((s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) +
          (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1))) *
        M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
  let μ := inhomogeneousRandomMeasure V p
  let S := simplePathFinset i j s
  have hbonf := abs_measureReal_biUnion_sub_sum_le μ S
    (fun x ↦ pathEdgeEvent (i := i) (j := j) x.2)
  rw [← edist_le_eq_iUnion_pathEdgeEvent hij s] at hbonf
  have hsum_prob :
      ∑ x ∈ S, μ.real (pathEdgeEvent (i := i) (j := j) x.2) =
        ∑ m ∈ Finset.range s,
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            pathExpectedEdgeProd p (i := i) (j := j) f := by
    simp only [S, simplePathFinset_def, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
    exact measureReal_pathEdgeEvent_inhomogeneousRandomMeasure p f (Finset.mem_filter.mp hf).2
  have hIcc :
      ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j =
        ∑ m ∈ Finset.range s, (expectedAdjMatrix p ^ (m + 1)) i j := by
    have himg : Finset.Icc 1 s = (Finset.range s).image (· + 1) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨ht1, hts⟩; exact ⟨t - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hdiff_noninj :
      |∑ x ∈ S, μ.real (pathEdgeEvent (i := i) (j := j) x.2) -
          ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j| ≤
        (s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
    rw [hsum_prob, hIcc, abs_sub_comm, ← Finset.sum_sub_distrib]
    have hterm_bd : ∀ m ∈ Finset.range s,
        0 ≤ (expectedAdjMatrix p ^ (m + 1)) i j -
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            pathExpectedEdgeProd p (i := i) (j := j) f ∧
        (expectedAdjMatrix p ^ (m + 1)) i j -
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            pathExpectedEdgeProd p (i := i) (j := j) f ≤
          ((s + 1 : ℝ) ^ (s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
      intro m hm
      have hms : m < s := Finset.mem_range.mp hm
      obtain ⟨h0, hbd⟩ := noninj_pathExpectedEdgeProd_sum_le p m hM hle hij
      refine ⟨h0, hbd.trans ?_⟩
      have hpow1 : ((m + 2 : ℝ) ^ (m + 2)) ≤ ((s + 1 : ℝ) ^ (s + 1)) := by
        have hbase : (m + 2 : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ s + 1)
        have h1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast (Nat.le_trans hs (Nat.le_succ s))
        exact (pow_le_pow_left₀ (by positivity) hbase (m + 2)).trans
          (pow_le_pow_right₀ h1 (by omega : m + 2 ≤ s + 1))
      have hpow2 : M ^ (m + 1) ≤ M ^ (2 * s) := pow_le_pow_right₀ hM (by omega : m + 1 ≤ 2 * s)
      gcongr
    rw [abs_of_nonneg (Finset.sum_nonneg fun m hm ↦ (hterm_bd m hm).1)]
    calc
      ∑ m ∈ Finset.range s,
          ((expectedAdjMatrix p ^ (m + 1)) i j -
            ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
              pathExpectedEdgeProd p (i := i) (j := j) f)
          ≤ ∑ _m ∈ Finset.range s,
              ((s + 1 : ℝ) ^ (s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 :=
            Finset.sum_le_sum fun m hm ↦ (hterm_bd m hm).2
      _ = (s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hinter_bd := pairwise_pathEdgeEvent_inter_sum_le p s hM hle hij
  have htri :
      |μ.real {G : SimpleGraph V | G.edist i j ≤ (s : ℕ∞)} -
          ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j| ≤
        |μ.real {G : SimpleGraph V | G.edist i j ≤ (s : ℕ∞)} -
            ∑ x ∈ S, μ.real (pathEdgeEvent (i := i) (j := j) x.2)| +
          |∑ x ∈ S, μ.real (pathEdgeEvent (i := i) (j := j) x.2) -
            ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j| :=
    abs_sub_le _ _ _
  have hcomb :
      |μ.real {G : SimpleGraph V | G.edist i j ≤ (s : ℕ∞)} -
          ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix p ^ t) i j| ≤
        ((s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) /
            (Fintype.card V : ℝ) ^ 2) +
          ((s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) * M ^ (2 * s) / (Fintype.card V : ℝ) ^ 2) := by
    have h1 := htri.trans (add_le_add hbonf hdiff_noninj)
    have h2 :
        (∑ x ∈ S, ∑ y ∈ S.erase x, μ.real
            (pathEdgeEvent (i := i) (j := j) x.2 ∩ pathEdgeEvent (i := i) (j := j) y.2)) ≤
          (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1)) * M ^ (2 * s) /
            (Fintype.card V : ℝ) ^ 2 := hinter_bd
    linarith
  refine hcomb.trans_eq ?_
  ring

end FiniteGraphBounds

/-! ### 5. Asymptotic sparse-ensemble geodesic CDF approximations -/

section SparseEnsembleApprox

private lemma abs_one_sub_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 - Real.exp (-x) - x| ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h2 : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g (-Real.exp (-t) + (1 - t)) t := by
      intro t
      have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h_poly : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + t) t :=
        hlin.add hsq
      convert h_exp.sub h_poly using 1
      ring
    have hanti : Antitone g := antitone_of_hasDerivAt_nonpos hderiv fun t ↦ by
      have hexp : 1 - t ≤ Real.exp (-t) := Real.one_sub_le_exp_neg t
      change -Real.exp (-t) + (1 - t) ≤ 0
      linarith
    have hle : g x ≤ g 0 := hanti hx
    have h0 : g 0 = 0 := by dsimp [g]; norm_num
    rw [h0] at hle
    dsimp [g] at hle
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma pow_expectedAdjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∀ (t : ℕ) (u v : V), 0 ≤ (expectedAdjMatrix p ^ t) u v
  | 0, u, v => by
    rw [pow_zero]
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | t + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (pow_expectedAdjMatrix_nonneg p t u w) (expectedAdjMatrix_nonneg p w v)

private lemma isLittleO_const_mul_pow_div_sq {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {s : ℕ}
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ))
    (K C₁ : ℝ) :
    (fun n ↦ K * (C₁ * max 1 (expectedMeanDegree (p n))) ^ (2 * s) /
        (Fintype.card (V n) : ℝ) ^ 2) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)⁻¹ := by
  have hne : ∀ᶠ n in atTop, (Fintype.card (V n) : ℝ) ≠ 0 :=
    (hcard.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  have hinv_bigO :
      (fun n ↦ (Fintype.card (V n) : ℝ)⁻¹ ^ 2) =O[atTop]
        fun n ↦ (Fintype.card (V n) : ℝ)⁻¹ ^ 2 :=
    isBigO_refl _ atTop
  have hmul :
      (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s) *
          (Fintype.card (V n) : ℝ)⁻¹ ^ 2) =o[atTop]
        fun n ↦ (Fintype.card (V n) : ℝ) * (Fintype.card (V n) : ℝ)⁻¹ ^ 2 :=
    hdeg.mul_isBigO hinv_bigO
  have hscaled := hmul.const_mul_left (K * C₁ ^ (2 * s))
  refine hscaled.congr' (Eventually.of_forall fun n ↦ ?_) ?_
  · dsimp only
    rw [mul_pow, div_eq_mul_inv, inv_pow]
    ring
  · filter_upwards [hne] with n hn
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Unconditional sparse-ensemble geodesic CDF approximation by the truncated expected adjacency
power sum `∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j`. -/
theorem sparse_geodesic_cdf_approx {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {s : ℕ} (hs : 1 ≤ s)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ η : ℕ → ℝ,
      (η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} -
          ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j| ≤ η n := by
  obtain ⟨hcard, hpos_mean, _, ⟨C, _, hC⟩, _⟩ := (isSparseEnsemble_def V p).mp hsp
  let C₁ : ℝ := max C 1
  let K : ℝ :=
    (s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) + (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1))
  let M : ℕ → ℝ := fun n ↦ C₁ * max 1 (expectedMeanDegree (p n))
  let η : ℕ → ℝ := fun n ↦ K * (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2
  refine ⟨η, isLittleO_const_mul_pow_div_sq hcard hdeg K C₁, ?_⟩
  filter_upwards [hpos_mean, hC, hcard.eventually_gt_atTop 0] with n hn_pos hn_C hn_card
  intro i j hij
  have hM : 1 ≤ M n := by
    have hC₁ : 1 ≤ C₁ := le_max_right C 1
    have hmax : 1 ≤ max 1 (expectedMeanDegree (p n)) := le_max_left _ _
    exact one_le_mul_of_one_le_of_one_le hC₁ hmax
  have hle : ∀ u v : V n, expectedAdjMatrix (p n) u v ≤ M n / (Fintype.card (V n) : ℝ) := by
    intro u v
    refine (hn_C u v).trans ?_
    have hC_le : C ≤ C₁ := le_max_left C 1
    have hd_le : expectedMeanDegree (p n) ≤ max 1 (expectedMeanDegree (p n)) := le_max_right _ _
    have hnum : C * expectedMeanDegree (p n) ≤ M n :=
      mul_le_mul hC_le hd_le hn_pos.le (zero_le_one.trans (le_max_right C 1))
    exact div_le_div_of_nonneg_right hnum hn_card.le
  exact abs_measureReal_edist_le_sub_sum_pow_expectedAdjMatrix_le (p n) hs hM hle hij

/-- Unconditional sparse-ensemble geodesic CDF approximation by the Poisson-type exponential formula
`1 - Real.exp (-(∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j))`. -/
theorem sparse_geodesic_cdf_exp_approx {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {s : ℕ} (hs : 1 ≤ s)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ η : ℕ → ℝ,
      (η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} -
          (1 - Real.exp
            (-(∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j)))| ≤ η n := by
  obtain ⟨hcard, hpos_mean, _, ⟨C, _, hC⟩, _⟩ := (isSparseEnsemble_def V p).mp hsp
  let C₁ : ℝ := max C 1
  let K : ℝ :=
    (s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) +
      (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1)) + (s : ℝ) ^ 2 / 2
  let M : ℕ → ℝ := fun n ↦ C₁ * max 1 (expectedMeanDegree (p n))
  let η : ℕ → ℝ := fun n ↦ K * (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2
  refine ⟨η, isLittleO_const_mul_pow_div_sq hcard hdeg K C₁, ?_⟩
  filter_upwards [hpos_mean, hC, hcard.eventually_gt_atTop 0] with n hn_pos hn_C hn_card
  intro i j hij
  have hM : 1 ≤ M n :=
    one_le_mul_of_one_le_of_one_le (le_max_right C 1) (le_max_left _ _)
  have hle : ∀ u v : V n, expectedAdjMatrix (p n) u v ≤ M n / (Fintype.card (V n) : ℝ) := by
    intro u v
    refine (hn_C u v).trans ?_
    have hnum : C * expectedMeanDegree (p n) ≤ M n :=
      mul_le_mul (le_max_left C 1) (le_max_right _ _) hn_pos.le
        (zero_le_one.trans (le_max_right C 1))
    exact div_le_div_of_nonneg_right hnum hn_card.le
  let X : ℝ := ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun t _ ↦ pow_expectedAdjMatrix_nonneg (p n) t i j
  have hX_le : X ≤ (s : ℝ) * (M n) ^ s / (Fintype.card (V n) : ℝ) := by
    have hterm : ∀ t ∈ Finset.Icc 1 s,
        (expectedAdjMatrix (p n) ^ t) i j ≤ (M n) ^ s / (Fintype.card (V n) : ℝ) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hts : t ≤ s := (Finset.mem_Icc.mp ht).2
      have hbd := pow_expectedAdjMatrix_le_of_entry_le (p n) (by positivity) hle t ht1 i j
      have hcard_pow :
          (Fintype.card (V n) : ℝ) ^ (t - 1) * (M n / (Fintype.card (V n) : ℝ)) ^ t =
            (M n) ^ t / (Fintype.card (V n) : ℝ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        rw [Nat.add_sub_cancel, div_eq_mul_inv, mul_pow, pow_succ]
        have hn0 : (Fintype.card (V n) : ℝ) ≠ 0 := hn_card.ne'
        calc
          (Fintype.card (V n) : ℝ) ^ k * ((M n) ^ (k + 1) *
              ((Fintype.card (V n) : ℝ)⁻¹ ^ k * (Fintype.card (V n) : ℝ)⁻¹))
              = ((Fintype.card (V n) : ℝ) * (Fintype.card (V n) : ℝ)⁻¹) ^ k *
                  ((M n) ^ (k + 1) * (Fintype.card (V n) : ℝ)⁻¹) := by
                rw [mul_pow]; ring
          _ = (M n) ^ (k + 1) / (Fintype.card (V n) : ℝ) := by
                rw [mul_inv_cancel₀ hn0, one_pow, one_mul, div_eq_mul_inv]
      rw [hcard_pow] at hbd
      exact hbd.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hM hts) hn_card.le)
    calc
      X ≤ ∑ _t ∈ Finset.Icc 1 s, (M n) ^ s / (Fintype.card (V n) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (s : ℝ) * (M n) ^ s / (Fintype.card (V n) : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  have hexp_err :
      |1 - Real.exp (-X) - X| ≤
        ((s : ℝ) ^ 2 / 2) * (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2 := by
    refine (abs_one_sub_exp_neg_sub_le hX_nonneg).trans ?_
    have hsq : X ^ 2 ≤ ((s : ℝ) * (M n) ^ s / (Fintype.card (V n) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hX_nonneg hX_le 2
    have hrhs :
        ((s : ℝ) * (M n) ^ s / (Fintype.card (V n) : ℝ)) ^ 2 / 2 =
          ((s : ℝ) ^ 2 / 2) * (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm s 2]
      ring
    linarith
  have hcdf := abs_measureReal_edist_le_sub_sum_pow_expectedAdjMatrix_le (p n) hs hM hle hij
  have htri :
      |(inhomogeneousRandomMeasure (V n) (p n)).real
          {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} - (1 - Real.exp (-X))| ≤
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} - X| +
          |1 - Real.exp (-X) - X| := by
    rw [abs_sub_comm (1 - Real.exp (-X)) X]
    exact abs_sub_le _ _ _
  calc
    |(inhomogeneousRandomMeasure (V n) (p n)).real
        {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} - (1 - Real.exp (-X))|
        ≤ ((s : ℝ) * ((s + 1 : ℝ) ^ (s + 1)) +
              (s : ℝ) ^ 2 * ((2 * s + 1 : ℝ) ^ (2 * s + 1))) *
            (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2 +
          ((s : ℝ) ^ 2 / 2) * (M n) ^ (2 * s) / (Fintype.card (V n) : ℝ) ^ 2 :=
          htri.trans (add_le_add hcdf hexp_err)
    _ = η n := by dsimp [η, K]; ring

end SparseEnsembleApprox

end SimpleGraph
