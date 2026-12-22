module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.GraphMinor.ThomassenMenger

/-!
# Coarse Menger Properties, Distance-Power Reduction, and Canonical Conjectures

This module develops reusable Layer-3 foundations for coarse Menger theory on arbitrary simple
graphs `G : SimpleGraph V` (without finiteness, local finiteness, or decidability restrictions on
the core predicates), following the `RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md`):

1. **Distance-separated path families and coarse ball separators**:
   `SimpleGraph.HasDistSeparatedPaths`, `SimpleGraph.IsCoarseSeparator`,
   `SimpleGraph.HasCoarseSeparatorCardLe`, and `SimpleGraph.HasCoarseMengerProp`, with walk-to-path
   equivalences, `d = 1` vertex-disjointness and `ℓ = 0` vertex-separator characterizations,
   `Finset` `encard` equivalence, monotonicity, `S ↔ T` symmetry, `Iso` invariance, and pigeonhole
   mutual exclusion when `2 * ℓ < d` and `m < k`.
2. **Distance-power metric comparison and reduction from `d = 3` to all `d ≥ 1`**:
   two-sided metric bounds relating `G.edist` and `(G.graphPower d).edist`, walk-lifting along
   `G.graphPower d` (`d = 3` lifts to `d + 1` in `G`), and the object-wise implication
   `(G.graphPower d).HasCoarseMengerProp S T k 3 m ℓ → G.HasCoarseMengerProp S T k d m (d * ℓ)`.
3. **Canonical coarse Menger conjecture hierarchy and boundary counterexamples**:
   universe-polymorphic and `Type`-level standard Lean axioms `Prop` formulations for the coarse
   Menger
   conjecture, bounded-degree induced Menger property, relaxed-count coarse Menger conjecture, and
   Georgakopoulos's ball-avoiding coarse Menger conjecture, paired with standard Lean axioms
   conditional
   implications, `ULift` universe transfers, the `K_{2C+1,2C+1}` counterexample without bounded
   degree, and `k = 1` / empty-graph sharpness witnesses.
4. **Unconditional base cases, classical Menger bridge, and concrete witnesses**:
   unconditional proofs for `k = 0`, `k = 1`, and `Δ = 0`, the arbitrary-graph `d = 1` Menger
   bridge via `SimpleGraph.exists_disjoint_paths_or_separator_lt`, and `[Nontrivial]` witnesses on
   `pathGraph 4` and `pathGraph 5`.

## Main declarations

* **Core predicates and equivalences**: `SimpleGraph.HasDistSeparatedPaths`,
  `SimpleGraph.hasDistSeparatedPaths_def`, `SimpleGraph.hasDistSeparatedPaths_iff`,
  `SimpleGraph.hasDistSeparatedPaths_iff_exists_walks`,
  `SimpleGraph.hasDistSeparatedPaths_one_iff_disjoint`, `SimpleGraph.IsCoarseSeparator`,
  `SimpleGraph.isCoarseSeparator_def`, `SimpleGraph.isCoarseSeparator_iff`,
  `SimpleGraph.isCoarseSeparator_iff_metricBall`, `SimpleGraph.isCoarseSeparator_iff_forall_walk`,
  `SimpleGraph.isCoarseSeparator_zero_iff`, `SimpleGraph.isCoarseSeparator_zero_iff_forall_walk`,
  `SimpleGraph.HasCoarseSeparatorCardLe`, `SimpleGraph.hasCoarseSeparatorCardLe_def`,
  `SimpleGraph.hasCoarseSeparatorCardLe_iff`,
  `SimpleGraph.hasCoarseSeparatorCardLe_iff_exists_finset`, `SimpleGraph.HasCoarseMengerProp`,
  `SimpleGraph.hasCoarseMengerProp_def`, `SimpleGraph.hasCoarseMengerProp_iff`.
* **Functoriality and soundness**: `SimpleGraph.hasDistSeparatedPaths_comm`,
  `SimpleGraph.isCoarseSeparator_comm`, `SimpleGraph.hasCoarseSeparatorCardLe_comm`,
  `SimpleGraph.hasCoarseMengerProp_comm`, `SimpleGraph.Iso.hasDistSeparatedPaths_iff`,
  `SimpleGraph.Iso.isCoarseSeparator_iff`, `SimpleGraph.Iso.hasCoarseSeparatorCardLe_iff`,
  `SimpleGraph.Iso.hasCoarseMengerProp_iff`,
  `SimpleGraph.not_hasCoarseSeparatorCardLe_of_hasDistSeparatedPaths`.
* **Distance-power reduction**: `SimpleGraph.edist_le_mul_of_edist_graphPower_le`,
  `SimpleGraph.edist_graphPower_le_of_edist_le_mul`,
  `SimpleGraph.HasDistSeparatedPaths.of_graphPower_three`,
  `SimpleGraph.HasDistSeparatedPaths.of_graphPower`,
  `SimpleGraph.IsCoarseSeparator.of_graphPower`,
  `SimpleGraph.HasCoarseSeparatorCardLe.of_graphPower`,
  `SimpleGraph.HasCoarseMengerProp.of_graphPower`.
* **Canonical conjectures and conditional hierarchy**:
  `SimpleGraph.CoarseMengerConjectureAtUniv`, `SimpleGraph.CoarseMengerConjectureAt`,
  `SimpleGraph.CoarseMengerConjectureUniv`, `SimpleGraph.CoarseMengerConjecture`,
  `SimpleGraph.coarseMengerConjectureAtUniv_three_iff_forall_ge_one`,
  `SimpleGraph.coarseMengerConjectureAtUniv_three_iff_forall_ge_three`,
  `SimpleGraph.coarseMengerConjectureUniv_iff_at_three`,
  `SimpleGraph.BoundedDegreeInducedMengerAtUniv`, `SimpleGraph.BoundedDegreeInducedMengerAt`,
  `SimpleGraph.BoundedDegreeInducedMengerUniv`, `SimpleGraph.BoundedDegreeInducedMenger`,
  `SimpleGraph.LinearBallCoarseMengerConjectureAtUniv`,
  `SimpleGraph.LinearBallCoarseMengerConjectureAt`,
  `SimpleGraph.LinearBallCoarseMengerConjectureUniv`,
  `SimpleGraph.LinearBallCoarseMengerConjecture`,
  `SimpleGraph.HasDistSeparatedPathsAvoidingBall`,
  `SimpleGraph.GeorgakopoulosCoarseMengerConjectureAtUniv`,
  `SimpleGraph.GeorgakopoulosCoarseMengerConjectureAt`,
  `SimpleGraph.GeorgakopoulosCoarseMengerConjectureUniv`,
  `SimpleGraph.GeorgakopoulosCoarseMengerConjecture`,
  `SimpleGraph.CoarseMengerConjectureAtUniv.linearBall`,
  `SimpleGraph.CoarseMengerConjectureAtUniv.georgakopoulos`.
* **Base cases, Menger bridge, and witnesses**: `SimpleGraph.coarseMengerConjectureAtUniv_zero`,
  `SimpleGraph.coarseMengerConjectureAtUniv_one`,
  `SimpleGraph.boundedDegreeInducedMengerAtUniv_zero`,
  `SimpleGraph.hasCoarseMengerProp_one_dist_zero`,
  `SimpleGraph.hasCoarseMengerProp_one_dist`,
  `SimpleGraph.coarseMengerConjectureAtUniv_dist_one`,
  `SimpleGraph.not_hasCoarseMengerProp_completeBipartiteGraph`,
  `SimpleGraph.not_unbounded_degree_induced_menger`, `SimpleGraph.not_georgakopoulos_at_one`,
  `SimpleGraph.not_georgakopoulos_without_nonempty`,
  `SimpleGraph.hasDistSeparatedPaths_pathGraph_four`,
  `SimpleGraph.not_hasDistSeparatedPaths_pathGraph_four_two`,
  `SimpleGraph.hasDistSeparatedPaths_pathGraph_five_two`,
  `SimpleGraph.isCoarseSeparator_pathGraph_four`,
  `SimpleGraph.not_isCoarseSeparator_pathGraph_four_singleton`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *A counterexample to the coarse Menger conjecture*,
  arXiv:2401.06685 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Distance-Separated Path Families and Coarse Ball Separators -/

section CoreDefsAndAPI
variable {V W : Type*}

/-- `G.HasDistSeparatedPaths S T k d` asserts that `G` contains `k` paths from `S` to `T` whose
vertex supports lie pairwise at extended graph distance at least `d`. -/
def HasDistSeparatedPaths (G : SimpleGraph V) (S T : Set V) (k d : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
    (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
    Pairwise fun i j ↦ (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support}

lemma hasDistSeparatedPaths_def (G : SimpleGraph V) (S T : Set V) (k d : ℕ) :
    G.HasDistSeparatedPaths S T k d =
      ∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦
          (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support} := rfl

@[simp, grind =] lemma hasDistSeparatedPaths_iff {G : SimpleGraph V} {S T : Set V} {k d : ℕ} :
    G.HasDistSeparatedPaths S T k d ↔
      ∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦
          (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support} := Iff.rfl

/-- `G.HasDistSeparatedPaths S T k d` is equivalent to the existence of `k` arbitrary `S`–`T`
walks whose supports have pairwise distance at least `d`, by pruning each walk to a path via
`SimpleGraph.Walk.toPath`. -/
theorem hasDistSeparatedPaths_iff_exists_walks {G : SimpleGraph V} {S T : Set V} {k d : ℕ} :
    G.HasDistSeparatedPaths S T k d ↔
      ∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧
        Pairwise fun i j ↦
          (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support} := by
  refine ⟨fun ⟨a, b, P, ha, hb, _, hpair⟩ ↦ ⟨a, b, P, ha, hb, hpair⟩,
    fun ⟨a, b, P, ha, hb, hpair⟩ ↦ ?_⟩
  classical
  refine ⟨a, b, fun i ↦ (P i).toPath, ha, hb, fun i ↦ (P i).toPath.isPath, fun i j hij ↦ ?_⟩
  dsimp only; rw [le_edistSets_iff]; intro x hx y hy
  exact le_edistSets_iff.mp (hpair hij) x ((P i).support_toPath_subset_support hx)
    y ((P j).support_toPath_subset_support hy)

/-- At distance `d = 1`, `G.HasDistSeparatedPaths S T k 1` is equivalent to the existence of `k`
pairwise vertex-disjoint `S`–`T` paths. -/
theorem hasDistSeparatedPaths_one_iff_disjoint {G : SimpleGraph V} {S T : Set V} {k : ℕ} :
    G.HasDistSeparatedPaths S T k 1 ↔
      ∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  rw [hasDistSeparatedPaths_iff]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun P ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  dsimp only; rw [Nat.cast_one, le_edistSets_iff, List.disjoint_left]
  refine ⟨fun h x hx hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have h1 := h x hx x hy; simp at h1
  · have hne : x ≠ y := fun hxy ↦ h hx (hxy ▸ hy)
    by_contra hlt; push Not at hlt
    exact hne (edist_eq_zero_iff.mp (Order.lt_one_iff.mp hlt))

/-- `G.IsCoarseSeparator S T ℓ X` asserts that every `S`–`T` path in `G` contains a vertex within
extended graph distance `ℓ` of some vertex in `X`. -/
def IsCoarseSeparator (G : SimpleGraph V) (S T : Set V) (ℓ : ℕ) (X : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, p.IsPath → ∃ x ∈ X, ∃ w ∈ p.support, G.edist x w ≤ ℓ

lemma isCoarseSeparator_def (G : SimpleGraph V) (S T : Set V) (ℓ : ℕ) (X : Set V) :
    G.IsCoarseSeparator S T ℓ X =
      (∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, p.IsPath →
        ∃ x ∈ X, ∃ w ∈ p.support, G.edist x w ≤ ℓ) := rfl

@[simp, grind =] lemma isCoarseSeparator_iff {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X : Set V} :
    G.IsCoarseSeparator S T ℓ X ↔
      ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, p.IsPath →
        ∃ x ∈ X, ∃ w ∈ p.support, G.edist x w ≤ ℓ := Iff.rfl

/-- Closed-ball characterization of `SimpleGraph.IsCoarseSeparator`: every `S`–`T` path intersects
`G.metricBall x ℓ` for some `x ∈ X`. -/
theorem isCoarseSeparator_iff_metricBall {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X : Set V} :
    G.IsCoarseSeparator S T ℓ X ↔
      ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, p.IsPath →
        ∃ x ∈ X, ∃ w ∈ p.support, w ∈ G.metricBall x ℓ := by
  simp only [isCoarseSeparator_iff, mem_metricBall_iff]

/-- `G.IsCoarseSeparator S T ℓ X` holds if and only if the `ℓ`-balls around `X` meet every `S`–`T`
walk (not merely every path). -/
theorem isCoarseSeparator_iff_forall_walk {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X : Set V} :
    G.IsCoarseSeparator S T ℓ X ↔
      ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, ∃ x ∈ X, ∃ w ∈ p.support, G.edist x w ≤ ℓ := by
  refine ⟨fun h u hu v hv p ↦ ?_, fun h u hu v hv p _ ↦ h u hu v hv p⟩
  classical
  obtain ⟨x, hx, w, hw, hdist⟩ := h u hu v hv p.toPath p.toPath.isPath
  exact ⟨x, hx, w, p.support_toPath_subset_support hw, hdist⟩

/-- At radius `ℓ = 0`, `G.IsCoarseSeparator S T 0 X` reduces to classical vertex separation of all
`S`–`T` paths. -/
theorem isCoarseSeparator_zero_iff {G : SimpleGraph V} {S T : Set V} {X : Set V} :
    G.IsCoarseSeparator S T 0 X ↔
      ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, p.IsPath → ∃ w ∈ p.support, w ∈ X := by
  rw [isCoarseSeparator_iff]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall₂_congr fun p _ ↦
    ⟨fun ⟨x, hx, w, hw, hle⟩ ↦ ⟨w, hw, edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle) ▸ hx⟩,
      fun ⟨w, hw, hwX⟩ ↦ ⟨w, hwX, w, hw, by simp⟩⟩

/-- At radius `ℓ = 0`, `G.IsCoarseSeparator S T 0 X` is equivalent to `X` meeting every `S`–`T`
walk. -/
theorem isCoarseSeparator_zero_iff_forall_walk {G : SimpleGraph V} {S T : Set V} {X : Set V} :
    G.IsCoarseSeparator S T 0 X ↔
      ∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ X := by
  rw [isCoarseSeparator_iff_forall_walk]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun p ↦
    ⟨fun ⟨x, hx, w, hw, hle⟩ ↦ ⟨w, hw, edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle) ▸ hx⟩,
      fun ⟨w, hw, hwX⟩ ↦ ⟨w, hwX, w, hw, by simp⟩⟩

/-- `G.HasCoarseSeparatorCardLe S T m ℓ` asserts the existence of a vertex set `X ⊆ V` of extended
cardinality at most `m` whose closed `ℓ`-balls separate `S` from `T`. -/
def HasCoarseSeparatorCardLe (G : SimpleGraph V) (S T : Set V) (m ℓ : ℕ) : Prop :=
  ∃ X : Set V, X.encard ≤ m ∧ G.IsCoarseSeparator S T ℓ X

lemma hasCoarseSeparatorCardLe_def (G : SimpleGraph V) (S T : Set V) (m ℓ : ℕ) :
    G.HasCoarseSeparatorCardLe S T m ℓ =
      ∃ X : Set V, X.encard ≤ m ∧ G.IsCoarseSeparator S T ℓ X := rfl

@[simp, grind =] lemma hasCoarseSeparatorCardLe_iff {G : SimpleGraph V} {S T : Set V} {m ℓ : ℕ} :
    G.HasCoarseSeparatorCardLe S T m ℓ ↔
      ∃ X : Set V, X.encard ≤ m ∧ G.IsCoarseSeparator S T ℓ X := Iff.rfl

/-- `G.HasCoarseSeparatorCardLe S T m ℓ` is equivalent to the existence of a `Finset V` of
cardinality at most `m` forming an `ℓ`-coarse separator. -/
theorem hasCoarseSeparatorCardLe_iff_exists_finset {G : SimpleGraph V} {S T : Set V} {m ℓ : ℕ} :
    G.HasCoarseSeparatorCardLe S T m ℓ ↔
      ∃ X : Finset V, X.card ≤ m ∧ G.IsCoarseSeparator S T ℓ (X : Set V) := by
  rw [hasCoarseSeparatorCardLe_iff]
  refine ⟨fun ⟨X, hcard, hsep⟩ ↦ ?_, fun ⟨X, hcard, hsep⟩ ↦ ⟨X, ?_, hsep⟩⟩
  · obtain ⟨hfin, n₀, hn₀, hle⟩ := Set.encard_le_coe_iff.mp hcard
    refine ⟨hfin.toFinset, ?_, by rwa [hfin.coe_toFinset]⟩
    have hcoe : ((hfin.toFinset.card : ℕ) : ℕ∞) = n₀ := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, hn₀]
    exact (Nat.cast_inj.mp hcoe).trans_le hle
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hcard

/-- Object-wise `(k, d, m, ℓ)` coarse Menger disjunction on `(G, S, T)`: either `G` contains `k`
`S`–`T` paths pairwise at distance at least `d`, or `S` and `T` are separated by at most `m`
closed balls of radius `ℓ`. -/
def HasCoarseMengerProp (G : SimpleGraph V) (S T : Set V) (k d m ℓ : ℕ) : Prop :=
  G.HasDistSeparatedPaths S T k d ∨ G.HasCoarseSeparatorCardLe S T m ℓ

lemma hasCoarseMengerProp_def (G : SimpleGraph V) (S T : Set V) (k d m ℓ : ℕ) :
    G.HasCoarseMengerProp S T k d m ℓ =
      (G.HasDistSeparatedPaths S T k d ∨ G.HasCoarseSeparatorCardLe S T m ℓ) := rfl

@[simp, grind =] lemma hasCoarseMengerProp_iff {G : SimpleGraph V} {S T : Set V} {k d m ℓ : ℕ} :
    G.HasCoarseMengerProp S T k d m ℓ ↔
      G.HasDistSeparatedPaths S T k d ∨ G.HasCoarseSeparatorCardLe S T m ℓ := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasDistSeparatedPaths` in the endpoint sets `S` and `T`. -/
theorem HasDistSeparatedPaths.mono_sets {G : SimpleGraph V} {S₁ S₂ T₁ T₂ : Set V} {k d : ℕ}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) (h : G.HasDistSeparatedPaths S₁ T₁ k d) :
    G.HasDistSeparatedPaths S₂ T₂ k d :=
  let ⟨a, b, P, ha, hb, hp, hpair⟩ := h
  ⟨a, b, P, fun i ↦ hS (ha i), fun i ↦ hT (hb i), hp, hpair⟩

/-- Antitonicity of `SimpleGraph.HasDistSeparatedPaths` in the path count `k`. -/
theorem HasDistSeparatedPaths.anti_count {G : SimpleGraph V} {S T : Set V} {k₁ k₂ d : ℕ}
    (hk : k₁ ≤ k₂) (h : G.HasDistSeparatedPaths S T k₂ d) :
    G.HasDistSeparatedPaths S T k₁ d :=
  let ⟨a, b, P, ha, hb, hp, hpair⟩ := h
  ⟨fun i ↦ a (Fin.castLE hk i), fun i ↦ b (Fin.castLE hk i), fun i ↦ P (Fin.castLE hk i),
    fun _ ↦ ha _, fun _ ↦ hb _, fun _ ↦ hp _,
    fun _ _ hij ↦ hpair fun hcast ↦ hij ((Fin.castLE_injective hk) hcast)⟩

/-- Antitonicity of `SimpleGraph.HasDistSeparatedPaths` in the pairwise distance threshold `d`. -/
theorem HasDistSeparatedPaths.anti_dist {G : SimpleGraph V} {S T : Set V} {k d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : G.HasDistSeparatedPaths S T k d₂) :
    G.HasDistSeparatedPaths S T k d₁ :=
  let ⟨a, b, P, ha, hb, hp, hpair⟩ := h
  ⟨a, b, P, ha, hb, hp, fun _ _ hij ↦ (Nat.cast_le.mpr hd).trans (hpair hij)⟩

/-- Antitonicity of `SimpleGraph.IsCoarseSeparator` in the endpoint sets `S` and `T`. -/
theorem IsCoarseSeparator.anti_sets {G : SimpleGraph V} {S₁ S₂ T₁ T₂ : Set V} {ℓ : ℕ} {X : Set V}
    (hS : S₂ ⊆ S₁) (hT : T₂ ⊆ T₁) (h : G.IsCoarseSeparator S₁ T₁ ℓ X) :
    G.IsCoarseSeparator S₂ T₂ ℓ X :=
  fun u hu v hv p hp ↦ h u (hS hu) v (hT hv) p hp

/-- Monotonicity of `SimpleGraph.IsCoarseSeparator` in the ball radius `ℓ`. -/
theorem IsCoarseSeparator.mono_radius {G : SimpleGraph V} {S T : Set V} {ℓ₁ ℓ₂ : ℕ} {X : Set V}
    (hℓ : ℓ₁ ≤ ℓ₂) (h : G.IsCoarseSeparator S T ℓ₁ X) :
    G.IsCoarseSeparator S T ℓ₂ X := fun u hu v hv p hp ↦
  let ⟨x, hx, w, hw, hdist⟩ := h u hu v hv p hp
  ⟨x, hx, w, hw, hdist.trans (Nat.cast_le.mpr hℓ)⟩

/-- Monotonicity of `SimpleGraph.IsCoarseSeparator` in the center set `X`. -/
theorem IsCoarseSeparator.mono_set {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X₁ X₂ : Set V}
    (hX : X₁ ⊆ X₂) (h : G.IsCoarseSeparator S T ℓ X₁) :
    G.IsCoarseSeparator S T ℓ X₂ := fun u hu v hv p hp ↦
  let ⟨x, hx, w, hw, hdist⟩ := h u hu v hv p hp
  ⟨x, hX hx, w, hw, hdist⟩

/-- Monotonicity of `SimpleGraph.HasCoarseSeparatorCardLe` in both center-count bound `m` and
ball radius `ℓ`. -/
theorem HasCoarseSeparatorCardLe.mono {G : SimpleGraph V} {S T : Set V} {m₁ m₂ ℓ₁ ℓ₂ : ℕ}
    (hm : m₁ ≤ m₂) (hℓ : ℓ₁ ≤ ℓ₂) (h : G.HasCoarseSeparatorCardLe S T m₁ ℓ₁) :
    G.HasCoarseSeparatorCardLe S T m₂ ℓ₂ :=
  let ⟨X, hcard, hsep⟩ := h
  ⟨X, hcard.trans (Nat.cast_le.mpr hm), hsep.mono_radius hℓ⟩

/-- Joint variance of `SimpleGraph.HasCoarseMengerProp`: antitone in `(k, d)` and monotone in
`(m, ℓ)`. -/
theorem HasCoarseMengerProp.mono {G : SimpleGraph V} {S T : Set V}
    {k₁ k₂ d₁ d₂ m₁ m₂ ℓ₁ ℓ₂ : ℕ} (hk : k₁ ≤ k₂) (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂) (hℓ : ℓ₁ ≤ ℓ₂)
    (h : G.HasCoarseMengerProp S T k₂ d₂ m₁ ℓ₁) :
    G.HasCoarseMengerProp S T k₁ d₁ m₂ ℓ₂ :=
  h.elim (fun hp ↦ Or.inl ((hp.anti_count hk).anti_dist hd)) (fun hs ↦ Or.inr (hs.mono hm hℓ))

/-- Reversing walks swaps `S` and `T` in `SimpleGraph.HasDistSeparatedPaths`. -/
theorem HasDistSeparatedPaths.symm {G : SimpleGraph V} {S T : Set V} {k d : ℕ}
    (h : G.HasDistSeparatedPaths S T k d) : G.HasDistSeparatedPaths T S k d := by
  obtain ⟨a, b, P, ha, hb, hp, hpair⟩ := h
  refine ⟨b, a, fun i ↦ (P i).reverse, hb, ha, fun i ↦ (hp i).reverse, fun i j hij ↦ ?_⟩
  dsimp only
  have hsup : ∀ r : Fin k, {v : V | v ∈ (P r).reverse.support} = {v : V | v ∈ (P r).support} :=
    fun r ↦ by ext v; simp
  rw [hsup i, hsup j]; exact hpair hij

/-- Symmetry of `SimpleGraph.HasDistSeparatedPaths` under swapping `S` and `T`. -/
theorem hasDistSeparatedPaths_comm {G : SimpleGraph V} {S T : Set V} {k d : ℕ} :
    G.HasDistSeparatedPaths S T k d ↔ G.HasDistSeparatedPaths T S k d :=
  ⟨HasDistSeparatedPaths.symm, HasDistSeparatedPaths.symm⟩

/-- Reversing walks swaps `S` and `T` in `SimpleGraph.IsCoarseSeparator`. -/
theorem IsCoarseSeparator.symm {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X : Set V}
    (h : G.IsCoarseSeparator S T ℓ X) : G.IsCoarseSeparator T S ℓ X := fun u hu v hv p hp ↦ by
  obtain ⟨x, hx, w, hw, hdist⟩ := h v hv u hu p.reverse hp.reverse
  exact ⟨x, hx, w, by simpa using hw, hdist⟩

/-- Symmetry of `SimpleGraph.IsCoarseSeparator` under swapping `S` and `T`. -/
theorem isCoarseSeparator_comm {G : SimpleGraph V} {S T : Set V} {ℓ : ℕ} {X : Set V} :
    G.IsCoarseSeparator S T ℓ X ↔ G.IsCoarseSeparator T S ℓ X :=
  ⟨IsCoarseSeparator.symm, IsCoarseSeparator.symm⟩

/-- Symmetry of `SimpleGraph.HasCoarseSeparatorCardLe` under swapping `S` and `T`. -/
theorem hasCoarseSeparatorCardLe_comm {G : SimpleGraph V} {S T : Set V} {m ℓ : ℕ} :
    G.HasCoarseSeparatorCardLe S T m ℓ ↔ G.HasCoarseSeparatorCardLe T S m ℓ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isCoarseSeparator_comm

/-- Symmetry of `SimpleGraph.HasCoarseMengerProp` under swapping `S` and `T`. -/
theorem hasCoarseMengerProp_comm {G : SimpleGraph V} {S T : Set V} {k d m ℓ : ℕ} :
    G.HasCoarseMengerProp S T k d m ℓ ↔ G.HasCoarseMengerProp T S k d m ℓ :=
  or_congr hasDistSeparatedPaths_comm hasCoarseSeparatorCardLe_comm

private lemma hasDistSeparatedPaths_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {k d : ℕ} (h : G.HasDistSeparatedPaths S T k d) :
    H.HasDistSeparatedPaths (e '' S) (e '' T) k d := by
  obtain ⟨a, b, P, ha, hb, hpair⟩ := hasDistSeparatedPaths_iff_exists_walks.mp h
  refine hasDistSeparatedPaths_iff_exists_walks.mpr
    ⟨fun i ↦ e (a i), fun i ↦ e (b i), fun i ↦ (P i).map e.toHom,
      fun i ↦ ⟨a i, ha i, rfl⟩, fun i ↦ ⟨b i, hb i, rfl⟩, fun i j hij ↦ ?_⟩
  dsimp only; rw [le_edistSets_iff]; rintro _ hx _ hy
  rw [Set.mem_ofPred_eq, Walk.support_map, List.mem_map] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
  change (d : ℕ∞) ≤ H.edist (e x) (e y); rw [e.edist_eq]
  exact le_edistSets_iff.mp (hpair hij) x hx y hy

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasDistSeparatedPaths`. -/
theorem Iso.hasDistSeparatedPaths_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {k d : ℕ} :
    H.HasDistSeparatedPaths (e '' S) (e '' T) k d ↔ G.HasDistSeparatedPaths S T k d := by
  refine ⟨fun h ↦ ?_, hasDistSeparatedPaths_map_iso e⟩
  have h' := hasDistSeparatedPaths_map_iso e.symm h
  have hS : e.symm '' (e '' S) = S := Set.image_image e.symm e S ▸ by simp
  have hT : e.symm '' (e '' T) = T := Set.image_image e.symm e T ▸ by simp
  rwa [hS, hT] at h'

private lemma isCoarseSeparator_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {ℓ : ℕ} {X : Set V} (h : G.IsCoarseSeparator S T ℓ X) :
    H.IsCoarseSeparator (e '' S) (e '' T) ℓ (e '' X) := by
  rw [isCoarseSeparator_iff_forall_walk] at h ⊢
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ p
  let q : G.Walk u v := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
  obtain ⟨x, hx, w, hw, hdist⟩ := h u hu v hv q
  have hw' : w ∈ (p.map e.symm.toHom).support := by simpa [q] using hw
  rw [Walk.support_map, List.mem_map] at hw'
  obtain ⟨w₀, hw₀, rfl⟩ := hw'
  refine ⟨e x, ⟨x, hx, rfl⟩, w₀, hw₀, ?_⟩
  have heq : H.edist (e x) w₀ = G.edist x (e.symm w₀) := by simpa using e.edist_eq x (e.symm w₀)
  exact heq ▸ hdist

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCoarseSeparator`. -/
theorem Iso.isCoarseSeparator_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {ℓ : ℕ} {X : Set V} :
    H.IsCoarseSeparator (e '' S) (e '' T) ℓ (e '' X) ↔ G.IsCoarseSeparator S T ℓ X := by
  refine ⟨fun h ↦ ?_, isCoarseSeparator_map_iso e⟩
  have h' := isCoarseSeparator_map_iso e.symm h
  have hS : e.symm '' (e '' S) = S := Set.image_image e.symm e S ▸ by simp
  have hT : e.symm '' (e '' T) = T := Set.image_image e.symm e T ▸ by simp
  have hX : e.symm '' (e '' X) = X := Set.image_image e.symm e X ▸ by simp
  rwa [hS, hT, hX] at h'

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCoarseSeparatorCardLe`. -/
theorem Iso.hasCoarseSeparatorCardLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {m ℓ : ℕ} :
    H.HasCoarseSeparatorCardLe (e '' S) (e '' T) m ℓ ↔
      G.HasCoarseSeparatorCardLe S T m ℓ := by
  refine ⟨fun ⟨Y, hYcard, hYsep⟩ ↦ ⟨e.symm '' Y, (Set.encard_image_le e.symm Y).trans hYcard, ?_⟩,
    fun ⟨X, hXcard, hXsep⟩ ↦ ⟨e '' X, (Set.encard_image_le e X).trans hXcard,
      e.isCoarseSeparator_iff.mpr hXsep⟩⟩
  have h' := isCoarseSeparator_map_iso e.symm hYsep
  have hS : e.symm '' (e '' S) = S := Set.image_image e.symm e S ▸ by simp
  have hT : e.symm '' (e '' T) = T := Set.image_image e.symm e T ▸ by simp
  rwa [hS, hT] at h'

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCoarseMengerProp`. -/
theorem Iso.hasCoarseMengerProp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S T : Set V} {k d m ℓ : ℕ} :
    H.HasCoarseMengerProp (e '' S) (e '' T) k d m ℓ ↔
      G.HasCoarseMengerProp S T k d m ℓ :=
  or_congr e.hasDistSeparatedPaths_iff e.hasCoarseSeparatorCardLe_iff

/-- **Pigeonhole soundness (coarse weak duality)**: if `G` admits `k` paths from `S` to `T` at
pairwise distance `d > 2 * ℓ`, then no set of `m < k` balls of radius `ℓ` can separate `S` from
`T`. -/
theorem not_hasCoarseSeparatorCardLe_of_hasDistSeparatedPaths {G : SimpleGraph V} {S T : Set V}
    {k d m ℓ : ℕ} (hP : G.HasDistSeparatedPaths S T k d) (hd : 2 * ℓ < d) (hmk : m < k) :
    ¬ G.HasCoarseSeparatorCardLe S T m ℓ := by
  intro hsep
  obtain ⟨a, b, P, ha, hb, hp, hpair⟩ := hP
  obtain ⟨X, hXcard, hXsep⟩ := hasCoarseSeparatorCardLe_iff_exists_finset.mp hsep
  have hex : ∀ i : Fin k, ∃ x : X, ∃ w ∈ (P i).support, G.edist x.val w ≤ ℓ := fun i ↦ by
    obtain ⟨x, hx, w, hw, hdist⟩ := hXsep (a i) (ha i) (b i) (hb i) (P i) (hp i)
    exact ⟨⟨x, hx⟩, w, hw, hdist⟩
  choose x w hw_mem hw_dist using hex
  have hlt : Fintype.card X < Fintype.card (Fin k) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hXcard.trans_lt hmk
  obtain ⟨i, j, hij, hxeq⟩ := Fintype.exists_ne_map_eq_of_card_lt x hlt
  have hfx : (x i).val = (x j).val := congrArg Subtype.val hxeq
  have htri : G.edist (w i) (w j) ≤ ((2 * ℓ : ℕ) : ℕ∞) := calc
    G.edist (w i) (w j) ≤ G.edist (w i) (x i).val + G.edist (x i).val (w j) := G.edist_triangle
    _ = G.edist (x i).val (w i) + G.edist (x j).val (w j) := by rw [edist_comm (u := w i), hfx]
    _ ≤ (ℓ : ℕ∞) + (ℓ : ℕ∞) := add_le_add (hw_dist i) (hw_dist j)
    _ = ((2 * ℓ : ℕ) : ℕ∞) := by rw [← Nat.cast_add, Nat.two_mul]
  have hdle := le_edistSets_iff.mp (hpair hij) (w i) (hw_mem i) (w j) (hw_mem j)
  exact hd.not_ge (Nat.cast_le.mp (hdle.trans htri))

end CoreDefsAndAPI

/-! ### 2. Distance-Power Metric Comparison and Reduction from `d = 3` -/

section DistancePowerReduction
variable {V : Type*}

private lemma natCast_add_one_le_of_lt {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) < x) :
    ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe m => exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp h))

private lemma le_natCast_of_lt_add_one {x : ℕ∞} {n : ℕ} (h : x < ((n + 1 : ℕ) : ℕ∞)) :
    x ≤ (n : ℕ∞) := by
  cases x with
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe m => exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h))

private lemma walk_edist_endpoints_add_le_length {G : SimpleGraph V} {z : V} :
    ∀ {u v : V} (p : G.Walk u v), z ∈ p.support → G.edist u z + G.edist z v ≤ p.length
  | u, _, Walk.nil, hz => by
    have hzu : z = u := by simpa using hz
    subst hzu; simp
  | u, v, @Walk.cons _ _ _ w _ hadj q, hz => by
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · calc G.edist z z + G.edist z v = G.edist z v := by simp
        _ ≤ ((Walk.cons hadj q).length : ℕ∞) := Walk.edist_le (Walk.cons hadj q)
    · calc G.edist u z + G.edist z v
          ≤ (G.edist u w + G.edist w z) + G.edist z v := add_le_add G.edist_triangle le_rfl
        _ = G.edist u w + (G.edist w z + G.edist z v) := add_assoc _ _ _
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr hadj])
            (walk_edist_endpoints_add_le_length q hz')
        _ = ((Walk.cons hadj q).length : ℕ∞) := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma walk_exists_mid_edist_le {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      ∃ w : V, G.edist u w ≤ k ∧ G.edist w v ≤ (p.length - k : ℕ)
  | u, _, Walk.nil, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; exact ⟨u, by simp, by simp⟩
  | u, _, @Walk.cons _ _ _ x _ hadj q, 0, _ => ⟨u, by simp, Walk.edist_le (Walk.cons hadj q)⟩
  | u, _, @Walk.cons _ _ _ x _ hadj q, k' + 1, hk => by
    rw [Walk.length_cons] at hk
    obtain ⟨w, hxw, hwv⟩ := walk_exists_mid_edist_le q k' (Nat.le_of_succ_le_succ hk)
    refine ⟨w, ?_, by simpa [Walk.length_cons] using hwv⟩
    calc G.edist u w ≤ G.edist u x + G.edist x w := G.edist_triangle
      _ ≤ 1 + (k' : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr hadj]) hxw
      _ = ((k' + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Every walk of length at most `ℓ` in the distance power `G.graphPower d` expands to a walk of
length at most `d * ℓ` in `G`: `(G.graphPower d).edist u v ≤ ℓ` implies `G.edist u v ≤ d * ℓ`. -/
theorem edist_le_mul_of_edist_graphPower_le {G : SimpleGraph V} {d ℓ : ℕ} {u v : V}
    (h : (G.graphPower d).edist u v ≤ ℓ) : G.edist u v ≤ (d * ℓ : ℕ) := by
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr h)
  have hwalk : ∀ {x y : V} (q : (G.graphPower d).Walk x y), G.edist x y ≤ (d * q.length : ℕ) := by
    intro x y q; induction q with
    | nil => simp
    | @cons a b c hadj r ih =>
      calc G.edist a c ≤ G.edist a b + G.edist b c := G.edist_triangle
        _ ≤ (d : ℕ∞) + ((d * r.length : ℕ) : ℕ∞) := add_le_add (graphPower_adj.mp hadj).2 ih
        _ = ((d * (Walk.cons hadj r).length : ℕ) : ℕ∞) := by
          rw [Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add, add_comm]
  exact (hwalk p).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left d hp))

/-- Every walk of length at most `m * d` in `G` contracts to a walk of length at most `m` in
`G.graphPower d`: `G.edist u v ≤ m * d` implies `(G.graphPower d).edist u v ≤ m`. -/
theorem edist_graphPower_le_of_edist_le_mul {G : SimpleGraph V} {d m : ℕ} :
    ∀ {u v : V}, G.edist u v ≤ (m * d : ℕ) → (G.graphPower d).edist u v ≤ m := by
  induction m with
  | zero =>
    intro u v h
    have h0 : G.edist u v ≤ 0 := by simpa using h
    have huv : u = v := edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp h0)
    subst huv; simp
  | succ m' ih =>
    intro u v h
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr h)
    by_cases hle : p.length ≤ m' * d
    · exact (ih (p.edist_le.trans (Nat.cast_le.mpr hle))).trans
        (Nat.cast_le.mpr (Nat.le_succ m'))
    · push Not at hle
      obtain ⟨w, huw, hwv⟩ := walk_exists_mid_edist_le p (m' * d) (Nat.le_of_lt hle)
      have hwv_d : G.edist w v ≤ d := by
        have hlen : p.length ≤ d + m' * d := by rw [add_comm, ← Nat.succ_mul]; exact hp
        exact hwv.trans (Nat.cast_le.mpr (Nat.sub_le_of_le_add hlen))
      calc (G.graphPower d).edist u v
          ≤ (G.graphPower d).edist u w + (G.graphPower d).edist w v :=
            (G.graphPower d).edist_triangle
        _ ≤ (m' : ℕ∞) + 1 := add_le_add (ih huw) (edist_graphPower_le_one_iff.mpr hwv_d)
        _ = ((m' + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]

private lemma exists_walk_lift_of_graphPower {G : SimpleGraph V} {d : ℕ} :
    ∀ {u v : V} (q : (G.graphPower d).Walk u v),
      ∃ p : G.Walk u v, ∀ z ∈ p.support, ∃ w ∈ q.support, G.edist w z ≤ (d / 2 : ℕ)
  | u, _, Walk.nil => ⟨Walk.nil, fun z hz ↦ ⟨u, by simp, by
      have hzu : z = u := by simpa using hz
      subst hzu; simp⟩⟩
  | a, _, @Walk.cons _ _ _ b _ hadj r => by
    obtain ⟨w_ab, hw_len⟩ :=
      mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr (graphPower_adj.mp hadj).2)
    obtain ⟨p_bc, hp_bc⟩ := exists_walk_lift_of_graphPower r
    refine ⟨w_ab.append p_bc, fun z hz ↦ ?_⟩
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with hz_ab | hz_tail
    · have hsum := walk_edist_endpoints_add_le_length w_ab hz_ab
      by_cases haz : G.edist a z ≤ (d / 2 : ℕ)
      · exact ⟨a, by simp, haz⟩
      · refine ⟨b, by simp, ?_⟩
        push Not at haz
        have haz' := natCast_add_one_le_of_lt haz
        by_contra hbz; push Not at hbz
        have hbz' : ((d / 2 + 1 : ℕ) : ℕ∞) ≤ G.edist z b := by
          rw [edist_comm]; exact natCast_add_one_le_of_lt hbz
        have hlow : ((d / 2 + 1 + (d / 2 + 1) : ℕ) : ℕ∞) ≤ (w_ab.length : ℕ∞) := calc
          ((d / 2 + 1 + (d / 2 + 1) : ℕ) : ℕ∞)
              = ((d / 2 + 1 : ℕ) : ℕ∞) + ((d / 2 + 1 : ℕ) : ℕ∞) := Nat.cast_add _ _
          _ ≤ G.edist a z + G.edist z b := add_le_add haz' hbz'
          _ ≤ (w_ab.length : ℕ∞) := hsum
        have hnat : d / 2 + 1 + (d / 2 + 1) ≤ w_ab.length := Nat.cast_le.mp hlow
        omega
    · obtain ⟨w, hw, hwz⟩ := hp_bc z (List.mem_of_mem_tail hz_tail)
      exact ⟨w, List.mem_cons_of_mem a hw, hwz⟩

/-- **Distance-power path lifting (`d = 3` to `d + 1`)**: `k` paths between `S` and `T` at pairwise
distance at least `3` in `G.graphPower d` lift to `k` paths between `S` and `T` at pairwise
distance at least `d + 1` in `G`. -/
theorem HasDistSeparatedPaths.of_graphPower_three {G : SimpleGraph V} {S T : Set V} {k d : ℕ}
    (h : (G.graphPower d).HasDistSeparatedPaths S T k 3) :
    G.HasDistSeparatedPaths S T k (d + 1) := by
  obtain ⟨a, b, Q, ha, hb, _, hpair⟩ := h
  choose P hP using fun i ↦ exists_walk_lift_of_graphPower (Q i)
  refine hasDistSeparatedPaths_iff_exists_walks.mpr ⟨a, b, P, ha, hb, fun i j hij ↦ ?_⟩
  dsimp only; rw [le_edistSets_iff]; intro z₁ hz₁ z₂ hz₂
  obtain ⟨w₁, hw₁, hwz₁⟩ := hP i z₁ hz₁
  obtain ⟨w₂, hw₂, hwz₂⟩ := hP j z₂ hz₂
  have hH3 := le_edistSets_iff.mp (hpair hij) w₁ hw₁ w₂ hw₂
  have hG2d : ((2 * d + 1 : ℕ) : ℕ∞) ≤ G.edist w₁ w₂ := by
    by_contra hlt; push Not at hlt
    have hH2 := edist_graphPower_le_of_edist_le_mul (le_natCast_of_lt_add_one hlt)
    exact (by norm_num : ¬ (3 : ℕ∞) ≤ 2) (hH3.trans hH2)
  have htri : G.edist w₁ w₂ ≤ ((2 * (d / 2) : ℕ) : ℕ∞) + G.edist z₁ z₂ := calc
    G.edist w₁ w₂ ≤ G.edist w₁ z₁ + G.edist z₁ w₂ := G.edist_triangle
    _ ≤ G.edist w₁ z₁ + (G.edist z₁ z₂ + G.edist z₂ w₂) := add_le_add le_rfl G.edist_triangle
    _ = (G.edist w₁ z₁ + G.edist w₂ z₂) + G.edist z₁ z₂ := by
        rw [edist_comm (u := z₂) (v := w₂), add_comm (G.edist z₁ z₂), add_assoc]
    _ ≤ ((d / 2 : ℕ) : ℕ∞) + ((d / 2 : ℕ) : ℕ∞) + G.edist z₁ z₂ :=
        add_le_add (add_le_add hwz₁ hwz₂) le_rfl
    _ = ((2 * (d / 2) : ℕ) : ℕ∞) + G.edist z₁ z₂ := by rw [← Nat.cast_add, Nat.two_mul]
  by_contra hlt_d; push Not at hlt_d
  have hsum : ((2 * (d / 2) : ℕ) : ℕ∞) + G.edist z₁ z₂ ≤ ((2 * (d / 2) + d : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]; exact add_le_add le_rfl (le_natCast_of_lt_add_one hlt_d)
  have hbad : 2 * d + 1 ≤ 2 * (d / 2) + d := Nat.cast_le.mp (hG2d.trans (htri.trans hsum))
  omega

/-- Corollary of `HasDistSeparatedPaths.of_graphPower_three`: `k` paths at pairwise distance `≥ 3`
in `G.graphPower d` yield `k` paths at pairwise distance `≥ d` in `G`. -/
theorem HasDistSeparatedPaths.of_graphPower {G : SimpleGraph V} {S T : Set V} {k d : ℕ}
    (h : (G.graphPower d).HasDistSeparatedPaths S T k 3) :
    G.HasDistSeparatedPaths S T k d :=
  h.of_graphPower_three.anti_dist (Nat.le_succ d)

/-- **Distance-power separator transfer**: for `1 ≤ d`, an `ℓ`-coarse separator `X` in
`G.graphPower d` is a `(d * ℓ)`-coarse separator in `G`. -/
theorem IsCoarseSeparator.of_graphPower {G : SimpleGraph V} {S T : Set V} {d ℓ : ℕ} {X : Set V}
    (hd : 1 ≤ d) (h : (G.graphPower d).IsCoarseSeparator S T ℓ X) :
    G.IsCoarseSeparator S T (d * ℓ) X := by
  have hle : G ≤ G.graphPower d := by simpa [graphPower_one] using graphPower_mono (le_refl G) hd
  rw [isCoarseSeparator_iff_forall_walk] at h ⊢
  intro u hu v hv p
  obtain ⟨x, hx, w, hw, hdist⟩ := h u hu v hv (p.mapLe hle)
  exact ⟨x, hx, w, by simpa using hw, edist_le_mul_of_edist_graphPower_le hdist⟩

/-- For `1 ≤ d`, a size-`≤ m`, radius-`ℓ` coarse separator in `G.graphPower d` yields a size-`≤ m`,
radius-`(d * ℓ)` coarse separator in `G`. -/
theorem HasCoarseSeparatorCardLe.of_graphPower {G : SimpleGraph V} {S T : Set V} {d m ℓ : ℕ}
    (hd : 1 ≤ d) (h : (G.graphPower d).HasCoarseSeparatorCardLe S T m ℓ) :
    G.HasCoarseSeparatorCardLe S T m (d * ℓ) :=
  let ⟨X, hcard, hsep⟩ := h; ⟨X, hcard, hsep.of_graphPower hd⟩

/-- **Object-wise distance-power reduction**: for `1 ≤ d`, the `(k, 3, m, ℓ)` coarse Menger
property on `G.graphPower d` implies the `(k, d, m, d * ℓ)` coarse Menger property on `G`. -/
theorem HasCoarseMengerProp.of_graphPower {G : SimpleGraph V} {S T : Set V} {k d m ℓ : ℕ}
    (hd : 1 ≤ d) (h : (G.graphPower d).HasCoarseMengerProp S T k 3 m ℓ) :
    G.HasCoarseMengerProp S T k d m (d * ℓ) :=
  h.elim (fun hp ↦ Or.inl hp.of_graphPower) (fun hs ↦ Or.inr (hs.of_graphPower hd))

end DistancePowerReduction

/-! ### 3. Canonical Coarse Menger Conjectures and Conditional Hierarchy -/

section Conjectures
universe u

/-- **Universe-polymorphic Coarse Menger Conjecture at `(k, d)`** (standard Lean axioms `Prop`
  predicate
following `PaperLib/CONJECTURES.md`; proved for `k ≤ 2` and disproved for `k, d ≥ 3` by
Nguyen–Scott–Seymour): there exists `ℓ > 0` such that every `SimpleGraph` on `Type u` satisfies
`G.HasCoarseMengerProp S T k d (k - 1) ℓ` for all vertex sets `S, T`. -/
def CoarseMengerConjectureAtUniv (k d : ℕ) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V),
    G.HasCoarseMengerProp S T k d (k - 1) ℓ

lemma coarseMengerConjectureAtUniv_def (k d : ℕ) :
    CoarseMengerConjectureAtUniv.{u} k d =
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d (k - 1) ℓ := rfl

@[grind =] lemma coarseMengerConjectureAtUniv_iff {k d : ℕ} :
    CoarseMengerConjectureAtUniv.{u} k d ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d (k - 1) ℓ := Iff.rfl

/-- Canonical `Type`-level Coarse Menger Conjecture at `(k, d)`. -/
abbrev CoarseMengerConjectureAt (k d : ℕ) : Prop := CoarseMengerConjectureAtUniv.{0} k d

lemma coarseMengerConjectureAt_def (k d : ℕ) :
    CoarseMengerConjectureAt k d =
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d (k - 1) ℓ := rfl

lemma coarseMengerConjectureAt_iff {k d : ℕ} :
    CoarseMengerConjectureAt k d ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d (k - 1) ℓ := Iff.rfl

/-- **Universe-polymorphic global Coarse Menger Conjecture** across all `1 ≤ k` and `1 ≤ d`. -/
def CoarseMengerConjectureUniv : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → CoarseMengerConjectureAtUniv.{u} k d

lemma coarseMengerConjectureUniv_def :
    CoarseMengerConjectureUniv.{u} =
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → CoarseMengerConjectureAtUniv.{u} k d := rfl

@[grind =] lemma coarseMengerConjectureUniv_iff :
    CoarseMengerConjectureUniv.{u} ↔
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → CoarseMengerConjectureAtUniv.{u} k d := Iff.rfl

/-- Canonical `Type`-level global Coarse Menger Conjecture across all `1 ≤ k` and `1 ≤ d`. -/
abbrev CoarseMengerConjecture : Prop := CoarseMengerConjectureUniv.{0}

lemma coarseMengerConjecture_def :
    CoarseMengerConjecture = ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → CoarseMengerConjectureAt k d := rfl

lemma coarseMengerConjecture_iff :
    CoarseMengerConjecture ↔ ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → CoarseMengerConjectureAt k d := Iff.rfl

/-- Antitonicity of `SimpleGraph.CoarseMengerConjectureAtUniv` in the distance parameter `d`. -/
theorem CoarseMengerConjectureAtUniv.anti_dist {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : CoarseMengerConjectureAtUniv.{u} k d₂) :
    CoarseMengerConjectureAtUniv.{u} k d₁ :=
  let ⟨ℓ, hℓ, hG⟩ := h
  ⟨ℓ, hℓ, fun V G S T ↦ (hG V G S T).mono (le_refl k) hd (le_refl _) (le_refl ℓ)⟩

/-- **Distance-power reduction at the conjecture level**: if `CoarseMengerConjectureAtUniv k 3`
holds, then `CoarseMengerConjectureAtUniv k d` holds for every `d ≥ 1` (with radius `d * ℓ`). -/
theorem CoarseMengerConjectureAtUniv.of_three {k d : ℕ} (hd : 1 ≤ d)
    (h : CoarseMengerConjectureAtUniv.{u} k 3) :
    CoarseMengerConjectureAtUniv.{u} k d :=
  let ⟨ℓ, hℓ, hG⟩ := h
  ⟨d * ℓ, Nat.mul_pos hd hℓ, fun V G S T ↦ (hG V (G.graphPower d) S T).of_graphPower hd⟩

/-- For any fixed `k`, `CoarseMengerConjectureAtUniv k 3` is equivalent to
`CoarseMengerConjectureAtUniv k d` holding for all `d ≥ 1`. -/
theorem coarseMengerConjectureAtUniv_three_iff_forall_ge_one {k : ℕ} :
    CoarseMengerConjectureAtUniv.{u} k 3 ↔
      ∀ d : ℕ, 1 ≤ d → CoarseMengerConjectureAtUniv.{u} k d :=
  ⟨fun h _ hd ↦ h.of_three hd, fun h ↦ h 3 (by decide)⟩

/-- For any fixed `k`, `CoarseMengerConjectureAtUniv k 3` is equivalent to
`CoarseMengerConjectureAtUniv k d` holding for all `d ≥ 3`. -/
theorem coarseMengerConjectureAtUniv_three_iff_forall_ge_three {k : ℕ} :
    CoarseMengerConjectureAtUniv.{u} k 3 ↔
      ∀ d : ℕ, 3 ≤ d → CoarseMengerConjectureAtUniv.{u} k d :=
  ⟨fun h _ hd ↦ h.of_three (by omega), fun h ↦ h 3 (le_refl 3)⟩

/-- The global `CoarseMengerConjectureUniv` is equivalent to its `d = 3` slice across all
`k ≥ 1`. -/
theorem coarseMengerConjectureUniv_iff_at_three :
    CoarseMengerConjectureUniv.{u} ↔ ∀ k : ℕ, 1 ≤ k → CoarseMengerConjectureAtUniv.{u} k 3 :=
  ⟨fun h k hk ↦ h k 3 hk (by decide), fun h k _ hk hd ↦ (h k hk).of_three hd⟩

/-- `ULift` universe transfer from `CoarseMengerConjectureAtUniv.{u}` down to `Type`-level
`CoarseMengerConjectureAt`. -/
theorem CoarseMengerConjectureAtUniv.coarseMengerConjectureAt {k d : ℕ}
    (h : CoarseMengerConjectureAtUniv.{u} k d) : CoarseMengerConjectureAt k d := by
  obtain ⟨ℓ, hℓ, hG⟩ := h
  refine ⟨ℓ, hℓ, fun V G S T ↦ ?_⟩
  let e : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
  have hup := hG (ULift.{u} V) (G.comap Equiv.ulift.{u}) (e.symm '' S) (e.symm '' T)
  have hS : e '' (e.symm '' S) = S := Set.image_image e e.symm S ▸ by simp
  have hT : e '' (e.symm '' T) = T := Set.image_image e e.symm T ▸ by simp
  exact hS ▸ hT ▸ e.hasCoarseMengerProp_iff.mpr hup

/-- **Bounded-degree induced Menger property at maximum degree `Δ`** (Gartland–Korhonen–Lokshtanov;
Albrechtsen–Huynh–Jacobs–Knappe–Wollan): there exists `C > 0` such that in every graph of maximum
degree at most `Δ`, for all `k ≥ 1` and `S, T ⊆ V`, either `k` `S`–`T` paths lie at pairwise
distance at least `2` or `k * C` vertices hit every `S`–`T` path. -/
def BoundedDegreeInducedMengerAtUniv (Δ : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (V : Type u) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
    1 ≤ k → (∀ v : V, (G.neighborSet v).encard ≤ Δ) → G.HasCoarseMengerProp S T k 2 (k * C) 0

lemma boundedDegreeInducedMengerAtUniv_def (Δ : ℕ) :
    BoundedDegreeInducedMengerAtUniv.{u} Δ =
      ∃ C : ℕ, 0 < C ∧ ∀ (V : Type u) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
        1 ≤ k → (∀ v : V, (G.neighborSet v).encard ≤ Δ) →
          G.HasCoarseMengerProp S T k 2 (k * C) 0 := rfl

@[grind =] lemma boundedDegreeInducedMengerAtUniv_iff {Δ : ℕ} :
    BoundedDegreeInducedMengerAtUniv.{u} Δ ↔
      ∃ C : ℕ, 0 < C ∧ ∀ (V : Type u) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
        1 ≤ k → (∀ v : V, (G.neighborSet v).encard ≤ Δ) →
          G.HasCoarseMengerProp S T k 2 (k * C) 0 := Iff.rfl

/-- Canonical `Type`-level bounded-degree induced Menger property at maximum degree `Δ`. -/
abbrev BoundedDegreeInducedMengerAt (Δ : ℕ) : Prop := BoundedDegreeInducedMengerAtUniv.{0} Δ

lemma boundedDegreeInducedMengerAt_def (Δ : ℕ) :
    BoundedDegreeInducedMengerAt Δ =
      ∃ C : ℕ, 0 < C ∧ ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
        1 ≤ k → (∀ v : V, (G.neighborSet v).encard ≤ Δ) →
          G.HasCoarseMengerProp S T k 2 (k * C) 0 := rfl

lemma boundedDegreeInducedMengerAt_iff {Δ : ℕ} :
    BoundedDegreeInducedMengerAt Δ ↔
      ∃ C : ℕ, 0 < C ∧ ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
        1 ≤ k → (∀ v : V, (G.neighborSet v).encard ≤ Δ) →
          G.HasCoarseMengerProp S T k 2 (k * C) 0 := Iff.rfl

/-- Global universe-polymorphic bounded-degree induced Menger property across all `Δ ≥ 1`. -/
def BoundedDegreeInducedMengerUniv : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → BoundedDegreeInducedMengerAtUniv.{u} Δ

lemma boundedDegreeInducedMengerUniv_def :
    BoundedDegreeInducedMengerUniv.{u} =
      ∀ Δ : ℕ, 1 ≤ Δ → BoundedDegreeInducedMengerAtUniv.{u} Δ := rfl

@[grind =] lemma boundedDegreeInducedMengerUniv_iff :
    BoundedDegreeInducedMengerUniv.{u} ↔
      ∀ Δ : ℕ, 1 ≤ Δ → BoundedDegreeInducedMengerAtUniv.{u} Δ := Iff.rfl

/-- Canonical `Type`-level bounded-degree induced Menger property across all `Δ ≥ 1`. -/
abbrev BoundedDegreeInducedMenger : Prop := BoundedDegreeInducedMengerUniv.{0}

lemma boundedDegreeInducedMenger_def :
    BoundedDegreeInducedMenger = ∀ Δ : ℕ, 1 ≤ Δ → BoundedDegreeInducedMengerAt Δ := rfl

lemma boundedDegreeInducedMenger_iff :
    BoundedDegreeInducedMenger ↔ ∀ Δ : ℕ, 1 ≤ Δ → BoundedDegreeInducedMengerAt Δ := Iff.rfl

/-- **Relaxed-count (linear-ball) Coarse Menger Conjecture at `(k, d)`**: there exist `ℓ, n : ℕ`
such that every graph `G` on `Type u` satisfies `G.HasCoarseMengerProp S T k d n ℓ` for all
`S, T ⊆ V`. -/
def LinearBallCoarseMengerConjectureAtUniv (k d : ℕ) : Prop :=
  ∃ ℓ n : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V), G.HasCoarseMengerProp S T k d n ℓ

lemma linearBallCoarseMengerConjectureAtUniv_def (k d : ℕ) :
    LinearBallCoarseMengerConjectureAtUniv.{u} k d =
      ∃ ℓ n : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d n ℓ := rfl

@[grind =] lemma linearBallCoarseMengerConjectureAtUniv_iff {k d : ℕ} :
    LinearBallCoarseMengerConjectureAtUniv.{u} k d ↔
      ∃ ℓ n : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d n ℓ := Iff.rfl

/-- Canonical `Type`-level relaxed-count Coarse Menger Conjecture at `(k, d)`. -/
abbrev LinearBallCoarseMengerConjectureAt (k d : ℕ) : Prop :=
  LinearBallCoarseMengerConjectureAtUniv.{0} k d

lemma linearBallCoarseMengerConjectureAt_def (k d : ℕ) :
    LinearBallCoarseMengerConjectureAt k d =
      ∃ ℓ n : ℕ, ∀ (V : Type) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d n ℓ := rfl

lemma linearBallCoarseMengerConjectureAt_iff {k d : ℕ} :
    LinearBallCoarseMengerConjectureAt k d ↔
      ∃ ℓ n : ℕ, ∀ (V : Type) (G : SimpleGraph V) (S T : Set V),
        G.HasCoarseMengerProp S T k d n ℓ := Iff.rfl

/-- Global universe-polymorphic relaxed-count Coarse Menger Conjecture across all `1 ≤ k` and
`1 ≤ d`. -/
def LinearBallCoarseMengerConjectureUniv : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → LinearBallCoarseMengerConjectureAtUniv.{u} k d

lemma linearBallCoarseMengerConjectureUniv_def :
    LinearBallCoarseMengerConjectureUniv.{u} =
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → LinearBallCoarseMengerConjectureAtUniv.{u} k d := rfl

@[grind =] lemma linearBallCoarseMengerConjectureUniv_iff :
    LinearBallCoarseMengerConjectureUniv.{u} ↔
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → LinearBallCoarseMengerConjectureAtUniv.{u} k d := Iff.rfl

/-- Canonical `Type`-level global relaxed-count Coarse Menger Conjecture. -/
abbrev LinearBallCoarseMengerConjecture : Prop := LinearBallCoarseMengerConjectureUniv.{0}

lemma linearBallCoarseMengerConjecture_def :
    LinearBallCoarseMengerConjecture =
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → LinearBallCoarseMengerConjectureAt k d := rfl

lemma linearBallCoarseMengerConjecture_iff :
    LinearBallCoarseMengerConjecture ↔
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → LinearBallCoarseMengerConjectureAt k d := Iff.rfl

/-- Standard Lean axioms conditional implication: `CoarseMengerConjectureAtUniv k d` implies
`LinearBallCoarseMengerConjectureAtUniv k d` (taking `n = k - 1`). -/
theorem CoarseMengerConjectureAtUniv.linearBall {k d : ℕ}
    (h : CoarseMengerConjectureAtUniv.{u} k d) :
    LinearBallCoarseMengerConjectureAtUniv.{u} k d :=
  let ⟨ℓ, _, hG⟩ := h; ⟨ℓ, k - 1, hG⟩

/-- Global conditional implication from `CoarseMengerConjectureUniv` to
`LinearBallCoarseMengerConjectureUniv`. -/
theorem CoarseMengerConjectureUniv.linearBall (h : CoarseMengerConjectureUniv.{u}) :
    LinearBallCoarseMengerConjectureUniv.{u} :=
  fun k d hk hd ↦ (h k d hk hd).linearBall

/-- Distance-power reduction for `LinearBallCoarseMengerConjectureAtUniv`: the `d = 3` case implies
all `d ≥ 1`. -/
theorem LinearBallCoarseMengerConjectureAtUniv.of_three {k d : ℕ} (hd : 1 ≤ d)
    (h : LinearBallCoarseMengerConjectureAtUniv.{u} k 3) :
    LinearBallCoarseMengerConjectureAtUniv.{u} k d :=
  let ⟨ℓ, n, hG⟩ := h
  ⟨d * ℓ, n, fun V G S T ↦ (hG V (G.graphPower d) S T).of_graphPower hd⟩

/-- For fixed `k`, `LinearBallCoarseMengerConjectureAtUniv k 3` is equivalent to
`LinearBallCoarseMengerConjectureAtUniv k d` holding for all `d ≥ 1`. -/
theorem linearBallCoarseMengerConjectureAtUniv_three_iff_forall_ge_one {k : ℕ} :
    LinearBallCoarseMengerConjectureAtUniv.{u} k 3 ↔
      ∀ d : ℕ, 1 ≤ d → LinearBallCoarseMengerConjectureAtUniv.{u} k d :=
  ⟨fun h _ hd ↦ h.of_three hd, fun h ↦ h 3 (by decide)⟩

/-- `G.HasDistSeparatedPathsAvoidingBall S T m d x r` asserts that `G` contains `m` paths between
`S` and `T`, pairwise at distance at least `d`, such that each path also has distance at least `r`
from the vertex `x`. -/
def HasDistSeparatedPathsAvoidingBall {V : Type*} (G : SimpleGraph V) (S T : Set V) (m d : ℕ)
    (x : V) (r : ℕ) : Prop :=
  ∃ (a b : Fin m → V) (P : ∀ i : Fin m, G.Walk (a i) (b i)),
    (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
    (Pairwise fun i j ↦
      (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support}) ∧
    ∀ i, (r : ℕ∞) ≤ G.edistToSet x {v | v ∈ (P i).support}

lemma hasDistSeparatedPathsAvoidingBall_def {V : Type*} (G : SimpleGraph V) (S T : Set V)
    (m d : ℕ) (x : V) (r : ℕ) :
    G.HasDistSeparatedPathsAvoidingBall S T m d x r =
      ∃ (a b : Fin m → V) (P : ∀ i : Fin m, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦
          (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support}) ∧
        ∀ i, (r : ℕ∞) ≤ G.edistToSet x {v | v ∈ (P i).support} := rfl

@[simp, grind =] lemma hasDistSeparatedPathsAvoidingBall_iff {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {m d : ℕ} {x : V} {r : ℕ} :
    G.HasDistSeparatedPathsAvoidingBall S T m d x r ↔
      ∃ (a b : Fin m → V) (P : ∀ i : Fin m, G.Walk (a i) (b i)),
        (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦
          (d : ℕ∞) ≤ G.edistSets {v | v ∈ (P i).support} {v | v ∈ (P j).support}) ∧
        ∀ i, (r : ℕ∞) ≤ G.edistToSet x {v | v ∈ (P i).support} := Iff.rfl

/-- Forgetting the ball-avoidance condition recovers `SimpleGraph.HasDistSeparatedPaths`. -/
theorem HasDistSeparatedPathsAvoidingBall.hasDistSeparatedPaths {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {m d : ℕ} {x : V} {r : ℕ}
    (h : G.HasDistSeparatedPathsAvoidingBall S T m d x r) :
    G.HasDistSeparatedPaths S T m d :=
  let ⟨a, b, P, ha, hb, hp, hpair, _⟩ := h; ⟨a, b, P, ha, hb, hp, hpair⟩

/-- **Georgakopoulos's Coarse Menger Conjecture at `(k, d)`** (open standard Lean axioms `Prop`
  predicate):
there exists `ℓ > 0` such that on every nonempty graph `G` on `Type u` and all `S, T ⊆ V`, either
`G` contains `k` `S`–`T` paths pairwise at distance at least `d`, or there exists `x : V` such that
`G` has no `k - 1` `S`–`T` paths pairwise at distance `≥ ℓ` and each at distance `≥ ℓ` from `x`. -/
def GeorgakopoulosCoarseMengerConjectureAtUniv (k d : ℕ) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) [Nonempty V] (G : SimpleGraph V) (S T : Set V),
    G.HasDistSeparatedPaths S T k d ∨
      ∃ x : V, ¬ G.HasDistSeparatedPathsAvoidingBall S T (k - 1) ℓ x ℓ

lemma georgakopoulosCoarseMengerConjectureAtUniv_def (k d : ℕ) :
    GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d =
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) [Nonempty V] (G : SimpleGraph V) (S T : Set V),
        G.HasDistSeparatedPaths S T k d ∨
          ∃ x : V, ¬ G.HasDistSeparatedPathsAvoidingBall S T (k - 1) ℓ x ℓ := rfl

@[grind =] lemma georgakopoulosCoarseMengerConjectureAtUniv_iff {k d : ℕ} :
    GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type u) [Nonempty V] (G : SimpleGraph V) (S T : Set V),
        G.HasDistSeparatedPaths S T k d ∨
          ∃ x : V, ¬ G.HasDistSeparatedPathsAvoidingBall S T (k - 1) ℓ x ℓ := Iff.rfl

/-- Canonical `Type`-level Georgakopoulos Coarse Menger Conjecture at `(k, d)`. -/
abbrev GeorgakopoulosCoarseMengerConjectureAt (k d : ℕ) : Prop :=
  GeorgakopoulosCoarseMengerConjectureAtUniv.{0} k d

lemma georgakopoulosCoarseMengerConjectureAt_def (k d : ℕ) :
    GeorgakopoulosCoarseMengerConjectureAt k d =
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type) [Nonempty V] (G : SimpleGraph V) (S T : Set V),
        G.HasDistSeparatedPaths S T k d ∨
          ∃ x : V, ¬ G.HasDistSeparatedPathsAvoidingBall S T (k - 1) ℓ x ℓ := rfl

lemma georgakopoulosCoarseMengerConjectureAt_iff {k d : ℕ} :
    GeorgakopoulosCoarseMengerConjectureAt k d ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ (V : Type) [Nonempty V] (G : SimpleGraph V) (S T : Set V),
        G.HasDistSeparatedPaths S T k d ∨
          ∃ x : V, ¬ G.HasDistSeparatedPathsAvoidingBall S T (k - 1) ℓ x ℓ := Iff.rfl

/-- Global universe-polymorphic Georgakopoulos Coarse Menger Conjecture across all `2 ≤ k` and
`1 ≤ d`. -/
def GeorgakopoulosCoarseMengerConjectureUniv : Prop :=
  ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d

lemma georgakopoulosCoarseMengerConjectureUniv_def :
    GeorgakopoulosCoarseMengerConjectureUniv.{u} =
      ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d := rfl

@[grind =] lemma georgakopoulosCoarseMengerConjectureUniv_iff :
    GeorgakopoulosCoarseMengerConjectureUniv.{u} ↔
      ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d := Iff.rfl

/-- Canonical `Type`-level global Georgakopoulos Coarse Menger Conjecture. -/
abbrev GeorgakopoulosCoarseMengerConjecture : Prop :=
  GeorgakopoulosCoarseMengerConjectureUniv.{0}

lemma georgakopoulosCoarseMengerConjecture_def :
    GeorgakopoulosCoarseMengerConjecture =
      ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → GeorgakopoulosCoarseMengerConjectureAt k d := rfl

lemma georgakopoulosCoarseMengerConjecture_iff :
    GeorgakopoulosCoarseMengerConjecture ↔
      ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → GeorgakopoulosCoarseMengerConjectureAt k d := Iff.rfl

/-- **Conditional implication (`CoarseMenger → Georgakopoulos` for all `k ≥ 2`) (under standard Lean
  axioms)**: if
`CoarseMengerConjectureAtUniv k d` holds with radius `ℓ₀`, then
`GeorgakopoulosCoarseMengerConjectureAtUniv k d` holds with radius `ℓ = 2 * ℓ₀ + 1`, by deleting
one center `x ∈ X` and applying pigeonhole to the remaining `≤ k - 2` balls of radius `ℓ₀`. -/
theorem CoarseMengerConjectureAtUniv.georgakopoulos {k d : ℕ} (hk : 2 ≤ k)
    (h : CoarseMengerConjectureAtUniv.{u} k d) :
    GeorgakopoulosCoarseMengerConjectureAtUniv.{u} k d := by
  obtain ⟨ℓ₀, _, hG⟩ := h
  refine ⟨2 * ℓ₀ + 1, Nat.succ_pos _, fun V hne G S T ↦ ?_⟩
  rcases hG V G S T with hp | hsep
  · exact Or.inl hp
  · classical
    obtain ⟨X, hXcard, hXsep⟩ := hasCoarseSeparatorCardLe_iff_exists_finset.mp hsep
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨x₀⟩ := hne
      refine Or.inr ⟨x₀, fun ⟨a, b, P, ha, hb, hp, _, _⟩ ↦ ?_⟩
      let i₀ : Fin (k - 1) := ⟨0, by omega⟩
      obtain ⟨y, hy, _, _, _⟩ := hXsep (a i₀) (ha i₀) (b i₀) (hb i₀) (P i₀) (hp i₀)
      exact Finset.notMem_empty y hy
    · refine Or.inr ⟨x, fun ⟨a, b, P, ha, hb, hp, hpair, hdist_x⟩ ↦ ?_⟩
      have hex : ∀ i : Fin (k - 1),
          ∃ y : X.erase x, ∃ w ∈ (P i).support, G.edist y.val w ≤ ℓ₀ := fun i ↦ by
        obtain ⟨y, hy, w, hw, hyw⟩ := hXsep (a i) (ha i) (b i) (hb i) (P i) (hp i)
        have hyx : y ≠ x := by
          rintro rfl
          have hlow := le_edistToSet_iff.mp (hdist_x i) w hw
          have hbad : 2 * ℓ₀ + 1 ≤ ℓ₀ := Nat.cast_le.mp (hlow.trans hyw); omega
        exact ⟨⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩, w, hw, hyw⟩
      choose y w hw_mem hw_dist using hex
      have hlt : Fintype.card (X.erase x) < Fintype.card (Fin (k - 1)) := by
        rw [Fintype.card_coe, Fintype.card_fin, Finset.card_erase_of_mem hx]
        have hpos : 1 ≤ X.card := Finset.one_le_card.mpr ⟨x, hx⟩; omega
      obtain ⟨i, j, hij, hyeq⟩ := Fintype.exists_ne_map_eq_of_card_lt y hlt
      have hfy : (y i).val = (y j).val := congrArg Subtype.val hyeq
      have htri : G.edist (w i) (w j) ≤ ((2 * ℓ₀ : ℕ) : ℕ∞) := calc
        G.edist (w i) (w j) ≤ G.edist (w i) (y i).val + G.edist (y i).val (w j) := G.edist_triangle
        _ = G.edist (y i).val (w i) + G.edist (y j).val (w j) := by rw [edist_comm (u := w i), hfy]
        _ ≤ (ℓ₀ : ℕ∞) + (ℓ₀ : ℕ∞) := add_le_add (hw_dist i) (hw_dist j)
        _ = ((2 * ℓ₀ : ℕ) : ℕ∞) := by rw [← Nat.cast_add, Nat.two_mul]
      have hdle := le_edistSets_iff.mp (hpair hij) (w i) (hw_mem i) (w j) (hw_mem j)
      have hbad : 2 * ℓ₀ + 1 ≤ 2 * ℓ₀ := Nat.cast_le.mp (hdle.trans htri); omega

/-- Global conditional implication from `CoarseMengerConjectureUniv` to
`GeorgakopoulosCoarseMengerConjectureUniv`. -/
theorem CoarseMengerConjectureUniv.georgakopoulos (h : CoarseMengerConjectureUniv.{u}) :
    GeorgakopoulosCoarseMengerConjectureUniv.{u} :=
  fun k d hk hd ↦ (h k d (by omega) hd).georgakopoulos hk

end Conjectures

/-! ### 4. Unconditional Base Cases, Classical Menger Bridge, and Sharpness Witnesses -/

section BaseCasesAndWitnesses
universe u

/-- Zero paths (`k = 0`) exist vacuously in every simple graph `G` for all `S, T, d`. -/
theorem hasDistSeparatedPaths_zero {V : Type*} (G : SimpleGraph V) (S T : Set V) (d : ℕ) :
    G.HasDistSeparatedPaths S T 0 d :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- For `k = 0`, `G.HasCoarseMengerProp S T 0 d m ℓ` holds unconditionally. -/
theorem hasCoarseMengerProp_zero {V : Type*} (G : SimpleGraph V) (S T : Set V) (d m ℓ : ℕ) :
    G.HasCoarseMengerProp S T 0 d m ℓ :=
  Or.inl (G.hasDistSeparatedPaths_zero S T d)

/-- Unconditional validity of `CoarseMengerConjectureAtUniv 0 d` for all `d`. -/
theorem coarseMengerConjectureAtUniv_zero (d : ℕ) : CoarseMengerConjectureAtUniv.{u} 0 d :=
  ⟨1, Nat.zero_lt_one, fun _ G S T ↦ G.hasCoarseMengerProp_zero S T d 0 1⟩

/-- For `k = 1`, `G.HasCoarseMengerProp S T 1 d 0 ℓ` holds unconditionally on every graph `G`:
either an `S`–`T` path exists, or `X = ∅` vacuously separates `S` from `T`. -/
theorem hasCoarseMengerProp_one_count {V : Type*} (G : SimpleGraph V) (S T : Set V) (d ℓ : ℕ) :
    G.HasCoarseMengerProp S T 1 d 0 ℓ := by
  by_cases hex : ∃ u ∈ S, ∃ v ∈ T, Nonempty (G.Walk u v)
  · classical
    obtain ⟨u, hu, v, hv, ⟨p⟩⟩ := hex
    exact Or.inl ⟨fun _ ↦ u, fun _ ↦ v, fun _ ↦ p.toPath, fun _ ↦ hu, fun _ ↦ hv,
      fun _ ↦ p.toPath.isPath, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · exact Or.inr ⟨∅, by simp, fun u hu v hv p _ ↦ False.elim (hex ⟨u, hu, v, hv, ⟨p⟩⟩)⟩

/-- Unconditional validity of `CoarseMengerConjectureAtUniv 1 d` for all `d`. -/
theorem coarseMengerConjectureAtUniv_one (d : ℕ) : CoarseMengerConjectureAtUniv.{u} 1 d :=
  ⟨1, Nat.zero_lt_one, fun _ G S T ↦ G.hasCoarseMengerProp_one_count S T d 1⟩

/-- Unconditional validity of `LinearBallCoarseMengerConjectureAtUniv 1 d` for all `d`. -/
theorem linearBallCoarseMengerConjectureAtUniv_one (d : ℕ) :
    LinearBallCoarseMengerConjectureAtUniv.{u} 1 d :=
  (coarseMengerConjectureAtUniv_one.{u} d).linearBall

/-- Unconditional `Δ = 0` base case of `BoundedDegreeInducedMengerAtUniv`: in any edgeless graph,
either `|S ∩ T| ≥ k` yields `k` trivial paths at pairwise distance `⊤ ≥ 2`, or `X = S ∩ T` hits
every `S`–`T` path with `|X| ≤ k`. -/
theorem boundedDegreeInducedMengerAtUniv_zero : BoundedDegreeInducedMengerAtUniv.{u} 0 := by
  refine ⟨1, Nat.zero_lt_one, fun V G k S T _ hdeg ↦ ?_⟩
  have hbot : ∀ {u v : V}, ¬ G.Adj u v := fun {u v} hadj ↦ by
    have h0 : G.neighborSet u = ∅ := by simpa using hdeg u
    exact Set.notMem_empty v (h0 ▸ hadj)
  by_cases hcard : (S ∩ T).encard ≤ (k * 1 : ℕ)
  · refine Or.inr ⟨S ∩ T, hcard, isCoarseSeparator_zero_iff_forall_walk.mpr fun u hu v hv p ↦ ?_⟩
    cases p with
    | nil => exact ⟨u, by simp, hu, hv⟩
    | cons hadj _ => exact False.elim (hbot hadj)
  · push Not at hcard
    obtain ⟨Y, hYsub, hYcard⟩ := Set.exists_subset_encard_eq (le_of_lt (by simpa using hcard))
    have hYfin : Y.Finite := Set.encard_ne_top_iff.mp (by rw [hYcard]; exact ENat.natCast_ne_top k)
    have hYfincard : Fintype.card hYfin.toFinset = k := by
      rw [Fintype.card_coe]
      have h1 : ((hYfin.toFinset.card : ℕ) : ℕ∞) = k := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hYfin.coe_toFinset, hYcard]
      exact Nat.cast_inj.mp h1
    let e : Fin k ≃ hYfin.toFinset := (Fintype.equivFinOfCardEq hYfincard).symm
    refine Or.inl ⟨fun i ↦ (e i).val, fun i ↦ (e i).val, fun _ ↦ Walk.nil,
      fun i ↦ (hYsub (hYfin.mem_toFinset.mp (e i).property)).1,
      fun i ↦ (hYsub (hYfin.mem_toFinset.mp (e i).property)).2,
      fun _ ↦ Walk.IsPath.nil, fun i j hij ↦ ?_⟩
    dsimp only; rw [le_edistSets_iff]; intro x hx y hy
    have hxi : x = (e i).val := by simpa using hx
    have hyj : y = (e j).val := by simpa using hy
    rw [hxi, hyj]
    have hne : (e i).val ≠ (e j).val := fun hval ↦ hij (e.injective (Subtype.ext hval))
    have htop : G.edist (e i).val (e j).val = ⊤ := by
      have hwalk_eq : ∀ {u v : V} (p : G.Walk u v), u = v := fun p ↦ match p with
        | Walk.nil => rfl
        | Walk.cons hadj _ => False.elim (hbot hadj)
      by_contra hntop
      obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hntop
      exact hne (hwalk_eq p)
    rw [htop]; exact le_top

/-- **Classical Menger theorem as the `d = 1, ℓ = 0` specialization**: on any simple graph `G`
over an arbitrary vertex type `V` and all vertex subsets `S, T ⊆ V`,
`G.HasCoarseMengerProp S T k 1 (k - 1) 0` holds unconditionally (via
`SimpleGraph.exists_disjoint_paths_or_separator_lt`). -/
theorem hasCoarseMengerProp_one_dist_zero {V : Type*} (G : SimpleGraph V)
    (S T : Set V) (k : ℕ) : G.HasCoarseMengerProp S T k 1 (k - 1) 0 := by
  rcases G.exists_disjoint_paths_or_separator_lt S T k with
    ⟨a, b, P, ha, hb, hp, _, hdisj⟩ | ⟨X, hXcard, hXsep⟩
  · exact Or.inl (hasDistSeparatedPaths_one_iff_disjoint.mpr ⟨a, b, P, ha, hb, hp, hdisj⟩)
  · refine Or.inr (hasCoarseSeparatorCardLe_iff_exists_finset.mpr
      ⟨X, Nat.le_pred_of_lt hXcard, isCoarseSeparator_zero_iff_forall_walk.mpr ?_⟩)
    intro u hu v hv p
    exact hXsep hu hv p

/-- For any simple graph `G` over an arbitrary vertex type `V`, all `S, T ⊆ V`, and all `k ℓ : ℕ`,
`G.HasCoarseMengerProp S T k 1 (k - 1) ℓ` holds unconditionally. -/
theorem hasCoarseMengerProp_one_dist {V : Type*} (G : SimpleGraph V)
    (S T : Set V) (k ℓ : ℕ) : G.HasCoarseMengerProp S T k 1 (k - 1) ℓ :=
  (G.hasCoarseMengerProp_one_dist_zero S T k).mono (le_refl k) (le_refl 1)
    (le_refl _) (Nat.zero_le ℓ)

/-- **Unconditional resolution of `CoarseMengerConjectureAtUniv k 1`**: for every `k : ℕ` and
universe `u`, classical Menger's theorem establishes `CoarseMengerConjectureAtUniv.{u} k 1`
(witnessed at `ℓ = 1`) across all simple graphs on `Type u`. -/
theorem coarseMengerConjectureAtUniv_dist_one (k : ℕ) : CoarseMengerConjectureAtUniv.{u} k 1 :=
  ⟨1, Nat.zero_lt_one, fun _ G S T ↦ G.hasCoarseMengerProp_one_dist S T k 1⟩

/-- **Complete bipartite counterexample without degree bound**: for every `C : ℕ`, the complete
bipartite graph `K_{2C+1, 2C+1}` with parts `S = range Sum.inl` and `T = range Sum.inr` neither
contains `2` `S`–`T` paths at pairwise distance `≥ 2` nor admits an `S`–`T` vertex separator of
size `≤ 2 * C`. -/
theorem not_hasCoarseMengerProp_completeBipartiteGraph (C : ℕ) :
    ¬ (completeBipartiteGraph (Fin (2 * C + 1)) (Fin (2 * C + 1))).HasCoarseMengerProp
        (Set.range Sum.inl) (Set.range Sum.inr) 2 2 (2 * C) 0 := by
  let N := 2 * C + 1; let G := completeBipartiteGraph (Fin N) (Fin N)
  rintro (⟨a, b, P, ha, hb, _, hpair⟩ | hsep)
  · obtain ⟨x₀, hx₀⟩ := ha 0; obtain ⟨y₁, hy₁⟩ := hb 1
    have hadj : G.Adj (a 0) (b 1) := by rw [← hx₀, ← hy₁]; simp [G]
    have h2 := le_edistSets_iff.mp (hpair (by decide : (0 : Fin 2) ≠ 1))
      (a 0) (P 0).start_mem_support (b 1) (P 1).end_mem_support
    rw [edist_eq_one_iff_adj.mpr hadj] at h2
    exact (by norm_num : ¬ (2 : ℕ∞) ≤ 1) h2
  · obtain ⟨X, hXcard, hXsep⟩ := hasCoarseSeparatorCardLe_iff_exists_finset.mp hsep
    have hnot_inl : ¬ ∀ x : Fin N, Sum.inl x ∈ X := fun hall ↦ by
      have hle := Finset.card_le_card (s := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
        (t := X) fun z hz ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz; exact hall x
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
    have hnot_inr : ¬ ∀ y : Fin N, Sum.inr y ∈ X := fun hall ↦ by
      have hle := Finset.card_le_card (s := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
        (t := X) fun z hz ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz; exact hall y
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
    push Not at hnot_inl hnot_inr
    obtain ⟨x₀, hx₀⟩ := hnot_inl; obtain ⟨y₀, hy₀⟩ := hnot_inr
    have hadj : G.Adj (Sum.inl x₀) (Sum.inr y₀) := by simp [G]
    obtain ⟨w, hw_sup, hw_X⟩ := isCoarseSeparator_zero_iff_forall_walk.mp hXsep
      (Sum.inl x₀) ⟨x₀, rfl⟩ (Sum.inr y₀) ⟨y₀, rfl⟩ hadj.toWalk
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw_sup
    rcases hw_sup with rfl | rfl
    · exact hx₀ hw_X
    · exact hy₀ hw_X

/-- **Necessity of the maximum-degree hypothesis in bounded-degree induced Menger**: without a
maximum-degree bound, no constant `C > 0` satisfies `G.HasCoarseMengerProp S T k 2 (k * C) 0` for
all finite simple graphs `G` and `k ≥ 1`. -/
theorem not_unbounded_degree_induced_menger :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (S T : Set V),
        1 ≤ k → G.HasCoarseMengerProp S T k 2 (k * C) 0 := fun ⟨C, _, h⟩ ↦
  not_hasCoarseMengerProp_completeBipartiteGraph C
    (h _ _ 2 (Set.range Sum.inl) (Set.range Sum.inr) (by decide))

/-- **Boundary sharpness at `k = 1` for Georgakopoulos's conjecture**:
`GeorgakopoulosCoarseMengerConjectureAtUniv 1 d` is false for every `d : ℕ`, because `S = ∅` blocks
the existence of `1` path while `0` paths vacuously avoid every ball. -/
theorem not_georgakopoulos_at_one (d : ℕ) :
    ¬ GeorgakopoulosCoarseMengerConjectureAtUniv.{u} 1 d := by
  rintro ⟨ℓ, _, h⟩
  rcases h PUnit.{u + 1} ⊥ ∅ Set.univ with ⟨a, _, _, ha, _, _, _⟩ | ⟨_, hnot⟩
  · exact Set.notMem_empty (a 0) (ha 0)
  · exact hnot ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- **Boundary sharpness of `[Nonempty V]` for Georgakopoulos's conjecture**: on `PEmpty`, for
every `k ≥ 1`, `d`, and `ℓ`, neither `k` paths exist nor any center `x : PEmpty` exists. -/
theorem not_georgakopoulos_without_nonempty {k : ℕ} (hk : 1 ≤ k) (d ℓ : ℕ) :
    ¬ ((⊥ : SimpleGraph PEmpty.{u + 1}).HasDistSeparatedPaths ∅ ∅ k d ∨
        ∃ x : PEmpty.{u + 1},
          ¬ (⊥ : SimpleGraph PEmpty.{u + 1}).HasDistSeparatedPathsAvoidingBall
              ∅ ∅ (k - 1) ℓ x ℓ) := by
  rintro (⟨a, _, _, _, _, _, _⟩ | ⟨x, _⟩)
  · exact PEmpty.elim (a ⟨0, hk⟩)
  · exact PEmpty.elim x

/-- Positive `[Nontrivial]` witness on `pathGraph 4`: the disjoint non-trivial paths `0 — 1` and
`3 — 2` witness `(pathGraph 4).HasDistSeparatedPaths {0, 3} {1, 2} 2 1`. -/
theorem hasDistSeparatedPaths_pathGraph_four :
    (pathGraph 4).HasDistSeparatedPaths ({0, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) 2 1 := by
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h32 : (pathGraph 4).Adj 3 2 := by simp [pathGraph_adj]
  let a : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 3
  let b : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
  let P : ∀ i : Fin 2, (pathGraph 4).Walk (a i) (b i)
    | ⟨0, _⟩ => h01.toWalk
    | ⟨1, _⟩ => h32.toWalk
  refine hasDistSeparatedPaths_one_iff_disjoint.mpr ⟨a, b, P,
    fun i ↦ by fin_cases i <;> simp [a], fun i ↦ by fin_cases i <;> simp [b],
    fun i ↦ by fin_cases i <;> exact Adj.isPath_toWalk _, fun i j hij ↦ ?_⟩
  dsimp only; rw [List.disjoint_left]; intro v hvi hvj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h1 : v = 0 ∨ v = 1 := by simpa [P, a, b] using hvi
    have h2 : v = 3 ∨ v = 2 := by simpa [P, a, b] using hvj
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
  · have h1 : v = 3 ∨ v = 2 := by simpa [P, a, b] using hvi
    have h2 : v = 0 ∨ v = 1 := by simpa [P, a, b] using hvj
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
  · exact absurd rfl hij

/-- Negative `[Nontrivial]` witness on `pathGraph 4`: `{0, 3}` and `{1, 2}` do not admit `2` paths
at pairwise distance `≥ 2`, because `1` and `2` are adjacent in `pathGraph 4`. -/
theorem not_hasDistSeparatedPaths_pathGraph_four_two :
    ¬ (pathGraph 4).HasDistSeparatedPaths ({0, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) 2 2 := by
  rintro ⟨a, b, P, _, hb, _, hpair⟩
  have hle1 : (pathGraph 4).edist (b 0) (b 1) ≤ 1 := by
    have hb0 := hb 0; have hb1 := hb 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb0 hb1
    rcases hb0 with hb0 | hb0 <;> rcases hb1 with hb1 | hb1 <;> rw [hb0, hb1]
    · simp
    · exact le_of_eq (edist_eq_one_iff_adj.mpr (by simp [pathGraph_adj]))
    · exact le_of_eq (edist_eq_one_iff_adj.mpr (by simp [pathGraph_adj]))
    · simp
  have hge2 := le_edistSets_iff.mp (hpair (by decide : (0 : Fin 2) ≠ 1))
    (b 0) (P 0).end_mem_support (b 1) (P 1).end_mem_support
  exact (by norm_num : ¬ (2 : ℕ∞) ≤ 1) (hge2.trans hle1)

private lemma walk_val_diff_le_length_pathGraph {n : ℕ} {u v : Fin n}
    (p : (pathGraph n).Walk u v) : (u : ℕ) ≤ (v : ℕ) + p.length ∧ (v : ℕ) ≤ (u : ℕ) + p.length := by
  induction p with
  | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @cons _ _ _ hadj _ _ => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega

/-- Positive `[Nontrivial]` witness at distance `d = 2` on `pathGraph 5`: the paths `0 — 1` and
`4 — 3` between `{0, 4}` and `{1, 3}` lie at pairwise distance at least `2` and each has distance
at least `1` from the midpoint `2`. -/
theorem hasDistSeparatedPaths_pathGraph_five_two :
    (pathGraph 5).HasDistSeparatedPathsAvoidingBall
      ({0, 4} : Set (Fin 5)) ({1, 3} : Set (Fin 5)) 2 2 2 1 := by
  have h01 : (pathGraph 5).Adj 0 1 := by simp [pathGraph_adj]
  have h43 : (pathGraph 5).Adj 4 3 := by simp [pathGraph_adj]
  have hed_ge : ∀ u v : Fin 5, (((u : ℕ) - (v : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 5).edist u v ∧
      (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 5).edist u v := fun u v ↦ by
    by_cases htop : (pathGraph 5).edist u v = ⊤
    · rw [htop]; exact ⟨le_top, le_top⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      have hdiff := walk_val_diff_le_length_pathGraph p
      rw [← hp]; exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩
  let a : Fin 2 → Fin 5 := fun i ↦ if i = 0 then 0 else 4
  let b : Fin 2 → Fin 5 := fun i ↦ if i = 0 then 1 else 3
  let P : ∀ i : Fin 2, (pathGraph 5).Walk (a i) (b i)
    | ⟨0, _⟩ => h01.toWalk
    | ⟨1, _⟩ => h43.toWalk
  refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a], fun i ↦ by fin_cases i <;> simp [b],
    fun i ↦ by fin_cases i <;> exact Adj.isPath_toWalk _, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [le_edistSets_iff]; intro x hx y hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hx' : x = 0 ∨ x = 1 := by simpa [P, a, b] using hx
      have hy' : y = 4 ∨ y = 3 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (2 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 4).2
      · exact (by norm_num : (2 : ℕ∞) ≤ ((3 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 3).2
      · exact (by norm_num : (2 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 4).2
      · exact (by norm_num : (2 : ℕ∞) ≤ ((3 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 3).2
    · have hx' : x = 4 ∨ x = 3 := by simpa [P, a, b] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (2 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 4 0).1
      · exact (by norm_num : (2 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 4 1).1
      · exact (by norm_num : (2 : ℕ∞) ≤ ((3 - 0 : ℕ) : ℕ∞)).trans (hed_ge 3 0).1
      · exact (by norm_num : (2 : ℕ∞) ≤ ((3 - 1 : ℕ) : ℕ∞)).trans (hed_ge 3 1).1
    · exact absurd rfl hij
  · rw [le_edistToSet_iff]; intro y hy
    fin_cases i
    · have hy' : y = 0 ∨ y = 1 := by simpa [P, a, b] using hy
      rcases hy' with rfl | rfl
      · exact (by norm_num : (1 : ℕ∞) ≤ ((2 - 0 : ℕ) : ℕ∞)).trans (hed_ge 2 0).1
      · exact (by norm_num : (1 : ℕ∞) ≤ ((2 - 1 : ℕ) : ℕ∞)).trans (hed_ge 2 1).1
    · have hy' : y = 4 ∨ y = 3 := by simpa [P, a, b] using hy
      rcases hy' with rfl | rfl
      · exact (by norm_num : (1 : ℕ∞) ≤ ((4 - 2 : ℕ) : ℕ∞)).trans (hed_ge 2 4).2
      · exact (by norm_num : (1 : ℕ∞) ≤ ((3 - 2 : ℕ) : ℕ∞)).trans (hed_ge 2 3).2

/-- Positive `[Nontrivial]` witness for `IsCoarseSeparator`: on `pathGraph 4`, the unit ball around
`1` coarsely separates `{0}` from `{3}`. -/
theorem isCoarseSeparator_pathGraph_four :
    (pathGraph 4).IsCoarseSeparator
      ({0} : Set (Fin 4)) ({3} : Set (Fin 4)) 1 ({1} : Set (Fin 4)) := by
  intro u hu _ _ p _
  have hu0 : u = 0 := Set.mem_singleton_iff.mp hu
  subst hu0
  refine ⟨1, Set.mem_singleton 1, 0, p.start_mem_support, ?_⟩
  exact le_of_eq (edist_eq_one_iff_adj.mpr (by simp [pathGraph_adj]))

/-- Negative `[Nontrivial]` witness for `IsCoarseSeparator`: on `pathGraph 4`, `{0}` does not
separate `{0, 3}` from `{1, 2}` at radius `0`, because the path `3 — 2` avoids `{0}`. -/
theorem not_isCoarseSeparator_pathGraph_four_singleton :
    ¬ (pathGraph 4).IsCoarseSeparator
        ({0, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) 0 ({0} : Set (Fin 4)) := by
  intro hsep
  have h32 : (pathGraph 4).Adj 3 2 := by simp [pathGraph_adj]
  obtain ⟨w, hw_sup, hw_mem⟩ :=
    isCoarseSeparator_zero_iff.mp hsep 3 (by simp) 2 (by simp) h32.toWalk h32.isPath_toWalk
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hw_sup
  have hw0 : w = 0 := Set.mem_singleton_iff.mp hw_mem
  subst hw0
  rcases hw_sup with h | h <;> exact absurd h (by decide)

end BaseCasesAndWitnesses

end SimpleGraph
