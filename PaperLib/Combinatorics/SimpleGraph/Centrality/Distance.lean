module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Distance-Based Graph Centrality Indices

This module formalizes classical shortest-path distance centrality indices on finite simple graphs:

* **Unnormalized closeness centrality** (Sabidussi 1966; Freeman 1978):
  `SimpleGraph.unnormalizedClosenessCentrality`, `SimpleGraph.unnormalizedClosenessCentrality_def`,
  `SimpleGraph.unnormalizedClosenessCentrality_eq_inv_sum_dist`,
  `SimpleGraph.unnormalizedClosenessCentrality_bot`,
  `SimpleGraph.unnormalizedClosenessCentrality_top`,
  `SimpleGraph.unnormalizedClosenessCentrality_nonneg`.
* **Harmonic centrality** (Boldi–Vigna 2014):
  `SimpleGraph.harmonicSumCentrality`, `SimpleGraph.harmonicSumCentrality_def`,
  `SimpleGraph.harmonicSumCentrality_eq_sum_inv_dist`, `SimpleGraph.harmonicSumCentrality_bot`,
  `SimpleGraph.harmonicSumCentrality_top`, `SimpleGraph.harmonicSumCentrality_nonneg`.
* **Decay centrality** (Jackson–Wolinsky 1996):
  `SimpleGraph.decayCentrality`, `SimpleGraph.decayCentrality_def`,
  `SimpleGraph.decayCentrality_bot`, `SimpleGraph.decayCentrality_top`,
  `SimpleGraph.decayCentrality_nonneg_of_nonneg`.
* **Eccentricity centrality** (Hage–Harary 1995):
  `SimpleGraph.eccentricityCentrality`, `SimpleGraph.eccentricityCentrality_def`,
  `SimpleGraph.eccentricityCentrality_bot`, `SimpleGraph.eccentricityCentrality_top`,
  `SimpleGraph.eccentricityCentrality_eq_inf'`, `SimpleGraph.eccentricityCentrality_nonneg`.

## References

* G. Sabidussi, *The centrality index of a graph*, Psychometrika 31 (1966), 581–603.
* L. C. Freeman, *Centrality in social networks: Conceptual clarification*, Social Networks 1
  (1978), 215–239.
* P. Hage and F. Harary, *Eccentricity and centrality in networks*, Social Networks 17 (1995),
  57–63.
* M. O. Jackson and A. Wolinsky, *A strategic model of social and economic networks*, J. Econom.
  Theory 71 (1996), 44–74.
* P. Boldi and S. Vigna, *Axioms for centrality*, Internet Math. 10 (2014), 222–262.

This formalization relies only on standard Lean axioms.
* Gabriel Istrate, Cosmin Bonchiş, *Being Central on the Cheap: Stability in Heterogeneous
  Multiagent Centrality Games*, arXiv:2011.13163 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

section DistanceCentralities

/-- **Unnormalized closeness centrality** (Sabidussi 1966; Freeman 1978): reciprocal of the sum
of shortest-path distances from `i` to all vertices reachable from `i` (`0` when `i` is
isolated). -/
noncomputable def unnormalizedClosenessCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  (∑ j : V, @ite ℝ (G.Reachable i j) (Classical.propDecidable _) (G.dist i j : ℝ) 0)⁻¹

/-- Definitional expansion of `SimpleGraph.unnormalizedClosenessCentrality`. -/
theorem unnormalizedClosenessCentrality_def (G : SimpleGraph V) (i : V) :
    G.unnormalizedClosenessCentrality i =
      (∑ j : V, @ite ℝ (G.Reachable i j) (Classical.propDecidable _) (G.dist i j : ℝ) 0)⁻¹ := by
  rfl

/-- Unconditional sum representation of `SimpleGraph.unnormalizedClosenessCentrality`. -/
theorem unnormalizedClosenessCentrality_eq_inv_sum_dist (G : SimpleGraph V) (i : V) :
    G.unnormalizedClosenessCentrality i = (∑ j : V, (G.dist i j : ℝ))⁻¹ := by
  classical
  rw [unnormalizedClosenessCentrality_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Reachable i j
  · simp [h]
  · simp [h, dist_eq_zero_of_not_reachable h]

/-- Unnormalized closeness centrality on the empty graph `⊥` is `0`. -/
@[simp, grind =]
theorem unnormalizedClosenessCentrality_bot (i : V) :
    (⊥ : SimpleGraph V).unnormalizedClosenessCentrality i = 0 := by
  simp [unnormalizedClosenessCentrality_eq_inv_sum_dist]

/-- Unnormalized closeness centrality on the complete graph `⊤` equals `(|V| - 1)⁻¹`. -/
@[simp, grind =]
theorem unnormalizedClosenessCentrality_top (i : V) :
    (⊤ : SimpleGraph V).unnormalizedClosenessCentrality i = ((Fintype.card V - 1 : ℕ) : ℝ)⁻¹ := by
  classical
  rw [unnormalizedClosenessCentrality_eq_inv_sum_dist,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [dist_self, Nat.cast_zero, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i, ((⊤ : SimpleGraph V).dist i j : ℝ)) =
      ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [dist_top_of_ne (Finset.ne_of_mem_erase hj).symm, Nat.cast_one]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Unnormalized closeness centrality is nonnegative on every finite simple graph. -/
theorem unnormalizedClosenessCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.unnormalizedClosenessCentrality i := by
  rw [unnormalizedClosenessCentrality_eq_inv_sum_dist]
  exact inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Graph isomorphisms preserve `SimpleGraph.unnormalizedClosenessCentrality`. -/
theorem Iso.unnormalizedClosenessCentrality_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (i : V) :
    H.unnormalizedClosenessCentrality (e i) = G.unnormalizedClosenessCentrality i := by
  rw [unnormalizedClosenessCentrality_eq_inv_sum_dist,
    unnormalizedClosenessCentrality_eq_inv_sum_dist]
  congr 1
  exact (Fintype.sum_equiv e.toEquiv (fun t ↦ (G.dist i t : ℝ))
    (fun w ↦ (H.dist (e i) w : ℝ)) fun t ↦ congrArg Nat.cast (e.dist_eq i t).symm).symm

/-- **Unnormalized harmonic centrality** (Boldi–Vigna 2014): sum of reciprocals `d_G(i, j)⁻¹`
over all vertices `j ≠ i` reachable from `i`. -/
noncomputable def harmonicSumCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ j : V, @ite ℝ (i ≠ j ∧ G.Reachable i j) (Classical.propDecidable _) (G.dist i j : ℝ)⁻¹ 0

/-- Definitional expansion of `SimpleGraph.harmonicSumCentrality`. -/
theorem harmonicSumCentrality_def (G : SimpleGraph V) (i : V) :
    G.harmonicSumCentrality i =
      ∑ j : V, @ite ℝ (i ≠ j ∧ G.Reachable i j) (Classical.propDecidable _)
        (G.dist i j : ℝ)⁻¹ 0 := by
  rfl

/-- Unconditional sum representation of `SimpleGraph.harmonicSumCentrality`. -/
theorem harmonicSumCentrality_eq_sum_inv_dist (G : SimpleGraph V) (i : V) :
    G.harmonicSumCentrality i = ∑ j : V, (G.dist i j : ℝ)⁻¹ := by
  classical
  rw [harmonicSumCentrality_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i ≠ j ∧ G.Reachable i j
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases not_and_or.mp h with hij | hnr
    · rw [not_ne_iff.mp hij, dist_self, Nat.cast_zero, inv_zero]
    · rw [dist_eq_zero_of_not_reachable hnr, Nat.cast_zero, inv_zero]

/-- Unnormalized harmonic centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem harmonicSumCentrality_bot (i : V) : (⊥ : SimpleGraph V).harmonicSumCentrality i = 0 := by
  simp [harmonicSumCentrality_eq_sum_inv_dist]

/-- Unnormalized harmonic centrality on `⊤` equals `|V| - 1`. -/
@[simp, grind =]
theorem harmonicSumCentrality_top (i : V) :
    (⊤ : SimpleGraph V).harmonicSumCentrality i = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  rw [harmonicSumCentrality_eq_sum_inv_dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [dist_self, Nat.cast_zero, inv_zero, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i, ((⊤ : SimpleGraph V).dist i j : ℝ)⁻¹) =
      ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [dist_top_of_ne (Finset.ne_of_mem_erase hj).symm, Nat.cast_one, inv_one]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Unnormalized harmonic centrality is nonnegative on every finite simple graph. -/
theorem harmonicSumCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.harmonicSumCentrality i := by
  rw [harmonicSumCentrality_eq_sum_inv_dist]
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- **Decay centrality** (Jackson–Wolinsky 1996): `∑_{j : Reachable i j} β ^ d_G(i, j)`. -/
noncomputable def decayCentrality (β : ℝ) (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ j : V, @ite ℝ (G.Reachable i j) (Classical.propDecidable _) (β ^ G.dist i j) 0

/-- Definitional expansion of `SimpleGraph.decayCentrality`. -/
theorem decayCentrality_def (β : ℝ) (G : SimpleGraph V) (i : V) :
    G.decayCentrality β i =
      ∑ j : V, @ite ℝ (G.Reachable i j) (Classical.propDecidable _) (β ^ G.dist i j) 0 := by
  rfl

/-- Decay centrality on `⊥` equals `1` (from the self-term `β ^ 0 = 1`). -/
@[simp, grind =]
theorem decayCentrality_bot (β : ℝ) (i : V) : (⊥ : SimpleGraph V).decayCentrality β i = 1 := by
  classical
  rw [decayCentrality_def]
  simp [reachable_bot]

/-- Decay centrality on `⊤` equals `1 + (|V| - 1) * β`. -/
@[simp, grind =]
theorem decayCentrality_top (β : ℝ) (i : V) :
    (⊤ : SimpleGraph V).decayCentrality β i = 1 + ((Fintype.card V - 1 : ℕ) : ℝ) * β := by
  classical
  rw [decayCentrality_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : @ite ℝ ((⊤ : SimpleGraph V).Reachable i i) (Classical.propDecidable _)
      (β ^ (⊤ : SimpleGraph V).dist i i) 0 = 1 := by simp
  rw [hself]
  congr 1
  have hsum : (∑ x ∈ Finset.univ.erase i,
      @ite ℝ ((⊤ : SimpleGraph V).Reachable i x) (Classical.propDecidable _)
        (β ^ (⊤ : SimpleGraph V).dist i x) 0) =
      ∑ _x ∈ Finset.univ.erase i, β :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [((top_adj i j).mpr hij).reachable, dist_top_of_ne hij]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul]

/-- Decay centrality is nonnegative whenever the decay parameter `β` is nonnegative. -/
theorem decayCentrality_nonneg_of_nonneg {β : ℝ} (G : SimpleGraph V) (i : V) (hβ : 0 ≤ β) :
    0 ≤ G.decayCentrality β i := by
  classical
  rw [decayCentrality_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases h : G.Reachable i j
  · simp [h, pow_nonneg hβ]
  · simp [h]

/-- **Eccentricity centrality** (Hage–Harary 1995): `0` if `i` is isolated, and otherwise
`(|V| - 1) / max_{j ∈ Conn_G(i)} d_G(i, j)`. -/
noncomputable def eccentricityCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  @ite ℝ (G.neighborSet i = ∅) (Classical.propDecidable _) 0
    (((Fintype.card V - 1 : ℕ) : ℝ) /
      (((@Finset.filter V (G.Reachable i) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).sup (G.dist i) : ℕ) : ℝ))

/-- Definitional expansion of `SimpleGraph.eccentricityCentrality`. -/
theorem eccentricityCentrality_def (G : SimpleGraph V) (i : V) :
    G.eccentricityCentrality i =
      @ite ℝ (G.neighborSet i = ∅) (Classical.propDecidable _) 0
        (((Fintype.card V - 1 : ℕ) : ℝ) /
          (((@Finset.filter V (G.Reachable i) (fun _ ↦ Classical.propDecidable _)
            Finset.univ).sup (G.dist i) : ℕ) : ℝ)) := by rfl

/-- Eccentricity centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem eccentricityCentrality_bot (i : V) :
    (⊥ : SimpleGraph V).eccentricityCentrality i = 0 := by
  simp [eccentricityCentrality_def]

/-- On a nontrivial vertex type, eccentricity centrality on `⊤` equals `|V| - 1`. -/
@[simp, grind =]
theorem eccentricityCentrality_top [Nontrivial V] (i : V) :
    (⊤ : SimpleGraph V).eccentricityCentrality i = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  have hne : (⊤ : SimpleGraph V).neighborSet i ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨j, (top_adj i j).mpr hij.symm⟩
  have hsup : (@Finset.filter V ((⊤ : SimpleGraph V).Reachable i)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).sup ((⊤ : SimpleGraph V).dist i) = 1 := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
    · by_cases hik : i = k <;> [subst hik; skip] <;> simp [dist_top_of_ne, *]
    · have hle := Finset.le_sup (f := (⊤ : SimpleGraph V).dist i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((top_adj i j).mpr hij.symm).reachable⟩)
      rwa [dist_top_of_ne hij.symm] at hle
  rw [eccentricityCentrality_def]
  simp only [hne, ↓reduceIte, hsup, Nat.cast_one, div_one]

/-- When `i` is not isolated, `G.eccentricityCentrality i` equals the minimum of
`(|V| - 1) / d_G(i, j)` over all `j ≠ i` in the connected component of `i`. -/
theorem eccentricityCentrality_eq_inf' (G : SimpleGraph V) (i : V)
    (hiso : (G.neighborSet i).Nonempty) :
    let _ := Classical.propDecidable
    ∃ hS : (Finset.univ.filter fun j : V ↦ j ≠ i ∧ G.Reachable i j).Nonempty,
      G.eccentricityCentrality i =
        (Finset.univ.filter fun j : V ↦ j ≠ i ∧ G.Reachable i j).inf' hS
          fun j ↦ ((Fintype.card V - 1 : ℕ) : ℝ) / (G.dist i j : ℝ) := by
  classical
  let _ := Classical.propDecidable
  let S := Finset.univ.filter fun j : V ↦ j ≠ i ∧ G.Reachable i j
  obtain ⟨k, hik⟩ := hiso
  have hS : S.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik.ne', hik.reachable⟩⟩
  refine ⟨hS, ?_⟩
  let R := @Finset.filter V (G.Reachable i) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hsup_eq : R.sup (G.dist i) = S.sup' hS (G.dist i) := by
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup'_le hS _ fun j hj ↦
      Finset.le_sup (f := G.dist i) (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp hj).2.2⟩))
    by_cases hji : j = i
    · subst hji; rw [dist_self]; exact Nat.zero_le _
    · exact Finset.le_sup' (G.dist i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, (Finset.mem_filter.mp hj).2⟩)
  rw [eccentricityCentrality_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Set.ne_empty_iff_nonempty.mpr ⟨k, hik⟩)]
  change ((Fintype.card V - 1 : ℕ) : ℝ) / ((R.sup (G.dist i) : ℕ) : ℝ) =
    S.inf' hS fun j ↦ ((Fintype.card V - 1 : ℕ) : ℝ) / (G.dist i j : ℝ)
  rw [hsup_eq]
  obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hS (G.dist i)
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun j hj ↦ ?_)
    (hj₀_eq ▸ Finset.inf'_le _ hj₀S)
  have hj' := (Finset.mem_filter.mp hj).2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (hj'.2.pos_dist_of_ne hj'.1.symm))
    (Nat.cast_le.mpr (Finset.le_sup' (G.dist i) hj))

/-- Eccentricity centrality is nonnegative on every finite simple graph. -/
theorem eccentricityCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.eccentricityCentrality i := by
  classical
  rw [eccentricityCentrality_def]
  split_ifs
  · exact le_rfl
  · positivity

end DistanceCentralities

end SimpleGraph

end
