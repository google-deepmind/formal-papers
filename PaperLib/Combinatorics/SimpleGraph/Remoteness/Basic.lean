/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Distance Remoteness for Simple Graphs and Digraphs

This module develops vertex average distance and distance remoteness for finite simple graphs
(`SimpleGraph V`) and directed graphs (`Digraph V`), establishing foundational positivity,
isomorphism invariance, complete-graph evaluations, monotonicity and strict-drop theorems upon
adding edges, exact formulas for path graphs `pathGraph n`, directed out-transmissions, and
concrete sharpness witnesses on `pathGraph 4`, `⊤ : SimpleGraph (Fin 4)`, `cycleGraph 4`, and
`directedCycle 3`.

## Main declarations

- **Simple graph vertex average distance and remoteness (`SimpleGraph`)**:
  `avgDist`, `avgDist_def`, `avgDist_bot`, `avgDist_nonneg`,
  `avgDist_eq_zero_of_subsingleton`, `Connected.avgDist_pos`, `Iso.avgDist_eq`, `avgDist_top`,
  `Connected.transmission_anti`, `Connected.avgDist_anti`, `remoteness`, `remoteness_def`,
  `remoteness_bot`, `remoteness_nonneg`, `remoteness_eq_zero_of_subsingleton`,
  `avgDist_le_remoteness`, `exists_avgDist_eq_remoteness`, `Connected.remoteness_pos`,
  `Iso.remoteness_eq`, `remoteness_top`, `remoteness_le_iff`, `le_remoteness_of_le_avgDist`,
  `Connected.maxTransmission_anti`, `Connected.remoteness_anti`,
  `Connected.maxTransmission_lt_of_forall_argmax_lt`,
  `Connected.remoteness_lt_of_forall_argmax_lt`.
- **Path graph evaluations (`SimpleGraph`)**:
  `two_mul_transmission_pathGraph`, `two_mul_maxTransmission_pathGraph`, `remoteness_pathGraph`
  (re-exporting `SimpleGraph.dist_pathGraph` from
  `PaperLib.Combinatorics.SimpleGraph.GraphBurning`).
- **Digraph out-transmissions and distance remoteness (`Digraph`)**:
  `IsStronglyConnected.dist_anti`, `outTransmission`, `outTransmission_def`, `outTransmission_bot`,
  `outTransmission_eq_zero_of_subsingleton`, `IsStronglyConnected.outTransmission_pos`,
  `Iso.outTransmission_eq`, `IsStronglyConnected.outTransmission_anti`, `maxOutTransmission`,
  `maxOutTransmission_def`, `maxOutTransmission_bot`,
  `maxOutTransmission_eq_zero_of_subsingleton`, `outTransmission_le_maxOutTransmission`,
  `exists_outTransmission_eq_maxOutTransmission`, `Iso.maxOutTransmission_eq`,
  `IsStronglyConnected.maxOutTransmission_pos`, `IsStronglyConnected.maxOutTransmission_anti`,
  `vertexAvgDist`, `vertexAvgDist_def`, `vertexAvgDist_bot`, `vertexAvgDist_nonneg`,
  `Iso.vertexAvgDist_eq`, `distRemoteness`, `distRemoteness_def`, `distRemoteness_bot`,
  `distRemoteness_nonneg`, `vertexAvgDist_le_distRemoteness`,
  `exists_vertexAvgDist_eq_distRemoteness`, `IsStronglyConnected.distRemoteness_pos`,
  `Iso.distRemoteness_eq`, `distRemoteness_le_iff`.
- **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.remoteness_pathGraph_four`, `SimpleGraph.remoteness_top_fin_four`,
  `SimpleGraph.remoteness_cycleGraph_four`, `Digraph.distRemoteness_directedCycle_fin_three`.

## References

* Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu, *Remoteness of graphs with given size and
  connectivity constraints*, arXiv:2405.15058 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma remoteness_card_sub_one_nonneg (V : Type*) [Fintype V] [Nonempty V] :
    (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 :=
  sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := V))

private lemma remoteness_card_sub_one_pos (V : Type*) [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))

namespace SimpleGraph

/-! ### 1. Vertex Average Distance and Remoteness -/

section AvgDistAndRemoteness

variable {V : Type*} [Fintype V]

/-- The *vertex average distance* `d̄_G(v)` of a vertex `v` in a finite simple graph `G`, defined
as `G.transmission v / (Fintype.card V - 1)` in `ℝ` (`0` when `Fintype.card V = 1`). -/
noncomputable def avgDist (G : SimpleGraph V) (v : V) : ℝ :=
  (G.transmission v : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `SimpleGraph.avgDist`. -/
theorem avgDist_def (G : SimpleGraph V) (v : V) :
    G.avgDist v = (G.transmission v : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

@[simp] theorem avgDist_bot (v : V) : (⊥ : SimpleGraph V).avgDist v = 0 := by simp [avgDist_def]

/-- Vertex average distance is always nonnegative. -/
theorem avgDist_nonneg (G : SimpleGraph V) (v : V) : 0 ≤ G.avgDist v := by
  have : Nonempty V := ⟨v⟩
  rw [avgDist_def]; exact div_nonneg (Nat.cast_nonneg _) (remoteness_card_sub_one_nonneg V)

/-- On a subsingleton vertex type, every vertex has average distance `0`. -/
theorem avgDist_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.avgDist v = 0 := by
  rw [avgDist_def, G.transmission_eq_zero_of_subsingleton v, Nat.cast_zero, zero_div]

/-- In a connected finite simple graph on a nontrivial vertex type, every vertex has strictly
positive average distance. -/
theorem Connected.avgDist_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < G.avgDist v := by
  rw [avgDist_def]
  exact div_pos (Nat.cast_pos.mpr (hG.transmission_pos v)) (remoteness_card_sub_one_pos V)

/-- Graph isomorphisms preserve vertex average distance. -/
theorem Iso.avgDist_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.avgDist (e v) = G.avgDist v := by
  rw [avgDist_def, avgDist_def, e.transmission_eq v, Fintype.card_congr e.toEquiv]

/-- In `⊤` on a nontrivial finite vertex type, every vertex has average distance `1`. -/
theorem avgDist_top [Nontrivial V] (v : V) : (⊤ : SimpleGraph V).avgDist v = 1 := by
  rw [avgDist_def, transmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact div_self (remoteness_card_sub_one_pos V).ne'

/-- Adding edges to a connected finite simple graph does not increase vertex transmissions. -/
theorem Connected.transmission_anti {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected)
    (v : V) : G'.transmission v ≤ G.transmission v := by
  rw [transmission_def, transmission_def]
  exact Finset.sum_le_sum fun w _ ↦ (hG v w).dist_anti hle

/-- Adding edges to a connected finite simple graph does not increase vertex average distances. -/
theorem Connected.avgDist_anti {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected) (v : V) :
    G'.avgDist v ≤ G.avgDist v := by
  have : Nonempty V := ⟨v⟩
  rw [avgDist_def, avgDist_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hG.transmission_anti hle v)) (remoteness_card_sub_one_nonneg V)

/-- The *distance remoteness* `ρ(G)` of a finite simple graph `G`, defined as
`G.maxTransmission / (Fintype.card V - 1)` in `ℝ` (`0` when `Fintype.card V ≤ 1`). -/
noncomputable def remoteness (G : SimpleGraph V) : ℝ :=
  (G.maxTransmission : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `SimpleGraph.remoteness`. -/
theorem remoteness_def (G : SimpleGraph V) :
    G.remoteness = (G.maxTransmission : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

@[simp] theorem remoteness_bot : (⊥ : SimpleGraph V).remoteness = 0 := by simp [remoteness_def]

/-- Distance remoteness is always nonnegative. -/
theorem remoteness_nonneg (G : SimpleGraph V) : 0 ≤ G.remoteness := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [remoteness_def, G.maxTransmission_eq_zero_of_subsingleton, Nat.cast_zero, zero_div]
  · rw [remoteness_def]
    exact div_nonneg (Nat.cast_nonneg _) (remoteness_card_sub_one_nonneg V)

/-- On a subsingleton vertex type, distance remoteness is `0`. -/
theorem remoteness_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.remoteness = 0 := by
  rw [remoteness_def, G.maxTransmission_eq_zero_of_subsingleton, Nat.cast_zero, zero_div]

/-- Every vertex average distance is at most the remoteness of `G`. -/
theorem avgDist_le_remoteness (G : SimpleGraph V) (v : V) : G.avgDist v ≤ G.remoteness := by
  have : Nonempty V := ⟨v⟩
  rw [avgDist_def, remoteness_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (G.transmission_le_maxTransmission v)) (remoteness_card_sub_one_nonneg V)

/-- On a nonempty finite vertex type, some vertex attains `G.remoteness`. -/
theorem exists_avgDist_eq_remoteness [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, G.avgDist v = G.remoteness := by
  obtain ⟨v, hv⟩ := G.exists_transmission_eq_maxTransmission
  exact ⟨v, by rw [avgDist_def, remoteness_def, hv]⟩

/-- A connected finite simple graph on a nontrivial vertex type has strictly positive remoteness. -/
theorem Connected.remoteness_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < G.remoteness := by
  rw [remoteness_def]
  exact div_pos (Nat.cast_pos.mpr hG.maxTransmission_pos) (remoteness_card_sub_one_pos V)

/-- Isomorphic finite simple graphs have equal remoteness. -/
theorem Iso.remoteness_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.remoteness = H.remoteness := by
  rw [remoteness_def, remoteness_def, e.maxTransmission_eq, Fintype.card_congr e.toEquiv]

/-- On a nontrivial finite vertex type, the complete graph `⊤` has remoteness `1`. -/
theorem remoteness_top [Nontrivial V] : (⊤ : SimpleGraph V).remoteness = 1 := by
  rw [remoteness_def, maxTransmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact div_self (remoteness_card_sub_one_pos V).ne'

/-- Upper-bound characterization of `SimpleGraph.remoteness` on a nontrivial finite vertex type. -/
theorem remoteness_le_iff [Nontrivial V] {G : SimpleGraph V} {r : ℝ} :
    G.remoteness ≤ r ↔ ∀ v : V, G.avgDist v ≤ r :=
  ⟨fun h v ↦ (G.avgDist_le_remoteness v).trans h, fun h ↦ by
    obtain ⟨v, hv⟩ := G.exists_avgDist_eq_remoteness
    exact hv ▸ h v⟩

/-- Any lower bound on `G.avgDist v` gives a lower bound on `G.remoteness`. -/
theorem le_remoteness_of_le_avgDist {G : SimpleGraph V} {v : V} {r : ℝ} (h : r ≤ G.avgDist v) :
    r ≤ G.remoteness :=
  h.trans (G.avgDist_le_remoteness v)

/-- Adding edges to a connected finite simple graph does not increase maximum transmission. -/
theorem Connected.maxTransmission_anti {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected) :
    G'.maxTransmission ≤ G.maxTransmission := by
  rw [maxTransmission_def]
  exact Finset.sup_le fun v _ ↦
    (hG.transmission_anti hle v).trans (G.transmission_le_maxTransmission v)

/-- Adding edges to a connected finite simple graph does not increase distance remoteness. -/
theorem Connected.remoteness_anti {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected) :
    G'.remoteness ≤ G.remoteness := by
  have : Nonempty V := hG.nonempty
  rw [remoteness_def, remoteness_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hG.maxTransmission_anti hle)) (remoteness_card_sub_one_nonneg V)

/-- Strict decrease of maximum transmission upon adding edges when every maximizer drops. -/
theorem Connected.maxTransmission_lt_of_forall_argmax_lt {G G' : SimpleGraph V} (hle : G ≤ G')
    (hG : G.Connected)
    (hdrop : ∀ v : V, G.transmission v = G.maxTransmission →
      G'.transmission v < G.maxTransmission) :
    G'.maxTransmission < G.maxTransmission := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := G'.exists_transmission_eq_maxTransmission
  rw [← hu]
  rcases eq_or_lt_of_le (G.transmission_le_maxTransmission u) with heq | hlt
  · exact hdrop u heq
  · exact (hG.transmission_anti hle u).trans_lt hlt

/-- Strict decrease of distance remoteness upon adding edges when every maximizer drops. -/
theorem Connected.remoteness_lt_of_forall_argmax_lt [Nontrivial V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (hG : G.Connected)
    (hdrop : ∀ v : V, G.transmission v = G.maxTransmission →
      G'.transmission v < G.maxTransmission) :
    G'.remoteness < G.remoteness := by
  rw [remoteness_def, remoteness_def]
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (hG.maxTransmission_lt_of_forall_argmax_lt hle hdrop))
    (remoteness_card_sub_one_pos V)

end AvgDistAndRemoteness

/-! ### 2. Path Graph Transmission and Remoteness -/

section PathGraph

private lemma two_mul_sum_range_eq (m : ℕ) : 2 * ∑ i ∈ Finset.range m, i = (m - 1) * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_sum_range_add_one_eq (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Twice the transmission of a vertex `u : Fin n` in `pathGraph n` equals
`u.val * (u.val + 1) + (n - 1 - u.val) * (n - u.val)`. -/
theorem two_mul_transmission_pathGraph (n : ℕ) (u : Fin n) :
    2 * (pathGraph n).transmission u =
      u.val * (u.val + 1) + (n - 1 - u.val) * (n - u.val) := by
  rw [transmission_def]
  simp_rw [dist_pathGraph u]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Int.natAbs ((u.val : ℤ) - (k : ℤ)))]
  have hn : u.val + 1 + (n - 1 - u.val) = n := by omega
  let f : ℕ → ℕ := fun k ↦ Int.natAbs ((u.val : ℤ) - (k : ℤ))
  have hsplit : ∑ k ∈ Finset.range n, f k =
      ∑ i ∈ Finset.range (u.val + 1), f i +
        ∑ j ∈ Finset.range (n - 1 - u.val), f (u.val + 1 + j) := by
    conv_lhs => rw [← hn, Finset.sum_range_add]
  change 2 * (∑ k ∈ Finset.range n, f k) = _
  rw [hsplit, mul_add]
  have hleft : ∑ i ∈ Finset.range (u.val + 1), f i = ∑ i ∈ Finset.range (u.val + 1), i := by
    have h1 : ∑ i ∈ Finset.range (u.val + 1), f i =
        ∑ i ∈ Finset.range (u.val + 1), (u.val - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiu : i ≤ u.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [f]; omega
    rw [h1]
    simpa [Nat.succ_eq_add_one] using Finset.sum_range_reflect (fun i ↦ i) (u.val + 1)
  have hright : ∑ j ∈ Finset.range (n - 1 - u.val), f (u.val + 1 + j) =
      ∑ j ∈ Finset.range (n - 1 - u.val), (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; omega
  have hsub : n - 1 - u.val + 1 = n - u.val := by omega
  rw [hleft, hright, two_mul_sum_range_eq (u.val + 1), two_mul_sum_range_add_one_eq,
    Nat.add_sub_cancel, hsub]

/-- Twice the maximum transmission of `pathGraph n` (`1 ≤ n`) equals `n * (n - 1)`. -/
theorem two_mul_maxTransmission_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    2 * (pathGraph n).maxTransmission = n * (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : 2 * (pathGraph n).maxTransmission ≤ n * (n - 1) := by
    obtain ⟨u, hu⟩ := (pathGraph n).exists_transmission_eq_maxTransmission
    rw [← hu]
    let a := u.val
    let b := n - 1 - u.val
    have hab : a + b = n - 1 := by omega
    have h1 : n - u.val = b + 1 := by omega
    have hmul : 2 * (pathGraph n).transmission u = a * (a + 1) + b * (b + 1) := by
      rw [two_mul_transmission_pathGraph n u, h1]
    have hquad : a * (a + 1) + b * (b + 1) ≤ (a + b) * (a + b + 1) := by nlinarith
    rw [hab, show n - 1 + 1 = n by omega, mul_comm (n - 1) n] at hquad
    exact hmul.trans_le hquad
  have hge : n * (n - 1) ≤ 2 * (pathGraph n).maxTransmission := by
    let u₀ : Fin n := ⟨0, hn⟩
    have h0 : 2 * (pathGraph n).transmission u₀ = n * (n - 1) := by
      have htr := two_mul_transmission_pathGraph n u₀
      simp only [u₀, zero_mul, Nat.sub_zero, zero_add] at htr
      simpa [mul_comm] using htr
    exact h0 ▸ Nat.mul_le_mul_left 2 ((pathGraph n).transmission_le_maxTransmission u₀)
  exact le_antisymm hle hge

/-- For `2 ≤ n`, the distance remoteness of the path graph `pathGraph n` equals `n / 2`. -/
theorem remoteness_pathGraph (n : ℕ) (hn : 2 ≤ n) : (pathGraph n).remoteness = (n : ℝ) / 2 := by
  rw [remoteness_def, Fintype.card_fin]
  have hreal : 2 * ((pathGraph n).maxTransmission : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * (pathGraph n).maxTransmission : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_maxTransmission_pathGraph n (by omega)
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at hcast
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hne]
  linarith

end PathGraph

/-! ### 3. Concrete Simple Graph Witnesses -/

section SimpleGraphWitnesses

/-- Concrete evaluation on `Fin 4`: `(pathGraph 4).remoteness = 2`. -/
theorem remoteness_pathGraph_four : (pathGraph 4).remoteness = 2 := by
  rw [remoteness_pathGraph 4 (by omega)]; norm_num

/-- Concrete evaluation on `Fin 4`: `(⊤ : SimpleGraph (Fin 4)).remoteness = 1`. -/
theorem remoteness_top_fin_four : (⊤ : SimpleGraph (Fin 4)).remoteness = 1 :=
  remoteness_top

private lemma dist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).dist u v =
      if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
  have hc : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have h02_le : (cycleGraph 4).dist 0 2 ≤ 2 :=
    (dist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) .nil))).trans_eq rfl
  have h13_le : (cycleGraph 4).dist 1 3 ≤ 2 :=
    (dist_le (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
      (Walk.cons (by decide : (cycleGraph 4).Adj 2 3) .nil))).trans_eq rfl
  have h02 : (cycleGraph 4).dist 0 2 = 2 := by
    have hgt := hc.one_lt_dist_of_ne_of_not_adj (u := (0 : Fin 4)) (v := 2) (by decide) (by decide)
    omega
  have h13 : (cycleGraph 4).dist 1 3 = 2 := by
    have hgt := hc.one_lt_dist_of_ne_of_not_adj (u := (1 : Fin 4)) (v := 3) (by decide) (by decide)
    omega
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (cycleGraph 4).Adj u v
    · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
    · rw [ite_eq_right huv, ite_eq_right hadj]
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd rfl huv
        | exact absurd (by decide) hadj
        | exact h02
        | exact dist_comm.trans h02
        | exact h13
        | exact dist_comm.trans h13

/-- Sharp non-complete witness on `Fin 4`: `cycleGraph 4` has remoteness `4 / 3`, strictly
between `remoteness_top_fin_four = 1` and `remoteness_pathGraph_four = 2`. -/
theorem remoteness_cycleGraph_four : (cycleGraph 4).remoteness = 4 / 3 := by
  have htr : ∀ u : Fin 4, (cycleGraph 4).transmission u = 4 := fun u ↦ by
    rw [transmission_def]; simp_rw [dist_cycleGraph_four]; fin_cases u <;> decide
  have hmax : (cycleGraph 4).maxTransmission = 4 := by
    rw [maxTransmission_def]
    refine le_antisymm (Finset.sup_le fun u _ ↦ by rw [htr u]) ?_
    simpa only [htr 0] using
      Finset.le_sup (f := (cycleGraph 4).transmission) (Finset.mem_univ (0 : Fin 4))
  rw [remoteness_def, hmax, Fintype.card_fin]; norm_num

end SimpleGraphWitnesses

end SimpleGraph

namespace Digraph

/-! ### 4. Directed Transmissions and Distance Remoteness -/

section DirectedRemoteness

variable {V : Type*} [Fintype V]

/-- Adding arcs to a strongly connected digraph does not increase finite directed distances. -/
theorem IsStronglyConnected.dist_anti {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₁ : D₁.IsStronglyConnected) (u v : V) : D₂.dist u v ≤ D₁.dist u v := by
  have hD₂ : D₂.IsStronglyConnected := fun x y ↦
    edist_ne_top_iff_reflTransGen.mp
      (ne_top_of_le_ne_top (hD₁.edist_ne_top x y) (edist_anti hle x y))
  rw [← Nat.cast_le (α := ℕ∞), hD₁.natCast_dist_eq_edist, hD₂.natCast_dist_eq_edist]
  exact edist_anti hle u v

/-- The *out-transmission* `Tr_D(u)` of a vertex `u` in a finite digraph `D`, defined as
`∑ v : V, D.dist u v`. -/
noncomputable def outTransmission (D : Digraph V) (u : V) : ℕ := ∑ v : V, D.dist u v

/-- Definitional unfolding of `Digraph.outTransmission`. -/
theorem outTransmission_def (D : Digraph V) (u : V) :
    D.outTransmission u = ∑ v : V, D.dist u v := rfl

@[simp] theorem outTransmission_bot (u : V) : (⊥ : Digraph V).outTransmission u = 0 := by
  rw [outTransmission_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · rw [dist_def, edist_bot_of_ne huv]; simp

/-- On a subsingleton vertex type, every vertex has directed out-transmission `0`. -/
theorem outTransmission_eq_zero_of_subsingleton [Subsingleton V] (D : Digraph V) (u : V) :
    D.outTransmission u = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim v u, dist_self]

/-- In a strongly connected finite digraph on a nontrivial vertex type, every vertex has strictly
positive directed out-transmission. -/
theorem IsStronglyConnected.outTransmission_pos [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : 0 < D.outTransmission u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  exact lt_of_lt_of_le (hD.dist_pos_of_ne hvu.symm) <|
    Finset.single_le_sum (f := fun w ↦ D.dist u w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Digraph isomorphisms preserve vertex out-transmissions. -/
theorem Iso.outTransmission_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u : V) : E.outTransmission (φ u) = D.outTransmission u :=
  (Fintype.sum_equiv φ.toEquiv (fun v ↦ D.dist u v) (fun w ↦ E.dist (φ u) w)
    fun v ↦ (φ.dist_eq u v).symm).symm

/-- Adding arcs to a strongly connected finite digraph does not increase vertex out-transmissions.
-/
theorem IsStronglyConnected.outTransmission_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₁ : D₁.IsStronglyConnected) (u : V) : D₂.outTransmission u ≤ D₁.outTransmission u := by
  rw [outTransmission_def, outTransmission_def]
  exact Finset.sum_le_sum fun v _ ↦ hD₁.dist_anti hle u v

/-- The *maximum out-transmission* `Tr_max(D)` of a finite digraph `D`, defined as
`Finset.univ.sup D.outTransmission` (`0` when `V` is empty). -/
noncomputable def maxOutTransmission (D : Digraph V) : ℕ := Finset.univ.sup D.outTransmission

/-- Definitional unfolding of `Digraph.maxOutTransmission`. -/
theorem maxOutTransmission_def (D : Digraph V) :
    D.maxOutTransmission = Finset.univ.sup D.outTransmission := rfl

@[simp] theorem maxOutTransmission_bot : (⊥ : Digraph V).maxOutTransmission = 0 :=
  le_antisymm (Finset.sup_le fun _ _ ↦ by simp) (Nat.zero_le _)

/-- On a subsingleton vertex type, the maximum directed out-transmission is `0`. -/
theorem maxOutTransmission_eq_zero_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.maxOutTransmission = 0 :=
  le_antisymm (Finset.sup_le fun u _ ↦ by rw [D.outTransmission_eq_zero_of_subsingleton u])
    (Nat.zero_le _)

/-- Every vertex out-transmission is bounded above by `D.maxOutTransmission`. -/
theorem outTransmission_le_maxOutTransmission (D : Digraph V) (u : V) :
    D.outTransmission u ≤ D.maxOutTransmission :=
  Finset.le_sup (f := D.outTransmission) (Finset.mem_univ u)

/-- On a nonempty finite vertex type, some vertex attains `D.maxOutTransmission`. -/
theorem exists_outTransmission_eq_maxOutTransmission [Nonempty V] (D : Digraph V) :
    ∃ u : V, D.outTransmission u = D.maxOutTransmission := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ D.outTransmission Finset.univ_nonempty
  exact ⟨u, le_antisymm (D.outTransmission_le_maxOutTransmission u)
    (Finset.sup_le fun v hv ↦ hu v hv)⟩

/-- Digraph isomorphisms preserve maximum out-transmission. -/
theorem Iso.maxOutTransmission_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.maxOutTransmission = D.maxOutTransmission := by
  refine le_antisymm (Finset.sup_le fun w _ ↦ ?_) (Finset.sup_le fun u _ ↦ ?_)
  · have h := φ.outTransmission_eq (φ.symm w)
    rw [φ.apply_symm_apply] at h
    exact h ▸ D.outTransmission_le_maxOutTransmission (φ.symm w)
  · rw [← φ.outTransmission_eq u]
    exact E.outTransmission_le_maxOutTransmission (φ u)

/-- A strongly connected finite digraph on a nontrivial vertex type has strictly positive maximum
out-transmission. -/
theorem IsStronglyConnected.maxOutTransmission_pos [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : 0 < D.maxOutTransmission := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  exact lt_of_lt_of_le (hD.outTransmission_pos u) (D.outTransmission_le_maxOutTransmission u)

/-- Adding arcs to a strongly connected finite digraph preserves max-out-transmission ordering. -/
theorem IsStronglyConnected.maxOutTransmission_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (hD₁ : D₁.IsStronglyConnected) : D₂.maxOutTransmission ≤ D₁.maxOutTransmission := by
  rw [maxOutTransmission_def]
  exact Finset.sup_le fun u _ ↦
    (hD₁.outTransmission_anti hle u).trans (D₁.outTransmission_le_maxOutTransmission u)

/-- The *directed vertex average distance* of a vertex `u` in a finite digraph `D`, defined as
`D.outTransmission u / (Fintype.card V - 1)` in `ℝ` (`0` when `Fintype.card V = 1`). -/
noncomputable def vertexAvgDist (D : Digraph V) (u : V) : ℝ :=
  (D.outTransmission u : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `Digraph.vertexAvgDist`. -/
theorem vertexAvgDist_def (D : Digraph V) (u : V) :
    D.vertexAvgDist u = (D.outTransmission u : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

@[simp] theorem vertexAvgDist_bot (u : V) : (⊥ : Digraph V).vertexAvgDist u = 0 := by
  simp [vertexAvgDist_def]

/-- Directed vertex average distance is always nonnegative. -/
theorem vertexAvgDist_nonneg (D : Digraph V) (u : V) : 0 ≤ D.vertexAvgDist u := by
  have : Nonempty V := ⟨u⟩
  rw [vertexAvgDist_def]; exact div_nonneg (Nat.cast_nonneg _) (remoteness_card_sub_one_nonneg V)

/-- Digraph isomorphisms preserve directed vertex average distance. -/
theorem Iso.vertexAvgDist_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u : V) : E.vertexAvgDist (φ u) = D.vertexAvgDist u := by
  rw [vertexAvgDist_def, vertexAvgDist_def, φ.outTransmission_eq u, Fintype.card_congr φ.toEquiv]

/-- The *directed distance remoteness* of a finite digraph `D`, defined as
`D.maxOutTransmission / (Fintype.card V - 1)` in `ℝ` (`0` when `Fintype.card V ≤ 1`). -/
noncomputable def distRemoteness (D : Digraph V) : ℝ :=
  (D.maxOutTransmission : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `Digraph.distRemoteness`. -/
theorem distRemoteness_def (D : Digraph V) :
    D.distRemoteness = (D.maxOutTransmission : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

@[simp] theorem distRemoteness_bot : (⊥ : Digraph V).distRemoteness = 0 := by
  simp [distRemoteness_def]

/-- Directed distance remoteness is always nonnegative. -/
theorem distRemoteness_nonneg (D : Digraph V) : 0 ≤ D.distRemoteness := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [distRemoteness_def, D.maxOutTransmission_eq_zero_of_subsingleton, Nat.cast_zero, zero_div]
  · rw [distRemoteness_def]
    exact div_nonneg (Nat.cast_nonneg _) (remoteness_card_sub_one_nonneg V)

/-- Every directed vertex average distance is at most `D.distRemoteness`. -/
theorem vertexAvgDist_le_distRemoteness (D : Digraph V) (u : V) :
    D.vertexAvgDist u ≤ D.distRemoteness := by
  have : Nonempty V := ⟨u⟩
  rw [vertexAvgDist_def, distRemoteness_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (D.outTransmission_le_maxOutTransmission u)) (remoteness_card_sub_one_nonneg V)

/-- On a nonempty finite vertex type, some vertex attains `D.distRemoteness`. -/
theorem exists_vertexAvgDist_eq_distRemoteness [Nonempty V] (D : Digraph V) :
    ∃ u : V, D.vertexAvgDist u = D.distRemoteness := by
  obtain ⟨u, hu⟩ := D.exists_outTransmission_eq_maxOutTransmission
  exact ⟨u, by rw [vertexAvgDist_def, distRemoteness_def, hu]⟩

/-- A strongly connected finite digraph on a nontrivial vertex type has strictly positive
directed distance remoteness. -/
theorem IsStronglyConnected.distRemoteness_pos [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : 0 < D.distRemoteness := by
  rw [distRemoteness_def]
  exact div_pos (Nat.cast_pos.mpr hD.maxOutTransmission_pos) (remoteness_card_sub_one_pos V)

/-- Digraph isomorphisms preserve directed distance remoteness. -/
theorem Iso.distRemoteness_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.distRemoteness = D.distRemoteness := by
  rw [distRemoteness_def, distRemoteness_def, φ.maxOutTransmission_eq, Fintype.card_congr φ.toEquiv]

/-- Upper-bound characterization of `Digraph.distRemoteness` on a nontrivial finite vertex type. -/
theorem distRemoteness_le_iff [Nontrivial V] {D : Digraph V} {r : ℝ} :
    D.distRemoteness ≤ r ↔ ∀ u : V, D.vertexAvgDist u ≤ r :=
  ⟨fun h u ↦ (D.vertexAvgDist_le_distRemoteness u).trans h, fun h ↦ by
    obtain ⟨u, hu⟩ := D.exists_vertexAvgDist_eq_distRemoteness
    exact hu ▸ h u⟩

end DirectedRemoteness

section DirectedWitnesses

/-- Concrete witness on `Fin 3`: the directed 3-cycle `directedCycle 3` has directed distance
remoteness `3 / 2`. -/
theorem distRemoteness_directedCycle_fin_three : (directedCycle 3).distRemoteness = 3 / 2 := by
  have hsc : (directedCycle 3).IsStronglyConnected :=
    Digraph.isStronglyConnected_iff.mp
      (hasDirectedHamiltonCycle_cycle (n := 3) (by decide)).isStronglyConnected
  have hstep : ∀ u : Fin 3, (directedCycle 3).dist u (u + 1) = 1 := fun u ↦
    hsc.dist_eq_one_of_adj_of_ne
      (by fin_cases u <;> simp [directedCycle_adj]) (by fin_cases u <;> decide)
  have htwo : ∀ u : Fin 3, (directedCycle 3).dist u (u + 2) = 2 := fun u ↦ by
    refine le_antisymm ?_ ?_
    · calc
        (directedCycle 3).dist u (u + 2)
            ≤ (directedCycle 3).dist u (u + 1) + (directedCycle 3).dist (u + 1) (u + 2) :=
          hsc.dist_triangle u (u + 1) (u + 2)
        _ = 1 + 1 := by
          have h2 : u + 2 = (u + 1) + 1 := by fin_cases u <;> rfl
          rw [hstep u, h2, hstep (u + 1)]
        _ = 2 := rfl
    · have hne0 : (directedCycle 3).dist u (u + 2) ≠ 0 :=
        hsc.dist_eq_zero_iff.not.mpr (by fin_cases u <;> decide)
      have hne1 : (directedCycle 3).dist u (u + 2) ≠ 1 := fun h1 ↦ by
        have hadj := (hsc.dist_eq_one_iff.mp h1).1
        fin_cases u <;> simp [directedCycle_adj] at hadj
      omega
  have htr : ∀ u : Fin 3, (directedCycle 3).outTransmission u = 3 := fun u ↦ by
    rw [outTransmission_def]
    fin_cases u
    · simpa [Fin.sum_univ_three, dist_self] using congrArg₂ (· + ·) (hstep 0) (htwo 0)
    · have hs : (directedCycle 3).dist 1 2 = 1 := hstep 1
      have ht : (directedCycle 3).dist 1 0 = 2 := htwo 1
      simp [Fin.sum_univ_three, dist_self, hs, ht]
    · have hs : (directedCycle 3).dist 2 0 = 1 := hstep 2
      have ht : (directedCycle 3).dist 2 1 = 2 := htwo 2
      simp [Fin.sum_univ_three, dist_self, hs, ht]
  have hmax : (directedCycle 3).maxOutTransmission = 3 := by
    rw [maxOutTransmission_def]
    refine le_antisymm (Finset.sup_le fun u _ ↦ by rw [htr u]) ?_
    simpa only [htr 0] using
      Finset.le_sup (f := (directedCycle 3).outTransmission) (Finset.mem_univ (0 : Fin 3))
  rw [distRemoteness_def, hmax, Fintype.card_fin]; norm_num

end DirectedWitnesses

end Digraph
