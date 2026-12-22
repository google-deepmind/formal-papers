module

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Exact Graph Turán Formula and Elementary Covering Bound

Bridge between `2`-uniform Turán covering systems (`PaperLib.UniformHypergraph.IsTuranSystem`)
and Mathlib's `SimpleGraph.turanNumber`, together with the elementary double-counting lower bound:

1. **Graph–hypergraph equivalence**: `primalSimpleGraph`, round-trip identities with
   `SimpleGraph.toUniformHypergraph`, edge-count preservation, and `SimpleGraph.IsContained` vs
   `Embeds`.
2. **Exact `r = 2` Turán formula**: `singleTuranNumber (complete 2 (Fin k)) n =
   SimpleGraph.turanNumber n (k - 1)`, exact formula for `turanSystemNumber k 2 n`,
   `turanSystemDensity k 2 = 1 / (k - 1)`, and `singleTuranDensity (complete 2 (Fin k)) =
   1 - 1 / (k - 1)`.
3. **Elementary double-counting covering bound**: `|V|.choose k ≤ #H.edges * (|V| - r).choose
   (k - r)`, `n.choose r ≤ k.choose r * T(n, k, r)`, and `1 / k.choose r ≤ t(k, r)`.
4. **Small examples**: exact values `T(4, 3, 2) = 2` and `t(3, 2) = 1 / 2`.

## Main declarations

- `TauCeti.UniformHypergraph.primalSimpleGraph`, `primalSimpleGraph_toUniformHypergraph`,
  `toUniformHypergraph_primalSimpleGraph`, `card_edges_toUniformHypergraph`,
  `card_edgeFinset_primalSimpleGraph`, `toUniformHypergraph_top`,
  `isContained_iff_embeds_toUniformHypergraph`
- `TauCeti.UniformHypergraph.singleTuranNumber_complete_two`,
  `turanSystemNumber_two_add_turanNumber`, `turanSystemNumber_two_eq`,
  `turanSystemNumber_two_eq_mul_choose_add`, `turanSystemDensity_two`,
  `singleTuranDensity_complete_two`
- `TauCeti.UniformHypergraph.choose_le_card_edges_mul_choose`,
  `choose_le_turanSystemNumber_mul_choose`, `choose_le_choose_mul_turanSystemNumber`,
  `inv_choose_le_turanSystemDensity`
- `TauCeti.UniformHypergraph.turanSystemNumber_two_three_four`, `turanSystemDensity_two_three`

## References

* Oleg Pikhurko, *Constructions of Tur\'an systems that are tight up to a multiplicative
  constant*, arXiv:2406.07443 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter
open PaperLib.UniformHypergraph
open scoped SimpleGraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Exact `r = 2` graph formula -/

section GraphBridge

variable {V : Type*}

/-- View a `2`-uniform hypergraph `H : UniformHypergraph 2 V` as a `SimpleGraph V`. -/
def primalSimpleGraph [DecidableEq V] (H : UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `H.primalSimpleGraph`. -/
lemma primalSimpleGraph_def [DecidableEq V] (H : UniformHypergraph 2 V) :
    H.primalSimpleGraph =
      ⟨fun u v ↦ u ≠ v ∧ {u, v} ∈ H.edges,
        ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩,
        ⟨fun _ h ↦ h.1 rfl⟩⟩ := by rfl

/-- Adjacency characterization for `H.primalSimpleGraph`. -/
@[simp, grind =] lemma primalSimpleGraph_adj [DecidableEq V]
    {H : UniformHypergraph 2 V} {u v : V} :
    H.primalSimpleGraph.Adj u v ↔ u ≠ v ∧ {u, v} ∈ H.edges := Iff.rfl

/-- Decidable adjacency relation on `H.primalSimpleGraph`. -/
instance instDecidableRelPrimalSimpleGraphAdj [DecidableEq V] (H : UniformHypergraph 2 V) :
    DecidableRel H.primalSimpleGraph.Adj :=
  inferInstanceAs (DecidableRel fun u v ↦ u ≠ v ∧ {u, v} ∈ H.edges)

/-- Round-trip: converting `H : UniformHypergraph 2 V` to a simple graph and back yields `H`. -/
@[simp] theorem primalSimpleGraph_toUniformHypergraph [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) : H.primalSimpleGraph.toUniformHypergraph = H := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hclique, hcard⟩
    rcases card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    exact (primalSimpleGraph_adj.mp (hclique (by simp) (by simp) huv)).2
  · intro he
    have hcard := H.edge_card e he
    rcases card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    refine ⟨fun a ha b hb hab ↦ ?_, hcard⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact primalSimpleGraph_adj.mpr ⟨hab, he⟩
    · exact primalSimpleGraph_adj.mpr ⟨hab, by rwa [pair_comm]⟩
    · exact (hab rfl).elim

/-- Round-trip: converting `G : SimpleGraph V` to a `2`-uniform hypergraph and back yields `G`. -/
@[simp] theorem toUniformHypergraph_primalSimpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toUniformHypergraph.primalSimpleGraph = G := by
  ext u v
  rw [primalSimpleGraph_adj, SimpleGraph.insert_mem_toUniformHypergraph_edges]
  exact ⟨And.right, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- The `2`-uniform hypergraph `G.toUniformHypergraph` has `#G.edgeFinset` edges. -/
@[simp] theorem card_edges_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #G.toUniformHypergraph.edges = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with | mk u v =>
      have hadj : G.Adj u v := he
      simpa [Sym2.toFinset_mk_eq] using SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj
  · intro e₁ he₁ e₂ he₂ hEq
    rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ with | mk a b => induction e₂ with | mk c d =>
      simp only [Sym2.toFinset_mk_eq] at hEq
      rw [Sym2.eq_iff]
      have hmemc : c ∈ ({a, b} : Finset V) := by rw [hEq]; simp
      have hmemd : d ∈ ({a, b} : Finset V) := by rw [hEq]; simp
      have hcd : c ≠ d := G.ne_of_adj he₂
      simp only [mem_insert, mem_singleton] at hmemc hmemd
      rcases hmemc with rfl | rfl <;> rcases hmemd with rfl | rfl
      · exact (hcd rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hcd rfl).elim
  · intro e he
    rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
    simp [Sym2.toFinset_mk_eq]

/-- `H.primalSimpleGraph` has `#H.edges` edges. -/
@[simp] theorem card_edgeFinset_primalSimpleGraph [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) : #H.primalSimpleGraph.edgeFinset = #H.edges := by
  rw [← card_edges_toUniformHypergraph H.primalSimpleGraph,
    primalSimpleGraph_toUniformHypergraph]

/-- `(⊤ : SimpleGraph V).toUniformHypergraph` equals `complete 2 V`. -/
theorem toUniformHypergraph_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).toUniformHypergraph = complete 2 V := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff, mem_edges_complete]
  refine ⟨And.right, fun h ↦ ⟨fun _ _ _ _ hab ↦ hab, h⟩⟩

/-- Simple-graph containment `F ⊑ G` coincides with hypergraph embedding of `2`-uniformizations.
-/
theorem isContained_iff_embeds_toUniformHypergraph {U : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : SimpleGraph U) [DecidableRel F.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    F ⊑ G ↔ F.toUniformHypergraph.Embeds G.toUniformHypergraph := by
  constructor
  · rintro ⟨c⟩
    refine embeds_iff.mpr ⟨c, isEmbed_iff.mpr ⟨c.injective, ?_⟩⟩
    exact SimpleGraph.isHom_toUniformHypergraph_iff.mpr fun _ _ hab ↦ c.toHom.map_rel hab
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨⟨⟨f, @fun _ _ hab ↦
      SimpleGraph.isHom_toUniformHypergraph_iff.mp hfhom _ _ hab⟩, hfinj⟩⟩

/-- For `k ≥ 2`, `singleTuranNumber (complete 2 (Fin k)) n` equals Mathlib's
`SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k))`, and hence `SimpleGraph.turanNumber`. -/
theorem singleTuranNumber_complete_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    singleTuranNumber (complete 2 (Fin k)) n = SimpleGraph.turanNumber n (k - 1) := by
  classical
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hEq : SimpleGraph.turanNumber n (k - 1) =
      SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k)) := by
    rw [SimpleGraph.extremalNumber_top, Fintype.card_fin]
  rw [hEq]
  refine le_antisymm ?_ ?_
  · have hbot : ¬ (complete 2 (Fin k)).Embeds (empty 2 (Fin n)) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      let e₀ : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have he₀_card : #e₀ = 2 := Finset.card_pair fun h ↦ by
        have hval := congrArg Fin.val h
        simp at hval
      have he := (isHom_iff.mp (isEmbed_iff.mp hf).2) e₀ (mem_edges_complete.mpr he₀_card)
      rw [edges_empty] at he; exact notMem_empty _ he
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber hbot with ⟨H, hHfree, hHcard⟩
    rw [← hHcard, ← card_edgeFinset_primalSimpleGraph H]
    conv_rhs => rw [← Fintype.card_fin n]
    refine SimpleGraph.card_edgeFinset_le_extremalNumber fun hcont ↦ hHfree ?_
    rw [← toUniformHypergraph_top, ← primalSimpleGraph_toUniformHypergraph H]
    exact (isContained_iff_embeds_toUniformHypergraph _ _).mp hcont
  · rw [← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff, Fintype.card_fin]
    intro G _ hGfree
    rw [← card_edges_toUniformHypergraph G]
    refine card_edges_le_singleTuranNumber fun hemb ↦ hGfree ?_
    rw [← toUniformHypergraph_top] at hemb
    exact (isContained_iff_embeds_toUniformHypergraph _ _).mpr hemb

/-- Exact graph duality for `r = 2` and `k ≥ 2`:
`turanSystemNumber k 2 n + SimpleGraph.turanNumber n (k - 1) = n.choose 2`. -/
theorem turanSystemNumber_two_add_turanNumber {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    turanSystemNumber k 2 n + SimpleGraph.turanNumber n (k - 1) = n.choose 2 := by
  rw [← singleTuranNumber_complete_two hk n]
  exact turanSystemNumber_add_singleTuranNumber_complete k 2 n

/-- **Exact `r = 2` Turán covering number** for `k ≥ 2`:
`T(n, k, 2) = (n % (k - 1)) * (n / (k - 1) + 1).choose 2 +
  (k - 1 - n % (k - 1)) * (n / (k - 1)).choose 2`. -/
theorem turanSystemNumber_two_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    turanSystemNumber k 2 n =
      (n % (k - 1)) * (n / (k - 1) + 1).choose 2 +
        (k - 1 - n % (k - 1)) * (n / (k - 1)).choose 2 := by
  set m := k - 1
  have hm : 1 ≤ m := by omega
  set q := n / m
  set r₀ := n % m
  have hmod : r₀ < m := Nat.mod_lt n hm
  have hn : m * q + r₀ = n := Nat.div_add_mod n m
  have hdual := turanSystemNumber_two_add_turanNumber hk n
  rw [SimpleGraph.turanNumber_eq] at hdual
  have hnz : (n : ℤ) = (m : ℤ) * q + r₀ := by exact_mod_cast hn.symm
  have hr₀2_le : r₀ ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n m) 2
  have hdiv_eq : (n ^ 2 - r₀ ^ 2) * (m - 1) / (2 * m) =
      r₀ * q * (m - 1) + m * (m - 1) * q ^ 2 / 2 := by
    have hnum : (n ^ 2 - r₀ ^ 2) * (m - 1) =
        (2 * (r₀ * q * (m - 1)) + m * (m - 1) * q ^ 2) * m := by
      zify [hr₀2_le, show 1 ≤ m by omega]
      rw [hnz]; ring
    rw [hnum, mul_comm (2 * (r₀ * q * (m - 1)) + m * (m - 1) * q ^ 2) m,
      mul_comm 2 m, Nat.mul_div_mul_left _ _ hm, Nat.mul_add_div zero_lt_two]
  have heven_m : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  zify [show r₀ ≤ m by omega]
  have hdualz : (turanSystemNumber k 2 n : ℤ) +
      ((r₀ * q * (m - 1) + m * (m - 1) * q ^ 2 / 2 : ℕ) + r₀.choose 2 : ℕ) = n.choose 2 := by
    exact_mod_cast hdiv_eq ▸ hdual
  have h2m :
      (2 : ℤ) * ((m * (m - 1) * q ^ 2 / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * q ^ 2 := by
    have hmul : (2 : ℤ) * ((m * (m - 1) * q ^ 2 / 2 : ℕ) : ℤ) =
        ((m * (m - 1) * q ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_left heven_m _)
    rw [hmul]; push_cast [show 1 ≤ m by omega]; ring
  have h2_choose (t : ℕ) : (2 : ℤ) * (t.choose 2 : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    rw [Nat.choose_two_right]
    have hmul : (2 : ℤ) * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    rcases eq_or_ne t 0 with ht0 | ht0
    · simp [ht0]
    · rw [hmul]; push_cast [Nat.one_le_iff_ne_zero.mpr ht0]; ring
  have h2z : (2 : ℤ) * (turanSystemNumber k 2 n : ℤ) +
      (2 * ((r₀ : ℤ) * q * ((m : ℤ) - 1)) +
        2 * ((m * (m - 1) * q ^ 2 / 2 : ℕ) : ℤ) + 2 * (r₀.choose 2 : ℤ)) =
      2 * (n.choose 2 : ℤ) := by
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hdual2 := congrArg (fun x : ℤ ↦ 2 * x) hdualz
    have hsplit : (((r₀ * q * (m - 1) + m * (m - 1) * q ^ 2 / 2 : ℕ) + r₀.choose 2 : ℕ) : ℤ) =
        (r₀ : ℤ) * q * ((m : ℤ) - 1) + ((m * (m - 1) * q ^ 2 / 2 : ℕ) : ℤ) +
          (r₀.choose 2 : ℤ) := by
      push_cast; rw [hm1]
    rw [hsplit] at hdual2
    linarith
  rw [h2m, h2_choose r₀, h2_choose n, hnz] at h2z
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, mul_left_comm 2 (r₀ : ℤ), mul_left_comm 2 ((m : ℤ) - r₀),
    h2_choose (q + 1), h2_choose q]
  push_cast
  linarith

/-- Simplified closed form for the `r = 2` Turán covering number when `k ≥ 2`:
`T(n, k, 2) = (k - 1) * (n / (k - 1)).choose 2 + (n / (k - 1)) * (n % (k - 1))`. -/
theorem turanSystemNumber_two_eq_mul_choose_add {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    turanSystemNumber k 2 n =
      (k - 1) * (n / (k - 1)).choose 2 + (n / (k - 1)) * (n % (k - 1)) := by
  rw [turanSystemNumber_two_eq hk n, Nat.choose_succ_succ, Nat.choose_one_right]
  have hs : n % (k - 1) ≤ k - 1 := (Nat.mod_lt n (by omega)).le
  zify [hs]
  ring

/-- **Exact `r = 2` Turán covering density**: for `k ≥ 2`, `t(k, 2) = 1 / (k - 1)`. -/
theorem turanSystemDensity_two {k : ℕ} (hk : 2 ≤ k) :
    turanSystemDensity k 2 = 1 / ((k : ℝ) - 1) := by
  apply le_antisymm
  · rw [turanSystemDensity_eq_one_sub_singleTuranDensity]
    have h := one_sub_inv_pow_le_singleTuranDensity_complete (r := 2) (k := k - 1) (s := k)
      le_rfl (by omega) (by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    norm_num at h
    rw [hcast] at h
    rw [one_div]
    linarith
  · have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) - ((k : ℝ) - 1)) /
        (((k : ℝ) - 1) * ((n : ℝ) - 1))) atTop (nhds (1 / ((k : ℝ) - 1))) := by
      have hnum : Tendsto (fun n : ℕ ↦ 1 - ((k : ℝ) - 1) / (n : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun n : ℕ ↦ ((k : ℝ) - 1) * (1 - 1 / (n : ℝ))) atTop
          (nhds (((k : ℝ) - 1) * (1 - 0))) :=
        tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      have hdiv := hnum.div hden (by rw [sub_zero, mul_one]; exact hk1_pos.ne')
      rw [sub_zero, mul_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      dsimp only [Pi.div_apply]
      field_simp [hn0, hk1_pos.ne', hn1]
    refine le_of_tendsto_of_tendsto hlim (tendsto_turanSystemNumber_div_choose k 2) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hc_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmul := SimpleGraph.mul_turanNumber_le (n := n) (r := k - 1)
    have hdual := turanSystemNumber_two_add_turanNumber hk n
    have hch_r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.choose_two_right]
      have hmul2 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      rw [hmul2]; push_cast [show 1 ≤ n by omega]; ring
    have hbound : (n : ℝ) ^ 2 ≤
        (2 : ℝ) * ((k : ℝ) - 1) * (turanSystemNumber k 2 n : ℝ) + ((k : ℝ) - 1) * (n : ℝ) := by
      have hmul_r : (2 : ℝ) * ((k : ℝ) - 1) * (SimpleGraph.turanNumber n (k - 1) : ℝ) ≤
          ((k : ℝ) - 2) * (n : ℝ) ^ 2 := by
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub hk, Nat.cast_ofNat]
        rw [← hk1, ← hk2]; exact_mod_cast hmul
      have hdual_r : (turanSystemNumber k 2 n : ℝ) +
          (SimpleGraph.turanNumber n (k - 1) : ℝ) = (n.choose 2 : ℝ) := by
        exact_mod_cast hdual
      nlinarith
    rw [div_le_div_iff₀ (mul_pos hk1_pos hn1_pos) hc_pos]
    nlinarith

/-- Exact Turán density of `K_k^{(2)}` (`k ≥ 2`): `π(K_k^{(2)}) = 1 - 1 / (k - 1)`. -/
theorem singleTuranDensity_complete_two {k : ℕ} (hk : 2 ≤ k) :
    singleTuranDensity (complete 2 (Fin k)) = 1 - 1 / ((k : ℝ) - 1) := by
  linarith [turanSystemDensity_add_singleTuranDensity_complete k 2, turanSystemDensity_two hk]

end GraphBridge

/-! ### 2. Elementary double-counting covering bound -/

section DoubleCounting

variable {r : ℕ} {V : Type*}

/-- **Elementary double-counting covering bound**: every Turán `(k, r)`-system `H` on finite `V`
(`r ≤ k`) satisfies `|V|.choose k ≤ #H.edges * (|V| - r).choose (k - r)`. -/
theorem choose_le_card_edges_mul_choose [Fintype V] {H : UniformHypergraph r V} {k : ℕ}
    (hH : IsTuranSystem H k) (hrk : r ≤ k) :
    (Fintype.card V).choose k ≤ #H.edges * (Fintype.card V - r).choose (k - r) := by
  classical
  let Ksets : Finset (Finset V) := (univ : Finset V).powersetCard k
  have hcover : Ksets ⊆ H.edges.biUnion fun e ↦ Ksets.filter fun S ↦ e ⊆ S := by
    intro S hS
    rcases mem_powersetCard.mp hS with ⟨_, hSk⟩
    rcases (isTuranSystem_iff.mp hH) S hSk with ⟨e, he, heS⟩
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hS, heS⟩⟩
  have hcard_le := card_le_card hcover
  rw [card_powersetCard, card_univ] at hcard_le
  refine hcard_le.trans (card_biUnion_le.trans (le_of_eq ?_))
  calc ∑ e ∈ H.edges, #(Ksets.filter fun S ↦ e ⊆ S)
      = ∑ _ ∈ H.edges, (Fintype.card V - r).choose (k - r) := by
        refine sum_congr rfl fun e he ↦ ?_
        have hecard : #e = r := H.edge_card e he
        have hbij : #(Ksets.filter fun S ↦ e ⊆ S) = #((univ \ e).powersetCard (k - r)) := by
          refine Finset.card_bij (fun S _ ↦ S \ e) ?_ ?_ ?_
          · intro S hS
            rcases mem_filter.mp hS with ⟨hSK, heS⟩
            rcases mem_powersetCard.mp hSK with ⟨-, hSk⟩
            refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl, ?_⟩
            rw [card_sdiff_of_subset heS, hSk, hecard]
          · intro S₁ hS₁ S₂ hS₂ hEq
            have he₁ := (mem_filter.mp hS₁).2
            have he₂ := (mem_filter.mp hS₂).2
            rw [← sdiff_union_of_subset he₁, ← sdiff_union_of_subset he₂, hEq]
          · intro T hT
            rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
            have hdisj : Disjoint T e := disjoint_sdiff_self_left.mono_left hTsub
            refine ⟨T ∪ e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
              subset_union_right⟩, union_sdiff_cancel_right hdisj⟩
            rw [card_union_of_disjoint hdisj, hTcard, hecard]
            exact Nat.sub_add_cancel hrk
        rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, hecard]
    _ = #H.edges * (Fintype.card V - r).choose (k - r) := by rw [sum_const, smul_eq_mul]

/-- Elementary covering bound for `turanSystemNumber k r n` when `r ≤ k`. -/
theorem choose_le_turanSystemNumber_mul_choose {k r n : ℕ} (hrk : r ≤ k) :
    n.choose k ≤ turanSystemNumber k r n * (n - r).choose (k - r) := by
  rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (n := n) (Or.inl hrk) with
    ⟨H, hH, hHcard⟩
  simpa [hHcard] using choose_le_card_edges_mul_choose hH hrk

/-- Elementary covering bound `n.choose r ≤ k.choose r * turanSystemNumber k r n` for
`r ≤ k ≤ n`. -/
theorem choose_le_choose_mul_turanSystemNumber {k r n : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    n.choose r ≤ k.choose r * turanSystemNumber k r n := by
  have hcov := choose_le_turanSystemNumber_mul_choose (n := n) hrk
  have hid : n.choose r * (n - r).choose (k - r) = n.choose k * k.choose r := by
    rw [mul_comm, Nat.choose_mul hrk, mul_comm]
  have hpos : 0 < (n - r).choose (k - r) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc n.choose r * (n - r).choose (k - r)
      = n.choose k * k.choose r := hid
    _ ≤ (turanSystemNumber k r n * (n - r).choose (k - r)) * k.choose r :=
        Nat.mul_le_mul_right _ hcov
    _ = k.choose r * turanSystemNumber k r n * (n - r).choose (k - r) := by ring

/-- Elementary asymptotic covering bound: `1 / k.choose r ≤ turanSystemDensity k r` for `r ≤ k`.
-/
theorem inv_choose_le_turanSystemDensity (k r : ℕ) (hrk : r ≤ k) :
    1 / (k.choose r : ℝ) ≤ turanSystemDensity k r := by
  refine ge_of_tendsto (tendsto_turanSystemNumber_div_choose k r) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (hrk.trans hn)
  have hk_pos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
  rw [div_le_div_iff₀ hk_pos hc_pos, one_mul, mul_comm]
  exact_mod_cast choose_le_choose_mul_turanSystemNumber hrk hn

end DoubleCounting

/-! ### 3. Small examples -/

section SmallExamples

/-- Exact small covering number `T(4, 3, 2) = 2`. -/
theorem turanSystemNumber_two_three_four : turanSystemNumber 3 2 4 = 2 := by
  rw [turanSystemNumber_two_eq (by decide) 4]; norm_num

/-- Exact small covering density `t(3, 2) = 1 / 2`. -/
theorem turanSystemDensity_two_three : turanSystemDensity 3 2 = 1 / 2 := by
  rw [turanSystemDensity_two (by decide)]; norm_num

end SmallExamples

end TauCeti.UniformHypergraph
