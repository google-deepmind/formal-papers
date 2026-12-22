/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Percolation.PivotalRusso
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
public import TauCeti.Combinatorics.Graph.Union

/-!
# All-Terminal Network Reliability and Series-Parallel Graph Reductions

All-terminal network reliability on finite multigraphs `Graph α β` with independent non-identical
edge survival probabilities and Satyanarayana–Wood (1985) parallel and series
reliability-preserving reductions:

1. **Open subgraphs and all-terminal reliability**: `Graph.openSubgraph`, `Graph.connEvent`,
   `Graph.isUpperSet_connEvent`, `Graph.allTerminalReliabilityMeasure`,
   `Graph.allTerminalReliability`, measure-to-polynomial agreement
   (`allTerminalReliability_coe_eq_measure_real`), subset-sum expansion
   (`allTerminalReliability_eq_sum`), isomorphism invariance (`Iso.allTerminalReliability_eq`),
   bounds in `[0, 1]`, coordinatewise monotonicity (`allTerminalReliability_mono`), and
   single-edge banana evaluation (`allTerminalReliability_banana_singleton`).
2. **Satyanarayana–Wood parallel and series reductions**: `Graph.parallelReductionProb`
   ($1 - (1 - p_1)(1 - p_2)$), `Graph.seriesReductionProb`
   ($\frac{p_1 p_2}{1 - (1 - p_1)(1 - p_2)}$), the parallel edge-deletion reliability identity
   (`allTerminalReliability_deleteEdges_singleton_parallel`), and the degree-two series
   contraction reliability identity (`allTerminalReliability_series_reduction`).
3. **Concrete reduction witnesses**: `Graph.exists_parallel_reduction_witness` and
   `Graph.exists_series_reduction_witness`.

## Main declarations

* `Graph.openSubgraph`, `Graph.vertexSet_openSubgraph`, `Graph.mem_edgeSet_openSubgraph_iff`,
  `Graph.openSubgraph_isLink_iff`, `Graph.openSubgraph_le`, `Graph.openSubgraph_isSpanningSubgraph`,
  `Graph.openSubgraph_mono`.
* `Graph.connEvent`, `Graph.mem_connEvent_iff`, `Graph.isUpperSet_connEvent`,
  `Graph.allTerminalReliabilityMeasure`, `Graph.allTerminalReliability`,
  `Graph.allTerminalReliability_def`, `Graph.allTerminalReliability_coe_eq_measure_real`,
  `Graph.allTerminalReliability_eq_sum`, `Graph.allTerminalReliability_eq_zero_of_not_connected`,
  `Graph.allTerminalReliability_eq_one_of_vertexSet_eq_singleton`,
  `Graph.allTerminalReliability_nonneg`, `Graph.allTerminalReliability_le_one`,
  `Graph.allTerminalReliability_mono`, `Graph.allTerminalReliability_banana_singleton`,
  `Graph.Iso.allTerminalReliability_eq`.
* `Graph.parallelReductionProb`, `Graph.seriesReductionProb`,
  `Graph.parallelReductionProb_mem_Icc`, `Graph.seriesReductionProb_mem_Icc`,
  `Graph.seriesReductionProb_mul_parallelReductionProb`,
  `Graph.allTerminalReliability_deleteEdges_singleton_parallel`,
  `Graph.allTerminalReliability_series_reduction`.
* `Graph.exists_parallel_reduction_witness`, `Graph.exists_series_reduction_witness`.

## References

* Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, Pablo Romero, *Exact reliability optimization
  for series-parallel graphs using convex envelopes*, arXiv:2107.13333 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open ProbabilityTheory
open scoped unitInterval ENNReal

namespace Graph

/-! ### 1. Open Subgraphs and All-Terminal Network Reliability -/

section AllTerminalReliability

variable {α β : Type*}

/-- The open spanning subgraph of `G : Graph α β` determined by a Boolean edge-state configuration
`ω : E(G) → Bool`. -/
def openSubgraph (G : Graph α β) (ω : E(G) → Bool) : Graph α β :=
  G.restrict {e | ∃ h : e ∈ E(G), ω ⟨e, h⟩ = true}

@[simp, grind =]
theorem vertexSet_openSubgraph (G : Graph α β) (ω : E(G) → Bool) :
    V(G.openSubgraph ω) = V(G) := rfl

@[simp, grind =]
theorem mem_edgeSet_openSubgraph_iff (G : Graph α β) (ω : E(G) → Bool) (e : β) :
    e ∈ E(G.openSubgraph ω) ↔ ∃ h : e ∈ E(G), ω ⟨e, h⟩ = true :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

@[simp, grind =]
theorem openSubgraph_isLink_iff (G : Graph α β) (ω : E(G) → Bool) (e : β) (x y : α) :
    (G.openSubgraph ω).IsLink e x y ↔ G.IsLink e x y ∧ ∃ h : e ∈ E(G), ω ⟨e, h⟩ = true := by
  simp only [openSubgraph, restrict_isLink, Set.mem_ofPred_eq, and_comm]

theorem openSubgraph_le (G : Graph α β) (ω : E(G) → Bool) : G.openSubgraph ω ≤ G :=
  restrict_le

theorem openSubgraph_isSpanningSubgraph (G : Graph α β) (ω : E(G) → Bool) :
    G.openSubgraph ω ≤s G where
  le := G.openSubgraph_le ω
  vertexSet_eq := rfl

theorem openSubgraph_mono (G : Graph α β) {ω₁ ω₂ : E(G) → Bool} (hle : ω₁ ≤ ω₂) :
    G.openSubgraph ω₁ ≤ G.openSubgraph ω₂ :=
  G.restrict_mono_right fun _ ⟨h, hω₁⟩ ↦ ⟨h, Bool.eq_true_of_true_le (hω₁ ▸ hle ⟨_, h⟩)⟩

@[simp]
theorem openSubgraph_true (G : Graph α β) : G.openSubgraph (fun _ ↦ true) = G := by
  rw [openSubgraph, restrict_eq_self_iff]
  exact fun e he ↦ ⟨he, rfl⟩

@[simp]
theorem openSubgraph_false (G : Graph α β) :
    G.openSubgraph (fun _ ↦ false) = Graph.noEdge V(G) β := by
  refine (Compatible.of_le_le (G := G) (G.openSubgraph_le _)
    (noEdge_le_iff.mpr subset_rfl)).ext rfl ?_
  ext e
  simp

/-- The all-terminal connectedness event `G.connEvent ⊆ (E(G) → Bool)`: the set of edge-state
configurations `ω` for which `G.openSubgraph ω` is connected. -/
def connEvent (G : Graph α β) : Set (E(G) → Bool) :=
  {ω | (G.openSubgraph ω).Connected}

@[simp, grind =]
theorem mem_connEvent_iff (G : Graph α β) (ω : E(G) → Bool) :
    ω ∈ G.connEvent ↔ (G.openSubgraph ω).Connected := Iff.rfl

/-- `G.connEvent` is an upper set on `E(G) → Bool`: opening additional edges preserves
connectedness of the spanning open subgraph. -/
theorem isUpperSet_connEvent (G : Graph α β) : IsUpperSet G.connEvent := by
  intro ω₁ ω₂ hle hconn
  rw [mem_connEvent_iff, connected_iff_forall_reachable] at hconn ⊢
  refine ⟨hconn.1, fun x y hx hy ↦ ?_⟩
  exact (hconn.2 hx hy).mono (G.openSubgraph_mono hle)

theorem connEvent_eq_empty_of_not_connected {G : Graph α β} (hG : ¬ G.Connected) :
    G.connEvent = ∅ := by
  ext ω
  simp only [mem_connEvent_iff, Set.mem_empty_iff_false, iff_false]
  intro hω
  apply hG
  rw [connected_iff_forall_reachable] at hω ⊢
  exact ⟨hω.1, fun x y hx hy ↦ (hω.2 hx hy).mono (G.openSubgraph_le ω)⟩

theorem connEvent_eq_univ_of_vertexSet_eq_singleton {G : Graph α β} {x : α} (hV : V(G) = {x}) :
    G.connEvent = Set.univ := by
  ext ω
  simp only [mem_connEvent_iff, Set.mem_univ, iff_true]
  exact connected_of_vertexSet_eq_singleton hV

/-- The all-terminal network reliability measure on `E(G) → Bool` under independent edge survival
probabilities `p : E(G) → unitInterval`. -/
noncomputable def allTerminalReliabilityMeasure (G : Graph α β) (p : E(G) → unitInterval) : ℝ≥0∞ :=
  ProbabilityTheory.bernoulliProdMeasure p G.connEvent

/-- The all-terminal network reliability polynomial $\mathcal{R}_G(p)$ of a finite multigraph
`G : Graph α β` with edge survival probabilities `p : E(G) → ℝ`. -/
noncomputable def allTerminalReliability (G : Graph α β) [Fintype E(G)] (p : E(G) → ℝ) : ℝ :=
  ProbabilityTheory.multilinearExt G.connEvent p

theorem allTerminalReliability_def (G : Graph α β) [Fintype E(G)] (p : E(G) → ℝ) :
    G.allTerminalReliability p = ProbabilityTheory.multilinearExt G.connEvent p := rfl

/-- On `[0, 1]^{E(G)}`, `G.allTerminalReliability` equals the real probability of `G.connEvent`
under `ProbabilityTheory.bernoulliProdMeasure`. -/
theorem allTerminalReliability_coe_eq_measure_real (G : Graph α β) [Fintype E(G)]
    (p : E(G) → unitInterval) :
    G.allTerminalReliability (fun e ↦ (p e : ℝ)) =
      (ProbabilityTheory.bernoulliProdMeasure p).real G.connEvent :=
  multilinearExt_coe_eq_bernoulliProdMeasure_real p G.connEvent

/-- Subset-sum expansion of `G.allTerminalReliability p` over connected configurations `ω`. -/
theorem allTerminalReliability_eq_sum (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)]
    (p : E(G) → ℝ) :
    G.allTerminalReliability p =
      ∑ ω : E(G) → Bool,
        G.connEvent.indicator (fun ω ↦ ∏ e : E(G), if ω e then p e else 1 - p e) ω := by
  rw [allTerminalReliability_def, multilinearExt_def, tsum_fintype]

/-- Any disconnected graph has all-terminal reliability `0`. -/
theorem allTerminalReliability_eq_zero_of_not_connected {G : Graph α β} [Fintype E(G)]
    (hG : ¬ G.Connected) (p : E(G) → ℝ) :
    G.allTerminalReliability p = 0 := by
  rw [allTerminalReliability_def, connEvent_eq_empty_of_not_connected hG, multilinearExt_empty]

/-- Any single-vertex graph has all-terminal reliability `1`. -/
theorem allTerminalReliability_eq_one_of_vertexSet_eq_singleton {G : Graph α β} [Fintype E(G)]
    {x : α} (hV : V(G) = {x}) (p : E(G) → ℝ) :
    G.allTerminalReliability p = 1 := by
  rw [allTerminalReliability_def, connEvent_eq_univ_of_vertexSet_eq_singleton hV,
    multilinearExt_univ]

/-- Nonnegativity of `G.allTerminalReliability p` for `p : E(G) → [0, 1]`. -/
theorem allTerminalReliability_nonneg (G : Graph α β) [Fintype E(G)] {p : E(G) → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    0 ≤ G.allTerminalReliability p := by
  let u : E(G) → unitInterval := fun e ↦ ⟨p e, hp0 e, hp1 e⟩
  have heq : p = fun e ↦ (u e : ℝ) := rfl
  rw [heq, allTerminalReliability_coe_eq_measure_real]
  exact MeasureTheory.measureReal_nonneg

/-- Upper bound `G.allTerminalReliability p ≤ 1` for `p : E(G) → [0, 1]`. -/
theorem allTerminalReliability_le_one (G : Graph α β) [Fintype E(G)] {p : E(G) → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    G.allTerminalReliability p ≤ 1 := by
  let u : E(G) → unitInterval := fun e ↦ ⟨p e, hp0 e, hp1 e⟩
  have heq : p = fun e ↦ (u e : ℝ) := rfl
  rw [heq, allTerminalReliability_coe_eq_measure_real]
  exact MeasureTheory.measureReal_le_one

private lemma multilinearExt_updateCoordReal_eq_affine {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (x : ι → ℝ) (i : ι) (r : ℝ) :
    multilinearExt A (updateCoordReal x i r) =
      (1 - r) * multilinearExt A (updateCoordReal x i 0) +
        r * multilinearExt A (updateCoordReal x i 1) := by
  classical
  simp only [multilinearExt_def, tsum_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        (∏ j ∈ Finset.univ.erase i,
          if ω j then updateCoordReal x i r j else 1 - updateCoordReal x i r j) =
        ∏ j ∈ Finset.univ.erase i, if ω j then x j else 1 - x j :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [updateCoordReal_def, (Finset.mem_erase.mp hj).1]
    have hrest0 :
        (∏ j ∈ Finset.univ.erase i,
          if ω j then updateCoordReal x i 0 j else 1 - updateCoordReal x i 0 j) =
        ∏ j ∈ Finset.univ.erase i, if ω j then x j else 1 - x j :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [updateCoordReal_def, (Finset.mem_erase.mp hj).1]
    have hrest1 :
        (∏ j ∈ Finset.univ.erase i,
          if ω j then updateCoordReal x i 1 j else 1 - updateCoordReal x i 1 j) =
        ∏ j ∈ Finset.univ.erase i, if ω j then x j else 1 - x j :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [updateCoordReal_def, (Finset.mem_erase.mp hj).1]
    rw [hrest, hrest0, hrest1]
    cases ω i <;> simp
  · simp [Set.indicator_of_notMem hω]

private lemma multilinearExt_updateCoordReal_mono_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (u : ι → unitInterval) (i : ι)
    {s t : ℝ} (hst : s ≤ t) :
    multilinearExt A (updateCoordReal (fun j ↦ (u j : ℝ)) i s) ≤
      multilinearExt A (updateCoordReal (fun j ↦ (u j : ℝ)) i t) := by
  classical
  let x : ι → ℝ := fun j ↦ (u j : ℝ)
  let c₀ : ℝ := multilinearExt A (updateCoordReal x i 0)
  let c₁ : ℝ := multilinearExt A (updateCoordReal x i 1)
  have h01 : c₀ ≤ c₁ := by
    have hd1 : deriv (fun r : ℝ ↦ multilinearExt A (updateCoordReal x i r)) 0 =
        (bernoulliProdMeasure u).real (pivotalSet A i) := by
      have h1 := hasDerivAt_multilinearExt_updateCoordReal_of_isUpperSet hA x i 0
      rw [multilinearExt_coe_eq_bernoulliProdMeasure_real] at h1
      exact h1.deriv
    have hd2 : deriv (fun r : ℝ ↦ (1 - r) * c₀ + r * c₁) 0 = c₁ - c₀ := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * c₀ + r * c₁) (-1 * c₀ + 1 * c₁) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const c₀).add
          ((hasDerivAt_id (0 : ℝ)).mul_const c₁) using 1
        ext r; simp
      rw [hlin.deriv]
      ring
    have heq_fn : (fun r : ℝ ↦ multilinearExt A (updateCoordReal x i r)) =
        fun r : ℝ ↦ (1 - r) * c₀ + r * c₁ :=
      funext (multilinearExt_updateCoordReal_eq_affine A x i)
    rw [heq_fn, hd2] at hd1
    have hnonneg : 0 ≤ (bernoulliProdMeasure u).real (pivotalSet A i) :=
      MeasureTheory.measureReal_nonneg
    linarith
  rw [multilinearExt_updateCoordReal_eq_affine A x i s,
    multilinearExt_updateCoordReal_eq_affine A x i t]
  change (1 - s) * c₀ + s * c₁ ≤ (1 - t) * c₀ + t * c₁
  nlinarith

/-- Coordinatewise monotonicity of `G.allTerminalReliability p` on `[0, 1]^{E(G)}`: increasing edge
survival probabilities never decreases all-terminal reliability. -/
theorem allTerminalReliability_mono (G : Graph α β) [Fintype E(G)] {p₁ p₂ : E(G) → ℝ}
    (hp₁ : ∀ e, 0 ≤ p₁ e) (hp₂ : ∀ e, p₂ e ≤ 1) (hle : ∀ e, p₁ e ≤ p₂ e) :
    G.allTerminalReliability p₁ ≤ G.allTerminalReliability p₂ := by
  classical
  let blend : Finset E(G) → E(G) → ℝ := fun S e ↦ if e ∈ S then p₂ e else p₁ e
  have hmem : ∀ (S : Finset E(G)) (e : E(G)), blend S e ∈ Set.Icc (0 : ℝ) 1 := by
    intro S e
    dsimp only [blend]
    split_ifs
    · exact ⟨(hp₁ e).trans (hle e), hp₂ e⟩
    · exact ⟨hp₁ e, (hle e).trans (hp₂ e)⟩
  have hind : ∀ S : Finset E(G),
      multilinearExt G.connEvent (blend ∅) ≤ multilinearExt G.connEvent (blend S) := by
    intro S
    induction S using Finset.induction with
    | empty => exact le_rfl
    | @insert a S ha ih =>
      refine ih.trans ?_
      let u : E(G) → unitInterval := fun e ↦ ⟨blend S e, (hmem S e).1, (hmem S e).2⟩
      have hS_eq : blend S = updateCoordReal (fun e ↦ (u e : ℝ)) a (p₁ a) := by
        ext e
        by_cases hea : e = a
        · subst hea; simp [u, blend, ha]
        · simp [u, blend, hea, updateCoordReal_def]
      have hins_eq : blend (insert a S) = updateCoordReal (fun e ↦ (u e : ℝ)) a (p₂ a) := by
        ext e
        by_cases hea : e = a
        · subst hea; simp [u, blend]
        · simp [u, blend, hea, updateCoordReal_def]
      rw [hS_eq, hins_eq]
      exact multilinearExt_updateCoordReal_mono_of_isUpperSet G.isUpperSet_connEvent u a (hle a)
  have h0 : blend ∅ = p₁ := by ext e; simp [blend]
  have huniv : blend Finset.univ = p₂ := by ext e; simp [blend]
  rw [allTerminalReliability_def, allTerminalReliability_def, ← h0, ← huniv]
  exact hind Finset.univ

/-- A single non-loop edge `e` between distinct vertices `u ≠ v` has all-terminal reliability
equal to `p ⟨e, _⟩`. -/
theorem allTerminalReliability_banana_singleton {u v : α} (huv : u ≠ v) (e : β)
    [Fintype E(Graph.banana u v ({e} : Set β))]
    (p : E(Graph.banana u v ({e} : Set β)) → ℝ) :
    (Graph.banana u v ({e} : Set β)).allTerminalReliability p =
      p (⟨e, by simp⟩ : E(Graph.banana u v ({e} : Set β))) := by
  let G : Graph α β := Graph.banana u v {e}
  let : DecidableEq E(G) := Classical.decEq _
  let e₀ : E(G) := ⟨e, by simp [G]⟩
  have huniq : ∀ e' : E(G), e' = e₀ := fun ⟨b, hb⟩ ↦ by
    have hb' : b = e := by simpa [G] using hb
    subst hb'; rfl
  rw [allTerminalReliability_eq_sum]
  have hconn_iff : ∀ ω : E(G) → Bool, ω ∈ G.connEvent ↔ ω e₀ = true := by
    intro ω
    rw [mem_connEvent_iff, connected_iff_forall_reachable]
    refine ⟨fun ⟨_, hreach⟩ ↦ ?_, fun htrue ↦ ?_⟩
    · have hu : u ∈ V(G.openSubgraph ω) := by simp [G]
      have hv : v ∈ V(G.openSubgraph ω) := by simp [G]
      refine (hreach hu hv).elim fun w ↦ ?_
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ z _ f hlink _ =>
        rw [openSubgraph_isLink_iff] at hlink
        rcases hlink.2 with ⟨hfG, hfω⟩
        rwa [huniq ⟨f, hfG⟩] at hfω
    · refine ⟨⟨u, by simp [G]⟩, fun x y hx hy ↦ ?_⟩
      have hx' : x = u ∨ x = v := by simpa [G] using hx
      have hy' : y = u ∨ y = v := by simpa [G] using hy
      have hlink_uv : (G.openSubgraph ω).IsLink e u v := by
        rw [openSubgraph_isLink_iff]
        exact ⟨by simp [G], ⟨by simp [G], htrue⟩⟩
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact Reachable.refl hx
      · exact hlink_uv.reachable
      · exact hlink_uv.symm.reachable
      · exact Reachable.refl hx
  rw [Fintype.sum_eq_single (fun _ ↦ true) fun ω hω ↦ ?_]
  · have hmem : (fun _ : E(G) ↦ true) ∈ G.connEvent := (hconn_iff _).mpr rfl
    rw [Set.indicator_of_mem hmem, Fintype.prod_eq_single e₀ (fun e' _ ↦ absurd (huniq e') ‹_›)]
    simp [e₀]
  · have hnot : ω ∉ G.connEvent := by
      rw [hconn_iff]
      intro htrue
      apply hω
      ext e'
      rw [huniq e', htrue]
    rw [Set.indicator_of_notMem hnot]

/-- Isomorphism invariance of all-terminal network reliability: if `φ : G ≃g H`, then
$\mathcal{R}_G(p \circ \varphi_E) = \mathcal{R}_H(p)$. -/
theorem Iso.allTerminalReliability_eq {α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    [Fintype E(G)] [Fintype E(H)] (φ : G.Iso H) (p : E(H) → ℝ) :
    G.allTerminalReliability (fun e ↦ p (φ.edgeEquiv e)) = H.allTerminalReliability p := by
  let : DecidableEq E(G) := Classical.decEq _
  let : DecidableEq E(H) := Classical.decEq _
  let eConf : (E(G) → Bool) ≃ (E(H) → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) φ.edgeEquiv
  have hconn : ∀ ω : E(G) → Bool, ω ∈ G.connEvent ↔ eConf ω ∈ H.connEvent := by
    intro ω
    rw [mem_connEvent_iff, mem_connEvent_iff, connected_iff_forall_reachable,
      connected_iff_forall_reachable]
    refine ⟨fun ⟨⟨x₀, hx₀⟩, hreach⟩ ↦ ⟨⟨φ.vertexEquiv ⟨x₀, hx₀⟩,
        (φ.vertexEquiv ⟨x₀, hx₀⟩).property⟩, ?_⟩,
      fun ⟨⟨y₀, hy₀⟩, hreach⟩ ↦
        ⟨⟨φ.vertexEquiv.symm ⟨y₀, hy₀⟩, (φ.vertexEquiv.symm ⟨y₀, hy₀⟩).property⟩, ?_⟩⟩
    · intro y₁ y₂ hy₁ hy₂
      have mapWalkG : ∀ {a b : α}, (G.openSubgraph ω).Walk a b →
          ∀ {ha : a ∈ V(G)} {hb : b ∈ V(G)},
            (H.openSubgraph (eConf ω)).Reachable
              (φ.vertexEquiv ⟨a, ha⟩) (φ.vertexEquiv ⟨b, hb⟩) := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact Reachable.refl (φ.vertexEquiv ⟨_, ha⟩).property
        | @cons u z v f hlink _ ih =>
          intro _ hb
          rw [openSubgraph_isLink_iff] at hlink
          rcases hlink with ⟨hGlink, hfG, hfω⟩
          have hHlink : (H.openSubgraph (eConf ω)).IsLink (φ.edgeEquiv ⟨f, hfG⟩)
              (φ.vertexEquiv ⟨u, hGlink.left_mem⟩) (φ.vertexEquiv ⟨z, hGlink.right_mem⟩) := by
            rw [openSubgraph_isLink_iff]
            refine ⟨φ.map_isLink hGlink, (φ.edgeEquiv ⟨f, hfG⟩).property, ?_⟩
            simpa [eConf] using hfω
          exact hHlink.reachable.trans (ih (ha := hGlink.right_mem) (hb := hb))
      have hx₁ : (φ.vertexEquiv.symm ⟨y₁, hy₁⟩ : α) ∈ V(G) :=
        (φ.vertexEquiv.symm ⟨y₁, hy₁⟩).property
      have hx₂ : (φ.vertexEquiv.symm ⟨y₂, hy₂⟩ : α) ∈ V(G) :=
        (φ.vertexEquiv.symm ⟨y₂, hy₂⟩).property
      refine (hreach hx₁ hx₂).elim fun w ↦ ?_
      have h1 : (φ.vertexEquiv ⟨_, hx₁⟩ : α') = y₁ :=
        congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨y₁, hy₁⟩)
      have h2 : (φ.vertexEquiv ⟨_, hx₂⟩ : α') = y₂ :=
        congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨y₂, hy₂⟩)
      rw [← h1, ← h2]
      exact mapWalkG w
    · intro x₁ x₂ hx₁ hx₂
      have mapWalkH : ∀ {a b : α'}, (H.openSubgraph (eConf ω)).Walk a b →
          ∀ {ha : a ∈ V(H)} {hb : b ∈ V(H)},
            (G.openSubgraph ω).Reachable
              (φ.vertexEquiv.symm ⟨a, ha⟩) (φ.vertexEquiv.symm ⟨b, hb⟩) := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact Reachable.refl (φ.vertexEquiv.symm ⟨_, ha⟩).property
        | @cons u z v f hlink _ ih =>
          intro _ hb
          rw [openSubgraph_isLink_iff] at hlink
          rcases hlink with ⟨hHlink, hfH, hfω⟩
          have hGlink0 : G.IsLink (φ.edgeEquiv.symm ⟨f, hfH⟩)
              (φ.vertexEquiv.symm ⟨u, hHlink.left_mem⟩)
              (φ.vertexEquiv.symm ⟨z, hHlink.right_mem⟩) :=
            (φ.map_isLink_iff _ _ _).mp (by simpa using hHlink)
          have hGlink : (G.openSubgraph ω).IsLink (φ.edgeEquiv.symm ⟨f, hfH⟩)
              (φ.vertexEquiv.symm ⟨u, hHlink.left_mem⟩)
              (φ.vertexEquiv.symm ⟨z, hHlink.right_mem⟩) := by
            rw [openSubgraph_isLink_iff]
            refine ⟨hGlink0, (φ.edgeEquiv.symm ⟨f, hfH⟩).property, ?_⟩
            have hω' : eConf ω ⟨f, hfH⟩ = true := hfω
            simpa [eConf] using hω'
          exact hGlink.reachable.trans (ih (ha := hHlink.right_mem) (hb := hb))
      refine (hreach (φ.vertexEquiv ⟨x₁, hx₁⟩).property
          (φ.vertexEquiv ⟨x₂, hx₂⟩).property).elim fun w ↦ ?_
      have h1 : (φ.vertexEquiv.symm (φ.vertexEquiv ⟨x₁, hx₁⟩) : α) = x₁ :=
        congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨x₁, hx₁⟩)
      have h2 : (φ.vertexEquiv.symm (φ.vertexEquiv ⟨x₂, hx₂⟩) : α) = x₂ :=
        congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨x₂, hx₂⟩)
      rw [← h1, ← h2]
      exact mapWalkH w
  rw [allTerminalReliability_eq_sum, allTerminalReliability_eq_sum]
  refine Fintype.sum_bijective eConf eConf.bijective _ _ fun ω ↦ ?_
  by_cases hω : ω ∈ G.connEvent
  · have hω' : eConf ω ∈ H.connEvent := (hconn ω).mp hω
    rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
    refine Fintype.prod_bijective φ.edgeEquiv φ.edgeEquiv.bijective _ _ fun e ↦ ?_
    have hev : eConf ω (φ.edgeEquiv e) = ω e := by simp [eConf]
    rw [hev]
  · have hω' : eConf ω ∉ H.connEvent := mt (hconn ω).mpr hω
    rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']

end AllTerminalReliability

/-! ### 2. Satyanarayana–Wood Parallel and Series Reliability-Preserving Reductions -/

section SatyanarayanaWood

variable {α β : Type*}

/-- Parallel-reduction edge reliability $1 - (1 - p_1)(1 - p_2)$. -/
def parallelReductionProb (p₁ p₂ : ℝ) : ℝ :=
  1 - (1 - p₁) * (1 - p₂)

/-- Series-reduction conditional edge reliability $\frac{p_1 p_2}{1 - (1 - p_1)(1 - p_2)}$,
guarded to `0` when $1 - (1 - p_1)(1 - p_2) = 0$. -/
noncomputable def seriesReductionProb (p₁ p₂ : ℝ) : ℝ :=
  if 1 - (1 - p₁) * (1 - p₂) = 0 then 0 else (p₁ * p₂) / (1 - (1 - p₁) * (1 - p₂))

theorem parallelReductionProb_def (p₁ p₂ : ℝ) :
    parallelReductionProb p₁ p₂ = 1 - (1 - p₁) * (1 - p₂) := rfl

theorem seriesReductionProb_def (p₁ p₂ : ℝ) :
    seriesReductionProb p₁ p₂ =
      if 1 - (1 - p₁) * (1 - p₂) = 0 then 0 else (p₁ * p₂) / (1 - (1 - p₁) * (1 - p₂)) := rfl

theorem parallelReductionProb_eq_add_sub_mul (p₁ p₂ : ℝ) :
    parallelReductionProb p₁ p₂ = p₁ + p₂ - p₁ * p₂ := by
  rw [parallelReductionProb_def]; ring

theorem parallelReductionProb_mem_Icc {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1)
    (hp₂ : p₂ ∈ Set.Icc 0 1) :
    parallelReductionProb p₁ p₂ ∈ Set.Icc 0 1 := by
  rw [parallelReductionProb_def]
  constructor
  · nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  · nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]

theorem parallelReductionProb_eq_zero_iff {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1)
    (hp₂ : p₂ ∈ Set.Icc 0 1) :
    parallelReductionProb p₁ p₂ = 0 ↔ p₁ = 0 ∧ p₂ = 0 := by
  rw [parallelReductionProb_def]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ring⟩
  have hprod : (1 - p₁) * (1 - p₂) = 1 := by linarith
  have h1_le : 1 - p₁ ≤ 1 := by linarith [hp₁.1]
  have h2_le : 1 - p₂ ≤ 1 := by linarith [hp₂.1]
  have h1_ge : 0 ≤ 1 - p₁ := by linarith [hp₁.2]
  have h2_ge : 0 ≤ 1 - p₂ := by linarith [hp₂.2]
  constructor <;> nlinarith

theorem seriesReductionProb_mul_parallelReductionProb {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) :
    seriesReductionProb p₁ p₂ * parallelReductionProb p₁ p₂ = p₁ * p₂ := by
  rw [seriesReductionProb_def, parallelReductionProb_def]
  split_ifs with h0
  · obtain ⟨h1, h2⟩ := (parallelReductionProb_eq_zero_iff hp₁ hp₂).mp h0
    rw [h1, h2]; ring
  · exact div_mul_cancel₀ _ h0

theorem seriesReductionProb_mem_Icc {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) :
    seriesReductionProb p₁ p₂ ∈ Set.Icc 0 1 := by
  rw [seriesReductionProb_def]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpar := parallelReductionProb_mem_Icc hp₁ hp₂
    rw [parallelReductionProb_def] at hpar
    have hpos : 0 < 1 - (1 - p₁) * (1 - p₂) := lt_of_le_of_ne hpar.1 (Ne.symm h0)
    refine ⟨div_nonneg (mul_nonneg hp₁.1 hp₂.1) hpos.le, (div_le_one hpos).mpr ?_⟩
    nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]

private noncomputable def splitTwoEdgesConfig [DecidableEq β] {E : Set β} {e₁ e₂ : β}
    (ω₀ : ({e : β // e ∈ E \ {e₁, e₂}}) → Bool) (b₁ b₂ : Bool) (e : β) : Bool :=
  if e = e₁ then b₁
  else if e = e₂ then b₂
  else @dite Bool (e ∈ E \ {e₁, e₂}) (Classical.propDecidable _)
    (fun he ↦ ω₀ ⟨e, he⟩) (fun _ ↦ false)

private noncomputable def splitOneEdgeConfig [DecidableEq β] {E₀ : Set β} (e₀ : β)
    (ω₀ : E₀ → Bool) (b₀ : Bool) (e : β) : Bool :=
  if e = e₀ then b₀
  else @dite Bool (e ∈ E₀) (Classical.propDecidable _) (fun he ↦ ω₀ ⟨e, he⟩) (fun _ ↦ false)

@[instance_reducible]
private def fintypeDiffTwo [DecidableEq β] (E : Set β) [Fintype E] (e₁ e₂ : β) :
    Fintype {e : β // e ∈ E \ {e₁, e₂}} :=
  Fintype.ofEquiv {e : E // (e : β) ≠ e₁ ∧ (e : β) ≠ e₂}
    { toFun := fun e ↦ ⟨e.val.val, ⟨e.val.property, by simp [e.property.1, e.property.2]⟩⟩
      invFun := fun e ↦ ⟨⟨e.val, ((Set.mem_sdiff _).mp e.property).1⟩, by
        have h := ((Set.mem_sdiff _).mp e.property).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma allTerminalReliability_splitTwoEdges [DecidableEq β] (G : Graph α β) [Fintype E(G)]
    {e₁ e₂ : β} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G)) (hne : e₁ ≠ e₂)
    [Fintype ({e : β // e ∈ E(G) \ {e₁, e₂}})] (p : E(G) → ℝ) :
    G.allTerminalReliability p =
      ∑ ω₀ : ({e : β // e ∈ E(G) \ {e₁, e₂}}) → Bool,
        (∏ e : ({e : β // e ∈ E(G) \ {e₁, e₂}}),
          if ω₀ e then p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩
          else 1 - p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩) *
        (∑ b₁ : Bool, ∑ b₂ : Bool,
          G.connEvent.indicator
            (fun _ ↦ (if b₁ then p ⟨e₁, he₁⟩ else 1 - p ⟨e₁, he₁⟩) *
              (if b₂ then p ⟨e₂, he₂⟩ else 1 - p ⟨e₂, he₂⟩))
            (fun e ↦ splitTwoEdgesConfig ω₀ b₁ b₂ e)) := by
  let : DecidableEq E(G) := Classical.decEq _
  let E₀ := {e : β // e ∈ E(G) \ {e₁, e₂}}
  let mk : (E₀ → Bool) → Bool → Bool → (E(G) → Bool) :=
    fun ω₀ b₁ b₂ e ↦ splitTwoEdgesConfig ω₀ b₁ b₂ e
  rw [allTerminalReliability_eq_sum]
  have hprod_split : ∀ (ω₀ : E₀ → Bool) (b₁ b₂ : Bool),
      (∏ e : E(G), if mk ω₀ b₁ b₂ e then p e else 1 - p e) =
        (∏ e : E₀, if ω₀ e then p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩
          else 1 - p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩) *
          ((if b₁ then p ⟨e₁, he₁⟩ else 1 - p ⟨e₁, he₁⟩) *
           (if b₂ then p ⟨e₂, he₂⟩ else 1 - p ⟨e₂, he₂⟩)) := by
    intro ω₀ b₁ b₂
    let e₁' : E(G) := ⟨e₁, he₁⟩
    let e₂' : E(G) := ⟨e₂, he₂⟩
    have hne' : e₂' ≠ e₁' := fun h ↦ hne (congrArg Subtype.val h).symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₁'),
      ← Finset.mul_prod_erase (Finset.univ.erase e₁') _
        (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)]
    have hv1 : (if mk ω₀ b₁ b₂ e₁' then p e₁' else 1 - p e₁') =
        if b₁ then p e₁' else 1 - p e₁' := by simp [mk, splitTwoEdgesConfig, e₁']
    have hv2 : (if mk ω₀ b₁ b₂ e₂' then p e₂' else 1 - p e₂') =
        if b₂ then p e₂' else 1 - p e₂' := by simp [mk, splitTwoEdgesConfig, e₂', hne.symm]
    rw [hv1, hv2, ← mul_assoc,
      mul_comm ((if b₁ then p e₁' else 1 - p e₁') * (if b₂ then p e₂' else 1 - p e₂'))]
    congr 1
    refine Finset.prod_bij (fun e he ↦ ⟨e.val, ⟨e.property, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ he.2 (Subtype.ext h), fun h ↦ he.1 (Subtype.ext h)⟩⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro e₀ _
      refine ⟨⟨e₀.val, ((Set.mem_sdiff _).mp e₀.property).1⟩, ?_, Subtype.ext rfl⟩
      have hnot := ((Set.mem_sdiff _).mp e₀.property).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      simp [Finset.mem_erase, Subtype.ext_iff, e₁', e₂', hnot.1, hnot.2]
    · intro e he
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      have h1 : e.val ≠ e₁ := fun h ↦ he.2 (Subtype.ext h)
      have h2 : e.val ≠ e₂ := fun h ↦ he.1 (Subtype.ext h)
      simp [mk, splitTwoEdgesConfig, h1, h2]
  have hsum_bij :
      (∑ ω : E(G) → Bool,
        G.connEvent.indicator (fun ω ↦ ∏ e : E(G), if ω e then p e else 1 - p e) ω) =
      ∑ x : (E₀ → Bool) × Bool × Bool,
        G.connEvent.indicator (fun ω ↦ ∏ e : E(G), if ω e then p e else 1 - p e)
          (mk x.1 x.2.1 x.2.2) := by
    symm
    refine Fintype.sum_bijective (fun x : (E₀ → Bool) × Bool × Bool ↦ mk x.1 x.2.1 x.2.2)
      ?_ _ _ fun _ ↦ rfl
    refine ⟨fun x y hxy ↦ ?_, fun ω ↦ ?_⟩
    · have hb1 : x.2.1 = y.2.1 := by
        have h1 := congrFun hxy ⟨e₁, he₁⟩
        simpa [mk, splitTwoEdgesConfig] using h1
      have hb2 : x.2.2 = y.2.2 := by
        have h2 := congrFun hxy ⟨e₂, he₂⟩
        simpa [mk, splitTwoEdgesConfig, hne.symm] using h2
      have h0 : x.1 = y.1 := by
        ext e₀
        have hnot := ((Set.mem_sdiff _).mp e₀.property).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        have h3 := congrFun hxy ⟨e₀.val, ((Set.mem_sdiff _).mp e₀.property).1⟩
        simpa [mk, splitTwoEdgesConfig, hnot.1, hnot.2, e₀.property] using h3
      exact Prod.ext h0 (Prod.ext hb1 hb2)
    · refine ⟨(fun e₀ ↦ ω ⟨e₀.val,
        ((Set.mem_sdiff _).mp e₀.property).1⟩, ω ⟨e₁, he₁⟩, ω ⟨e₂, he₂⟩), ?_⟩
      ext ⟨e, he⟩
      by_cases h1 : e = e₁
      · subst e; simp [mk, splitTwoEdgesConfig]
      · by_cases h2 : e = e₂
        · subst e; simp [mk, splitTwoEdgesConfig, h1]
        · simp [mk, splitTwoEdgesConfig, h1, h2]
  rw [hsum_bij, Fintype.sum_prod_type]
  congr 1
  funext ω₀
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  by_cases hmem : mk ω₀ b₁ b₂ ∈ G.connEvent
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hprod_split]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

private lemma allTerminalReliability_splitOneEdge [DecidableEq β] (G : Graph α β) [Fintype E(G)]
    {e₀ : β} {E₀ : Set β} (he₀ : e₀ ∉ E₀) (hE : E(G) = insert e₀ E₀)
    [Fintype E₀] (p : E(G) → ℝ) :
    G.allTerminalReliability p =
      ∑ ω₀ : E₀ → Bool,
        (∏ e : E₀, if ω₀ e then p ⟨e, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩
          else 1 - p ⟨e, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩) *
        (∑ b₀ : Bool,
          G.connEvent.indicator
            (fun _ ↦ if b₀ then p ⟨e₀, by rw [hE]; exact Set.mem_insert e₀ E₀⟩
              else 1 - p ⟨e₀, by rw [hE]; exact Set.mem_insert e₀ E₀⟩)
            (fun e ↦ splitOneEdgeConfig e₀ ω₀ b₀ e)) := by
  let : DecidableEq E(G) := Classical.decEq _
  let e₀' : E(G) := ⟨e₀, by rw [hE]; exact Set.mem_insert e₀ E₀⟩
  let mk' : (E₀ → Bool) → Bool → (E(G) → Bool) :=
    fun ω₀ b₀ e ↦ splitOneEdgeConfig e₀ ω₀ b₀ e
  rw [allTerminalReliability_eq_sum]
  have hprod_split : ∀ (ω₀ : E₀ → Bool) (b₀ : Bool),
      (∏ e : E(G), if mk' ω₀ b₀ e then p e else 1 - p e) =
        (∏ e : E₀, if ω₀ e then p ⟨e, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩
          else 1 - p ⟨e, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩) *
        (if b₀ then p e₀' else 1 - p e₀') := by
    intro ω₀ b₀
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀')]
    have hv0 : (if mk' ω₀ b₀ e₀' then p e₀' else 1 - p e₀') =
        if b₀ then p e₀' else 1 - p e₀' := by simp [mk', splitOneEdgeConfig, e₀']
    rw [hv0, mul_comm (if b₀ then _ else _)]
    congr 1
    refine Finset.prod_bij (fun e he ↦ ⟨e.val, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      have hm : e.val ∈ insert e₀ E₀ := by rw [← hE]; exact e.property
      exact (Set.mem_insert_iff.mp hm).resolve_left (fun h ↦ he (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro e _
      refine ⟨⟨e.val, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩, ?_, Subtype.ext rfl⟩
      have hne' : e.val ≠ e₀ := fun h ↦ he₀ (h ▸ e.property)
      simp [Finset.mem_erase, Subtype.ext_iff, e₀', hne']
    · intro e he
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      have hne' : e.val ≠ e₀ := fun h ↦ he (Subtype.ext h)
      have hm : e.val ∈ E₀ := by
        have hm' : e.val ∈ insert e₀ E₀ := by rw [← hE]; exact e.property
        exact (Set.mem_insert_iff.mp hm').resolve_left hne'
      simp [mk', splitOneEdgeConfig, hne', hm]
  have hsum_bij :
      (∑ ω : E(G) → Bool,
        G.connEvent.indicator (fun ω ↦ ∏ e : E(G), if ω e then p e else 1 - p e) ω) =
      ∑ x : (E₀ → Bool) × Bool,
        G.connEvent.indicator (fun ω ↦ ∏ e : E(G), if ω e then p e else 1 - p e)
          (mk' x.1 x.2) := by
    symm
    refine Fintype.sum_bijective (fun x : (E₀ → Bool) × Bool ↦ mk' x.1 x.2) ?_ _ _ fun _ ↦ rfl
    refine ⟨fun x y hxy ↦ ?_, fun ω ↦ ?_⟩
    · have hb : x.2 = y.2 := by
        have h1 := congrFun hxy e₀'
        simpa [mk', splitOneEdgeConfig, e₀'] using h1
      have h0 : x.1 = y.1 := by
        ext e
        have hne' : e.val ≠ e₀ := fun h ↦ he₀ (h ▸ e.property)
        have h2 := congrFun hxy ⟨e.val, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩
        simpa [mk', splitOneEdgeConfig, hne', e.property] using h2
      exact Prod.ext h0 hb
    · refine ⟨(fun e ↦ ω ⟨e.val, by rw [hE]; exact Set.mem_insert_of_mem e₀ e.property⟩, ω e₀'), ?_⟩
      ext e
      by_cases h : e.val = e₀
      · have heq : e = e₀' := Subtype.ext h
        subst heq; simp [mk', splitOneEdgeConfig, e₀']
      · have hm : e.val ∈ E₀ := by
          have hm' : e.val ∈ insert e₀ E₀ := by rw [← hE]; exact e.property
          exact (Set.mem_insert_iff.mp hm').resolve_left h
        simp [mk', splitOneEdgeConfig, h, hm]
  rw [hsum_bij, Fintype.sum_prod_type]
  congr 1
  funext ω₀
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  by_cases hmem : mk' ω₀ b₀ ∈ G.connEvent
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hprod_split]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- **Satyanarayana–Wood parallel reduction**: if two distinct edges `e₁ ≠ e₂` in `G` have the
same endpoints `u, v`, then deleting `e₂` and replacing the reliability of `e₁` by
$1 - (1 - p(e_1))(1 - p(e_2))$ leaves all-terminal reliability unchanged. -/
theorem allTerminalReliability_deleteEdges_singleton_parallel (G : Graph α β) [Fintype E(G)]
    {e₁ e₂ : β} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G)) (hne : e₁ ≠ e₂) {u v : α}
    (hlink₁ : G.IsLink e₁ u v) (hlink₂ : G.IsLink e₂ u v)
    [Fintype E(G.deleteEdges ({e₂} : Set β))] (p : E(G) → ℝ) :
    G.allTerminalReliability p =
      (G.deleteEdges ({e₂} : Set β)).allTerminalReliability
        (fun e ↦ @ite ℝ ((e : β) = e₁) (Classical.propDecidable _)
          (parallelReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩))
          (p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩)) := by
  let : DecidableEq β := Classical.decEq _
  let G' := G.deleteEdges ({e₂} : Set β)
  let E₀ := {e : β // e ∈ E(G) \ {e₁, e₂}}
  let : Fintype E₀ := fintypeDiffTwo E(G) e₁ e₂
  let p' : E(G') → ℝ := fun e ↦
    @ite ℝ ((e : β) = e₁) (Classical.propDecidable _)
      (parallelReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩))
      (p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩)
  have he₁_notMem : e₁ ∉ E(G) \ {e₁, e₂} := fun h ↦ h.2 (Set.mem_insert e₁ {e₂})
  have hE' : E(G') = insert e₁ (E(G) \ {e₁, e₂}) := by
    ext e
    simp only [G', Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    by_cases h1 : e = e₁
    · subst e; simp [he₁, hne]
    · simp [h1]
  rw [allTerminalReliability_splitTwoEdges G he₁ he₂ hne p,
    allTerminalReliability_splitOneEdge G' he₁_notMem hE' p']
  congr 1
  funext ω₀
  have hprod_eq :
      (∏ e : E₀, if ω₀ e then p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩
        else 1 - p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩) =
      (∏ e : E₀, if ω₀ e then p' ⟨e, by rw [hE']; exact Set.mem_insert_of_mem e₁ e.property⟩
        else 1 - p' ⟨e, by rw [hE']; exact Set.mem_insert_of_mem e₁ e.property⟩) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hnot : e.val ≠ e₁ := fun h ↦ e.property.2 (by simp [h])
    simp [p', hnot]
  rw [hprod_eq]
  congr 1
  let ω₂ : Bool → Bool → (E(G) → Bool) := fun b₁ b₂ e ↦ splitTwoEdgesConfig ω₀ b₁ b₂ e
  let ω' : Bool → (E(G') → Bool) := fun b₀ e ↦ splitOneEdgeConfig e₁ ω₀ b₀ e
  have hconn_iff : ∀ (b₁ b₂ : Bool),
      ω₂ b₁ b₂ ∈ G.connEvent ↔ ω' (b₁ || b₂) ∈ G'.connEvent := by
    intro b₁ b₂
    rw [mem_connEvent_iff, mem_connEvent_iff, connected_iff_forall_reachable,
      connected_iff_forall_reachable]
    have hV : V(G.openSubgraph (ω₂ b₁ b₂)) = V(G'.openSubgraph (ω' (b₁ || b₂))) := rfl
    rw [hV]
    refine ⟨fun ⟨hneV, hreach⟩ ↦ ⟨hneV, fun x y hx hy ↦ ?_⟩,
      fun ⟨hneV, hreach⟩ ↦ ⟨hneV, fun x y hx hy ↦ ?_⟩⟩
    · refine (hreach hx hy).elim fun w ↦ ?_
      revert hx
      induction w with
      | nil => intro hx; exact Reachable.refl hx
      | @cons a c d f hlink _ ih =>
        intro _
        rw [openSubgraph_isLink_iff] at hlink
        rcases hlink with ⟨hGlink, hfG, hfω⟩
        by_cases hf1 : f = e₁
        · subst f
          have hb1 : b₁ = true := by simpa [ω₂, splitTwoEdgesConfig] using hfω
          have hadj : (G'.openSubgraph (ω' (b₁ || b₂))).IsLink e₁ a c := by
            rw [openSubgraph_isLink_iff]
            refine ⟨⟨hGlink, hne⟩, by rw [hE']; exact Set.mem_insert e₁ _, ?_⟩
            simp [ω', splitOneEdgeConfig, hb1]
          exact hadj.reachable.trans (ih hy hGlink.right_mem)
        · by_cases hf2 : f = e₂
          · subst f
            have hb2 : b₂ = true := by simpa [ω₂, splitTwoEdgesConfig, hf1] using hfω
            have hs : s(a, c) = s(u, v) := hGlink.isLink_iff_sym2_eq.mp hlink₂
            have hlink1_ac : G.IsLink e₁ a c := hlink₁.isLink_iff_sym2_eq.mpr hs.symm
            have hadj : (G'.openSubgraph (ω' (b₁ || b₂))).IsLink e₁ a c := by
              rw [openSubgraph_isLink_iff]
              refine ⟨⟨hlink1_ac, hne⟩, by rw [hE']; exact Set.mem_insert e₁ _, ?_⟩
              simp [ω', splitOneEdgeConfig, hb2]
            exact hadj.reachable.trans (ih hy hGlink.right_mem)
          · have hm : f ∈ E(G) \ {e₁, e₂} := ⟨hfG, by simp [hf1, hf2]⟩
            have hadj : (G'.openSubgraph (ω' (b₁ || b₂))).IsLink f a c := by
              rw [openSubgraph_isLink_iff]
              refine ⟨⟨hGlink, hf2⟩, by rw [hE']; exact Set.mem_insert_of_mem e₁ hm, ?_⟩
              have hfω' : ω₀ ⟨f, hm⟩ = true := by
                simpa [ω₂, splitTwoEdgesConfig, hf1, hf2, hm] using hfω
              simpa [ω', splitOneEdgeConfig, hf1, hm] using hfω'
            exact hadj.reachable.trans (ih hy hGlink.right_mem)
    · refine (hreach hx hy).elim fun w ↦ ?_
      revert hx
      induction w with
      | nil => intro hx; exact Reachable.refl hx
      | @cons a c d f hlink _ ih =>
        intro _
        rw [openSubgraph_isLink_iff] at hlink
        rcases hlink with ⟨⟨hGlink, hf2⟩, hfG', hfω⟩
        by_cases hf1 : f = e₁
        · subst f
          have hor : (b₁ || b₂) = true := by simpa [ω', splitOneEdgeConfig] using hfω
          rcases Bool.or_eq_true_iff.mp hor with hb1 | hb2
          · have hadj : (G.openSubgraph (ω₂ b₁ b₂)).IsLink e₁ a c := by
              rw [openSubgraph_isLink_iff]
              exact ⟨hGlink, he₁, by simp [ω₂, splitTwoEdgesConfig, hb1]⟩
            exact hadj.reachable.trans (ih hy hGlink.right_mem)
          · have hs : s(a, c) = s(u, v) := hGlink.isLink_iff_sym2_eq.mp hlink₁
            have hlink2_ac : G.IsLink e₂ a c := hlink₂.isLink_iff_sym2_eq.mpr hs.symm
            have hadj : (G.openSubgraph (ω₂ b₁ b₂)).IsLink e₂ a c := by
              rw [openSubgraph_isLink_iff]
              exact ⟨hlink2_ac, he₂, by simp [ω₂, splitTwoEdgesConfig, hne.symm, hb2]⟩
            exact hadj.reachable.trans (ih hy hGlink.right_mem)
        · have hm : f ∈ E(G) \ {e₁, e₂} := ⟨hGlink.edge_mem, by simp [hf1, hf2]⟩
          have hadj : (G.openSubgraph (ω₂ b₁ b₂)).IsLink f a c := by
            rw [openSubgraph_isLink_iff]
            refine ⟨hGlink, hGlink.edge_mem, ?_⟩
            have hfω' : ω₀ ⟨f, hm⟩ = true := by
              simpa [ω', splitOneEdgeConfig, hf1, hm] using hfω
            have hf2' : f ≠ e₂ := fun h ↦ hf2 (by simpa using h)
            simpa [ω₂, splitTwoEdgesConfig, hf1, hf2', hm] using hfω'
          exact hadj.reachable.trans (ih hy hGlink.right_mem)
  have hp'0 : p' ⟨e₁, by rw [hE']; exact Set.mem_insert e₁ _⟩ =
      parallelReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩) := by simp [p']
  by_cases hfalse : ω' false ∈ G'.connEvent
  · have htrue : ω' true ∈ G'.connEvent :=
      @isUpperSet_connEvent _ _ G' (ω' false) (ω' true)
        (fun e ↦ by dsimp [ω', splitOneEdgeConfig]; split_ifs <;> simp) hfalse
    have c11 : ω₂ true true ∈ G.connEvent := (hconn_iff true true).mpr htrue
    have c10 : ω₂ true false ∈ G.connEvent := (hconn_iff true false).mpr htrue
    have c01 : ω₂ false true ∈ G.connEvent := (hconn_iff false true).mpr htrue
    have c00 : ω₂ false false ∈ G.connEvent := (hconn_iff false false).mpr hfalse
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rw [Set.indicator_of_mem c11, Set.indicator_of_mem c10,
      Set.indicator_of_mem c01, Set.indicator_of_mem c00,
      Set.indicator_of_mem htrue, Set.indicator_of_mem hfalse]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · by_cases htrue : ω' true ∈ G'.connEvent
    · have c11 : ω₂ true true ∈ G.connEvent := (hconn_iff true true).mpr htrue
      have c10 : ω₂ true false ∈ G.connEvent := (hconn_iff true false).mpr htrue
      have c01 : ω₂ false true ∈ G.connEvent := (hconn_iff false true).mpr htrue
      have c00 : ω₂ false false ∉ G.connEvent :=
        mt (hconn_iff false false).mp hfalse
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      rw [Set.indicator_of_mem c11, Set.indicator_of_mem c10,
        Set.indicator_of_mem c01, Set.indicator_of_notMem c00,
        Set.indicator_of_mem htrue, Set.indicator_of_notMem hfalse]
      simp only [↓reduceIte, Bool.false_eq_true, hp'0, parallelReductionProb_def]
      ring
    · have c11 : ω₂ true true ∉ G.connEvent :=
        mt (hconn_iff true true).mp htrue
      have c10 : ω₂ true false ∉ G.connEvent :=
        mt (hconn_iff true false).mp htrue
      have c01 : ω₂ false true ∉ G.connEvent :=
        mt (hconn_iff false true).mp htrue
      have c00 : ω₂ false false ∉ G.connEvent :=
        mt (hconn_iff false false).mp hfalse
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      rw [Set.indicator_of_notMem c11, Set.indicator_of_notMem c10,
        Set.indicator_of_notMem c01, Set.indicator_of_notMem c00,
        Set.indicator_of_notMem htrue, Set.indicator_of_notMem hfalse]
      ring

private lemma series_proj_single [DecidableEq β] {G G' : Graph α β}
    {w u v : α} {e₁ e₂ e₀ : β} (hne : e₁ ≠ e₂) (he₀ : e₀ ∉ E(G)) (hwu : w ≠ u) (hwv : w ≠ v)
    (hlink₁ : G.IsLink e₁ w u) (hlink₂ : G.IsLink e₂ w v)
    (hdeg : ∀ e ∈ E(G), G.Inc e w → e = e₁ ∨ e = e₂)
    (hV' : V(G') = V(G) \ {w}) (hE' : E(G') = insert e₀ (E(G) \ {e₁, e₂}))
    (hlink' : ∀ e x y, G'.IsLink e x y ↔
      (e = e₀ ∧ s(x, y) = s(u, v)) ∨ (e ∈ E(G) \ {e₁, e₂} ∧ G.IsLink e x y))
    (ω₀ : ({e : β // e ∈ E(G) \ {e₁, e₂}}) → Bool)
    {b₁ b₂ : Bool} (hnot12 : ¬(b₁ = true ∧ b₂ = true))
    {x y : α} (hx : x ∈ V(G')) (hy : y ∈ V(G'))
    (p : (G.openSubgraph (fun e : E(G) ↦ splitTwoEdgesConfig ω₀ b₁ b₂ e)).Walk x y) :
    (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ false e)).Reachable x y := by
  have hw_not_G' : w ∉ V(G') := by rw [hV']; simp
  have hu_mem : u ∈ V(G') := by rw [hV']; exact ⟨hlink₁.right_mem, hwu.symm⟩
  have hv_mem : v ∈ V(G') := by rw [hV']; exact ⟨hlink₂.right_mem, hwv.symm⟩
  induction hn : p.length using Nat.strong_induction_on generalizing x y p with
  | ind n ih =>
    match p with
    | .nil => exact Reachable.refl hx
    | .cons (x := a) (y := c) (e := f) hlink rest =>
      rw [openSubgraph_isLink_iff] at hlink
      rcases hlink with ⟨hGlink, hfG, hfω⟩
      by_cases hf1 : f = e₁
      · subst f
        have hb1 : b₁ = true := by simpa [splitTwoEdgesConfig] using hfω
        have hb2 : b₂ = false := by cases b₂ <;> simp_all
        rcases hGlink.eq_and_eq_or_eq_and_eq hlink₁ with ⟨haw, _⟩ | ⟨hau, hcw⟩
        · exact absurd (haw ▸ hx) hw_not_G'
        · subst a c
          cases rest with
          | nil => exact absurd hy hw_not_G'
          | @cons _ z _ g hglink rest' =>
            rw [openSubgraph_isLink_iff] at hglink
            rcases hglink with ⟨hGglink, hgG, hgω⟩
            rcases hdeg g hgG hGglink.inc_left with rfl | rfl
            · rcases hGglink.eq_and_eq_or_eq_and_eq hlink₁ with ⟨_, hzu⟩ | ⟨hwu', _⟩
              · subst z
                exact ih rest'.length (by simp at hn; omega) hu_mem hy rest' rfl
              · exact absurd hwu' hwu
            · simp [splitTwoEdgesConfig, hne.symm, hb2] at hgω
      · by_cases hf2 : f = e₂
        · subst f
          have hb2 : b₂ = true := by simpa [splitTwoEdgesConfig, hf1] using hfω
          have hb1 : b₁ = false := by cases b₁ <;> simp_all
          rcases hGlink.eq_and_eq_or_eq_and_eq hlink₂ with ⟨haw, _⟩ | ⟨hav, hcw⟩
          · exact absurd (haw ▸ hx) hw_not_G'
          · subst a c
            cases rest with
            | nil => exact absurd hy hw_not_G'
            | @cons _ z _ g hglink rest' =>
              rw [openSubgraph_isLink_iff] at hglink
              rcases hglink with ⟨hGglink, hgG, hgω⟩
              rcases hdeg g hgG hGglink.inc_left with rfl | rfl
              · simp [splitTwoEdgesConfig, hb1] at hgω
              · rcases hGglink.eq_and_eq_or_eq_and_eq hlink₂ with ⟨_, hzv⟩ | ⟨hwv', _⟩
                · subst z
                  exact ih rest'.length (by simp at hn; omega) hv_mem hy rest' rfl
                · exact absurd hwv' hwv
        · have hc_ne : c ≠ w := fun hcw ↦ by
            subst c; rcases hdeg f hfG hGlink.inc_right with rfl | rfl <;> contradiction
          have hcG' : c ∈ V(G') := by rw [hV']; exact ⟨hGlink.right_mem, hc_ne⟩
          have hm : f ∈ E(G) \ {e₁, e₂} := ⟨hfG, by simp [hf1, hf2]⟩
          have hadj :
              (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ false e)).IsLink
                f a c := by
            rw [openSubgraph_isLink_iff]
            refine ⟨(hlink' f a c).mpr (Or.inr ⟨hm, hGlink⟩),
              by rw [hE']; exact Set.mem_insert_of_mem e₀ hm, ?_⟩
            have hfω' : ω₀ ⟨f, hm⟩ = true := by
              simpa [splitTwoEdgesConfig, hf1, hf2, hm] using hfω
            have hf0 : f ≠ e₀ := fun h ↦ he₀ (h ▸ hfG)
            simpa [splitOneEdgeConfig, hf0, hm] using hfω'
          exact hadj.reachable.trans
            (ih rest.length (by simp at hn; omega) hcG' hy rest rfl)

private lemma series_proj_both [DecidableEq β] {G G' : Graph α β}
    {w u v : α} {e₁ e₂ e₀ : β} (he₀ : e₀ ∉ E(G)) (hwu : w ≠ u) (hwv : w ≠ v)
    (hlink₁ : G.IsLink e₁ w u) (hlink₂ : G.IsLink e₂ w v)
    (hdeg : ∀ e ∈ E(G), G.Inc e w → e = e₁ ∨ e = e₂)
    (hV' : V(G') = V(G) \ {w}) (hE' : E(G') = insert e₀ (E(G) \ {e₁, e₂}))
    (hlink' : ∀ e x y, G'.IsLink e x y ↔
      (e = e₀ ∧ s(x, y) = s(u, v)) ∨ (e ∈ E(G) \ {e₁, e₂} ∧ G.IsLink e x y))
    (ω₀ : ({e : β // e ∈ E(G) \ {e₁, e₂}}) → Bool)
    {x y : α} (hx : x ∈ V(G')) (hy : y ∈ V(G'))
    (p : (G.openSubgraph (fun e : E(G) ↦ splitTwoEdgesConfig ω₀ true true e)).Walk x y) :
    (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).Reachable x y := by
  have hw_not_G' : w ∉ V(G') := by rw [hV']; simp
  have hu_mem : u ∈ V(G') := by rw [hV']; exact ⟨hlink₁.right_mem, hwu.symm⟩
  have hv_mem : v ∈ V(G') := by rw [hV']; exact ⟨hlink₂.right_mem, hwv.symm⟩
  have ne_w_of_G' : ∀ {z : α}, z ∈ V(G') → z ≠ w := fun hz ↦ (hV' ▸ hz).2
  induction hn : p.length using Nat.strong_induction_on generalizing x y p with
  | ind n ih =>
    match p with
    | .nil => exact Reachable.refl hx
    | .cons (x := a) (y := c) (e := f) hlink rest =>
      rw [openSubgraph_isLink_iff] at hlink
      rcases hlink with ⟨hGlink, hfG, hfω⟩
      by_cases hf12 : f = e₁ ∨ f = e₂
      · have ha_ne : a ≠ w := ne_w_of_G' hx
        have ha_uv : a = u ∨ a = v := by
          rcases hf12 with rfl | rfl
          · rcases hGlink.eq_and_eq_or_eq_and_eq hlink₁ with ⟨h, _⟩ | ⟨rfl, _⟩
            · exact absurd h ha_ne
            · exact Or.inl rfl
          · rcases hGlink.eq_and_eq_or_eq_and_eq hlink₂ with ⟨h, _⟩ | ⟨rfl, _⟩
            · exact absurd h ha_ne
            · exact Or.inr rfl
        have hc_w : c = w := by
          rcases hf12 with rfl | rfl
          · rcases hGlink.eq_and_eq_or_eq_and_eq hlink₁ with ⟨h, _⟩ | ⟨_, hcw⟩
            · exact absurd h ha_ne
            · exact hcw
          · rcases hGlink.eq_and_eq_or_eq_and_eq hlink₂ with ⟨h, _⟩ | ⟨_, hcw⟩
            · exact absurd h ha_ne
            · exact hcw
        subst c
        cases rest with
        | nil => exact absurd hy hw_not_G'
        | @cons _ z _ g hglink rest' =>
          rw [openSubgraph_isLink_iff] at hglink
          rcases hglink with ⟨hGglink, hgG, _⟩
          rcases hdeg g hgG hGglink.inc_left with rfl | rfl
          · have hzu : z = u := by
              rcases hGglink.eq_and_eq_or_eq_and_eq hlink₁ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hwu
            subst z
            have hadj_au :
                (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).Reachable
                  a u := by
              rcases ha_uv with ha_eq | ha_eq
              · rw [ha_eq]; exact Reachable.refl hu_mem
              · rw [ha_eq]
                have hl :
                    (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).IsLink
                      e₀ v u := by
                  rw [openSubgraph_isLink_iff]
                  refine ⟨(hlink' e₀ v u).mpr (Or.inl ⟨rfl, Sym2.eq_swap⟩),
                    by rw [hE']; exact Set.mem_insert e₀ _, by simp [splitOneEdgeConfig]⟩
                exact hl.reachable
            exact hadj_au.trans
              (ih rest'.length (by simp at hn; omega) hu_mem hy rest' rfl)
          · have hzv : z = v := by
              rcases hGglink.eq_and_eq_or_eq_and_eq hlink₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hwv
            subst z
            have hadj_av :
                (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).Reachable
                  a v := by
              rcases ha_uv with ha_eq | ha_eq
              · rw [ha_eq]
                have hl :
                    (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).IsLink
                      e₀ u v := by
                  rw [openSubgraph_isLink_iff]
                  refine ⟨(hlink' e₀ u v).mpr (Or.inl ⟨rfl, rfl⟩),
                    by rw [hE']; exact Set.mem_insert e₀ _, by simp [splitOneEdgeConfig]⟩
                exact hl.reachable
              · rw [ha_eq]; exact Reachable.refl hv_mem
            exact hadj_av.trans
              (ih rest'.length (by simp at hn; omega) hv_mem hy rest' rfl)
      · push Not at hf12
        have hc_ne : c ≠ w := fun hcw ↦ by
          subst c; rcases hdeg f hfG hGlink.inc_right with rfl | rfl <;> simp at hf12
        have hcG' : c ∈ V(G') := by rw [hV']; exact ⟨hGlink.right_mem, hc_ne⟩
        have hm : f ∈ E(G) \ {e₁, e₂} := ⟨hfG, by simp [hf12.1, hf12.2]⟩
        have hadj :
            (G'.openSubgraph (fun e : E(G') ↦ splitOneEdgeConfig e₀ ω₀ true e)).IsLink f a c := by
          rw [openSubgraph_isLink_iff]
          refine ⟨(hlink' f a c).mpr (Or.inr ⟨hm, hGlink⟩),
            by rw [hE']; exact Set.mem_insert_of_mem e₀ hm, ?_⟩
          have hfω' : ω₀ ⟨f, hm⟩ = true := by
            simpa [splitTwoEdgesConfig, hf12.1, hf12.2, hm] using hfω
          have hf0 : f ≠ e₀ := fun h ↦ he₀ (h ▸ hfG)
          simpa [splitOneEdgeConfig, hf0, hm] using hfω'
        exact hadj.reachable.trans
          (ih rest.length (by simp at hn; omega) hcG' hy rest rfl)

/-- **Satyanarayana–Wood series reduction**: if a vertex `w ∈ V(G)` is incident to exactly two
distinct non-loop edges `e₁ ≠ e₂` linking `w` to `u` and `v`, and `G'` replaces `w` and `{e₁, e₂}`
by a single edge `e₀ ∉ E(G)` linking `u` and `v`, then for `p(e₁), p(e₂) ∈ [0, 1]`,
$\mathcal{R}_G(p) = \bigl(1 - (1 - p(e_1))(1 - p(e_2))\bigr)\,\mathcal{R}_{G'}(p')$. -/
theorem allTerminalReliability_series_reduction (G G' : Graph α β) [Fintype E(G)] [Fintype E(G')]
    {w u v : α} {e₁ e₂ e₀ : β} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G)) (hne : e₁ ≠ e₂)
    (he₀ : e₀ ∉ E(G)) (hwu : w ≠ u) (hwv : w ≠ v)
    (hlink₁ : G.IsLink e₁ w u) (hlink₂ : G.IsLink e₂ w v)
    (hdeg : ∀ e ∈ E(G), G.Inc e w → e = e₁ ∨ e = e₂)
    (hV' : V(G') = V(G) \ {w})
    (hE' : E(G') = insert e₀ (E(G) \ {e₁, e₂}))
    (hlink' : ∀ e x y, G'.IsLink e x y ↔
      (e = e₀ ∧ s(x, y) = s(u, v)) ∨ (e ∈ E(G) \ {e₁, e₂} ∧ G.IsLink e x y))
    {p : E(G) → ℝ} (hp₁ : p ⟨e₁, he₁⟩ ∈ Set.Icc 0 1) (hp₂ : p ⟨e₂, he₂⟩ ∈ Set.Icc 0 1) :
    G.allTerminalReliability p =
      parallelReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩) *
        G'.allTerminalReliability
          (fun e ↦ @dite ℝ ((e : β) = e₀) (Classical.propDecidable _)
            (fun _ ↦ seriesReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩))
            (fun h ↦ p ⟨e, by
              have hm : (e : β) ∈ insert e₀ (E(G) \ {e₁, e₂}) := by rw [← hE']; exact e.property
              exact ((Set.mem_insert_iff.mp hm).resolve_left h).1⟩)) := by
  let : DecidableEq β := Classical.decEq _
  let E₀ := {e : β // e ∈ E(G) \ {e₁, e₂}}
  let : Fintype E₀ := fintypeDiffTwo E(G) e₁ e₂
  let p' : E(G') → ℝ := fun e ↦
    @dite ℝ ((e : β) = e₀) (Classical.propDecidable _)
      (fun _ ↦ seriesReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩))
      (fun h ↦ p ⟨e, by
        have hm : (e : β) ∈ insert e₀ (E(G) \ {e₁, e₂}) := by rw [← hE']; exact e.property
        exact ((Set.mem_insert_iff.mp hm).resolve_left h).1⟩)
  have he₀_notMem : e₀ ∉ E(G) \ {e₁, e₂} := fun h ↦ he₀ h.1
  have hu_mem : u ∈ V(G') := by rw [hV']; exact ⟨hlink₁.right_mem, hwu.symm⟩
  have hv_mem : v ∈ V(G') := by rw [hV']; exact ⟨hlink₂.right_mem, hwv.symm⟩
  rw [allTerminalReliability_splitTwoEdges G he₁ he₂ hne p,
    allTerminalReliability_splitOneEdge G' he₀_notMem hE' p', Finset.mul_sum]
  congr 1
  funext ω₀
  have hprod_eq :
      (∏ e : E₀, if ω₀ e then p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩
        else 1 - p ⟨e, ((Set.mem_sdiff _).mp e.property).1⟩) =
      (∏ e : E₀, if ω₀ e then p' ⟨e, by rw [hE']; exact Set.mem_insert_of_mem e₀ e.property⟩
        else 1 - p' ⟨e, by rw [hE']; exact Set.mem_insert_of_mem e₀ e.property⟩) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hnot : e.val ≠ e₀ := fun h ↦ he₀_notMem (h ▸ e.property)
    simp [p', hnot]
  rw [hprod_eq, ← mul_assoc, mul_comm (parallelReductionProb _ _), mul_assoc]
  congr 1
  let ω₂ : Bool → Bool → (E(G) → Bool) := fun b₁ b₂ e ↦ splitTwoEdgesConfig ω₀ b₁ b₂ e
  let ω' : Bool → (E(G') → Bool) := fun b₀ e ↦ splitOneEdgeConfig e₀ ω₀ b₀ e
  have mem_G_of_G' : ∀ {z : α}, z ∈ V(G') → z ∈ V(G) := fun hz ↦ (hV' ▸ hz).1
  have proj_single := @series_proj_single _ _ _ G G' w u v e₁ e₂ e₀ hne he₀ hwu hwv
    hlink₁ hlink₂ hdeg hV' hE' hlink' ω₀
  have lift_false : ∀ {b₁ b₂ : Bool} {a c : α}, a ∈ V(G') → c ∈ V(G') →
      (G'.openSubgraph (ω' false)).Walk a c → (G.openSubgraph (ω₂ b₁ b₂)).Reachable a c := by
    intro b₁ b₂ a c ha hc path
    induction path with
    | nil => exact Reachable.refl (mem_G_of_G' ha)
    | @cons p q r f hlink _ ih =>
      rw [openSubgraph_isLink_iff] at hlink
      rcases hlink with ⟨hG'link, hfG', hfω⟩
      rcases (hlink' f p q).mp hG'link with ⟨rfl, _⟩ | ⟨hfE₀, hGlink⟩
      · simp [ω', splitOneEdgeConfig] at hfω
      · have hqG' : q ∈ V(G') := by
          rw [hV']
          refine ⟨hGlink.right_mem, fun hqw ↦ ?_⟩
          subst q
          have hnot := ((Set.mem_sdiff _).mp hfE₀).2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          rcases hdeg f ((Set.mem_sdiff _).mp hfE₀).1 hGlink.inc_right with rfl | rfl
          · exact hnot.1 rfl
          · exact hnot.2 rfl
        have hadj : (G.openSubgraph (ω₂ b₁ b₂)).IsLink f p q := by
          rw [openSubgraph_isLink_iff]
          refine ⟨hGlink, ((Set.mem_sdiff _).mp hfE₀).1, ?_⟩
          have hf0 : f ≠ e₀ := fun h ↦ he₀ (h ▸ ((Set.mem_sdiff _).mp hfE₀).1)
          have hnot := ((Set.mem_sdiff _).mp hfE₀).2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          have hfω' : ω₀ ⟨f, hfE₀⟩ = true := by
            simpa [ω', splitOneEdgeConfig, hf0, hfE₀] using hfω
          simpa [ω₂, splitTwoEdgesConfig, hnot.1, hnot.2, hfE₀] using hfω'
        exact hadj.reachable.trans (ih hqG' hc)
  have h00 : ω₂ false false ∉ G.connEvent := by
    intro hconn
    rw [mem_connEvent_iff, connected_iff_forall_reachable] at hconn
    refine (hconn.2 hlink₁.left_mem hlink₁.right_mem).elim fun path ↦ ?_
    cases path with
    | nil => exact hwu rfl
    | @cons _ z _ f hlink _ =>
      rw [openSubgraph_isLink_iff] at hlink
      rcases hlink with ⟨hGlink, hfG, hfω⟩
      rcases hdeg f hfG hGlink.inc_left with rfl | rfl
      · simp [ω₂, splitTwoEdgesConfig] at hfω
      · simp [ω₂, splitTwoEdgesConfig, hne.symm] at hfω
  have h10 : ω₂ true false ∈ G.connEvent ↔ ω' false ∈ G'.connEvent := by
    rw [mem_connEvent_iff, mem_connEvent_iff, connected_iff_forall_reachable,
      connected_iff_forall_reachable]
    refine ⟨fun ⟨_, hreach⟩ ↦ ⟨⟨u, hu_mem⟩, fun x y hx hy ↦
        (hreach (mem_G_of_G' hx) (mem_G_of_G' hy)).elim
          (proj_single (by simp) hx hy)⟩,
      fun ⟨_, hreach⟩ ↦ ⟨⟨w, hlink₁.left_mem⟩, fun x y hx hy ↦ ?_⟩⟩
    have hadj_wu : (G.openSubgraph (ω₂ true false)).IsLink e₁ w u := by
      rw [openSubgraph_isLink_iff]
      exact ⟨hlink₁, he₁, by simp [ω₂, splitTwoEdgesConfig]⟩
    have lift : ∀ {a c : α}, a ∈ V(G') → c ∈ V(G') →
        (G.openSubgraph (ω₂ true false)).Reachable a c := fun ha hc ↦
      (hreach ha hc).elim (lift_false ha hc)
    by_cases hxw : x = w <;> by_cases hyw : y = w
    · subst x y; exact Reachable.refl hx
    · subst x
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact hadj_wu.reachable.trans (lift hu_mem hyG')
    · subst y
      have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      exact (lift hxG' hu_mem).trans hadj_wu.symm.reachable
    · have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact lift hxG' hyG'
  have h01 : ω₂ false true ∈ G.connEvent ↔ ω' false ∈ G'.connEvent := by
    rw [mem_connEvent_iff, mem_connEvent_iff, connected_iff_forall_reachable,
      connected_iff_forall_reachable]
    refine ⟨fun ⟨_, hreach⟩ ↦ ⟨⟨v, hv_mem⟩, fun x y hx hy ↦
        (hreach (mem_G_of_G' hx) (mem_G_of_G' hy)).elim
          (proj_single (by simp) hx hy)⟩,
      fun ⟨_, hreach⟩ ↦ ⟨⟨w, hlink₂.left_mem⟩, fun x y hx hy ↦ ?_⟩⟩
    have hadj_wv : (G.openSubgraph (ω₂ false true)).IsLink e₂ w v := by
      rw [openSubgraph_isLink_iff]
      exact ⟨hlink₂, he₂, by simp [ω₂, splitTwoEdgesConfig, hne.symm]⟩
    have lift : ∀ {a c : α}, a ∈ V(G') → c ∈ V(G') →
        (G.openSubgraph (ω₂ false true)).Reachable a c := fun ha hc ↦
      (hreach ha hc).elim (lift_false ha hc)
    by_cases hxw : x = w <;> by_cases hyw : y = w
    · subst x y; exact Reachable.refl hx
    · subst x
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact hadj_wv.reachable.trans (lift hv_mem hyG')
    · subst y
      have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      exact (lift hxG' hv_mem).trans hadj_wv.symm.reachable
    · have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact lift hxG' hyG'
  have proj_both := @series_proj_both _ _ _ G G' w u v e₁ e₂ e₀ he₀ hwu hwv
    hlink₁ hlink₂ hdeg hV' hE' hlink' ω₀
  have h11 : ω₂ true true ∈ G.connEvent ↔ ω' true ∈ G'.connEvent := by
    rw [mem_connEvent_iff, mem_connEvent_iff, connected_iff_forall_reachable,
      connected_iff_forall_reachable]
    refine ⟨fun ⟨_, hreach⟩ ↦ ⟨⟨u, hu_mem⟩, fun x y hx hy ↦
        (hreach (mem_G_of_G' hx) (mem_G_of_G' hy)).elim (proj_both hx hy)⟩,
      fun ⟨_, hreach⟩ ↦ ⟨⟨w, hlink₁.left_mem⟩, fun x y hx hy ↦ ?_⟩⟩
    have hadj_wu : (G.openSubgraph (ω₂ true true)).IsLink e₁ w u := by
      rw [openSubgraph_isLink_iff]
      exact ⟨hlink₁, he₁, by simp [ω₂, splitTwoEdgesConfig]⟩
    have hadj_wv : (G.openSubgraph (ω₂ true true)).IsLink e₂ w v := by
      rw [openSubgraph_isLink_iff]
      exact ⟨hlink₂, he₂, by simp [ω₂, splitTwoEdgesConfig, hne.symm]⟩
    have hadj_uv : (G.openSubgraph (ω₂ true true)).Reachable u v :=
      hadj_wu.symm.reachable.trans hadj_wv.reachable
    have lift_G' : ∀ {a c : α}, a ∈ V(G') → c ∈ V(G') →
        (G.openSubgraph (ω₂ true true)).Reachable a c := by
      intro a c ha hc
      refine (hreach ha hc).elim fun path ↦ ?_
      induction path with
      | nil => exact Reachable.refl (mem_G_of_G' ha)
      | @cons p q r f hlink _ ih =>
        rw [openSubgraph_isLink_iff] at hlink
        rcases hlink with ⟨hG'link, hfG', hfω⟩
        rcases (hlink' f p q).mp hG'link with ⟨rfl, huv_eq⟩ | ⟨hfE₀, hGlink⟩
        · have hpq : (p = u ∧ q = v) ∨ (p = v ∧ q = u) := Sym2.eq_iff.mp huv_eq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj_uv.trans (ih hv_mem hc)
          · exact hadj_uv.symm.trans (ih hu_mem hc)
        · have hqG' : q ∈ V(G') := by
            rw [hV']
            refine ⟨hGlink.right_mem, fun hqw ↦ ?_⟩
            subst q
            have hnot := ((Set.mem_sdiff _).mp hfE₀).2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            rcases hdeg f ((Set.mem_sdiff _).mp hfE₀).1 hGlink.inc_right with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2 rfl
          have hadj : (G.openSubgraph (ω₂ true true)).IsLink f p q := by
            rw [openSubgraph_isLink_iff]
            refine ⟨hGlink, ((Set.mem_sdiff _).mp hfE₀).1, ?_⟩
            have hf0 : f ≠ e₀ := fun h ↦ he₀ (h ▸ ((Set.mem_sdiff _).mp hfE₀).1)
            have hnot := ((Set.mem_sdiff _).mp hfE₀).2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            have hfω' : ω₀ ⟨f, hfE₀⟩ = true := by
              simpa [ω', splitOneEdgeConfig, hf0, hfE₀] using hfω
            simpa [ω₂, splitTwoEdgesConfig, hnot.1, hnot.2, hfE₀] using hfω'
          exact hadj.reachable.trans (ih hqG' hc)
    by_cases hxw : x = w <;> by_cases hyw : y = w
    · subst x y; exact Reachable.refl hx
    · subst x
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact hadj_wu.reachable.trans (lift_G' hu_mem hyG')
    · subst y
      have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      exact (lift_G' hxG' hu_mem).trans hadj_wu.symm.reachable
    · have hxG' : x ∈ V(G') := by rw [hV']; exact ⟨hx, hxw⟩
      have hyG' : y ∈ V(G') := by rw [hV']; exact ⟨hy, hyw⟩
      exact lift_G' hxG' hyG'
  have hp'0 : p' ⟨e₀, by rw [hE']; exact Set.mem_insert e₀ _⟩ =
      seriesReductionProb (p ⟨e₁, he₁⟩) (p ⟨e₂, he₂⟩) := by simp [p']
  have hmul_cancel := seriesReductionProb_mul_parallelReductionProb hp₁ hp₂
  by_cases hfalse : ω' false ∈ G'.connEvent
  · have htrue : ω' true ∈ G'.connEvent :=
      @isUpperSet_connEvent _ _ G' (ω' false) (ω' true)
        (fun e ↦ by dsimp [ω', splitOneEdgeConfig]; split_ifs <;> simp) hfalse
    have c11 : ω₂ true true ∈ G.connEvent := h11.mpr htrue
    have c10 : ω₂ true false ∈ G.connEvent := h10.mpr hfalse
    have c01 : ω₂ false true ∈ G.connEvent := h01.mpr hfalse
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rw [Set.indicator_of_mem c11, Set.indicator_of_mem c10,
      Set.indicator_of_mem c01, Set.indicator_of_notMem h00,
      Set.indicator_of_mem htrue, Set.indicator_of_mem hfalse]
    simp only [↓reduceIte, Bool.false_eq_true, parallelReductionProb_def]
    ring
  · by_cases htrue : ω' true ∈ G'.connEvent
    · have c11 : ω₂ true true ∈ G.connEvent := h11.mpr htrue
      have c10 : ω₂ true false ∉ G.connEvent := mt h10.mp hfalse
      have c01 : ω₂ false true ∉ G.connEvent := mt h01.mp hfalse
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      rw [Set.indicator_of_mem c11, Set.indicator_of_notMem c10,
        Set.indicator_of_notMem c01, Set.indicator_of_notMem h00,
        Set.indicator_of_mem htrue, Set.indicator_of_notMem hfalse]
      simp only [↓reduceIte, hp'0]
      linarith [hmul_cancel]
    · have c11 : ω₂ true true ∉ G.connEvent := mt h11.mp htrue
      have c10 : ω₂ true false ∉ G.connEvent := mt h10.mp hfalse
      have c01 : ω₂ false true ∉ G.connEvent := mt h01.mp hfalse
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      rw [Set.indicator_of_notMem c11, Set.indicator_of_notMem c10,
        Set.indicator_of_notMem c01, Set.indicator_of_notMem h00,
        Set.indicator_of_notMem htrue, Set.indicator_of_notMem hfalse]
      ring

end SatyanarayanaWood

/-! ### 3. Concrete Non-Vacuity and Reduction Witnesses -/

section Witnesses

private lemma sym2_eq_or_eq_of_eq {γ : Type*} {a b c d : γ} (h : s(a, b) = s(c, d)) :
    a = c ∨ a = d := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- Concrete parallel-reduction witness on a 2-edge parallel banana
`Graph.banana (0 : Fin 2) 1 {0, 1}` with edge reliabilities `1 / 2` and `1 / 3`, verifying that
all-terminal reliability equals `parallelReductionProb (1 / 2) (1 / 3) = 2 / 3`. -/
theorem exists_parallel_reduction_witness :
    ∃ (G : Graph (Fin 2) (Fin 2)) (inst : Fintype E(G)) (p : E(G) → ℝ),
      @allTerminalReliability _ _ G inst p = 2 / 3 := by
  classical
  let G : Graph (Fin 2) (Fin 2) := Graph.banana 0 1 Set.univ
  have he0 : (0 : Fin 2) ∈ E(G) := by simp [G]
  have he1 : (1 : Fin 2) ∈ E(G) := by simp [G]
  let p : E(G) → ℝ := fun e ↦ if e.val = 0 then 1 / 2 else 1 / 3
  refine ⟨G, inferInstance, p, ?_⟩
  have hred := allTerminalReliability_deleteEdges_singleton_parallel G he0 he1
    (by decide : (0 : Fin 2) ≠ 1) (by simp [G] : G.IsLink 0 0 1) (by simp [G] : G.IsLink 1 0 1) p
  have hdel : G.deleteEdges ({(1 : Fin 2)} : Set (Fin 2)) = Graph.banana (0 : Fin 2) 1 {0} := by
    rw [banana_deleteEdges]
    congr 1
    ext x; fin_cases x <;> simp
  have hsing := allTerminalReliability_banana_singleton (by decide : (0 : Fin 2) ≠ 1) (0 : Fin 2)
    (fun _ : E(Graph.banana (0 : Fin 2) 1 {0}) ↦ parallelReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩))
  rw [hred]
  have hconv :
      ∀ (H : Graph (Fin 2) (Fin 2)) [Fintype E(H)] (hH : H = Graph.banana (0 : Fin 2) 1 {0})
        (q : E(H) → ℝ) (hq : ∀ e : E(H), q e = parallelReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩)),
        H.allTerminalReliability q = 2 / 3 := by
    intro H _ hH q hq
    subst hH
    have hq_eq : q = fun _ ↦ parallelReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩) := funext hq
    rw [hq_eq]
    convert hsing
    simp [p, parallelReductionProb]
    norm_num
  exact hconv _ hdel _ fun ⟨e, he⟩ ↦ by
    have he' : e ∈ ({(0 : Fin 2)} : Set (Fin 2)) := by
      have : E(G.deleteEdges ({(1 : Fin 2)} : Set (Fin 2))) = {0} := by rw [hdel]; simp
      exact this ▸ he
    have he0' : e = 0 := Set.mem_singleton_iff.mp he'
    simp [he0']

/-- Concrete series-reduction witness on a 2-edge path `0 -0- 1 -1- 2` on `Fin 3` with edge
reliabilities `1 / 2` and `2 / 3`, verifying that all-terminal reliability equals
`parallelReductionProb (1 / 2) (2 / 3) * seriesReductionProb (1 / 2) (2 / 3) = 1 / 3`. -/
theorem exists_series_reduction_witness :
    ∃ (G : Graph (Fin 3) (Fin 3)) (inst : Fintype E(G)) (p : E(G) → ℝ),
      @allTerminalReliability _ _ G inst p = 1 / 3 := by
  classical
  let G : Graph (Fin 3) (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {0, 1}
      IsLink e x y := (e = 0 ∧ s(x, y) = s(1, 0)) ∨ (e = 1 ∧ s(x, y) = s(1, 2))
      isLink_symm _ _ := ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, (Sym2.eq_swap (a := _) (b := _)).trans h2⟩
        · exact Or.inr ⟨h1, (Sym2.eq_swap (a := _) (b := _)).trans h2⟩⟩
      eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
        rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rcases h' with ⟨h1, hs'⟩ | ⟨h1, hs'⟩
        · exact sym2_eq_or_eq_of_eq (hs.trans hs'.symm)
        · cases h1
        · cases h1
        · exact sym2_eq_or_eq_of_eq (hs.trans hs'.symm)
      edge_mem_iff_exists_isLink e := by
        fin_cases e
        · exact ⟨fun _ ↦ ⟨1, 0, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ by simp⟩
        · exact ⟨fun _ ↦ ⟨1, 2, Or.inr ⟨rfl, rfl⟩⟩, fun _ ↦ by simp⟩
        · simp }
  have he0 : (0 : Fin 3) ∈ E(G) := by simp [G]
  have he1 : (1 : Fin 3) ∈ E(G) := by simp [G]
  let p : E(G) → ℝ := fun e ↦ if e.val = 0 then 1 / 2 else 2 / 3
  refine ⟨G, inferInstance, p, ?_⟩
  let G' : Graph (Fin 3) (Fin 3) := Graph.banana 0 2 {2}
  have hred := allTerminalReliability_series_reduction G G' he0 he1
    (by decide : (0 : Fin 3) ≠ 1) (by simp [G] : (2 : Fin 3) ∉ E(G))
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    (fun e he hinc ↦ by
      fin_cases e
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [G] at he)
    (by ext x; fin_cases x <;> simp [G, G'])
    (by ext e; fin_cases e <;> simp [G, G'])
    (fun e x y ↦ by
      fin_cases e <;> simp [G, G'])
    (p := p) (by simp [p]; norm_num) (by simp [p]; norm_num)
  rw [hred]
  have hsing := allTerminalReliability_banana_singleton (by decide : (0 : Fin 3) ≠ 2) (2 : Fin 3)
    (fun _ : E(G') ↦ seriesReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩))
  have heq_sub :
      G'.allTerminalReliability
        (fun e ↦ @dite ℝ ((e : Fin 3) = 2) (Classical.propDecidable _)
          (fun _ ↦ seriesReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩))
          (fun h ↦ p ⟨e, by
            have hm : (e : Fin 3) ∈ insert 2 (E(G) \ {0, 1}) := by
              have hE' : E(G') = insert 2 (E(G) \ {0, 1}) := by
                ext x; fin_cases x <;> simp [G, G']
              rw [← hE']; exact e.property
            exact ((Set.mem_insert_iff.mp hm).resolve_left h).1⟩)) =
      G'.allTerminalReliability (fun _ ↦ seriesReductionProb (p ⟨0, he0⟩) (p ⟨1, he1⟩)) := by
    congr 1
    ext ⟨e, he⟩
    have he2 : e = 2 := by simpa [G'] using he
    simp [he2]
  rw [heq_sub, hsing, mul_comm, seriesReductionProb_mul_parallelReductionProb
    (by simp [p]; norm_num) (by simp [p]; norm_num)]
  simp [p]
  norm_num

end Witnesses

end Graph
