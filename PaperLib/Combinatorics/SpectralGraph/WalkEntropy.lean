/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.EstradaIndex
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Walk-Regular Graphs, Subgraph Centrality, Walk Entropy, and Benzi's Theorem

This module develops walk-regular simple graphs
(`PaperLib.Combinatorics.SpectralGraph.IsWalkRegular`), inverse-temperature
subgraph centrality (`SimpleGraph.subgraphCentrality`), walk entropy (`SimpleGraph.walkEntropy`) and
its Gibbs probability mass function (`SimpleGraph.subgraphCentralityPMF`), Benzi's 2014
accumulation-point theorem resolving the Estrada–de la Peña–Hatano conjecture, and the canonical
open conjectures of Estrada and Kloster–Král'–Sullivan on walk-entropy maximality:
- `G.IsWalkRegular` requires closed-walk counts of every length `ℓ : ℕ` to be vertex-independent,
  characterized spectrally by diagonal constancy of every spectral projection `G.spectralProj θ`.
- `G.subgraphCentrality β v := (NormedSpace.exp (β • G.adjMatrix ℝ)) v v` is strictly positive and
  real-analytic on `ℝ`, sums to `(NormedSpace.exp (β • G.adjMatrix ℝ)).trace` (`G.estradaIndex` at
  `β = 1`), and has `k`-th derivative `(G.adjMatrix ℝ ^ k) v v` at `β = 0`.
- `G.walkEntropy β` equals `InformationTheory.pmfShannonEntropyReal (G.subgraphCentralityPMF β)` on
  nonempty graphs, satisfies `0 ≤ G.walkEntropy β ≤ Real.log (Fintype.card V)` with equality iff
  `G.subgraphCentrality β` is constant across vertices, and forces `G.IsWalkRegular` whenever
  maximum entropy holds on a subset `I ⊆ ℝ` admitting an accumulation point.

## Main declarations

- **Walk-regular simple graphs**: `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular`,
  `SimpleGraph.isWalkRegular_def`,
  `SimpleGraph.isWalkRegular_iff_forall_one_le`,
  `SimpleGraph.isWalkRegular_iff_adjMatrix_pow_diag_eq`,
  `SimpleGraph.isWalkRegular_iff_adjMatrix_real_pow_diag_eq`,
  `SimpleGraph.isWalkRegular_iff_spectralProj_diag_eq`,
  `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.degree_eq`,
  `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.exists_isRegularOfDegree`,
  `SimpleGraph.Iso.isWalkRegular_iff`,
  `SimpleGraph.isWalkRegular_of_forall_exists_aut`, `SimpleGraph.isWalkRegular_of_subsingleton`,
  `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.nontrivial_of_not`,
  `SimpleGraph.isWalkRegular_bot`,
  `SimpleGraph.isWalkRegular_top`, `SimpleGraph.isWalkRegular_cycleGraph`,
  `SimpleGraph.not_isWalkRegular_pathGraph_three`.
- **Subgraph centrality**: `SimpleGraph.subgraphCentrality`, `SimpleGraph.subgraphCentrality_def`,
  `SimpleGraph.subgraphCentrality_eq_exp_adjMatrix_apply`, `SimpleGraph.subgraphCentrality_zero`,
  `SimpleGraph.sum_subgraphCentrality_eq_trace_exp`,
  `SimpleGraph.sum_subgraphCentrality_one_eq_estradaIndex`,
  `SimpleGraph.Iso.subgraphCentrality_eq`, `SimpleGraph.exp_smul_adjMatrix_eq_sum_spectralProj`,
  `SimpleGraph.subgraphCentrality_eq_sum_spectralProj`,
  `SimpleGraph.subgraphCentrality_eq_sum_orthonormalBasis`,
  `SimpleGraph.subgraphCentrality_eq_sum_eigenvectorBasis`, `SimpleGraph.subgraphCentrality_pos`,
  `SimpleGraph.sum_subgraphCentrality_pos`, `SimpleGraph.hasSum_subgraphCentrality`,
  `SimpleGraph.analyticOnNhd_subgraphCentrality`, `SimpleGraph.continuous_subgraphCentrality`,
  `SimpleGraph.iteratedDeriv_subgraphCentrality`,
  `SimpleGraph.iteratedDeriv_subgraphCentrality_zero`,
  `SimpleGraph.deriv_subgraphCentrality_zero`,
  `SimpleGraph.iteratedDeriv_two_subgraphCentrality_zero`.
- **Walk entropy and Benzi's theorem**: `SimpleGraph.walkEntropy`, `SimpleGraph.walkEntropy_def`,
  `SimpleGraph.walkEntropy_eq_exp_adjMatrix`, `SimpleGraph.walkEntropy_isEmpty`,
  `SimpleGraph.walkEntropy_zero`, `SimpleGraph.Iso.walkEntropy_eq`,
  `SimpleGraph.continuous_walkEntropy`, `SimpleGraph.subgraphCentralityPMF`,
  `SimpleGraph.subgraphCentralityPMF_def`, `SimpleGraph.subgraphCentralityPMF_apply`,
  `SimpleGraph.toReal_subgraphCentralityPMF_apply`,
  `SimpleGraph.walkEntropy_eq_pmfShannonEntropyReal`, `SimpleGraph.walkEntropy_nonneg`,
  `SimpleGraph.walkEntropy_le_log_card`, `SimpleGraph.walkEntropy_eq_log_card_iff`,
  `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.subgraphCentrality_eq`,
  `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.walkEntropy_eq_log_card`,
  `SimpleGraph.isWalkRegular_of_accPt_walkEntropy_eq_log_card`,
  `SimpleGraph.isWalkRegular_iff_forall_nonneg_walkEntropy_eq_log_card`,
  `SimpleGraph.isWalkRegular_iff_forall_walkEntropy_eq_log_card`.
- **Open conjectures and witnesses**: `SimpleGraph.EstradaWalkEntropyAtOneConjecture`,
  `SimpleGraph.WalkEntropyRationalTempConjecture`,
  `SimpleGraph.WalkEntropyRationalTempConjecture.estradaWalkEntropyAtOneConjecture`,
  `SimpleGraph.WalkEntropyMaxRootsConjecture`, `SimpleGraph.walkEntropy_cycleGraph_four`,
  `SimpleGraph.walkEntropy_pathGraph_three_lt_log_three`.
-/

public section

open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace SimpleGraph

/-! ### 1. Walk-Regular Simple Graphs -/

section WalkRegular

/-- A finite simple graph `G` is **walk-regular** (Godsil–McKay, 1980) if for every walk length
`ℓ : ℕ` and all vertices `u, v : V`, the finite closed-walk sets `{p : G.Walk u u | p.length = ℓ}`
and `{p : G.Walk v v | p.length = ℓ}` have equal cardinality. -/
def _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular {V : Type*} [Fintype V]
  (G : SimpleGraph V) : Prop := by
  classical
  exact ∀ ℓ : ℕ, ∀ u v : V,
    Fintype.card {p : G.Walk u u | p.length = ℓ} = Fintype.card {p : G.Walk v v | p.length = ℓ}

variable {V : Type*} [Fintype V]

/-- Characterization of `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular` via `Set.ncard` of
closed walks of length `ℓ`.
-/
theorem isWalkRegular_def (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ ℓ : ℕ, ∀ u v : V,
      {p : G.Walk u u | p.length = ℓ}.ncard = {p : G.Walk v v | p.length = ℓ}.ncard := by
  classical
  unfold PaperLib.Combinatorics.SpectralGraph.IsWalkRegular
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Walk-regularity need only be checked for positive walk lengths `1 ≤ ℓ`. -/
theorem isWalkRegular_iff_forall_one_le (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ u v : V,
      {p : G.Walk u u | p.length = ℓ}.ncard = {p : G.Walk v v | p.length = ℓ}.ncard := by
  rw [isWalkRegular_def]
  refine ⟨fun h ℓ _ u v ↦ h ℓ u v, fun h ℓ u v ↦ ?_⟩
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [Walk.setOfPred_length_eq_zero, Walk.setOfPred_length_eq_zero, Set.ncard_singleton,
      Set.ncard_singleton]
  · exact h ℓ (Nat.pos_of_ne_zero hℓ) u v

private lemma ncard_walk_length_eq_adjMatrix_nat_pow (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (ℓ : ℕ) (u v : V) :
    {p : G.Walk u v | p.length = ℓ}.ncard = (G.adjMatrix ℕ ^ ℓ) u v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Characterization of `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular` via diagonal constancy
of `G.adjMatrix ℕ ^ ℓ`.
-/
theorem isWalkRegular_iff_adjMatrix_pow_diag_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ ℓ : ℕ, ∀ u v : V,
      (G.adjMatrix ℕ ^ ℓ) u u = (G.adjMatrix ℕ ^ ℓ) v v := by
  simp_rw [isWalkRegular_def, G.ncard_walk_length_eq_adjMatrix_nat_pow]

/-- Characterization of `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular` via diagonal constancy
of `G.adjMatrix ℝ ^ ℓ`.
-/
theorem isWalkRegular_iff_adjMatrix_real_pow_diag_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ ℓ : ℕ, ∀ u v : V,
      (G.adjMatrix ℝ ^ ℓ) u u = (G.adjMatrix ℝ ^ ℓ) v v := by
  rw [isWalkRegular_iff_adjMatrix_pow_diag_eq]
  simp_rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, Nat.cast_inj]

/-- **Godsil–Royle spectral projection characterization of walk-regularity**: `G` is walk-regular if
and only if every orthogonal spectral projection `G.spectralProj θ` has constant diagonal entries.
-/
theorem isWalkRegular_iff_spectralProj_diag_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ θ : ℝ, ∀ u v : V,
      G.spectralProj θ u u = G.spectralProj θ v v := by
  rw [isWalkRegular_iff_adjMatrix_real_pow_diag_eq]
  refine ⟨fun h θ u v ↦ ?_, fun h ℓ u v ↦ ?_⟩
  · let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
    by_cases hθ : θ ∈ S
    · have haeval : ∀ q : ℝ[X],
          (Polynomial.aeval (G.adjMatrix ℝ) q) u u =
            (Polynomial.aeval (G.adjMatrix ℝ) q) v v := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Matrix.add_apply, ih₁, ih₂]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, Matrix.smul_apply, smul_eq_mul, h k u v]
      let p : ℝ[X] := Lagrange.basis S id θ
      have hp_proj : Polynomial.aeval (G.adjMatrix ℝ) p = G.spectralProj θ := by
        rw [G.aeval_eq_sum_eval_smul_spectralProj, Finset.sum_eq_single θ]
        · have heval : p.eval θ = 1 := Lagrange.eval_basis_self (Set.injOn_id (S : Set ℝ)) hθ
          rw [heval, one_smul]
        · intro μ hμ hne
          have heval : p.eval μ = 0 := Lagrange.eval_basis_of_ne (v := id) hne.symm hμ
          rw [heval, zero_smul]
        · exact fun hnot ↦ absurd hθ hnot
      simpa only [hp_proj] using haeval p
    · rw [G.spectralProj_eq_zero_of_notMem hθ, Matrix.zero_apply, Matrix.zero_apply]
  · rw [← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow ℓ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [h θ u v]

/-- Any two vertices in a walk-regular finite simple graph have equal degrees. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.degree_eq {G : SimpleGraph V}
  [DecidableRel G.Adj] (h : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G))
    (u v : V) : G.degree u = G.degree v := by
  let _ : DecidableEq V := Classical.decEq V
  simpa only [sq, G.adjMatrix_mul_self_apply_self (α := ℕ), Nat.cast_id] using
    (G.isWalkRegular_iff_adjMatrix_pow_diag_eq.mp h) 2 u v

/-- Every nonempty walk-regular finite simple graph is regular of some degree `d`. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.exists_isRegularOfDegree
  [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) : ∃ d : ℕ,
      G.IsRegularOfDegree d :=
  let ⟨u₀⟩ := ‹Nonempty V›
  ⟨G.degree u₀, fun v ↦ h.degree_eq v u₀⟩

/-- Graph isomorphisms preserve walk-regularity. -/
theorem Iso.isWalkRegular_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔
      (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular H) := by
  classical
  rw [G.isWalkRegular_iff_spectralProj_diag_eq, H.isWalkRegular_iff_spectralProj_diag_eq]
  refine ⟨fun h θ w₁ w₂ ↦ ?_, fun h θ u v ↦ ?_⟩
  · rw [← e.apply_symm_apply w₁, ← e.apply_symm_apply w₂, e.spectralProj_apply,
      e.spectralProj_apply]
    exact h θ _ _
  · rw [← e.spectralProj_apply θ u u, ← e.spectralProj_apply θ v v]
    exact h θ _ _

/-- Every vertex-transitive finite simple graph is walk-regular. -/
theorem isWalkRegular_of_forall_exists_aut {G : SimpleGraph V}
    (h : ∀ u v : V, ∃ e : G ≃g G, e u = v) : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)
      := by
  classical
  rw [G.isWalkRegular_iff_spectralProj_diag_eq]
  intro θ u v; obtain ⟨e, rfl⟩ := h u v
  exact (e.spectralProj_apply θ u u).symm

/-- Every simple graph on a subsingleton vertex type is walk-regular. -/
theorem isWalkRegular_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) :=
  G.isWalkRegular_def.mpr fun _ u v ↦ by rw [Subsingleton.elim u v]

/-- If `G` is not walk-regular, its vertex type `V` is nontrivial. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.nontrivial_of_not
  {G : SimpleGraph V} (h : ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) :
    Nontrivial V := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact h (isWalkRegular_of_subsingleton G)

/-- The edgeless graph `⊥` on any finite vertex type is walk-regular. -/
@[simp]
theorem isWalkRegular_bot : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (⊥ : SimpleGraph V))
  := by
  classical
  exact isWalkRegular_of_forall_exists_aut fun u v ↦
    ⟨⟨Equiv.swap u v, by simp⟩, Equiv.swap_apply_left u v⟩

/-- The complete graph `⊤` on any finite vertex type is walk-regular. -/
@[simp]
theorem isWalkRegular_top : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (⊤ : SimpleGraph V))
  := by
  classical
  exact isWalkRegular_of_forall_exists_aut fun u v ↦
    ⟨⟨Equiv.swap u v, by simp [(Equiv.swap u v).injective.ne_iff]⟩, Equiv.swap_apply_left u v⟩

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is walk-regular. -/
theorem isWalkRegular_cycleGraph (n : ℕ) : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular
  (cycleGraph n)) := by
  match n with
  | 0 | 1 => exact isWalkRegular_of_subsingleton _
  | m + 2 =>
    refine isWalkRegular_of_forall_exists_aut fun u v ↦ ?_
    refine ⟨⟨Equiv.addRight (v - u), ?_⟩, add_sub_cancel u v⟩
    intro a b
    rw [cycleGraph_adj, cycleGraph_adj]
    change (a + (v - u)) - (b + (v - u)) = 1 ∨ (b + (v - u)) - (a + (v - u)) = 1 ↔ _
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- The three-vertex path graph `pathGraph 3` is not walk-regular. -/
theorem not_isWalkRegular_pathGraph_three : ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular
  (pathGraph 3)) := by
  intro h
  have hdeg := h.degree_eq 0 1
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

end WalkRegular

/-! ### 2. Subgraph Centrality -/

section SubgraphCentrality

/-- The **subgraph centrality** `SC(G, β, v) = (exp(β • A(G)))_{v, v}` of vertex `v` in a finite
simple graph `G` at inverse temperature `β : ℝ` (Estrada–Rodríguez-Velázquez, 2005; Estrada–Hatano,
2007). -/
noncomputable def subgraphCentrality {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ)
    (v : V) : ℝ := by
  classical
  exact NormedSpace.exp (β • G.adjMatrix ℝ) v v

variable {V : Type*} [Fintype V]

/-- Definitional expansion of `SimpleGraph.subgraphCentrality`. -/
theorem subgraphCentrality_def (G : SimpleGraph V) (β : ℝ) (v : V) :
    G.subgraphCentrality β v = (by classical exact NormedSpace.exp (β • G.adjMatrix ℝ) v v) := by
  rfl

/-- Evaluation of `G.subgraphCentrality β v` as `NormedSpace.exp (β • G.adjMatrix ℝ) v v`. -/
theorem subgraphCentrality_eq_exp_adjMatrix_apply (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (β : ℝ) (v : V) :
    G.subgraphCentrality β v = NormedSpace.exp (β • G.adjMatrix ℝ) v v := by
  rw [subgraphCentrality_def]; congr!

/-- At inverse temperature `β = 0`, every vertex has subgraph centrality `1`. -/
@[simp, grind =]
theorem subgraphCentrality_zero (G : SimpleGraph V) (v : V) : G.subgraphCentrality 0 v = 1 := by
  classical
  rw [G.subgraphCentrality_eq_exp_adjMatrix_apply, zero_smul, NormedSpace.exp_zero,
    Matrix.one_apply_eq]

/-- Summing `G.subgraphCentrality β v` over `V` recovers
`(NormedSpace.exp (β • G.adjMatrix ℝ)).trace`. -/
theorem sum_subgraphCentrality_eq_trace_exp (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (β : ℝ) :
    ∑ v : V, G.subgraphCentrality β v = (NormedSpace.exp (β • G.adjMatrix ℝ)).trace := by
  simp_rw [G.subgraphCentrality_eq_exp_adjMatrix_apply]; rfl

/-- At `β = 1`, the sum of vertex subgraph centralities equals `G.estradaIndex`. -/
theorem sum_subgraphCentrality_one_eq_estradaIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.subgraphCentrality 1 v = G.estradaIndex := by
  let _ : DecidableEq V := Classical.decEq V
  rw [G.sum_subgraphCentrality_eq_trace_exp, one_smul, estradaIndex_def]

/-- **Spectral decomposition of the real thermal exponential** `exp(β • A(G))`. -/
theorem exp_smul_adjMatrix_eq_sum_spectralProj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (β : ℝ) :
    NormedSpace.exp (β • G.adjMatrix ℝ) =
      ∑ θ ∈ G.adjSpectrum.toFinset, Real.exp (β * θ) • G.spectralProj θ := by
  rw [NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) :
      (k.factorial : ℚ)⁻¹ • (β • G.adjMatrix ℝ) ^ k =
        ∑ θ ∈ G.adjSpectrum.toFinset,
          ((k.factorial : ℚ)⁻¹ • (β * θ) ^ k) • G.spectralProj θ := by
    rw [smul_pow, ← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k,
      ← G.adjSpectrum_eq_roots_charpoly]
    ext u w
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Rat.smul_def,
      mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  refine (hasSum_sum fun θ _ ↦ ?_).tsum_eq
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (β * θ) ^ k) (Real.exp (β * θ)) := by
    simpa [Real.exp_eq_exp_ℝ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (β * θ)
  exact hexp.smul_const (G.spectralProj θ)

/-- **Spectral projection formula for subgraph centrality**:
`G.subgraphCentrality β v = ∑ θ ∈ G.adjSpectrum.toFinset, E_θ(v, v) * exp(β * θ)`. -/
theorem subgraphCentrality_eq_sum_spectralProj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (β : ℝ) (v : V) :
    G.subgraphCentrality β v =
      ∑ θ ∈ G.adjSpectrum.toFinset, G.spectralProj θ v v * Real.exp (β * θ) := by
  rw [G.subgraphCentrality_eq_exp_adjMatrix_apply, G.exp_smul_adjMatrix_eq_sum_spectralProj]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Graph isomorphisms preserve subgraph centrality. -/
@[simp, grind =]
theorem Iso.subgraphCentrality_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (β : ℝ) (v : V) :
    H.subgraphCentrality β (e v) = G.subgraphCentrality β v := by
  classical
  rw [H.subgraphCentrality_eq_sum_spectralProj, G.subgraphCentrality_eq_sum_spectralProj,
    e.adjSpectrum_eq]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [e.spectralProj_apply]

/-- **Orthonormal eigenbasis formula for subgraph centrality**: for any orthonormal basis `b` of
`EuclideanSpace ℝ V` consisting of real adjacency eigenvectors with eigenvalues `lam`,
`G.subgraphCentrality β v = ∑ k, ((b k).ofLp v) ^ 2 * Real.exp (β * lam k)`. -/
theorem subgraphCentrality_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    {lam : ι → ℝ} (hb : ∀ k : ι, (G.adjMatrix ℝ) *ᵥ (b k).ofLp = lam k • (b k).ofLp)
    (β : ℝ) (v : V) :
    G.subgraphCentrality β v = ∑ k : ι, ((b k).ofLp v) ^ 2 * Real.exp (β * lam k) := by
  let _ : DecidableEq V := Classical.decEq V
  let ev : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single v 1)
  have hev_expand : (Pi.single v (1 : ℝ) : V → ℝ) =
      ∑ k : ι, ((b k).ofLp v) • (b k).ofLp := by
    change ev.ofLp = _
    rw [← b.sum_repr' ev, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_smul]; simp [ev, PiLp.inner_apply]
  have hproj_bk : ∀ (θ : ℝ) (k : ι),
      G.spectralProj θ *ᵥ (b k).ofLp = if lam k = θ then (b k).ofLp else 0 := fun θ k ↦ by
    by_cases hk : lam k = θ
    · simp [hk, G.spectralProj_mulVec_eq_self (hk ▸ hb k)]
    · simp only [hk, ↓reduceIte]
      rw [← G.spectralProj_mulVec_eq_self (hb k), Matrix.mulVec_mulVec,
        G.spectralProj_mul_spectralProj_of_ne (Ne.symm hk), Matrix.zero_mulVec]
  have hdiag : ∀ θ : ℝ,
      G.spectralProj θ v v = ∑ k : ι, if lam k = θ then ((b k).ofLp v) ^ 2 else 0 := fun θ ↦ by
    rw [show G.spectralProj θ v v = (G.spectralProj θ *ᵥ Pi.single v 1) v by simp,
      hev_expand, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, hproj_bk, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [sq]
  have hmem_spec : ∀ k : ι, lam k ∈ G.adjSpectrum.toFinset := fun k ↦ by
    rw [Multiset.mem_toFinset, G.mem_adjSpectrum_iff,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨(b k).ofLp, fun h0 ↦ ?_, hb k⟩
    have hnorm := b.orthonormal.1 k
    simp [WithLp.ofLp_injective 2 h0] at hnorm
  rw [G.subgraphCentrality_eq_sum_spectralProj]
  simp_rw [hdiag, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (lam k)]
  · simp
  · intro θ _ hne; simp [Ne.symm hne]
  · exact fun hnot ↦ absurd (hmem_spec k) hnot

/-- Specialization of `SimpleGraph.subgraphCentrality_eq_sum_orthonormalBasis` to
`G.isHermitian_adjMatrix_real.eigenvectorBasis`. -/
theorem subgraphCentrality_eq_sum_eigenvectorBasis (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (β : ℝ) (v : V) :
    G.subgraphCentrality β v =
      ∑ k : V, ((G.isHermitian_adjMatrix_real.eigenvectorBasis k).ofLp v) ^ 2 *
        Real.exp (β * G.isHermitian_adjMatrix_real.eigenvalues k) :=
  G.subgraphCentrality_eq_sum_orthonormalBasis G.isHermitian_adjMatrix_real.eigenvectorBasis
    G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis β v

/-- Subgraph centrality is strictly positive at every vertex `v : V` and every `β : ℝ`. -/
theorem subgraphCentrality_pos (G : SimpleGraph V) (β : ℝ) (v : V) :
    0 < G.subgraphCentrality β v := by
  classical
  rw [G.subgraphCentrality_eq_sum_spectralProj]
  obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty v
  have hmem : θ₀ ∈ G.adjSpectrum.toFinset :=
    G.adjSpectrum_eq_roots_charpoly.symm ▸ G.eigenvalueSupport_subset_roots v hθ₀
  exact Finset.sum_pos'
    (fun θ _ ↦ mul_nonneg (G.spectralProj_diag_nonneg θ v) (Real.exp_pos _).le)
    ⟨θ₀, hmem, mul_pos ((G.mem_eigenvalueSupport_iff_spectralProj_diag_pos v θ₀).mp hθ₀)
      (Real.exp_pos _)⟩

/-- On a nonempty finite vertex type, `∑ v : V, G.subgraphCentrality β v` is strictly positive. -/
theorem sum_subgraphCentrality_pos [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    0 < ∑ v : V, G.subgraphCentrality β v :=
  Finset.sum_pos (fun v _ ↦ G.subgraphCentrality_pos β v) Finset.univ_nonempty

/-- **Closed-walk power-series expansion of subgraph centrality**:
`∑ k, (k!)⁻¹ * β ^ k * (A(G) ^ k)_{v, v}` converges to `G.subgraphCentrality β v`. -/
theorem hasSum_subgraphCentrality (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (β : ℝ) (v : V) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * β ^ k * (G.adjMatrix ℝ ^ k) v v)
      (G.subgraphCentrality β v) := by
  rw [G.subgraphCentrality_eq_exp_adjMatrix_apply]
  have he : Continuous (Matrix.entryLinearMap ℝ ℝ v v) := continuous_id.matrix_elem v v
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (β • G.adjMatrix ℝ)).map
    (Matrix.entryLinearMap ℝ ℝ v v) he
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_def, Matrix.entryLinearMap_apply, Matrix.smul_apply, smul_pow,
    smul_eq_mul, mul_assoc]

private lemma analyticOnNhd_finset_sum_mul_exp (s : Finset ℝ) (c : ℝ → ℝ) :
    AnalyticOnNhd ℝ (fun β : ℝ ↦ ∑ θ ∈ s, c θ * Real.exp (β * θ)) Set.univ := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const (v := (0 : ℝ)))
  | @insert θ s hθ ih =>
    have hterm : AnalyticOnNhd ℝ (fun β : ℝ ↦ c θ * Real.exp (β * θ)) Set.univ :=
      analyticOnNhd_const.mul ((analyticOnNhd_id.mul analyticOnNhd_const).rexp)
    simp_rw [Finset.sum_insert hθ]
    exact hterm.add ih

/-- For each vertex `v : V`, `β ↦ G.subgraphCentrality β v` is real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_subgraphCentrality (G : SimpleGraph V) (v : V) :
    AnalyticOnNhd ℝ (fun β ↦ G.subgraphCentrality β v) Set.univ := by
  classical
  rw [funext fun β ↦ G.subgraphCentrality_eq_sum_spectralProj β v]
  exact analyticOnNhd_finset_sum_mul_exp _ _

/-- For each vertex `v : V`, `β ↦ G.subgraphCentrality β v` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_subgraphCentrality (G : SimpleGraph V) (v : V) :
    Continuous (fun β ↦ G.subgraphCentrality β v) := by
  classical
  simp_rw [G.subgraphCentrality_eq_sum_spectralProj]; fun_prop

private lemma iteratedDeriv_sum_mul_exp (s : Finset ℝ) (c : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ ∑ θ ∈ s, c θ * Real.exp (t * θ)) =
      fun t : ℝ ↦ ∑ θ ∈ s, c θ * (θ ^ k * Real.exp (t * θ)) := by
  induction k with
  | zero => ext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    have hd : ∀ θ ∈ s,
        HasDerivAt (fun x : ℝ ↦ c θ * (θ ^ k * Real.exp (x * θ)))
          (c θ * (θ ^ (k + 1) * Real.exp (t * θ))) t := fun θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * θ) θ t := by
        simpa using (hasDerivAt_id t).mul_const θ
      convert ((h1.exp.const_mul (θ ^ k)).const_mul (c θ)) using 1; ring
    rw [show (fun x : ℝ ↦ ∑ θ ∈ s, c θ * (θ ^ k * Real.exp (x * θ))) =
      ∑ θ ∈ s, fun x : ℝ ↦ c θ * (θ ^ k * Real.exp (x * θ)) by ext x; simp]
    exact (HasDerivAt.sum hd).deriv

/-- The `k`-th derivative of `t ↦ G.subgraphCentrality t v` at `β` equals
`(NormedSpace.exp (β • G.adjMatrix ℝ) * G.adjMatrix ℝ ^ k) v v`. -/
theorem iteratedDeriv_subgraphCentrality (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (β : ℝ) (v : V) :
    iteratedDeriv k (fun t ↦ G.subgraphCentrality t v) β =
      (NormedSpace.exp (β • G.adjMatrix ℝ) * G.adjMatrix ℝ ^ k) v v := by
  have hfun : (fun t ↦ G.subgraphCentrality t v) =
      fun t ↦ ∑ θ ∈ G.adjSpectrum.toFinset, G.spectralProj θ v v * Real.exp (t * θ) :=
    funext fun t ↦ G.subgraphCentrality_eq_sum_spectralProj t v
  have hproj_pow : ∀ θ : ℝ,
      G.spectralProj θ * G.adjMatrix ℝ ^ k = θ ^ k • G.spectralProj θ := fun θ ↦ by
    have ht := congrArg Matrix.transpose (G.adjMatrix_pow_mul_spectralProj θ k)
    simpa only [Matrix.transpose_mul, Matrix.transpose_pow, transpose_adjMatrix,
      spectralProj_transpose, Matrix.transpose_smul] using ht
  rw [hfun, congrFun (iteratedDeriv_sum_mul_exp G.adjSpectrum.toFinset
      (fun θ ↦ G.spectralProj θ v v) k) β,
    G.exp_smul_adjMatrix_eq_sum_spectralProj, Matrix.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_mul, hproj_pow, smul_smul, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating the `k`-th derivative of `t ↦ G.subgraphCentrality t v` at `0` recovers
`(G.adjMatrix ℝ ^ k) v v`. -/
theorem iteratedDeriv_subgraphCentrality_zero (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (v : V) :
    iteratedDeriv k (fun t ↦ G.subgraphCentrality t v) 0 = (G.adjMatrix ℝ ^ k) v v := by
  rw [G.iteratedDeriv_subgraphCentrality k 0 v, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

/-- The first derivative of `t ↦ G.subgraphCentrality t v` at `0` vanishes. -/
@[simp]
theorem deriv_subgraphCentrality_zero (G : SimpleGraph V) (v : V) :
    deriv (fun t ↦ G.subgraphCentrality t v) 0 = 0 := by
  classical
  rw [← iteratedDeriv_one, G.iteratedDeriv_subgraphCentrality_zero 1 v, pow_one]
  simp [adjMatrix_apply]

/-- The second derivative of `t ↦ G.subgraphCentrality t v` at `0` equals `G.degree v`. -/
theorem iteratedDeriv_two_subgraphCentrality_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : iteratedDeriv 2 (fun t ↦ G.subgraphCentrality t v) 0 = G.degree v := by
  let _ : DecidableEq V := Classical.decEq V
  rw [G.iteratedDeriv_subgraphCentrality_zero 2 v, sq, G.adjMatrix_mul_self_apply_self]

end SubgraphCentrality

/-! ### 3. Walk Entropy and Benzi's Accumulation-Point Theorem -/

section WalkEntropy

/-- The **walk entropy** `S(G, β)` of a finite simple graph `G` at inverse temperature `β : ℝ`
(Estrada, de la Peña, and Hatano, 2014). -/
noncomputable def walkEntropy {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) : ℝ :=
  - ∑ v : V, (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) *
    Real.log (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u)

variable {V : Type*} [Fintype V]

/-- Definitional expansion of `SimpleGraph.walkEntropy`. -/
theorem walkEntropy_def (G : SimpleGraph V) (β : ℝ) :
    G.walkEntropy β =
      - ∑ v : V, (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) *
        Real.log (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) := by rfl

/-- Explicit matrix-exponential trace formula for `G.walkEntropy β`. -/
theorem walkEntropy_eq_exp_adjMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (β : ℝ) : G.walkEntropy β = - ∑ v : V,
      (NormedSpace.exp (β • G.adjMatrix ℝ) v v / (NormedSpace.exp (β • G.adjMatrix ℝ)).trace) *
        Real.log (NormedSpace.exp (β • G.adjMatrix ℝ) v v /
          (NormedSpace.exp (β • G.adjMatrix ℝ)).trace) := by
  rw [walkEntropy_def, G.sum_subgraphCentrality_eq_trace_exp β]
  simp_rw [G.subgraphCentrality_eq_exp_adjMatrix_apply β]

/-- On an empty vertex type, `G.walkEntropy β = 0`. -/
@[simp]
theorem walkEntropy_isEmpty [IsEmpty V] (G : SimpleGraph V) (β : ℝ) : G.walkEntropy β = 0 := by
  simp [walkEntropy_def]

/-- At `β = 0`, the walk entropy of any nonempty finite simple graph is `Real.log (Fintype.card V)`.
-/
@[simp, grind =]
theorem walkEntropy_zero [Nonempty V] (G : SimpleGraph V) :
    G.walkEntropy 0 = Real.log (Fintype.card V) := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [walkEntropy_def, subgraphCentrality_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, one_div, Real.log_inv, mul_neg, neg_neg]; field_simp [hcard_ne]

/-- Graph isomorphisms preserve walk entropy: `G.walkEntropy β = H.walkEntropy β`. -/
theorem Iso.walkEntropy_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (β : ℝ) : G.walkEntropy β = H.walkEntropy β := by
  have hsum : ∑ u : V, G.subgraphCentrality β u = ∑ w : W, H.subgraphCentrality β w := by
    rw [← Equiv.sum_comp e.toEquiv (fun w ↦ H.subgraphCentrality β w)]
    exact Finset.sum_congr rfl fun u _ ↦ by
      simpa only [RelIso.coe_fn_toEquiv] using (e.subgraphCentrality_eq β u).symm
  rw [walkEntropy_def, walkEntropy_def, hsum, ← Equiv.sum_comp e.toEquiv (fun w ↦
    (H.subgraphCentrality β w / ∑ x : W, H.subgraphCentrality β x) *
      Real.log (H.subgraphCentrality β w / ∑ x : W, H.subgraphCentrality β x))]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [RelIso.coe_fn_toEquiv, e.subgraphCentrality_eq β u]

/-- For every finite simple graph `G`, `β ↦ G.walkEntropy β` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_walkEntropy (G : SimpleGraph V) : Continuous (fun β ↦ G.walkEntropy β) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp_rw [walkEntropy_isEmpty]; exact continuous_const
  · have hZ : Continuous (fun β ↦ ∑ u : V, G.subgraphCentrality β u) := by fun_prop
    have hq : ∀ v : V, Continuous
        (fun β ↦ G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) := fun v ↦
      (G.continuous_subgraphCentrality v).div hZ fun β ↦ (G.sum_subgraphCentrality_pos β).ne'
    have hterm : ∀ v : V, Continuous (fun β ↦
        (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) *
          Real.log (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u)) := fun v ↦
      (hq v).mul ((hq v).log fun β ↦
        (div_pos (G.subgraphCentrality_pos β v) (G.sum_subgraphCentrality_pos β)).ne')
    simp_rw [walkEntropy_def]; fun_prop

private lemma sum_ofReal_subgraphCentrality_div [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    ∑ v : V, ENNReal.ofReal (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) = 1 := by
  have hZ : 0 < ∑ u : V, G.subgraphCentrality β u := G.sum_subgraphCentrality_pos β
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦
    div_nonneg (G.subgraphCentrality_pos β v).le hZ.le,
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- The Gibbs **subgraph centrality probability mass function** on a nonempty finite simple graph
`G` at inverse temperature `β : ℝ`. -/
noncomputable def subgraphCentralityPMF [Nonempty V] (G : SimpleGraph V) (β : ℝ) : PMF V :=
  PMF.ofFintype
    (fun v ↦ ENNReal.ofReal (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u))
    (sum_ofReal_subgraphCentrality_div G β)

/-- Definitional expansion of `SimpleGraph.subgraphCentralityPMF`. -/
theorem subgraphCentralityPMF_def [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    G.subgraphCentralityPMF β =
      PMF.ofFintype
        (fun v ↦ ENNReal.ofReal (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u))
        (by
          have hZ : 0 < ∑ u : V, G.subgraphCentrality β u := G.sum_subgraphCentrality_pos β
          rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦
            div_nonneg (G.subgraphCentrality_pos β v).le hZ.le,
            ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `G.subgraphCentralityPMF β` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem subgraphCentralityPMF_apply [Nonempty V] (G : SimpleGraph V) (β : ℝ) (v : V) :
    G.subgraphCentralityPMF β v =
      ENNReal.ofReal (G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u) := by rfl

/-- Real-valued pointwise evaluation `(G.subgraphCentralityPMF β v).toReal`. -/
theorem toReal_subgraphCentralityPMF_apply [Nonempty V] (G : SimpleGraph V) (β : ℝ) (v : V) :
    (G.subgraphCentralityPMF β v).toReal =
      G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u := by
  rw [subgraphCentralityPMF_apply]
  exact ENNReal.toReal_ofReal
    (div_nonneg (G.subgraphCentrality_pos β v).le (G.sum_subgraphCentrality_pos β).le)

/-- On a nonempty finite simple graph `G`, `G.walkEntropy β` equals
`InformationTheory.pmfShannonEntropyReal (G.subgraphCentralityPMF β)`. -/
theorem walkEntropy_eq_pmfShannonEntropyReal [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    G.walkEntropy β = InformationTheory.pmfShannonEntropyReal (G.subgraphCentralityPMF β) := by
  rw [walkEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.toReal_subgraphCentralityPMF_apply β v, Real.negMulLog]; ring

/-- The walk entropy `G.walkEntropy β` is nonnegative for every `G` and every `β : ℝ`. -/
theorem walkEntropy_nonneg (G : SimpleGraph V) (β : ℝ) : 0 ≤ G.walkEntropy β := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.walkEntropy_eq_pmfShannonEntropyReal β]
    exact InformationTheory.pmfShannonEntropyReal_nonneg _

/-- On a nonempty finite simple graph `G`, `G.walkEntropy β ≤ Real.log (Fintype.card V)`. -/
theorem walkEntropy_le_log_card [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    G.walkEntropy β ≤ Real.log (Fintype.card V) := by
  rw [G.walkEntropy_eq_pmfShannonEntropyReal β]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card _

/-- On a nonempty finite simple graph `G`, `G.walkEntropy β = Real.log (Fintype.card V)` if and only
if all vertices have equal subgraph centrality at `β`. -/
theorem walkEntropy_eq_log_card_iff [Nonempty V] (G : SimpleGraph V) (β : ℝ) :
    G.walkEntropy β = Real.log (Fintype.card V) ↔
      ∀ u v : V, G.subgraphCentrality β u = G.subgraphCentrality β v := by
  rw [G.walkEntropy_eq_pmfShannonEntropyReal β,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  have hZ : 0 < ∑ w : V, G.subgraphCentrality β w := G.sum_subgraphCentrality_pos β
  refine ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · have hprob : ∀ x : V,
        G.subgraphCentrality β x / ∑ w : V, G.subgraphCentrality β w =
          (Fintype.card V : ℝ)⁻¹ := fun x ↦ by
      simpa only [G.toReal_subgraphCentralityPMF_apply β x, PMF.uniformFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast] using
        congrArg (fun p : PMF V ↦ (p x).toReal) h
    exact (div_left_inj₀ hZ.ne').mp ((hprob u).trans (hprob v).symm)
  · ext v
    have hsum_eq : ∑ u : V, G.subgraphCentrality β u =
        (Fintype.card V : ℝ) * G.subgraphCentrality β v := by
      rw [Finset.sum_congr rfl fun u _ ↦ h u v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : 0 < G.subgraphCentrality β v := G.subgraphCentrality_pos β v
    have hcard_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : G.subgraphCentrality β v / ∑ u : V, G.subgraphCentrality β u =
        (Fintype.card V : ℝ)⁻¹ := by
      rw [hsum_eq]; field_simp [hpos.ne', hcard_pos.ne']
    rw [subgraphCentralityPMF_apply, hdiv, PMF.uniformFintype_apply,
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]

/-- In a walk-regular graph, all vertices have equal subgraph centrality at every `β : ℝ`. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.subgraphCentrality_eq
  {G : SimpleGraph V} (h : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) (β : ℝ)
    (u v : V) : G.subgraphCentrality β u = G.subgraphCentrality β v := by
  classical
  rw [G.subgraphCentrality_eq_sum_spectralProj, G.subgraphCentrality_eq_sum_spectralProj]
  exact Finset.sum_congr rfl fun θ _ ↦ by
    rw [(G.isWalkRegular_iff_spectralProj_diag_eq.mp h) θ u v]

/-- Every nonempty walk-regular graph attains maximum walk entropy `Real.log (Fintype.card V)` at
every `β : ℝ`. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.IsWalkRegular.walkEntropy_eq_log_card
  [Nonempty V] {G : SimpleGraph V}
    (h : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) (β : ℝ) : G.walkEntropy β
      = Real.log (Fintype.card V) :=
  (G.walkEntropy_eq_log_card_iff β).mpr (h.subgraphCentrality_eq β)

/-- **Benzi's Theorem** (Benzi, *Linear Algebra Appl.* 443 (2014), Theorem 2.2): if a nonempty
finite simple graph `G` satisfies `G.walkEntropy β = Real.log (Fintype.card V)` for all `β` in a
subset `I ⊆ ℝ` admitting an accumulation point in `ℝ`, then `G` is walk-regular. -/
theorem isWalkRegular_of_accPt_walkEntropy_eq_log_card [Nonempty V] {G : SimpleGraph V}
    {I : Set ℝ} (hI : ∃ β₀ : ℝ, AccPt β₀ (Filter.principal I))
    (hS : ∀ β ∈ I, G.walkEntropy β = Real.log (Fintype.card V)) :
      (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hI
  have hnb : (𝓝[I \ {β₀}] β₀).NeBot := accPt_principal_iff_nhdsWithin.mp hβ₀
  have hfreqI : ∃ᶠ β in 𝓝[≠] β₀, β ∈ I := by
    rw [Filter.Frequently, Filter.Eventually, mem_nhdsWithin_iff_eventually]
    intro hnot
    refine hnb.ne (Filter.empty_mem_iff_bot.mp ?_)
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hnot] with β hβ ⟨hβI, hβne⟩
    exact hβ hβne hβI
  rw [G.isWalkRegular_iff_adjMatrix_real_pow_diag_eq]
  intro ℓ u v
  have hfreq_eq : ∃ᶠ β in 𝓝[≠] β₀, G.subgraphCentrality β u = G.subgraphCentrality β v :=
    hfreqI.mono fun β hβ ↦ ((G.walkEntropy_eq_log_card_iff β).mp (hS β hβ)) u v
  have hfun_eq : (fun t ↦ G.subgraphCentrality t u) = (fun t ↦ G.subgraphCentrality t v) :=
    (G.analyticOnNhd_subgraphCentrality u).eq_of_frequently_eq
      (G.analyticOnNhd_subgraphCentrality v) hfreq_eq
  simpa only [G.iteratedDeriv_subgraphCentrality_zero ℓ] using
    congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv ℓ f 0) hfun_eq

/-- **Resolution of the Estrada–de la Peña–Hatano Conjecture** (Benzi, *Linear Algebra Appl.* 443
(2014)): a nonempty finite simple graph `G` is walk-regular if and only if
`G.walkEntropy β = Real.log (Fintype.card V)` for every `β ≥ 0`. -/
theorem isWalkRegular_iff_forall_nonneg_walkEntropy_eq_log_card [Nonempty V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ β : ℝ,
      0 ≤ β → G.walkEntropy β = Real.log (Fintype.card V) := by
  refine ⟨fun h β _ ↦ h.walkEntropy_eq_log_card β, fun h ↦ ?_⟩
  refine isWalkRegular_of_accPt_walkEntropy_eq_log_card (I := Set.Ici 0) ⟨0, ?_⟩ h
  rw [accPt_principal_iff_nhdsWithin]
  refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.Ici (0 : ℝ) \ {0}) _
    tendsto_one_div_add_atTop_nhds_zero_nat ?_).neBot
  exact Filter.Eventually.of_forall fun n ↦
    ⟨le_of_lt (by positivity), Set.notMem_singleton_iff.mpr (ne_of_gt (by positivity))⟩

/-- Characterization of `PaperLib.Combinatorics.SpectralGraph.IsWalkRegular` by maximum walk entropy
at all `β : ℝ`. -/
theorem isWalkRegular_iff_forall_walkEntropy_eq_log_card [Nonempty V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ β : ℝ,
      G.walkEntropy β = Real.log (Fintype.card V) :=
  ⟨fun h β ↦ h.walkEntropy_eq_log_card β, fun h ↦
    (G.isWalkRegular_iff_forall_nonneg_walkEntropy_eq_log_card).mpr fun β _ ↦ h β⟩

end WalkEntropy

/-! ### 4. Canonical Open Conjectures and Non-Vacuity Witnesses -/

section OpenConjectures

private lemma exists_iso_fin {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (_ : NeZero n) (H : SimpleGraph (Fin n)),
      n = Fintype.card V ∧ Nonempty (H ≃g G) := by
  classical
  exact ⟨Fintype.card V, ⟨Fintype.card_ne_zero⟩, G.comap (Fintype.equivFin V).symm, rfl,
    ⟨Iso.comap (Fintype.equivFin V).symm G⟩⟩

/-- **Estrada's Unit-Temperature Walk-Entropy Conjecture** (Estrada, arXiv:1305.6836 (2013),
Conjecture 3; Kloster, Král', and Sullivan, *Linear Algebra Appl.* 546 (2018), 115–121 /
arXiv:1708.09700v1, Conjecture 4): every nonempty finite simple graph `G` is walk-regular if and
only if `G.walkEntropy 1 = Real.log (Fintype.card V)`. -/
def EstradaWalkEntropyAtOneConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ G.walkEntropy 1 = Real.log
      (Fintype.card V)

/-- Definitional unfolding of `SimpleGraph.EstradaWalkEntropyAtOneConjecture`. -/
theorem estradaWalkEntropyAtOneConjecture_def :
    EstradaWalkEntropyAtOneConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ G.walkEntropy 1 = Real.log
          (Fintype.card V) := by rfl

/-- Equivalence of `SimpleGraph.EstradaWalkEntropyAtOneConjecture` with quantification over `Fin n`.
-/
theorem estradaWalkEntropyAtOneConjecture_iff_fin :
    EstradaWalkEntropyAtOneConjecture ↔
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
        (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ G.walkEntropy 1 = Real.log n := by
  refine ⟨fun h n _ G ↦ by simpa only [Fintype.card_fin] using h G, fun h V _ _ G ↦ ?_⟩
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  rw [← iso.isWalkRegular_iff, ← iso.walkEntropy_eq 1, ← hn, h n H]

/-- Universe-polymorphic elimination of `SimpleGraph.EstradaWalkEntropyAtOneConjecture`. -/
theorem EstradaWalkEntropyAtOneConjecture.isWalkRegular_iff.{u}
    (h : EstradaWalkEntropyAtOneConjecture) {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ G.walkEntropy 1
      = Real.log (Fintype.card V) := by
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  rw [← iso.isWalkRegular_iff, ← iso.walkEntropy_eq 1, ← hn,
    estradaWalkEntropyAtOneConjecture_iff_fin.mp h n H]

/-- **Kloster–Král'–Sullivan Rational-Temperature Walk-Entropy Conjecture** (Kloster, Král', and
Sullivan, *Linear Algebra Appl.* 546 (2018), 115–121 / arXiv:1708.09700v1, Conjecture 5): every
nonempty finite simple graph `G` is walk-regular if and only if there exists `q : ℚ` with `0 < q`
and `G.walkEntropy (q : ℝ) = Real.log (Fintype.card V)`. -/
def WalkEntropyRationalTempConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∃ q : ℚ,
      0 < q ∧ G.walkEntropy (q : ℝ) = Real.log (Fintype.card V)

/-- Definitional unfolding of `SimpleGraph.WalkEntropyRationalTempConjecture`. -/
theorem walkEntropyRationalTempConjecture_def :
    WalkEntropyRationalTempConjecture ↔ ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∃ q : ℚ,
        0 < q ∧ G.walkEntropy (q : ℝ) = Real.log (Fintype.card V) := by rfl

/-- Equivalence of `SimpleGraph.WalkEntropyRationalTempConjecture` with `Fin n` quantification. -/
theorem walkEntropyRationalTempConjecture_iff_fin :
    WalkEntropyRationalTempConjecture ↔
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
        (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∃ q : ℚ,
          0 < q ∧ G.walkEntropy (q : ℝ) = Real.log n := by
  refine ⟨fun h n _ G ↦ by simpa only [Fintype.card_fin] using h G, fun h V _ _ G ↦ ?_⟩
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  rw [← iso.isWalkRegular_iff, ← hn, h n H]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ by rw [iso.walkEntropy_eq]

/-- Universe-polymorphic elimination of `SimpleGraph.WalkEntropyRationalTempConjecture`. -/
theorem WalkEntropyRationalTempConjecture.isWalkRegular_iff.{u}
    (h : WalkEntropyRationalTempConjecture) {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∃ q : ℚ,
      0 < q ∧ G.walkEntropy (q : ℝ) = Real.log (Fintype.card V) := by
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  rw [← iso.isWalkRegular_iff, ← hn, walkEntropyRationalTempConjecture_iff_fin.mp h n H]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ by rw [iso.walkEntropy_eq]

/-- `SimpleGraph.WalkEntropyRationalTempConjecture` implies
`SimpleGraph.EstradaWalkEntropyAtOneConjecture` by specializing to `q = 1`. -/
theorem WalkEntropyRationalTempConjecture.estradaWalkEntropyAtOneConjecture
    (h : WalkEntropyRationalTempConjecture) : EstradaWalkEntropyAtOneConjecture :=
  fun _ _ _ G ↦ ⟨fun hreg ↦ hreg.walkEntropy_eq_log_card 1,
    fun h1 ↦ (h G).mpr ⟨1, one_pos, by simpa using h1⟩⟩

/-- **Kloster–Král'–Sullivan Maximum-Entropy Root-Count Conjecture** (Kloster, Král', and Sullivan,
*Linear Algebra Appl.* 546 (2018), 115–121 / arXiv:1708.09700v1, Conjecture 6): for every nonempty
finite simple graph `G` that is not walk-regular, `{β : ℝ | 0 < β ∧ G.walkEntropy β = log |V|}` is
finite and has cardinality at most `Fintype.card V - 1`. -/
def WalkEntropyMaxRootsConjecture : Prop :=
  ∀ ⦃V
    : Type⦄
    [Fintype
    V] [Nonempty V] (G : SimpleGraph V), ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) →
    {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.Finite ∧
      {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.ncard ≤ Fintype.card V - 1

/-- Definitional unfolding of `SimpleGraph.WalkEntropyMaxRootsConjecture`. -/
theorem walkEntropyMaxRootsConjecture_def :
    WalkEntropyMaxRootsConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V), ¬
        (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) →
        {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.Finite ∧
          {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.ncard ≤
            Fintype.card V - 1 := by rfl

/-- Equivalence of `SimpleGraph.WalkEntropyMaxRootsConjecture` with quantification over `Fin n`. -/
theorem walkEntropyMaxRootsConjecture_iff_fin :
    WalkEntropyMaxRootsConjecture ↔
      ∀ (n
        : ℕ)
        [NeZero n] (G : SimpleGraph (Fin n)), ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular
        G) →
        {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log n}.Finite ∧
          {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log n}.ncard ≤ n - 1 := by
  refine ⟨fun h n _ G hG ↦ by simpa only [Fintype.card_fin] using h G hG, fun h V _ _ G hG ↦ ?_⟩
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  have hH : ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular H) := fun hc ↦
    hG (iso.isWalkRegular_iff.mp hc)
  have hset : {β : ℝ | 0 < β ∧ H.walkEntropy β = Real.log n} =
      {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)} := by
    ext β; simp [iso.walkEntropy_eq β, hn]
  rw [← hset, ← hn]; exact h n H hH

/-- Universe-polymorphic elimination of `SimpleGraph.WalkEntropyMaxRootsConjecture`. -/
theorem WalkEntropyMaxRootsConjecture.finite_and_ncard_le.{u}
    (h : WalkEntropyMaxRootsConjecture) {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) :
    {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.Finite ∧
      {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.ncard ≤
        Fintype.card V - 1 := by
  obtain ⟨n, _, H, hn, ⟨iso⟩⟩ := exists_iso_fin G
  have hH : ¬ (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular H) := fun hc ↦
    hG (iso.isWalkRegular_iff.mp hc)
  have hset : {β : ℝ | 0 < β ∧ H.walkEntropy β = Real.log n} =
      {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)} := by
    ext β; simp [iso.walkEntropy_eq β, hn]
  rw [← hset, ← hn]; exact walkEntropyMaxRootsConjecture_iff_fin.mp h n H hH

end OpenConjectures

section ConcreteWitnesses

/-- Concrete walk-regular witness: the four-cycle `cycleGraph 4` has maximum walk entropy
`Real.log 4` at every inverse temperature `β : ℝ`. -/
theorem walkEntropy_cycleGraph_four (β : ℝ) :
    (cycleGraph 4).walkEntropy β = Real.log 4 := by
  simpa using (isWalkRegular_cycleGraph 4).walkEntropy_eq_log_card β

private def pathGraphThreeColoring : (pathGraph 3).Coloring Bool :=
  Coloring.mk (fun i ↦ decide (i.val = 1)) fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at h ⊢

private lemma adjSpectrum_toFinset_pathGraph_three :
    (pathGraph 3).adjSpectrum.toFinset = {0, Real.sqrt 2, -Real.sqrt 2} := by
  have hchar : ((pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X * ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2))) := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℝ 1, charpoly_adjMatrix_pathGraph_add_two ℝ 0,
      charpoly_adjMatrix_pathGraph_one ℝ, charpoly_adjMatrix_pathGraph_zero ℝ,
      map_neg, sub_neg_eq_add]
    have hsq : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
      rw [sq, ← Polynomial.C_mul, Real.mul_self_sqrt (by positivity), Polynomial.C_ofNat]
    linear_combination Polynomial.X * hsq
  have h1 : Polynomial.X - Polynomial.C (Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X - Polynomial.C (-Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [adjSpectrum_eq_roots_charpoly, hchar,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero h1 h2)),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  ext θ; simp; tauto

/-- Concrete non-walk-regular witness: on `pathGraph 3`, `(pathGraph 3).walkEntropy β < Real.log 3`
for every nonzero inverse temperature `β ≠ 0`. -/
theorem walkEntropy_pathGraph_three_lt_log_three {β : ℝ} (hβ : β ≠ 0) :
    (pathGraph 3).walkEntropy β < Real.log 3 := by
  have hle : (pathGraph 3).walkEntropy β ≤ Real.log 3 := by
    simpa using (pathGraph 3).walkEntropy_le_log_card β
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsc_eq := (((pathGraph 3).walkEntropy_eq_log_card_iff β).mp (by simpa using heq)) 0 1
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hne01 : (0 : ℝ) ≠ Real.sqrt 2 := hs2_pos.ne
  have hne02 : (0 : ℝ) ≠ -Real.sqrt 2 := (neg_ne_zero.mpr hs2_pos.ne').symm
  have hne12 : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  have hsum_proj : ∀ u : Fin 3, (pathGraph 3).spectralProj 0 u u +
      (pathGraph 3).spectralProj (Real.sqrt 2) u u +
      (pathGraph 3).spectralProj (-Real.sqrt 2) u u = 1 := fun u ↦ by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M u u)
      (pathGraph 3).sum_spectralProj_eq_one
    rw [← adjSpectrum_eq_roots_charpoly, adjSpectrum_toFinset_pathGraph_three, Matrix.sum_apply,
      Matrix.one_apply_eq, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at h; linarith
  have hneg := pathGraphThreeColoring.spectralProj_neg_diag (Real.sqrt 2)
  have h0_zero : (pathGraph 3).spectralProj 0 0 0 = 1 / 2 := by
    rw [spectralProj_pathGraph_three_zero]; norm_num
  have h1_zero : (pathGraph 3).spectralProj 0 1 1 = 0 := by
    rw [spectralProj_pathGraph_three_zero]; norm_num
  have hsc_expand : ∀ u : Fin 3, (pathGraph 3).subgraphCentrality β u =
      (pathGraph 3).spectralProj 0 u u +
        (pathGraph 3).spectralProj (Real.sqrt 2) u u * Real.exp (β * Real.sqrt 2) +
        (pathGraph 3).spectralProj (-Real.sqrt 2) u u * Real.exp (β * -Real.sqrt 2) := fun u ↦ by
    rw [(pathGraph 3).subgraphCentrality_eq_sum_spectralProj,
      adjSpectrum_toFinset_pathGraph_three, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    simp only [mul_zero, Real.exp_zero, mul_one]; ring
  have h0_s2 : (pathGraph 3).spectralProj (Real.sqrt 2) 0 0 = 1 / 4 := by
    linarith [hsum_proj 0, hneg 0, h0_zero]
  have h1_s2 : (pathGraph 3).spectralProj (Real.sqrt 2) 1 1 = 1 / 2 := by
    linarith [hsum_proj 1, hneg 1, h1_zero]
  rw [hsc_expand 0, hsc_expand 1, hneg 0, hneg 1, h0_zero, h1_zero, h0_s2, h1_s2] at hsc_eq
  have hprod : Real.exp (β * Real.sqrt 2) * Real.exp (β * -Real.sqrt 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_sq : (Real.exp (β * Real.sqrt 2) - 1) ^ 2 = 0 := by
    have hmul := congrArg (fun x ↦ 4 * Real.exp (β * Real.sqrt 2) * x) hsc_eq
    nlinarith [hprod]
  have hexp_one : Real.exp (β * Real.sqrt 2) = Real.exp 0 := by
    rw [Real.exp_zero]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hexp_sq)
  exact mul_ne_zero hβ hs2_pos.ne' (Real.exp_injective hexp_one)

end ConcreteWitnesses

end SimpleGraph
