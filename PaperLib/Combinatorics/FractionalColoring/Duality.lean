module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Optimization.IntegerProgramming.Farkas
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear-Programming Duality, Rationality, and Fractional Vertex-Criticality

This module develops linear-programming duality for fractional vertex colorings of finite simple
graphs, rationality and reduced-denominator divisibility via extreme-point bases of the fractional
clique polytope, functorial monotonicity under graph morphisms, and structural properties of
fractionally vertex-critical graphs.

## Main declarations

- **Fractional cliques and weak/strong LP duality**: `SimpleGraph.IsFractionalClique`,
  `SimpleGraph.fractionalCliqueNumber`, `SimpleGraph.IsFractionalClique.sum_le_totalWeight`,
  `SimpleGraph.fractionalCliqueNumber_le_fractionalChromaticNumber`,
  `SimpleGraph.fractionalCliqueNumber_eq_fractionalChromaticNumber`,
  `SimpleGraph.exists_isFractionalClique_eq_fractionalChromaticNumber`,
  `SimpleGraph.exists_isFractionalColoring_eq_fractionalChromaticNumber`,
  `SimpleGraph.IsFractionalColoring.complementary_slackness`, and
  `SimpleGraph.IsFractionalColoring.totalWeight_eq_sum_iff`.
- **Rationality, reduced denominator, and optimal independent-set basis**:
  `SimpleGraph.fractionalChromaticNumber_mem_range_ratCast`,
  `SimpleGraph.fractionalChromaticNumberRat`, `SimpleGraph.fractionalChromaticNumberDen`,
  `SimpleGraph.exists_indepSet_matrix_det_dvd_den`, and
  `SimpleGraph.exists_indepSet_matrix_den_le_det_natAbs`.
- **Functoriality and fractional vertex-criticality**:
  `SimpleGraph.Iso.fractionalChromaticNumber_eq`, `SimpleGraph.Iso.fractionalChromaticNumberRat_eq`,
  `SimpleGraph.Iso.fractionalChromaticNumberDen_eq`,
  `SimpleGraph.fractionalChromaticNumber_induce_le`, `SimpleGraph.fractionalChromaticNumber_mono`,
  `SimpleGraph.IsFractionallyVertexCritical`,
  `SimpleGraph.exists_isFractionallyVertexCritical_induce`,
  `SimpleGraph.isFractionallyVertexCritical_of_forall_optimal_clique_pos`,
  `SimpleGraph.IsFractionallyVertexCritical.not_neighborFinset_subset`, and
  `SimpleGraph.IsFractionallyVertexCritical.nonempty_neighborFinset`.
- **Nontrivial witnesses**: `SimpleGraph.fractionalChromaticNumber_cycleGraph_five`,
  `SimpleGraph.fractionalChromaticNumberDen_cycleGraph_five`,
  `SimpleGraph.isFractionallyVertexCritical_cycleGraph_five`,
  `SimpleGraph.fractionalChromaticNumberDen_bot_fin_two`,
  `SimpleGraph.not_isFractionallyVertexCritical_bot_fin_two`, and
  `SimpleGraph.exists_isFractionalClique_and_not_bot_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Fractional Cliques and Weak / Strong LP Duality -/

section FractionalCliques

variable {V : Type*} [Fintype V]

/-- A vertex weight function `μ : V → ℝ` is a fractional clique of a finite simple graph `G` if
it is nonnegative at every vertex and sums to at most `1` on every independent set of `G`. -/
def IsFractionalClique (G : SimpleGraph V) (μ : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ μ v) ∧ ∀ S ∈ G.indepSets, ∑ v ∈ S, μ v ≤ 1

theorem isFractionalClique_def (G : SimpleGraph V) (μ : V → ℝ) :
    G.IsFractionalClique μ ↔
      (∀ v : V, 0 ≤ μ v) ∧ ∀ S ∈ G.indepSets, ∑ v ∈ S, μ v ≤ 1 := Iff.rfl

theorem IsFractionalClique.nonneg {G : SimpleGraph V} {μ : V → ℝ}
    (hμ : G.IsFractionalClique μ) (v : V) : 0 ≤ μ v := hμ.1 v

theorem IsFractionalClique.sum_le_one {G : SimpleGraph V} {μ : V → ℝ}
    (hμ : G.IsFractionalClique μ) {S : Finset V} (hS : S ∈ G.indepSets) :
    ∑ v ∈ S, μ v ≤ 1 := hμ.2 S hS

theorem IsFractionalClique.apply_le_one {G : SimpleGraph V} {μ : V → ℝ}
    (hμ : G.IsFractionalClique μ) (v : V) : μ v ≤ 1 := by
  simpa using hμ.sum_le_one (G.singleton_mem_indepSets v)

/-- The identically zero vertex weight function is a fractional clique of every finite simple
graph. -/
theorem zero_isFractionalClique (G : SimpleGraph V) : G.IsFractionalClique 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- The fractional clique number $\omega_f(G)$ of a finite simple graph `G`: the supremum of total
vertex weights over all fractional cliques of `G`. -/
noncomputable def fractionalCliqueNumber (G : SimpleGraph V) : ℝ :=
  sSup {w : ℝ | ∃ μ : V → ℝ, G.IsFractionalClique μ ∧ ∑ v : V, μ v = w}

theorem fractionalCliqueNumber_def (G : SimpleGraph V) :
    G.fractionalCliqueNumber =
      sSup {w : ℝ | ∃ μ : V → ℝ, G.IsFractionalClique μ ∧ ∑ v : V, μ v = w} :=
  rfl

private lemma bddAbove_fractionalClique_weights (G : SimpleGraph V) :
    BddAbove {w : ℝ | ∃ μ : V → ℝ, G.IsFractionalClique μ ∧ ∑ v : V, μ v = w} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro w ⟨μ, hμ, rfl⟩
  calc
    ∑ v : V, μ v ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hμ.apply_le_one v
    _ = (Fintype.card V : ℝ) := by simp

/-- Every fractional clique provides a lower bound on `G.fractionalCliqueNumber`. -/
theorem le_fractionalCliqueNumber_of_isFractionalClique {G : SimpleGraph V} {μ : V → ℝ}
    (hμ : G.IsFractionalClique μ) : ∑ v : V, μ v ≤ G.fractionalCliqueNumber :=
  le_csSup (bddAbove_fractionalClique_weights G) ⟨μ, hμ, rfl⟩

/-- General upper-bound principle for the fractional clique number: if every fractional clique of
`G` has total weight at most `c`, then `G.fractionalCliqueNumber ≤ c`. -/
theorem fractionalCliqueNumber_le_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ μ : V → ℝ, G.IsFractionalClique μ → ∑ v : V, μ v ≤ c) :
    G.fractionalCliqueNumber ≤ c := by
  refine csSup_le ⟨0, 0, G.zero_isFractionalClique, by simp⟩ ?_
  rintro w ⟨μ, hμ, rfl⟩
  exact h μ hμ

/-- The fractional clique number of a finite simple graph is nonnegative. -/
theorem fractionalCliqueNumber_nonneg (G : SimpleGraph V) : 0 ≤ G.fractionalCliqueNumber := by
  simpa using le_fractionalCliqueNumber_of_isFractionalClique G.zero_isFractionalClique

private lemma vertexWeight_eq_sum_indepSets_ite [DecidableEq V] (G : SimpleGraph V)
    (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets, if v ∈ S then γ S else 0 := by
  rw [vertexWeight_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [mem_indepSets_iff]

private lemma sum_mul_vertexWeight_eq_sum_indepSets (G : SimpleGraph V)
    (μ : V → ℝ) (γ : Finset V → ℝ) :
    ∑ v : V, μ v * G.vertexWeight γ v = ∑ S ∈ G.indepSets, (∑ v ∈ S, μ v) * γ S := by
  classical
  calc
    ∑ v : V, μ v * G.vertexWeight γ v
        = ∑ v : V, ∑ S ∈ G.indepSets, μ v * (if v ∈ S then γ S else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [vertexWeight_eq_sum_indepSets_ite, Finset.mul_sum]
    _ = ∑ S ∈ G.indepSets, ∑ v : V, μ v * (if v ∈ S then γ S else 0) := Finset.sum_comm
    _ = ∑ S ∈ G.indepSets, (∑ v ∈ S, μ v) * γ S :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.sum_mul]
            trans ∑ v : V, if v ∈ S then μ v * γ S else 0
            · exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
            · simp [Finset.sum_ite_mem]

/-- **Weak LP duality**: the total weight of any fractional clique is at most the total weight of
any fractional coloring. -/
theorem IsFractionalClique.sum_le_totalWeight {G : SimpleGraph V} {μ : V → ℝ}
    {γ : Finset V → ℝ} (hμ : G.IsFractionalClique μ) (hγ : G.IsFractionalColoring γ) :
    ∑ v : V, μ v ≤ G.totalWeight γ := by
  calc
    ∑ v : V, μ v ≤ ∑ v : V, μ v * G.vertexWeight γ v :=
      Finset.sum_le_sum fun v _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hγ.one_le_vertexWeight v) (hμ.nonneg v)
    _ = ∑ S ∈ G.indepSets, (∑ v ∈ S, μ v) * γ S :=
      sum_mul_vertexWeight_eq_sum_indepSets G μ γ
    _ ≤ ∑ S ∈ G.indepSets, γ S :=
      Finset.sum_le_sum fun S hS ↦ by
        simpa using mul_le_mul_of_nonneg_right (hμ.sum_le_one hS) (hγ.nonneg hS)
    _ = G.totalWeight γ := (G.totalWeight_def γ).symm

/-- Weak LP duality between the fractional clique number and the fractional chromatic number. -/
theorem fractionalCliqueNumber_le_fractionalChromaticNumber (G : SimpleGraph V) :
    G.fractionalCliqueNumber ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber_of_forall fun _ hγ ↦
    fractionalCliqueNumber_le_of_forall fun _ hμ ↦ hμ.sum_le_totalWeight hγ

/-- **Complementary slackness** (forward direction): if a fractional coloring `γ` and a fractional
clique `μ` have equal total weights, then every positively weighted independent set has clique
weight `1` and every positively weighted vertex has coloring weight `1`. -/
theorem IsFractionalColoring.complementary_slackness {G : SimpleGraph V}
    {γ : Finset V → ℝ} {μ : V → ℝ}
    (hγ : G.IsFractionalColoring γ) (hμ : G.IsFractionalClique μ)
    (heq : G.totalWeight γ = ∑ v : V, μ v) :
    (∀ S ∈ G.indepSets, 0 < γ S → ∑ v ∈ S, μ v = 1) ∧
      (∀ v : V, 0 < μ v → G.vertexWeight γ v = 1) := by
  have h1 : ∀ v ∈ (Finset.univ : Finset V), μ v ≤ μ v * G.vertexWeight γ v :=
    fun v _ ↦ by simpa using mul_le_mul_of_nonneg_left (hγ.one_le_vertexWeight v) (hμ.nonneg v)
  have h2 : ∀ S ∈ G.indepSets, (∑ v ∈ S, μ v) * γ S ≤ γ S := fun S hS ↦ by
    simpa using mul_le_mul_of_nonneg_right (hμ.sum_le_one hS) (hγ.nonneg hS)
  have hsum1 := Finset.sum_le_sum h1
  have hsum2 := Finset.sum_le_sum h2
  have hmid := sum_mul_vertexWeight_eq_sum_indepSets G μ γ
  rw [totalWeight_def] at heq
  have hS_eq := (Finset.sum_eq_sum_iff_of_le h2).mp (by linarith)
  have hv_eq := (Finset.sum_eq_sum_iff_of_le h1).mp (by linarith)
  refine ⟨fun S hS hγpos ↦ mul_right_cancel₀ hγpos.ne' (by simpa using hS_eq S hS),
    fun v hμpos ↦ mul_left_cancel₀ hμpos.ne'
      (by simpa using (hv_eq v (Finset.mem_univ v)).symm)⟩

/-- **Complementary slackness characterization**: a fractional coloring `γ` and a fractional clique
`μ` attain equal total weight if and only if every positively weighted independent set has clique
weight `1` and every positively weighted vertex has coloring weight `1`. -/
theorem IsFractionalColoring.totalWeight_eq_sum_iff {G : SimpleGraph V}
    {γ : Finset V → ℝ} {μ : V → ℝ}
    (hγ : G.IsFractionalColoring γ) (hμ : G.IsFractionalClique μ) :
    G.totalWeight γ = ∑ v : V, μ v ↔
      (∀ S ∈ G.indepSets, 0 < γ S → ∑ v ∈ S, μ v = 1) ∧
        (∀ v : V, 0 < μ v → G.vertexWeight γ v = 1) := by
  refine ⟨hγ.complementary_slackness hμ, fun ⟨hS, hv⟩ ↦ ?_⟩
  have hleft : ∑ v : V, μ v = ∑ v : V, μ v * G.vertexWeight γ v :=
    Finset.sum_congr rfl fun v _ ↦ by
      rcases (hμ.nonneg v).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [hv v hpos, mul_one]
  have hright : ∑ S ∈ G.indepSets, (∑ v ∈ S, μ v) * γ S = G.totalWeight γ := by
    rw [totalWeight_def]
    refine Finset.sum_congr rfl fun S hSmem ↦ ?_
    rcases (hγ.nonneg hSmem).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [hS S hSmem hpos, one_mul]
  rw [← hright, ← sum_mul_vertexWeight_eq_sum_indepSets G μ γ, ← hleft]

private noncomputable def cliquePolytopeMatrix (G : SimpleGraph V) :
    Matrix (V ⊕ G.indepSets) V ℤ := by
  classical
  exact Matrix.of fun r u ↦
    Sum.elim (fun v ↦ if u = v then -1 else 0) (fun S ↦ if u ∈ S.val then 1 else 0) r

private def cliquePolytopeRhs (G : SimpleGraph V) : V ⊕ G.indepSets → ℤ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private lemma cliquePolytopeMatrix_mulVec_inl (G : SimpleGraph V) (μ : V → ℝ) (v : V) :
    ((G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ μ) (Sum.inl v) = -μ v := by
  classical
  simp [cliquePolytopeMatrix, Matrix.mulVec, dotProduct]

private lemma cliquePolytopeMatrix_mulVec_inr (G : SimpleGraph V) (μ : V → ℝ)
    (S : G.indepSets) :
    ((G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ μ) (Sum.inr S) =
      ∑ v ∈ S.val, μ v := by
  classical
  simp [cliquePolytopeMatrix, Matrix.mulVec, dotProduct, Finset.sum_ite_mem]

private lemma mem_cliquePolytope_iff (G : SimpleGraph V) (μ : V → ℝ) :
    μ ∈ (G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (G.cliquePolytopeRhs r : ℝ)) ↔ G.IsFractionalClique μ := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, isFractionalClique_def]
  simp only [Sum.forall, Subtype.forall, cliquePolytopeMatrix_mulVec_inl,
    cliquePolytopeMatrix_mulVec_inr, cliquePolytopeRhs, Sum.elim_inl, Sum.elim_inr,
    Int.cast_zero, Int.cast_one, neg_nonpos]

private lemma exists_extreme_optimal_fractionalClique (G : SimpleGraph V) :
    ∃ μ ∈ Set.extremePoints ℝ
        ((G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun r ↦ (G.cliquePolytopeRhs r : ℝ))),
      μ ∈ ratPoints V ∧
      G.IsFractionalClique μ ∧
      ∀ μ' : V → ℝ, G.IsFractionalClique μ' → ∑ v : V, μ' v ≤ ∑ v : V, μ v := by
  let P : Set (V → ℝ) :=
    (G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun r ↦ (G.cliquePolytopeRhs r : ℝ))
  have hP_rat :
      TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft V) P :=
    isRationalPolyhedron_int_halfspacePolyhedron G.cliquePolytopeMatrix G.cliquePolytopeRhs
  have hP_ne : P.Nonempty := ⟨0, (mem_cliquePolytope_iff G 0).mpr G.zero_isFractionalClique⟩
  have hP_bdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V → ℝ)]
    refine ⟨1, fun μ hμ ↦ ?_⟩
    have hfc : G.IsFractionalClique μ := (mem_cliquePolytope_iff G μ).mp hμ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (hfc.nonneg v)]
    exact hfc.apply_le_one v
  obtain ⟨μ, hμ_ext, hμ_rat, hμ_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hP_rat hP_bdd hP_ne (fun _ : V ↦ 1)
  have hμ_fc : G.IsFractionalClique μ := (mem_cliquePolytope_iff G μ).mp hμ_ext.1
  refine ⟨μ, hμ_ext, hμ_rat, hμ_fc, fun μ' hμ' ↦ ?_⟩
  simpa [dotProduct] using hμ_max ((mem_cliquePolytope_iff G μ').mpr hμ')

private lemma exists_isFractionalColoring_totalWeight_le_of_max_clique (G : SimpleGraph V)
    {c : ℝ} (hmax : ∀ μ : V → ℝ, G.IsFractionalClique μ → ∑ v : V, μ v ≤ c) :
    ∃ γ : Finset V → ℝ, G.IsFractionalColoring γ ∧ G.totalWeight γ ≤ c := by
  classical
  let A : Matrix (V ⊕ Unit) G.indepSets ℝ :=
    Matrix.of fun r S ↦
      Sum.elim (fun v ↦ if v ∈ S.val then (-1 : ℝ) else 0) (fun _ ↦ 1) r
  let b : V ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ c)
  have hdual : ∀ y : V ⊕ Unit → ℝ, 0 ≤ y → 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y := by
    intro y hy0 hAy
    let u : V → ℝ := fun v ↦ y (Sum.inl v)
    let t : ℝ := y (Sum.inr ())
    have hu0 : ∀ v : V, 0 ≤ u v := fun v ↦ hy0 (Sum.inl v)
    have hS_le : ∀ S ∈ G.indepSets, ∑ v ∈ S, u v ≤ t := by
      intro S hS
      have h := hAy ⟨S, hS⟩
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        one_mul, ite_mul, neg_mul, zero_mul, Pi.zero_apply] at h
      have hsum : (∑ v : V, if v ∈ S then -u v else 0) = -∑ v ∈ S, u v := by
        simp [Finset.sum_ite_mem, Finset.sum_neg_distrib]
      rw [hsum] at h
      linarith
    have hdot : b ⬝ᵥ y = c * t - ∑ v : V, u v := by
      simp [b, u, t, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_comm]
    rw [hdot, sub_nonneg]
    have ht0 : 0 ≤ t := hy0 (Sum.inr ())
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have hu_zero : ∀ v : V, u v = 0 := fun v ↦ by
        have hv := hS_le {v} (G.singleton_mem_indepSets v)
        simp only [Finset.sum_singleton, ← ht_zero] at hv
        exact le_antisymm hv (hu0 v)
      simp [hu_zero, ← ht_zero]
    · let μ : V → ℝ := fun v ↦ t⁻¹ * u v
      have hμ : G.IsFractionalClique μ := by
        refine ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hu0 v), fun S hS ↦ ?_⟩
        calc
          ∑ v ∈ S, t⁻¹ * u v = t⁻¹ * ∑ v ∈ S, u v := (Finset.mul_sum ..).symm
          _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left (hS_le S hS) (inv_nonneg.mpr ht_pos.le)
          _ = 1 := inv_mul_cancel₀ ht_pos.ne'
      have hle := hmax μ hμ
      rw [show ∑ v : V, μ v = t⁻¹ * ∑ v : V, u v from (Finset.mul_sum ..).symm] at hle
      have hmul := mul_le_mul_of_nonneg_left hle ht_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm] at hmul
      exact hmul
  obtain ⟨x, hx0, hAx⟩ := (A.exists_nonneg_mulVec_le_iff b).mpr hdual
  let γ : Finset V → ℝ := fun S ↦ if hS : S ∈ G.indepSets then x ⟨S, hS⟩ else 0
  have hγ_apply (S : G.indepSets) : γ S.val = x S := dite_eq_left_of_eq_true (eq_true S.property)
  have hγ_tot : G.totalWeight γ = ∑ S : G.indepSets, x S := by
    rw [totalWeight_def, ← Finset.sum_coe_sort G.indepSets]
    exact Finset.sum_congr rfl fun S _ ↦ hγ_apply S
  have hγ_vw : ∀ v : V, 1 ≤ G.vertexWeight γ v := fun v ↦ by
    have hv := hAx (Sum.inl v)
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul, neg_mul,
      one_mul, zero_mul] at hv
    rw [vertexWeight_eq_sum_indepSets_ite, ← Finset.sum_coe_sort G.indepSets]
    have hsum : (∑ S : G.indepSets, if v ∈ S.val then -x S else 0) =
        -∑ S : G.indepSets, if v ∈ S.val then γ S.val else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [hγ_apply S]
    rw [hsum] at hv
    linarith
  exact ⟨γ, ⟨fun S hS ↦ (hγ_apply ⟨S, hS⟩).symm ▸ hx0 ⟨S, hS⟩, hγ_vw⟩,
    by have ht := hAx (Sum.inr ()); simpa [A, b, Matrix.mulVec, dotProduct, hγ_tot] using ht⟩

/-- **Strong LP duality**: for every finite simple graph `G`, the fractional clique number equals
the fractional chromatic number. -/
theorem fractionalCliqueNumber_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    G.fractionalCliqueNumber = G.fractionalChromaticNumber := by
  obtain ⟨μ, _, _, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalClique G
  obtain ⟨γ, hγ, hγ_le⟩ := exists_isFractionalColoring_totalWeight_le_of_max_clique G hμ_max
  have hle1 := G.fractionalCliqueNumber_le_fractionalChromaticNumber
  have hle2 := (fractionalChromaticNumber_le_totalWeight hγ).trans hγ_le
  have hle3 := le_fractionalCliqueNumber_of_isFractionalClique hμ
  linarith

/-- Every finite simple graph admits an optimal fractional clique attaining
`G.fractionalChromaticNumber`. -/
theorem exists_isFractionalClique_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    ∃ μ : V → ℝ, G.IsFractionalClique μ ∧
      ∑ v : V, μ v = G.fractionalChromaticNumber := by
  obtain ⟨μ, _, _, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalClique G
  refine ⟨μ, hμ, ?_⟩
  rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  exact le_antisymm (le_fractionalCliqueNumber_of_isFractionalClique hμ)
    (fractionalCliqueNumber_le_of_forall hμ_max)

/-- Every finite simple graph admits an optimal fractional coloring attaining
`G.fractionalChromaticNumber`. -/
theorem exists_isFractionalColoring_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    ∃ γ : Finset V → ℝ, G.IsFractionalColoring γ ∧
      G.totalWeight γ = G.fractionalChromaticNumber := by
  obtain ⟨γ, hγ, hγ_le⟩ := exists_isFractionalColoring_totalWeight_le_of_max_clique G
    (c := G.fractionalChromaticNumber) fun μ hμ ↦ by
      rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
      exact le_fractionalCliqueNumber_of_isFractionalClique hμ
  exact ⟨γ, hγ, le_antisymm hγ_le (fractionalChromaticNumber_le_totalWeight hγ)⟩

end FractionalCliques

/-! ### 2. Rationality, Reduced Denominator, and Optimal Independent-Set Basis -/

section RationalityAndBasis

variable {V : Type*} [Fintype V]

/-- The fractional chromatic number of any finite simple graph is a rational number. -/
theorem fractionalChromaticNumber_mem_range_ratCast (G : SimpleGraph V) :
    ∃ q : ℚ, (q : ℝ) = G.fractionalChromaticNumber := by
  obtain ⟨μ, _, hμ_rat, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalClique G
  choose q hq using mem_ratPoints_iff.mp hμ_rat
  refine ⟨∑ v : V, q v, ?_⟩
  have hsum : ((∑ v : V, q v : ℚ) : ℝ) = ∑ v : V, μ v := by
    push_cast; exact Finset.sum_congr rfl fun v _ ↦ hq v
  rw [hsum, ← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  exact le_antisymm (le_fractionalCliqueNumber_of_isFractionalClique hμ)
    (fractionalCliqueNumber_le_of_forall hμ_max)

/-- The fractional chromatic number of a finite simple graph `G` as a rational number. -/
noncomputable def fractionalChromaticNumberRat (G : SimpleGraph V) : ℚ :=
  Classical.choose G.fractionalChromaticNumber_mem_range_ratCast

theorem fractionalChromaticNumberRat_def (G : SimpleGraph V) :
    G.fractionalChromaticNumberRat =
      Classical.choose G.fractionalChromaticNumber_mem_range_ratCast :=
  rfl

@[simp]
theorem coe_fractionalChromaticNumberRat (G : SimpleGraph V) :
    (G.fractionalChromaticNumberRat : ℝ) = G.fractionalChromaticNumber :=
  Classical.choose_spec G.fractionalChromaticNumber_mem_range_ratCast

theorem fractionalChromaticNumberRat_eq_iff (G : SimpleGraph V) (q : ℚ) :
    G.fractionalChromaticNumberRat = q ↔ G.fractionalChromaticNumber = (q : ℝ) := by
  constructor
  · rintro rfl; exact G.coe_fractionalChromaticNumberRat.symm
  · intro hq; exact Rat.cast_injective (α := ℝ) (G.coe_fractionalChromaticNumberRat.trans hq)

/-- The reduced denominator of the rational fractional chromatic number of a finite simple
graph `G`. -/
noncomputable def fractionalChromaticNumberDen (G : SimpleGraph V) : ℕ :=
  G.fractionalChromaticNumberRat.den

theorem fractionalChromaticNumberDen_def (G : SimpleGraph V) :
    G.fractionalChromaticNumberDen = G.fractionalChromaticNumberRat.den :=
  rfl

/-- The reduced denominator of `G.fractionalChromaticNumber` is always positive. -/
theorem fractionalChromaticNumberDen_pos (G : SimpleGraph V) :
    0 < G.fractionalChromaticNumberDen :=
  G.fractionalChromaticNumberRat.den_pos

/-- If `G.fractionalChromaticNumber` equals the cast of a rational number `q`, then its reduced
denominator equals `q.den`. -/
theorem fractionalChromaticNumberDen_eq_of_eq_rat {G : SimpleGraph V} {q : ℚ}
    (hq : G.fractionalChromaticNumber = (q : ℝ)) :
    G.fractionalChromaticNumberDen = q.den := by
  rw [fractionalChromaticNumberDen_def, (G.fractionalChromaticNumberRat_eq_iff q).mpr hq]

/-- **Optimal independent-set basis theorem**: for any finite simple graph `G` on `V`, there
exists a `V`-indexed family of independent sets of `G` whose `{0, 1}` incidence matrix `A` has
nonzero integer determinant divisible by the reduced denominator of `χ_f(G)`. -/
theorem exists_indepSet_matrix_det_dvd_den [DecidableEq V] (G : SimpleGraph V) :
    ∃ S : V → Finset V, (∀ j : V, S j ∈ G.indepSets) ∧
      let A : Matrix V V ℤ := Matrix.of fun i j ↦ if i ∈ S j then 1 else 0
      A.det ≠ 0 ∧ (G.fractionalChromaticNumberDen : ℤ) ∣ A.det := by
  classical
  obtain ⟨μ, hμ_ext, _, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalClique G
  have hμ_sum : ∑ v : V, μ v = G.fractionalChromaticNumber := by
    rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
    exact le_antisymm (le_fractionalCliqueNumber_of_isFractionalClique hμ)
      (fractionalCliqueNumber_le_of_forall hμ_max)
  have hactive_ker := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hμ_ext).2
  let Iact : Set (V ⊕ G.indepSets) :=
    {r | ((G.cliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ μ) r =
      (G.cliquePolytopeRhs r : ℝ)}
  let setOfRow : V ⊕ G.indepSets → Finset V := Sum.elim (fun v ↦ {v}) (fun S ↦ S.val)
  let rhsOfRow : V ⊕ G.indepSets → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let rowVec : Iact → (V → ℝ) := fun r u ↦ if u ∈ setOfRow r.val then 1 else 0
  have hset_indep : ∀ r : V ⊕ G.indepSets, setOfRow r ∈ G.indepSets := fun r ↦ by
    cases r with
    | inl v => exact G.singleton_mem_indepSets v
    | inr S => exact S.property
  have hrow_eq : ∀ r : Iact, ∑ u ∈ setOfRow r.val, μ u = (rhsOfRow r.val : ℝ) := by
    rintro ⟨r, hr⟩
    dsimp only [Iact, Set.mem_ofPred_eq] at hr
    cases r with
    | inl v =>
      rw [cliquePolytopeMatrix_mulVec_inl] at hr
      simp only [cliquePolytopeRhs, Sum.elim_inl, Int.cast_zero, neg_eq_zero] at hr
      simp [setOfRow, rhsOfRow, hr]
    | inr S =>
      rw [cliquePolytopeMatrix_mulVec_inr] at hr
      simpa [setOfRow, rhsOfRow, cliquePolytopeRhs] using hr
  have hspan : Submodule.span ℝ (Set.range rowVec) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let w : V → ℝ := fun u ↦ f (Pi.single u 1)
    have hdot (x : V → ℝ) : x ⬝ᵥ w = f x := by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw0 : w = 0 := by
      refine hactive_ker w fun r hr ↦ ?_
      have hfr : rowVec ⟨r, hr⟩ ⬝ᵥ w = 0 := by
        rw [hdot]; exact hle (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
      cases r with
      | inl v =>
        rw [cliquePolytopeMatrix_mulVec_inl]
        have hv : w v = 0 := by simpa [rowVec, setOfRow, dotProduct] using hfr
        simp [hv]
      | inr S =>
        rw [cliquePolytopeMatrix_mulVec_inr]
        have hsum : rowVec ⟨Sum.inr S, hr⟩ ⬝ᵥ w = ∑ v ∈ S.val, w v := by
          trans ∑ i : V, if i ∈ S.val then w i else 0
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (if i ∈ S.val then (1 : ℝ) else 0) * w i = _
            by_cases hi : i ∈ S.val <;> simp [hi]
          · simp [Finset.sum_ite_mem]
        exact hsum.symm.trans hfr
    exact hf0 <| LinearMap.ext fun x ↦ by rw [← hdot x, hw0, dotProduct_zero]; rfl
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range rowVec)
  have hs_span_top : Submodule.span ℝ s = ⊤ := hs_span.trans hspan
  have hs_fin : s.Finite := (Set.finite_range rowVec).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let bs : Module.Basis s ℝ (V → ℝ) := Module.Basis.mk hs_li <| by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hs_span_top.ge
  have hcard : Fintype.card V = Fintype.card s := by
    have h1 := Module.finrank_eq_card_basis bs
    have h2 : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
    omega
  let e : V ≃ s := Fintype.equivOfCardEq hcard
  choose idx hidx using fun j : V ↦ hs_sub (e j).property
  let S : V → Finset V := fun j ↦ setOfRow (idx j).val
  let c : V → ℤ := fun j ↦ rhsOfRow (idx j).val
  let B : Matrix V V ℤ := Matrix.of fun j i ↦ if i ∈ S j then 1 else 0
  let Bℝ : Matrix V V ℝ := B.map (Int.cast : ℤ → ℝ)
  have hBℝ_row : Bℝ.row = fun j ↦ (e j : V → ℝ) := by
    ext j i
    have hji : Bℝ.row j i = if i ∈ setOfRow (idx j).val then (1 : ℝ) else 0 := by
      simp [Bℝ, B, S, Matrix.row, apply_ite]
    rw [hji]
    simpa [rowVec] using congrFun (hidx j) i
  have hBℝ_li : LinearIndependent ℝ Bℝ.row := hBℝ_row ▸ hs_li.comp e e.injective
  have hBℝ_det_ne : Bℝ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Bℝ).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hBℝ_li)).ne_zero
  have hB_det_cast : (B.det : ℝ) = Bℝ.det := by
    simpa [Bℝ] using (Int.castRingHom ℝ).map_det B
  have hB_det_ne : B.det ≠ 0 := fun h0 ↦
    hBℝ_det_ne (by rw [← hB_det_cast, h0, Int.cast_zero])
  have hBμ : Bℝ *ᵥ μ = fun j ↦ (c j : ℝ) := by
    ext j
    have hrow : (Bℝ *ᵥ μ) j = ∑ i ∈ S j, μ i := by
      simp [Bℝ, B, Matrix.mulVec, dotProduct, Finset.sum_ite_mem]
    rw [hrow]; exact hrow_eq (idx j)
  have hadj_mul : (B.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (c j : ℝ)) =
      (B.det : ℝ) • μ := by
    have hadj_cast : B.adjugate.map (Int.cast : ℤ → ℝ) = Bℝ.adjugate := by
      simpa [Bℝ] using (Int.castRingHom ℝ).map_adjugate B
    rw [hadj_cast, ← hBμ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, hB_det_cast]
  have hcoord (i : V) : (((B.adjugate *ᵥ c) i : ℤ) : ℝ) = (B.det : ℝ) * μ i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hadj_mul i
  let k : ℤ := ∑ i : V, (B.adjugate *ᵥ c) i
  have hk_real : (k : ℝ) = (B.det : ℝ) * G.fractionalChromaticNumber := by
    calc
      (k : ℝ) = ∑ i : V, (((B.adjugate *ᵥ c) i : ℤ) : ℝ) := by simp [k]
      _ = ∑ i : V, (B.det : ℝ) * μ i := Finset.sum_congr rfl fun i _ ↦ hcoord i
      _ = (B.det : ℝ) * ∑ i : V, μ i := (Finset.mul_sum ..).symm
      _ = (B.det : ℝ) * G.fractionalChromaticNumber := by rw [hμ_sum]
  let q : ℚ := G.fractionalChromaticNumberRat
  have hk_rat : (k : ℚ) = (B.det : ℚ) * q := Rat.cast_injective (α := ℝ) <| by
    simpa [q, G.coe_fractionalChromaticNumberRat] using hk_real
  have hmul_int : (k : ℤ) * (q.den : ℤ) = B.det * q.num := by
    have hq_lhs : (k : ℚ) * (q.den : ℚ) = (B.det : ℚ) * (q.num : ℚ) := by
      rw [hk_rat, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast hq_lhs
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [Int.gcd] using q.reduced
  have hdvd_B : (G.fractionalChromaticNumberDen : ℤ) ∣ B.det :=
    hcop.dvd_of_dvd_mul_right ⟨k, by linarith⟩
  refine ⟨S, fun j ↦ hset_indep (idx j).val, ?_⟩
  dsimp only
  have hAt : (Matrix.of fun i j ↦ if i ∈ S j then (1 : ℤ) else 0) = Bᵀ := rfl
  rw [hAt, Matrix.det_transpose]
  exact ⟨hB_det_ne, hdvd_B⟩

/-- Corollary of `exists_indepSet_matrix_det_dvd_den`: the reduced denominator of `χ_f(G)` is at
most `|det A|` for some nonsingular `{0, 1}` independent-set incidence matrix `A` of `G`. -/
theorem exists_indepSet_matrix_den_le_det_natAbs [DecidableEq V] (G : SimpleGraph V) :
    ∃ S : V → Finset V, (∀ j : V, S j ∈ G.indepSets) ∧
      let A : Matrix V V ℤ := Matrix.of fun i j ↦ if i ∈ S j then 1 else 0
      A.det ≠ 0 ∧ G.fractionalChromaticNumberDen ≤ A.det.natAbs := by
  obtain ⟨S, hS, hdet_ne, hdvd⟩ := G.exists_indepSet_matrix_det_dvd_den
  exact ⟨S, hS, hdet_ne, Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) (Int.natCast_dvd.mp hdvd)⟩

end RationalityAndBasis

/-! ### 3. Graph Functoriality and Fractional Vertex-Criticality -/

section FunctorialityAndCriticality

private lemma fractionalCliqueNumber_le_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.fractionalCliqueNumber ≤ G₂.fractionalCliqueNumber := by
  refine fractionalCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  let μ₂ : V₂ → ℝ := fun v ↦ μ (e.symm v)
  have hμ₂ : G₂.IsFractionalClique μ₂ := by
    refine ⟨fun v ↦ hμ.nonneg (e.symm v), fun S hS ↦ ?_⟩
    let S₁ : Finset V₁ := S.map e.symm.toEquiv.toEmbedding
    have hS₁ : S₁ ∈ G₁.indepSets := by
      rw [mem_indepSets_iff] at hS ⊢
      intro x hx y hy hxy hadj
      simp only [S₁, Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hS hx' hy' (fun h ↦ hxy (by rw [h])) (e.symm.map_rel_iff.mp hadj)
    rw [show ∑ v ∈ S, μ₂ v = ∑ u ∈ S₁, μ u by simp [S₁, μ₂, Finset.sum_map]]
    exact hμ.sum_le_one hS₁
  exact (Equiv.sum_comp e.symm.toEquiv μ) ▸
    le_fractionalCliqueNumber_of_isFractionalClique hμ₂

/-- Isomorphic finite simple graphs have equal fractional chromatic numbers. -/
theorem Iso.fractionalChromaticNumber_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.fractionalChromaticNumber = G₂.fractionalChromaticNumber := by
  rw [← G₁.fractionalCliqueNumber_eq_fractionalChromaticNumber,
    ← G₂.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  exact le_antisymm (fractionalCliqueNumber_le_of_iso e)
    (fractionalCliqueNumber_le_of_iso e.symm)

/-- Isomorphic finite simple graphs have equal rational fractional chromatic numbers. -/
theorem Iso.fractionalChromaticNumberRat_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.fractionalChromaticNumberRat = G₂.fractionalChromaticNumberRat :=
  (G₁.fractionalChromaticNumberRat_eq_iff _).mpr
    (e.fractionalChromaticNumber_eq.trans G₂.coe_fractionalChromaticNumberRat.symm)

/-- Isomorphic finite simple graphs have equal reduced fractional chromatic denominators. -/
theorem Iso.fractionalChromaticNumberDen_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.fractionalChromaticNumberDen = G₂.fractionalChromaticNumberDen := by
  rw [fractionalChromaticNumberDen_def, fractionalChromaticNumberDen_def,
    e.fractionalChromaticNumberRat_eq]

variable {V : Type*} [Fintype V]

private lemma isFractionalClique_extend_zero {G : SimpleGraph V} {s : Set V}
    [Fintype s] [DecidablePred (· ∈ s)] {μ : s → ℝ}
    (hμ : (G.induce s).IsFractionalClique μ) :
    G.IsFractionalClique (fun v : V ↦ if hv : v ∈ s then μ ⟨v, hv⟩ else 0) ∧
      (∑ v : V, if hv : v ∈ s then μ ⟨v, hv⟩ else 0) = ∑ x : s, μ x := by
  classical
  let μ' : V → ℝ := fun v ↦ if hv : v ∈ s then μ ⟨v, hv⟩ else 0
  have hsum_set (S : Finset V) :
      ∑ v ∈ S, μ' v = ∑ x ∈ Finset.univ.filter (fun x : s ↦ x.val ∈ S), μ x := by
    have hsub : ∑ v ∈ S, μ' v = ∑ v ∈ S.filter (· ∈ s), μ' v := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp [μ']; split_ifs <;> rfl
    have hmap : (Finset.univ.filter fun x : s ↦ x.val ∈ S).map
        ⟨Subtype.val, Subtype.val_injective⟩ = S.filter (· ∈ s) := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨w, hw, hwS, hwv⟩ ↦ hwv ▸ ⟨hwS, hw⟩,
        fun ⟨hvS, hvs⟩ ↦ ⟨v, hvs, hvS, rfl⟩⟩
    rw [hsub, ← hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [μ', x.property]
  refine ⟨⟨fun v ↦ by
    dsimp [μ']; split_ifs with hv
    · exact hμ.nonneg ⟨v, hv⟩
    · exact le_rfl,
    fun S hS ↦ ?_⟩, by simpa using hsum_set Finset.univ⟩
  let T : Finset s := Finset.univ.filter fun x : s ↦ x.val ∈ S
  have hT : T ∈ (G.induce s).indepSets := by
    rw [mem_indepSets_iff] at hS ⊢
    intro x hx y hy hxy hadj
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
    exact hS hx hy (Subtype.coe_ne_coe.mpr hxy) hadj
  rw [hsum_set S]
  exact hμ.sum_le_one hT

/-- **Induced subgraph monotonicity**: the fractional chromatic number of any induced subgraph of
`G` is at most that of `G`. -/
theorem fractionalChromaticNumber_induce_le (G : SimpleGraph V) (s : Set V) [Fintype s] :
    (G.induce s).fractionalChromaticNumber ≤ G.fractionalChromaticNumber := by
  classical
  rw [← (G.induce s).fractionalCliqueNumber_eq_fractionalChromaticNumber,
    ← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  refine fractionalCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  obtain ⟨hμ', hsum⟩ := isFractionalClique_extend_zero hμ
  exact hsum ▸ le_fractionalCliqueNumber_of_isFractionalClique hμ'

/-- **Subgraph monotonicity**: adding edges to a finite simple graph cannot decrease its
fractional chromatic number. -/
theorem fractionalChromaticNumber_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.fractionalChromaticNumber ≤ G₂.fractionalChromaticNumber := by
  rw [← G₁.fractionalCliqueNumber_eq_fractionalChromaticNumber,
    ← G₂.fractionalCliqueNumber_eq_fractionalChromaticNumber]
  refine fractionalCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  have hμ₂ : G₂.IsFractionalClique μ :=
    ⟨hμ.nonneg, fun S hS ↦ hμ.sum_le_one <| mem_indepSets_iff.mpr fun x hx y hy hxy hadj ↦
      (mem_indepSets_iff.mp hS) hx hy hxy (h hadj)⟩
  exact le_fractionalCliqueNumber_of_isFractionalClique hμ₂

/-- A finite simple graph `G` is fractionally vertex-critical if deleting any single vertex
strictly decreases its fractional chromatic number. -/
def IsFractionallyVertexCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V,
    let _ : Fintype {u : V | u ≠ v} := Fintype.ofFinite _
    (G.induce {u : V | u ≠ v}).fractionalChromaticNumber < G.fractionalChromaticNumber

theorem isFractionallyVertexCritical_def (G : SimpleGraph V) :
    G.IsFractionallyVertexCritical ↔
      ∀ v : V,
        let _ : Fintype {u : V | u ≠ v} := Fintype.ofFinite _
        (G.induce {u : V | u ≠ v}).fractionalChromaticNumber < G.fractionalChromaticNumber :=
  Iff.rfl

theorem isFractionallyVertexCritical_iff (G : SimpleGraph V)
    [∀ v : V, Fintype {u : V | u ≠ v}] :
    G.IsFractionallyVertexCritical ↔
      ∀ v : V, (G.induce {u : V | u ≠ v}).fractionalChromaticNumber <
        G.fractionalChromaticNumber := by
  refine forall_congr' fun v ↦ ?_
  dsimp only
  have hinst : @fractionalChromaticNumber {u : V | u ≠ v} (Fintype.ofFinite _)
      (G.induce {u : V | u ≠ v}) =
      (G.induce {u : V | u ≠ v}).fractionalChromaticNumber :=
    congrArg (fun inst ↦ @fractionalChromaticNumber _ inst _) (Subsingleton.elim _ _)
  rw [hinst]

/-- Every finite simple graph contains a fractionally vertex-critical induced subgraph with the
same fractional chromatic number. -/
theorem exists_isFractionallyVertexCritical_induce (G : SimpleGraph V) :
    ∃ s : Finset V,
      (G.induce (s : Set V)).fractionalChromaticNumber = G.fractionalChromaticNumber ∧
      (G.induce (s : Set V)).IsFractionallyVertexCritical := by
  classical
  let T : Finset (Finset V) := Finset.univ.filter fun t : Finset V ↦
    (G.induce (t : Set V)).fractionalChromaticNumber = G.fractionalChromaticNumber
  have huniv_iso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have huniv_mem : Finset.univ ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_iso.fractionalChromaticNumber_eq⟩
  obtain ⟨s, hs_mem, hs_min⟩ :=
    Finset.exists_min_image T Finset.card ⟨Finset.univ, huniv_mem⟩
  have hs_eq :
      (G.induce (s : Set V)).fractionalChromaticNumber = G.fractionalChromaticNumber :=
    (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, hs_eq, (isFractionallyVertexCritical_iff _).mpr fun v ↦ ?_⟩
  have hle :
      ((G.induce (s : Set V)).induce {u : (s : Set V) | u ≠ v}).fractionalChromaticNumber ≤
        (G.induce (s : Set V)).fractionalChromaticNumber :=
    fractionalChromaticNumber_induce_le _ _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let s' : Finset V := s.erase v.val
  have hiso : (G.induce (s : Set V)).induce {u : (s : Set V) | u ≠ v} ≃g
      G.induce (s' : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.val.val, Finset.mem_coe.mpr <|
            Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr x.property, Finset.mem_coe.mp
                x.val.property⟩⟩
          invFun := fun x ↦ ⟨⟨x.val, Finset.mem_coe.mpr (Finset.mem_of_mem_erase
            (Finset.mem_coe.mp x.property))⟩, fun h ↦
            (Finset.ne_of_mem_erase (Finset.mem_coe.mp x.property)) (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hs'_eq :
      (G.induce (s' : Set V)).fractionalChromaticNumber = G.fractionalChromaticNumber := by
    rw [← hiso.fractionalChromaticNumber_eq, heq, hs_eq]
  have hcard_le : s.card ≤ s'.card :=
    hs_min s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_eq⟩)
  have hcard_lt : s'.card < s.card := Finset.card_erase_lt_of_mem (Finset.mem_coe.mp v.property)
  omega

/-- If every optimal fractional clique of `G` is strictly positive on every vertex, then `G` is
fractionally vertex-critical. -/
theorem isFractionallyVertexCritical_of_forall_optimal_clique_pos {G : SimpleGraph V}
    (hpos : ∀ μ : V → ℝ, G.IsFractionalClique μ →
      ∑ v : V, μ v = G.fractionalChromaticNumber → ∀ v : V, 0 < μ v) :
    G.IsFractionallyVertexCritical := by
  classical
  rw [isFractionallyVertexCritical_iff]
  intro v
  have hle :
      (G.induce {u : V | u ≠ v}).fractionalChromaticNumber ≤ G.fractionalChromaticNumber :=
    G.fractionalChromaticNumber_induce_le _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨μ₀, hμ₀, hμ₀_sum⟩ :=
    (G.induce {u : V | u ≠ v}).exists_isFractionalClique_eq_fractionalChromaticNumber
  obtain ⟨hμ, hμ_sum⟩ := isFractionalClique_extend_zero hμ₀
  have hgt := hpos _ hμ (hμ_sum.trans (hμ₀_sum.trans heq)) v
  simp at hgt

/-- **Neighborhood-antichain theorem**: in a fractionally vertex-critical finite simple graph, no
vertex's open neighborhood is contained in that of another distinct vertex. -/
theorem IsFractionallyVertexCritical.not_neighborFinset_subset {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcrit : G.IsFractionallyVertexCritical) {u v : V} (huv : u ≠ v) :
    ¬ G.neighborFinset u ⊆ G.neighborFinset v := by
  classical
  intro hsub
  obtain ⟨μ, hμ, hμ_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  let s : Set V := {w : V | w ≠ u}
  let v' : s := ⟨v, huv.symm⟩
  let μ' : s → ℝ := fun w ↦ if w = v' then μ v + μ u else μ w.val
  have hμ'_fc : (G.induce s).IsFractionalClique μ' := by
    refine ⟨fun w ↦ by
      dsimp [μ']; split_ifs
      · exact add_nonneg (hμ.nonneg v) (hμ.nonneg u)
      · exact hμ.nonneg w.val, fun T hT ↦ ?_⟩
    let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hu_notMem : u ∉ S := by
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨w, _, hwu⟩; exact w.property hwu
    have hS_indep : S ∈ G.indepSets := by
      rw [mem_indepSets_iff] at hT ⊢
      intro x hx y hy hxy hadj
      simp only [S, Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨x', hx', hxeq⟩ := hx
      obtain ⟨y', hy', hyeq⟩ := hy
      rw [← hxeq, ← hyeq] at hxy hadj
      exact hT hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    by_cases hvT : v' ∈ T
    · have hvS : v ∈ S := Finset.mem_map.mpr ⟨v', hvT, rfl⟩
      have hins_indep : insert u S ∈ G.indepSets := by
        rw [mem_indepSets_iff] at hS_indep ⊢
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with hx | hxS <;> rcases hy with hy | hyS
        · exact hxy (hx.trans hy.symm)
        · rw [hx] at hadj
          have hvy : G.Adj v y :=
            (G.mem_neighborFinset v y).mp (hsub ((G.mem_neighborFinset u y).mpr hadj))
          exact hS_indep hvS hyS hvy.ne hvy
        · rw [hy] at hadj
          have hvx : G.Adj v x :=
            (G.mem_neighborFinset v x).mp (hsub ((G.mem_neighborFinset u x).mpr hadj.symm))
          exact hS_indep hvS hxS hvx.ne hvx
        · exact hS_indep hxS hyS hxy hadj
      have hsum_T : ∑ w ∈ T, μ' w = ∑ x ∈ insert u S, μ x := by
        rw [Finset.sum_insert hu_notMem, Finset.sum_map, ← Finset.add_sum_erase _ _ hvT,
          ← Finset.add_sum_erase _ _ hvT]
        have herase : ∑ w ∈ T.erase v', μ' w = ∑ w ∈ T.erase v', μ w.val :=
          Finset.sum_congr rfl fun w hw ↦ by simp [μ', (Finset.mem_erase.mp hw).1]
        rw [herase]
        simp only [μ', ↓reduceIte, Function.Embedding.coeFn_mk, v']
        ring
      exact hsum_T ▸ hμ.sum_le_one hins_indep
    · have hsum_T : ∑ w ∈ T, μ' w = ∑ x ∈ S, μ x := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun w hw ↦ by
          have hne : w ≠ v' := fun h ↦ hvT (h ▸ hw)
          simp only [μ', hne, ↓reduceIte, Function.Embedding.coeFn_mk]
      exact hsum_T ▸ hμ.sum_le_one hS_indep
  have hsum_tot : ∑ w : s, μ' w = ∑ x : V, μ x := by
    have hmap : (Finset.univ : Finset s).map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.univ.erase u := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Subtype.exists, Finset.mem_erase, and_true, s, Set.mem_ofPred_eq]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hxu ↦ ⟨x, hxu, rfl⟩⟩
    have htot_V : ∑ x : V, μ x = μ u + ∑ w : s, μ w.val := by
      rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ u), ← hmap, Finset.sum_map]
      rfl
    rw [htot_V, ← Finset.add_sum_erase Finset.univ μ' (Finset.mem_univ v'),
      ← Finset.add_sum_erase Finset.univ (fun w : s ↦ μ w.val) (Finset.mem_univ v')]
    have herase : ∑ w ∈ Finset.univ.erase v', μ' w = ∑ w ∈ Finset.univ.erase v', μ w.val :=
      Finset.sum_congr rfl fun w hw ↦ by simp [μ', (Finset.mem_erase.mp hw).1]
    rw [herase]
    simp only [μ', ↓reduceIte, v']
    ring
  have hge : G.fractionalChromaticNumber ≤ (G.induce s).fractionalChromaticNumber := by
    rw [← (G.induce s).fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hμ_sum,
      ← hsum_tot]
    exact le_fractionalCliqueNumber_of_isFractionalClique hμ'_fc
  exact not_lt_of_ge hge ((isFractionallyVertexCritical_iff G).mp hcrit u)

/-- Every vertex of a fractionally vertex-critical finite simple graph on at least two vertices
has at least one neighbor. -/
theorem IsFractionallyVertexCritical.nonempty_neighborFinset {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcrit : G.IsFractionallyVertexCritical)
    (hcard : 2 ≤ Fintype.card V) (u : V) :
    (G.neighborFinset u).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hvu⟩ := exists_ne u
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hcrit.not_neighborFinset_subset hvu.symm (by simp [hempty])

end FunctorialityAndCriticality

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

private lemma cycleGraph_five_indep_card_le_two :
    ∀ S : Finset (Fin 5), (∀ a ∈ S, ∀ b ∈ S, ¬ (cycleGraph 5).Adj a b) →
      S.card ≤ 2 := by
  decide

private lemma cycleGraph_five_pair_indep (i : Fin 5) :
    ({i, i + 2} : Finset (Fin 5)) ∈ (cycleGraph 5).indepSets := by
  rw [mem_indepSets_iff]
  intro a ha b hb _ hadj
  have h : ∀ (j x y : Fin 5), (x = j ∨ x = j + 2) → (y = j ∨ y = j + 2) →
      ¬ (cycleGraph 5).Adj x y := by decide
  exact h i a b (by simpa using ha) (by simpa using hb) hadj

/-- Nontrivial witness: the 5-cycle `cycleGraph 5` has fractional chromatic number `5 / 2`. -/
theorem fractionalChromaticNumber_cycleGraph_five :
    (cycleGraph 5).fractionalChromaticNumber = 5 / 2 := by
  refine le_antisymm ?_ ?_
  · let fam : Finset (Finset (Fin 5)) :=
      Finset.univ.image fun i : Fin 5 ↦ ({i, i + 2} : Finset _)
    let γ : Finset (Fin 5) → ℝ := fun S ↦ if S ∈ fam then 1 / 2 else 0
    have hfam_sub : fam ⊆ (cycleGraph 5).indepSets := fun S hS ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact cycleGraph_five_pair_indep i
    have hinj :
        Function.Injective (fun i : Fin 5 ↦ ({i, i + 2} : Finset (Fin 5))) := by decide
    have hγ_fc : (cycleGraph 5).IsFractionalColoring γ := by
      refine ⟨fun S _ ↦ by dsimp [γ]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      rw [vertexWeight_eq_sum_indepSets_ite]
      have hpair_ne : ({v, v + 2} : Finset (Fin 5)) ≠ {v - 2, v} := by revert v; decide
      have heq_pair : ({v - 2, v} : Finset (Fin 5)) = {v - 2, (v - 2) + 2} := by
        ext x; simp [sub_add_cancel]
      have hpair_sub :
          ({({v, v + 2} : Finset (Fin 5)), {v - 2, v}} : Finset (Finset (Fin 5))) ⊆
            (cycleGraph 5).indepSets := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact cycleGraph_five_pair_indep v
        · rw [Finset.mem_singleton.mp hS', heq_pair]; exact cycleGraph_five_pair_indep (v - 2)
      have hmem1 : ({v, v + 2} : Finset (Fin 5)) ∈ fam :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      have hmem2 : ({v - 2, v} : Finset (Fin 5)) ∈ fam :=
        Finset.mem_image.mpr ⟨v - 2, Finset.mem_univ _, heq_pair.symm⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
        (f := fun S ↦ if v ∈ S then γ S else 0)
        (fun S _ _ ↦ by dsimp [γ]; split_ifs <;> norm_num)
      rw [Finset.sum_pair hpair_ne] at hle
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        γ, hmem1, hmem2] at hle
      linarith
    have hγ_tot : (cycleGraph 5).totalWeight γ = 5 / 2 := by
      rw [totalWeight_def, ← Finset.sum_subset hfam_sub fun S _ hnot ↦ by simp [γ, hnot],
        Finset.sum_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun S hS ↦ by simp [γ, hS],
        Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
      norm_num
    exact (fractionalChromaticNumber_le_totalWeight hγ_fc).trans_eq hγ_tot
  · rw [← (cycleGraph 5).fractionalCliqueNumber_eq_fractionalChromaticNumber]
    have hμ : (cycleGraph 5).IsFractionalClique (fun _ : Fin 5 ↦ (1 / 2 : ℝ)) := by
      refine ⟨fun _ ↦ by norm_num, fun S hS ↦ ?_⟩
      have hcardR : (S.card : ℝ) ≤ 2 := by
        exact_mod_cast cycleGraph_five_indep_card_le_two S fun a ha b hb hadj ↦
          (mem_indepSets_iff.mp hS) ha hb hadj.ne hadj
      simp only [Finset.sum_const, nsmul_eq_mul]; linarith
    have hle := le_fractionalCliqueNumber_of_isFractionalClique hμ
    norm_num [Fin.sum_univ_five] at hle; exact hle

/-- Nontrivial witness: the reduced denominator of `χ_f(C_5)` equals `2`. -/
theorem fractionalChromaticNumberDen_cycleGraph_five :
    (cycleGraph 5).fractionalChromaticNumberDen = 2 :=
  (fractionalChromaticNumberDen_eq_of_eq_rat (G := cycleGraph 5) (q := 5 / 2)
    (by norm_num [fractionalChromaticNumber_cycleGraph_five])).trans (by norm_num)

/-- Nontrivial positive witness for `IsFractionallyVertexCritical`: the 5-cycle `cycleGraph 5` is
fractionally vertex-critical. -/
theorem isFractionallyVertexCritical_cycleGraph_five :
    (cycleGraph 5).IsFractionallyVertexCritical := by
  rw [isFractionallyVertexCritical_iff]
  intro v
  have hproper : ∀ (v₀ u w : Fin 5), u ≠ v₀ → w ≠ v₀ → (cycleGraph 5).Adj u w →
      ((u - v₀).val % 2 = 0) ≠ ((w - v₀).val % 2 = 0) := by decide
  let c : ((cycleGraph 5).induce {u : Fin 5 | u ≠ v}).Coloring (Fin 2) :=
    Coloring.mk (fun u ↦ if (u.val - v).val % 2 = 0 then 0 else 1) fun {u w} hadj hEq ↦ by
      have hne := hproper v u.val w.val u.property w.property hadj
      by_cases hu : (u.val - v).val % 2 = 0 <;> by_cases hw : (w.val - v).val % 2 = 0 <;>
        simp [hu, hw] at hEq hne
  have hle : ((cycleGraph 5).induce {u : Fin 5 | u ≠ v}).fractionalChromaticNumber ≤ 2 := by
    simpa using c.fractionalChromaticNumber_le
  rw [fractionalChromaticNumber_cycleGraph_five]; linarith

/-- Nontrivial witness: the reduced denominator of `χ_f(⊥)` on `Fin 2` equals `1`. -/
theorem fractionalChromaticNumberDen_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).fractionalChromaticNumberDen = 1 := by
  simpa using fractionalChromaticNumberDen_eq_of_eq_rat (G := (⊥ : SimpleGraph (Fin 2))) (q := 1)
    (by simp [fractionalChromaticNumber_bot_fin_two])

/-- Nontrivial negative witness for `IsFractionallyVertexCritical`: the edgeless graph on `Fin 2`
is not fractionally vertex-critical. -/
theorem not_isFractionallyVertexCritical_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsFractionallyVertexCritical := by
  rw [isFractionallyVertexCritical_iff]
  intro hcrit
  have h0 := hcrit 0
  have hind : (⊥ : SimpleGraph (Fin 2)).induce {u : Fin 2 | u ≠ 0} = ⊥ := by ext x y; simp
  have : Nonempty {u : Fin 2 | u ≠ 0} := ⟨⟨1, by decide⟩⟩
  rw [hind, fractionalChromaticNumber_bot_of_nonempty,
    fractionalChromaticNumber_bot_fin_two] at h0
  exact lt_irrefl (1 : ℝ) h0

/-- Nontrivial positive and negative witnesses for `IsFractionalClique` on the edgeless graph on
`Fin 2`. -/
theorem exists_isFractionalClique_and_not_bot_fin_two :
    (∃ μ : Fin 2 → ℝ, (⊥ : SimpleGraph (Fin 2)).IsFractionalClique μ) ∧
    (∃ μ : Fin 2 → ℝ, ¬ (⊥ : SimpleGraph (Fin 2)).IsFractionalClique μ) := by
  refine ⟨⟨0, (⊥ : SimpleGraph (Fin 2)).zero_isFractionalClique⟩,
    ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have huniv : (Finset.univ : Finset (Fin 2)) ∈ (⊥ : SimpleGraph (Fin 2)).indepSets :=
    mem_indepSets_iff.mpr fun _ _ _ _ _ hadj ↦ hadj
  have hle := h.sum_le_one huniv
  norm_num [Fin.sum_univ_two] at hle

end Witnesses

end SimpleGraph
