/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# The Signless Laplacian Matrix, Spectral Radius, and Merris–Das Bounds

This module develops additional properties of the signless Laplacian matrix
`SimpleGraph.signlessLapMatrix` (`Q(G) = D(G) + A(G)`, imported from
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic`), its real spectral radius
`SimpleGraph.signlessLapSpectralRadius` (`q(G)`), Rayleigh quotient characterizations, nonnegative
Perron eigenvectors, subgraph monotonicity, Merris's average 2-degree spectral bound, and Das's
sharp edge-count upper bound `SimpleGraph.dasBound`, together with concrete `[Nontrivial]` and
sharpness witnesses.

## Main declarations

- **Signless Laplacian matrix helpers (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_signlessLapMatrix_mulVec`,
  `SimpleGraph.dotProduct_signlessLapMatrix_mulVec_nonneg`,
  `SimpleGraph.IsRegularOfDegree.signlessLapMatrix_mulVec_one`.
- **Signless Laplacian spectral radius (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius`, `SimpleGraph.signlessLapSpectralRadius_def`,
  `SimpleGraph.signlessLapSpectralRadius_congr`, `SimpleGraph.signlessLapSpectralRadius_nonneg`,
  `SimpleGraph.signlessLapSpectralRadius_isEmpty`, `SimpleGraph.signlessLapSpectralRadius_bot`,
  `SimpleGraph.signlessLapSpectralRadius_eq_maxEigenvalue`,
  `SimpleGraph.signlessLapSpectralRadius_eq_eigenvalues₀_zero`,
  `SimpleGraph.Iso.signlessLapSpectralRadius_eq`,
  `SimpleGraph.signlessLapSpectralRadius_dotProduct_mulVec_le`,
  `SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec`,
  `SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius`,
  `SimpleGraph.IsRegularOfDegree.signlessLapSpectralRadius_eq`,
  `SimpleGraph.signlessLapSpectralRadius_top`, `SimpleGraph.signlessLapSpectralRadius_mono`.
- **Merris's average 2-degree bound and Das's bound (`SimpleGraph`)**:
  `SimpleGraph.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg`,
  `SimpleGraph.dasBound`, `SimpleGraph.dasBound_def`, `SimpleGraph.dasBound_bot`,
  `SimpleGraph.dasBound_top`, `SimpleGraph.degree_add_avg_le_dasBound`,
  `SimpleGraph.signlessLapSpectralRadius_le_dasBound`,
  `SimpleGraph.signlessLapSpectralRadius_le_dasBound_of_nontrivial`,
  `SimpleGraph.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius_top_fin_two`,
  `SimpleGraph.signlessLapSpectralRadius_bot_fin_two`,
  `SimpleGraph.signlessLapSpectralRadius_top_fin_three`,
  `SimpleGraph.not_signlessLapSpectralRadius_le_dasBound_fin_one`.

## References

* Vladimir I. Benediktovich, *Spectral conditions of pancyclicity for t-tough graphs*,
  arXiv:2406.17089 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

namespace SimpleGraph

/-! ### 1. Signless Laplacian Matrix Helpers -/

section SignlessLapMatrix

variable {V : Type*}

/-- Quadratic-form identity for the signless Laplacian matrix over any field of characteristic
zero: `x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x) = (∑ i, ∑ j, if G.Adj i j then (x i + x j) ^ 2 else 0) /
2`. -/
theorem dotProduct_signlessLapMatrix_mulVec {R : Type*} [Field R] [CharZero R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) :
    x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) / 2 := by
  simp_rw [signlessLapMatrix_def, Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_degMatrix,
    dotProduct_mulVec_adjMatrix, ← Finset.sum_add_distrib, degree_eq_sum_if_adj, Finset.sum_mul,
    ite_mul, one_mul, zero_mul, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
  rw [← add_self_div_two (∑ i : V, ∑ j : V, _)]
  conv_lhs => enter [1, 2, 2, i, 2, j]; rw [if_congr (G.adj_comm i j) rfl rfl]
  conv_lhs => enter [1, 2]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib, ite_add_ite]
  congr 2 with i
  congr 2 with j
  ring_nf

/-- The real signless Laplacian quadratic form `x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)` is nonnegative
for every vector `x : V → ℝ`. -/
theorem dotProduct_signlessLapMatrix_mulVec_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rw [dotProduct_signlessLapMatrix_mulVec]
  positivity

/-- For a `d`-regular finite simple graph `G`, the all-ones vector `1 : V → R` is an eigenvector of
`G.signlessLapMatrix R` with eigenvalue `2 * d`. -/
theorem IsRegularOfDegree.signlessLapMatrix_mulVec_one {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (R : Type*)
    [NonAssocSemiring R] :
    G.signlessLapMatrix R *ᵥ (1 : V → R) = (2 * (d : R)) • (1 : V → R) := by
  ext v
  simpa [Pi.one_def, hd.degree_eq v] using congrFun (G.signlessLapMatrix_mulVec_one (R := R)) v

end SignlessLapMatrix

/-! ### 2. The Signless Laplacian Spectral Radius -/

section SignlessLapSpectralRadius

variable {V : Type*} [Fintype V]

private lemma signlessLapMatrix_congr_decEq {G : SimpleGraph V} [DecidableRel G.Adj]
    (d₁ d₂ : DecidableEq V) :
    @signlessLapMatrix V _ d₁ G _ ℝ _ = @signlessLapMatrix V _ d₂ G _ ℝ _ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  rfl

private lemma signlessLapMatrix_eq_of_eq [DecidableEq V] {H G : SimpleGraph V}
    {dH : DecidableRel H.Adj} {dG : DecidableRel G.Adj} (hHG : H = G) :
    @signlessLapMatrix V _ _ H dH ℝ _ = @signlessLapMatrix V _ _ G dG ℝ _ := by
  subst hHG
  have hd : dH = dG := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- The real signless Laplacian spectral radius `q(G)` of a finite simple graph `G`, defined as the
real spectral radius of `G.signlessLapMatrix ℝ`. -/
noncomputable def signlessLapSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := by
  classical exact (G.signlessLapMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `SimpleGraph.signlessLapSpectralRadius` for any `[DecidableEq V]`. -/
theorem signlessLapSpectralRadius_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius = (G.signlessLapMatrix ℝ).realSpectralRadius := by
  unfold signlessLapSpectralRadius
  exact congrArg Matrix.realSpectralRadius (signlessLapMatrix_congr_decEq _ _)

/-- `SimpleGraph.signlessLapSpectralRadius` is independent of the `DecidableRel` instance. -/
theorem signlessLapSpectralRadius_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @signlessLapSpectralRadius V _ G d₁ = @signlessLapSpectralRadius V _ G d₂ := by
  classical
  rw [signlessLapSpectralRadius_def, signlessLapSpectralRadius_def]
  exact congrArg Matrix.realSpectralRadius
    (@signlessLapMatrix_eq_of_eq V _ _ G G d₁ d₂ rfl)

/-- Nonnegativity of `SimpleGraph.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.signlessLapSpectralRadius := by
  classical
  rw [signlessLapSpectralRadius_def]
  exact (G.signlessLapMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, the signless Laplacian spectral radius is `0`. -/
@[simp]
theorem signlessLapSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius = 0 := by
  classical
  rw [signlessLapSpectralRadius_def]
  exact (G.signlessLapMatrix ℝ).realSpectralRadius_isEmpty

/-- The edgeless graph `⊥` on any finite vertex type has signless Laplacian spectral radius `0`. -/
@[simp]
theorem signlessLapSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).signlessLapSpectralRadius = 0 := by
  classical
  rw [signlessLapSpectralRadius_def]
  have hbot : (⊥ : SimpleGraph V).signlessLapMatrix ℝ = 0 := by
    convert SimpleGraph.signlessLapMatrix_bot (V := V) ℝ
  rw [hbot, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `G.signlessLapSpectralRadius` equals the largest eigenvalue
`maxEigenvalue` of `G.signlessLapMatrix ℝ`. -/
theorem signlessLapSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius = (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue := by
  rw [signlessLapSpectralRadius_def]
  exact (G.isSymm_signlessLapMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    G.signlessLapMatrix_apply_nonneg

/-- On a nonempty finite vertex type, `G.signlessLapSpectralRadius` equals the leading eigenvalue
`eigenvalues₀ ⟨0, Fintype.card_pos⟩` of `G.signlessLapMatrix ℝ`. -/
theorem signlessLapSpectralRadius_eq_eigenvalues₀_zero [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius =
      (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [signlessLapSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]

/-- Rayleigh upper bound for the signless Laplacian spectral radius:
`c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c) ≤ G.signlessLapSpectralRadius * (c ⬝ᵥ c)`. -/
theorem signlessLapSpectralRadius_dotProduct_mulVec_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) :
    c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c) ≤ G.signlessLapSpectralRadius * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [signlessLapSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_signlessLapMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for the signless Laplacian spectral radius: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c)`, then `r ≤ G.signlessLapSpectralRadius`. -/
theorem le_signlessLapSpectralRadius_of_dotProduct_mulVec [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c)) :
    r ≤ G.signlessLapSpectralRadius := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right
    (hrc.trans (G.signlessLapSpectralRadius_dotProduct_mulVec_le c)) hc_pos

/-- Every finite simple graph on a nonempty vertex type admits a nonnegative unit eigenvector for
`G.signlessLapSpectralRadius`. -/
theorem exists_unit_nonneg_eigenvector_signlessLapSpectralRadius [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hQw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg G.signlessLapMatrix_apply_nonneg
  have hr_eq : G.signlessLapSpectralRadius = r := by
    rw [signlessLapSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((G.signlessLapMatrix ℝ).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun i ↦ mul_nonneg hs_nonneg (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hQw, hr_eq, smul_comm]

private lemma iso_signlessLapSpectralRadius_le {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.signlessLapSpectralRadius ≤ H.signlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [signlessLapSpectralRadius_isEmpty, signlessLapSpectralRadius_isEmpty]
  · obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hQw_vec : ∀ a : W,
        (H.signlessLapMatrix ℝ *ᵥ w) a =
          (G.signlessLapMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_signlessLapMatrix, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]
      rfl
    have hQw : w ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hQw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := H.signlessLapSpectralRadius_dotProduct_mulVec_le w
    rw [hQw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Isomorphic finite simple graphs have equal signless Laplacian spectral radii. -/
theorem Iso.signlessLapSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.signlessLapSpectralRadius = H.signlessLapSpectralRadius :=
  le_antisymm (iso_signlessLapSpectralRadius_le e) (iso_signlessLapSpectralRadius_le e.symm)

/-- A `d`-regular finite simple graph on a nonempty vertex type has signless Laplacian spectral
radius `2 * d`. -/
theorem IsRegularOfDegree.signlessLapSpectralRadius_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.signlessLapSpectralRadius = 2 * (d : ℝ) := by
  classical
  rw [signlessLapSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.signlessLapMatrix_apply_nonneg
    (fun _ ↦ zero_lt_one) (hd.signlessLapMatrix_mulVec_one ℝ)

/-- The complete graph `⊤ : SimpleGraph V` on a nonempty finite vertex type has signless Laplacian
spectral radius `2 * (Fintype.card V - 1)`. -/
theorem signlessLapSpectralRadius_top [Nonempty V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).signlessLapSpectralRadius = 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦
    ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ (top_adj v _).mpr h
  rw [hreg.signlessLapSpectralRadius_eq, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private lemma dotProduct_signlessLapMatrix_mulVec_le_of_le [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (x : V → ℝ) :
    x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rw [H.dotProduct_signlessLapMatrix_mulVec, G.dotProduct_signlessLapMatrix_mulVec]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    two_pos.le
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- Subgraph monotonicity of the signless Laplacian spectral radius: if `H ≤ G`, then
`H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_mono {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signlessLapSpectralRadius_isEmpty, signlessLapSpectralRadius_isEmpty]
  · obtain ⟨v, -, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hle := dotProduct_signlessLapMatrix_mulVec_le_of_le hHG v
    have hG_ray := G.signlessLapSpectralRadius_dotProduct_mulVec_le v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hle
    rw [hv1, mul_one] at hG_ray
    exact hle.trans hG_ray

end SignlessLapSpectralRadius

/-! ### 3. Merris's Average 2-Degree Bound and Das's Bound -/

section MerrisDasBound

variable {V : Type*} [Fintype V]

/-- **Merris's average 2-degree bound**: every finite simple graph with at least one edge contains
a vertex `v` of positive degree such that
`G.signlessLapSpectralRadius ≤ G.degree v + (∑ u ∈ G.neighborFinset v, G.degree u) / G.degree v`. -/
theorem exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : G.edgeFinset.Nonempty) :
    ∃ v : V, 0 < G.degree v ∧
      G.signlessLapSpectralRadius ≤
        (G.degree v : ℝ) + (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ) := by
  classical
  obtain ⟨e, he_mem⟩ := he
  rcases e with ⟨a, b⟩
  have hab : G.Adj a b := (G.mem_edgeFinset.mp he_mem)
  have : Nonempty V := ⟨a⟩
  have ha_deg : 0 < G.degree a := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
  have hq_pos : 0 < G.signlessLapSpectralRadius := by
    let δ : V → ℝ := Pi.single a 1
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by
      have := congrFun h0 a
      simp [δ] at this
    have hδ1 : δ ⬝ᵥ δ = 1 := by
      simp [δ, dotProduct, Pi.single_apply]
    have hQδ : δ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ δ) = (G.degree a : ℝ) := by
      simp [δ, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hdeg_le : (G.degree a : ℝ) ≤ G.signlessLapSpectralRadius := by
      refine G.le_signlessLapSpectralRadius_of_dotProduct_mulVec hδ_ne ?_
      rw [hδ1, hQδ, mul_one]
    exact lt_of_lt_of_le (Nat.cast_pos.mpr ha_deg) hdeg_le
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hzero_of_deg0 : ∀ u : V, G.degree u = 0 → x u = 0 := fun u hu ↦ by
    have hrow := congrFun heig u
    rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hN : G.neighborFinset u = ∅ :=
      Finset.card_eq_zero.mp (by rwa [card_neighborFinset_eq_degree])
    rw [hN, Finset.sum_empty] at hrow
    exact (mul_eq_zero.mp hrow.symm).resolve_left hq_pos.ne'
  let S : Finset V := Finset.univ.filter fun u ↦ 0 < G.degree u
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_deg⟩⟩
  obtain ⟨v, hvS, hv_max⟩ :=
    Finset.exists_max_image S (fun u ↦ x u / (G.degree u : ℝ)) hS
  have hv_deg : 0 < G.degree v := (Finset.mem_filter.mp hvS).2
  have hv_deg_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv_deg
  have hxv_pos : 0 < x v := by
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨w, hw_ne⟩ := Function.ne_iff.mp hx_ne
    have hw_deg : 0 < G.degree w := Nat.pos_of_ne_zero fun h0 ↦ hw_ne (hzero_of_deg0 w h0)
    have hw_pos : 0 < x w := (hx_nn w).lt_of_ne' hw_ne
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_deg⟩
    have hrat_pos : 0 < x v / (G.degree v : ℝ) :=
      lt_of_lt_of_le (div_pos hw_pos (Nat.cast_pos.mpr hw_deg)) (hv_max w hwS)
    have hmul_pos : 0 < x v / (G.degree v : ℝ) * (G.degree v : ℝ) :=
      mul_pos hrat_pos hv_deg_pos
    rwa [div_mul_cancel₀ _ hv_deg_pos.ne'] at hmul_pos
  refine ⟨v, hv_deg, ?_⟩
  have hrow := congrFun heig v
  rw [signlessLapMatrix_mulVec_apply, Finset.sum_add_distrib, Finset.sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul] at hrow
  have hsum_le :
      ∑ u ∈ G.neighborFinset v, x u ≤
        ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * (x v / (G.degree v : ℝ)) := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
    have hu_deg : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_deg⟩
    have hle := hv_max u huS
    have hu_deg_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hu_deg
    have hmul := mul_le_mul_of_nonneg_left hle hu_deg_pos.le
    rwa [mul_div_cancel₀ _ hu_deg_pos.ne'] at hmul
  have hsum_eq :
      ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) * (x v / (G.degree v : ℝ)) =
        ((∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ)) * x v := by
    rw [← Finset.sum_mul, mul_div_left_comm, mul_comm (x v)]
  have hqx_le :
      G.signlessLapSpectralRadius * x v ≤
        ((G.degree v : ℝ) +
          (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ)) * x v := by
    rw [← hrow, add_mul]
    exact add_le_add le_rfl (hsum_le.trans_eq hsum_eq)
  exact le_of_mul_le_mul_right hqx_le hxv_pos

/-- Das's edge-count upper bound `2 * |E(G)| / (n - 1) + n - 2` for the signless Laplacian spectral
radius of a finite simple graph `G` on `n = Fintype.card V` vertices. -/
noncomputable def dasBound (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2

/-- Definitional unfolding of `SimpleGraph.dasBound`. -/
theorem dasBound_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dasBound =
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 :=
  rfl

/-- On any finite vertex type, Das's bound for the edgeless graph `⊥` equals
`Fintype.card V - 2`. -/
@[simp]
theorem dasBound_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).dasBound = (Fintype.card V : ℝ) - 2 := by
  rw [dasBound_def]
  rw [Finset.card_eq_zero.mpr (by ext e; simp)]
  simp

/-- For `2 ≤ Fintype.card V`, Das's bound is tight on the complete graph `⊤ : SimpleGraph V`,
equaling `2 * (Fintype.card V - 1)`. -/
theorem dasBound_top [DecidableRel (⊤ : SimpleGraph V).Adj] (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).dasBound = 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [dasBound_def]
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦
    ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ (top_adj v _).mpr h
  have h2e : 2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp [hdeg]
  have h2eR :
      2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2e
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    simpa [Nat.cast_mul] using hcast
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [h2eR, mul_div_cancel_right₀ _ hn1]
  ring

private lemma das_algebraic_bound {n d A B e e₂ : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d ≤ n - 1) (h2e : 2 * e = d + A + B) (hA : A ≤ d * d + e₂)
    (he₂B : e₂ ≤ B) (he₂dk : e₂ ≤ d * (n - 1 - d)) :
    (d : ℝ) + (A : ℝ) / (d : ℝ) ≤ 2 * (e : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hd1_R : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have h2e_R : 2 * (e : ℝ) = (d : ℝ) + (A : ℝ) + (B : ℝ) := by exact_mod_cast h2e
  have hA_R : (A : ℝ) ≤ (d : ℝ) * (d : ℝ) + (e₂ : ℝ) := by exact_mod_cast hA
  have he₂B_R : (e₂ : ℝ) ≤ (B : ℝ) := by exact_mod_cast he₂B
  have he₂dk_R : (e₂ : ℝ) ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) := by
    have hcast : (e₂ : ℝ) ≤ ((d * (n - 1 - d) : ℕ) : ℝ) := Nat.cast_le.mpr he₂dk
    rw [Nat.cast_mul, Nat.cast_sub hdn, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    exact hcast
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have he₂_nn : (0 : ℝ) ≤ (e₂ : ℝ) := Nat.cast_nonneg e₂
  have hnum_nonneg :
      0 ≤ (d : ℝ) * (2 * (e : ℝ)) + (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1) -
        ((n : ℝ) - 1) * ((d : ℝ) * (d : ℝ) + (A : ℝ)) := by
    have hid :
        (d : ℝ) * (2 * (e : ℝ)) + (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1) -
          ((n : ℝ) - 1) * ((d : ℝ) * (d : ℝ) + (A : ℝ)) =
        (d : ℝ) * (B : ℝ) - ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) +
          (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1 - (d : ℝ)) := by
      rw [h2e_R]
      ring
    rw [hid]
    by_cases htop : d = n - 1
    · have hzero : (n : ℝ) - 1 - (d : ℝ) = 0 := by
        have hcast : (d : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast htop
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
        linarith
      rw [hzero]
      nlinarith
    · have hd_le2 : (d : ℝ) ≤ (n : ℝ) - 2 := by
        have hnat : d ≤ n - 2 := by omega
        have hcast : (d : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hcast
      have hk_nn : (0 : ℝ) ≤ (n : ℝ) - 1 - (d : ℝ) := by linarith
      have hstep :
          (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e₂ : ℝ) +
            (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) ≤
          (d : ℝ) * (B : ℝ) - ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) +
            (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1 - (d : ℝ)) := by
        have h1 : (d : ℝ) * (e₂ : ℝ) ≤ (d : ℝ) * (B : ℝ) :=
          mul_le_mul_of_nonneg_left he₂B_R hd_pos.le
        have h2 :
            ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) ≤
              ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) * (d : ℝ) + (e₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_R hk_nn
        linarith
      by_cases hmid : (n : ℝ) - 1 ≤ 2 * (d : ℝ)
      · have hterm1 : 0 ≤ (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e₂ : ℝ) := by nlinarith
        have hterm2 : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) := by
          have : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) := mul_nonneg hd_pos.le hk_nn
          exact mul_nonneg this (by linarith)
        linarith
      · have hlt : 2 * (d : ℝ) < (n : ℝ) - 1 := not_le.mp hmid
        have hcoef : 0 ≤ ((n : ℝ) - 1) - 2 * (d : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left he₂dk_R hcoef
        have hprod : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) - 1) := by
          have : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) := mul_nonneg hd_pos.le hk_nn
          exact mul_nonneg this (by linarith)
        linarith
  have hden : 0 < (d : ℝ) * ((n : ℝ) - 1) := mul_pos hd_pos hn1_pos
  have hcleared :
      ((d : ℝ) + (A : ℝ) / (d : ℝ)) * ((d : ℝ) * ((n : ℝ) - 1)) ≤
        (2 * (e : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2) * ((d : ℝ) * ((n : ℝ) - 1)) := by
    have hlhs :
        ((d : ℝ) + (A : ℝ) / (d : ℝ)) * ((d : ℝ) * ((n : ℝ) - 1)) =
          ((n : ℝ) - 1) * ((d : ℝ) * (d : ℝ) + (A : ℝ)) := by
      field_simp [hd_pos.ne']
    have hrhs :
        (2 * (e : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2) * ((d : ℝ) * ((n : ℝ) - 1)) =
          (d : ℝ) * (2 * (e : ℝ)) + (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
      field_simp [hn1_pos.ne']
      ring
    linarith
  exact le_of_mul_le_mul_right hcleared hden

/-- **Das's combinatorial degree-average inequality**: for any finite simple graph `G` with
`2 ≤ Fintype.card V` and any vertex `v` of positive degree,
`G.degree v + (∑ u ∈ G.neighborFinset v, G.degree u) / G.degree v ≤ G.dasBound`. -/
theorem degree_add_avg_le_dasBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {v : V} (hv : 0 < G.degree v) :
    (G.degree v : ℝ) + (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ) ≤
      G.dasBound := by
  classical
  let n : ℕ := Fintype.card V
  let d : ℕ := G.degree v
  let N : Finset V := G.neighborFinset v
  let W : Finset V := (Finset.univ.erase v) \ N
  let A : ℕ := ∑ u ∈ N, G.degree u
  let B : ℕ := ∑ w ∈ W, G.degree w
  let e : ℕ := G.edgeFinset.card
  let e₂ : ℕ := ∑ u ∈ N, (G.neighborFinset u ∩ W).card
  have hN_card : N.card = d := G.card_neighborFinset_eq_degree v
  have hv_not_N : v ∉ N := G.notMem_neighborFinset_self v
  have hN_sub : N ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv_not_N (h ▸ hu), Finset.mem_univ u⟩
  have hNW_disj : Disjoint N W := Finset.disjoint_sdiff
  have hNW_union : N ∪ W = Finset.univ.erase v := Finset.union_sdiff_of_subset hN_sub
  have hd_le : d ≤ n - 1 := by
    have hlt : d < n := G.degree_lt_card_verts v
    omega
  have hW_card : W.card = n - 1 - d := by
    have hcard : N.card + W.card = (Finset.univ.erase v).card := by
      rw [← Finset.card_union_of_disjoint hNW_disj, hNW_union]
    rw [hN_card, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
    omega
  have h2e_nat : 2 * e = d + A + B := by
    have hhs : ∑ x : V, G.degree x = 2 * e := G.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ x : V, G.degree x = d + ∑ x ∈ Finset.univ.erase v, G.degree x := by
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ G.degree x) (Finset.mem_univ v)]
    rw [← hNW_union, Finset.sum_union hNW_disj] at hsplit
    have hsplit' : ∑ x : V, G.degree x = d + (A + B) := hsplit
    omega
  have hA_nat : A ≤ d * d + e₂ := by
    have hdeg_le : ∀ u ∈ N, G.degree u ≤ d + (G.neighborFinset u ∩ W).card := fun u hu ↦ by
      have hpart :
          G.neighborFinset u ⊆ (insert v N).erase u ∪ (G.neighborFinset u ∩ W) := by
        intro w hw
        have hwu : w ≠ u := fun h ↦ G.notMem_neighborFinset_self u (h ▸ hw)
        by_cases hwN : w ∈ insert v N
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hwN⟩)
        · have hwv : w ≠ v := fun h ↦ hwN (h ▸ Finset.mem_insert_self v N)
          have hwnN : w ∉ N := fun h ↦ hwN (Finset.mem_insert_of_mem h)
          have hwW : w ∈ W :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, hwnN⟩
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwW⟩)
      have hcard_er : ((insert v N).erase u).card = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hu),
          Finset.card_insert_of_notMem hv_not_N, hN_card]
        omega
      calc G.degree u = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
        _ ≤ ((insert v N).erase u ∪ (G.neighborFinset u ∩ W)).card := Finset.card_le_card hpart
        _ ≤ ((insert v N).erase u).card + (G.neighborFinset u ∩ W).card := Finset.card_union_le _ _
        _ = d + (G.neighborFinset u ∩ W).card := by rw [hcard_er]
    calc A = ∑ u ∈ N, G.degree u := rfl
      _ ≤ ∑ u ∈ N, (d + (G.neighborFinset u ∩ W).card) := Finset.sum_le_sum hdeg_le
      _ = ∑ _ ∈ N, d + ∑ u ∈ N, (G.neighborFinset u ∩ W).card := Finset.sum_add_distrib
      _ = d * d + e₂ := by rw [Finset.sum_const, smul_eq_mul, hN_card]
  have he₂_le_B : e₂ ≤ B := by
    have hcount : ∀ u : V,
        (G.neighborFinset u ∩ W).card = ∑ w ∈ W, if G.Adj u w then 1 else 0 := fun u ↦ by
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    have hswap : e₂ = ∑ w ∈ W, (G.neighborFinset w ∩ N).card := by
      calc e₂ = ∑ u ∈ N, ∑ w ∈ W, if G.Adj u w then 1 else 0 :=
            Finset.sum_congr rfl fun u _ ↦ hcount u
        _ = ∑ w ∈ W, ∑ u ∈ N, if G.Adj u w then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ W, ∑ u ∈ N, if G.Adj w u then 1 else 0 :=
            Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by
              rw [if_congr (G.adj_comm u w) rfl rfl]
        _ = ∑ w ∈ W, (G.neighborFinset w ∩ N).card :=
            Finset.sum_congr rfl fun w _ ↦ by
              rw [← Finset.card_filter]
              congr 1
              ext u
              simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    rw [hswap]
    exact Finset.sum_le_sum fun w _ ↦
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree w)
  have he₂_le_dk : e₂ ≤ d * (n - 1 - d) := by
    calc e₂ = ∑ u ∈ N, (G.neighborFinset u ∩ W).card := rfl
      _ ≤ ∑ _ ∈ N, W.card :=
          Finset.sum_le_sum fun u _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ = d * (n - 1 - d) := by rw [Finset.sum_const, smul_eq_mul, hN_card, hW_card]
  rw [dasBound_def]
  have hsum_cast : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = (A : ℝ) := by
    simp [A, N]
  rw [hsum_cast]
  exact das_algebraic_bound hn hv hd_le h2e_nat hA_nat he₂_le_B he₂_le_dk

/-- **Das's signless Laplacian spectral radius bound**: for every finite simple graph `G` on
`n = Fintype.card V ≥ 2` vertices, `G.signlessLapSpectralRadius ≤ G.dasBound`. -/
theorem signlessLapSpectralRadius_le_dasBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius ≤ G.dasBound := by
  by_cases he : G.edgeFinset.Nonempty
  · obtain ⟨v, hv, hmer⟩ := G.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg he
    exact hmer.trans (G.degree_add_avg_le_dasBound hn hv)
  · have hbot : G = ⊥ := G.edgeFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    subst hbot
    rw [signlessLapSpectralRadius_bot, dasBound_bot]
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith

/-- **Das's signless Laplacian spectral radius bound** on any `[Nontrivial V]` finite vertex
type. -/
theorem signlessLapSpectralRadius_le_dasBound_of_nontrivial [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius ≤ G.dasBound :=
  G.signlessLapSpectralRadius_le_dasBound
    (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›)

/-- Expanded form of Das's signless Laplacian spectral radius bound:
`G.signlessLapSpectralRadius ≤ 2 * |E(G)| / (n - 1) + n - 2` for `2 ≤ Fintype.card V`. -/
theorem signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 := by
  rw [← dasBound_def]
  exact G.signlessLapSpectralRadius_le_dasBound hn

end MerrisDasBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses and `n = 1` Sharpness -/

section Witnesses

/-- On `Fin 2`, the complete graph `⊤` (`K₂`) has signless Laplacian spectral radius `2`. -/
theorem signlessLapSpectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = 2 := by
  rw [signlessLapSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- On `Fin 2`, the edgeless graph `⊥` has signless Laplacian spectral radius `0`. -/
theorem signlessLapSpectralRadius_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = 0 :=
  signlessLapSpectralRadius_bot

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) has signless Laplacian spectral radius `4`. -/
theorem signlessLapSpectralRadius_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).signlessLapSpectralRadius = 4 := by
  rw [signlessLapSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- Sharpness of the `2 ≤ Fintype.card V` hypothesis in Das's bound: on `Fin 1`, the edgeless graph
satisfies `q(K₁) = 0 > -1 = dasBound(K₁)`. -/
theorem not_signlessLapSpectralRadius_le_dasBound_fin_one :
    ¬ (⊥ : SimpleGraph (Fin 1)).signlessLapSpectralRadius ≤ (⊥ : SimpleGraph (Fin 1)).dasBound := by
  rw [signlessLapSpectralRadius_bot, dasBound_bot, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
