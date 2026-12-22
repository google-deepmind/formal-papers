/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjPositivity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Convex Adjacency Spectral Radius and Degree-Based Lower Bounds

This module develops the real spectral radius `SimpleGraph.convexAdjSpectralRadius` and sorted
eigenvalues `SimpleGraph.sortedConvexAdjEigenvalue` of Nikiforov's convex adjacency matrix
$A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$, together with Nikiforov's (2017) and Silva
Jr.–Oliveira–Costa's (2024) degree-based lower bounds and star-graph equality characterizations:

1. **Convex adjacency spectral radius and sorted eigenvalues**: definition via
   `Matrix.realSpectralRadius`, independence of `DecidableRel`, nonnegativity, empty and edgeless
   graph values, specializations at $\alpha \in \{0, 1/2, 1\}$ (recovering the adjacency spectral
   radius, half the signless Laplacian spectral radius, and the maximum degree), identification
   with `maxEigenvalue`, the leading sorted eigenvalue, and the Euclidean (`L²`) operator norm for
   $0 \le \alpha \le 1$, Rayleigh quotient inequalities, and graph isomorphism invariance.
2. **Degree-based lower bounds (Nikiforov 2017 & Silva Jr.–Oliveira–Costa 2024)**: definitions
   `SimpleGraph.nikiforovAlphaBound` and `SimpleGraph.silvaAlphaBound`, algebraic equivalence at
   $\delta = 1$, a unified Rayleigh test-vector engine proving both lower bounds for
   $0 \le \alpha \le 1$, and connected star-graph equality characterizations for $0 \le \alpha < 1$.
3. **Concrete `[Nontrivial]` and sharpness witnesses**: exact formula on the star $K_{1, 3}$,
   equality at $\alpha = 1$ on $K_3$ showing sharpness of $\alpha < 1$ for star uniqueness, and
   strict failure on $K_1$ showing sharpness of $0 < \Delta(G)$ in Nikiforov's bound.

## Main declarations

- **Convex adjacency spectral radius and sorted eigenvalues (`SimpleGraph`)**:
  `SimpleGraph.convexAdjSpectralRadius`, `SimpleGraph.convexAdjSpectralRadius_def`,
  `SimpleGraph.convexAdjSpectralRadius_congr`, `SimpleGraph.convexAdjSpectralRadius_nonneg`,
  `SimpleGraph.convexAdjSpectralRadius_isEmpty`, `SimpleGraph.convexAdjSpectralRadius_bot`,
  `SimpleGraph.convexAdjSpectralRadius_eq_maxEigenvalue`,
  `SimpleGraph.convexAdjSpectralRadius_dotProduct_mulVec_le`,
  `SimpleGraph.le_convexAdjSpectralRadius_of_dotProduct_mulVec`,
  `SimpleGraph.convexAdjSpectralRadius_zero`, `SimpleGraph.convexAdjSpectralRadius_one`,
  `SimpleGraph.convexAdjSpectralRadius_half`, `SimpleGraph.sortedConvexAdjEigenvalue`,
  `SimpleGraph.sortedConvexAdjEigenvalue_def`, `SimpleGraph.sortedConvexAdjEigenvalue_antitone`,
  `SimpleGraph.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero`,
  `SimpleGraph.convexAdjSpectralRadius_eq_l2OpNorm`,
  `SimpleGraph.Iso.convexAdjSpectralRadius_eq`.
- **Degree-based lower bounds and equality characterizations (`SimpleGraph`)**:
  `SimpleGraph.nikiforovAlphaBound`, `SimpleGraph.nikiforovAlphaBound_def`,
  `SimpleGraph.silvaAlphaBound`, `SimpleGraph.silvaAlphaBound_def`,
  `SimpleGraph.nikiforovAlphaBound_eq_silvaAlphaBound_one`,
  `SimpleGraph.convexAdjSpectralRadius_ge_nikiforovAlphaBound`,
  `SimpleGraph.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff`,
  `SimpleGraph.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff_of_two_le_card`,
  `SimpleGraph.convexAdjSpectralRadius_ge_silvaAlphaBound`,
  `SimpleGraph.convexAdjSpectralRadius_eq_silvaAlphaBound_iff`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.convexAdjSpectralRadius_star_fin_three_eq`,
  `SimpleGraph.completeGraph_fin_three_eq_bounds_at_one_and_not_star`,
  `SimpleGraph.completeGraph_fin_one_lt_nikiforovAlphaBound_one`.

## References

* Giovanni Barbarino, *A short note on $A_α$-eigenvalues for simple graphs*, arXiv:2601.18365
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Convex Adjacency Spectral Radius and Sorted Eigenvalues -/

section SpectralRadius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real spectral radius of Nikiforov's convex adjacency matrix `G.convexAdjMatrix α`. -/
noncomputable def convexAdjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (G.convexAdjMatrix α).realSpectralRadius

/-- Definitional expansion of `SimpleGraph.convexAdjSpectralRadius`. -/
theorem convexAdjSpectralRadius_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexAdjSpectralRadius α = (G.convexAdjMatrix α).realSpectralRadius :=
  rfl

/-- `SimpleGraph.convexAdjSpectralRadius` is independent of the choice of `DecidableRel`
instance. -/
theorem convexAdjSpectralRadius_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) (α : ℝ) :
    @convexAdjSpectralRadius V _ _ G d₁ α = @convexAdjSpectralRadius V _ _ G d₂ α := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- Nonnegativity of `SimpleGraph.convexAdjSpectralRadius`. -/
theorem convexAdjSpectralRadius_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ G.convexAdjSpectralRadius α :=
  (G.convexAdjMatrix α).realSpectralRadius_nonneg

/-- On an empty vertex type, `G.convexAdjSpectralRadius α` equals `0`. -/
@[simp]
theorem convexAdjSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    G.convexAdjSpectralRadius α = 0 :=
  (G.convexAdjMatrix α).realSpectralRadius_isEmpty

/-- The edgeless graph `⊥` on any finite vertex type has `convexAdjSpectralRadius` equal to `0`. -/
@[simp]
theorem convexAdjSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : ℝ) :
    (⊥ : SimpleGraph V).convexAdjSpectralRadius α = 0 := by
  rw [convexAdjSpectralRadius_def, convexAdjMatrix_bot, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, for `0 ≤ α ≤ 1`, `G.convexAdjSpectralRadius α` equals
the largest eigenvalue `maxEigenvalue` of `G.convexAdjMatrix α`. -/
theorem convexAdjSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α = (G.isSymm_convexAdjMatrix α).maxEigenvalue :=
  G.realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue hα0 hα1

/-- Rayleigh upper bound for `G.convexAdjSpectralRadius`:
`c ⬝ᵥ (G.convexAdjMatrix α *ᵥ c) ≤ G.convexAdjSpectralRadius α * (c ⬝ᵥ c)` for all `c : V → ℝ`. -/
theorem convexAdjSpectralRadius_dotProduct_mulVec_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (c : V → ℝ) :
    c ⬝ᵥ (G.convexAdjMatrix α *ᵥ c) ≤ G.convexAdjSpectralRadius α * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · let hS := G.isSymm_convexAdjMatrix α
    have h1 : c ⬝ᵥ (G.convexAdjMatrix α *ᵥ c) ≤ hS.maxEigenvalue * (c ⬝ᵥ c) :=
      hS.dotProduct_mulVec_le_maxEigenvalue_mul c
    have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
    have h2 : hS.maxEigenvalue * (c ⬝ᵥ c) ≤
        (G.convexAdjMatrix α).realSpectralRadius * (c ⬝ᵥ c) :=
      mul_le_mul_of_nonneg_right hS.maxEigenvalue_le_realSpectralRadius hcc
    exact h1.trans (h2.trans_eq (by rw [convexAdjSpectralRadius_def]))

/-- Rayleigh lower bound for `G.convexAdjSpectralRadius`: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.convexAdjMatrix α *ᵥ c)`, then `r ≤ G.convexAdjSpectralRadius α`. -/
theorem le_convexAdjSpectralRadius_of_dotProduct_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (α : ℝ) {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.convexAdjMatrix α *ᵥ c)) :
    r ≤ G.convexAdjSpectralRadius α := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right (hrc.trans (G.convexAdjSpectralRadius_dotProduct_mulVec_le α c))
    hc_pos

/-- At `α = 0`, `G.convexAdjSpectralRadius 0` equals the adjacency spectral radius
`G.adjSpectralRadius`. -/
@[simp]
theorem convexAdjSpectralRadius_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjSpectralRadius 0 = G.adjSpectralRadius := by
  rw [convexAdjSpectralRadius_def, convexAdjMatrix_zero, adjSpectralRadius_def]

/-- On a nonempty finite vertex type, at `α = 1`, `G.convexAdjSpectralRadius 1` equals the
maximum degree `G.maxDegree`. -/
theorem convexAdjSpectralRadius_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjSpectralRadius 1 = (G.maxDegree : ℝ) := by
  let hS := G.isSymm_convexAdjMatrix (1 : ℝ)
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue zero_le_one le_rfl]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
    have hray : hS.maxEigenvalue = v ⬝ᵥ (G.convexAdjMatrix (1 : ℝ) *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle : v ⬝ᵥ (G.convexAdjMatrix (1 : ℝ) *ᵥ v) ≤ (G.maxDegree : ℝ) * (v ⬝ᵥ v) := by
      simp only [convexAdjMatrix_one, dotProduct, degMatrix_mulVec_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdeg : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree i)
      have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith
    rw [hv1, mul_one] at hle
    exact hray.trans_le hle
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    let e : V → ℝ := Pi.single u 1
    have he1 : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have heA : e ⬝ᵥ (G.convexAdjMatrix (1 : ℝ) *ᵥ e) = (G.maxDegree : ℝ) := by
      simp [e, hu, dotProduct, degMatrix_mulVec_apply, Pi.single_apply]
    have hray := hS.dotProduct_mulVec_le_maxEigenvalue_mul e
    rwa [he1, heA, mul_one] at hray

/-- At `α = 1 / 2`, `G.convexAdjSpectralRadius (1 / 2)` equals
`(1 / 2) * G.signlessLapSpectralRadius`. -/
theorem convexAdjSpectralRadius_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjSpectralRadius (1 / 2) = (1 / 2) * G.signlessLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · let hS := G.isSymm_convexAdjMatrix (1 / 2 : ℝ)
    rw [G.convexAdjSpectralRadius_eq_maxEigenvalue (by norm_num) (by norm_num)]
    have hquad : ∀ x : V → ℝ,
        x ⬝ᵥ (G.convexAdjMatrix (1 / 2 : ℝ) *ᵥ x) =
          (1 / 2 : ℝ) * (x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)) := fun x ↦ by
      rw [G.convexAdjMatrix_half, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
      have hray : hS.maxEigenvalue = w ⬝ᵥ (G.convexAdjMatrix (1 / 2 : ℝ) *ᵥ w) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
      have hQ := G.signlessLapSpectralRadius_dotProduct_mulVec_le w
      rw [hw1, mul_one] at hQ
      rw [hray, hquad w]
      exact mul_le_mul_of_nonneg_left hQ (by norm_num)
    · obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
      have hQ : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      have hray := hS.dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [hquad v, hQ, hv1, mul_one] at hray
      exact hray

/-- The sorted real eigenvalues of `G.convexAdjMatrix α`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def sortedConvexAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_convexAdjMatrix α).eigenvalues₀

/-- Definitional expansion of `SimpleGraph.sortedConvexAdjEigenvalue`. -/
theorem sortedConvexAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.sortedConvexAdjEigenvalue α = (G.isHermitian_convexAdjMatrix α).eigenvalues₀ :=
  rfl

/-- The sorted real $A_\alpha$-eigenvalues `G.sortedConvexAdjEigenvalue α` are antitone. -/
theorem sortedConvexAdjEigenvalue_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Antitone (G.sortedConvexAdjEigenvalue α) :=
  (G.isHermitian_convexAdjMatrix α).eigenvalues₀_antitone

/-- On a nonempty finite vertex type, for `0 ≤ α ≤ 1`, `G.convexAdjSpectralRadius α` equals the
leading sorted eigenvalue `G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩`. -/
theorem convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α = G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ := by
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1,
    (G.isSymm_convexAdjMatrix α).maxEigenvalue_eq_eigenvalues₀_zero,
    sortedConvexAdjEigenvalue_def]

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- On a nonempty finite vertex type, for `0 ≤ α ≤ 1`, `G.convexAdjSpectralRadius α` equals the
Euclidean (`L²`) operator norm `‖G.convexAdjMatrix α‖`. -/
theorem convexAdjSpectralRadius_eq_l2OpNorm [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α = ‖G.convexAdjMatrix α‖ := by
  have hmax := G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1
  let hS := G.isSymm_convexAdjMatrix α
  let hH := G.isHermitian_convexAdjMatrix α
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ ?_
  · rw [convexAdjSpectralRadius_def, hS.realSpectralRadius_eq_max_abs_eigenvalues]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  · have hnn : 0 ≤ hS.maxEigenvalue := hmax ▸ G.convexAdjSpectralRadius_nonneg α
    rw [hmax]
    refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← hmax, convexAdjSpectralRadius_def]
    exact hS.abs_eigenvalue_le_realSpectralRadius i

end L2OpNorm

/-- Isomorphic finite simple graphs have equal `convexAdjSpectralRadius`. -/
theorem Iso.convexAdjSpectralRadius_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) :
    G.convexAdjSpectralRadius α = H.convexAdjSpectralRadius α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [convexAdjSpectralRadius_isEmpty, convexAdjSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [convexAdjSpectralRadius_def, convexAdjSpectralRadius_def,
      Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def]
    have hmap :
        (H.convexAdjMatrix α).map Complex.ofRealHom =
          Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv
            ((G.convexAdjMatrix α).map Complex.ofRealHom) := by
      rw [← e.reindex_convexAdjMatrix α]
      ext u v
      rfl
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hmap, AlgEquiv.spectrum_eq]

end SpectralRadius

/-! ### 2. Degree-Based Lower Bounds (Nikiforov 2017 & Silva Jr.–Oliveira–Costa 2024) -/

section DegreeBounds

/-- Nikiforov's (2017) maximum-degree lower bound
`((α * (Δ + 1)) + √(α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))) / 2` for `ρ(A_α(G))`. -/
noncomputable def nikiforovAlphaBound (Δ α : ℝ) : ℝ :=
  (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))) / 2

/-- Definitional expansion of `SimpleGraph.nikiforovAlphaBound`. -/
theorem nikiforovAlphaBound_def (Δ α : ℝ) :
    nikiforovAlphaBound Δ α =
      (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))) / 2 :=
  rfl

/-- Silva Jr.–Oliveira–Costa's (2024) minimum- and maximum-degree lower bound
`((α * (Δ + δ)) + √(α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2)) / 2` for `ρ(A_α(G))`. -/
noncomputable def silvaAlphaBound (δ Δ α : ℝ) : ℝ :=
  (α * (Δ + δ) + Real.sqrt (α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2)) / 2

/-- Definitional expansion of `SimpleGraph.silvaAlphaBound`. -/
theorem silvaAlphaBound_def (δ Δ α : ℝ) :
    silvaAlphaBound δ Δ α =
      (α * (Δ + δ) + Real.sqrt (α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2)) / 2 :=
  rfl

/-- Nikiforov's bound `nikiforovAlphaBound Δ α` coincides with `silvaAlphaBound 1 Δ α` via the
discriminant identity
`α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α) = α ^ 2 * (Δ - 1) ^ 2 + 4 * Δ * (1 - α) ^ 2`. -/
theorem nikiforovAlphaBound_eq_silvaAlphaBound_one (Δ α : ℝ) :
    nikiforovAlphaBound Δ α = silvaAlphaBound 1 Δ α := by
  rw [nikiforovAlphaBound_def, silvaAlphaBound_def]
  have hid : α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α) =
      α ^ 2 * (Δ - 1) ^ 2 + 4 * Δ * (1 - α) ^ 2 := by
    ring
  rw [hid]

private lemma silvaAlphaBound_quadratic (δ Δ α : ℝ) (hΔ : 0 ≤ Δ) :
    (silvaAlphaBound δ Δ α - α * Δ) * (silvaAlphaBound δ Δ α - α * δ) = Δ * (1 - α) ^ 2 := by
  rw [silvaAlphaBound_def]
  set D : ℝ := α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2
  have hD : 0 ≤ D := by positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  linear_combination (1 / 4 : ℝ) * hsq

private lemma sub_mul_silvaAlphaBound_pos (δ : ℝ) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α < 1) :
    0 < silvaAlphaBound δ Δ α - α * δ := by
  rw [silvaAlphaBound_def]
  set D : ℝ := α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hlt : (α * (Δ - δ)) ^ 2 < D := by
    have hpos : 0 < 4 * Δ * (1 - α) ^ 2 := by positivity
    dsimp [D]
    linarith
  have hsqrt : |α * (Δ - δ)| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [neg_le_abs (α * (Δ - δ))]

private lemma silvaAlphaBound_one {δ Δ : ℝ} (hδΔ : δ ≤ Δ) :
    silvaAlphaBound δ Δ 1 = Δ := by
  rw [silvaAlphaBound_def]
  have hsub : 0 ≤ Δ - δ := sub_nonneg.mpr hδΔ
  have hD : (1 : ℝ) ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - 1 : ℝ) ^ 2 = (Δ - δ) ^ 2 := by ring
  rw [hD, Real.sqrt_sq hsub]
  ring

private lemma silvaAlphaBound_zero_zero (α : ℝ) :
    silvaAlphaBound 0 0 α = 0 := by
  simp [silvaAlphaBound_def]

private lemma convexAdjMatrix_rayleigh_sub_silvaAlphaBound
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (Δ m : ℕ) (hu : G.degree u = Δ) (α : ℝ) :
    let μ : ℝ := silvaAlphaBound m Δ α
    let x : V → ℝ := fun v ↦ if v = u then μ - α * (m : ℝ) else if G.Adj u v then 1 - α else 0
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) - μ * (x ⬝ᵥ x) =
      α * (1 - α) ^ 2 * ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (m : ℝ)) +
        (1 - α) ^ 3 * ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
          if G.Adj v w then (1 : ℝ) else 0 := by
  intro μ x
  set N : Finset V := G.neighborFinset u
  set a : ℝ := μ - α * (m : ℝ)
  set b : ℝ := 1 - α
  have hN_card : (N.card : ℝ) = (Δ : ℝ) := by
    exact_mod_cast (G.card_neighborFinset_eq_degree u).trans hu
  have huN : u ∉ N := G.notMem_neighborFinset_self u
  let e : V → ℝ := fun v ↦ if v = u then 1 else 0
  let y : V → ℝ := fun v ↦ if v ∈ N then 1 else 0
  have hx_eq : x = a • e + b • y := by
    ext v
    by_cases hvu : v = u
    · subst hvu
      simp [x, e, y, huN, a]
    · simp [x, e, y, N, hvu, G.mem_neighborFinset, a, b]
  have hee : e ⬝ᵥ e = 1 := by
    simp [dotProduct, e]
  have hey : e ⬝ᵥ y = 0 := by
    simp [dotProduct, e, y, huN]
  have hye : y ⬝ᵥ e = 0 := dotProduct_comm y e ▸ hey
  have hyy : y ⬝ᵥ y = (Δ : ℝ) := by
    simp [dotProduct, y, hN_card]
  have hxx : x ⬝ᵥ x = a ^ 2 + (Δ : ℝ) * b ^ 2 := by
    rw [hx_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hee, hey, hye, hyy]
    ring
  have hAe : e ⬝ᵥ (G.convexAdjMatrix α *ᵥ e) = α * (Δ : ℝ) := by
    simp only [dotProduct, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, convexAdjMatrix_mulVec_apply, hu]
    simp
  have hye_A : y ⬝ᵥ (G.convexAdjMatrix α *ᵥ e) = (Δ : ℝ) * b := by
    simp only [dotProduct, y, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hterm : ∀ v ∈ N, (G.convexAdjMatrix α *ᵥ e) v = b := fun v hv ↦ by
      have hvu : v ≠ u := fun h ↦ huN (h ▸ hv)
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      have huNv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
      rw [convexAdjMatrix_mulVec_apply]
      simp [e, hvu, huNv, b]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hN_card]
  have hey_A : e ⬝ᵥ (G.convexAdjMatrix α *ᵥ y) = (Δ : ℝ) * b := by
    rw [(G.isSymm_convexAdjMatrix α).dotProduct_mulVec_comm]
    exact hye_A
  have hyy_A : y ⬝ᵥ (G.convexAdjMatrix α *ᵥ y) =
      α * ∑ v ∈ N, (G.degree v : ℝ) +
        b * ∑ v ∈ N, ∑ w ∈ N, if G.Adj v w then (1 : ℝ) else 0 := by
    simp only [dotProduct, y, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, convexAdjMatrix_mulVec_apply,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp [hv]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [b]
      have hinter : G.neighborFinset v ∩ N = N.filter (G.Adj v) := by
        ext w
        simp [N, G.mem_neighborFinset, and_comm]
      rw [hinter, Finset.sum_filter]
  have hxAx : x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) =
      a ^ 2 * (α * (Δ : ℝ)) + 2 * a * b * ((Δ : ℝ) * b) +
        b ^ 2 * (α * ∑ v ∈ N, (G.degree v : ℝ) +
          b * ∑ v ∈ N, ∑ w ∈ N, if G.Adj v w then (1 : ℝ) else 0) := by
    rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hAe, hey_A, hye_A, hyy_A]
    ring
  have hdeg_split : ∑ v ∈ N, (G.degree v : ℝ) =
      ∑ v ∈ N, ((G.degree v : ℝ) - (m : ℝ)) + (Δ : ℝ) * (m : ℝ) := by
    simp [Finset.sum_sub_distrib, hN_card]
  have hquad := silvaAlphaBound_quadratic m Δ α (Nat.cast_nonneg Δ)
  rw [hxAx, hxx, hdeg_split]
  linear_combination -a * hquad

private lemma silvaAlphaBound_le_convexAdjSpectralRadius_of_vertex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} {Δ m : ℕ} (hu : G.degree u = Δ) (hΔ : 0 < Δ) (hmΔ : m ≤ Δ)
    (hm : ∀ v ∈ G.neighborFinset u, m ≤ G.degree v) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    silvaAlphaBound m Δ α ≤ G.convexAdjSpectralRadius α := by
  have : Nonempty V := ⟨u⟩
  rcases eq_or_lt_of_le hα1 with rfl | hα1'
  · rw [silvaAlphaBound_one (Nat.cast_le.mpr hmΔ), G.convexAdjSpectralRadius_one, ← hu]
    exact Nat.cast_le.mpr (G.degree_le_maxDegree u)
  · set μ : ℝ := silvaAlphaBound m Δ α
    let x : V → ℝ := fun v ↦ if v = u then μ - α * (m : ℝ) else if G.Adj u v then 1 - α else 0
    have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    have hxu : 0 < x u := by
      simpa [x] using sub_mul_silvaAlphaBound_pos (m : ℝ) hΔR hα1'
    have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨u, hxu.ne'⟩
    have hid := convexAdjMatrix_rayleigh_sub_silvaAlphaBound G Δ m hu α
    have hterm1 : 0 ≤ α * (1 - α) ^ 2 * ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (m : ℝ)) := by
      refine mul_nonneg (mul_nonneg hα0 (sq_nonneg _)) (Finset.sum_nonneg fun v hv ↦ ?_)
      exact sub_nonneg.mpr (Nat.cast_le.mpr (hm v hv))
    have hterm2 : 0 ≤ (1 - α) ^ 3 * ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
        if G.Adj v w then (1 : ℝ) else 0 := by
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      refine mul_nonneg (pow_nonneg h1α 3) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ ?_)
      split_ifs <;> norm_num
    have hle : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) := by linarith
    exact G.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hx_ne hle

section PureGraphHelpers

private lemma one_le_degree_of_mem_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hv : v ∈ G.neighborFinset u) :
    1 ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr
    ((G.mem_neighborFinset u v).mp hv).symm⟩

private lemma connected_maxDegree_pos_of_two_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.maxDegree := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := hnt
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hdeg : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    exact lt_of_lt_of_le hdeg (G.degree_le_maxDegree u)

private lemma starGraph_iso_completeBipartiteGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {Δ : ℕ}
    (huniv : ∀ w : V, w = u ∨ G.Adj u w)
    (hindep : ∀ v w : V, v ≠ u → w ≠ u → ¬ G.Adj v w)
    (hdeg : G.degree u = Δ) :
    Nonempty (G ≃g completeBipartiteGraph Unit (Fin Δ)) ∧
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  classical
  let W := {w : V // w ≠ u}
  let e : V ≃ Unit ⊕ W :=
    { toFun := fun v ↦ if h : v = u then Sum.inl () else Sum.inr ⟨v, h⟩
      invFun := Sum.elim (fun _ ↦ u) Subtype.val
      left_inv := fun v ↦ by
        by_cases h : v = u <;> simp [h]
      right_inv := by
        rintro (⟨⟩ | ⟨w, hw⟩)
        · simp
        · simp [hw] }
  have hadj_iff : ∀ a b : V, G.Adj a b ↔ a ≠ b ∧ (a = u ∨ b = u) := fun a b ↦ by
    refine ⟨fun hab ↦ ⟨G.ne_of_adj hab, ?_⟩, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hindep a b hnot.1 hnot.2 hab
    · rintro ⟨hab, rfl | rfl⟩
      · exact (huniv b).resolve_left hab.symm
      · exact ((huniv a).resolve_left hab).symm
  have hisoW : G ≃g completeBipartiteGraph Unit W :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (completeBipartiteGraph Unit W).Adj (e a) (e b) ↔ G.Adj a b
        rw [hadj_iff a b]
        by_cases ha : a = u <;> by_cases hb : b = u
        · subst ha hb
          simp [e]
        · subst ha
          simp [e, hb, Ne.symm hb]
        · subst hb
          simp [e, ha]
        · simp [e, ha, hb] }
  have hcard_sub : Fintype.card W = Fintype.card V - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
  have hcard_Δ : Fintype.card W = Δ := by
    rw [← hdeg, ← card_neighborFinset_eq_degree, Fintype.card_subtype]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    exact ⟨fun hwu ↦ (huniv w).resolve_left hwu, fun huw ↦ (G.ne_of_adj huw).symm⟩
  refine ⟨⟨hisoW.trans (completeBipartiteGraphCongr (Equiv.refl Unit)
      (Fintype.equivFinOfCardEq hcard_Δ))⟩,
    ⟨hisoW.trans (completeBipartiteGraphCongr (Equiv.refl Unit)
      (Fintype.equivFinOfCardEq hcard_sub))⟩⟩

private lemma degree_completeBipartiteGraph_unit_fin_left (Δ : ℕ)
    [DecidableRel (completeBipartiteGraph Unit (Fin Δ)).Adj] :
    (completeBipartiteGraph Unit (Fin Δ)).degree (Sum.inl ()) = Δ := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph Unit (Fin Δ)).neighborFinset (Sum.inl ()) =
      Finset.univ.image Sum.inr := by
    ext x
    cases x <;> simp
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_unit_fin_right (Δ : ℕ) (j : Fin Δ)
    [DecidableRel (completeBipartiteGraph Unit (Fin Δ)).Adj] :
    (completeBipartiteGraph Unit (Fin Δ)).degree (Sum.inr j) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph Unit (Fin Δ)).neighborFinset (Sum.inr j) =
      {Sum.inl ()} := by
    ext x
    cases x <;> simp
  rw [hset, Finset.card_singleton]

private lemma maxDegree_completeBipartiteGraph_unit_fin {Δ : ℕ} (hΔ : 0 < Δ)
    [DecidableRel (completeBipartiteGraph Unit (Fin Δ)).Adj] :
    (completeBipartiteGraph Unit (Fin Δ)).maxDegree = Δ := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ Δ ?_) ?_
  · rintro (⟨⟩ | j)
    · exact (degree_completeBipartiteGraph_unit_fin_left Δ).le
    · rw [degree_completeBipartiteGraph_unit_fin_right Δ j]
      exact hΔ
  · exact (degree_completeBipartiteGraph_unit_fin_left Δ).symm.trans_le (degree_le_maxDegree _ _)

end PureGraphHelpers

private lemma nonempty_iso_star_of_convexAdjSpectralRadius_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u : V} {Δ m : ℕ} (hu : G.degree u = Δ) (hΔ : 0 < Δ)
    (hm : ∀ v ∈ G.neighborFinset u, m ≤ G.degree v) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (heq : G.convexAdjSpectralRadius α = silvaAlphaBound m Δ α) :
    Nonempty (G ≃g completeBipartiteGraph Unit (Fin Δ)) ∧
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  have : Nonempty V := ⟨u⟩
  set μ : ℝ := silvaAlphaBound m Δ α
  let x : V → ℝ := fun v ↦ if v = u then μ - α * (m : ℝ) else if G.Adj u v then 1 - α else 0
  let hS := G.isSymm_convexAdjMatrix α
  have hmax : hS.maxEigenvalue = μ := by
    rw [← G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le, heq]
  have hid := convexAdjMatrix_rayleigh_sub_silvaAlphaBound G Δ m hu α
  have hray_le : x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
    rw [← hmax]
    exact hS.dotProduct_mulVec_le_maxEigenvalue_mul x
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hterm1 : 0 ≤ α * (1 - α) ^ 2 * ∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (m : ℝ)) := by
    refine mul_nonneg (mul_nonneg hα0 (sq_nonneg _)) (Finset.sum_nonneg fun v hv ↦ ?_)
    exact sub_nonneg.mpr (Nat.cast_le.mpr (hm v hv))
  have hsum_adj_nn : 0 ≤ ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
      if G.Adj v w then (1 : ℝ) else 0 := by
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    split_ifs <;> norm_num
  have hterm2 : 0 ≤ (1 - α) ^ 3 * ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
      if G.Adj v w then (1 : ℝ) else 0 :=
    mul_nonneg (pow_nonneg h1α.le 3) hsum_adj_nn
  have hray_eq : x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) = hS.maxEigenvalue * (x ⬝ᵥ x) := by
    rw [hmax]
    linarith
  have heig_x : G.convexAdjMatrix α *ᵥ x = μ • x := by
    rw [← hmax]
    exact hS.mulVec_eq_maxEigenvalue_smul_of_dotProduct hray_eq
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hxu : 0 < x u := by
    simpa [x] using sub_mul_silvaAlphaBound_pos (m : ℝ) hΔR hα1
  have hx_nn : ∀ w : V, 0 ≤ x w := fun w ↦ by
    dsimp [x]
    split_ifs
    · simpa [x] using hxu.le
    · exact h1α.le
    · exact le_rfl
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨u, hxu.ne'⟩
  have hx_pos : ∀ w : V, 0 < x w :=
    hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hx_nn hx_ne heig_x
  have huniv : ∀ w : V, w = u ∨ G.Adj u w := fun w ↦ by
    by_contra hnot
    push Not at hnot
    have hxw0 : x w = 0 := by simp [x, hnot.1, hnot.2]
    exact (hx_pos w).ne' hxw0
  have hterm2_zero : (1 - α) ^ 3 * (∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
      if G.Adj v w then (1 : ℝ) else 0) = 0 := by
    linarith
  have hsum_adj_zero : ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset u,
      (if G.Adj v w then (1 : ℝ) else 0) = 0 :=
    (mul_eq_zero.mp hterm2_zero).resolve_left (pow_pos h1α 3).ne'
  have hrow_zero : ∀ v ∈ G.neighborFinset u,
      (∑ w ∈ G.neighborFinset u, if G.Adj v w then (1 : ℝ) else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> norm_num).mp hsum_adj_zero
  have hindep : ∀ v w : V, v ≠ u → w ≠ u → ¬ G.Adj v w := fun v w hvu hwu hadj ↦ by
    have hvN : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr ((huniv v).resolve_left hvu)
    have hwN : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr ((huniv w).resolve_left hwu)
    have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
      split_ifs <;> norm_num).mp (hrow_zero v hvN) w hwN
    simp [hadj] at hcell
  exact starGraph_iso_completeBipartiteGraph huniv hindep hu

private lemma convexAdjSpectralRadius_completeBipartiteGraph_unit_fin {Δ : ℕ} (hΔ : 0 < Δ)
    [DecidableRel (completeBipartiteGraph Unit (Fin Δ)).Adj] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    (completeBipartiteGraph Unit (Fin Δ)).convexAdjSpectralRadius α =
      nikiforovAlphaBound Δ α := by
  let K := completeBipartiteGraph Unit (Fin Δ)
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  rw [nikiforovAlphaBound_eq_silvaAlphaBound_one _ α]
  rcases eq_or_lt_of_le hα1 with rfl | hα1'
  · rw [K.convexAdjSpectralRadius_one, maxDegree_completeBipartiteGraph_unit_fin hΔ,
      silvaAlphaBound_one (by exact_mod_cast hΔ)]
  · set μ : ℝ := silvaAlphaBound 1 Δ α
    let v : Unit ⊕ Fin Δ → ℝ := Sum.elim (fun _ ↦ μ - α) (fun _ ↦ 1 - α)
    have hμa : 0 < μ - α := by
      simpa [μ] using sub_mul_silvaAlphaBound_pos 1 hΔR hα1'
    have h1α : 0 < 1 - α := sub_pos.mpr hα1'
    have hv_nn : ∀ x, 0 ≤ v x := by
      rintro (⟨⟩ | j)
      · exact hμa.le
      · exact h1α.le
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨Sum.inl (), hμa.ne'⟩
    have hquad : (μ - α * (Δ : ℝ)) * (μ - α) = (Δ : ℝ) * (1 - α) ^ 2 := by
      simpa [μ] using silvaAlphaBound_quadratic 1 Δ α hΔR.le
    have heig : K.convexAdjMatrix α *ᵥ v = μ • v := by
      ext x
      rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      cases x with
      | inl u =>
        have hdeg : K.degree (Sum.inl u) = Δ := degree_completeBipartiteGraph_unit_fin_left Δ
        have hN : K.neighborFinset (Sum.inl u) = Finset.univ.image Sum.inr := by
          ext y
          cases y <;> simp [K]
        rw [hdeg, hN, Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
        simp only [v, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        linear_combination -hquad
      | inr j =>
        have hdeg : K.degree (Sum.inr j) = 1 := degree_completeBipartiteGraph_unit_fin_right Δ j
        have hN : K.neighborFinset (Sum.inr j) = {Sum.inl ()} := by
          ext y
          cases y <;> simp [K]
        rw [hdeg, hN, Finset.sum_singleton]
        simp only [v, Sum.elim_inr, Sum.elim_inl, Nat.cast_one, mul_one]
        ring
    have : Nonempty (Fin Δ) := ⟨⟨0, hΔ⟩⟩
    have hK_conn : K.Connected := by
      refine ⟨fun x y ↦ ?_⟩
      rcases x with ⟨⟩ | j₁ <;> rcases y with ⟨⟩ | j₂
      · exact Reachable.refl _
      · exact (by simp [K] : K.Adj (Sum.inl ()) (Sum.inr j₂)).reachable
      · exact (by simp [K] : K.Adj (Sum.inr j₁) (Sum.inl ())).reachable
      · exact (by simp [K] : K.Adj (Sum.inr j₁) (Sum.inl ())).reachable.trans
          (by simp [K] : K.Adj (Sum.inl ()) (Sum.inr j₂)).reachable
    rw [K.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1]
    exact (hK_conn.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1' hv_nn hv_ne
      heig).symm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Nikiforov's (2017) degree-based spectral lower bound**: for any finite simple graph `G` with
`0 < G.maxDegree` and `0 ≤ α ≤ 1`,
`nikiforovAlphaBound G.maxDegree α ≤ G.convexAdjSpectralRadius α`. -/
theorem convexAdjSpectralRadius_ge_nikiforovAlphaBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 0 < G.maxDegree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nikiforovAlphaBound G.maxDegree α ≤ G.convexAdjSpectralRadius α := by
  have : Nonempty V := by
    by_contra! hV
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  rw [nikiforovAlphaBound_eq_silvaAlphaBound_one _ α, ← Nat.cast_one]
  exact silvaAlphaBound_le_convexAdjSpectralRadius_of_vertex G hu.symm hΔ hΔ
    (fun v hv ↦ one_le_degree_of_mem_neighborFinset hv) hα0 hα1

/-- **Nikiforov's (2017) star equality characterization**: a finite connected simple graph `G` with
`0 < G.maxDegree` attains `G.convexAdjSpectralRadius α = nikiforovAlphaBound G.maxDegree α` for
`0 ≤ α < 1` if and only if `G` is isomorphic to the star `completeBipartiteGraph Unit (Fin
G.maxDegree)`. -/
theorem convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 0 < G.maxDegree) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = nikiforovAlphaBound G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    rw [nikiforovAlphaBound_eq_silvaAlphaBound_one _ α, ← Nat.cast_one] at heq
    exact (nonempty_iso_star_of_convexAdjSpectralRadius_eq hG hu.symm hΔ
      (fun v hv ↦ one_le_degree_of_mem_neighborFinset hv) hα0 hα1 heq).1
  · classical
    rw [φ.convexAdjSpectralRadius_eq α]
    exact convexAdjSpectralRadius_completeBipartiteGraph_unit_fin hΔ hα0 hα1.le

/-- **Nikiforov's (2017) star equality characterization (order `≥ 2` form)**: a finite connected
simple graph `G` with `2 ≤ Fintype.card V` attains
`G.convexAdjSpectralRadius α = nikiforovAlphaBound G.maxDegree α` for `0 ≤ α < 1` if and only if
`G` is isomorphic to `completeBipartiteGraph Unit (Fin G.maxDegree)`. -/
theorem convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff_of_two_le_card {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = nikiforovAlphaBound G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) :=
  convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff hG
    (connected_maxDegree_pos_of_two_le_card hG hcard) hα0 hα1

/-- **Silva Jr.–Oliveira–Costa's (2024) degree-based spectral lower bound**: for any finite simple
graph `G` with `2 ≤ Fintype.card V` and `0 ≤ α ≤ 1`,
`silvaAlphaBound G.minDegree G.maxDegree α ≤ G.convexAdjSpectralRadius α`. -/
theorem convexAdjSpectralRadius_ge_silvaAlphaBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    silvaAlphaBound G.minDegree G.maxDegree α ≤ G.convexAdjSpectralRadius α := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ_pos
  · have hδ0 : G.minDegree = 0 := Nat.eq_zero_of_le_zero (hΔ0 ▸ G.minDegree_le_maxDegree)
    rw [hδ0, hΔ0, Nat.cast_zero, silvaAlphaBound_zero_zero]
    exact G.convexAdjSpectralRadius_nonneg α
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    exact silvaAlphaBound_le_convexAdjSpectralRadius_of_vertex G hu.symm hΔ_pos
      G.minDegree_le_maxDegree (fun v _ ↦ G.minDegree_le_degree v) hα0 hα1

/-- **Silva Jr.–Oliveira–Costa's (2024) star equality characterization**: a finite connected simple
graph `G` with `2 ≤ Fintype.card V` attains
`G.convexAdjSpectralRadius α = silvaAlphaBound G.minDegree G.maxDegree α` for `0 ≤ α < 1` if and
only if `G` is isomorphic to the star `completeBipartiteGraph Unit (Fin (Fintype.card V - 1))`. -/
theorem convexAdjSpectralRadius_eq_silvaAlphaBound_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = silvaAlphaBound G.minDegree G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · have hΔ : 0 < G.maxDegree := connected_maxDegree_pos_of_two_le_card hG hcard
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    exact (nonempty_iso_star_of_convexAdjSpectralRadius_eq hG hu.symm hΔ
      (fun v _ ↦ G.minDegree_le_degree v) hα0 hα1 heq).2
  · classical
    set Δ : ℕ := Fintype.card V - 1
    have hΔ : 0 < Δ := by omega
    have hmax : G.maxDegree = Δ := by
      refine le_antisymm (maxDegree_le_of_forall_degree_le _ Δ fun v ↦ ?_) ?_
      · rw [← φ.degree_eq v]
        rcases φ v with ⟨⟩ | j
        · exact (degree_completeBipartiteGraph_unit_fin_left Δ).le
        · rw [degree_completeBipartiteGraph_unit_fin_right Δ j]
          exact hΔ
      · have hdeg := (φ.degree_eq (φ.symm (Sum.inl ()))).symm
        rw [φ.apply_symm_apply, degree_completeBipartiteGraph_unit_fin_left Δ] at hdeg
        exact hdeg ▸ G.degree_le_maxDegree _
    have hmin : G.minDegree = 1 := by
      refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ 1 fun v ↦ ?_)
      · have hdeg := (φ.degree_eq (φ.symm (Sum.inr ⟨0, hΔ⟩))).symm
        rw [φ.apply_symm_apply, degree_completeBipartiteGraph_unit_fin_right Δ ⟨0, hΔ⟩] at hdeg
        exact hdeg ▸ G.minDegree_le_degree _
      · rw [← φ.degree_eq v]
        rcases φ v with ⟨⟩ | j
        · rw [degree_completeBipartiteGraph_unit_fin_left Δ]
          exact hΔ
        · rw [degree_completeBipartiteGraph_unit_fin_right Δ j]
    rw [hmin, hmax, Nat.cast_one, ← nikiforovAlphaBound_eq_silvaAlphaBound_one _ α,
      φ.convexAdjSpectralRadius_eq α]
    exact convexAdjSpectralRadius_completeBipartiteGraph_unit_fin hΔ hα0 hα1.le

end DegreeBounds

/-! ### 3. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `K_{1,3}` (`completeBipartiteGraph Unit (Fin 3)`): for
every `0 ≤ α ≤ 1`, its convex adjacency spectral radius equals `nikiforovAlphaBound 3 α`. -/
theorem convexAdjSpectralRadius_star_fin_three_eq
    [DecidableRel (completeBipartiteGraph Unit (Fin 3)).Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (completeBipartiteGraph Unit (Fin 3)).convexAdjSpectralRadius α =
      nikiforovAlphaBound 3 α :=
  convexAdjSpectralRadius_completeBipartiteGraph_unit_fin (by decide : 0 < 3) hα0 hα1

/-- Sharpness witness for the strict condition `α < 1` in the star equality characterizations:
on `K₃` (`completeGraph (Fin 3)`), at `α = 1` the convex adjacency spectral radius attains both
Nikiforov's bound and Silva Jr.–Oliveira–Costa's bound, yet `K₃` is not isomorphic to the star
`completeBipartiteGraph Unit (Fin 2)`. -/
theorem completeGraph_fin_three_eq_bounds_at_one_and_not_star :
    (completeGraph (Fin 3)).convexAdjSpectralRadius 1 =
      nikiforovAlphaBound (completeGraph (Fin 3)).maxDegree 1 ∧
    (completeGraph (Fin 3)).convexAdjSpectralRadius 1 =
      silvaAlphaBound (completeGraph (Fin 3)).minDegree (completeGraph (Fin 3)).maxDegree 1 ∧
    ¬ Nonempty (completeGraph (Fin 3) ≃g completeBipartiteGraph Unit (Fin 2)) := by
  classical
  have hmax : (completeGraph (Fin 3)).maxDegree = 2 := by
    rw [maxDegree_top, Fintype.card_fin]
  have hmin : (completeGraph (Fin 3)).minDegree = 2 := by
    rw [minDegree_top, Fintype.card_fin]
  have hrad : (completeGraph (Fin 3)).convexAdjSpectralRadius 1 = 2 := by
    rw [convexAdjSpectralRadius_one, hmax]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hrad, hmax, nikiforovAlphaBound_def]
    norm_num
  · rw [hrad, hmin, hmax, silvaAlphaBound_def]
    norm_num
  · rintro ⟨φ⟩
    have hdeg1 : (completeGraph (Fin 3)).degree (φ.symm (Sum.inr 0)) = 2 :=
      complete_graph_degree _
    have hdeg2 : (completeGraph (Fin 3)).degree (φ.symm (Sum.inr 0)) = 1 := by
      have h := (φ.degree_eq (φ.symm (Sum.inr 0))).symm
      rwa [φ.apply_symm_apply, degree_completeBipartiteGraph_unit_fin_right 2 0] at h
    omega

/-- Sharpness witness for `0 < G.maxDegree` in `convexAdjSpectralRadius_ge_nikiforovAlphaBound`:
on `K₁` (`completeGraph (Fin 1)`), `Δ = 0` and `(completeGraph (Fin 1)).convexAdjSpectralRadius 1
= 0 < 1 = nikiforovAlphaBound (completeGraph (Fin 1)).maxDegree 1`. -/
theorem completeGraph_fin_one_lt_nikiforovAlphaBound_one :
    (completeGraph (Fin 1)).convexAdjSpectralRadius 1 <
      nikiforovAlphaBound (completeGraph (Fin 1)).maxDegree 1 := by
  have hmax : (completeGraph (Fin 1)).maxDegree = 0 := by
    rw [maxDegree_top, Fintype.card_fin]
  have hrad : (completeGraph (Fin 1)).convexAdjSpectralRadius 1 = 0 := by
    rw [convexAdjSpectralRadius_one, hmax, Nat.cast_zero]
  rw [hrad, hmax, nikiforovAlphaBound_def]
  norm_num

end Witnesses

end SimpleGraph
