module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Oppenheim's Trickling Down Theorem, Weighted Cheeger Inequality, and Expander Diameter Bound

This module develops spectral expansion, weighted edge-cut Cheeger bounds, logarithmic expander
diameter bounds, and Oppenheim's local-to-global Trickling Down Theorem in Lean with standard
axioms:

1. **Weighted Finite Graphs (`WeightedGraph`)**: symmetric edge probability measures
   `w₁ : V → V → ℝ` with positive vertex weights `w₀ u = ∑ v, w₁ u v`, inner product `wInner`,
   squared norm `wNormSq`, and Markov walk operator `walkOp`.
2. **Spectral Bounds and Normalized Walk Matrix**: `HasSpectralBound`, Hermitian bridge to
   `normWalkMatrix u v = w₁ u v / √(w₀ u * w₀ v)`, nonzero mean-zero eigenvector achieving the
   maximum Rayleigh quotient via `LinearMap.IsSymmetric.eigenvectorBasis`, and strict spectral gap
   `μ < 1` on connected weighted graphs (`IsConnected`).
3. **Weighted Graph Cheeger Inequality**: `weightedCheeger : ℝ≥0∞`
   (`inf_{∅ ⊂ A ⊂ V} 2 w₁(E(A, Aᶜ)) / min(w₀(A), 1 - w₀(A))`), proving
   `(1 - λ) w₀(A) (1 - w₀(A)) ≤ w₁(E(A, Aᶜ))` and `ENNReal.ofReal (1 - λ) ≤ weightedCheeger`.
4. **Expander Diameter Bound (`SimpleGraph.dist_le_log_card_of_vertexExpansion`)**: BFS ball growth
   `min (|V| / 2) ((1 + α)^r) ≤ |B(v, r)|`, diameter bound
   `dist u v ≤ 2 * (log |V| / log (1 + α)) + 2`, and edge-to-vertex expansion `α = h / Δ`.
5. **Pure Weighted 2-Complexes and Trickling Down (`WeightedSimplicial2Complex`)**: Garland's three
   local-to-global identities, Oppenheim's Trickling Down Theorem (`λ ↦ λ / (1 - λ)` under
   1-skeleton connectedness and `λ < 1`), and concrete `[Nontrivial]` positive (`K₄⁽²⁾` on `Fin 4`)
   and sharpness (`K₃ ⊔ K₃` on `Fin 6`) witnesses.

## Main declarations

* `WeightedGraph`, `WeightedGraph.w₀`, `WeightedGraph.wInner`, `WeightedGraph.wNormSq`,
  `WeightedGraph.walkOp`, `WeightedGraph.HasSpectralBound`, `WeightedGraph.normWalkMatrix`,
  `WeightedGraph.exists_max_rayleigh_eigenvector`
* `WeightedGraph.toSimpleGraph`, `WeightedGraph.IsConnected`,
  `WeightedGraph.eq_const_of_wInner_walkOp_eq_wNormSq`,
  `WeightedGraph.IsConnected.wInner_walkOp_lt_wNormSq`,
  `WeightedGraph.IsConnected.exists_lt_one_hasSpectralBound`
* `WeightedGraph.setWeight`, `WeightedGraph.cutWeight`, `WeightedGraph.weightedCheeger`,
  `WeightedGraph.cutWeight_ge_of_hasSpectralBound`,
  `WeightedGraph.two_mul_cutWeight_ge_of_hasSpectralBound`,
  `WeightedGraph.weightedCheeger_ge_of_hasSpectralBound`,
  `WeightedGraph.hasSpectralBound_of_uniform_offDiag`
* `SimpleGraph.vertexBoundaryFinset`,
  `SimpleGraph.card_interedges_compl_le_mul_card_vertexBoundaryFinset`,
  `SimpleGraph.vertexExpansion_of_edgeExpansion`, `SimpleGraph.bfsBallFinset`,
  `SimpleGraph.bfsBallFinset_card_gt_half_or_pow_le`,
  `SimpleGraph.bfsBallFinset_growth_of_vertexExpansion`,
  `SimpleGraph.dist_le_log_card_of_vertexExpansion`,
  `SimpleGraph.dist_le_log_card_of_edgeExpansion`
* `WeightedSimplicial2Complex`, `WeightedSimplicial2Complex.skeleton1`,
  `WeightedSimplicial2Complex.LinkVertex`, `WeightedSimplicial2Complex.linkGraph`,
  `WeightedSimplicial2Complex.garland_link_mean`,
  `WeightedSimplicial2Complex.garland_sum_mul_link_mean`,
  `WeightedSimplicial2Complex.garland_sum_wNormSq`,
  `WeightedSimplicial2Complex.garland_sum_wInner_walkOp`,
  `WeightedSimplicial2Complex.wInner_walkOp_le_add_wNormSq_walkOp`,
  `WeightedSimplicial2Complex.hasSpectralBound_tricklingDown`,
  `WeightedSimplicial2Complex.hasSpectralBound_and_cheeger_of_lt_half`,
  `WeightedSimplicial2Complex.complete2ComplexFin4`,
  `WeightedSimplicial2Complex.complete2ComplexFin4_hasSpectralBound`,
  `WeightedSimplicial2Complex.twoTrianglesFin6`,
  `WeightedSimplicial2Complex.twoTrianglesFin6_sharpness`

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Matrix
open scoped ENNReal BigOperators

/-! ### 1. Weighted Finite Graphs and Normalized Walk Operator -/

/-- A finite graph on `V` equipped with a symmetric probability distribution `w₁` on oriented
non-loop edges and strictly positive induced vertex weights `w₀ u = ∑ v, w₁ u v`. -/
@[ext]
structure WeightedGraph (V : Type*) [Fintype V] where
  /-- Symmetric nonnegative edge weights normalized so `∑ u, ∑ v, w₁ u v = 1`. -/
  w₁ : V → V → ℝ
  /-- Edge weights vanish on the diagonal. -/
  w₁_diag : ∀ u : V, w₁ u u = 0
  /-- Edge weights are symmetric. -/
  w₁_symm : ∀ u v : V, w₁ u v = w₁ v u
  /-- Edge weights are nonnegative. -/
  w₁_nonneg : ∀ u v : V, 0 ≤ w₁ u v
  /-- Total weight over ordered vertex pairs equals `1`. -/
  sum_w₁ : ∑ u : V, ∑ v : V, w₁ u v = 1
  /-- Every vertex has strictly positive incident weight. -/
  w₀_pos' : ∀ u : V, 0 < ∑ v : V, w₁ u v

namespace WeightedGraph

section Basic

variable {V : Type*} [Fintype V] (G : WeightedGraph V)

attribute [simp, grind =] WeightedGraph.w₁_diag
attribute [simp] WeightedGraph.sum_w₁

/-- Induced vertex probability weight `w₀ u := ∑ v, G.w₁ u v`. -/
noncomputable def w₀ (u : V) : ℝ := ∑ v : V, G.w₁ u v

/-- Definitional expansion of `WeightedGraph.w₀`. -/
theorem w₀_def (u : V) : G.w₀ u = ∑ v : V, G.w₁ u v := rfl

/-- Strict positivity of the induced vertex weight `G.w₀ u`. -/
theorem w₀_pos (u : V) : 0 < G.w₀ u := G.w₀_pos' u

/-- Nonnegativity of `G.w₀ u`. -/
theorem w₀_nonneg (u : V) : 0 ≤ G.w₀ u := (G.w₀_pos u).le

/-- Nonvanishing of `G.w₀ u`. -/
theorem w₀_ne_zero (u : V) : G.w₀ u ≠ 0 := (G.w₀_pos u).ne'

@[simp, grind =] theorem sum_w₀ : ∑ u : V, G.w₀ u = 1 := G.sum_w₁

/-- Any vertex set admitting a `WeightedGraph` is nonempty. -/
theorem nonempty (H : WeightedGraph V) : Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  linarith [H.sum_w₀, show ∑ u : V, H.w₀ u = 0 from Finset.sum_eq_zero fun u _ ↦ isEmptyElim u]

/-- Any vertex set admitting a `WeightedGraph` has at least two distinct vertices. -/
theorem nontrivial (H : WeightedGraph V) : Nontrivial V := by
  obtain ⟨u⟩ := H.nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (H.w₀_ne_zero u)
  exact ⟨⟨u, v, fun huv ↦ hv (huv ▸ H.w₁_diag u)⟩⟩

/-- Weighted inner product `⟨f, g⟩ := ∑ u, w₀ u * f u * g u` on `V → ℝ`. -/
noncomputable def wInner (f g : V → ℝ) : ℝ := ∑ u : V, G.w₀ u * f u * g u

/-- Definitional expansion of `WeightedGraph.wInner`. -/
theorem wInner_def (f g : V → ℝ) : G.wInner f g = ∑ u : V, G.w₀ u * f u * g u := rfl

/-- Symmetry of the weighted inner product `G.wInner`. -/
theorem wInner_comm (f g : V → ℝ) : G.wInner f g = G.wInner g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem wInner_zero_left (g : V → ℝ) : G.wInner 0 g = 0 := by simp [wInner_def]

@[simp, grind =] theorem wInner_zero_right (f : V → ℝ) : G.wInner f 0 = 0 := by simp [wInner_def]

@[simp, grind =] theorem wInner_one_one : G.wInner 1 1 = 1 := by simp [wInner_def]

/-- Linearity of `G.wInner` in the first argument. -/
theorem wInner_add_left (f₁ f₂ g : V → ℝ) :
    G.wInner (f₁ + f₂) g = G.wInner f₁ g + G.wInner f₂ g := by
  simp only [wInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `G.wInner` in the second argument. -/
theorem wInner_add_right (f g₁ g₂ : V → ℝ) :
    G.wInner f (g₁ + g₂) = G.wInner f g₁ + G.wInner f g₂ := by
  rw [G.wInner_comm, G.wInner_add_left, G.wInner_comm f g₁, G.wInner_comm f g₂]

/-- Scalar homogeneity of `G.wInner` in the first argument. -/
theorem wInner_smul_left (c : ℝ) (f g : V → ℝ) :
    G.wInner (c • f) g = c * G.wInner f g := by
  simp only [wInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `G.wInner` in the second argument. -/
theorem wInner_smul_right (c : ℝ) (f g : V → ℝ) :
    G.wInner f (c • g) = c * G.wInner f g := by
  rw [G.wInner_comm, G.wInner_smul_left, G.wInner_comm]

/-- Weighted squared `L²(w₀)`-norm `‖f‖² := ⟨f, f⟩`. -/
noncomputable def wNormSq (f : V → ℝ) : ℝ := G.wInner f f

/-- Definitional expansion of `WeightedGraph.wNormSq`. -/
theorem wNormSq_def (f : V → ℝ) : G.wNormSq f = G.wInner f f := rfl

@[simp, grind =] theorem wNormSq_zero : G.wNormSq 0 = 0 := G.wInner_zero_left 0

@[simp, grind =] theorem wNormSq_one : G.wNormSq 1 = 1 := G.wInner_one_one

/-- Nonnegativity of `G.wNormSq f`. -/
theorem wNormSq_nonneg (f : V → ℝ) : 0 ≤ G.wNormSq f :=
  Finset.sum_nonneg fun u _ ↦ by have := G.w₀_nonneg u; nlinarith [sq_nonneg (f u)]

@[simp, grind =]
theorem wNormSq_eq_zero_iff {f : V → ℝ} : G.wNormSq f = 0 ↔ f = 0 := by
  rw [wNormSq_def, wInner_def, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ by
    have := G.w₀_nonneg u; nlinarith [sq_nonneg (f u)]]
  refine ⟨fun h ↦ funext fun u ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  rcases mul_eq_zero.mp (h u (Finset.mem_univ u)) with hw | hf
  · exact (mul_eq_zero.mp hw).resolve_left (G.w₀_ne_zero u)
  · exact hf

/-- Strict positivity of `G.wNormSq f` for `f ≠ 0`. -/
theorem wNormSq_pos_of_ne_zero {f : V → ℝ} (hf : f ≠ 0) : 0 < G.wNormSq f :=
  lt_of_le_of_ne (G.wNormSq_nonneg f) (Ne.symm (G.wNormSq_eq_zero_iff.not.mpr hf))

/-- Cauchy–Schwarz inequality `(wInner f g)² ≤ wNormSq f * wNormSq g`. -/
theorem sq_wInner_le_mul_wNormSq (f g : V → ℝ) :
    (G.wInner f g) ^ 2 ≤ G.wNormSq f * G.wNormSq g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun u ↦ Real.sqrt (G.w₀ u) * f u) (fun u ↦ Real.sqrt (G.w₀ u) * g u)
  have h1 : ∑ u : V, (Real.sqrt (G.w₀ u) * f u) * (Real.sqrt (G.w₀ u) * g u) = G.wInner f g :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [show (Real.sqrt (G.w₀ u) * f u) * (Real.sqrt (G.w₀ u) * g u) =
        (Real.sqrt (G.w₀ u) * Real.sqrt (G.w₀ u)) * f u * g u by ring,
        Real.mul_self_sqrt (G.w₀_nonneg u)]
  have hsq : ∀ h : V → ℝ, ∑ u : V, (Real.sqrt (G.w₀ u) * h u) ^ 2 = G.wNormSq h := fun h ↦
    Finset.sum_congr rfl fun u _ ↦ by rw [mul_pow, Real.sq_sqrt (G.w₀_nonneg u)]; ring
  rwa [h1, hsq f, hsq g] at hcs

/-- Markov random-walk / normalized adjacency operator
`(G.walkOp f) u := (G.w₀ u)⁻¹ * ∑ v, G.w₁ u v * f v`. -/
noncomputable def walkOp (f : V → ℝ) (u : V) : ℝ := (G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * f v

/-- Definitional expansion of `WeightedGraph.walkOp`. -/
theorem walkOp_def (f : V → ℝ) (u : V) :
    G.walkOp f u = (G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * f v := rfl

@[simp, grind =]
theorem walkOp_apply (f : V → ℝ) (u : V) :
    G.walkOp f u = (G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * f v := rfl

@[simp, grind =] theorem walkOp_zero : G.walkOp 0 = 0 := by ext u; simp

/-- Constant functions are fixed by `G.walkOp` (eigenvalue `1`). -/
theorem walkOp_const (c : ℝ) : G.walkOp (fun _ ↦ c) = fun _ ↦ c := by
  ext u; rw [walkOp_def, ← Finset.sum_mul, ← w₀_def, inv_mul_cancel_left₀ (G.w₀_ne_zero u)]

@[simp, grind =] theorem walkOp_one : G.walkOp 1 = 1 := G.walkOp_const 1

/-- Linearity of `G.walkOp` under addition. -/
theorem walkOp_add (f g : V → ℝ) : G.walkOp (f + g) = G.walkOp f + G.walkOp g := by
  ext u; simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `G.walkOp`. -/
theorem walkOp_smul (c : ℝ) (f : V → ℝ) : G.walkOp (c • f) = c • G.walkOp f := by
  ext u; simp only [walkOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Edge-expectation formula `⟨f, walkOp g⟩ = ∑ u, ∑ v, w₁ u v * f u * g v`. -/
theorem wInner_walkOp_eq_sum (f g : V → ℝ) :
    G.wInner f (G.walkOp g) = ∑ u : V, ∑ v : V, G.w₁ u v * f u * g v :=
  Finset.sum_congr rfl fun u _ ↦ by
    rw [walkOp_def, show G.w₀ u * f u * ((G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * g v) =
      (G.w₀ u * (G.w₀ u)⁻¹) * f u * ∑ v : V, G.w₁ u v * g v by ring,
      mul_inv_cancel₀ (G.w₀_ne_zero u), one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Self-adjointness of `G.walkOp` with respect to `G.wInner`. -/
theorem wInner_walkOp (f g : V → ℝ) :
    G.wInner f (G.walkOp g) = G.wInner (G.walkOp f) g := by
  rw [G.wInner_walkOp_eq_sum, G.wInner_comm, G.wInner_walkOp_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [G.w₁_symm u v]; ring

private lemma sum_w₁_mul_sq_right (f : V → ℝ) :
    ∑ u : V, ∑ v : V, G.w₁ u v * f v ^ 2 = G.wNormSq f := by
  rw [Finset.sum_comm, wNormSq_def, wInner_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [show (∑ u : V, G.w₁ u v * f v ^ 2) = ∑ u : V, G.w₁ v u * f v ^ 2 from
      Finset.sum_congr rfl fun u _ ↦ by rw [G.w₁_symm], ← Finset.sum_mul, ← w₀_def]; ring

/-- Dirichlet energy identity
`wNormSq f - wInner f (walkOp f) = (1/2) * ∑ u, ∑ v, w₁ u v * (f u - f v)²`. -/
theorem wNormSq_sub_wInner_walkOp (f : V → ℝ) :
    G.wNormSq f - G.wInner f (G.walkOp f) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w₁ u v * (f u - f v) ^ 2 := by
  have h1 : ∑ u : V, ∑ v : V, G.w₁ u v * f u ^ 2 = G.wNormSq f :=
    Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, ← w₀_def]; ring
  have hexp : ∑ u : V, ∑ v : V, G.w₁ u v * (f u - f v) ^ 2 =
      (∑ u : V, ∑ v : V, G.w₁ u v * f u ^ 2) + (∑ u : V, ∑ v : V, G.w₁ u v * f v ^ 2) -
        2 * ∑ u : V, ∑ v : V, G.w₁ u v * f u * f v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hexp, h1, G.sum_w₁_mul_sq_right f, ← G.wInner_walkOp_eq_sum]; ring

/-- Universal Rayleigh upper bound `⟨f, walkOp f⟩ ≤ ‖f‖²`. -/
theorem wInner_walkOp_le_wNormSq (f : V → ℝ) : G.wInner f (G.walkOp f) ≤ G.wNormSq f := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w₁ u v * (f u - f v) ^ 2 :=
    mul_nonneg (by norm_num) <| Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.w₁_nonneg u v) (sq_nonneg _)
  linarith [G.wNormSq_sub_wInner_walkOp f]

/-- Contraction of `G.walkOp` in the weighted `L²(w₀)`-norm (`‖walkOp f‖² ≤ ‖f‖²`). -/
theorem wNormSq_walkOp_le (f : V → ℝ) : G.wNormSq (G.walkOp f) ≤ G.wNormSq f := by
  rw [wNormSq_def, wInner_def, ← G.sum_w₁_mul_sq_right f]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun v ↦ Real.sqrt (G.w₁ u v)) (fun v ↦ Real.sqrt (G.w₁ u v) * f v)
  have ha : ∑ v : V, Real.sqrt (G.w₁ u v) * (Real.sqrt (G.w₁ u v) * f v) =
      ∑ v : V, G.w₁ u v * f v :=
    Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (G.w₁_nonneg u v)]
  have hb : ∑ v : V, Real.sqrt (G.w₁ u v) ^ 2 = G.w₀ u :=
    Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (G.w₁_nonneg u v)
  have hc : ∑ v : V, (Real.sqrt (G.w₁ u v) * f v) ^ 2 = ∑ v : V, G.w₁ u v * f v ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (G.w₁_nonneg u v)]
  rw [ha, hb, hc] at hcs
  have hw := G.w₀_pos u
  rw [walkOp_def, show G.w₀ u * ((G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * f v) *
    ((G.w₀ u)⁻¹ * ∑ v : V, G.w₁ u v * f v) = (G.w₀ u)⁻¹ * (∑ v : V, G.w₁ u v * f v) ^ 2 by
      field_simp [hw.ne']]
  exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hw.le)).trans_eq
    (inv_mul_cancel_left₀ hw.ne' _)

end Basic

/-! ### 2. Spectral Bounds, Normalized Walk Matrix, Connectedness, and Weighted Cheeger -/

section SpectralAndCheeger

variable {V : Type*} [Fintype V] (G : WeightedGraph V)

/-- A weighted graph `G` has spectral bound `λ` if `⟨f, walkOp f⟩ ≤ λ * ‖f‖²` for every
mean-zero function `f : V → ℝ` (`G.wInner f 1 = 0`). -/
def HasSpectralBound (lam : ℝ) : Prop :=
  ∀ f : V → ℝ, G.wInner f 1 = 0 → G.wInner f (G.walkOp f) ≤ lam * G.wNormSq f

/-- Definitional expansion of `WeightedGraph.HasSpectralBound`. -/
theorem hasSpectralBound_def (lam : ℝ) :
    G.HasSpectralBound lam =
      (∀ f : V → ℝ, G.wInner f 1 = 0 → G.wInner f (G.walkOp f) ≤ lam * G.wNormSq f) := rfl

@[simp, grind =]
theorem hasSpectralBound_iff (lam : ℝ) :
    G.HasSpectralBound lam ↔
      ∀ f : V → ℝ, G.wInner f 1 = 0 → G.wInner f (G.walkOp f) ≤ lam * G.wNormSq f := Iff.rfl

/-- Every weighted graph has spectral bound `1`. -/
theorem hasSpectralBound_one : G.HasSpectralBound 1 := fun f _ ↦ by
  simpa using G.wInner_walkOp_le_wNormSq f

/-- Monotonicity of `WeightedGraph.HasSpectralBound` in the spectral parameter. -/
theorem HasSpectralBound.mono {lam₁ lam₂ : ℝ} (h : G.HasSpectralBound lam₁) (hle : lam₁ ≤ lam₂) :
    G.HasSpectralBound lam₂ := fun f hf ↦
  (h f hf).trans (mul_le_mul_of_nonneg_right hle (G.wNormSq_nonneg f))

/-- Symmetric normalized walk matrix `normWalkMatrix G u v := w₁ u v / √(w₀ u * w₀ v)`. -/
noncomputable def normWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun u v ↦ G.w₁ u v / Real.sqrt (G.w₀ u * G.w₀ v)

/-- Definitional expansion of `WeightedGraph.normWalkMatrix`. -/
theorem normWalkMatrix_def :
    G.normWalkMatrix = Matrix.of fun u v ↦ G.w₁ u v / Real.sqrt (G.w₀ u * G.w₀ v) := rfl

@[simp, grind =]
theorem normWalkMatrix_apply (u v : V) :
    G.normWalkMatrix u v = G.w₁ u v / Real.sqrt (G.w₀ u * G.w₀ v) := rfl

@[grind =]
theorem normWalkMatrix_apply_self (u : V) : G.normWalkMatrix u u = 0 := by simp

/-- Symmetry of `G.normWalkMatrix`. -/
theorem isSymm_normWalkMatrix : G.normWalkMatrix.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, normWalkMatrix_apply]
  rw [G.w₁_symm v u, mul_comm (G.w₀ v) (G.w₀ u)]

/-- `G.normWalkMatrix` is Hermitian over `ℝ`. -/
theorem isHermitian_normWalkMatrix : G.normWalkMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_normWalkMatrix]

/-- Unitary scaling `f ↦ (u ↦ √(w₀ u) * f u)` from `(V → ℝ, wInner)` to `EuclideanSpace ℝ V`. -/
noncomputable def toEuclidean (f : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun u ↦ Real.sqrt (G.w₀ u) * f u

/-- Inverse unitary scaling `y ↦ (u ↦ (√(w₀ u))⁻¹ * y u)` from `EuclideanSpace ℝ V` to `V → ℝ`. -/
noncomputable def ofEuclidean (y : EuclideanSpace ℝ V) : V → ℝ :=
  fun u ↦ (Real.sqrt (G.w₀ u))⁻¹ * y.ofLp u

@[simp, grind =]
theorem ofEuclidean_toEuclidean (f : V → ℝ) : G.ofEuclidean (G.toEuclidean f) = f := by
  ext u; simp [ofEuclidean, toEuclidean, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (G.w₀_pos u)).ne']

@[simp, grind =]
theorem toEuclidean_ofEuclidean (y : EuclideanSpace ℝ V) : G.toEuclidean (G.ofEuclidean y) = y := by
  ext u; simp [ofEuclidean, toEuclidean, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (G.w₀_pos u)).ne']

/-- `G.toEuclidean` intertwines `G.wInner` with the Euclidean inner product. -/
theorem inner_toEuclidean (f g : V → ℝ) :
    inner ℝ (G.toEuclidean f) (G.toEuclidean g) = G.wInner f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, wInner_def]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [toEuclidean, WithLp.ofLp_toLp]
    rw [show (Real.sqrt (G.w₀ u) * g u) * (Real.sqrt (G.w₀ u) * f u) =
      (Real.sqrt (G.w₀ u) * Real.sqrt (G.w₀ u)) * f u * g u by ring,
      Real.mul_self_sqrt (G.w₀_nonneg u)]

/-- `G.ofEuclidean` intertwines the Euclidean inner product with `G.wInner`. -/
theorem wInner_ofEuclidean (x y : EuclideanSpace ℝ V) :
    G.wInner (G.ofEuclidean x) (G.ofEuclidean y) = inner ℝ x y := by
  rw [← G.inner_toEuclidean, G.toEuclidean_ofEuclidean, G.toEuclidean_ofEuclidean]

/-- `G.normWalkMatrix` is conjugate to `G.walkOp` via `G.toEuclidean`. -/
theorem normWalkMatrix_mulVec_toEuclidean (f : V → ℝ) :
    G.normWalkMatrix *ᵥ (G.toEuclidean f).ofLp = (G.toEuclidean (G.walkOp f)).ofLp := by
  ext u
  simp only [Matrix.mulVec, dotProduct, normWalkMatrix_apply, toEuclidean, WithLp.ofLp_toLp,
    walkOp_apply]
  have hwu := G.w₀_pos u
  have hsq_u : Real.sqrt (G.w₀ u) * (G.w₀ u)⁻¹ = (Real.sqrt (G.w₀ u))⁻¹ := by
    nth_rw 2 [(Real.mul_self_sqrt hwu.le).symm]
    rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hwu).ne']
  rw [← mul_assoc, hsq_u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hwv := G.w₀_pos v
  rw [Real.sqrt_mul hwu.le, div_eq_mul_inv, mul_inv,
    show G.w₁ u v * ((Real.sqrt (G.w₀ u))⁻¹ * (Real.sqrt (G.w₀ v))⁻¹) * (Real.sqrt (G.w₀ v) * f v) =
      (Real.sqrt (G.w₀ u))⁻¹ * (G.w₁ u v * ((Real.sqrt (G.w₀ v))⁻¹ * Real.sqrt (G.w₀ v)) * f v)
      by ring, inv_mul_cancel₀ (Real.sqrt_pos.mpr hwv).ne', mul_one]

/-- The vector `G.toEuclidean 1` is a unit eigenvector of `G.normWalkMatrix` with eigenvalue `1`. -/
theorem normWalkMatrix_mulVec_toEuclidean_one :
    G.normWalkMatrix *ᵥ (G.toEuclidean 1).ofLp = (G.toEuclidean 1).ofLp := by
  simpa using G.normWalkMatrix_mulVec_toEuclidean 1

/-- Existence of a nonzero mean-zero eigenvector achieving the maximum Rayleigh quotient on
`{f | G.wInner f 1 = 0}`, via spectral diagonalization on the orthogonal complement of
`G.toEuclidean 1`. -/
theorem exists_max_rayleigh_eigenvector :
    ∃ (μ : ℝ) (f : V → ℝ), f ≠ 0 ∧ G.wInner f 1 = 0 ∧
      G.walkOp f = μ • f ∧ G.HasSpectralBound μ := by
  classical
  have hnt : Nontrivial V := G.nontrivial
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := G.toEuclidean 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have h1 : inner ℝ ones ones = 1 := by rw [G.inner_toEuclidean, G.wInner_one_one]
    rw [h0, inner_zero_left] at h1; norm_num at h1
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin G.normWalkMatrix
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normWalkMatrix
  have hT_ones : T ones = ones := PiLp.ext fun u ↦ by
    simpa [T, Matrix.toLpLin_apply, ones] using congrFun G.normWalkMatrix_mulVec_toEuclidean_one u
  have hW_inv : ∀ v ∈ W, T v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hT_symm v ones, hT_ones, hv]
  let TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := hT_symm.restrict_invariant hW_inv
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hTW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hTW_symm.eigenvalues hm
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let y₀ : EuclideanSpace ℝ V := (bW i₀ : EuclideanSpace ℝ V)
  let f₀ : V → ℝ := G.ofEuclidean y₀
  refine ⟨lamW i₀, f₀, fun hf0 ↦ ?_, ?_, ?_, fun g hg ↦ ?_⟩
  · have hy0 : y₀ = 0 := by
      rw [← G.toEuclidean_ofEuclidean y₀, show G.ofEuclidean y₀ = f₀ from rfl, hf0]
      ext u; simp [toEuclidean]
    have hnorm' : ‖y₀‖ = 1 := bW.orthonormal.1 i₀
    rw [hy0, norm_zero] at hnorm'; norm_num at hnorm'
  · have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i₀).property
    rw [← G.wInner_ofEuclidean] at horth; simpa [f₀, ones] using horth
  · have heigE : G.normWalkMatrix *ᵥ y₀.ofLp = lamW i₀ • y₀.ofLp :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hm i₀))
    have hconj := G.normWalkMatrix_mulVec_toEuclidean f₀
    rw [G.toEuclidean_ofEuclidean] at hconj
    have heq_lp : G.toEuclidean (G.walkOp f₀) = WithLp.toLp 2 (lamW i₀ • y₀.ofLp) :=
      PiLp.ext fun u ↦ (congrFun hconj u).symm.trans (congrFun heigE u)
    have hwalk : G.walkOp f₀ = G.ofEuclidean (WithLp.toLp 2 (lamW i₀ • y₀.ofLp)) := by
      rw [← heq_lp, G.ofEuclidean_toEuclidean]
    ext u; rw [hwalk]; simp only [ofEuclidean, Pi.smul_apply, smul_eq_mul, f₀]; ring
  · let y : EuclideanSpace ℝ V := G.toEuclidean g
    have hyW : y ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simpa [y, ones, G.inner_toEuclidean] using hg
    let w : W := ⟨y, hyW⟩
    have hnorm_w : ∑ i : Fin (n - 1), (bW.repr w i) ^ 2 = G.wNormSq g := by
      calc ∑ i : Fin (n - 1), (bW.repr w i) ^ 2
          = ‖bW.repr w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        _ = ‖w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
        _ = G.wNormSq g := G.inner_toEuclidean g g
    have hrepr_TW : ∀ i : Fin (n - 1), bW.repr (TW w) i = lamW i * bW.repr w i := fun i ↦ by
      have heig_i : TW (bW i) = lamW i • bW i := hTW_symm.apply_eigenvectorBasis hm i
      rw [bW.repr_apply_apply, bW.repr_apply_apply, ← hTW_symm (bW i) w, heig_i]
      simp [inner_smul_left]
    have hquad_w : inner ℝ w (TW w) = ∑ i : Fin (n - 1), lamW i * (bW.repr w i) ^ 2 := by
      rw [← bW.repr.inner_map_map w (TW w), EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr_TW i]; ring
    have hquad_eq : G.wInner g (G.walkOp g) = inner ℝ w (TW w) := by
      rw [← G.inner_toEuclidean]
      change inner ℝ y (G.toEuclidean (G.walkOp g)) = inner ℝ y (T y)
      exact congrArg (inner ℝ y) (PiLp.ext fun u ↦
        (congrFun (G.normWalkMatrix_mulVec_toEuclidean g) u).symm)
    rw [hquad_eq, hquad_w, ← hnorm_w, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hTW_symm.eigenvalues_antitone hm (Nat.zero_le i.val))
        (sq_nonneg _)

/-- Underlying combinatorial support `SimpleGraph V` of `G`, with `u` and `v` adjacent iff
`0 < G.w₁ u v`. -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := 0 < G.w₁ u v
  symm := ⟨fun u v h ↦ by rwa [G.w₁_symm v u]⟩
  loopless := ⟨fun u h ↦ by rw [G.w₁_diag u] at h; exact lt_irrefl 0 h⟩

@[simp, grind =]
theorem toSimpleGraph_adj (u v : V) : G.toSimpleGraph.Adj u v ↔ 0 < G.w₁ u v := Iff.rfl

/-- A `WeightedGraph` is connected if its positive-weight support graph `G.toSimpleGraph` is
connected. -/
def IsConnected : Prop := G.toSimpleGraph.Connected

/-- Definitional expansion of `WeightedGraph.IsConnected`. -/
theorem isConnected_def : G.IsConnected = G.toSimpleGraph.Connected := rfl

@[simp, grind =]
theorem isConnected_iff : G.IsConnected ↔ G.toSimpleGraph.Connected := Iff.rfl

/-- On a connected weighted graph, any function `f` satisfying `wInner f (walkOp f) = wNormSq f` is
constant. -/
theorem eq_const_of_wInner_walkOp_eq_wNormSq (hconn : G.IsConnected) {f : V → ℝ}
    (heq : G.wInner f (G.walkOp f) = G.wNormSq f) (u v : V) : f u = f v := by
  have hzero : ∑ x : V, ∑ y : V, G.w₁ x y * (f x - f y) ^ 2 = 0 := by
    linarith [G.wNormSq_sub_wInner_walkOp f, heq]
  have hedge : ∀ x y : V, G.toSimpleGraph.Adj x y → f x = f y := fun x y hxy ↦ by
    have hsum1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.w₁_nonneg a b) (sq_nonneg _)).mp
        hzero x (Finset.mem_univ x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (G.w₁_nonneg x b) (sq_nonneg _)).mp hsum1 y (Finset.mem_univ y)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hterm).resolve_left ((G.toSimpleGraph_adj x y).mp hxy).ne'))
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hedge _ _ hadj).trans ih

/-- On a connected weighted graph, every nonzero mean-zero function `f : V → ℝ` satisfies the
strict Rayleigh inequality `G.wInner f (G.walkOp f) < G.wNormSq f`. -/
theorem IsConnected.wInner_walkOp_lt_wNormSq {G : WeightedGraph V} (hconn : G.IsConnected)
    {f : V → ℝ} (hf : f ≠ 0) (horth : G.wInner f 1 = 0) :
    G.wInner f (G.walkOp f) < G.wNormSq f := by
  refine lt_of_le_of_ne (G.wInner_walkOp_le_wNormSq f) fun heq ↦ hf ?_
  obtain ⟨u₀⟩ := G.nonempty
  have hconst : ∀ v : V, f v = f u₀ :=
    fun v ↦ G.eq_const_of_wInner_walkOp_eq_wNormSq hconn heq v u₀
  have hsum : G.wInner f 1 = f u₀ := by
    rw [wInner_def, show (∑ u : V, G.w₀ u * f u * (1 : V → ℝ) u) = (∑ u : V, G.w₀ u) * f u₀ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hconst u, Pi.one_apply, mul_one],
      G.sum_w₀, one_mul]
  ext v; exact (hconst v).trans (hsum.symm.trans horth)

/-- Every connected weighted graph admits a spectral bound `μ < 1` achieved by a nonzero mean-zero
eigenvector of `G.walkOp`. -/
theorem IsConnected.exists_lt_one_hasSpectralBound {G : WeightedGraph V} (hconn : G.IsConnected) :
    ∃ (μ : ℝ) (f : V → ℝ), μ < 1 ∧ f ≠ 0 ∧ G.wInner f 1 = 0 ∧
      G.walkOp f = μ • f ∧ G.HasSpectralBound μ := by
  obtain ⟨μ, f, hf, horth, heig, hspec⟩ := G.exists_max_rayleigh_eigenvector
  have hlt := hconn.wInner_walkOp_lt_wNormSq hf horth
  rw [heig, G.wInner_smul_right, G.wNormSq_def] at hlt
  have hpos : 0 < G.wInner f f := G.wNormSq_pos_of_ne_zero hf
  refine ⟨μ, f, ?_, hf, horth, heig, hspec⟩
  by_contra hge
  have hle : G.wInner f f ≤ μ * G.wInner f f := by
    simpa using mul_le_mul_of_nonneg_right (not_lt.mp hge) hpos.le
  linarith

/-- Vertex-set probability measure `w₀(A) := ∑ u ∈ A, G.w₀ u`. -/
noncomputable def setWeight (A : Finset V) : ℝ := ∑ u ∈ A, G.w₀ u

/-- Definitional expansion of `WeightedGraph.setWeight`. -/
theorem setWeight_def (A : Finset V) : G.setWeight A = ∑ u ∈ A, G.w₀ u := rfl

@[simp, grind =] theorem setWeight_empty : G.setWeight ∅ = 0 := by simp [setWeight_def]

@[simp, grind =] theorem setWeight_univ : G.setWeight Finset.univ = 1 := G.sum_w₀

/-- Nonnegativity of `G.setWeight A`. -/
theorem setWeight_nonneg (A : Finset V) : 0 ≤ G.setWeight A :=
  Finset.sum_nonneg fun u _ ↦ G.w₀_nonneg u

/-- Strict positivity of `G.setWeight A` on nonempty subsets. -/
theorem setWeight_pos_of_nonempty {A : Finset V} (hA : A.Nonempty) : 0 < G.setWeight A :=
  Finset.sum_pos (fun u _ ↦ G.w₀_pos u) hA

/-- Complement identity `w₀(Aᶜ) = 1 - w₀(A)`. -/
theorem setWeight_compl [DecidableEq V] (A : Finset V) :
    G.setWeight Aᶜ = 1 - G.setWeight A := by
  linarith [Finset.sum_add_sum_compl A G.w₀, G.sum_w₀, setWeight_def G A, setWeight_def G Aᶜ]

/-- Oriented edge boundary weight `w₁(E(A, B)) := ∑ u ∈ A, ∑ v ∈ B, G.w₁ u v`. -/
noncomputable def cutWeight (A B : Finset V) : ℝ := ∑ u ∈ A, ∑ v ∈ B, G.w₁ u v

/-- Definitional expansion of `WeightedGraph.cutWeight`. -/
theorem cutWeight_def (A B : Finset V) : G.cutWeight A B = ∑ u ∈ A, ∑ v ∈ B, G.w₁ u v := rfl

/-- Nonnegativity of `G.cutWeight A B`. -/
theorem cutWeight_nonneg (A B : Finset V) : 0 ≤ G.cutWeight A B :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.w₁_nonneg u v

/-- Symmetry `w₁(E(A, B)) = w₁(E(B, A))` of the oriented cut weight. -/
theorem cutWeight_comm (A B : Finset V) : G.cutWeight A B = G.cutWeight B A := by
  rw [cutWeight_def, cutWeight_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ G.w₁_symm v u

/-- Weighted 0-cocycle Cheeger constant `h₀(G, 𝔽₂) : ℝ≥0∞`: the infimum over nontrivial cuts
`∅ ⊂ A ⊂ V` of `2 * w₁(E(A, Aᶜ)) / min(w₀(A), 1 - w₀(A))`. -/
noncomputable def weightedCheeger [DecidableEq V] : ℝ≥0∞ :=
  ⨅ (A : Finset V) (_ : A.Nonempty) (_ : A ≠ Finset.univ),
    ENNReal.ofReal ((2 * G.cutWeight A Aᶜ) / min (G.setWeight A) (1 - G.setWeight A))

/-- Definitional expansion of `WeightedGraph.weightedCheeger`. -/
theorem weightedCheeger_def [DecidableEq V] :
    G.weightedCheeger =
      ⨅ (A : Finset V) (_ : A.Nonempty) (_ : A ≠ Finset.univ),
        ENNReal.ofReal ((2 * G.cutWeight A Aᶜ) / min (G.setWeight A) (1 - G.setWeight A)) := rfl

/-- Exact two-sided cut lower bound: if `G.HasSpectralBound lam`, then for every `A : Finset V`,
`(1 - lam) * w₀(A) * (1 - w₀(A)) ≤ w₁(E(A, Aᶜ))`. -/
theorem cutWeight_ge_of_hasSpectralBound [DecidableEq V] {lam : ℝ}
    (hspec : G.HasSpectralBound lam) (A : Finset V) :
    (1 - lam) * G.setWeight A * (1 - G.setWeight A) ≤ G.cutWeight A Aᶜ := by
  let β : ℝ := G.setWeight A
  let f : V → ℝ := fun v ↦ if v ∈ A then 1 - β else -β
  have hsplit : ∀ g : V → ℝ, ∑ v : V, g v = (∑ v ∈ A, g v) + ∑ v ∈ Aᶜ, g v :=
    fun g ↦ (Finset.sum_add_sum_compl A g).symm
  have horth : G.wInner f 1 = 0 := by
    rw [wInner_def, hsplit]
    have hA : ∑ v ∈ A, G.w₀ v * f v * (1 : V → ℝ) v = β * (1 - β) := by
      rw [show (∑ v ∈ A, G.w₀ v * f v * (1 : V → ℝ) v) = ∑ v ∈ A, G.w₀ v * (1 - β) from
        Finset.sum_congr rfl fun v hv ↦ by simp [f, hv], ← Finset.sum_mul, ← setWeight_def]
    have hAc : ∑ v ∈ Aᶜ, G.w₀ v * f v * (1 : V → ℝ) v = (1 - β) * (-β) := by
      rw [show (∑ v ∈ Aᶜ, G.w₀ v * f v * (1 : V → ℝ) v) = ∑ v ∈ Aᶜ, G.w₀ v * (-β) from
        Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv],
        ← Finset.sum_mul, ← setWeight_def, G.setWeight_compl]
    rw [hA, hAc]; ring
  have hnorm : G.wNormSq f = β * (1 - β) := by
    rw [wNormSq_def, wInner_def, hsplit]
    have hA : ∑ v ∈ A, G.w₀ v * f v * f v = β * (1 - β) ^ 2 := by
      rw [show (∑ v ∈ A, G.w₀ v * f v * f v) = ∑ v ∈ A, G.w₀ v * (1 - β) ^ 2 from
        Finset.sum_congr rfl fun v hv ↦ by simp [f, hv, sq, mul_assoc],
        ← Finset.sum_mul, ← setWeight_def]
    have hAc : ∑ v ∈ Aᶜ, G.w₀ v * f v * f v = (1 - β) * β ^ 2 := by
      rw [show (∑ v ∈ Aᶜ, G.w₀ v * f v * f v) = ∑ v ∈ Aᶜ, G.w₀ v * β ^ 2 from
        Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv, sq]; ring,
        ← Finset.sum_mul, ← setWeight_def, G.setWeight_compl]
    rw [hA, hAc]; ring
  have hdir : G.wNormSq f - G.wInner f (G.walkOp f) = G.cutWeight A Aᶜ := by
    rw [G.wNormSq_sub_wInner_walkOp]
    have hinner : ∀ u : V, ∑ v : V, G.w₁ u v * (f u - f v) ^ 2 =
        if u ∈ A then ∑ v ∈ Aᶜ, G.w₁ u v else ∑ v ∈ A, G.w₁ u v := fun u ↦ by
      rw [hsplit]
      by_cases hu : u ∈ A
      · have h1 : ∑ v ∈ A, G.w₁ u v * (f u - f v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [f, hu, hv]
        have h2 : ∑ v ∈ Aᶜ, G.w₁ u v * (f u - f v) ^ 2 = ∑ v ∈ Aᶜ, G.w₁ u v :=
          Finset.sum_congr rfl fun v hv ↦ by
            simp only [f, hu, Finset.mem_compl.mp hv, ↓reduceIte]; ring
        simp [hu, h1, h2]
      · have h1 : ∑ v ∈ A, G.w₁ u v * (f u - f v) ^ 2 = ∑ v ∈ A, G.w₁ u v :=
          Finset.sum_congr rfl fun v hv ↦ by simp only [f, hu, hv, ↓reduceIte]; ring
        have h2 : ∑ v ∈ Aᶜ, G.w₁ u v * (f u - f v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [f, hu, Finset.mem_compl.mp hv]
        simp [hu, h1, h2]
    have houter : ∑ u : V, ∑ v : V, G.w₁ u v * (f u - f v) ^ 2 =
        G.cutWeight A Aᶜ + G.cutWeight Aᶜ A := by
      rw [hsplit]
      congr 1
      · exact Finset.sum_congr rfl fun u hu ↦ by rw [hinner u]; simp [hu]
      · exact Finset.sum_congr rfl fun u hu ↦ by rw [hinner u]; simp [Finset.mem_compl.mp hu]
    rw [houter, G.cutWeight_comm Aᶜ A]; ring
  have hray := hspec f horth
  linarith [show (1 - lam) * G.setWeight A * (1 - G.setWeight A) =
    G.wNormSq f - lam * G.wNormSq f by rw [hnorm]; ring]

/-- One-sided cut lower bound: if `G.HasSpectralBound lam` with `lam ≤ 1` and `w₀(A) ≤ 1 / 2`, then
`(1 - lam) * w₀(A) ≤ 2 * w₁(E(A, Aᶜ))`. -/
theorem two_mul_cutWeight_ge_of_hasSpectralBound [DecidableEq V] {lam : ℝ}
    (hspec : G.HasSpectralBound lam) (hlam : lam ≤ 1) {A : Finset V}
    (hA_half : G.setWeight A ≤ 1 / 2) :
    (1 - lam) * G.setWeight A ≤ 2 * G.cutWeight A Aᶜ := by
  have hcut := G.cutWeight_ge_of_hasSpectralBound hspec A
  have hmul : (1 - lam) * G.setWeight A * (1 / 2) ≤
      (1 - lam) * G.setWeight A * (1 - G.setWeight A) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (G.setWeight_nonneg A))
  linarith

/-- **Weighted Cheeger Lower Bound**: if `G.HasSpectralBound lam` with `lam ≤ 1`, then
`ENNReal.ofReal (1 - lam) ≤ G.weightedCheeger`. -/
theorem weightedCheeger_ge_of_hasSpectralBound [DecidableEq V] {lam : ℝ}
    (hspec : G.HasSpectralBound lam) (hlam : lam ≤ 1) :
    ENNReal.ofReal (1 - lam) ≤ G.weightedCheeger := by
  rw [weightedCheeger_def]
  refine le_iInf fun A ↦ le_iInf fun hAne ↦ le_iInf fun hAnuniv ↦ ENNReal.ofReal_le_ofReal ?_
  have hAc_ne : Aᶜ.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦
    hAnuniv (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ by
      by_contra hx; exact Finset.notMem_empty x (h0 ▸ Finset.mem_compl.mpr hx)⟩)
  have hA_pos := G.setWeight_pos_of_nonempty hAne
  have h1m_pos : 0 < 1 - G.setWeight A := by
    rw [← G.setWeight_compl]; exact G.setWeight_pos_of_nonempty hAc_ne
  rw [le_div_iff₀ (lt_min hA_pos h1m_pos)]
  by_cases hhalf : G.setWeight A ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact G.two_mul_cutWeight_ge_of_hasSpectralBound hspec hlam hhalf
  · have hhalf' : G.setWeight Aᶜ ≤ 1 / 2 := by rw [G.setWeight_compl]; linarith
    rw [show min (G.setWeight A) (1 - G.setWeight A) = G.setWeight Aᶜ by
      rw [G.setWeight_compl]; exact min_eq_right (by linarith), G.cutWeight_comm A Aᶜ]
    have h := G.two_mul_cutWeight_ge_of_hasSpectralBound hspec hlam hhalf'
    rwa [compl_compl] at h

/-- Spectral bound of any uniform off-diagonal complete weighted graph on `V`: if `G.w₁ u v = c`
for all `u ≠ v`, then `G.HasSpectralBound (-(Fintype.card V - 1 : ℝ)⁻¹)`. -/
theorem hasSpectralBound_of_uniform_offDiag {c : ℝ} (hc : ∀ u v : V, u ≠ v → G.w₁ u v = c) :
    G.HasSpectralBound (-(Fintype.card V - 1 : ℝ)⁻¹) := by
  classical
  have hnt : Nontrivial V := G.nontrivial
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hw₀ : ∀ u : V, G.w₀ u = (Fintype.card V - 1 : ℝ) * c := fun u ↦ by
    rw [w₀_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), G.w₁_diag u, zero_add]
    have hsum : ∑ v ∈ Finset.univ.erase u, G.w₁ u v = ∑ _v ∈ Finset.univ.erase u, c :=
      Finset.sum_congr rfl fun v hv ↦ hc u v (Finset.ne_of_mem_erase hv).symm
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨u₀⟩ := G.nonempty
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have h := G.w₀_pos u₀; rw [hw₀ u₀, hc0, mul_zero] at h; exact lt_irrefl 0 h
  intro f hf
  have hsum_f : ∑ v : V, f v = 0 := by
    have h0 : G.wInner f 1 = ((Fintype.card V - 1 : ℝ) * c) * ∑ v : V, f v := by
      rw [wInner_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hw₀ u, Pi.one_apply, mul_one]
    rw [hf] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hnm1_pos.ne' hc_ne)
  have hwalk : G.walkOp f = (-(Fintype.card V - 1 : ℝ)⁻¹) • f := by
    ext u
    rw [walkOp_apply, Pi.smul_apply, smul_eq_mul, hw₀ u,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u), G.w₁_diag u, zero_mul, zero_add]
    have hsum : ∑ v ∈ Finset.univ.erase u, G.w₁ u v * f v =
        c * ∑ v ∈ Finset.univ.erase u, f v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hc u v (Finset.ne_of_mem_erase hv).symm]
    have herase : ∑ v ∈ Finset.univ.erase u, f v = -f u := by
      linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u), hsum_f]
    rw [hsum, herase]; field_simp [hnm1_pos.ne', hc_ne]
  rw [hwalk, G.wInner_smul_right, ← wNormSq_def]

end SpectralAndCheeger

end WeightedGraph

/-! ### 3. Vertex Expansion, Edge-to-Vertex Expansion, and Expander Diameter Bound -/

namespace SimpleGraph

section ExpanderDiameter

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exterior vertex boundary `∂_V(A)` of a finite vertex set `A : Finset V` in `G`: the finset of
vertices outside `A` adjacent to at least one vertex in `A`. -/
noncomputable def vertexBoundaryFinset (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, G.Adj u v

/-- Definitional expansion of `SimpleGraph.vertexBoundaryFinset`. -/
theorem vertexBoundaryFinset_def [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) :
    G.vertexBoundaryFinset A = Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, G.Adj u v := by
  classical
  rw [vertexBoundaryFinset]; congr!

@[simp, grind =]
theorem mem_vertexBoundaryFinset_iff {A : Finset V} {v : V} :
    v ∈ G.vertexBoundaryFinset A ↔ v ∉ A ∧ ∃ u ∈ A, G.Adj u v := by
  classical
  simp [vertexBoundaryFinset]

/-- `A` and `G.vertexBoundaryFinset A` are disjoint. -/
theorem disjoint_vertexBoundaryFinset (A : Finset V) : Disjoint A (G.vertexBoundaryFinset A) :=
  Finset.disjoint_right.mpr fun _ hv ↦ (G.mem_vertexBoundaryFinset_iff.mp hv).1

/-- Edge-to-vertex expansion bound: if every vertex of `G` has degree at most `Δ`, then
`|E(A, Aᶜ)| ≤ Δ * |∂_V(A)|`. -/
theorem card_interedges_compl_le_mul_card_vertexBoundaryFinset [DecidableEq V] [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (A : Finset V) :
    (G.interedges A Aᶜ).card ≤ Δ * (G.vertexBoundaryFinset A).card := by
  let emb : V → V ↪ V × V := fun v ↦ ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hsub : G.interedges A Aᶜ ⊆
      (G.vertexBoundaryFinset A).biUnion fun v ↦ (G.neighborFinset v).map (emb v) := by
    intro p hp
    obtain ⟨hp1, hp2, hadj⟩ := G.mem_interedges_iff.mp hp
    refine Finset.mem_biUnion.mpr
      ⟨p.2, G.mem_vertexBoundaryFinset_iff.mpr ⟨Finset.mem_compl.mp hp2, p.1, hp1, hadj⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨p.1, (G.mem_neighborFinset p.2 p.1).mpr hadj.symm, Prod.ext rfl rfl⟩
  calc (G.interedges A Aᶜ).card
      ≤ ((G.vertexBoundaryFinset A).biUnion fun v ↦ (G.neighborFinset v).map (emb v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ G.vertexBoundaryFinset A, ((G.neighborFinset v).map (emb v)).card :=
        Finset.card_biUnion_le
    _ = ∑ v ∈ G.vertexBoundaryFinset A, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_map, G.card_neighborFinset_eq_degree]
    _ ≤ ∑ _v ∈ G.vertexBoundaryFinset A, Δ := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = Δ * (G.vertexBoundaryFinset A).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Edge expansion with maximum degree `≤ Δ` (`0 < Δ`) implies vertex boundary expansion with
constant `α = h / Δ`. -/
theorem vertexExpansion_of_edgeExpansion [DecidableEq V] [DecidableRel G.Adj] {h : ℝ} {Δ : ℕ}
    (hΔ : 0 < Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hedge : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      h * (A.card : ℝ) ≤ ((G.interedges A Aᶜ).card : ℝ))
    {A : Finset V} (hA_pos : 0 < A.card) (hA_half : 2 * A.card ≤ Fintype.card V) :
    (h / (Δ : ℝ)) * (A.card : ℝ) ≤ ((G.vertexBoundaryFinset A).card : ℝ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hΔ)]
  have h1 := hedge A hA_pos hA_half
  have h2 : ((G.interedges A Aᶜ).card : ℝ) ≤ (Δ : ℝ) * ((G.vertexBoundaryFinset A).card : ℝ) := by
    exact_mod_cast G.card_interedges_compl_le_mul_card_vertexBoundaryFinset hdeg A
  linarith

/-- Closed BFS ball `{w : V | G.edist v w ≤ r}` as a `Finset V`. -/
noncomputable def bfsBallFinset (v : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ G.edist v w ≤ r

/-- Definitional expansion of `SimpleGraph.bfsBallFinset`. -/
theorem bfsBallFinset_def (v : V) (r : ℕ) [DecidablePred fun w ↦ G.edist v w ≤ r] :
    G.bfsBallFinset v r = Finset.univ.filter fun w ↦ G.edist v w ≤ r := by
  ext w; simp [bfsBallFinset]

@[simp, grind =]
theorem mem_bfsBallFinset_iff {v w : V} {r : ℕ} :
    w ∈ G.bfsBallFinset v r ↔ G.edist v w ≤ r := by
  classical
  simp [bfsBallFinset]

/-- The center `v` belongs to `G.bfsBallFinset v r` for every `r`. -/
theorem self_mem_bfsBallFinset (v : V) (r : ℕ) : v ∈ G.bfsBallFinset v r :=
  G.mem_bfsBallFinset_iff.mpr (by simp)

private lemma bfsBallFinset_union_boundary_subset_succ [DecidableEq V] (v : V) (r : ℕ) :
    G.bfsBallFinset v r ∪ G.vertexBoundaryFinset (G.bfsBallFinset v r) ⊆
      G.bfsBallFinset v (r + 1) := by
  intro w hw; rw [G.mem_bfsBallFinset_iff]
  rcases Finset.mem_union.mp hw with hball | hbdry
  · exact (G.mem_bfsBallFinset_iff.mp hball).trans (Nat.cast_le.mpr (Nat.le_succ r))
  · obtain ⟨_, u, hu, hadj⟩ := G.mem_vertexBoundaryFinset_iff.mp hbdry
    calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add (G.mem_bfsBallFinset_iff.mp hu)
          (by rw [G.edist_eq_one_iff_adj.mpr hadj])
      _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Strong BFS ball growth under vertex expansion: every closed ball `B(v, r)` satisfies either
`Fintype.card V < 2 * |B(v, r)|` or `(1 + α)^r ≤ |B(v, r)|`. -/
theorem bfsBallFinset_card_gt_half_or_pow_le {α : ℝ} (hα : 0 ≤ α)
    (hexp : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      α * (A.card : ℝ) ≤ ((G.vertexBoundaryFinset A).card : ℝ))
    (v : V) (r : ℕ) :
    Fintype.card V < 2 * (G.bfsBallFinset v r).card ∨
      (1 + α) ^ r ≤ ((G.bfsBallFinset v r).card : ℝ) := by
  classical
  induction r with
  | zero =>
    right; rw [pow_zero]
    exact_mod_cast Finset.card_pos.mpr ⟨v, G.self_mem_bfsBallFinset v 0⟩
  | succ r ih =>
    let B := G.bfsBallFinset v r
    have hB_sub : B ⊆ G.bfsBallFinset v (r + 1) := fun w hw ↦
      G.bfsBallFinset_union_boundary_subset_succ v r (Finset.mem_union_left _ hw)
    rcases ih with hgt | hpow
    · exact Or.inl (hgt.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hB_sub)))
    · by_cases hhalf : 2 * B.card ≤ Fintype.card V
      · right
        have hbdry := hexp B (Finset.card_pos.mpr ⟨v, G.self_mem_bfsBallFinset v r⟩) hhalf
        have hunion : B.card + (G.vertexBoundaryFinset B).card ≤
            (G.bfsBallFinset v (r + 1)).card := by
          rw [← Finset.card_union_of_disjoint (G.disjoint_vertexBoundaryFinset B)]
          exact Finset.card_le_card (G.bfsBallFinset_union_boundary_subset_succ v r)
        have hstep : (B.card : ℝ) + ((G.vertexBoundaryFinset B).card : ℝ) ≤
            ((G.bfsBallFinset v (r + 1)).card : ℝ) := by exact_mod_cast hunion
        calc (1 + α) ^ (r + 1)
            = (1 + α) * (1 + α) ^ r := by rw [pow_succ, mul_comm]
          _ ≤ (1 + α) * (B.card : ℝ) := mul_le_mul_of_nonneg_left hpow (by linarith)
          _ ≤ ((G.bfsBallFinset v (r + 1)).card : ℝ) := by linarith
      · exact Or.inl
          ((not_le.mp hhalf).trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hB_sub)))

/-- BFS ball growth bound `min (|V| / 2) ((1 + α)^r) ≤ |B(v, r)|` under vertex expansion. -/
theorem bfsBallFinset_growth_of_vertexExpansion {α : ℝ} (hα : 0 ≤ α)
    (hexp : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      α * (A.card : ℝ) ≤ ((G.vertexBoundaryFinset A).card : ℝ))
    (v : V) (r : ℕ) :
    min ((Fintype.card V : ℝ) / 2) ((1 + α) ^ r) ≤ ((G.bfsBallFinset v r).card : ℝ) := by
  rcases G.bfsBallFinset_card_gt_half_or_pow_le hα hexp v r with hgt | hpow
  · have hgt' : (Fintype.card V : ℝ) < 2 * ((G.bfsBallFinset v r).card : ℝ) := by exact_mod_cast hgt
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans hpow

/-- **Expander Diameter Bound**: for any finite connected `SimpleGraph V` with vertex boundary
expansion `α > 0` on subsets `0 < |A| ≤ |V| / 2`, every pair of vertices `u, v : V` satisfies
`(G.dist u v : ℝ) ≤ 2 * (Real.log (Fintype.card V) / Real.log (1 + α)) + 2`. -/
theorem dist_le_log_card_of_vertexExpansion (hconn : G.Connected) {α : ℝ} (hα : 0 < α)
    (hexp : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      α * (A.card : ℝ) ≤ ((G.vertexBoundaryFinset A).card : ℝ))
    (u v : V) :
    (G.dist u v : ℝ) ≤ 2 * (Real.log (Fintype.card V) / Real.log (1 + α)) + 2 := by
  classical
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  have hlog1α_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
  let L : ℝ := Real.log (Fintype.card V) / Real.log (1 + α)
  have hL_nn : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast hcard_pos)) hlog1α_pos.le
  let r : ℕ := Nat.floor L + 1
  have hr_gt_L : L < (r : ℝ) := by
    change L < ((Nat.floor L + 1 : ℕ) : ℝ); push_cast; exact Nat.lt_floor_add_one L
  have hr_le : (r : ℝ) ≤ L + 1 := by
    change ((Nat.floor L + 1 : ℕ) : ℝ) ≤ L + 1; push_cast; linarith [Nat.floor_le hL_nn]
  have hpow_gt : (Fintype.card V : ℝ) < (1 + α) ^ r := by
    have hexp_lt := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog1α_pos).mp hr_gt_L)
    rwa [Real.exp_log hn_pos, mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < 1 + α),
      Real.rpow_natCast] at hexp_lt
  have hhalf_ball : ∀ w : V, Fintype.card V < 2 * (G.bfsBallFinset w r).card := fun w ↦
    (G.bfsBallFinset_card_gt_half_or_pow_le hα.le hexp w r).resolve_right fun hpow ↦ by
      have hle : ((G.bfsBallFinset w r).card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast Finset.card_le_univ (G.bfsBallFinset w r)
      linarith
  have hinter : (G.bfsBallFinset u r ∩ G.bfsBallFinset v r).Nonempty := by
    by_contra hempty
    have hdisj :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hunion := Finset.card_le_univ (G.bfsBallFinset u r ∪ G.bfsBallFinset v r)
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    have := hhalf_ball u; have := hhalf_ball v; omega
  obtain ⟨w, hw⟩ := hinter
  obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
  have hedist : G.edist u v ≤ ((2 * r : ℕ) : ℕ∞) := by
    calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ = G.edist u w + G.edist v w := by rw [G.edist_comm (u := w) (v := v)]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) :=
          add_le_add (G.mem_bfsBallFinset_iff.mp hwu) (G.mem_bfsBallFinset_iff.mp hwv)
      _ = ((2 * r : ℕ) : ℕ∞) := by rw [← Nat.cast_add, ← two_mul]
  rw [← (hconn u v).coe_dist_eq_edist] at hedist
  have hdist_real : (G.dist u v : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast Nat.cast_le.mp hedist
  linarith

/-- Edge-expansion specialization of the expander diameter bound: if `G` is connected with maximum
degree `≤ Δ` (`0 < Δ`) and edge expansion `h > 0`, then for all `u, v : V`,
`(G.dist u v : ℝ) ≤ 2 * (Real.log (Fintype.card V) / Real.log (1 + h / Δ)) + 2`. -/
theorem dist_le_log_card_of_edgeExpansion [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) {h : ℝ} {Δ : ℕ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hedge : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      h * (A.card : ℝ) ≤ ((G.interedges A Aᶜ).card : ℝ))
    (u v : V) :
    (G.dist u v : ℝ) ≤ 2 * (Real.log (Fintype.card V) / Real.log (1 + h / (Δ : ℝ))) + 2 :=
  G.dist_le_log_card_of_vertexExpansion hconn (div_pos hh (Nat.cast_pos.mpr hΔ))
    (fun _ hA1 hA2 ↦ G.vertexExpansion_of_edgeExpansion hΔ hdeg hedge hA1 hA2) u v

end ExpanderDiameter

end SimpleGraph

/-! ### 4. Pure Weighted 2-Dimensional Simplicial Complexes and Oppenheim's Trickling Down -/

/-- A pure finite 2-dimensional simplicial complex on `V` equipped with a symmetric probability
distribution `w₂` on ordered triangles `(u, v, w)` and strictly positive descending vertex weights
`w₀ u = ∑ v, ∑ w, w₂ u v w > 0`. -/
@[ext]
structure WeightedSimplicial2Complex (V : Type*) [Fintype V] where
  /-- Symmetric nonnegative triangle weights normalized so `∑ u, ∑ v, ∑ w, w₂ u v w = 1`. -/
  w₂ : V → V → V → ℝ
  /-- Triangle weights are nonnegative. -/
  w₂_nonneg : ∀ u v w : V, 0 ≤ w₂ u v w
  /-- Triangle weights vanish when the first two vertices coincide. -/
  w₂_diag₁₂ : ∀ u w : V, w₂ u u w = 0
  /-- Triangle weights vanish when the last two vertices coincide. -/
  w₂_diag₂₃ : ∀ u v : V, w₂ u v v = 0
  /-- Symmetry under swapping the first two vertices. -/
  w₂_swap₁₂ : ∀ u v w : V, w₂ u v w = w₂ v u w
  /-- Symmetry under swapping the last two vertices. -/
  w₂_swap₂₃ : ∀ u v w : V, w₂ u v w = w₂ u w v
  /-- Total triangle weight over ordered triples equals `1`. -/
  sum_w₂ : ∑ u : V, ∑ v : V, ∑ w : V, w₂ u v w = 1
  /-- Every vertex participates in a positive-weight triangle. -/
  w₀_pos' : ∀ u : V, 0 < ∑ v : V, ∑ w : V, w₂ u v w

namespace WeightedSimplicial2Complex

section TricklingDown

variable {V : Type*} [Fintype V] (X : WeightedSimplicial2Complex V)

attribute [simp, grind =] WeightedSimplicial2Complex.w₂_diag₁₂ WeightedSimplicial2Complex.w₂_diag₂₃
attribute [simp] WeightedSimplicial2Complex.sum_w₂

@[simp, grind =]
theorem w₂_diag₁₃ (u v : V) : X.w₂ u v u = 0 := by rw [X.w₂_swap₂₃, X.w₂_diag₁₂]

/-- Symmetry of `X.w₂` under swapping the first and third vertices. -/
theorem w₂_swap₁₃ (u v w : V) : X.w₂ u v w = X.w₂ w v u := by
  rw [X.w₂_swap₁₂ u v w, X.w₂_swap₂₃ v u w, X.w₂_swap₁₂ v w u]

/-- Descending edge weight `w₁ u v := ∑ w, X.w₂ u v w`. -/
noncomputable def w₁ (u v : V) : ℝ := ∑ w : V, X.w₂ u v w

/-- Definitional expansion of `WeightedSimplicial2Complex.w₁`. -/
theorem w₁_def (u v : V) : X.w₁ u v = ∑ w : V, X.w₂ u v w := rfl

/-- Descending vertex weight `w₀ u := ∑ v, X.w₁ u v`. -/
noncomputable def w₀ (u : V) : ℝ := ∑ v : V, X.w₁ u v

/-- Definitional expansion of `WeightedSimplicial2Complex.w₀`. -/
theorem w₀_def (u : V) : X.w₀ u = ∑ v : V, X.w₁ u v := rfl

/-- Induced weighted 1-skeleton `WeightedGraph V` of `X`. -/
noncomputable def skeleton1 : WeightedGraph V where
  w₁ := X.w₁
  w₁_diag u := Finset.sum_eq_zero fun w _ ↦ X.w₂_diag₁₂ u w
  w₁_symm u v := Finset.sum_congr rfl fun w _ ↦ X.w₂_swap₁₂ u v w
  w₁_nonneg u v := Finset.sum_nonneg fun w _ ↦ X.w₂_nonneg u v w
  sum_w₁ := X.sum_w₂
  w₀_pos' := X.w₀_pos'

@[simp, grind =] theorem skeleton1_w₁ (u v : V) : X.skeleton1.w₁ u v = X.w₁ u v := rfl

@[simp, grind =] theorem skeleton1_w₀ (u : V) : X.skeleton1.w₀ u = X.w₀ u := rfl

/-- Link vertex type `{v : V // 0 < X.w₁ u v}` of a vertex `u : V`. -/
abbrev LinkVertex (u : V) : Type _ := { v : V // 0 < X.w₁ u v }

/-- Finite-type instance on `X.LinkVertex u`. -/
noncomputable instance instFintypeLinkVertex (u : V) : Fintype (X.LinkVertex u) := by
  classical
  exact Subtype.fintype fun v ↦ 0 < X.w₁ u v

private lemma sum_subtype_link (u : V) (g : V → ℝ) (hg : ∀ v : V, X.w₁ u v = 0 → g v = 0) :
    ∑ v : X.LinkVertex u, g v.val = ∑ v : V, g v := by
  classical
  let s : Finset V := Finset.univ.filter fun v ↦ 0 < X.w₁ u v
  rw [show (∑ v : X.LinkVertex u, g v.val) = ∑ v ∈ s, g v from
    Finset.sum_bij (fun (v : X.LinkVertex u) _ ↦ v.val)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        v.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
  refine Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hg v ?_
  exact le_antisymm (not_lt.mp fun hpos ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
    (X.skeleton1.w₁_nonneg u v)

private lemma w₂_eq_zero_of_w₁_eq_zero {u v : V} (h : X.w₁ u v = 0) (w : V) :
    X.w₂ u v w = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ X.w₂_nonneg u v z).mp h w (Finset.mem_univ w)

private lemma sum_link_w₂_div (u : V) (v : X.LinkVertex u) :
    ∑ w : X.LinkVertex u, X.w₂ u v.val w.val / X.w₀ u = X.w₁ u v.val / X.w₀ u := by
  rw [← Finset.sum_div, X.sum_subtype_link u (fun w ↦ X.w₂ u v.val w), ← w₁_def]
  intro w hw; rw [X.w₂_swap₂₃ u v.val w]; exact X.w₂_eq_zero_of_w₁_eq_zero hw v.val

/-- Link weighted graph `X.linkGraph u` on `{v : V // 0 < X.w₁ u v}`, with edge weights
`w₂ u v w / w₀ u` and induced vertex weights `w₁ u v / w₀ u`. -/
noncomputable def linkGraph (u : V) : WeightedGraph (X.LinkVertex u) where
  w₁ v w := X.w₂ u v.val w.val / X.w₀ u
  w₁_diag v := by simp
  w₁_symm v w := by rw [X.w₂_swap₂₃ u v.val w.val]
  w₁_nonneg v w := div_nonneg (X.w₂_nonneg u v.val w.val) (X.skeleton1.w₀_nonneg u)
  sum_w₁ := by
    simp_rw [X.sum_link_w₂_div u, ← Finset.sum_div]
    rw [X.sum_subtype_link u (fun v ↦ X.w₁ u v) (fun _ h ↦ h), ← w₀_def]
    exact div_self (X.skeleton1.w₀_ne_zero u)
  w₀_pos' v := by rw [X.sum_link_w₂_div u v]; exact div_pos v.property (X.skeleton1.w₀_pos u)

@[simp, grind =]
theorem linkGraph_w₁ (u : V) (v w : X.LinkVertex u) :
    (X.linkGraph u).w₁ v w = X.w₂ u v.val w.val / X.w₀ u := rfl

@[simp, grind =]
theorem linkGraph_w₀ (u : V) (v : X.LinkVertex u) :
    (X.linkGraph u).w₀ v = X.w₁ u v.val / X.w₀ u := by
  rw [WeightedGraph.w₀_def]; simp_rw [linkGraph_w₁]; exact X.sum_link_w₂_div u v

/-- Restriction `fᵤ(v) := f(v.1)` of a global vertex function `f : V → ℝ` to `X.LinkVertex u`. -/
def restrictLink (u : V) (f : V → ℝ) (v : X.LinkVertex u) : ℝ := f v.val

@[simp, grind =]
theorem restrictLink_apply (u : V) (f : V → ℝ) (v : X.LinkVertex u) :
    X.restrictLink u f v = f v.val := rfl

/-- **Garland's First Local-to-Global Identity (pointwise)**: at each vertex `u : V`, the link mean
`⟨fᵤ, 1⟩_u` equals `(walkOp f)(u)`. -/
theorem garland_link_mean (u : V) (f : V → ℝ) :
    (X.linkGraph u).wInner (X.restrictLink u f) 1 = X.skeleton1.walkOp f u := by
  rw [WeightedGraph.wInner_def, WeightedGraph.walkOp_def]
  simp only [skeleton1_w₀, skeleton1_w₁, linkGraph_w₀, restrictLink_apply, Pi.one_apply, mul_one,
    div_eq_mul_inv]
  rw [show (∑ v : X.LinkVertex u, X.w₁ u v.val * (X.w₀ u)⁻¹ * f v.val) =
    (X.w₀ u)⁻¹ * ∑ v : X.LinkVertex u, X.w₁ u v.val * f v.val by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    X.sum_subtype_link u (fun v ↦ X.w₁ u v * f v) fun v hv ↦ by simp [hv]]

/-- **Garland's First Local-to-Global Identity (global inner product)**: averaging local link means
against `g` recovers `⟨g, walkOp f⟩`. -/
theorem garland_sum_mul_link_mean (g f : V → ℝ) :
    ∑ u : V, X.w₀ u * g u * (X.linkGraph u).wInner (X.restrictLink u f) 1 =
      X.skeleton1.wInner g (X.skeleton1.walkOp f) := by
  simp_rw [X.garland_link_mean]; rfl

/-- **Garland's Second Local-to-Global Identity**: averaging local link `L²`-norms over `u ~ w₀`
recovers the global `L²`-norm `∑ u, w₀ u * ‖fᵤ‖_u² = ‖f‖²`. -/
theorem garland_sum_wNormSq (f : V → ℝ) :
    ∑ u : V, X.w₀ u * (X.linkGraph u).wNormSq (X.restrictLink u f) = X.skeleton1.wNormSq f := by
  have hlocal : ∀ u : V, X.w₀ u * (X.linkGraph u).wNormSq (X.restrictLink u f) =
      ∑ v : V, X.w₁ u v * f v ^ 2 := fun u ↦ by
    rw [WeightedGraph.wNormSq_def, WeightedGraph.wInner_def, Finset.mul_sum]
    have h1 : ∑ v : X.LinkVertex u,
        X.w₀ u * ((X.linkGraph u).w₀ v * X.restrictLink u f v * X.restrictLink u f v) =
        ∑ v : X.LinkVertex u, X.w₁ u v.val * f v.val ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [linkGraph_w₀, restrictLink_apply]
        have hne : X.w₀ u ≠ 0 := X.skeleton1.w₀_ne_zero u
        field_simp [hne]
    rw [h1, X.sum_subtype_link u (fun v ↦ X.w₁ u v * f v ^ 2) fun v hv ↦ by simp [hv]]
  simp_rw [hlocal]
  exact X.skeleton1.sum_w₁_mul_sq_right f

/-- **Garland's Third Local-to-Global Identity**: averaging local link quadratic forms
`⟨fᵤ, A_u fᵤ⟩_u` over `u ~ w₀` recovers the global quadratic form `⟨f, walkOp f⟩`. -/
theorem garland_sum_wInner_walkOp (f : V → ℝ) :
    ∑ u : V, X.w₀ u * (X.linkGraph u).wInner (X.restrictLink u f)
      ((X.linkGraph u).walkOp (X.restrictLink u f)) =
      X.skeleton1.wInner f (X.skeleton1.walkOp f) := by
  have hlocal : ∀ u : V, X.w₀ u * (X.linkGraph u).wInner (X.restrictLink u f)
      ((X.linkGraph u).walkOp (X.restrictLink u f)) =
      ∑ v : V, ∑ w : V, X.w₂ u v w * f v * f w := fun u ↦ by
    rw [(X.linkGraph u).wInner_walkOp_eq_sum, Finset.mul_sum]
    have h1 : ∑ v : X.LinkVertex u,
        X.w₀ u * ∑ w : X.LinkVertex u,
          (X.linkGraph u).w₁ v w * X.restrictLink u f v * X.restrictLink u f w =
        ∑ v : X.LinkVertex u, ∑ w : V, X.w₂ u v.val w * f v.val * f w :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.mul_sum, ← X.sum_subtype_link u (fun w ↦ X.w₂ u v.val w * f v.val * f w)]
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [linkGraph_w₁, restrictLink_apply, restrictLink_apply]
          have hne : X.w₀ u ≠ 0 := X.skeleton1.w₀_ne_zero u
          field_simp [hne]
        · intro w hw
          rw [X.w₂_swap₂₃ u v.val w, X.w₂_eq_zero_of_w₁_eq_zero hw v.val]; ring
    rw [h1, X.sum_subtype_link u (fun v ↦ ∑ w : V, X.w₂ u v w * f v * f w)]
    exact fun v hv ↦ Finset.sum_eq_zero fun w _ ↦ by rw [X.w₂_eq_zero_of_w₁_eq_zero hv w]; ring
  simp_rw [hlocal]
  rw [X.skeleton1.wInner_walkOp_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [skeleton1_w₁, w₁_def, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [X.w₂_swap₁₃ u v w, X.w₂_swap₁₂ w v u]

private lemma link_orthogonal_decomp (u : V) (f : V → ℝ) :
    let c := X.skeleton1.walkOp f u
    let g : X.LinkVertex u → ℝ := fun v ↦ f v.val - c
    (X.linkGraph u).wInner g 1 = 0 ∧
      (X.linkGraph u).wNormSq (X.restrictLink u f) = (X.linkGraph u).wNormSq g + c ^ 2 ∧
      (X.linkGraph u).wInner (X.restrictLink u f)
        ((X.linkGraph u).walkOp (X.restrictLink u f)) =
        (X.linkGraph u).wInner g ((X.linkGraph u).walkOp g) + c ^ 2 := by
  intro c g
  have hmean : (X.linkGraph u).wInner (X.restrictLink u f) 1 = c := X.garland_link_mean u f
  have hsplit : X.restrictLink u f = g + c • (1 : X.LinkVertex u → ℝ) := by
    ext v; simp [g, restrictLink_apply]
  have hg_orth : (X.linkGraph u).wInner g 1 = 0 := by
    have h : (X.linkGraph u).wInner (X.restrictLink u f) 1 =
        (X.linkGraph u).wInner (g + c • (1 : X.LinkVertex u → ℝ)) 1 := by rw [← hsplit]
    rw [(X.linkGraph u).wInner_add_left, (X.linkGraph u).wInner_smul_left,
      (X.linkGraph u).wInner_one_one, hmean] at h; linarith
  have hnorm : (X.linkGraph u).wNormSq (X.restrictLink u f) =
      (X.linkGraph u).wNormSq g + c ^ 2 := by
    rw [WeightedGraph.wNormSq_def, hsplit, (X.linkGraph u).wInner_add_left,
      (X.linkGraph u).wInner_add_right, (X.linkGraph u).wInner_add_right,
      (X.linkGraph u).wInner_smul_left, (X.linkGraph u).wInner_smul_right,
      (X.linkGraph u).wInner_smul_left, (X.linkGraph u).wInner_smul_right,
      (X.linkGraph u).wInner_comm 1 g, hg_orth, (X.linkGraph u).wInner_one_one,
      ← WeightedGraph.wNormSq_def]; ring
  have hquad : (X.linkGraph u).wInner (X.restrictLink u f)
      ((X.linkGraph u).walkOp (X.restrictLink u f)) =
      (X.linkGraph u).wInner g ((X.linkGraph u).walkOp g) + c ^ 2 := by
    have hw1 : (X.linkGraph u).walkOp (c • (1 : X.LinkVertex u → ℝ)) =
        c • (1 : X.LinkVertex u → ℝ) := by
      rw [(X.linkGraph u).walkOp_smul, (X.linkGraph u).walkOp_one]
    have hwg_orth : (X.linkGraph u).wInner 1 ((X.linkGraph u).walkOp g) = 0 := by
      rw [(X.linkGraph u).wInner_walkOp, (X.linkGraph u).walkOp_one,
        (X.linkGraph u).wInner_comm, hg_orth]
    rw [hsplit, (X.linkGraph u).walkOp_add, hw1, (X.linkGraph u).wInner_add_left,
      (X.linkGraph u).wInner_add_right, (X.linkGraph u).wInner_add_right,
      (X.linkGraph u).wInner_smul_left, (X.linkGraph u).wInner_smul_right,
      (X.linkGraph u).wInner_smul_left, (X.linkGraph u).wInner_smul_right,
      hwg_orth, hg_orth, (X.linkGraph u).wInner_one_one]; ring
  exact ⟨hg_orth, hnorm, hquad⟩

/-- Unconditional quadratic Trickling-Down / Garland inequality: if every vertex link
`X.linkGraph u` has spectral bound `lam`, then for every global function `f : V → ℝ` (without
connectedness or mean-zero assumptions),
`⟨f, A f⟩ ≤ lam * ‖f‖² + (1 - lam) * ‖A f‖²`. -/
theorem wInner_walkOp_le_add_wNormSq_walkOp {lam : ℝ}
    (hlink : ∀ u : V, (X.linkGraph u).HasSpectralBound lam) (f : V → ℝ) :
    X.skeleton1.wInner f (X.skeleton1.walkOp f) ≤
      lam * X.skeleton1.wNormSq f + (1 - lam) * X.skeleton1.wNormSq (X.skeleton1.walkOp f) := by
  have hlocal : ∀ u : V,
      X.w₀ u * (X.linkGraph u).wInner (X.restrictLink u f)
        ((X.linkGraph u).walkOp (X.restrictLink u f)) ≤
      lam * (X.w₀ u * (X.linkGraph u).wNormSq (X.restrictLink u f)) +
        (1 - lam) * (X.w₀ u * X.skeleton1.walkOp f u * X.skeleton1.walkOp f u) := fun u ↦ by
    obtain ⟨hg_orth, hnorm, hquad⟩ := X.link_orthogonal_decomp u f
    have hspec := hlink u _ hg_orth
    have hwu : 0 ≤ X.w₀ u := X.skeleton1.w₀_nonneg u
    have hstep : (X.linkGraph u).wInner (X.restrictLink u f)
        ((X.linkGraph u).walkOp (X.restrictLink u f)) ≤
        lam * (X.linkGraph u).wNormSq (X.restrictLink u f) +
          (1 - lam) * (X.skeleton1.walkOp f u) ^ 2 := by rw [hquad, hnorm]; linarith
    exact (mul_le_mul_of_nonneg_left hstep hwu).trans_eq (by ring)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hlocal u
  rwa [X.garland_sum_wInner_walkOp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    X.garland_sum_wNormSq] at hsum

/-- **Oppenheim's Trickling Down Theorem**: if `X.skeleton1.IsConnected` and for every `u : V`,
`(X.linkGraph u).HasSpectralBound lam` with `lam < 1` (in particular `lam < 1 / 2` gives
`lam / (1 - lam) < 1`), then `X.skeleton1.HasSpectralBound (lam / (1 - lam))`. -/
theorem hasSpectralBound_tricklingDown (hconn : X.skeleton1.IsConnected) {lam : ℝ}
    (hlam : lam < 1) (hlink : ∀ u : V, (X.linkGraph u).HasSpectralBound lam) :
    X.skeleton1.HasSpectralBound (lam / (1 - lam)) := by
  obtain ⟨μ, f, hμ_lt, hf_ne, _, heig, hspec_μ⟩ := hconn.exists_lt_one_hasSpectralBound
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam
  have hf_pos : 0 < X.skeleton1.wNormSq f := X.skeleton1.wNormSq_pos_of_ne_zero hf_ne
  have hineq := X.wInner_walkOp_le_add_wNormSq_walkOp hlink f
  have hquad_f : X.skeleton1.wInner f (X.skeleton1.walkOp f) = μ * X.skeleton1.wNormSq f := by
    rw [heig, X.skeleton1.wInner_smul_right, WeightedGraph.wNormSq_def]
  have hnorm_Af : X.skeleton1.wNormSq (X.skeleton1.walkOp f) = μ ^ 2 * X.skeleton1.wNormSq f := by
    rw [heig, WeightedGraph.wNormSq_def, X.skeleton1.wInner_smul_left,
      X.skeleton1.wInner_smul_right, ← WeightedGraph.wNormSq_def]; ring
  rw [hquad_f, hnorm_Af] at hineq
  have hcoeff_le : (1 - μ) * ((1 - lam) * μ - lam) ≤ 0 := by
    have hpoly : (μ - lam - (1 - lam) * μ ^ 2) * X.skeleton1.wNormSq f ≤ 0 := by linarith
    have h := nonpos_of_mul_nonpos_left hpoly hf_pos
    linarith [show μ - lam - (1 - lam) * μ ^ 2 = (1 - μ) * ((1 - lam) * μ - lam) by ring]
  have hlin : (1 - lam) * μ - lam ≤ 0 := nonpos_of_mul_nonpos_right hcoeff_le h1μ_pos
  have hμ_le : μ ≤ lam / (1 - lam) :=
    (le_div_iff₀ h1lam_pos).mpr (by linarith [mul_comm (1 - lam) μ])
  exact WeightedGraph.HasSpectralBound.mono _ hspec_μ hμ_le

/-- Specialization of Oppenheim's Trickling Down Theorem in the `lam < 1 / 2` regime, recording
both `lam / (1 - lam) < 1` and the global Cheeger lower bound `(1 - 2 * lam) / (1 - lam)`. -/
theorem hasSpectralBound_and_cheeger_of_lt_half [DecidableEq V] (hconn : X.skeleton1.IsConnected)
    {lam : ℝ} (hlam : lam < 1 / 2) (hlink : ∀ u : V, (X.linkGraph u).HasSpectralBound lam) :
    lam / (1 - lam) < 1 ∧
      X.skeleton1.HasSpectralBound (lam / (1 - lam)) ∧
      ENNReal.ofReal ((1 - 2 * lam) / (1 - lam)) ≤ X.skeleton1.weightedCheeger := by
  have h1lam : 0 < 1 - lam := by linarith
  have hlt1 : lam / (1 - lam) < 1 := (div_lt_one h1lam).mpr (by linarith)
  have hspec := X.hasSpectralBound_tricklingDown hconn (by linarith) hlink
  have hcheeger := X.skeleton1.weightedCheeger_ge_of_hasSpectralBound hspec hlt1.le
  rw [show 1 - lam / (1 - lam) = (1 - 2 * lam) / (1 - lam) by field_simp [h1lam.ne']; ring]
    at hcheeger
  exact ⟨hlt1, hspec, hcheeger⟩

end TricklingDown

/-! ### 5. Concrete Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the complete 2-dimensional simplicial complex `K₄⁽²⁾` on `Fin 4` with uniform
triangle weight `1 / 24` on each of the `24` ordered triples of distinct vertices. -/
noncomputable def complete2ComplexFin4 : WeightedSimplicial2Complex (Fin 4) where
  w₂ u v w := if u ≠ v ∧ v ≠ w ∧ u ≠ w then (1 / 24 : ℝ) else 0
  w₂_nonneg u v w := by split_ifs <;> norm_num
  w₂_diag₁₂ u w := by simp
  w₂_diag₂₃ u v := by simp
  w₂_swap₁₂ u v w := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  w₂_swap₂₃ u v w := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  sum_w₂ := by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num
  w₀_pos' u := by fin_cases u <;> (simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)

private lemma complete2ComplexFin4_w₁ (u v : Fin 4) :
    complete2ComplexFin4.w₁ u v = if u ≠ v then (1 / 12 : ℝ) else 0 := by
  fin_cases u <;> fin_cases v <;>
    (simp only [w₁_def, complete2ComplexFin4, Fin.sum_univ_four, Fin.isValue]; norm_num)

private lemma complete2ComplexFin4_w₀ (u : Fin 4) : complete2ComplexFin4.w₀ u = 1 / 4 := by
  fin_cases u <;>
    (simp only [w₀_def, complete2ComplexFin4_w₁, Fin.sum_univ_four, Fin.isValue]; norm_num)

/-- The 1-skeleton of `complete2ComplexFin4` (`K₄`) is connected. -/
theorem complete2ComplexFin4_isConnected : complete2ComplexFin4.skeleton1.IsConnected := by
  rw [WeightedGraph.isConnected_iff, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, inferInstance⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [WeightedGraph.toSimpleGraph_adj, skeleton1_w₁, complete2ComplexFin4_w₁]; simp [huv]

/-- Every vertex link of `complete2ComplexFin4` is a uniform `K₃` and has spectral bound
`-1 / 2`. -/
theorem complete2ComplexFin4_link_hasSpectralBound (u : Fin 4) :
    (complete2ComplexFin4.linkGraph u).HasSpectralBound (-1 / 2) := by
  have hne_of_link : ∀ v : complete2ComplexFin4.LinkVertex u, u ≠ v.val := fun v h ↦ by
    have h0 := v.property; rw [complete2ComplexFin4_w₁] at h0; simp [h] at h0
  have hcard : Fintype.card (complete2ComplexFin4.LinkVertex u) = 3 := by
    have hsum := (complete2ComplexFin4.linkGraph u).sum_w₀
    have hw : ∀ v : complete2ComplexFin4.LinkVertex u,
        (complete2ComplexFin4.linkGraph u).w₀ v = 1 / 3 := fun v ↦ by
      rw [linkGraph_w₀, complete2ComplexFin4_w₀, complete2ComplexFin4_w₁]
      simp [hne_of_link v]; norm_num
    simp_rw [hw] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact_mod_cast (by linarith : (Fintype.card (complete2ComplexFin4.LinkVertex u) : ℝ) = 3)
  have hunif : ∀ v w : complete2ComplexFin4.LinkVertex u, v ≠ w →
      (complete2ComplexFin4.linkGraph u).w₁ v w = 1 / 6 := fun v w hvw ↦ by
    rw [linkGraph_w₁, complete2ComplexFin4_w₀]
    have hvw' : v.val ≠ w.val := fun h ↦ hvw (Subtype.ext h)
    change (if u ≠ v.val ∧ v.val ≠ w.val ∧ u ≠ w.val then (1 / 24 : ℝ) else 0) / (1 / 4) = 1 / 6
    simp [hne_of_link v, hne_of_link w, hvw']; norm_num
  have h := (complete2ComplexFin4.linkGraph u).hasSpectralBound_of_uniform_offDiag hunif
  rw [hcard] at h
  exact WeightedGraph.HasSpectralBound.mono _ h (by norm_num)

/-- Applying Oppenheim's Trickling Down Theorem to `complete2ComplexFin4` (`λ = -1 / 2 < 1 / 2`)
yields the tight spectral bound `-1 / 3` and Cheeger bound `4 / 3` on `K₄`. -/
theorem complete2ComplexFin4_hasSpectralBound :
    complete2ComplexFin4.skeleton1.HasSpectralBound (-1 / 3) ∧
      ENNReal.ofReal (4 / 3) ≤ complete2ComplexFin4.skeleton1.weightedCheeger := by
  obtain ⟨_, hspec, hcheeger⟩ := complete2ComplexFin4.hasSpectralBound_and_cheeger_of_lt_half
    complete2ComplexFin4_isConnected (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
    complete2ComplexFin4_link_hasSpectralBound
  refine ⟨WeightedGraph.HasSpectralBound.mono _ hspec (by norm_num), ?_⟩
  rwa [show (1 - 2 * (-1 / 2 : ℝ)) / (1 - (-1 / 2 : ℝ)) = 4 / 3 by norm_num] at hcheeger

/-- Sharpness / negative witness: disjoint union of two `K₃` triangles `{0, 1, 2}` and `{3, 4, 5}`
on `Fin 6`, demonstrating that `X.skeleton1.IsConnected` is indispensable in Oppenheim's Trickling
Down Theorem even when every vertex link has spectral bound `-1 < 1 / 2`. -/
noncomputable def twoTrianglesFin6 : WeightedSimplicial2Complex (Fin 6) where
  w₂ u v w :=
    if u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ u.val / 3 = v.val / 3 ∧ v.val / 3 = w.val / 3
    then (1 / 12 : ℝ) else 0
  w₂_nonneg u v w := by split_ifs <;> norm_num
  w₂_diag₁₂ u w := by simp
  w₂_diag₂₃ u v := by simp
  w₂_swap₁₂ u v w := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  w₂_swap₂₃ u v w := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  sum_w₂ := by simp only [Fin.sum_univ_six, Fin.isValue]; norm_num
  w₀_pos' u := by fin_cases u <;> (simp only [Fin.sum_univ_six, Fin.isValue]; norm_num)

private lemma twoTrianglesFin6_w₁ (u v : Fin 6) :
    twoTrianglesFin6.w₁ u v =
      if u ≠ v ∧ u.val / 3 = v.val / 3 then (1 / 12 : ℝ) else 0 := by
  fin_cases u <;> fin_cases v <;>
    (simp only [w₁_def, twoTrianglesFin6, Fin.sum_univ_six, Fin.isValue]; norm_num)

private lemma twoTrianglesFin6_w₀ (u : Fin 6) : twoTrianglesFin6.w₀ u = 1 / 6 := by
  fin_cases u <;>
    (simp only [w₀_def, twoTrianglesFin6_w₁, Fin.sum_univ_six, Fin.isValue]; norm_num)

/-- Every vertex link of `twoTrianglesFin6` is `K₂` and satisfies `HasSpectralBound (-1)`
(`-1 < 1 / 2`), yet `twoTrianglesFin6.skeleton1` is disconnected and fails `HasSpectralBound μ` for
every `μ < 1`. -/
theorem twoTrianglesFin6_sharpness :
    (∀ u : Fin 6, (twoTrianglesFin6.linkGraph u).HasSpectralBound (-1)) ∧
      ¬ twoTrianglesFin6.skeleton1.IsConnected ∧
      ∀ μ < 1, ¬ twoTrianglesFin6.skeleton1.HasSpectralBound μ := by
  let f : Fin 6 → ℝ := fun v ↦ if v.val < 3 then 1 else -1
  have hf_walk : twoTrianglesFin6.skeleton1.walkOp f = f := by
    ext u
    fin_cases u <;>
      (simp only [WeightedGraph.walkOp_apply, skeleton1_w₀, skeleton1_w₁, twoTrianglesFin6_w₀,
        twoTrianglesFin6_w₁, Fin.sum_univ_six, Fin.isValue, f]; norm_num)
  refine ⟨fun u ↦ ?_, fun hconn ↦ ?_, fun μ hμ hspec ↦ ?_⟩
  · have hlink_cond : ∀ v : twoTrianglesFin6.LinkVertex u, u ≠ v.val ∧ u.val / 3 = v.val.val / 3 :=
      fun v ↦ by
        have hv2 := v.property; rw [twoTrianglesFin6_w₁] at hv2
        split_ifs at hv2 with hcond
        · exact hcond
        · exact absurd hv2 (lt_irrefl 0)
    have hcard : Fintype.card (twoTrianglesFin6.LinkVertex u) = 2 := by
      have hsum := (twoTrianglesFin6.linkGraph u).sum_w₀
      have hw : ∀ v : twoTrianglesFin6.LinkVertex u,
          (twoTrianglesFin6.linkGraph u).w₀ v = 1 / 2 := fun v ↦ by
        rw [linkGraph_w₀, twoTrianglesFin6_w₀, twoTrianglesFin6_w₁]
        simp [hlink_cond v]; norm_num
      simp_rw [hw] at hsum
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      exact_mod_cast (by linarith : (Fintype.card (twoTrianglesFin6.LinkVertex u) : ℝ) = 2)
    have hunif : ∀ v w : twoTrianglesFin6.LinkVertex u, v ≠ w →
        (twoTrianglesFin6.linkGraph u).w₁ v w = 1 / 2 := fun v w hvw ↦ by
      rw [linkGraph_w₁, twoTrianglesFin6_w₀]
      obtain ⟨huv, hbv⟩ := hlink_cond v
      obtain ⟨huw, hbw⟩ := hlink_cond w
      have hvw' : v.val ≠ w.val := fun h ↦ hvw (Subtype.ext h)
      change (if u ≠ v.val ∧ v.val ≠ w.val ∧ u ≠ w.val ∧ u.val / 3 = v.val.val / 3 ∧
          v.val.val / 3 = w.val.val / 3 then (1 / 12 : ℝ) else 0) / (1 / 6) = 1 / 2
      simp [huv, huw, hvw', hbv, hbv.symm.trans hbw]; norm_num
    have h := (twoTrianglesFin6.linkGraph u).hasSpectralBound_of_uniform_offDiag hunif
    rw [hcard] at h
    exact WeightedGraph.HasSpectralBound.mono _ h (by norm_num)
  · have heq : twoTrianglesFin6.skeleton1.wInner f (twoTrianglesFin6.skeleton1.walkOp f) =
        twoTrianglesFin6.skeleton1.wNormSq f := by rw [hf_walk, WeightedGraph.wNormSq_def]
    have h03 := twoTrianglesFin6.skeleton1.eq_const_of_wInner_walkOp_eq_wNormSq hconn heq 0 3
    change (if (0 : ℕ) < 3 then (1 : ℝ) else -1) = (if (3 : ℕ) < 3 then (1 : ℝ) else -1) at h03
    norm_num at h03
  · have horth : twoTrianglesFin6.skeleton1.wInner f 1 = 0 := by
      simp only [WeightedGraph.wInner_def, skeleton1_w₀, twoTrianglesFin6_w₀, Fin.sum_univ_six,
        Fin.isValue, Pi.one_apply, f]; norm_num
    have hnorm : twoTrianglesFin6.skeleton1.wNormSq f = 1 := by
      simp only [WeightedGraph.wNormSq_def, WeightedGraph.wInner_def, skeleton1_w₀,
        twoTrianglesFin6_w₀, Fin.sum_univ_six, Fin.isValue, f]; norm_num
    have hle := hspec f horth
    rw [hf_walk, ← WeightedGraph.wNormSq_def, hnorm] at hle
    linarith

end Witnesses

end WeightedSimplicial2Complex
