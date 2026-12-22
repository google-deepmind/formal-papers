/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Generalization

import PaperLib.Probability.EmpiricalProcess.VectorContraction

/-!
# Multivariate Rademacher Complexity and Vector Contraction

This module develops multivariate sign-matrix, empirical, and population Rademacher complexities
on `EuclideanSpace ℝ ι`, vector pointwise separability
(`ProbabilityTheory.HasCountablePointwiseDenseVec`), empirical and population forms of Maurer's
sharp $\sqrt{2} L$ vector contraction inequality (derived from
`PaperLib.Probability.EmpiricalProcess.VectorContraction`), and nontrivial separation, strict
contraction, and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `ProbabilityTheory.multivariateRademacherComplexity`: coordinate-free multivariate Rademacher
  complexity $\mathfrak{R}_{\kappa,\iota}(T)$ for $T \subseteq (\mathbb{R}^\iota)^\kappa$.
* `ProbabilityTheory.multivariateEmpiricalRademacherComplexity`: empirical multivariate Rademacher
  complexity $\widehat{\mathfrak{R}}_x^{\mathrm{vec}}(\mathcal{F})$ on a finite sample $x$.
* `ProbabilityTheory.multivariatePopulationRademacherComplexity`: population multivariate Rademacher
  complexity $\mathfrak{R}_{\kappa, P}^{\mathrm{vec}}(\mathcal{F})$ over $P^{\otimes \kappa}$.
* `ProbabilityTheory.HasCountablePointwiseDenseVec`: existence of a countable pointwise-dense
  subclass for vector-valued classes $\mathcal{F} \subseteq (\mathbb{R}^\iota)^\alpha$.

## Main results

* `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_smul_of_nonneg`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_neg`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_nonneg`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_mono`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_translate`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_convexHull`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_le_of_bdd`,
  `ProbabilityTheory.measurable_multivariateEmpiricalRademacherComplexity`,
  `ProbabilityTheory.integrable_multivariateEmpiricalRademacherComplexity_of_bdd`: degenerate
  cases, equivariance, algebraic calculus, convex-hull invariance, uniform envelope bound,
  measurability, and product integrability.
* `ProbabilityTheory.hasCountablePointwiseDenseVec_image_of_continuous`,
  `ProbabilityTheory.HasCountablePointwiseDenseVec.hasCountablePointwiseDense_comp`,
  `ProbabilityTheory.multivariateEmpiricalRademacherComplexity_eq_of_pointwiseDense`,
  `ProbabilityTheory.multivariatePopulationRademacherComplexity_eq_of_pointwiseDense`: stability of
  vector pointwise separability and reduction to countable pointwise-dense subclasses.
* `ProbabilityTheory.expect_sup'_sum_rademacher_vector_lipschitz_le`,
  `ProbabilityTheory.empiricalRademacherComplexity_comp_vector_lipschitz_le`,
  `ProbabilityTheory.populationRademacherComplexity_comp_vector_lipschitz_le`: Maurer's finite-set,
  empirical, and population vector contraction inequalities with factor $\sqrt{2} L$.
* `ProbabilityTheory.exists_multivariateRademacherComplexity_pos_and_zero`,
  `ProbabilityTheory.exists_strict_vector_lipschitz_contraction`,
  `ProbabilityTheory.exists_sharp_vector_lipschitz_contraction`: nontrivial separation,
  strict contraction, and $\sqrt{2}$-sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* A. Maurer, *A Vector-Contraction Inequality for Rademacher Complexities*, Algorithmic Learning
  Theory (ALT 2016), Springer, 2016, `doi:10.1007/978-3-319-46379-7_1`.
* P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, Ann. Statist.
  **33** (2005), no. 4, 1497–1537, `doi:10.1214/009053605000000282`.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces: Isoperimetry and Processes*, Springer,
  1991, `doi:10.1007/978-3-642-20212-4`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* Michael Huang, Vishal Gupta, *Decision-Focused Learning with Directional Gradients*,
  arXiv:2402.03256 (2024) (source licensed under CC BY 4.0).

## Tags

Rademacher complexity, vector contraction, Maurer inequality, empirical process
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate Rademacher Complexities -/

section MultivariateDefinitions

private lemma sSup_zero_img_vec {τ : Type*} (s : Set τ) :
    sSup ((fun _ : τ ↦ (0 : ℝ)) '' s) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs <;> simp [*]

private lemma expect_vec_units_congr {κ ι : Type*} [Fintype κ] [Fintype ι]
    (dκ₁ dκ₂ : DecidableEq κ) (dι₁ dι₂ : DecidableEq ι) (g : (κ → ι → ℤˣ) → ℝ) :
    (let _ := dκ₁; let _ := dι₁; 𝔼 σ : κ → ι → ℤˣ, g σ) =
      (let _ := dκ₂; let _ := dι₂; 𝔼 σ : κ → ι → ℤˣ, g σ) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

private lemma expect_sign_vec_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (v₀ : κ → EuclideanSpace ℝ ι) :
    (𝔼 σ : κ → ι → ℤˣ, ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v₀ i j) = 0 := by
  have hneg : (𝔼 σ : κ → ι → ℤˣ, ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v₀ i j) =
      -𝔼 σ : κ → ι → ℤˣ, ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v₀ i j := by
    rw [← Finset.expect_neg_distrib]
    exact Fintype.expect_equiv (Equiv.neg (κ → ι → ℤˣ)) _ _ fun _ ↦
      by simp [Finset.sum_neg_distrib]
  linarith

variable {α κ κ' ι : Type*} [Fintype κ] [Fintype κ'] [Fintype ι]

/-- Coordinate-free multivariate Rademacher complexity of `T ⊆ (κ → EuclideanSpace ℝ ι)`. -/
@[expose]
def multivariateRademacherComplexity (T : Set (κ → EuclideanSpace ℝ ι)) : ℝ :=
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  𝔼 ε : κ → ι → ℤˣ, sSup ((fun v : κ → EuclideanSpace ℝ ι ↦
    (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * v i j) '' T)

/-- Definitional expansion of `multivariateRademacherComplexity`. -/
lemma multivariateRademacherComplexity_def (T : Set (κ → EuclideanSpace ℝ ι)) :
    let _ := Classical.decEq κ; let _ := Classical.decEq ι
    multivariateRademacherComplexity T = 𝔼 ε : κ → ι → ℤˣ, sSup ((fun v : κ → EuclideanSpace ℝ ι ↦
      (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * v i j) '' T) := rfl

/-- Multivariate empirical Rademacher complexity of `ℱ ⊆ (α → EuclideanSpace ℝ ι)` on `x`. -/
@[expose]
def multivariateEmpiricalRademacherComplexity (ℱ : Set (α → EuclideanSpace ℝ ι))
    (x : κ → α) : ℝ :=
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  𝔼 ε : κ → ι → ℤˣ, sSup ((fun f : α → EuclideanSpace ℝ ι ↦
    (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * f (x i) j) '' ℱ)

/-- Definitional expansion of `multivariateEmpiricalRademacherComplexity`. -/
lemma multivariateEmpiricalRademacherComplexity_def (ℱ : Set (α → EuclideanSpace ℝ ι))
    (x : κ → α) :
    let _ := Classical.decEq κ; let _ := Classical.decEq ι
    multivariateEmpiricalRademacherComplexity ℱ x = 𝔼 ε : κ → ι → ℤˣ,
      sSup ((fun f : α → EuclideanSpace ℝ ι ↦
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * f (x i) j) '' ℱ) := rfl

/-- Empirical multivariate Rademacher complexity equals complexity of the sample image. -/
theorem multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ x =
      multivariateRademacherComplexity ((fun f i ↦ f (x i)) '' ℱ) := by
  simp only [multivariateEmpiricalRademacherComplexity_def,
    multivariateRademacherComplexity_def, Set.image_image]

/-- The multivariate Rademacher complexity of the empty set is `0`. -/
@[simp]
theorem multivariateRademacherComplexity_empty :
    multivariateRademacherComplexity (∅ : Set (κ → EuclideanSpace ℝ ι)) = 0 := by
  simp [multivariateRademacherComplexity_def]

/-- The multivariate empirical Rademacher complexity of the empty class is `0`. -/
@[simp]
theorem multivariateEmpiricalRademacherComplexity_empty (x : κ → α) :
    multivariateEmpiricalRademacherComplexity (∅ : Set (α → EuclideanSpace ℝ ι)) x = 0 := by
  simp [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity]

/-- On an empty sample index type, `multivariateRademacherComplexity` equals `0`. -/
@[simp]
theorem multivariateRademacherComplexity_of_isEmpty [IsEmpty κ]
    (T : Set (κ → EuclideanSpace ℝ ι)) : multivariateRademacherComplexity T = 0 := by
  simp [multivariateRademacherComplexity_def, Fintype.card_eq_zero, sSup_zero_img_vec]

/-- On an empty sample index type, `multivariateEmpiricalRademacherComplexity` equals `0`. -/
@[simp]
theorem multivariateEmpiricalRademacherComplexity_of_isEmpty [IsEmpty κ]
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ x = 0 := by
  simp [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity]

/-- On an empty coordinate index type, `multivariateRademacherComplexity` equals `0`. -/
@[simp]
theorem multivariateRademacherComplexity_of_isEmpty_coord [IsEmpty ι]
    (T : Set (κ → EuclideanSpace ℝ ι)) : multivariateRademacherComplexity T = 0 := by
  simp [multivariateRademacherComplexity_def, sSup_zero_img_vec]

/-- On an empty coordinate index type, `multivariateEmpiricalRademacherComplexity` equals `0`. -/
@[simp]
theorem multivariateEmpiricalRademacherComplexity_of_isEmpty_coord [IsEmpty ι]
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ x = 0 := by
  simp [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity]

/-- The multivariate Rademacher complexity of a singleton `{v₀}` vanishes. -/
@[simp]
theorem multivariateRademacherComplexity_singleton (v₀ : κ → EuclideanSpace ℝ ι) :
    multivariateRademacherComplexity ({v₀} : Set (κ → EuclideanSpace ℝ ι)) = 0 := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  simp only [multivariateRademacherComplexity_def, image_singleton, csSup_singleton,
    ← Finset.mul_expect, expect_sign_vec_zero, mul_zero]

/-- The multivariate empirical Rademacher complexity of a singleton class `{f₀}` vanishes. -/
@[simp]
theorem multivariateEmpiricalRademacherComplexity_singleton
    (f₀ : α → EuclideanSpace ℝ ι) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ({f₀} : Set (α → EuclideanSpace ℝ ι)) x = 0 := by
  simp [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity]

/-- Reindexing invariance of `multivariateRademacherComplexity` along `e : κ' ≃ κ`. -/
@[simp]
theorem multivariateRademacherComplexity_comp_equiv (e : κ' ≃ κ)
    (T : Set (κ → EuclideanSpace ℝ ι)) :
    multivariateRademacherComplexity ((fun v : κ → EuclideanSpace ℝ ι ↦ v ∘ e) '' T) =
      multivariateRademacherComplexity T := by
  let _ := Classical.decEq κ; let _ := Classical.decEq κ'; let _ := Classical.decEq ι
  simp only [multivariateRademacherComplexity_def]
  rw [Fintype.card_congr e]
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl (ι → ℤˣ))) _ _ fun δ ↦ ?_
  rw [← image_comp]
  congr 1
  ext
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    dsimp only
    rw [← e.sum_comp]
    simp

/-- Reindexing invariance of `multivariateEmpiricalRademacherComplexity` along `e : κ' ≃ κ`. -/
@[simp]
theorem multivariateEmpiricalRademacherComplexity_comp_equiv (e : κ' ≃ κ)
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ (x ∘ e) =
      multivariateEmpiricalRademacherComplexity ℱ x := by
  simp_rw [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity,
    ← multivariateRademacherComplexity_comp_equiv e, ← image_comp]
  rfl

/-- Finite-set `Finset.sup'` form of `multivariateRademacherComplexity`. -/
theorem multivariateRademacherComplexity_coe_finset (S : Finset (κ → EuclideanSpace ℝ ι))
    (hS : S.Nonempty) :
    let _ := Classical.decEq κ; let _ := Classical.decEq ι
    multivariateRademacherComplexity (S : Set (κ → EuclideanSpace ℝ ι)) = 𝔼 ε : κ → ι → ℤˣ,
      S.sup' hS fun v ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * v i j :=
  Finset.expect_congr rfl fun _ _ ↦ (Finset.sup'_eq_csSup_image _ _ _).symm

/-- Finite-set `Finset.sup'` form of `multivariateEmpiricalRademacherComplexity`. -/
theorem multivariateEmpiricalRademacherComplexity_coe_finset
    (ℱ : Finset (α → EuclideanSpace ℝ ι)) (hℱ : ℱ.Nonempty) (x : κ → α) :
    let _ := Classical.decEq κ; let _ := Classical.decEq ι
    multivariateEmpiricalRademacherComplexity (ℱ : Set (α → EuclideanSpace ℝ ι)) x =
      𝔼 ε : κ → ι → ℤˣ, ℱ.sup' hℱ fun f ↦
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((ε i j : ℤ) : ℝ) * f (x i) j :=
  Finset.expect_congr rfl fun _ _ ↦ (Finset.sup'_eq_csSup_image _ _ _).symm

end MultivariateDefinitions

section MultivariatePopulationDefinitions

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- Multivariate population Rademacher complexity over `(κ, P)`. -/
@[expose]
def multivariatePopulationRademacherComplexity (κ : Type*) [Fintype κ] (P : Measure α)
    (ℱ : Set (α → EuclideanSpace ℝ ι)) : ℝ :=
  ∫ x : κ → α, multivariateEmpiricalRademacherComplexity ℱ x ∂Measure.pi (fun _ : κ ↦ P)

/-- Definitional expansion of `multivariatePopulationRademacherComplexity`. -/
lemma multivariatePopulationRademacherComplexity_def (κ : Type*) [Fintype κ] (P : Measure α)
    (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    multivariatePopulationRademacherComplexity κ P ℱ = ∫ x : κ → α,
      multivariateEmpiricalRademacherComplexity ℱ x ∂Measure.pi (fun _ : κ ↦ P) := rfl

/-- The multivariate population Rademacher complexity of the empty class is `0`. -/
@[simp]
theorem multivariatePopulationRademacherComplexity_empty (κ : Type*) [Fintype κ]
    (P : Measure α) :
    multivariatePopulationRademacherComplexity κ P (∅ : Set (α → EuclideanSpace ℝ ι)) = 0 := by
  simp [multivariatePopulationRademacherComplexity_def]

/-- On an empty sample index type, `multivariatePopulationRademacherComplexity` equals `0`. -/
@[simp]
theorem multivariatePopulationRademacherComplexity_of_isEmpty (κ : Type*) [Fintype κ]
    [IsEmpty κ] (P : Measure α) (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    multivariatePopulationRademacherComplexity κ P ℱ = 0 := by
  simp [multivariatePopulationRademacherComplexity_def]

/-- On an empty coordinate index type, `multivariatePopulationRademacherComplexity` is `0`. -/
@[simp]
theorem multivariatePopulationRademacherComplexity_of_isEmpty_coord (κ : Type*)
    [Fintype κ] [IsEmpty ι] (P : Measure α) (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    multivariatePopulationRademacherComplexity κ P ℱ = 0 := by
  simp [multivariatePopulationRademacherComplexity_def]

/-- The multivariate population Rademacher complexity of a singleton class `{f₀}` vanishes. -/
@[simp]
theorem multivariatePopulationRademacherComplexity_singleton (κ : Type*) [Fintype κ]
    (P : Measure α) (f₀ : α → EuclideanSpace ℝ ι) :
    multivariatePopulationRademacherComplexity κ P ({f₀} : Set (α → EuclideanSpace ℝ ι)) = 0 := by
  simp [multivariatePopulationRademacherComplexity_def]

/-- Reindexing invariance of `multivariatePopulationRademacherComplexity` along `e : κ' ≃ κ`. -/
theorem multivariatePopulationRademacherComplexity_comp_equiv {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] (e : κ' ≃ κ) (P : Measure α) [SigmaFinite P]
    (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    multivariatePopulationRademacherComplexity κ' P ℱ =
      multivariatePopulationRademacherComplexity κ P ℱ := by
  simp_rw [multivariatePopulationRademacherComplexity_def]
  have hmp := (measurePreserving_piCongrLeft (fun _ : κ ↦ P) e).symm
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← multivariateEmpiricalRademacherComplexity_comp_equiv e]
  rfl

end MultivariatePopulationDefinitions

/-! ### 2. Algebraic Calculus, Convex-Hull Invariance, Measurability, and Integrability -/

section MultivariateCalculus

private abbrev mradPair {κ ι : Type*} [Fintype κ] [Fintype ι]
    (σ : κ → ι → ℤˣ) (v : κ → EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v i j

private lemma mradPair_add {κ ι : Type*} [Fintype κ] [Fintype ι]
    (σ : κ → ι → ℤˣ) (u v : κ → EuclideanSpace ℝ ι) :
    mradPair σ (u + v) = mradPair σ u + mradPair σ v := by
  simp only [mradPair, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma mradPair_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (σ : κ → ι → ℤˣ) (c : ℝ) (v : κ → EuclideanSpace ℝ ι) :
    mradPair σ (c • v) = c * mradPair σ v := by
  simp only [mradPair, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

private lemma abs_sum_units_mul_eucl_le {ι : Type*} [Fintype ι]
    (σ : ι → ℤˣ) (u : EuclideanSpace ℝ ι) :
    |∑ j, ((σ j : ℤ) : ℝ) * u j| ≤ √(Fintype.card ι : ℝ) * ‖u‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : ι ↦ ((σ j : ℤ) : ℝ)) (u ·)
  have hsign_sq : (∑ j : ι, ((σ j : ℤ) : ℝ) ^ 2) = Fintype.card ι := by
    simp [show ∀ s : ℤˣ, ((s : ℤ) : ℝ) ^ 2 = 1 from fun s ↦ by
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num]
  rw [hsign_sq, (EuclideanSpace.real_norm_sq_eq u).symm] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg u)]
    at hsqrt

private lemma abs_mradPair_le_of_bdd {κ ι : Type*} [Fintype κ] [Fintype ι]
    (σ : κ → ι → ℤˣ) {v : κ → EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i, ‖v i‖ ≤ M) : |mradPair σ v| ≤ √(Fintype.card ι : ℝ) * M := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [mradPair, Fintype.card_eq_zero] using mul_nonneg (Real.sqrt_nonneg _) hM
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [mradPair, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (abs_sum_units_mul_eucl_le (σ i) (v i)).trans
      (mul_le_mul_of_nonneg_left (hv i) (Real.sqrt_nonneg _))))
    (inv_nonneg.mpr hcard_pos.le)).trans_eq ?_
  simp [hcard_pos.ne']

private lemma bdd_mradPair {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {ℱ : Set (α → EuclideanSpace ℝ ι)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) (σ : κ → ι → ℤˣ) :
    BddAbove ((fun f ↦ mradPair σ (f ∘ x)) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨√(Fintype.card ι : ℝ) * max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ (le_abs_self _).trans ?_⟩
  exact abs_mradPair_le_of_bdd σ (le_max_right C 0) fun i ↦ (hC f hf i).trans (le_max_left C 0)

private lemma bdd_cvx_vec {α κ ι : Type*} [Fintype ι] {ℱ : Set (α → EuclideanSpace ℝ ι)}
    {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) :
    ∃ C, ∀ g ∈ convexHull ℝ ℱ, ∀ i : κ, ‖g (x i)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, fun g hg i ↦ mem_convexHull_iff.mp hg
    {h : α → EuclideanSpace ℝ ι | ‖h (x i)‖ ≤ max C 0}
    (fun f hf ↦ (hC f hf i).trans (le_max_left C 0)) fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply] at hu hv ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul])

private lemma mEmpRad_eq {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ x =
      𝔼 σ : κ → ι → ℤˣ, sSup ((fun f ↦ mradPair σ (f ∘ x)) '' ℱ) := by
  rw [multivariateEmpiricalRademacherComplexity_def, expect_vec_units_congr (Classical.decEq κ)
    ‹DecidableEq κ› (Classical.decEq ι) ‹DecidableEq ι›]
  rfl

private lemma sSup_smul_vec_eq {α ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (q : (α → EuclideanSpace ℝ ι) → ℝ)
    (hsq : ∀ f, q (c • f) = c * q f) : sSup (q '' ((c • ·) '' ℱ)) = c * sSup (q '' ℱ) := by
  have hset : q '' ((c • ·) '' ℱ) = c • (q '' ℱ) := by
    rw [← image_smul, ← image_comp, ← image_comp]
    ext y
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by simp [hsq f]
  rw [hset, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

variable {α κ ι : Type*} [Fintype κ] [Fintype ι]
variable {ℱ 𝒢 : Set (α → EuclideanSpace ℝ ι)} {x : κ → α}

/-- Nonnegative scalar homogeneity of `multivariateEmpiricalRademacherComplexity`. -/
theorem multivariateEmpiricalRademacherComplexity_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (ℱ : Set (α → EuclideanSpace ℝ ι)) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ((c • ·) '' ℱ) x =
      c * multivariateEmpiricalRademacherComplexity ℱ x := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq, mEmpRad_eq, Finset.mul_expect]
  exact Finset.expect_congr rfl fun σ _ ↦
    sSup_smul_vec_eq hc ℱ _ fun f ↦ mradPair_smul σ c (f ∘ x)

/-- Nonnegative scalar homogeneity of `multivariateRademacherComplexity`. -/
theorem multivariateRademacherComplexity_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (T : Set (κ → EuclideanSpace ℝ ι)) :
    multivariateRademacherComplexity ((c • ·) '' T) = c * multivariateRademacherComplexity T := by
  simpa [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity] using
    multivariateEmpiricalRademacherComplexity_smul_of_nonneg hc T id

/-- Negation invariance of `multivariateEmpiricalRademacherComplexity`. -/
theorem multivariateEmpiricalRademacherComplexity_neg (ℱ : Set (α → EuclideanSpace ℝ ι))
    (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ((-·) '' ℱ) x =
      multivariateEmpiricalRademacherComplexity ℱ x := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq, mEmpRad_eq]
  refine Fintype.expect_equiv (Equiv.neg (κ → ι → ℤˣ)) _ _ fun σ ↦ ?_
  rw [← image_comp]
  congr 1
  ext y
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
    simp only [Function.comp_apply, Equiv.neg_apply]
    simp [mradPair, Finset.sum_neg_distrib]

/-- Negation invariance of `multivariateRademacherComplexity`. -/
theorem multivariateRademacherComplexity_neg (T : Set (κ → EuclideanSpace ℝ ι)) :
    multivariateRademacherComplexity ((-·) '' T) = multivariateRademacherComplexity T := by
  simpa [multivariateEmpiricalRademacherComplexity_eq_multivariateRademacherComplexity] using
    multivariateEmpiricalRademacherComplexity_neg T id

/-- Nonnegativity of `multivariateEmpiricalRademacherComplexity` for pointwise bounded `ℱ`. -/
theorem multivariateEmpiricalRademacherComplexity_nonneg
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) :
    0 ≤ multivariateEmpiricalRademacherComplexity ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq]
  have hzero : (𝔼 σ : κ → ι → ℤˣ, mradPair σ (f₀ ∘ x)) = 0 := by
    dsimp only [mradPair]
    rw [← Finset.mul_expect, expect_sign_vec_zero, mul_zero]
  exact hzero ▸ Finset.expect_le_expect fun σ _ ↦
    le_csSup (bdd_mradPair hbdd σ) (mem_image_of_mem _ hf₀)

/-- Nonnegativity of `multivariateRademacherComplexity` for pointwise bounded `T`. -/
theorem multivariateRademacherComplexity_nonneg {T : Set (κ → EuclideanSpace ℝ ι)}
    (hbdd : ∃ C, ∀ v ∈ T, ∀ i : κ, ‖v i‖ ≤ C) : 0 ≤ multivariateRademacherComplexity T :=
  multivariateEmpiricalRademacherComplexity_nonneg (x := id) hbdd

/-- Monotonicity of `multivariateEmpiricalRademacherComplexity` under `ℱ ⊆ 𝒢`. -/
theorem multivariateEmpiricalRademacherComplexity_mono (hsub : ℱ ⊆ 𝒢)
    (hbdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, ‖g (x i)‖ ≤ C) :
    multivariateEmpiricalRademacherComplexity ℱ x ≤
      multivariateEmpiricalRademacherComplexity 𝒢 x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simpa using multivariateEmpiricalRademacherComplexity_nonneg hbdd
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq, mEmpRad_eq]
  exact Finset.expect_le_expect fun σ _ ↦
    csSup_le_csSup (bdd_mradPair hbdd σ) (hℱ.image _) (image_mono hsub)

/-- Monotonicity of `multivariateRademacherComplexity` under `S ⊆ T`. -/
theorem multivariateRademacherComplexity_mono {S T : Set (κ → EuclideanSpace ℝ ι)}
    (hsub : S ⊆ T) (hbdd : ∃ C, ∀ v ∈ T, ∀ i : κ, ‖v i‖ ≤ C) :
    multivariateRademacherComplexity S ≤ multivariateRademacherComplexity T :=
  multivariateEmpiricalRademacherComplexity_mono (x := id) hsub hbdd

/-- Translation invariance of `multivariateEmpiricalRademacherComplexity` for bounded `ℱ`. -/
theorem multivariateEmpiricalRademacherComplexity_translate
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) (g₀ : α → EuclideanSpace ℝ ι) :
    multivariateEmpiricalRademacherComplexity ((· + g₀) '' ℱ) x =
      multivariateEmpiricalRademacherComplexity ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq, mEmpRad_eq]
  have hshift (σ : κ → ι → ℤˣ) :
      sSup ((fun f : α → EuclideanSpace ℝ ι ↦ mradPair σ (f ∘ x)) '' ((· + g₀) '' ℱ)) =
        sSup ((fun f : α → EuclideanSpace ℝ ι ↦ mradPair σ (f ∘ x)) '' ℱ) +
          mradPair σ (g₀ ∘ x) := by
    rw [← OrderIso.addRight_apply, (OrderIso.addRight _).map_csSup' (hℱ.image _)
      (bdd_mradPair hbdd σ), ← image_comp, ← image_comp]
    congr 2
    ext f
    exact mradPair_add _ _ _
  simp_rw [hshift, Finset.expect_add_distrib, mradPair, ← Finset.mul_expect, expect_sign_vec_zero,
    mul_zero, add_zero]

/-- Translation invariance of `multivariateRademacherComplexity` for bounded `T`. -/
theorem multivariateRademacherComplexity_translate {T : Set (κ → EuclideanSpace ℝ ι)}
    (hbdd : ∃ C, ∀ v ∈ T, ∀ i : κ, ‖v i‖ ≤ C) (v₀ : κ → EuclideanSpace ℝ ι) :
    multivariateRademacherComplexity ((· + v₀) '' T) = multivariateRademacherComplexity T :=
  multivariateEmpiricalRademacherComplexity_translate (x := id) hbdd v₀

/-- Convex-hull invariance of `multivariateEmpiricalRademacherComplexity` for bounded `ℱ`. -/
theorem multivariateEmpiricalRademacherComplexity_convexHull
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) :
    multivariateEmpiricalRademacherComplexity (convexHull ℝ ℱ) x =
      multivariateEmpiricalRademacherComplexity ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  refine le_antisymm ?_
    (multivariateEmpiricalRademacherComplexity_mono (subset_convexHull ℝ ℱ) (bdd_cvx_vec hbdd))
  rw [mEmpRad_eq, mEmpRad_eq]
  refine Finset.expect_le_expect fun σ _ ↦ csSup_le (hℱ.convexHull.image _) fun _ ⟨g, hg, hEq⟩ ↦
    hEq ▸ mem_convexHull_iff.mp hg {f : α → EuclideanSpace ℝ ι | mradPair σ (f ∘ x) ≤ _}
      (fun _ hf ↦ le_csSup (bdd_mradPair hbdd σ) (mem_image_of_mem _ hf))
      fun u hu v hv a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq] at hu hv ⊢
  rw [show (a • u + b • v) ∘ x = a • (u ∘ x) + b • (v ∘ x) from rfl,
    mradPair_add, mradPair_smul, mradPair_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab]; simp)

/-- Convex-hull invariance of `multivariateRademacherComplexity` for bounded `T`. -/
theorem multivariateRademacherComplexity_convexHull {T : Set (κ → EuclideanSpace ℝ ι)}
    (hbdd : ∃ C, ∀ v ∈ T, ∀ i : κ, ‖v i‖ ≤ C) :
    multivariateRademacherComplexity (convexHull ℝ T) = multivariateRademacherComplexity T :=
  multivariateEmpiricalRademacherComplexity_convexHull (x := id) hbdd

/-- Uniform envelope bound `multivariateEmpiricalRademacherComplexity ℱ x ≤ √|ι| * M`. -/
theorem multivariateEmpiricalRademacherComplexity_le_of_bdd {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ M) :
    multivariateEmpiricalRademacherComplexity ℱ x ≤ √(Fintype.card ι : ℝ) * M := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simpa using mul_nonneg (Real.sqrt_nonneg _) hM
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [mEmpRad_eq]
  exact Finset.expect_le Finset.univ_nonempty fun σ _ ↦ csSup_le (hℱ.image _) fun _ ⟨f, hf, h⟩ ↦
    h ▸ (le_abs_self _).trans (abs_mradPair_le_of_bdd σ hM (hbdd f hf))

/-- Measurability of `multivariateEmpiricalRademacherComplexity ℱ` for countable classes. -/
theorem measurable_multivariateEmpiricalRademacherComplexity [MeasurableSpace α]
    {ℱ : Set (α → EuclideanSpace ℝ ι)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f) :
    Measurable (multivariateEmpiricalRademacherComplexity ℱ : (κ → α) → ℝ) := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rw [show (multivariateEmpiricalRademacherComplexity ℱ : (κ → α) → ℝ) = fun x ↦
    𝔼 σ : κ → ι → ℤˣ, sSup ((fun f ↦ mradPair σ (f ∘ x)) '' ℱ) from funext (mEmpRad_eq ℱ)]
  simp_rw [Fintype.expect_eq_sum_div_card]
  refine (Finset.measurable_sum _ fun σ _ ↦ Measurable.sSup hcount fun f hf ↦ ?_).div_const _
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable.comp
      ((hm f hf).comp (measurable_pi_apply i))))

/-- Integrability of `multivariateEmpiricalRademacherComplexity` for countable bounded classes. -/
theorem integrable_multivariateEmpiricalRademacherComplexity_of_bdd [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → EuclideanSpace ℝ ι)}
    (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, ‖f a‖ ≤ M) :
    Integrable (multivariateEmpiricalRademacherComplexity ℱ) (Measure.pi fun _ : κ ↦ P) := by
  refine (integrable_const (√(Fintype.card ι : ℝ) * M)).mono'
    (measurable_multivariateEmpiricalRademacherComplexity hcount hm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (multivariateEmpiricalRademacherComplexity_nonneg
      ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩)).trans_le
      (multivariateEmpiricalRademacherComplexity_le_of_bdd hM fun f hf i ↦ hbdd f hf (x i)))

end MultivariateCalculus

/-! ### 3. Vector Pointwise Separability (`HasCountablePointwiseDenseVec`) -/

section PointwiseSeparableVec

/-- A class `ℱ ⊆ (α → EuclideanSpace ℝ ι)` admits a countable pointwise-dense subclass if some
countable `ℱ₀ ⊆ ℱ` approximates every `f ∈ ℱ` pointwise by a sequence in `ℱ₀`. -/
@[expose]
def HasCountablePointwiseDenseVec {α ι : Type*} (ℱ : Set (α → EuclideanSpace ℝ ι)) : Prop :=
  ∃ ℱ₀ : Set (α → EuclideanSpace ℝ ι), ℱ₀ ⊆ ℱ ∧ ℱ₀.Countable ∧
    ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ ι, (∀ k, u k ∈ ℱ₀) ∧
      ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))

/-- Definitional expansion of `HasCountablePointwiseDenseVec`. -/
lemma hasCountablePointwiseDenseVec_def {α ι : Type*} (ℱ : Set (α → EuclideanSpace ℝ ι)) :
    HasCountablePointwiseDenseVec ℱ =
      (∃ ℱ₀ : Set (α → EuclideanSpace ℝ ι), ℱ₀ ⊆ ℱ ∧ ℱ₀.Countable ∧
        ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ ι, (∀ k, u k ∈ ℱ₀) ∧
          ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) := rfl

/-- Any countable vector-valued function class admits a countable pointwise-dense subclass. -/
theorem HasCountablePointwiseDenseVec.of_countable {α ι : Type*}
    {ℱ : Set (α → EuclideanSpace ℝ ι)} (hℱ : ℱ.Countable) : HasCountablePointwiseDenseVec ℱ :=
  ⟨ℱ, Subset.rfl, hℱ, fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩⟩

/-- The empty class has a countable pointwise-dense subclass. -/
@[simp]
theorem hasCountablePointwiseDenseVec_empty {α ι : Type*} :
    HasCountablePointwiseDenseVec (∅ : Set (α → EuclideanSpace ℝ ι)) :=
  HasCountablePointwiseDenseVec.of_countable countable_empty

/-- Any singleton class has a countable pointwise-dense subclass. -/
@[simp]
theorem hasCountablePointwiseDenseVec_singleton {α ι : Type*}
    (f : α → EuclideanSpace ℝ ι) :
    HasCountablePointwiseDenseVec ({f} : Set (α → EuclideanSpace ℝ ι)) :=
  HasCountablePointwiseDenseVec.of_countable (countable_singleton f)

/-- Binary unions preserve `HasCountablePointwiseDenseVec`. -/
theorem HasCountablePointwiseDenseVec.union {α ι : Type*} {ℱ 𝒢 : Set (α → EuclideanSpace ℝ ι)}
    (hℱ : HasCountablePointwiseDenseVec ℱ) (h𝒢 : HasCountablePointwiseDenseVec 𝒢) :
    HasCountablePointwiseDenseVec (ℱ ∪ 𝒢) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_lim⟩ := h𝒢
  refine ⟨ℱ₀ ∪ 𝒢₀, union_subset_union hℱ₀_sub h𝒢₀_sub, hℱ₀_cnt.union h𝒢₀_cnt, ?_⟩
  rintro f (hf | hg)
  · obtain ⟨u, hu, hlim⟩ := hℱ₀_lim f hf
    exact ⟨u, fun k ↦ Or.inl (hu k), hlim⟩
  · obtain ⟨u, hu, hlim⟩ := h𝒢₀_lim f hg
    exact ⟨u, fun k ↦ Or.inr (hu k), hlim⟩

/-- Pointwise negation preserves `HasCountablePointwiseDenseVec`. -/
theorem HasCountablePointwiseDenseVec.neg {α ι : Type*} {ℱ : Set (α → EuclideanSpace ℝ ι)}
    (hℱ : HasCountablePointwiseDenseVec ℱ) : HasCountablePointwiseDenseVec ((-·) '' ℱ) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ
  refine ⟨(-·) '' ℱ₀, image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  have hneg_cont : Continuous (fun v : EuclideanSpace ℝ ι ↦ -v) :=
    (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm.continuous.comp
      (continuous_neg.comp (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).continuous)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hlim⟩ := hℱ₀_lim f hf
  exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu k),
    fun x ↦ hneg_cont.continuousAt.tendsto.comp (hlim x)⟩

/-- Parametric classes indexed by continuous maps on second-countable spaces are separable. -/
theorem hasCountablePointwiseDenseVec_image_of_continuous {Θ α ι : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [SecondCountableTopology Θ] (S : Set Θ)
    (Φ : Θ → α → EuclideanSpace ℝ ι) (hcont : ∀ x, Continuous (fun θ ↦ Φ θ x)) :
    HasCountablePointwiseDenseVec (Φ '' S) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Φ '' (Subtype.val '' D), image_mono (by rintro _ ⟨⟨_, hs⟩, _, rfl⟩; exact hs),
    (hD_cnt.image _).image Φ, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
  exact ⟨fun k ↦ Φ (u k).val, fun k ↦ mem_image_of_mem Φ (mem_image_of_mem _ (hu_mem k)),
    fun x ↦ (hcont x).continuousAt.tendsto.comp
      (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend)⟩

/-- Fiberwise continuous composition preserves pointwise separability. -/
theorem HasCountablePointwiseDenseVec.hasCountablePointwiseDense_comp {α ι : Type*}
    {ℱ : Set (α → EuclideanSpace ℝ ι)} (hℱ : HasCountablePointwiseDenseVec ℱ)
    {φ : α → EuclideanSpace ℝ ι → ℝ} (hφ : ∀ a, Continuous (φ a)) :
    HasCountablePointwiseDense ((fun f a ↦ φ a (f a)) '' ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ
  refine ⟨(fun f a ↦ φ a (f a)) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hu_lim⟩ := hlim f hf
  exact ⟨fun k a ↦ φ a (u k a), fun k ↦ mem_image_of_mem _ (hu k),
    fun a ↦ (hφ a).continuousAt.tendsto.comp (hu_lim a)⟩

private lemma sSup_eq_of_pointwise_approx_vec {α ι : Type*} {ℱ₀ ℱ : Set (α → EuclideanSpace ℝ ι)}
    (hsub : ℱ₀ ⊆ ℱ) (q : (α → EuclideanSpace ℝ ι) → ℝ) (hbdd : BddAbove (q '' ℱ))
    (happrox : ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ ι, (∀ k, u k ∈ ℱ₀) ∧
      Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f))) : sSup (q '' ℱ) = sSup (q '' ℱ₀) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := happrox f hf; ⟨u 0, hu 0⟩
  refine le_antisymm (csSup_le (hne.image q) fun _ ⟨f, hf, hEq⟩ ↦ ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  obtain ⟨u, hu, hlim⟩ := happrox f hf
  exact hEq ▸ le_of_tendsto hlim (Eventually.of_forall fun k ↦
    le_csSup (hbdd.mono (image_mono hsub)) (mem_image_of_mem q (hu k)))

/-- Empirical multivariate complexity agrees on bounded pointwise-dense subclasses. -/
theorem multivariateEmpiricalRademacherComplexity_eq_of_pointwiseDense {α κ ι : Type*}
    [Fintype κ] [Fintype ι] {ℱ ℱ₀ : Set (α → EuclideanSpace ℝ ι)} (hsub : ℱ₀ ⊆ ℱ)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, ‖f z‖ ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ ι, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    multivariateEmpiricalRademacherComplexity ℱ x =
      multivariateEmpiricalRademacherComplexity ℱ₀ x := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  obtain ⟨i₀⟩ := hκ
  rw [mEmpRad_eq, mEmpRad_eq]
  refine Finset.expect_congr rfl fun σ _ ↦ sSup_eq_of_pointwise_approx_vec hsub _ ?_ fun f hf ↦ ?_
  · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · simp
    have hC : 0 ≤ C := (norm_nonneg _).trans (hbdd f₀ hf₀ (x i₀))
    exact ⟨√(Fintype.card ι : ℝ) * C, fun _ ⟨g, hg, h⟩ ↦
      h ▸ (le_abs_self _).trans (abs_mradPair_le_of_bdd σ hC fun i ↦ hbdd g hg (x i))⟩
  · obtain ⟨u, hu, hlim⟩ := hdense f hf
    exact ⟨u, hu, tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_const_nhds.mul
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp (hlim (x i))))⟩

/-- Population multivariate complexity agrees on bounded pointwise-dense subclasses. -/
theorem multivariatePopulationRademacherComplexity_eq_of_pointwiseDense {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] (P : Measure α) (κ : Type*) [Fintype κ]
    {ℱ ℱ₀ : Set (α → EuclideanSpace ℝ ι)} (hsub : ℱ₀ ⊆ ℱ) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, ‖f z‖ ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ ι, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    multivariatePopulationRademacherComplexity κ P ℱ =
      multivariatePopulationRademacherComplexity κ P ℱ₀ := by
  simp_rw [multivariatePopulationRademacherComplexity_def,
    multivariateEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense]

end PointwiseSeparableVec

/-! ### 4. Maurer (2016) Vector Contraction Inequality -/

section VectorContraction

/-- **Maurer vector contraction inequality** (finite-set Euclidean form with sharp factor
`√2 * L`), derived from `expect_sup'_sum_rademacher_vec_lipschitz_le`. -/
theorem expect_sup'_sum_rademacher_vector_lipschitz_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    {S : Finset (κ → EuclideanSpace ℝ ι)} (hS : S.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (φ : κ → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * ‖a - b‖) :
    let _ := Classical.decEq κ; let _ := Classical.decEq ι
    (𝔼 ε : κ → ℤˣ, S.sup' hS fun v ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (v i)) ≤
      √2 * L * 𝔼 σ : κ → ι → ℤˣ, S.sup' hS fun v ↦ ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v i j := by
  classical
  -- Step 1: Transfer `S ⊆ κ → EuclideanSpace ℝ ι` to `T ⊆ κ → ι → ℝ` via coordinate projection.
  let toRaw : (κ → EuclideanSpace ℝ ι) → (κ → ι → ℝ) := fun v i j ↦ v i j
  let T : Finset (κ → ι → ℝ) := S.image toRaw
  have hT : T.Nonempty := hS.image toRaw
  let ψ : κ → (ι → ℝ) → ℝ := fun i u ↦ φ i (WithLp.toLp 2 u)
  have hψ : ∀ i u v, |ψ i u - ψ i v| ≤ L * ‖WithLp.toLp 2 (u - v)‖ := fun i u v ↦ by
    simpa only [ψ, WithLp.toLp_sub] using hφ i (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  -- Step 2: Apply finite-set vector contraction on `T` and re-index `κ × ι ≃ κ → ι`.
  have hbase := expect_sup'_sum_rademacher_vec_lipschitz_le hT hL ψ hψ
  have hlhs : (𝔼 ε : κ → ℤˣ, T.sup' hT fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * ψ i (t i)) =
      𝔼 ε : κ → ℤˣ, S.sup' hS fun v ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (v i) :=
    Finset.expect_congr rfl fun ε _ ↦ Finset.sup'_image (f := toRaw) (s := S) hT
      (g := fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * ψ i (t i))
  have hrhs : (𝔼 σ : κ × ι → ℤˣ, T.sup' hT fun t ↦
        ∑ i : κ, ∑ j : ι, ((σ (i, j) : ℤ) : ℝ) * t i j) =
      𝔼 σ : κ → ι → ℤˣ, S.sup' hS fun v ↦ ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v i j := by
    refine Fintype.expect_equiv (Equiv.curry κ ι ℤˣ) _ _ fun σ ↦ ?_
    exact Finset.sup'_image (f := toRaw) (s := S) hT
      (g := fun t ↦ ∑ i : κ, ∑ j : ι, ((σ (i, j) : ℤ) : ℝ) * t i j)
  simpa only [hlhs, hrhs] using hbase

/-- **Maurer vector contraction inequality** (empirical form with sharp factor `√2 * L`). -/
theorem empiricalRademacherComplexity_comp_vector_lipschitz_le {α κ ι : Type*}
    [Fintype κ] [Fintype ι] {ℱ : Set (α → EuclideanSpace ℝ ι)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C) {L : ℝ} (hL : 0 ≤ L)
    (φ : α → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ a u v, |φ a u - φ a v| ≤ L * ‖u - v‖) :
    empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      √2 * L * multivariateEmpiricalRademacherComplexity ℱ x := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  -- Step 1: For any `η > 0`, select `η`-near-optimal members `f ε ∈ ℱ` for each sign vector `ε`.
  let Φ (f : α → EuclideanSpace ℝ ι) (a : α) : ℝ := φ a (f a)
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ f ∈ ℱ, sSup ((fun g : α → ℝ ↦
      (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)) '' (Φ '' ℱ)) - η <
      (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * φ (x i) (f (x i)) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hℱ.image Φ).image _) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  -- Step 2: Bound the empirical complexity via the finite sample image `S` and finite-set Maurer.
  let S : Finset (κ → EuclideanSpace ℝ ι) := Finset.univ.image fun δ i ↦ f δ (x i)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hlhs : empiricalRademacherComplexity (Φ '' ℱ) x - η ≤ (Fintype.card κ : ℝ)⁻¹ *
      𝔼 ε : κ → ℤˣ, S.sup' hS fun v ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ (x i) (v i) := by
    rw [empiricalRademacherComplexity_def, ← Finset.expect_const (s := (Finset.univ :
      Finset (κ → ℤˣ))) Finset.univ_nonempty η, ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    rw [Finset.mul₀_sup' hnn _ S hS]
    have hmem : (fun i ↦ f ε (x i)) ∈ S := Finset.mem_image.mpr ⟨ε, Finset.mem_univ ε, rfl⟩
    exact Finset.le_sup' (fun v : κ → EuclideanSpace ℝ ι ↦ (Fintype.card κ : ℝ)⁻¹ *
      ∑ i, ((ε i : ℤ) : ℝ) * φ (x i) (v i)) hmem
  -- Step 3: Compare the finite-set multivariate RHS against the empirical complexity.
  have hrhs : (Fintype.card κ : ℝ)⁻¹ * (𝔼 σ : κ → ι → ℤˣ, S.sup' hS fun v ↦
        ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * v i j) ≤ multivariateEmpiricalRademacherComplexity ℱ x := by
    rw [mEmpRad_eq, Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ S hS]
    refine (Finset.sup'_le_iff hS _).mpr fun v hv ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hv
    exact le_csSup (bdd_mradPair hbdd σ) (mem_image_of_mem _ (hf_mem δ))
  have hmid := (mul_le_mul_of_nonneg_left (expect_sup'_sum_rademacher_vector_lipschitz_le
    hS hL (fun i u ↦ φ (x i) u) (fun i ↦ hφ (x i))) hnn).trans_eq (mul_left_comm _ (√2 * L) _)
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs
    (mul_nonneg (Real.sqrt_nonneg _) hL)))]

private lemma measurable_caratheodory {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {φ : α → EuclideanSpace ℝ ι → ℝ} (hφ_meas : ∀ u, Measurable (fun a ↦ φ a u))
    (hφ_cont : ∀ a, Continuous (φ a)) {f : α → EuclideanSpace ℝ ι} (hf : Measurable f) :
    Measurable (fun a ↦ φ a (f a)) := by
  let s := hf.stronglyMeasurable.approx
  have hs_meas : ∀ n : ℕ, Measurable (fun a ↦ φ a (s n a)) := fun n ↦ by
    have hsn : (fun a ↦ φ a (s n a)) = fun a ↦ ∑ u ∈ (s n).range,
        (s n ⁻¹' {u}).indicator (fun b ↦ φ b u) a := by
      ext a
      rw [Finset.sum_eq_single_of_mem (s n a) ((s n).mem_range_self a)
        fun u _ hne ↦ by simp [Set.indicator_of_notMem, Ne.symm hne]]
      simp
    rw [hsn]
    exact Finset.measurable_sum _ fun u _ ↦
      (hφ_meas u).indicator ((s n).measurable (measurableSet_singleton u))
  exact measurable_of_tendsto_metrizable hs_meas (tendsto_pi_nhds.mpr fun a ↦
    (hφ_cont a).continuousAt.tendsto.comp (hf.stronglyMeasurable.tendsto_approx a))

/-- **Maurer vector contraction inequality** (population form with sharp factor `√2 * L`). -/
theorem populationRademacherComplexity_comp_vector_lipschitz_le {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (κ : Type*) [Fintype κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → EuclideanSpace ℝ ι)} (hsep : HasCountablePointwiseDenseVec ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ a : α, ‖f a‖ ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (φ : α → EuclideanSpace ℝ ι → ℝ)
    (hφ_meas : ∀ u, Measurable (fun a ↦ φ a u))
    (hφ_lip : ∀ a u v, |φ a u - φ a v| ≤ L * ‖u - v‖) :
    populationRademacherComplexity κ P ((fun f a ↦ φ a (f a)) '' ℱ) ≤
      √2 * L * multivariatePopulationRademacherComplexity κ P ℱ := by
  -- Step 1: Center `φ₀ a u := φ a u - φ a 0` without changing empirical or population complexity.
  obtain ⟨C, hC_bdd⟩ := hbdd
  let φ₀ : α → EuclideanSpace ℝ ι → ℝ := fun a u ↦ φ a u - φ a 0
  have hφ₀_lip : ∀ a u v, |φ₀ a u - φ₀ a v| ≤ L * ‖u - v‖ := fun a u v ↦ by
    simpa [φ₀, sub_sub_sub_cancel_right] using hφ_lip a u v
  have hφ₀_cont : ∀ a, Continuous (φ₀ a) := fun a ↦
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact hφ₀_lip a u v).continuous
  have hφ₀_bdd : ∀ f ∈ ℱ, ∀ a : α, |φ₀ a (f a)| ≤ L * max C 0 := fun f hf a ↦ by
    have h0 := hφ_lip a (f a) 0
    rw [sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left ((hC_bdd f hf a).trans (le_max_left C 0)) hL)
  let 𝒢 : Set (α → ℝ) := (fun f a ↦ φ₀ a (f a)) '' ℱ
  have hpop_eq : populationRademacherComplexity κ P ((fun f a ↦ φ a (f a)) '' ℱ) =
      populationRademacherComplexity κ P 𝒢 := by
    refine congrArg (fun g : (κ → α) → ℝ ↦ ∫ x, g x ∂Measure.pi fun _ ↦ P) (funext fun x ↦ ?_)
    rw [show ((fun f a ↦ φ a (f a)) '' ℱ) = (· + fun a ↦ φ a 0) '' 𝒢 by
      dsimp only [𝒢]; rw [← image_comp]; congr 1; ext f a; simp [φ₀]]
    exact empiricalRademacherComplexity_translate
      ⟨L * max C 0, by rintro _ ⟨f, hf, rfl⟩ i; exact hφ₀_bdd f hf (x i)⟩ _
  -- Step 2: Reduce both complexities to a countable pointwise-dense subclass `ℱ₀ ⊆ ℱ`.
  rw [hpop_eq]
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let 𝒢₀ : Set (α → ℝ) := (fun f a ↦ φ₀ a (f a)) '' ℱ₀
  have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ L * max C 0 := by
    rintro _ ⟨f, hf, rfl⟩
    exact hφ₀_bdd f hf
  have h𝒢_dense : ∀ g ∈ 𝒢, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ 𝒢₀) ∧
      ∀ a, Tendsto (fun k ↦ u k a) atTop (𝓝 (g a)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    exact ⟨fun k a ↦ φ₀ a (u k a), fun k ↦ mem_image_of_mem _ (hu k),
      fun a ↦ (hφ₀_cont a).continuousAt.tendsto.comp (hu_lim a)⟩
  -- Step 3: Establish integrability on the countable subclass and integrate the empirical bound.
  rw [populationRademacherComplexity_eq_of_pointwiseDense P κ (image_mono hsub) h𝒢_bdd h𝒢_dense,
    multivariatePopulationRademacherComplexity_eq_of_pointwiseDense P κ hsub hC_bdd hlim,
    populationRademacherComplexity_def, multivariatePopulationRademacherComplexity_def,
    ← integral_const_mul]
  refine integral_mono (integrable_empiricalRademacherComplexity_of_bdd P (hcnt.image _) (by
      rintro _ ⟨f, hf, rfl⟩
      exact measurable_caratheodory (fun u ↦ (hφ_meas u).sub (hφ_meas 0))
        hφ₀_cont (hmeas f (hsub hf))) (mul_nonneg hL (le_max_right C 0))
      fun g hg ↦ h𝒢_bdd g (image_mono hsub hg))
    ((integrable_multivariateEmpiricalRademacherComplexity_of_bdd P hcnt
      (fun f hf ↦ hmeas f (hsub hf)) (le_max_right C 0) fun f hf a ↦
        (hC_bdd f (hsub hf) a).trans (le_max_left C 0)).const_mul (√2 * L))
    fun x ↦ empiricalRademacherComplexity_comp_vector_lipschitz_le
      ⟨max C 0, fun f hf i ↦ (hC_bdd f (hsub hf) (x i)).trans (le_max_left C 0)⟩
      hL φ₀ hφ₀_lip

end VectorContraction

/-! ### 5. Nontrivial Separation, Strict Contraction, and Sharpness Witnesses -/

section Witnesses

private lemma expect_units_pair (g : ℤˣ × ℤˣ → ℝ) :
    (𝔼 p : ℤˣ × ℤˣ, g p) = (g (1, 1) + g (1, -1) + g (-1, 1) + g (-1, -1)) / 4 := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.univ_product_univ, Finset.sum_product,
    show Fintype.card (ℤˣ × ℤˣ) = 4 by decide, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  norm_num
  ring

private lemma expect_fin_two_units_abs_sum [DecidableEq (Fin 2)] :
    (𝔼 ε : Fin 2 → ℤˣ, |(2 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) + ((ε 1 : ℤ) : ℝ))|) = 1 / 2 := by
  let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) := (finTwoArrowEquiv ℤˣ).symm
  rw [← Fintype.expect_equiv e (fun p ↦ |(2 : ℝ)⁻¹ * (((e p 0 : ℤ) : ℝ) + ((e p 1 : ℤ) : ℝ))|)
    _ (fun _ ↦ rfl), expect_units_pair]
  simp only [show ∀ a b : ℤˣ, e (a, b) 0 = a from fun _ _ ↦ rfl,
    show ∀ a b : ℤˣ, e (a, b) 1 = b from fun _ _ ↦ rfl,
    Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  norm_num

private lemma multirad_finTwo_pair :
    let v₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    multivariateRademacherComplexity ({-v₁, v₁} : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))) =
      1 / 2 := by
  dsimp only
  let v₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let _ := Classical.decEq (Fin 2)
  rw [multivariateRademacherComplexity_def]
  let e : (Fin 2 → ℤˣ) × (Fin 2 → ℤˣ) ≃ (Fin 2 → Fin 2 → ℤˣ) :=
    { toFun := fun p i j ↦ if j = 0 then p.1 i else p.2 i
      invFun := fun σ ↦ (fun i ↦ σ i 0, fun i ↦ σ i 1)
      left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
      right_inv := fun σ ↦ by ext i j; fin_cases j <;> simp }
  rw [← Fintype.expect_equiv e (fun p ↦ sSup (mradPair (e p) '' {-v₁, v₁})) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  have hpt : ∀ a b : Fin 2 → ℤˣ, sSup (mradPair (e (a, b)) '' {-v₁, v₁}) =
      |(2 : ℝ)⁻¹ * (((a 0 : ℤ) : ℝ) + ((a 1 : ℤ) : ℝ))| := fun a b ↦ by
    have hval : mradPair (e (a, b)) v₁ = (2 : ℝ)⁻¹ * (((a 0 : ℤ) : ℝ) + ((a 1 : ℤ) : ℝ)) := by
      simp [mradPair, e, v₁, Fin.sum_univ_two]
    have hneg : mradPair (e (a, b)) (-v₁) = -mradPair (e (a, b)) v₁ := by
      rw [← neg_one_smul ℝ v₁, mradPair_smul]
      ring
    rw [image_pair, sSup_pair, hneg, hval, max_comm, abs_eq_max_neg]
  simp_rw [hpt, Finset.expect_const Finset.univ_nonempty]
  exact expect_fin_two_units_abs_sum

/-- Nontrivial positive and zero separation witness for `multivariateRademacherComplexity`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_multivariateRademacherComplexity_pos_and_zero :
    ∃ Tpos Tzero : Set (Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Tpos.Nonempty ∧ Bornology.IsBounded Tpos ∧ 0 < multivariateRademacherComplexity Tpos ∧
        Tzero.Nonempty ∧ Bornology.IsBounded Tzero ∧ multivariateRademacherComplexity Tzero = 0 :=
  let v₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  ⟨{-v₁, v₁}, {0}, ⟨-v₁, mem_insert _ _⟩, ((finite_singleton _).insert _).isBounded,
    by rw [multirad_finTwo_pair]; norm_num, singleton_nonempty 0,
    (finite_singleton 0).isBounded, multivariateRademacherComplexity_singleton 0⟩

private lemma empRad_finOne_norm_pair (u : EuclideanSpace ℝ (Fin 2)) :
    let ℱ : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := {id, 0}
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u
    empiricalRademacherComplexity ((fun f a ↦ ‖f a‖) '' ℱ) x = ‖u‖ / 2 := by
  dsimp only
  let _ := Classical.decEq (Fin 1)
  rw [empiricalRademacherComplexity_def]
  let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
  let q (s : ℤˣ) : ℝ :=
    sSup ((fun g : EuclideanSpace ℝ (Fin 2) → ℝ ↦
      (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i, ((e s i : ℤ) : ℝ) * g u) ''
        ((fun f a ↦ ‖f a‖) '' {id, 0}))
  have hpt : ∀ s : ℤˣ, q s = max (((s : ℤ) : ℝ) * ‖u‖) 0 := fun s ↦ by
    simp [q, show ∀ t : ℤˣ, e t 0 = t from fun _ ↦ rfl]
  rw [← Fintype.expect_equiv e q _ (fun _ ↦ rfl)]
  simp_rw [hpt]
  rw [Fintype.expect_eq_sum_div_card, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), show Fintype.card ℤˣ = 2 by decide]
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg, one_mul, neg_mul,
    Nat.cast_ofNat]
  rw [max_eq_left (norm_nonneg u), max_eq_right (neg_nonpos.mpr (norm_nonneg u))]
  ring

private lemma multirad_finOne_pair (a b : ℝ) :
    let ℱ : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := {id, 0}
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![a, b]
    multivariateEmpiricalRademacherComplexity ℱ x =
      (max (a + b) 0 + max (a - b) 0 + max (-a + b) 0 + max (-a - b) 0) / 4 := by
  dsimp only
  let _ := Classical.decEq (Fin 1); let _ := Classical.decEq (Fin 2)
  rw [mEmpRad_eq]
  let e : ℤˣ × ℤˣ ≃ (Fin 1 → Fin 2 → ℤˣ) :=
    { toFun := fun p _ j ↦ if j = 0 then p.1 else p.2
      invFun := fun σ ↦ (σ 0 0, σ 0 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun σ ↦ by ext i j; fin_cases i; fin_cases j <;> simp }
  let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![a, b]
  let q (p : ℤˣ × ℤˣ) : ℝ := sSup ((fun f ↦ mradPair (e p) (f ∘ x)) '' {id, 0})
  have hpt : ∀ p : ℤˣ × ℤˣ, q p = max (((p.1 : ℤ) : ℝ) * a + ((p.2 : ℤ) : ℝ) * b) 0 :=
    fun p ↦ by simp [q, mradPair, e, x, Fin.sum_univ_two]
  rw [← Fintype.expect_equiv e q _ (fun _ ↦ rfl)]
  simp_rw [hpt]
  rw [expect_units_pair]
  dsimp only
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_mul, ← sub_eq_add_neg]

/-- Strict vector-contraction witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_strict_vector_lipschitz_contraction :
    ∃ (ℱ : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (x : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      ℱ.Nonempty ∧ (∃ C, ∀ f ∈ ℱ, ∀ i, ‖f (x i)‖ ≤ C) ∧
        (∀ a u v, |φ a u - φ a v| ≤ 1 * ‖u - v‖) ∧
        0 < empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ∧
        empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x <
          √2 * 1 * multivariateEmpiricalRademacherComplexity ℱ x := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.norm_eq]
  refine ⟨{id, 0}, fun _ ↦ u, fun _ v ↦ ‖v‖, ⟨id, mem_insert _ _⟩,
    ⟨1, by rintro f (rfl | rfl) _ <;> simp [hu]⟩,
    fun _ v w ↦ by rw [one_mul]; exact abs_norm_sub_norm_le v w,
    by rw [empRad_finOne_norm_pair, hu]; norm_num, ?_⟩
  rw [empRad_finOne_norm_pair, multirad_finOne_pair 1 0, hu]
  norm_num
  linarith [(sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp (by norm_num)]

/-- Sharp `[Nontrivial]` equality witness for Maurer's bound on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_sharp_vector_lipschitz_contraction :
    ∃ (ℱ : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (x : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      ℱ.Nonempty ∧ (∃ C, ∀ f ∈ ℱ, ∀ i, ‖f (x i)‖ ≤ C) ∧
        (∀ a u v, |φ a u - φ a v| ≤ 1 * ‖u - v‖) ∧
        0 < empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ∧
        empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x =
          √2 * 1 * multivariateEmpiricalRademacherComplexity ℱ x := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hu : ‖u‖ = √2 := by
    simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  refine ⟨{id, 0}, fun _ ↦ u, fun _ v ↦ ‖v‖, ⟨id, mem_insert _ _⟩,
    ⟨√2, by rintro f (rfl | rfl) _ <;> simp [hu, Real.sqrt_nonneg]⟩,
    fun _ v w ↦ by rw [one_mul]; exact abs_norm_sub_norm_le v w,
    by rw [empRad_finOne_norm_pair, hu]; positivity,
    by rw [empRad_finOne_norm_pair, hu, multirad_finOne_pair 1 1]; norm_num; ring⟩

end Witnesses

end ProbabilityTheory
