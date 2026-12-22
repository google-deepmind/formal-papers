/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.GaussianNormMoments
public import PaperLib.Probability.RandomMatrix.GordonMinMax

import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Escape Through a Mesh

Expectation lower bounds for minimal norms of standard Gaussian matrices over subsets of the unit
sphere (`integral_inf'_norm_stdGaussianMatrix_ge`, `integral_sInf_norm_stdGaussianMatrix_ge`) and
Gordon's Escape Through a Mesh concentration theorem (`gordon_escape_through_mesh`) via Gross's
Gaussian logarithmic Sobolev inequality.

## Main declarations

* `ProbabilityTheory.integral_inf'_norm_stdGaussianMatrix_ge`:
  lower bound `a_M - ω(U) ≤ ∫ A, inf_{u ∈ U} ‖A u‖ ∂stdGaussianMatrix M N` for finite nonempty
  subsets `U` of the unit sphere.
* `ProbabilityTheory.integral_sInf_norm_stdGaussianMatrix_ge`:
  extension via finite nets to arbitrary nonempty subsets `S ⊆ Metric.sphere 0 1`.
* `ProbabilityTheory.gordon_escape_through_mesh`,
  `ProbabilityTheory.gordon_escape_through_mesh_ker`:
  Gordon's Escape Through a Mesh tail bound
  `(stdGaussianMatrix M N).real {A | ∃ u ∈ S, ‖A u‖ ≤ t} ≤ exp (-(a_M - ω(S) - t)^2 / 2)`.
* `ProbabilityTheory.gordon_escape_through_mesh_singleton_le`,
  `ProbabilityTheory.gordon_escape_through_mesh_zero_rows`:
  concrete singleton and zero-row boundary cases.

## References

* Hang Zhang, Afshin Abdi, Faramarz Fekri, *Compressive Sensing with a Multiple Convex Sets
  Domain*, arXiv:1901.07512 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory
section GordonEscapeThroughMesh

private def matOfEuclid (M N : ℕ) (g : EuclideanSpace ℝ (Fin M × Fin N)) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ g (i, j)

private lemma norm_matOfEuclid_toEuclideanLin_le {M N : ℕ}
    (g : EuclideanSpace ℝ (Fin M × Fin N)) (u : EuclideanSpace ℝ (Fin N)) :
    ‖(matOfEuclid M N g).toEuclideanLin u‖ ≤ ‖g‖ * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hrow (i : Fin M) :
      ((matOfEuclid M N g).toEuclideanLin u i) ^ 2 ≤
        (∑ j : Fin N, g (i, j) ^ 2) * ∑ j : Fin N, u j ^ 2 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matOfEuclid, Matrix.of_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ g (i, j)) (fun j ↦ u j)
  calc ∑ i : Fin M, ((matOfEuclid M N g).toEuclideanLin u i) ^ 2
      ≤ ∑ i : Fin M, (∑ j : Fin N, g (i, j) ^ 2) * ∑ j : Fin N, u j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin M, ∑ j : Fin N, g (i, j) ^ 2) * ∑ j : Fin N, u j ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ p : Fin M × Fin N, g p ^ 2) * ∑ j : Fin N, u j ^ 2 := by
        rw [Fintype.sum_prod_type]

private lemma norm_toEuclideanLin_le_sum_abs {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    ‖G.toEuclideanLin u‖ ≤ (∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖u‖ := by
  calc ‖G.toEuclideanLin u‖ = √(∑ i : Fin M, |(G *ᵥ u.ofLp) i| ^ 2) := by
        rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ i : Fin M, |(G *ᵥ u.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin M, ∑ j : Fin N, |G i j| * ‖u‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j)
          (abs_nonneg _)
    _ = (∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖u‖ := by simp_rw [← Finset.sum_mul]

private lemma integrable_sum_abs_stdGaussianMatrix (M N : ℕ) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ ∑ i : Fin M, ∑ j : Fin N, |G i j|)
      (stdGaussianMatrix M N) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hmp := (measurePreserving_eval (fun _ : Fin M × Fin N ↦ gaussianReal 0 1) (i, j)).comp
    (measurePreserving_entry_stdGaussianMatrix M N)
  exact (hmp.integrable_comp (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (integrable_abs_gaussianReal 0 1)

private lemma continuous_toEuclideanLin_apply {M N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun G : Matrix (Fin M) (Fin N) ℝ ↦ G.toEuclideanLin u) := by
  have heq : (fun G : Matrix (Fin M) (Fin N) ℝ ↦ G.toEuclideanLin u) =
      fun G ↦ WithLp.toLp 2 fun i : Fin M ↦ ∑ j : Fin N, G i j * u j := rfl
  rw [heq]
  fun_prop

private lemma integrable_inf'_norm_stdGaussianMatrix {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, ‖u‖ = 1) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖)
      (stdGaussianMatrix M N) := by
  refine (integrable_sum_abs_stdGaussianMatrix M N).mono'
    (Continuous.finset_inf'_apply hUne fun u _ ↦
      (continuous_toEuclideanLin_apply u).norm).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  obtain ⟨u₀, hu₀⟩ := hUne
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' ⟨u₀, hu₀⟩ _ fun u _ ↦ norm_nonneg _)]
  calc U.inf' ⟨u₀, hu₀⟩ (fun u ↦ ‖G.toEuclideanLin u‖)
      ≤ ‖G.toEuclideanLin u₀‖ := Finset.inf'_le _ hu₀
    _ ≤ (∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖u₀‖ := norm_toEuclideanLin_le_sum_abs G u₀
    _ = ∑ i : Fin M, ∑ j : Fin N, |G i j| := by rw [hU u₀ hu₀, mul_one]

private lemma integrable_inf'_sup'_inner_stdGaussianMatrix {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪G.toEuclideanLin u.val, v.val⟫)
      (stdGaussianMatrix M N) := by
  have hcont : Continuous (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪G.toEuclideanLin u.val, v.val⟫) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
        (continuous_toEuclideanLin_apply u.val).inner continuous_const
  refine (integrable_sum_abs_stdGaussianMatrix M N).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · refine Finset.le_inf' _ _ fun u _ ↦ le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ v₀))
    have hcs : |⟪G.toEuclideanLin u.val, v₀.val⟫| ≤ ∑ i : Fin M, ∑ j : Fin N, |G i j| := by
      calc |⟪G.toEuclideanLin u.val, v₀.val⟫|
          ≤ ‖G.toEuclideanLin u.val‖ * ‖v₀.val‖ := abs_real_inner_le_norm _ _
        _ ≤ ((∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖u.val‖) * ‖v₀.val‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_sum_abs G u.val) (norm_nonneg _)
        _ = ∑ i : Fin M, ∑ j : Fin N, |G i j| := by
            rw [hU u.val u.property, hV v₀.val v₀.property, mul_one, mul_one]
    linarith [(abs_le.mp hcs).1]
  · refine (Finset.inf'_le _ (Finset.mem_univ u₀)).trans (Finset.sup'_le _ _ fun v _ ↦ ?_)
    calc ⟪G.toEuclideanLin u₀.val, v.val⟫
        ≤ ‖G.toEuclideanLin u₀.val‖ * ‖v.val‖ := real_inner_le_norm _ _
      _ ≤ ((∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖u₀.val‖) * ‖v.val‖ :=
          mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_sum_abs G u₀.val) (norm_nonneg _)
      _ = ∑ i : Fin M, ∑ j : Fin N, |G i j| := by
          rw [hU u₀.val u₀.property, hV v.val v.property, mul_one, mul_one]

private lemma gordon_rhs_inf_sup_shift {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (V : Finset (EuclideanSpace ℝ (Fin M)))
    [Nonempty U] [Nonempty V] (x : (Fin M × Fin N) ⊕ Unit → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ∑ a : (Fin M × Fin N) ⊕ Unit,
          (Sum.elim (fun p ↦ v.val p.1 * u.val p.2) (fun _ ↦ 1) :
            (Fin M × Fin N) ⊕ Unit → ℝ) a * x a) =
      (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫) +
        x (Sum.inr ()) := by
  have heval_sum (u : U) (v : V) :
      (∑ a : (Fin M × Fin N) ⊕ Unit,
        (Sum.elim (fun p ↦ v.val p.1 * u.val p.2) (fun _ ↦ 1) :
          (Fin M × Fin N) ⊕ Unit → ℝ) a * x a) =
        ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫ +
          x (Sum.inr ()) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
      Finset.sum_singleton, one_mul, Fintype.sum_prod_type]
    congr 1
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [heval_sum]
  have hsup (u : U) : (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
      ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫ + x (Sum.inr ())) =
      (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫) +
        x (Sum.inr ()) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun v _ ↦ ?_
      gcongr
      exact Finset.le_sup' (fun v' : V ↦
        ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v'.val⟫) (Finset.mem_univ v)
    · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun v' : V ↦ ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v'.val⟫)
      rw [hv₀]
      exact Finset.le_sup' (fun v' : V ↦
        ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v'.val⟫ + x (Sum.inr ()))
        (Finset.mem_univ v₀)
  simp_rw [hsup]
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : U ↦ Finset.univ.sup' Finset.univ_nonempty fun v' : V ↦
        ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v'.val⟫)
    rw [hu₀]
    exact Finset.inf'_le (fun u : U ↦ (Finset.univ.sup' Finset.univ_nonempty fun v' : V ↦
      ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v'.val⟫) + x (Sum.inr ()))
      (Finset.mem_univ u₀)
  · refine Finset.le_inf' _ _ fun u _ ↦ ?_
    gcongr
    exact Finset.inf'_le (fun u' : U ↦ Finset.univ.sup' Finset.univ_nonempty fun v' : V ↦
      ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u'.val, v'.val⟫) (Finset.mem_univ u)

private lemma gordon_rhs_inf_sup_le_inf {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] (G : Matrix (Fin M) (Fin N) ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ⟪G.toEuclideanLin u.val, v.val⟫) ≤
      U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖ := by
  refine Finset.le_inf' _ _ fun u hu ↦ ?_
  let u₀ : U := ⟨u, hu⟩
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
      ⟪G.toEuclideanLin u₀.val, v.val⟫) ≤ ‖G.toEuclideanLin u₀.val‖ := by
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    calc ⟪G.toEuclideanLin u₀.val, v.val⟫
        ≤ ‖G.toEuclideanLin u₀.val‖ * ‖v.val‖ := real_inner_le_norm _ _
      _ = ‖G.toEuclideanLin u₀.val‖ := by rw [hV v.val v.property, mul_one]
  have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun u' : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪G.toEuclideanLin u'.val, v.val⟫) ≤
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪G.toEuclideanLin u₀.val, v.val⟫ :=
    Finset.inf'_le _ (Finset.mem_univ u₀)
  exact hinf_le.trans hsup_le

private lemma integral_gordon_rhs_le {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    (∫ x, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ∑ a : (Fin M × Fin N) ⊕ Unit,
          (Sum.elim (fun p ↦ v.val p.1 * u.val p.2) (fun _ ↦ 1) :
            (Fin M × Fin N) ⊕ Unit → ℝ) a * x a)
      ∂Measure.pi fun _ : (Fin M × Fin N) ⊕ Unit ↦ gaussianReal 0 1) ≤
    ∫ G : Matrix (Fin M) (Fin N) ℝ,
      (U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖) ∂stdGaussianMatrix M N := by
  let μ₁ := Measure.pi fun _ : (Fin M × Fin N) ⊕ Unit ↦ gaussianReal 0 1
  let μG := Measure.pi fun _ : Fin M × Fin N ↦ gaussianReal 0 1
  let μξ := Measure.pi fun _ : Unit ↦ gaussianReal 0 1
  have hsplit1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin M × Fin N) ⊕ Unit ↦ ℝ)
      μ₁ (μG.prod μξ) :=
    measurePreserving_sumPiEquivProdPi _
  have hmpG : MeasurePreserving
      (fun x : (Fin M × Fin N) ⊕ Unit → ℝ ↦ Matrix.of fun i j ↦ x (Sum.inl (i, j)))
      μ₁ (stdGaussianMatrix M N) := by
    have h1 := (measurePreserving_of_pi_stdGaussianMatrix M N).comp
      (measurePreserving_fst.comp hsplit1)
    have hfun : ((fun z : Fin M × Fin N → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) ∘
        Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin M × Fin N) ⊕ Unit ↦ ℝ)) =
        fun x : (Fin M × Fin N) ⊕ Unit → ℝ ↦ Matrix.of fun i j ↦ x (Sum.inl (i, j)) := by
      ext x i j
      simp [MeasurableEquiv.sumPiEquivProdPi]
    rwa [hfun] at h1
  have hξ0 : ∫ x : (Fin M × Fin N) ⊕ Unit → ℝ, x (Sum.inr ()) ∂μ₁ = 0 := by
    have hmp := measurePreserving_eval
      (fun _ : (Fin M × Fin N) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
    have h := integral_map (μ := μ₁) (f := fun t : ℝ ↦ t)
      hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hmp.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hcont : Continuous (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪G.toEuclideanLin u.val, v.val⟫) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
        (continuous_toEuclideanLin_apply u.val).inner continuous_const
  have hintG := integrable_inf'_sup'_inner_stdGaussianMatrix U hU V hV
  have hmain_int : Integrable (fun x : (Fin M × Fin N) ⊕ Unit → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫) μ₁ :=
    (hmpG.integrable_comp hcont.aestronglyMeasurable).mpr hintG
  have hξ_int : Integrable (fun x : (Fin M × Fin N) ⊕ Unit → ℝ ↦ x (Sum.inr ())) μ₁ := by
    have hmp := measurePreserving_eval
      (fun _ : (Fin M × Fin N) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
    refine (hmp.integrable_comp continuous_id.aestronglyMeasurable).mpr ?_
    exact (integrable_abs_gaussianReal 0 1).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp)
  simp_rw [gordon_rhs_inf_sup_shift U V]
  rw [integral_add hmain_int hξ_int, hξ0, add_zero]
  have hLHS_eq : (∫ x : (Fin M × Fin N) ⊕ Unit → ℝ,
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(Matrix.of fun i j ↦ x (Sum.inl (i, j))).toEuclideanLin u.val, v.val⟫ ∂μ₁) =
      ∫ G : Matrix (Fin M) (Fin N) ℝ,
        Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
            ⟪G.toEuclideanLin u.val, v.val⟫ ∂stdGaussianMatrix M N := by
    rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hLHS_eq]
  exact integral_mono hintG (integrable_inf'_norm_stdGaussianMatrix U hUne hU)
    (gordon_rhs_inf_sup_le_inf U hUne V hV)

private lemma integral_gordon_lhs_ge {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (V : Finset (EuclideanSpace ℝ (Fin M))) (hV : ∀ v ∈ V, ‖v‖ = 1)
    [Nonempty U] [Nonempty V] :
    (∫ g : EuclideanSpace ℝ (Fin M),
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫) ∂stdGaussian _) -
      gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) ≤
    ∫ y, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ∑ b : Fin M ⊕ Fin N,
          (Sum.elim (fun i ↦ v.val i) (fun j ↦ u.val j) : Fin M ⊕ Fin N → ℝ) b * y b)
      ∂Measure.pi fun _ : Fin M ⊕ Fin N ↦ gaussianReal 0 1 := by
  let μ₂ := Measure.pi fun _ : Fin M ⊕ Fin N ↦ gaussianReal 0 1
  let μg := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let μh := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hsplit2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin M ⊕ Fin N ↦ ℝ)
      μ₂ (μg.prod μh) :=
    measurePreserving_sumPiEquivProdPi _
  have heval_sum (y : Fin M ⊕ Fin N → ℝ) (u : U) (v : V) :
      (∑ b : Fin M ⊕ Fin N,
        (Sum.elim (fun i ↦ v.val i) (fun j ↦ u.val j) : Fin M ⊕ Fin N → ℝ) b * y b) =
        ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫ +
          ⟪(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫ := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
  have hinf_sup_split (y : Fin M ⊕ Fin N → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ∑ b : Fin M ⊕ Fin N,
            (Sum.elim (fun i ↦ v.val i) (fun j ↦ u.val j) : Fin M ⊕ Fin N → ℝ) b * y b) =
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) -
          (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) := by
    simp_rw [heval_sum]
    have hsup (u : U) : (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
        ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫ +
          ⟪(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) =
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) +
          ⟪(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫ := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun v _ ↦ ?_
        gcongr
        exact Finset.le_sup' (fun v' : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v'.val⟫) (Finset.mem_univ v)
      · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun v' : V ↦ ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v'.val⟫)
        rw [hv₀]
        exact Finset.le_sup' (fun v' : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v'.val⟫ +
            ⟪(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) (Finset.mem_univ v₀)
    simp_rw [hsup]
    apply le_antisymm
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun u : U ↦ ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫)
      have hle := Finset.inf'_le (fun u : U ↦
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) +
          ⟪(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) (Finset.mem_univ u₀)
      rw [inner_neg_left] at hu₀
      linarith
    · refine Finset.le_inf' _ _ fun u _ ↦ ?_
      have hle := Finset.le_sup' (fun u' : U ↦
        ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u'.val⟫) (Finset.mem_univ u)
      rw [inner_neg_left] at hle
      linarith
  have hmpg : MeasurePreserving
      (fun y : Fin M ⊕ Fin N → ℝ ↦ WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i))
      μ₂ (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
    refine MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ ?_
    have h1 := measurePreserving_fst.comp hsplit2
    have hfun : (Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin M ⊕ Fin N ↦ ℝ)) =
        fun y : Fin M ⊕ Fin N → ℝ ↦ fun i : Fin M ↦ y (Sum.inl i) := by
      ext y i
      simp [MeasurableEquiv.sumPiEquivProdPi]
    rwa [hfun] at h1
  have hmph : MeasurePreserving
      (fun y : Fin M ⊕ Fin N → ℝ ↦ -(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)))
      μ₂ (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    let negIso : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
      { __ := LinearEquiv.neg ℝ
        norm_map' := norm_neg }
    have hneg : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin N) ↦ -z)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      ⟨continuous_neg.measurable, stdGaussian_map negIso⟩
    refine hneg.comp (MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ ?_)
    have h1 := measurePreserving_snd.comp hsplit2
    have hfun : (Prod.snd ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin M ⊕ Fin N ↦ ℝ)) =
        fun y : Fin M ⊕ Fin N → ℝ ↦ fun j : Fin N ↦ y (Sum.inr j) := by
      ext y j
      simp [MeasurableEquiv.sumPiEquivProdPi]
    rwa [hfun] at h1
  have hsupV_cont : Continuous (fun g : EuclideanSpace ℝ (Fin M) ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ continuous_id.inner
      continuous_const
  have hsupU_cont : Continuous (fun h : EuclideanSpace ℝ (Fin N) ↦
      Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ⟪h, u.val⟫) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ ↦ continuous_id.inner
      continuous_const
  have hsupV_int : Integrable (fun g : EuclideanSpace ℝ (Fin M) ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
    refine (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin M))).mono'
      hsupV_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    constructor
    · refine le_trans ?_ (Finset.le_sup' (fun v : V ↦ ⟪g, v.val⟫) (Finset.mem_univ v₀))
      have hcs : |⟪g, v₀.val⟫| ≤ ‖g‖ := by
        simpa [hV v₀.val v₀.property, mul_one] using abs_real_inner_le_norm g v₀.val
      linarith [(abs_le.mp hcs).1]
    · refine Finset.sup'_le _ _ fun v _ ↦ ?_
      simpa [hV v.val v.property, mul_one] using real_inner_le_norm g v.val
  have hsupU_int : Integrable (fun h : EuclideanSpace ℝ (Fin N) ↦
      Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ⟪h, u.val⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    refine (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin N))).mono'
      hsupU_cont.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
    constructor
    · refine le_trans ?_ (Finset.le_sup' (fun u : U ↦ ⟪h, u.val⟫) (Finset.mem_univ u₀))
      have hcs : |⟪h, u₀.val⟫| ≤ ‖h‖ := by
        simpa [hU u₀.val u₀.property, mul_one] using abs_real_inner_le_norm h u₀.val
      linarith [(abs_le.mp hcs).1]
    · refine Finset.sup'_le _ _ fun u _ ↦ ?_
      simpa [hU u.val u.property, mul_one] using real_inner_le_norm h u.val
  have hV_eq : (∫ g : EuclideanSpace ℝ (Fin M),
      (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫) ∂stdGaussian _) =
      ∫ y : Fin M ⊕ Fin N → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) ∂μ₂ := by
    rw [← hmpg.map_eq, integral_map hmpg.measurable.aemeasurable hsupV_cont.aestronglyMeasurable]
  have hU_eq : (∫ h : EuclideanSpace ℝ (Fin N),
      (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ⟪h, u.val⟫) ∂stdGaussian _) =
      ∫ y : Fin M ⊕ Fin N → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) ∂μ₂ := by
    rw [← hmph.map_eq, integral_map hmph.measurable.aemeasurable hsupU_cont.aestronglyMeasurable]
  have hterm2 : (∫ h : EuclideanSpace ℝ (Fin N),
      (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ⟪h, u.val⟫) ∂stdGaussian _) =
      gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [gaussianWidthSet_def]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only
    have himg : ((fun u ↦ ⟪h, u⟫) '' (U : Set (EuclideanSpace ℝ (Fin N)))) =
        (fun u : U ↦ ⟪h, u.val⟫) '' ((Finset.univ : Finset U) : Set U) := by
      ext r; simp
    rw [himg, Finset.sup'_eq_csSup_image]
  change _ ≤ ∫ y, _ ∂μ₂
  simp_rw [hinf_sup_split]
  have hsub_int : (∫ y : Fin M ⊕ Fin N → ℝ,
      ((Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) -
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) ∂μ₂) =
      (∫ y : Fin M ⊕ Fin N → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
          ⟪(WithLp.toLp 2 fun i : Fin M ↦ y (Sum.inl i)), v.val⟫) ∂μ₂) -
      ∫ y : Fin M ⊕ Fin N → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ⟪-(WithLp.toLp 2 fun j : Fin N ↦ y (Sum.inr j)), u.val⟫) ∂μ₂ :=
    integral_sub
      ((hmpg.integrable_comp hsupV_cont.aestronglyMeasurable).mpr hsupV_int)
      ((hmph.integrable_comp hsupU_cont.aestronglyMeasurable).mpr hsupU_int)
  linarith

/-- **Gordon's expected minimum-norm lower bound (finite subsets of the sphere).** For any finite
nonempty subset `U` of the unit sphere in `EuclideanSpace ℝ (Fin N)` and `G ~
  stdGaussianMatrix M N`,
`a_M - ω(U) ≤ ∫ G, inf'_{u ∈ U} ‖G u‖`. -/
theorem integral_inf'_norm_stdGaussianMatrix_ge {M N : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin N))) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, ‖u‖ = 1) :
    (∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) -
        gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) ≤
      ∫ G : Matrix (Fin M) (Fin N) ℝ,
        (U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖) ∂stdGaussianMatrix M N := by
  classical
  by_cases hM : M = 0
  · subst hM
    have ha0 : ∫ g : EuclideanSpace ℝ (Fin 0), ‖g‖ ∂stdGaussian _ = 0 := by
      apply le_antisymm
      · simpa using integral_norm_stdGaussian_fin_le 0
      · exact integral_nonneg fun _ ↦ norm_nonneg _
    have hUbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))) :=
      Metric.isBounded_closedBall.subset fun u hu ↦
        mem_closedBall_zero_iff.mpr (hU u hu).le
    have hw0 : 0 ≤ gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) :=
      gaussianWidthSet_nonneg hUbdd
    have hint0 : 0 ≤ ∫ G : Matrix (Fin 0) (Fin N) ℝ,
        (U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖) ∂stdGaussianMatrix 0 N :=
      integral_nonneg fun _ ↦ Finset.le_inf' hUne _ fun _ _ ↦ norm_nonneg _
    linarith
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hMpos
    have : Nonempty U := hUne.coe_sort
    have hUbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin N))) :=
      Metric.isBounded_closedBall.subset fun u hu ↦
        mem_closedBall_zero_iff.mpr (hU u hu).le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set aM := ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _
    set rhs := ∫ G : Matrix (Fin M) (Fin N) ℝ,
      (U.inf' hUne fun u ↦ ‖G.toEuclideanLin u‖) ∂stdGaussianMatrix M N
    have haM_nonneg : 0 ≤ aM := integral_nonneg fun _ ↦ norm_nonneg _
    have hrhs_nonneg : 0 ≤ rhs :=
      integral_nonneg fun _ ↦ Finset.le_inf' hUne _ fun _ _ ↦ norm_nonneg _
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (aM + rhs + 1))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    let δnn : ℝ≥0 := ⟨δ, hδ0.le⟩
    obtain ⟨V, hVsub, hVcov, _⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin M))
        (η := δnn) (NNReal.coe_ne_zero.mp hδ0.ne')
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hVcov
    have hVne : V.Nonempty := by
      have hv0 : (WithLp.toLp 2 (Pi.single ⟨0, hMpos⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin M)) ∈
          Metric.sphere 0 1 := by
        simp
      obtain ⟨v, hv, _⟩ := Set.mem_iUnion₂.mp (hVcov hv0)
      exact ⟨v, hv⟩
    have : Nonempty V := hVne.coe_sort
    have hVnorm (v : V) : ‖v.val‖ = 1 := by
      simpa [Metric.mem_sphere] using hVsub v.property
    have hnet_norm (w : EuclideanSpace ℝ (Fin M)) :
        (1 - δ) * ‖w‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪w, v.val⟫ := by
      by_cases hw : w = 0
      · subst hw
        obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
        simp only [norm_zero, mul_zero, inner_zero_left]
        exact Finset.le_sup' (fun _ : V ↦ (0 : ℝ)) (Finset.mem_univ v₀)
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hsph : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']
        obtain ⟨v, hvV, hball⟩ := Set.mem_iUnion₂.mp (hVcov hsph)
        have hdist : ‖‖w‖⁻¹ • w - v‖ ≤ δ := by
          change ‖‖w‖⁻¹ • w - v‖ ≤ (δnn : ℝ)
          simpa [dist_eq_norm] using hball
        have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hVsub hvV
        have hsq : ‖‖w‖⁻¹ • w - v‖ ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        have hexp : ‖‖w‖⁻¹ • w - v‖ ^ 2 = 2 - 2 * ⟪‖w‖⁻¹ • w, v⟫ := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
            inv_mul_cancel₀ hw_pos.ne', hv1]
          ring
        rw [hexp] at hsq
        have hinner1 : 1 - δ ≤ ⟪‖w‖⁻¹ • w, v⟫ := by
          nlinarith [sq_nonneg δ]
        have hinner2 : (1 - δ) * ‖w‖ ≤ ⟪w, v⟫ := by
          rw [inner_smul_left, RCLike.conj_to_real] at hinner1
          calc (1 - δ) * ‖w‖ ≤ (‖w‖⁻¹ * ⟪w, v⟫) * ‖w‖ :=
                mul_le_mul_of_nonneg_right hinner1 hw_pos.le
            _ = (‖w‖⁻¹ * ‖w‖) * ⟪w, v⟫ := by ring
            _ = ⟪w, v⟫ := by rw [inv_mul_cancel₀ hw_pos.ne', one_mul]
        exact hinner2.trans
          (Finset.le_sup' (fun v' : V ↦ ⟪w, v'.val⟫) (Finset.mem_univ ⟨v, hvV⟩))
    let A : U → V → (Fin M × Fin N) ⊕ Unit → ℝ := fun u v ↦
      Sum.elim (fun p ↦ v.val p.1 * u.val p.2) (fun _ ↦ 1)
    let B : U → V → Fin M ⊕ Fin N → ℝ := fun u v ↦
      Sum.elim (fun i ↦ v.val i) (fun j ↦ u.val j)
    have hdiag (u : U) (v : V) :
        ∑ a : (Fin M × Fin N) ⊕ Unit, A u v a ^ 2 = ∑ b : Fin M ⊕ Fin N, B u v b ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, one_pow, Fintype.sum_prod_type]
      have h1 : ∑ i : Fin M, ∑ j : Fin N, (v.val i * u.val j) ^ 2 =
          (∑ i : Fin M, v.val i ^ 2) * ∑ j : Fin N, u.val j ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have hv1 : ∑ i : Fin M, v.val i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hVnorm v, one_pow]
      have hu1 : ∑ j : Fin N, u.val j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u.val u.property, one_pow]
      rw [h1, hv1, hu1]; ring
    have hsame (u : U) (v₁ v₂ : V) :
        ∑ b : Fin M ⊕ Fin N, (B u v₁ b - B u v₂ b) ^ 2 ≤
          ∑ a : (Fin M × Fin N) ⊕ Unit, (A u v₁ a - A u v₂ a) ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Fintype.sum_prod_type]
      have h1 : ∑ i : Fin M, ∑ j : Fin N, (v₁.val i * u.val j - v₂.val i * u.val j) ^ 2 =
          (∑ i : Fin M, (v₁.val i - v₂.val i) ^ 2) * ∑ j : Fin N, u.val j ^ 2 := by
        have hterm (i : Fin M) (j : Fin N) :
            (v₁.val i * u.val j - v₂.val i * u.val j) ^ 2 =
              (v₁.val i - v₂.val i) ^ 2 * u.val j ^ 2 := by ring
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hu1 : ∑ j : Fin N, u.val j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u.val u.property, one_pow]
      rw [h1, hu1, mul_one]; simp
    have hdiff (u₁ u₂ : U) (v₁ v₂ : V) (_ : u₁ ≠ u₂) :
        ∑ a : (Fin M × Fin N) ⊕ Unit, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤
          ∑ b : Fin M ⊕ Fin N, (B u₁ v₁ b - B u₂ v₂ b) ^ 2 := by
      simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit,
        Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Fintype.sum_prod_type]
      have hv1 : ∑ i : Fin M, v₁.val i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hVnorm v₁, one_pow]
      have hv2 : ∑ i : Fin M, v₂.val i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hVnorm v₂, one_pow]
      have hu1 : ∑ j : Fin N, u₁.val j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u₁.val u₁.property, one_pow]
      have hu2 : ∑ j : Fin N, u₂.val j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hU u₂.val u₂.property, one_pow]
      have hLHS : ∑ i : Fin M, ∑ j : Fin N, (v₁.val i * u₁.val j - v₂.val i * u₂.val j) ^ 2 =
          2 - 2 * ⟪v₁.val, v₂.val⟫ * ⟪u₁.val, u₂.val⟫ := by
        have hterm (i : Fin M) (j : Fin N) :
            (v₁.val i * u₁.val j - v₂.val i * u₂.val j) ^ 2 =
              v₁.val i ^ 2 * u₁.val j ^ 2 + v₂.val i ^ 2 * u₂.val j ^ 2 -
                2 * (v₁.val i * v₂.val i) * (u₁.val j * u₂.val j) := by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hv1, hv2, hu1, hu2]
        have h2v : ∑ i : Fin M, 2 * (v₁.val i * v₂.val i) =
            2 * ∑ i : Fin M, v₁.val i * v₂.val i := (Finset.mul_sum _ _ _).symm
        have hiv : ∑ i : Fin M, v₁.val i * v₂.val i = ⟪v₁.val, v₂.val⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        have hiu : ∑ j : Fin N, u₁.val j * u₂.val j = ⟪u₁.val, u₂.val⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        rw [h2v, hiv, hiu]; ring
      have hRHS :
          (∑ i : Fin M, (v₁.val i - v₂.val i) ^ 2) + ∑ j : Fin N, (u₁.val j - u₂.val j) ^ 2 =
          4 - 2 * ⟪v₁.val, v₂.val⟫ - 2 * ⟪u₁.val, u₂.val⟫ := by
        have htv (i : Fin M) : (v₁.val i - v₂.val i) ^ 2 = v₁.val i ^ 2 + v₂.val i ^ 2 - 2 * (v₁.val
          i * v₂.val i) := by ring
        have htu (j : Fin N) : (u₁.val j - u₂.val j) ^ 2 = u₁.val j ^ 2 + u₂.val j ^ 2 - 2 * (u₁.val
          j * u₂.val j) := by ring
        simp_rw [htv, htu, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hv1, hv2, hu1, hu2]
        have hiv : ∑ i : Fin M, v₁.val i * v₂.val i = ⟪v₁.val, v₂.val⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
        have hiu : ∑ j : Fin N, u₁.val j * u₂.val j = ⟪u₁.val, u₂.val⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        rw [hiv, hiu]; ring
      rw [hLHS, hRHS]
      have hcv : ⟪v₁.val, v₂.val⟫ ≤ 1 := by
        simpa [hVnorm v₁, hVnorm v₂] using real_inner_le_norm v₁.val v₂.val
      have hcu : ⟪u₁.val, u₂.val⟫ ≤ 1 := by
        simpa [hU u₁.val u₁.property, hU u₂.val u₂.property] using real_inner_le_norm u₁.val u₂.val
      nlinarith
    have hgordon := integral_inf'_sup'_ge_of_gordon_pi_gaussianReal A B hdiag hsame hdiff
    have hVmem : ∀ v ∈ V, ‖v‖ = 1 := fun v hv ↦ hVnorm ⟨v, hv⟩
    have hRHS_le : (∫ x, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
            ∑ a : (Fin M × Fin N) ⊕ Unit, A u v a * x a)
          ∂Measure.pi fun _ : (Fin M × Fin N) ⊕ Unit ↦ gaussianReal 0 1) ≤ rhs :=
      integral_gordon_rhs_le U hUne hU V hVmem
    have hLHS_ge : (1 - δ) * aM - gaussianWidthSet (U : Set (EuclideanSpace ℝ (Fin N))) ≤
        ∫ y, (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
            ∑ b : Fin M ⊕ Fin N, B u v b * y b)
          ∂Measure.pi fun _ : Fin M ⊕ Fin N ↦ gaussianReal 0 1 := by
      have hterm1 : (1 - δ) * aM ≤
          ∫ g : EuclideanSpace ℝ (Fin M),
            (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫) ∂stdGaussian _ := by
        rw [← integral_const_mul]
        refine integral_mono
          ((integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin M))).const_mul _) ?_
          hnet_norm
        have hsupV_cont : Continuous (fun g : EuclideanSpace ℝ (Fin M) ↦
            Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ ⟪g, v.val⟫) :=
          Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ continuous_id.inner
            continuous_const
        refine (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin M))).mono'
          hsupV_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
        constructor
        · refine le_trans ?_ (Finset.le_sup' (fun v : V ↦ ⟪g, v.val⟫) (Finset.mem_univ v₀))
          have hcs : |⟪g, v₀.val⟫| ≤ ‖g‖ := by
            simpa [hVnorm v₀, mul_one] using abs_real_inner_le_norm g v₀.val
          linarith [(abs_le.mp hcs).1]
        · refine Finset.sup'_le _ _ fun v _ ↦ ?_
          simpa [hVnorm v, mul_one] using real_inner_le_norm g v.val
      have h2 := integral_gordon_lhs_ge U hU V hVmem
      linarith
    have hδ_err : δ * aM ≤ ε := by
      have h1 : δ ≤ ε / (aM + rhs + 1) := min_le_right _ _
      calc δ * aM ≤ (ε / (aM + rhs + 1)) * aM := mul_le_mul_of_nonneg_right h1 haM_nonneg
        _ = ε * (aM / (aM + rhs + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := mul_one _
    linarith

private lemma lipschitzWith_sInf_norm_matOfEuclid {M N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    LipschitzWith 1 (fun g : EuclideanSpace ℝ (Fin M × Fin N) ↦
      sInf ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S)) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  have hstep (x y : EuclideanSpace ℝ (Fin M × Fin N)) :
      sInf ((fun u ↦ ‖(matOfEuclid M N x).toEuclideanLin u‖) '' S) ≤
        sInf ((fun u ↦ ‖(matOfEuclid M N y).toEuclideanLin u‖) '' S) + ‖x - y‖ := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hS hu
    have hlin_sub : (matOfEuclid M N x).toEuclideanLin u - (matOfEuclid M N y).toEuclideanLin u =
        (matOfEuclid M N (x - y)).toEuclideanLin u := by
      ext i
      simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matOfEuclid,
        Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    have hdiff_le : ‖(matOfEuclid M N x).toEuclideanLin u‖ -
        ‖(matOfEuclid M N y).toEuclideanLin u‖ ≤ ‖x - y‖ := by
      calc ‖(matOfEuclid M N x).toEuclideanLin u‖ - ‖(matOfEuclid M N y).toEuclideanLin u‖
          ≤ ‖(matOfEuclid M N x).toEuclideanLin u - (matOfEuclid M N y).toEuclideanLin u‖ :=
            norm_sub_norm_le _ _
        _ = ‖(matOfEuclid M N (x - y)).toEuclideanLin u‖ := by rw [hlin_sub]
        _ ≤ ‖x - y‖ * ‖u‖ := norm_matOfEuclid_toEuclideanLin_le (x - y) u
        _ = ‖x - y‖ := by rw [hu1, mul_one]
    have hbdd : BddBelow ((fun u' ↦ ‖(matOfEuclid M N x).toEuclideanLin u'‖) '' S) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    linarith [csInf_le hbdd ⟨u, hu, rfl⟩]
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  constructor
  · have h21 := hstep g₂ g₁
    rw [norm_sub_rev] at h21
    linarith
  · linarith [hstep g₁ g₂]

private lemma integrable_sInf_norm_stdGaussianMatrix {M N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S))
      (stdGaussianMatrix M N) := by
  have hlip := lipschitzWith_sInf_norm_matOfEuclid (M := M) (N := N) hSne hS
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix M N
  have hcomp : (fun g : EuclideanSpace ℝ (Fin M × Fin N) ↦
        sInf ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S)) ∘
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) =
      fun G : Matrix (Fin M) (Fin N) ℝ ↦ sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) := by
    funext G; rfl
  rw [← hcomp]
  refine (hmp.integrable_comp hlip.continuous.aestronglyMeasurable).mpr ?_
  obtain ⟨u₀, hu₀⟩ := hSne
  have hu₀1 : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hS hu₀
  refine (integrable_norm_stdGaussian (E := EuclideanSpace ℝ (Fin M × Fin N))).mono'
    hlip.continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  have hbdd : BddBelow ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hne_img : ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S).Nonempty :=
    ⟨_, ⟨u₀, hu₀, rfl⟩⟩
  have h0 : 0 ≤ sInf ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S) :=
    le_csInf hne_img fun y hy ↦ by obtain ⟨u, _, rfl⟩ := hy; exact norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  calc sInf ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S)
      ≤ ‖(matOfEuclid M N g).toEuclideanLin u₀‖ := csInf_le hbdd (Set.mem_image_of_mem _ hu₀)
    _ ≤ ‖g‖ * ‖u₀‖ := norm_matOfEuclid_toEuclideanLin_le g u₀
    _ = ‖g‖ := by rw [hu₀1, mul_one]

/-- **Gordon's expected minimum-norm lower bound (arbitrary nonempty subsets of the sphere).**
For any nonempty subset `S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1`,
`a_M - ω(S) ≤ ∫ G, sInf ((fun u ↦ ‖G u‖) '' S) ∂stdGaussianMatrix M N`. -/
theorem integral_sInf_norm_stdGaussianMatrix_ge {M N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) - gaussianWidthSet S ≤
      ∫ G : Matrix (Fin M) (Fin N) ℝ,
        sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) ∂stdGaussianMatrix M N := by
  classical
  have hSbdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset fun u hu ↦ by
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hS hu
      exact mem_closedBall_zero_iff.mpr hu1.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Cabs := ∫ G : Matrix (Fin M) (Fin N) ℝ,
    (∑ i : Fin M, ∑ j : Fin N, |G i j|) ∂stdGaussianMatrix M N
  have hCabs_nonneg : 0 ≤ Cabs :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * Cabs + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  let ηnn : ℝ≥0 := ⟨η, hη0.le⟩
  obtain ⟨W, _, hWcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin N))
      (η := ηnn) (NNReal.coe_ne_zero.mp hη0.ne')
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hWcov
  let W_S : Finset (EuclideanSpace ℝ (Fin N)) := W.filter fun w ↦ ∃ u ∈ S, ‖u - w‖ ≤ η
  have hWSne : W_S.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨w, hwW, hball⟩ := Set.mem_iUnion₂.mp (hWcov (hS hu₀))
    refine ⟨w, Finset.mem_filter.mpr ⟨hwW, u₀, hu₀, ?_⟩⟩
    change ‖u₀ - w‖ ≤ (ηnn : ℝ)
    simpa [dist_eq_norm] using hball
  have hw_ex (w : W_S) : ∃ u ∈ S, ‖u - w.val‖ ≤ η := (Finset.mem_filter.mp w.property).2
  let chooseU : W_S → EuclideanSpace ℝ (Fin N) := fun w ↦ Classical.choose (hw_ex w)
  have hchooseU_mem (w : W_S) : chooseU w ∈ S := (Classical.choose_spec (hw_ex w)).1
  have hchooseU_dist (w : W_S) : ‖chooseU w - w.val‖ ≤ η := (Classical.choose_spec (hw_ex w)).2
  let U_S : Finset (EuclideanSpace ℝ (Fin N)) := Finset.univ.image chooseU
  have hUSne : U_S.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hWSne
    exact ⟨chooseU ⟨w₀, hw₀⟩, Finset.mem_image.mpr ⟨⟨w₀, hw₀⟩, Finset.mem_univ _, rfl⟩⟩
  have hUS_sub : (U_S : Set (EuclideanSpace ℝ (Fin N))) ⊆ S := by
    intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact hchooseU_mem w
  have hUS_sph : ∀ u ∈ U_S, ‖u‖ = 1 := fun u hu ↦ by
    simpa [Metric.mem_sphere] using hS (hUS_sub hu)
  have hfin := integral_inf'_norm_stdGaussianMatrix_ge (M := M) U_S hUSne hUS_sph
  have hw_mono : gaussianWidthSet (U_S : Set (EuclideanSpace ℝ (Fin N))) ≤ gaussianWidthSet S :=
    gaussianWidthSet_mono hUS_sub hSbdd
  have hpt (G : Matrix (Fin M) (Fin N) ℝ) :
      (U_S.inf' hUSne fun u ↦ ‖G.toEuclideanLin u‖) ≤
        sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) +
          2 * η * ∑ i : Fin M, ∑ j : Fin N, |G i j| := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (hSne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hwW, hball⟩ := Set.mem_iUnion₂.mp (hWcov (hS hu))
    have huw : ‖u - w‖ ≤ η := by
      change ‖u - w‖ ≤ (ηnn : ℝ)
      simpa [dist_eq_norm] using hball
    have hwWS : w ∈ W_S := Finset.mem_filter.mpr ⟨hwW, u, hu, huw⟩
    let w' : W_S := ⟨w, hwWS⟩
    have hu_close : ‖chooseU w' - u‖ ≤ 2 * η := by
      calc ‖chooseU w' - u‖ = ‖(chooseU w' - w) - (u - w)‖ := by congr 1; abel
        _ ≤ ‖chooseU w' - w‖ + ‖u - w‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add (hchooseU_dist w') huw
        _ = 2 * η := by ring
    have hnorm_diff : ‖G.toEuclideanLin (chooseU w')‖ - ‖G.toEuclideanLin u‖ ≤
        (2 * η) * ∑ i : Fin M, ∑ j : Fin N, |G i j| := by
      calc ‖G.toEuclideanLin (chooseU w')‖ - ‖G.toEuclideanLin u‖
          ≤ ‖G.toEuclideanLin (chooseU w') - G.toEuclideanLin u‖ := norm_sub_norm_le _ _
        _ = ‖G.toEuclideanLin (chooseU w' - u)‖ := by rw [map_sub]
        _ ≤ (∑ i : Fin M, ∑ j : Fin N, |G i j|) * ‖chooseU w' - u‖ :=
            norm_toEuclideanLin_le_sum_abs G (chooseU w' - u)
        _ ≤ (∑ i : Fin M, ∑ j : Fin N, |G i j|) * (2 * η) :=
            mul_le_mul_of_nonneg_left hu_close
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = (2 * η) * ∑ i : Fin M, ∑ j : Fin N, |G i j| := mul_comm _ _
    have hmem_US : chooseU w' ∈ U_S := Finset.mem_image.mpr ⟨w', Finset.mem_univ w', rfl⟩
    linarith [Finset.inf'_le (fun u' : EuclideanSpace ℝ (Fin N) ↦ ‖G.toEuclideanLin u'‖) hmem_US]
  have hint_mono :
      (∫ G : Matrix (Fin M) (Fin N) ℝ,
        (U_S.inf' hUSne fun u ↦ ‖G.toEuclideanLin u‖) ∂stdGaussianMatrix M N) ≤
      (∫ G : Matrix (Fin M) (Fin N) ℝ,
        sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) ∂stdGaussianMatrix M N) + 2 * η * Cabs := by
    calc _ ≤ ∫ G : Matrix (Fin M) (Fin N) ℝ,
          (sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) +
            2 * η * ∑ i : Fin M, ∑ j : Fin N, |G i j|) ∂stdGaussianMatrix M N :=
          integral_mono (integrable_inf'_norm_stdGaussianMatrix U_S hUSne hUS_sph)
            ((integrable_sInf_norm_stdGaussianMatrix hSne hS).add
              ((integrable_sum_abs_stdGaussianMatrix M N).const_mul _)) hpt
      _ = _ := by
          rw [integral_add (integrable_sInf_norm_stdGaussianMatrix hSne hS)
            ((integrable_sum_abs_stdGaussianMatrix M N).const_mul _), integral_const_mul]
  have hη_err : 2 * η * Cabs ≤ ε := by
    have h1 : η ≤ ε / (2 * Cabs + 1) := min_le_right _ _
    calc 2 * η * Cabs ≤ 2 * (ε / (2 * Cabs + 1)) * Cabs := by gcongr
      _ = ε * ((2 * Cabs) / (2 * Cabs + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
      _ = ε := mul_one _
  linarith

/-- **Gordon's Escape Through a Mesh.** For `G ~ stdGaussianMatrix M N`, any nonempty subset
`S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1`, and any threshold `t ≤ a_M - ω(S)`,
`(stdGaussianMatrix M N).real {G | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ t} ≤
  exp (-(a_M - ω(S) - t) ^ 2 / 2)`. -/
theorem gordon_escape_through_mesh {M N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {t : ℝ} (ht : t ≤ (∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) - gaussianWidthSet S) :
    (stdGaussianMatrix M N).real
        {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ t} ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) -
        gaussianWidthSet S - t) ^ 2 / 2) := by
  set aM := ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _
  set wS := gaussianWidthSet S
  set ε : ℝ := aM - wS - t
  have hε : 0 ≤ ε := by dsimp only [ε]; linarith
  let F : EuclideanSpace ℝ (Fin M × Fin N) → ℝ := fun g ↦
    sInf ((fun u ↦ ‖(matOfEuclid M N g).toEuclideanLin u‖) '' S)
  have hlip : LipschitzWith 1 (-F) := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    simp only [Pi.neg_apply, Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul]
    rw [dist_comm g₁ g₂]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_sInf_norm_matOfEuclid (M := M) (N := N) hSne hS).dist_le_mul g₂ g₁
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hε
  simp only [Pi.neg_apply, NNReal.coe_one, one_pow, mul_one] at hconc
  have hmean_neg : ∫ g : EuclideanSpace ℝ (Fin M × Fin N), -F g ∂stdGaussian _ =
      -∫ g : EuclideanSpace ℝ (Fin M × Fin N), F g ∂stdGaussian _ :=
    integral_neg F
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix M N
  have hexp_ge : aM - wS ≤ ∫ g : EuclideanSpace ℝ (Fin M × Fin N), F g ∂stdGaussian _ := by
    have hcomp : F ∘ (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) =
        fun G : Matrix (Fin M) (Fin N) ℝ ↦ sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) := by
      funext G; rfl
    have heq : (∫ g : EuclideanSpace ℝ (Fin M × Fin N), F g ∂stdGaussian _) =
        ∫ G : Matrix (Fin M) (Fin N) ℝ,
          sInf ((fun u ↦ ‖G.toEuclideanLin u‖) '' S) ∂stdGaussianMatrix M N := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (lipschitzWith_sInf_norm_matOfEuclid (M := M) (N := N) hSne
          hS).continuous.aestronglyMeasurable]
      rfl
    rw [heq]
    exact integral_sInf_norm_stdGaussianMatrix_ge hSne hS
  have hsub : {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ t} ⊆
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) ⁻¹'
        {g : EuclideanSpace ℝ (Fin M × Fin N) |
          ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _} := by
    rintro G ⟨u, hu, hGu⟩
    simp only [Set.mem_preimage, Set.mem_ofPred, hmean_neg, sub_neg_eq_add]
    have hbdd : BddBelow ((fun u' ↦ ‖G.toEuclideanLin u'‖) '' S) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    have hFG : F (WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) ≤ t :=
      (csInf_le hbdd ⟨u, hu, rfl⟩).trans hGu
    dsimp only [ε]
    linarith
  have hpre_meas : MeasurableSet
      {g : EuclideanSpace ℝ (Fin M × Fin N) |
        ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _} :=
    isClosed_le continuous_const
      ((lipschitzWith_sInf_norm_matOfEuclid (M := M) (N := N) hSne hS).continuous.neg.sub
        continuous_const) |>.measurableSet
  calc (stdGaussianMatrix M N).real
        {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ t}
      ≤ (stdGaussianMatrix M N).real
          ((fun G : Matrix (Fin M) (Fin N) ℝ ↦
            WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) ⁻¹'
            {g : EuclideanSpace ℝ (Fin M × Fin N) |
              ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _}) :=
        measureReal_mono hsub
    _ = (stdGaussian (EuclideanSpace ℝ (Fin M × Fin N))).real
          {g : EuclideanSpace ℝ (Fin M × Fin N) |
            ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _} := by
        simp only [Measure.real]
        congr 1
        calc stdGaussianMatrix M N
              ((fun G : Matrix (Fin M) (Fin N) ℝ ↦
                WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) ⁻¹'
                {g : EuclideanSpace ℝ (Fin M × Fin N) |
                  ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _})
            = (Measure.map (fun G : Matrix (Fin M) (Fin N) ℝ ↦
                WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) (stdGaussianMatrix M N))
                {g : EuclideanSpace ℝ (Fin M × Fin N) |
                  ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _} :=
              (Measure.map_apply hmp.measurable hpre_meas).symm
          _ = stdGaussian (EuclideanSpace ℝ (Fin M × Fin N))
                {g : EuclideanSpace ℝ (Fin M × Fin N) |
                  ε ≤ -F g - ∫ y : EuclideanSpace ℝ (Fin M × Fin N), -F y ∂stdGaussian _} := by
              rw [hmp.map_eq]
    _ ≤ Real.exp (-ε ^ 2 / 2) := hconc

/-- **Null-space intersection corollary of Gordon's Escape Through a Mesh.** When `ω(S) ≤ a_M`,
`(stdGaussianMatrix M N).real {G | ∃ u ∈ S, G.toEuclideanLin u = 0} ≤ exp (-(a_M - ω(S)) ^
  2 / 2)`. -/
theorem gordon_escape_through_mesh_ker {M N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty)
    (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hω : gaussianWidthSet S ≤ ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) :
    (stdGaussianMatrix M N).real
        {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, G.toEuclideanLin u = 0} ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) -
        gaussianWidthSet S) ^ 2 / 2) := by
  have heq : {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, G.toEuclideanLin u = 0} =
      {G : Matrix (Fin M) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ 0} := by
    ext G; simp
  rw [heq]
  simpa using gordon_escape_through_mesh hSne hS (t := 0) (sub_nonneg.mpr hω)

/-- **Base case (`S = {u₀}`):** for any unit vector `u₀` and `t ≤ a_M`,
`(stdGaussianMatrix M N).real {G | ‖G u₀‖ ≤ t} ≤ exp (-(a_M - t) ^ 2 / 2)`. -/
theorem gordon_escape_through_mesh_singleton_le {M N : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin N)} (hu₀ : ‖u₀‖ = 1)
    {t : ℝ} (ht : t ≤ ∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) :
    (stdGaussianMatrix M N).real {G : Matrix (Fin M) (Fin N) ℝ | ‖G.toEuclideanLin u₀‖ ≤ t} ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin M), ‖g‖ ∂stdGaussian _) - t) ^ 2 / 2) := by
  have hS : ({u₀} : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.sphere 0 1 := by
    intro u hu; simp [Set.mem_singleton_iff.mp hu, hu₀]
  have h := gordon_escape_through_mesh (Set.singleton_nonempty u₀) hS
    (t := t) (by simpa [gaussianWidthSet_singleton] using ht)
  simpa [gaussianWidthSet_singleton] using h

/-- **Boundary case (`M = 0`):** for `0`-row Gaussian matrices and any nonempty `S`,
`(stdGaussianMatrix 0 N).real {G | ∃ u ∈ S, ‖G u‖ ≤ 0} = 1`. -/
theorem gordon_escape_through_mesh_zero_rows {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hSne : S.Nonempty) :
    (stdGaussianMatrix 0 N).real
        {G : Matrix (Fin 0) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ 0} = 1 := by
  obtain ⟨u₀, hu₀⟩ := hSne
  have huniv : {G : Matrix (Fin 0) (Fin N) ℝ | ∃ u ∈ S, ‖G.toEuclideanLin u‖ ≤ 0} = Set.univ := by
    ext G
    simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
    refine ⟨u₀, hu₀, ?_⟩
    have hz : G.toEuclideanLin u₀ = 0 := by ext i; exact Fin.elim0 i
    simp [hz]
  rw [huniv, probReal_univ]

end GordonEscapeThroughMesh

end ProbabilityTheory
