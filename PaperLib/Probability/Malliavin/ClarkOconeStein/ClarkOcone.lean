module

public import PaperLib.Probability.Malliavin.ClarkOconeStein.Basic

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Discrete-Coordinate Clark–Ocone Representation and Predictable Covariance Identities

This module develops parametric differentiation of the coordinate prefix projection `P_k`,
predictable coordinate covariance identities for martingale increments `Δ_k F`, action of
`P_k` on multivariate Hermite polynomials, the telescoping martingale decomposition, and the
exact pointwise discrete-coordinate Clark–Ocone representation for squarefree Hermite
combinations on `(Fin d → ℝ, γ^d)`.

## Main declarations

* `ProbabilityTheory.integral_coordMartingaleInc_update_mul_self`,
  `ProbabilityTheory.integral_coordMartingaleInc_mul_eval`,
  `ProbabilityTheory.integral_coordMartingaleInc_mul_coordPrefixProj_coordPartial_mul_eval`:
  predictable coordinate covariance identities for admissible observables.
* `ProbabilityTheory.coordPrefixProj_hermitePiFun`,
  `ProbabilityTheory.sum_coordMartingaleInc_eq_sub_integral`,
  `ProbabilityTheory.clarkOcone_eq_of_squarefree`: action of `coordPrefixProj` on multivariate
  Hermite polynomials, telescoping martingale decomposition, and exact pointwise Clark–Ocone
  formula on squarefree Hermite combinations.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section ClarkOcone

private lemma coordPrefixSplice_succ_update {d : ℕ} (k : Fin d) (x w : Fin d → ℝ) (z : ℝ) :
    coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w =
      Function.update (coordPrefixSplice k x w) k z := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hlt1 : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hjk]
    · have hnlt1 : ¬ (j : ℕ) < (k : ℕ) + 1 := by
        have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
        omega
      simp [hlt, hnlt1, hjk]

/-- Integrating `coordPrefixProj (k + 1) H` over the `k`-th coordinate against `N(0, 1)`
recovers `coordPrefixProj k H`. -/
lemma integral_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {H : (Fin d → ℝ) → ℝ}
    (hH : ∀ x, Integrable (fun w ↦ H (coordPrefixSplice k x w)) γ^[Fin d]) (x : Fin d → ℝ) :
    ∫ z, coordPrefixProj ((k : ℕ) + 1) H (Function.update x k z) ∂(gaussianReal 0 1) =
      coordPrefixProj k H x := by
  let g : (Fin d → ℝ) → ℝ := fun w ↦ H (coordPrefixSplice k x w)
  have hg : Integrable g γ^[Fin d] := hH x
  have hup_eq : ∀ w z, H (coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w) =
      g (Function.update w k z) := fun w z ↦ by
    rw [coordPrefixSplice_succ_update]; congr 1; ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hlt : (j : ℕ) < (k : ℕ) <;> simp [hjk, hlt]
  have hmp := TauCeti.measurePreserving_update_prod_pi
    (fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) k
  have hprod_int : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ g (Function.update q.1 k q.2))
      (γ^[Fin d].prod (gaussianReal 0 1)) := hmp.integrable_comp_of_integrable hg
  simp_rw [coordPrefixProj_apply, hup_eq]
  rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
  exact TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hg

/-- Differentiation under the integral sign for `z ↦ coordPrefixProj (k + 1) H (update x k z)`. -/
lemma hasDerivAt_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {H : (Fin d → ℝ) → ℝ}
    (hH_diff : ContDiff ℝ 1 H) (hH_poly : HasPolynomialGrowth H)
    (hdH_poly : HasPolynomialGrowth (coordPartial k H)) (x : Fin d → ℝ) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ coordPrefixProj ((k : ℕ) + 1) H (Function.update x k z))
      (coordPrefixProj ((k : ℕ) + 1) (coordPartial k H) (Function.update x k z₀)) z₀ := by
  rcases (hasPolynomialGrowth_real_iff (coordPartial k H)).mp hdH_poly with ⟨C, m, hC, hb⟩
  let A : ℝ := ‖x‖ + |z₀| + 1
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let bound : (Fin d → ℝ) → ℝ := fun w ↦ C * (1 + 2 ^ (m - 1) * (A ^ m + ‖w‖ ^ m))
  have hint_w : Integrable (fun w : Fin d → ℝ ↦ ‖w‖ ^ m) γ^[Fin d] :=
    integrable_pi_gaussianReal_of_hasPolynomialGrowth (continuous_norm.pow m)
      ⟨1, m, zero_le_one, fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) m)]; linarith⟩
  have hbound_int : Integrable bound γ^[Fin d] :=
    ((integrable_const _).add
      (((integrable_const (A ^ m)).add hint_w).const_mul (2 ^ (m - 1)))).const_mul C
  have hd_eq : ∀ z w, coordPartial k H (coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w) =
      coordPartial k H (Function.update (coordPrefixSplice k x w) k z) := fun z w ↦ by
    rw [coordPrefixSplice_succ_update]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z w ↦ H (Function.update (coordPrefixSplice k x w) k z))
    (F' := fun z w ↦ coordPartial k H (Function.update (coordPrefixSplice k x w) k z))
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp_rw [coordPrefixProj_apply, coordPrefixSplice_succ_update])
    |>.congr_deriv (by simp_rw [coordPrefixProj_apply, hd_eq])
  · exact Eventually.of_forall fun z ↦
      (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1) hH_diff.continuous hH_poly
        (Function.update x k z)).congr (Eventually.of_forall fun w ↦
          congrArg H (coordPrefixSplice_succ_update k x w z)) |>.aestronglyMeasurable
  · exact (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1) hH_diff.continuous hH_poly
      (Function.update x k z₀)).congr (Eventually.of_forall fun w ↦
        congrArg H (coordPrefixSplice_succ_update k x w z₀))
  · exact (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1)
      (by
        have hcp : coordPartial k H = fun y ↦ fderiv ℝ H y (Pi.single k 1) :=
          funext fun _ ↦ (hH_diff.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv
        rw [hcp]; exact (hH_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      hdH_poly (Function.update x k z₀)).congr (Eventually.of_forall fun w ↦
        congrArg (coordPartial k H) (coordPrefixSplice_succ_update k x w z₀))
      |>.aestronglyMeasurable
  · refine ae_of_all _ fun w z hz ↦ ?_
    have hz_lt : |z - z₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hnorm_v : ‖Function.update (coordPrefixSplice k x w) k z‖ ≤ A + ‖w‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Real.norm_eq_abs]
        have : |z| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z z₀]
        dsimp [A]; linarith [norm_nonneg x, norm_nonneg w]
      · simp only [Function.update_of_ne hjk]
        by_cases hlt : (j : ℕ) < (k : ℕ)
        · simpa [hlt] using (norm_le_pi_norm x j).trans
            (by dsimp [A]; linarith [abs_nonneg z₀, norm_nonneg w])
        · simpa [hlt] using (norm_le_pi_norm w j).trans
            (by dsimp [A]; linarith [norm_nonneg x, abs_nonneg z₀])
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hnorm_v m).trans
      (add_pow_le hA0 (norm_nonneg w) m)
    rw [Real.norm_eq_abs]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · refine ae_of_all _ fun w z _ ↦ ?_
    have hd := (hH_diff.differentiable one_ne_zero).comp
      (differentiable_update_coord (coordPrefixSplice k x w) k) z
    refine hd.hasDerivAt.congr_deriv ?_
    have hcp := coordPartial_eq_deriv_update k H (Function.update (coordPrefixSplice k x w) k z)
    simp only [Function.update_self, Function.update_idem] at hcp
    exact hcp.symm

/-- Restricting a polynomial-growth function on `Fin d → ℝ` to a single coordinate slice
`z ↦ G (Function.update x k z)` preserves polynomial growth. -/
lemma hasPolynomialGrowth_comp_update {d : ℕ} (k : Fin d) {G : (Fin d → ℝ) → ℝ}
    (hG : HasPolynomialGrowth G) (x : Fin d → ℝ) :
    HasPolynomialGrowth (fun z : ℝ ↦ G (Function.update x k z)) := by
  rcases (hasPolynomialGrowth_real_iff G).mp hG with ⟨C, m, hC, hb⟩
  rw [hasPolynomialGrowth_real_iff]
  refine ⟨C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + 1)), m, by positivity, fun z ↦ ?_⟩
  have hnv : ‖Function.update x k z‖ ≤ ‖x‖ + |z| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    by_cases hjk : j = k
    · subst hjk; simp [norm_nonneg x]
    · simpa [hjk] using (norm_le_pi_norm x j).trans (by linarith [abs_nonneg z])
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) hnv m).trans
    (add_pow_le (norm_nonneg x) (abs_nonneg z) m)
  rw [Real.norm_eq_abs]
  calc |G (Function.update x k z)|
      ≤ C * (1 + ‖Function.update x k z‖ ^ m) := hb _
    _ ≤ C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + |z| ^ m)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + 1)) * (1 + |z| ^ m) := by
        have : 0 ≤ (2 : ℝ) ^ (m - 1) * ‖x‖ ^ m * |z| ^ m := by positivity
        have : 0 ≤ |z| ^ m := pow_nonneg (abs_nonneg z) m
        have : 0 ≤ (2 : ℝ) ^ (m - 1) := by positivity
        nlinarith

/-- Every continuous real function of polynomial growth belongs to `L²(N(0, 1))`. -/
lemma memLp_two_gaussianReal_of_cont_poly {q : ℝ → ℝ}
    (hqc : Continuous q) (hqp : HasPolynomialGrowth q) :
    MemLp q 2 (gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) (0 : Fin 1)
  have hcomp : MemLp (fun v : Fin 1 → ℝ ↦ q (v 0)) 2 γ^[Fin 1] := by
    rcases (hasPolynomialGrowth_real_iff q).mp hqp with ⟨C, m, hC, hb⟩
    refine memLp_two_pi_gaussianReal_of_hasPolynomialGrowth (hqc.comp (continuous_apply 0))
      ⟨C, m, hC, fun v ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hb (v 0)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 0) m) 1) hC)
  have hmap : MemLp q 2 (γ^[Fin 1].map (Function.eval (0 : Fin 1))) :=
    (memLp_map_measure_iff hqc.aestronglyMeasurable
      (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr hcomp
  rwa [hmp.map_eq] at hmap

/-- Every continuous real function of polynomial growth is integrable under `N(0, 1)`. -/
lemma integrable_gaussianReal_of_cont_poly {q : ℝ → ℝ}
    (hqc : Continuous q) (hqp : HasPolynomialGrowth q) :
    Integrable q (gaussianReal 0 1) :=
  (memLp_two_gaussianReal_of_cont_poly hqc hqp).integrable one_le_two

/-- For an admissible observable `F`, the single-coordinate slice
`z ↦ coordPrefixProj (k + 1) F (Function.update x k z)` is `C¹`. -/
lemma contDiff_one_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) (x : Fin d → ℝ) :
    ContDiff ℝ 1 (fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)) := by
  have hd1 := fun z ↦ hasDerivAt_coordPrefixProj_succ_update k
    (hF.contDiff.of_le (by simp)) hF.hasPolynomialGrowth
    (hF.coordPartial_contDiff_and_poly k).2.1 x z
  have hd2 : Differentiable ℝ (fun z ↦
      coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z)) := fun z ↦
    (hasDerivAt_coordPrefixProj_succ_update k
      ((hF.coordPartial_contDiff_and_poly k).1.of_le (by simp))
      (hF.coordPartial_contDiff_and_poly k).2.1
      (hF.coordPartial_contDiff_and_poly k).2.2.2 x z).differentiableAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hd1 z).differentiableAt, ?_⟩
  rw [show deriv (fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)) =
      fun z ↦ coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z) from
    funext fun z ↦ (hd1 z).deriv]
  exact hd2.continuous

/-- Conditional covariance in coordinate `k` for admissible observables:
`∫ z, Δ_k F(x[k ↦ z]) * z dγ(z) = (P_k (∂_k F))(x)`. -/
theorem integral_coordMartingaleInc_update_mul_self {d : ℕ} (k : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) (x : Fin d → ℝ) :
    ∫ z, coordMartingaleInc k F (Function.update x k z) * z ∂(gaussianReal 0 1) =
      coordPrefixProj k (coordPartial k F) x := by
  let g : ℝ → ℝ := fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)
  let c : ℝ := coordPrefixProj k F x
  have hinc : ∀ z, coordMartingaleInc k F (Function.update x k z) = g z - c := fun z ↦ by
    rw [coordMartingaleInc_apply, coordPrefixProj_congr_prefix
      (fun j hj ↦ Function.update_of_ne (Fin.ne_of_lt hj) z x) F]
  have hd : ∀ z, HasDerivAt (fun u ↦ g u - c)
      (coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z)) z := fun z ↦
    (hasDerivAt_coordPrefixProj_succ_update k (hF.contDiff.of_le (by simp))
      hF.hasPolynomialGrowth (hF.coordPartial_contDiff_and_poly k).2.1 x z).sub_const c
  have hderiv_eq : deriv (fun u ↦ g u - c) =
      fun z ↦ coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z) :=
    funext fun z ↦ (hd z).deriv
  have hg_c1 : ContDiff ℝ 1 (fun u ↦ g u - c) :=
    (contDiff_one_coordPrefixProj_succ_update k hF x).sub contDiff_const
  have hg_poly : HasPolynomialGrowth (fun z ↦ g z - c) :=
    (hasPolynomialGrowth_comp_update k
      (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1) hF.contDiff.continuous
        hF.hasPolynomialGrowth) x).sub (hasPolynomialGrowth_const c)
  have hdg_poly : HasPolynomialGrowth (deriv (fun u ↦ g u - c)) := by
    rw [hderiv_eq]
    exact hasPolynomialGrowth_comp_update k
      (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1)
        (hF.coordPartial_contDiff_and_poly k).1.continuous
        (hF.coordPartial_contDiff_and_poly k).2.1) x
  have hid_poly : HasPolynomialGrowth (fun z : ℝ ↦ z) := ⟨1, 1, zero_le_one, fun z ↦ by simp⟩
  have hzg_poly : HasPolynomialGrowth (fun z : ℝ ↦ z * (g z - c)) := hid_poly.mul hg_poly
  simp_rw [hinc, mul_comm _ (_ : ℝ)]
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal (fun u ↦ g u - c)
    (hg_c1.differentiable one_ne_zero)
    (integrable_gaussianReal_of_cont_poly (continuous_id.mul hg_c1.continuous) hzg_poly)
    (integrable_gaussianReal_of_cont_poly (hg_c1.continuous_deriv le_rfl) hdg_poly), hderiv_eq]
  exact integral_coordPrefixProj_succ_update k (fun y ↦
    integrable_coordPrefixSplice_of_cont_poly k
      (hF.coordPartial_contDiff_and_poly k).1.continuous
      (hF.coordPartial_contDiff_and_poly k).2.1 y) x

/-- Expectation identity `∫ (Δ_k F)(x) x_k dγ^d(x) = ∫ P_k(∂_k F)(x) dγ^d(x)` for admissible `F`. -/
theorem integral_coordMartingaleInc_mul_eval {d : ℕ} (k : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) :
    ∫ x, coordMartingaleInc k F x * x k ∂γ^[Fin d] =
      ∫ x, coordPrefixProj k (coordPartial k F) x ∂γ^[Fin d] := by
  have hxk_lp : MemLp (fun x : Fin d → ℝ ↦ x k) 2 γ^[Fin d] :=
    (isAdmissibleObservable_eval k).memLp_two_pi_gaussianReal
  have hint : Integrable (fun x ↦ coordMartingaleInc k F x * x k) γ^[Fin d] :=
    (memLp_two_coordMartingaleInc k hF.memLp_two_pi_gaussianReal).integrable_mul hxk_lp
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp_rw [Function.update_self]
  exact integral_coordMartingaleInc_update_mul_self k hF x

/-- Predictable covariance identity
`∫ (Δ_k F)(x) P_k(∂_k F)(x) x_k dγ^d(x) = ∫ (P_k(∂_k F)(x))² dγ^d(x)` for admissible `F`. -/
theorem integral_coordMartingaleInc_mul_coordPrefixProj_coordPartial_mul_eval {d : ℕ} (k : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, coordMartingaleInc k F x * coordPrefixProj k (coordPartial k F) x * x k ∂γ^[Fin d] =
      ∫ x, (coordPrefixProj k (coordPartial k F) x) ^ 2 ∂γ^[Fin d] := by
  have hinc_cont : Continuous (coordMartingaleInc k F) :=
    (continuous_coordPrefixProj_of_cont_poly ((k : ℕ) + 1)
      hF.contDiff.continuous hF.hasPolynomialGrowth).sub
      (continuous_coordPrefixProj_of_cont_poly k hF.contDiff.continuous hF.hasPolynomialGrowth)
  have hck_cont : Continuous (coordPrefixProj k (coordPartial k F)) :=
    continuous_coordPrefixProj_of_cont_poly k
      (hF.coordPartial_contDiff_and_poly k).1.continuous
      (hF.coordPartial_contDiff_and_poly k).2.1
  have hinc_poly : HasPolynomialGrowth (coordMartingaleInc k F) :=
    (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1) hF.contDiff.continuous
      hF.hasPolynomialGrowth).sub
      (hasPolynomialGrowth_coordPrefixProj k hF.contDiff.continuous hF.hasPolynomialGrowth)
  have hck_poly : HasPolynomialGrowth (coordPrefixProj k (coordPartial k F)) :=
    hasPolynomialGrowth_coordPrefixProj k
      (hF.coordPartial_contDiff_and_poly k).1.continuous
      (hF.coordPartial_contDiff_and_poly k).2.1
  have hint : Integrable
      (fun x ↦ coordMartingaleInc k F x * coordPrefixProj k (coordPartial k F) x * x k)
      γ^[Fin d] := by
    have hrew_fn : (fun x ↦
          coordMartingaleInc k F x * coordPrefixProj k (coordPartial k F) x * x k) =
        fun x ↦ x k * (coordMartingaleInc k F x * coordPrefixProj k (coordPartial k F) x) := by
      ext x; ring
    rw [hrew_fn]
    exact integrable_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_apply k).mul (hinc_cont.mul hck_cont))
      ((hinc_poly.mul hck_poly).eval_mul k)
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hck_upd : ∀ z, coordPrefixProj k (coordPartial k F) (Function.update x k z) =
      coordPrefixProj k (coordPartial k F) x := fun z ↦
    coordPrefixProj_congr_prefix (fun j hj ↦ Function.update_of_ne (Fin.ne_of_lt hj) z x) _
  have hrew : (fun z : ℝ ↦ coordMartingaleInc k F (Function.update x k z) *
        coordPrefixProj k (coordPartial k F) (Function.update x k z) *
        (Function.update x k z) k) =
      fun z ↦ coordPrefixProj k (coordPartial k F) x *
        (coordMartingaleInc k F (Function.update x k z) * z) := by
    ext z; rw [hck_upd z, Function.update_self]; ring
  rw [hrew, integral_const_mul, integral_coordMartingaleInc_update_mul_self k hF x, sq]

/-- Action of `coordPrefixProj k` on a multivariate Hermite polynomial `hermitePiFun a`: it equals
`hermitePiFun a` when `a` vanishes on `{j | k ≤ j}`, and `0` otherwise. -/
theorem coordPrefixProj_hermitePiFun {d : ℕ} (k : ℕ) (a : Fin d → ℕ) (x : Fin d → ℝ) :
    coordPrefixProj k (hermitePiFun a) x =
      if ∀ j : Fin d, k ≤ (j : ℕ) → a j = 0 then hermitePiFun a x else 0 := by
  split_ifs with hall
  · have heq : ∀ y, hermitePiFun a (coordPrefixSplice k x y) = hermitePiFun a x := fun y ↦ by
      rw [hermitePiFun_apply, hermitePiFun_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · simp [hj]
      · rw [hall j (not_lt.mp hj)]; simp
    simp_rw [coordPrefixProj_apply, heq, integral_const, probReal_univ, one_smul]
  · push Not at hall
    obtain ⟨j₀, hj₀, haj₀⟩ := hall
    have hint : Integrable (fun y ↦ hermitePiFun a (coordPrefixSplice k x y)) γ^[Fin d] :=
      integrable_coordPrefixSplice_of_cont_poly k
        (isAdmissibleObservable_hermitePiFun a).contDiff.continuous
        (isAdmissibleObservable_hermitePiFun a).hasPolynomialGrowth x
    rw [coordPrefixProj_apply,
      ← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) j₀ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Pi.zero_apply]
    have hnlt : ¬ (j₀ : ℕ) < k := not_lt.mpr hj₀
    have hfac : (fun t : ℝ ↦ hermitePiFun a (coordPrefixSplice k x (Function.update y j₀ t))) =
        fun t ↦ ((∏ j ∈ Finset.univ.erase j₀,
            aeval (coordPrefixSplice k x y j) (Polynomial.hermite (a j)) /
              Real.sqrt ((a j).factorial : ℝ)) / Real.sqrt ((a j₀).factorial : ℝ)) *
          aeval t (Polynomial.hermite (a j₀)) := by
      ext t
      rw [hermitePiFun_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hself : coordPrefixSplice k x (Function.update y j₀ t) j₀ = t := by
        simp [hnlt]
      have herase : (∏ j ∈ Finset.univ.erase j₀,
          aeval (coordPrefixSplice k x (Function.update y j₀ t) j) (Polynomial.hermite (a j)) /
            Real.sqrt ((a j).factorial : ℝ)) =
          ∏ j ∈ Finset.univ.erase j₀,
            aeval (coordPrefixSplice k x y j) (Polynomial.hermite (a j)) /
              Real.sqrt ((a j).factorial : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne := Finset.ne_of_mem_erase hj
          by_cases hlt : (j : ℕ) < k <;> simp [hlt, hne]
      rw [hself, herase]; ring
    have horth := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 (a j₀)
    simp only [hermite_zero, map_one, one_mul, ite_eq_right haj₀.symm] at horth
    rw [hfac, integral_const_mul, horth, mul_zero]

private lemma coordMartingaleInc_hermitePiFun_of_squarefree {d : ℕ} (k : Fin d) {a : Fin d → ℕ}
    (ha : a ∈ squarefreeMultiIndices d) (x : Fin d → ℝ) :
    coordMartingaleInc k (hermitePiFun a) x =
      coordPrefixProj k (coordPartial k (hermitePiFun a)) x * x k := by
  have ha_le : ∀ i, a i ≤ 1 := mem_squarefreeMultiIndices_iff.mp ha
  rw [coordMartingaleInc_apply, coordPrefixProj_hermitePiFun, coordPrefixProj_hermitePiFun]
  by_cases hak0 : a k = 0
  · have hcp0 : coordPartial k (hermitePiFun a) = fun _ ↦ 0 := by
      ext y; rw [coordPartial_hermitePiFun, ite_eq_left hak0]
    have hiff : (∀ j : Fin d, (k : ℕ) + 1 ≤ (j : ℕ) → a j = 0) ↔
        (∀ j : Fin d, (k : ℕ) ≤ (j : ℕ) → a j = 0) :=
      ⟨fun h j hj ↦ by
        rcases eq_or_lt_of_le hj with hjk | hlt
        · exact Fin.ext hjk.symm ▸ hak0
        · exact h j hlt,
       fun h j hj ↦ h j (Nat.le_of_succ_le hj)⟩
    rw [hcp0, coordPrefixProj_apply]
    simp only [integral_zero, zero_mul]
    by_cases h1 : ∀ j : Fin d, (k : ℕ) + 1 ≤ (j : ℕ) → a j = 0
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), sub_self]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), sub_self]
  · have hak1 : a k = 1 := by have := ha_le k; omega
    have hcp1 : coordPartial k (hermitePiFun a) = hermitePiFun (Function.update a k 0) := by
      ext y; rw [coordPartial_hermitePiFun, ite_eq_right hak0, hak1]; simp
    have hnot_ge : ¬ (∀ j : Fin d, (k : ℕ) ≤ (j : ℕ) → a j = 0) :=
      fun h ↦ hak0 (h k le_rfl)
    have hiff : (∀ j : Fin d, (k : ℕ) + 1 ≤ (j : ℕ) → a j = 0) ↔
        (∀ j : Fin d, (k : ℕ) ≤ (j : ℕ) → Function.update a k 0 j = 0) :=
      ⟨fun h j hj ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · have hlt : (k : ℕ) + 1 ≤ (j : ℕ) := by
            have := Fin.val_ne_of_ne hjk; omega
          simpa [hjk] using h j hlt,
       fun h j hj ↦ by
        have hjk : j ≠ k := Fin.ne_of_gt hj
        simpa [hjk] using h j (Nat.le_of_succ_le hj)⟩
    rw [hcp1, coordPrefixProj_hermitePiFun, ite_eq_right hnot_ge, sub_zero]
    by_cases h1 : ∀ j : Fin d, (k : ℕ) + 1 ≤ (j : ℕ) → a j = 0
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hermitePiFun_apply, hermitePiFun_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hak1]
      have herase : (∏ j ∈ Finset.univ.erase k,
          aeval (x j) (Polynomial.hermite (Function.update a k 0 j)) /
            Real.sqrt ((Function.update a k 0 j).factorial : ℝ)) =
          ∏ j ∈ Finset.univ.erase k,
            aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase]; simp; ring
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), zero_mul]

/-- Telescoping martingale decomposition `F(x) - ∫ F dγ^d = ∑ k : Fin d, (Δ_k F)(x)`. -/
theorem sum_coordMartingaleInc_eq_sub_integral {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    F x - ∫ y, F y ∂γ^[Fin d] = ∑ k : Fin d, coordMartingaleInc k F x := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ coordMartingaleInc k F x) d]
  simp_rw [coordMartingaleInc_apply]
  rw [Finset.sum_range_sub (fun k ↦ coordPrefixProj k F x) d, coordPrefixProj_self,
    coordPrefixProj_zero]

/-- Pointwise coordinate martingale increment identity `Δ_k F(x) = P_k(∂_k F)(x) * x_k` for
squarefree Hermite combinations `F(x) = ∑ a ∈ squarefreeMultiIndices d, c a * hermitePiFun a x`. -/
lemma coordMartingaleInc_squarefree_sum {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (k : Fin d) (x : Fin d → ℝ) :
    let F : (Fin d → ℝ) → ℝ := fun y ↦ ∑ a ∈ squarefreeMultiIndices d, c a * hermitePiFun a y
    coordMartingaleInc k F x = coordPrefixProj k (coordPartial k F) x * x k := by
  intro F
  have hlin_proj : ∀ (m : ℕ) (g : (Fin d → ℕ) → (Fin d → ℝ) → ℝ),
      (∀ a ∈ squarefreeMultiIndices d, Continuous (g a) ∧ HasPolynomialGrowth (g a)) →
      ∀ z, coordPrefixProj m (fun y ↦ ∑ a ∈ squarefreeMultiIndices d, c a * g a y) z =
        ∑ a ∈ squarefreeMultiIndices d, c a * coordPrefixProj m (g a) z := by
    intro m g hg z
    rw [coordPrefixProj_apply]
    have hint : ∀ a ∈ squarefreeMultiIndices d,
        Integrable (fun y ↦ c a * g a (coordPrefixSplice m z y)) γ^[Fin d] := fun a ha ↦
      (integrable_coordPrefixSplice_of_cont_poly m (hg a ha).1 (hg a ha).2 z).const_mul (c a)
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, coordPrefixProj_apply]
  have hcp_sum : ∀ z : Fin d → ℝ,
      coordPartial k F z =
        ∑ a ∈ squarefreeMultiIndices d, c a * coordPartial k (hermitePiFun a) z := fun z ↦ by
    rw [coordPartial_finsetSum_of_differentiableAt (squarefreeMultiIndices d) k
      (F := fun a y ↦ c a * hermitePiFun a y)
      (fun a _ ↦ (differentiableAt_const (c a)).mul
        ((isAdmissibleObservable_hermitePiFun a).contDiff.differentiable (by simp) z))]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [coordPartial_mul_of_differentiableAt k (differentiableAt_const (c a))
        ((isAdmissibleObservable_hermitePiFun a).contDiff.differentiable (by simp) z),
        coordPartial_const, zero_mul, zero_add]
  have hF_adm : ∀ a ∈ squarefreeMultiIndices d,
      Continuous (hermitePiFun a) ∧ HasPolynomialGrowth (hermitePiFun a) := fun a _ ↦
    ⟨(isAdmissibleObservable_hermitePiFun a).contDiff.continuous,
      (isAdmissibleObservable_hermitePiFun a).hasPolynomialGrowth⟩
  have hdF_adm : ∀ a ∈ squarefreeMultiIndices d,
      Continuous (coordPartial k (hermitePiFun a)) ∧
        HasPolynomialGrowth (coordPartial k (hermitePiFun a)) := fun a _ ↦
    ⟨((isAdmissibleObservable_hermitePiFun a).coordPartial_contDiff_and_poly k).1.continuous,
      ((isAdmissibleObservable_hermitePiFun a).coordPartial_contDiff_and_poly k).2.1⟩
  rw [coordMartingaleInc_apply, hlin_proj ((k : ℕ) + 1) hermitePiFun hF_adm x,
    hlin_proj k hermitePiFun hF_adm x, ← Finset.sum_sub_distrib,
    show coordPartial k F = fun z ↦ ∑ a ∈ squarefreeMultiIndices d,
        c a * coordPartial k (hermitePiFun a) z from funext hcp_sum,
    hlin_proj k _ hdF_adm x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← mul_sub, ← coordMartingaleInc_apply, coordMartingaleInc_hermitePiFun_of_squarefree k ha x,
    mul_assoc]

/-- **Exact pointwise Clark–Ocone formula** for squarefree Hermite combinations
`F(x) = ∑ a ∈ squarefreeMultiIndices d, c a * hermitePiFun a x`. -/
theorem clarkOcone_eq_of_squarefree {d : ℕ} (c : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
    let F : (Fin d → ℝ) → ℝ := fun y ↦ ∑ a ∈ squarefreeMultiIndices d, c a * hermitePiFun a y
    F x = ∫ y, F y ∂γ^[Fin d] + ∑ k : Fin d, coordPrefixProj k (coordPartial k F) x * x k := by
  intro F
  have htel := sum_coordMartingaleInc_eq_sub_integral F x
  have hsum : (∑ k : Fin d, coordMartingaleInc k F x) =
      ∑ k : Fin d, coordPrefixProj k (coordPartial k F) x * x k :=
    Finset.sum_congr rfl fun k _ ↦ coordMartingaleInc_squarefree_sum c k x
  linarith

end ClarkOcone

end ProbabilityTheory
