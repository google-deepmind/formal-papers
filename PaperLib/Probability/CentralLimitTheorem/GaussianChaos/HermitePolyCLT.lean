module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PaperLib.Probability.CentralLimitTheorem.GaussianChaos.Contraction
import PaperLib.Probability.CentralLimitTheorem.GaussianChaos.HermiteDiagram
import PaperLib.Probability.CentralLimitTheorem.GaussianChaos.PeelingDecay
import PaperLib.Probability.CentralLimitTheorem.JointCumulant
import PaperLib.Probability.CentralLimitTheorem.LeonovShiryaev
import PaperLib.Probability.Moments.MultivariateCumulant.Basic

/-!
# Cesàro Variance Convergence and Finite Hermite Polynomial Central Limit Theorem

This module proves the Cesàro variance convergence and uniform `L²` partial-sum contraction bound
for rank-`≥ 2` functionals of isotropic stationary Gaussian vector sequences, and the central
limit theorem for finite linear combinations of multivariate Hermite polynomials of total degree
at least `2` under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.summable_abs_cov_and_tendsto_variance_normalized_sum`: lag-covariance
  absolute summability, uniform-in-`N` `L²` partial-sum bound, Cesàro variance convergence, and
  long-run variance nonnegativity for rank-`≥ 2` functionals of isotropic stationary Gaussian
  sequences.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_hermite_poly_clt`: central limit theorem for
  finite linear combinations of multivariate Hermite polynomials of rank `≥ 2`.

## References

* P. Breuer and P. Major, "Central limit theorems for non-linear functionals of Gaussian fields",
  *Journal of Multivariate Analysis* 13(3) (1983), 425–441.
  DOI: `10.1016/0047-259x(83)90019-2`.
* M. A. Arcones, "Limit theorems for nonlinear functionals of a stationary Gaussian sequence of
  vectors", *The Annals of Probability* 22(4) (1994), 2242–2274.
  DOI: `10.1214/aop/1176988503`.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139084659`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lag-Covariance Summability and Cesàro Variance Convergence -/

private lemma strongDual_apply_pi_eq_sum {r : ℕ}
    (L : StrongDual ℝ (Fin r → ℝ)) (x : Fin r → ℝ) :
    L x = ∑ i : Fin r, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma hasGaussianLaw_vec_of_gp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P) (n : ℕ) :
    HasGaussianLaw (Y n) P := by
  classical
  let I : Finset (ℕ × Fin r) := ({n} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin r))
  let L : (I → ℝ) →L[ℝ] (Fin r → ℝ) :=
    { toFun u i := u ⟨(n, i), by simp [I]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact (hgp.hasGaussianLaw I).map_fun L

private lemma hasGaussianLaw_pair_of_gp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P) (m n : ℕ) :
    HasGaussianLaw (fun ω ↦ (Y m ω, Y n ω)) P := by
  classical
  let I : Finset (ℕ × Fin r) := ({m, n} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin r))
  let L : (I → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) :=
    { toFun u := (fun i ↦ u ⟨(m, i), by simp [I]⟩, fun j ↦ u ⟨(n, j), by simp [I]⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (hgp.hasGaussianLaw I).map_fun L

private lemma identDistrib_vec_of_stat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin r), ∫ ω, Y n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) (n : ℕ) :
    IdentDistrib (Y n) (Y 0) P P := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hYn := hasGaussianLaw_vec_of_gp hgp n
  have hY0 := hasGaussianLaw_vec_of_gp hgp 0
  refine ⟨hYn.aemeasurable, hY0.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  have hint : ∀ m : ℕ, ∫ ω, L (Y m ω) ∂P = 0 := fun m ↦ by
    have hm := hasGaussianLaw_vec_of_gp hgp m
    have hexp : (fun ω ↦ L (Y m ω)) = fun ω ↦ ∑ i : Fin r, L (Pi.single i 1) * Y m ω i :=
      funext fun ω ↦ strongDual_apply_pi_eq_sum L (Y m ω)
    rw [hexp, integral_finsetSum _ fun i _ ↦ (hm.eval i).integrable.const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean m i, mul_zero]
  have hvar : ∀ m : ℕ, Var[fun ω ↦ L (Y m ω); P] =
      ∑ i : Fin r, ∑ j : Fin r,
        L (Pi.single i 1) * L (Pi.single j 1) *
          cov[fun ω ↦ Y m ω i, fun ω ↦ Y m ω j; P] := by
    intro m
    have hm := hasGaussianLaw_vec_of_gp hgp m
    rw [← covariance_self (X := fun ω ↦ L (Y m ω))
      (L.continuous.measurable.comp_aemeasurable hm.aemeasurable)]
    have hexp : (fun ω ↦ L (Y m ω)) =
        ∑ i : Fin r, fun ω ↦ L (Pi.single i 1) * Y m ω i := by
      ext ω; rw [Finset.sum_apply, strongDual_apply_pi_eq_sum]
    have hmem : ∀ i : Fin r, MemLp (fun ω ↦ L (Pi.single i 1) * Y m ω i) 2 P :=
      fun i ↦ (hm.eval i).memLp_two.const_mul _
    rw [hexp, covariance_sum_sum hmem hmem]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  rw [hYn.charFunDual_map_eq_fun L, hY0.charFunDual_map_eq_fun L, hint n, hint 0, hvar n, hvar 0]
  congr 1
  have hsum_eq :
      (∑ i : Fin r, ∑ j : Fin r,
        L (Pi.single i 1) * L (Pi.single j 1) * cov[fun ω ↦ Y n ω i, fun ω ↦ Y n ω j; P]) =
      ∑ i : Fin r, ∑ j : Fin r,
        L (Pi.single i 1) * L (Pi.single j 1) * cov[fun ω ↦ Y 0 ω i, fun ω ↦ Y 0 ω j; P] :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have h0 := hstat 0 n i j; rw [Nat.add_zero] at h0; rw [h0]
  rw [hsum_eq]

private lemma identDistrib_pair_of_stat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin r), ∫ ω, Y n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) (k n : ℕ) :
    IdentDistrib (fun ω ↦ (Y (n + k) ω, Y n ω)) (fun ω ↦ (Y k ω, Y 0 ω)) P P := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have h1 := hasGaussianLaw_pair_of_gp hgp (n + k) n
  have h2 := hasGaussianLaw_pair_of_gp hgp k 0
  refine ⟨h1.aemeasurable, h2.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  let a : Fin r → ℝ := fun i ↦ L (Pi.single i 1, 0)
  let b : Fin r → ℝ := fun j ↦ L (0, Pi.single j 1)
  have hL_eq : ∀ u v : Fin r → ℝ,
      L (u, v) = (∑ i : Fin r, a i * u i) + ∑ j : Fin r, b j * v j := by
    intro u v
    have hsplit : (u, v) = (u, 0) + (0, v) := by ext <;> simp
    rw [hsplit, map_add]
    have hu : (u, (0 : Fin r → ℝ)) = ∑ i : Fin r, u i • (Pi.single i 1, 0) := by
      apply Prod.ext
      · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · ext j; simp [Prod.snd_sum]
    have hv : ((0 : Fin r → ℝ), v) = ∑ j : Fin r, v j • (0, Pi.single j 1) := by
      apply Prod.ext
      · ext j; simp [Prod.fst_sum]
      · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hu, hv, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]
  have hint_pair : ∀ m₁ m₂ : ℕ, ∫ ω, L (Y m₁ ω, Y m₂ ω) ∂P = 0 := by
    intro m₁ m₂
    have hm₁ := hasGaussianLaw_vec_of_gp hgp m₁
    have hm₂ := hasGaussianLaw_vec_of_gp hgp m₂
    have hexp : (fun ω ↦ L (Y m₁ ω, Y m₂ ω)) =
        fun ω ↦ (∑ i : Fin r, a i * Y m₁ ω i) + ∑ j : Fin r, b j * Y m₂ ω j :=
      funext fun ω ↦ hL_eq (Y m₁ ω) (Y m₂ ω)
    have hi1 : Integrable (fun ω ↦ ∑ i : Fin r, a i * Y m₁ ω i) P :=
      integrable_finsetSum _ fun i _ ↦ (hm₁.eval i).integrable.const_mul _
    have hi2 : Integrable (fun ω ↦ ∑ j : Fin r, b j * Y m₂ ω j) P :=
      integrable_finsetSum _ fun j _ ↦ (hm₂.eval j).integrable.const_mul _
    rw [hexp, integral_add hi1 hi2,
      integral_finsetSum _ fun i _ ↦ (hm₁.eval i).integrable.const_mul _,
      integral_finsetSum _ fun j _ ↦ (hm₂.eval j).integrable.const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, add_zero]
  have hvar_pair : ∀ m₁ m₂ : ℕ,
      Var[fun ω ↦ L (Y m₁ ω, Y m₂ ω); P] =
        (∑ i : Fin r, ∑ j : Fin r,
          a i * a j * cov[fun ω ↦ Y m₁ ω i, fun ω ↦ Y m₁ ω j; P]) +
        (∑ i : Fin r, ∑ j : Fin r,
          a i * b j * cov[fun ω ↦ Y m₁ ω i, fun ω ↦ Y m₂ ω j; P]) +
        (∑ i : Fin r, ∑ j : Fin r,
          b i * a j * cov[fun ω ↦ Y m₂ ω i, fun ω ↦ Y m₁ ω j; P]) +
        (∑ i : Fin r, ∑ j : Fin r,
          b i * b j * cov[fun ω ↦ Y m₂ ω i, fun ω ↦ Y m₂ ω j; P]) := by
    intro m₁ m₂
    have hm₁ := hasGaussianLaw_vec_of_gp hgp m₁
    have hm₂ := hasGaussianLaw_vec_of_gp hgp m₂
    have hpair := hasGaussianLaw_pair_of_gp hgp m₁ m₂
    rw [← covariance_self (X := fun ω ↦ L (Y m₁ ω, Y m₂ ω))
      (L.continuous.measurable.comp_aemeasurable hpair.aemeasurable)]
    let F₁ : Ω → ℝ := fun ω ↦ ∑ i : Fin r, a i * Y m₁ ω i
    let F₂ : Ω → ℝ := fun ω ↦ ∑ j : Fin r, b j * Y m₂ ω j
    have hexp : (fun ω ↦ L (Y m₁ ω, Y m₂ ω)) = F₁ + F₂ :=
      funext fun ω ↦ hL_eq (Y m₁ ω) (Y m₂ ω)
    have hmem₁ : ∀ i : Fin r, MemLp (fun ω ↦ a i * Y m₁ ω i) 2 P :=
      fun i ↦ (hm₁.eval i).memLp_two.const_mul _
    have hmem₂ : ∀ j : Fin r, MemLp (fun ω ↦ b j * Y m₂ ω j) 2 P :=
      fun j ↦ (hm₂.eval j).memLp_two.const_mul _
    have hF₁ : MemLp F₁ 2 P := memLp_finsetSum _ fun i _ ↦ hmem₁ i
    have hF₂ : MemLp F₂ 2 P := memLp_finsetSum _ fun j _ ↦ hmem₂ j
    have hF₁_eq : F₁ = ∑ i : Fin r, fun ω ↦ a i * Y m₁ ω i := by ext ω; simp [F₁]
    have hF₂_eq : F₂ = ∑ j : Fin r, fun ω ↦ b j * Y m₂ ω j := by ext ω; simp [F₂]
    rw [hexp, covariance_add_left hF₁ hF₂ (hF₁.add hF₂),
      covariance_add_right hF₁ hF₁ hF₂, covariance_add_right hF₂ hF₁ hF₂]
    rw [hF₁_eq, hF₂_eq, covariance_sum_sum hmem₁ hmem₁, covariance_sum_sum hmem₁ hmem₂,
      covariance_sum_sum hmem₂ hmem₁, covariance_sum_sum hmem₂ hmem₂]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
    ring
  rw [h1.charFunDual_map_eq_fun L, h2.charFunDual_map_eq_fun L,
    hint_pair (n + k) n, hint_pair k 0, hvar_pair (n + k) n, hvar_pair k 0]
  congr 1
  have hc1 : ∀ i j : Fin r, cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y (n + k) ω j; P] =
      cov[fun ω ↦ Y k ω i, fun ω ↦ Y k ω j; P] := fun i j ↦ by
    have hA := hstat 0 (n + k) i j; rw [Nat.add_zero] at hA
    have hB := hstat 0 k i j; rw [Nat.add_zero] at hB
    exact hA.trans hB.symm
  have hc2 : ∀ i j : Fin r, cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
      cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P] := fun i j ↦ hstat k n i j
  have hc3 : ∀ i j : Fin r, cov[fun ω ↦ Y n ω i, fun ω ↦ Y (n + k) ω j; P] =
      cov[fun ω ↦ Y 0 ω i, fun ω ↦ Y k ω j; P] := fun i j ↦ by
    rw [covariance_comm, hstat k n j i, covariance_comm]
  have hc4 : ∀ i j : Fin r, cov[fun ω ↦ Y n ω i, fun ω ↦ Y n ω j; P] =
      cov[fun ω ↦ Y 0 ω i, fun ω ↦ Y 0 ω j; P] := fun i j ↦ by
    have h0 := hstat 0 n i j; rw [Nat.add_zero] at h0; exact h0
  simp_rw [hc1, hc2, hc3, hc4]

private lemma cov_same_time_of_map_pi_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ} {Z : Ω → Fin r → ℝ}
    (hZ : HasGaussianLaw Z P)
    (hZ_law : P.map Z = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (i j : Fin r) :
    cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = if i = j then 1 else 0 := by
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  have hcov_map : cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] =
      cov[fun x : Fin r → ℝ ↦ x i, fun x : Fin r → ℝ ↦ x j; γr] := by
    dsimp only [γr]
    rw [← hZ_law]
    exact (covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hZ.aemeasurable).symm
  rw [hcov_map]
  have hcoord_mem : ∀ a : Fin r, MemLp (fun x : Fin r → ℝ ↦ x a) 2 γr := fun a ↦ by
    have hproj : γr.map (fun x : Fin r → ℝ ↦ x a) = gaussianReal 0 1 :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) a).map_eq
    have hid : IdentDistrib (fun x : Fin r → ℝ ↦ x a) id γr (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply a).aemeasurable, aemeasurable_id, by simpa using hproj⟩
    exact (hid.memLp_iff).mpr (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two
  have hcoord_mean : ∀ a : Fin r, ∫ x : Fin r → ℝ, x a ∂γr = 0 := fun a ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) a
    have h1 : ∫ x : Fin r → ℝ, id (Function.eval a x) ∂γr =
        ∫ t : ℝ, id t ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map (μ := γr) (φ := Function.eval a) (f := id)
        (measurable_pi_apply a).aemeasurable measurable_id.aestronglyMeasurable).symm
    simpa [Function.eval, integral_id_gaussianReal] using h1
  rw [covariance_eq_sub (hcoord_mem i) (hcoord_mem j), hcoord_mean i, hcoord_mean j, mul_zero,
    sub_zero]
  change ∫ x : Fin r → ℝ, x i * x j ∂γr = if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) i
    have hsq : ∫ x : Fin r → ℝ, x i * x i ∂γr =
        ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) := by
      have : (fun x : Fin r → ℝ ↦ x i * x i) =
          fun x ↦ (fun t : ℝ ↦ t ^ 2) (Function.eval i x) := by
        ext x; dsimp only [Function.eval]; ring
      rw [this]
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map (μ := γr) (φ := Function.eval i) (f := fun t : ℝ ↦ t ^ 2)
        (measurable_pi_apply i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hsq]
    have hvar1 : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_integral aemeasurable_id] at hvar1
    simpa [integral_id_gaussianReal] using hvar1
  · rw [ite_eq_right hij]
    have hprod : (fun x : Fin r → ℝ ↦ x i * x j) =
        fun x ↦ ∏ a : Fin r, if a = i then x a else if a = j then x a else 1 := by
      ext x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
      have hj_in : j ∈ (Finset.univ : Finset (Fin r)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hj_in, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      have hrest : ∏ a ∈ ((Finset.univ : Finset (Fin r)).erase i).erase j,
          (if a = i then x a else if a = j then x a else 1) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [ite_eq_right hai, ite_eq_right haj]
      rw [hrest, mul_one]
    dsimp only [γr]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (a : Fin r) (t : ℝ) ↦ if a = i then t else if a = j then t else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [integral_id_gaussianReal]

private lemma abs_cov_le_one_of_unit_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0)
    (hU1 : cov[U, U; P] = 1) (hV1 : cov[V, V; P] = 1) :
    |cov[U, V; P]| ≤ 1 := by
  rw [covariance_eq_sub hU hV, hU0, hV0, mul_zero, sub_zero]
  rw [covariance_eq_sub hU hU, hU0, mul_zero, sub_zero] at hU1
  rw [covariance_eq_sub hV hV, hV0, mul_zero, sub_zero] at hV1
  simp only [Pi.mul_apply] at hU1 hV1 ⊢
  have hUU : Integrable (fun ω ↦ U ω * U ω) P := hU.integrable_mul hU
  have hVV : Integrable (fun ω ↦ V ω * V ω) P := hV.integrable_mul hV
  have h1 : ∫ ω, U ω * V ω ∂P ≤ 1 := by
    have hle : ∀ ω, U ω * V ω ≤ (U ω * U ω + V ω * V ω) / 2 := fun ω ↦ by
      nlinarith [sq_nonneg (U ω - V ω)]
    have hint1 : Integrable (fun ω ↦ U ω * V ω) P := hU.integrable_mul hV
    have hint2 : Integrable (fun ω ↦ (U ω * U ω + V ω * V ω) / 2) P :=
      (hUU.add hVV).div_const 2
    calc ∫ ω, U ω * V ω ∂P
        ≤ ∫ ω, (U ω * U ω + V ω * V ω) / 2 ∂P := integral_mono hint1 hint2 hle
      _ = ((∫ ω, U ω * U ω ∂P) + ∫ ω, V ω * V ω ∂P) * (2 : ℝ)⁻¹ := by
          simp_rw [div_eq_mul_inv]
          rw [integral_mul_const, integral_add hUU hVV]
      _ = 1 := by rw [hU1, hV1]; norm_num
  have h2 : -(∫ ω, U ω * V ω ∂P) ≤ 1 := by
    have hle : ∀ ω, -(U ω * V ω) ≤ (U ω * U ω + V ω * V ω) / 2 := fun ω ↦ by
      nlinarith [sq_nonneg (U ω + V ω)]
    have hint1 : Integrable (fun ω ↦ -(U ω * V ω)) P := (hU.integrable_mul hV).neg
    have hint2 : Integrable (fun ω ↦ (U ω * U ω + V ω * V ω) / 2) P :=
      (hUU.add hVV).div_const 2
    calc -(∫ ω, U ω * V ω ∂P) = ∫ ω, -(U ω * V ω) ∂P := (integral_neg _).symm
      _ ≤ ∫ ω, (U ω * U ω + V ω * V ω) / 2 ∂P := integral_mono hint1 hint2 hle
      _ = ((∫ ω, U ω * U ω ∂P) + ∫ ω, V ω * V ω ∂P) * (2 : ℝ)⁻¹ := by
          simp_rw [div_eq_mul_inv]
          rw [integral_mul_const, integral_add hUU hVV]
      _ = 1 := by rw [hU1, hV1]; norm_num
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Lag-covariance summability, uniform `L²` partial-sum contraction, and Cesàro variance
convergence**: for an isotropic stationary centered Gaussian sequence `Y` in `Fin r → ℝ`
with `Y 0 ~ γ_r` and square-summable cross-covariances, and any measurable `h ∈ L²(γ_r)` with
mean `0` and orthogonal to all coordinate functions, the lag covariances `cov[h ∘ Y (k + 1),
h ∘ Y 0; P]` are absolutely summable, the normalized partial-sum second moments satisfy a uniform
`L²` contraction bound, and they converge to the nonnegative long-run variance
`Var[h ∘ Y 0; P] + 2 * ∑' k, cov[h ∘ Y (k + 1), h ∘ Y 0; P]`. -/
theorem summable_abs_cov_and_tendsto_variance_normalized_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin r), ∫ ω, Y n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P])
    (hY0_law : P.map (Y 0) = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (hsum : ∀ i j : Fin r,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2))
    {h : (Fin r → ℝ) → ℝ} (hh_meas : Measurable h)
    (hh_mem : MemLp h 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hh_mean : ∫ x, h x ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    (hh_orth : ∀ i : Fin r,
      ∫ x, h x * x i ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0) :
    let γr : Measure (Fin r → ℝ) :=
      Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
    Summable (fun k : ℕ ↦ |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]|) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P ≤
        (1 + 2 * ∑' k : ℕ, ∑ i : Fin r, ∑ j : Fin r,
          (cov[fun ω ↦ Y (k + 1) ω i, fun ω ↦ Y 0 ω j; P]) ^ 2) *
          ∫ x, (h x) ^ 2 ∂γr) ∧
    Tendsto (fun N : ℕ ↦
        ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P)
      atTop (𝓝 (Var[fun ω ↦ h (Y 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P])) ∧
    0 ≤ Var[fun ω ↦ h (Y 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] := by
  intro γr
  have hYn_law : ∀ n : ℕ, P.map (Y n) = γr := fun n ↦
    ((identDistrib_vec_of_stat hgp hmean hstat n).map_eq).trans hY0_law
  have hhY_mem : ∀ n : ℕ, MemLp (fun ω ↦ h (Y n ω)) 2 P := fun n ↦ by
    have hY_meas := (hasGaussianLaw_vec_of_gp hgp n).aemeasurable
    exact (memLp_map_measure_iff (hh_meas.aestronglyMeasurable) hY_meas).mp (hYn_law n ▸ hh_mem)
  have hhY_mean : ∀ n : ℕ, ∫ ω, h (Y n ω) ∂P = 0 := fun n ↦ by
    have hY_meas := (hasGaussianLaw_vec_of_gp hgp n).aemeasurable
    rw [← integral_map hY_meas hh_meas.aestronglyMeasurable, hYn_law n, hh_mean]
  have hh_sq_eq :
      (eLpNorm h 2 γr).toReal * (eLpNorm h 2 γr).toReal = ∫ x, (h x) ^ 2 ∂γr := by
    have h1 : ‖hh_mem.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 ∂γr := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ‖hh_mem.toLp h‖ = (eLpNorm h 2 γr).toReal := Lp.norm_toLp h hh_mem
    rw [← h1, h2, sq]
  have hhY_var : Var[fun ω ↦ h (Y 0 ω); P] = ∫ x, (h x) ^ 2 ∂γr := by
    rw [← covariance_self (X := fun ω ↦ h (Y 0 ω))
      (hh_meas.comp_aemeasurable (hasGaussianLaw_vec_of_gp hgp 0).aemeasurable),
      covariance_eq_sub (hhY_mem 0) (hhY_mem 0), hhY_mean 0, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    simp_rw [← sq]
    rw [← integral_map (hasGaussianLaw_vec_of_gp hgp 0).aemeasurable
      (hh_meas.pow_const 2).aestronglyMeasurable, hY0_law]
  -- Contraction bound for lag covariances.
  let csq : ℕ → ℝ := fun k ↦
    ∑ i : Fin r, ∑ j : Fin r, (cov[fun ω ↦ Y (k + 1) ω i, fun ω ↦ Y 0 ω j; P]) ^ 2
  have hcsq_sum : Summable csq := by
    have h0 : Summable fun k : ℕ ↦
        ∑ i : Fin r, ∑ j : Fin r, (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2 :=
      summable_sum fun i _ ↦ summable_sum fun j _ ↦ hsum i j
    exact (summable_nat_add_iff 1).mpr h0
  have hcov_bound : ∀ k : ℕ,
      |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]| ≤
        csq k * ∫ x, (h x) ^ 2 ∂γr := fun k ↦ by
    rw [covariance_eq_sub (hhY_mem (k + 1)) (hhY_mem 0), hhY_mean (k + 1), hhY_mean 0,
      mul_zero, sub_zero]
    have hcontr := abs_integral_mul_le_sum_sq_cov_mul_l2
      (hasGaussianLaw_pair_of_gp hgp (k + 1) 0) (hYn_law (k + 1)) (hYn_law 0)
      hh_meas hh_meas hh_mem hh_mem hh_mean hh_mean hh_orth hh_orth
    calc |∫ ω, h (Y (k + 1) ω) * h (Y 0 ω) ∂P|
        ≤ csq k * (eLpNorm h 2 γr).toReal * (eLpNorm h 2 γr).toReal := hcontr
      _ = csq k * ((eLpNorm h 2 γr).toReal * (eLpNorm h 2 γr).toReal) := by ring
      _ = csq k * ∫ x, (h x) ^ 2 ∂γr := by rw [hh_sq_eq]
  have habs_sum : Summable (fun k : ℕ ↦
      |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hcov_bound (hcsq_sum.mul_right _)
  -- Stationarity of `cov[h ∘ Y m, h ∘ Y n; P]`.
  have hcov_shift : ∀ (k n : ℕ),
      cov[fun ω ↦ h (Y (n + k) ω), fun ω ↦ h (Y n ω); P] =
        cov[fun ω ↦ h (Y k ω), fun ω ↦ h (Y 0 ω); P] := fun k n ↦ by
    rw [covariance_eq_sub (hhY_mem (n + k)) (hhY_mem n), hhY_mean (n + k), hhY_mean n,
      mul_zero, sub_zero,
      covariance_eq_sub (hhY_mem k) (hhY_mem 0), hhY_mean k, hhY_mean 0, mul_zero, sub_zero]
    have hid := (identDistrib_pair_of_stat hgp hmean hstat k n).comp
      ((hh_meas.comp measurable_fst).mul (hh_meas.comp measurable_snd))
    exact hid.integral_eq
  -- Exact Cesàro identity for `N ≥ 1`.
  have hcesaro : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P =
        Var[fun ω ↦ h (Y 0 ω); P] +
        2 * ∑ k ∈ Finset.range (N - 1),
          (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
            cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_scale :
        (fun ω ↦ (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2) =
        fun ω ↦ (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 := by
      ext ω
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hNpos.le)]
    rw [hsq_scale, integral_const_mul]
    have hsum_mem : MemLp (fun ω ↦ ∑ n ∈ Finset.range N, h (Y n ω)) 2 P :=
      memLp_finsetSum _ fun n _ ↦ hhY_mem n
    have hsum_mean : ∫ ω, ∑ n ∈ Finset.range N, h (Y n ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun n _ ↦ (hhY_mem n).integrable one_le_two]
      exact Finset.sum_eq_zero fun n _ ↦ hhY_mean n
    have hsq_eq_cov : ∫ ω, (∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          cov[fun ω ↦ h (Y m ω), fun ω ↦ h (Y n ω); P] := by
      have hself : ∫ ω, (∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P =
          cov[fun ω ↦ ∑ n ∈ Finset.range N, h (Y n ω),
              fun ω ↦ ∑ n ∈ Finset.range N, h (Y n ω); P] := by
        rw [covariance_eq_sub hsum_mem hsum_mem, hsum_mean, mul_zero, sub_zero]
        simp_rw [sq]
        rfl
      rw [hself]
      have hfn : (fun ω ↦ ∑ n ∈ Finset.range N, h (Y n ω)) =
          ∑ n : Fin N, fun ω ↦ h (Y n.val ω) := by
        ext ω
        rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun n ↦ h (Y n ω))]
      rw [hfn, covariance_sum_sum (fun n : Fin N ↦ hhY_mem n.val)
        (fun n : Fin N ↦ hhY_mem n.val)]
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ ∑ j : Fin N, cov[fun ω ↦ h (Y m ω), fun ω ↦ h (Y j.val ω); P])]
      refine Finset.sum_congr rfl fun m _ ↦
        Fin.sum_univ_eq_sum_range
          (fun n ↦ cov[fun ω ↦ h (Y m ω), fun ω ↦ h (Y n ω); P]) N
    rw [hsq_eq_cov]
    -- Group pairs `(m, n) ∈ range N × range N` into `m = n`, `m > n`, and `m < n`.
    have hdouble :
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          cov[fun ω ↦ h (Y m ω), fun ω ↦ h (Y n ω); P]) =
        (N : ℝ) * Var[fun ω ↦ h (Y 0 ω); P] +
        2 * ∑ k ∈ Finset.range (N - 1),
          ((N - (k + 1) : ℕ) : ℝ) *
            cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] := by
      rw [← Finset.sum_product']
      let S := (Finset.range N) ×ˢ (Finset.range N)
      let f : ℕ × ℕ → ℝ :=
        fun q ↦ cov[fun ω ↦ h (Y q.1 ω), fun ω ↦ h (Y q.2 ω); P]
      have hsplit1 : ∑ q ∈ S, f q =
          (∑ q ∈ S.filter fun q ↦ q.1 = q.2, f q) +
          (∑ q ∈ S.filter fun q ↦ q.1 ≠ q.2, f q) :=
        (Finset.sum_filter_add_sum_filter_not S (fun q : ℕ × ℕ ↦ q.1 = q.2) f).symm
      have hsplit2 : ∑ q ∈ S.filter fun q ↦ q.1 ≠ q.2, f q =
          (∑ q ∈ (S.filter fun q ↦ q.1 ≠ q.2).filter fun q ↦ q.2 < q.1, f q) +
          (∑ q ∈ (S.filter fun q ↦ q.1 ≠ q.2).filter fun q ↦ ¬ (q.2 < q.1), f q) :=
        (Finset.sum_filter_add_sum_filter_not _ (fun q : ℕ × ℕ ↦ q.2 < q.1) f).symm
      have hdiag : ∑ q ∈ S.filter fun q ↦ q.1 = q.2, f q =
          (N : ℝ) * Var[fun ω ↦ h (Y 0 ω); P] := by
        have hbij : ∑ q ∈ S.filter fun q ↦ q.1 = q.2, f q =
            ∑ n ∈ Finset.range N, Var[fun ω ↦ h (Y 0 ω); P] := by
          refine Finset.sum_bij' (fun q _ ↦ q.1) (fun n _ ↦ (n, n))
            (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
            (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn, hn⟩, rfl⟩)
            (fun q hq ↦ Prod.ext rfl (Finset.mem_filter.mp hq).2)
            (fun _ _ ↦ rfl) fun q hq ↦ ?_
          dsimp only [f]
          rw [(Finset.mem_filter.mp hq).2]
          have h0 := hcov_shift 0 q.2
          rw [Nat.add_zero] at h0
          rw [h0, covariance_self (hhY_mem 0).aestronglyMeasurable.aemeasurable]
        rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsym :
          (∑ q ∈ (S.filter fun q ↦ q.1 ≠ q.2).filter fun q ↦ ¬ (q.2 < q.1), f q) =
          ∑ q ∈ (S.filter fun q ↦ q.1 ≠ q.2).filter fun q ↦ q.2 < q.1, f q := by
        refine Finset.sum_bij' (fun q _ ↦ (q.2, q.1)) (fun q _ ↦ (q.2, q.1))
          (fun q hq ↦ by
            have h1 := Finset.mem_filter.mp hq
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_product.mp h2.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨h3.2, h3.1⟩, Ne.symm h2.2⟩, by omega⟩)
          (fun q hq ↦ by
            have h1 := Finset.mem_filter.mp hq
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_product.mp h2.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨h3.2, h3.1⟩, Ne.symm h2.2⟩, by omega⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦ covariance_comm _ _
      have hupper :
          (∑ q ∈ (S.filter fun q ↦ q.1 ≠ q.2).filter fun q ↦ q.2 < q.1, f q) =
          ∑ k ∈ Finset.range (N - 1),
            ((N - (k + 1) : ℕ) : ℝ) *
              cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] := by
        have hsigma :
            (∑ k ∈ Finset.range (N - 1),
              ((N - (k + 1) : ℕ) : ℝ) *
                cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]) =
            ∑ kn ∈ (Finset.range (N - 1)).sigma (fun k ↦ Finset.range (N - (k + 1))),
              cov[fun ω ↦ h (Y (kn.1 + 1) ω), fun ω ↦ h (Y 0 ω); P] := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsigma]
        refine Finset.sum_bij'
          (fun q _ ↦ ⟨q.1 - q.2 - 1, q.2⟩)
          (fun kn _ ↦ (kn.2 + (kn.1 + 1), kn.2))
          (fun q hq ↦ by
            have h1 := Finset.mem_filter.mp hq
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_product.mp h2.1
            have hm := Finset.mem_range.mp h3.1
            have hn := Finset.mem_range.mp h3.2
            refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
            · dsimp only; omega
            · dsimp only; omega)
          (fun kn hkn ↦ by
            have h1 := Finset.mem_sigma.mp hkn
            have hk := Finset.mem_range.mp h1.1
            have hn := Finset.mem_range.mp h1.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩)
          (fun q hq ↦ by
            have hlt : q.2 < q.1 := (Finset.mem_filter.mp hq).2
            exact Prod.ext (by dsimp only; omega) rfl)
          (fun kn _ ↦ Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
          fun q hq ↦ by
            have hlt : q.2 < q.1 := (Finset.mem_filter.mp hq).2
            have heq : q.1 = q.2 + (q.1 - q.2 - 1 + 1) := by omega
            dsimp only [f]
            conv_lhs => rw [heq]
            exact hcov_shift (q.1 - q.2 - 1 + 1) q.2
      rw [hsplit1, hsplit2, hdiag, hsym, hupper]; ring
    rw [hdouble, mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    congr 1
    rw [← mul_assoc, mul_comm (N : ℝ)⁻¹ 2, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
    rw [Nat.cast_sub hkN, ← mul_assoc]
    congr 1
    field_simp [hNpos.ne']
  -- Uniform `L²` bound for all `N ≥ 1`.
  have hunif : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P ≤
        (1 + 2 * ∑' k : ℕ, csq k) * ∫ x, (h x) ^ 2 ∂γr := by
    intro N hN
    rw [hcesaro N hN, hhY_var]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : ∑ k ∈ Finset.range (N - 1),
        (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
          cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] ≤
        (∑' k : ℕ, csq k) * ∫ x, (h x) ^ 2 ∂γr := by
      calc ∑ k ∈ Finset.range (N - 1),
            (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
              cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]
          ≤ ∑ k ∈ Finset.range (N - 1),
              |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]| := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkN : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
            have hw0 : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
              rw [sub_nonneg, div_le_one hNpos]; exact Nat.cast_le.mpr hkN
            have hw1 : 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
              linarith [div_nonneg (Nat.cast_nonneg (k + 1)) hNpos.le]
            calc (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
                  cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]
                ≤ (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
                    |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hw0
              _ ≤ 1 * |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]| :=
                  mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
              _ = |cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]| := one_mul _
        _ ≤ ∑ k ∈ Finset.range (N - 1), csq k * ∫ x, (h x) ^ 2 ∂γr :=
            Finset.sum_le_sum fun k _ ↦ hcov_bound k
        _ = (∑ k ∈ Finset.range (N - 1), csq k) * ∫ x, (h x) ^ 2 ∂γr :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' k : ℕ, csq k) * ∫ x, (h x) ^ 2 ∂γr :=
            mul_le_mul_of_nonneg_right
              (hcsq_sum.sum_le_tsum _ fun k _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  -- Cesàro convergence via dominated convergence on `ℕ`.
  have htend : Tendsto (fun N : ℕ ↦
      ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) ^ 2 ∂P)
      atTop (𝓝 (Var[fun ω ↦ h (Y 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P])) := by
    let term : ℕ → ℕ → ℝ := fun N k ↦
      if k < N - 1 then
        (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
          cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]
      else 0
    have htsum_eq : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.range (N - 1),
          (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
            cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]) =
        ∑' k : ℕ, term N k := fun N _ ↦ by
      rw [tsum_eq_sum (s := Finset.range (N - 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [term, Finset.mem_range.mp hk]
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        simp [term, not_lt.mpr hk]
    have hlim_sum : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, term N k) atTop
        (𝓝 (∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P])) := by
      refine tendsto_tsum_of_dominated_convergence habs_sum (fun k ↦ ?_)
        (eventually_atTop.mpr ⟨1, fun N hN k ↦ ?_⟩)
      · have hconst : Tendsto (fun N : ℕ ↦
            (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
              cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P])
            atTop (𝓝 ((1 - 0) *
              cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P])) := by
          refine (tendsto_const_nhds.sub ?_).mul tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        rw [sub_zero, one_mul] at hconst
        refine hconst.congr' (eventually_atTop.mpr ⟨k + 2, fun N hN ↦ ?_⟩)
        dsimp only [term]
        rw [ite_eq_left (by omega : k < N - 1)]
      · dsimp only [term]
        by_cases hk : k < N - 1
        · rw [ite_eq_left hk, Real.norm_eq_abs, abs_mul]
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          have hw0 : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [sub_nonneg, div_le_one hNpos]; exact Nat.cast_le.mpr (by omega)
          have hw1 : 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
            linarith [div_nonneg (Nat.cast_nonneg (k + 1)) hNpos.le]
          rw [abs_of_nonneg hw0]
          exact mul_le_of_le_one_left (abs_nonneg _) hw1
        · rw [ite_eq_right hk, norm_zero]
          exact abs_nonneg _
    have hlim := (tendsto_const_nhds (x := Var[fun ω ↦ h (Y 0 ω); P])).add
      (hlim_sum.const_mul 2)
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    dsimp only
    rw [hcesaro N hN, htsum_eq N hN]
  have hnonneg : 0 ≤ Var[fun ω ↦ h (Y 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P] :=
    ge_of_tendsto' htend fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨habs_sum, hunif, htend, hnonneg⟩

/-! ### 2. Central Limit Theorem for Finite Hermite Polynomials of Rank `≥ 2` -/

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun N : ℕ ↦ ∑ i ∈ insert a t, f i N) =
        fun N ↦ f a N + ∑ i ∈ t, f i N :=
      funext fun N ↦ Finset.sum_insert ha
    rw [hsum, ← zero_add (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma memLp_aeval_poly_gaussianReal (Q : Polynomial ℤ) (k : ℕ) :
    MemLp (fun t : ℝ ↦ Polynomial.aeval t Q) k (gaussianReal 0 1) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ Polynomial.aeval t (p + q)) =
        fun t ↦ Polynomial.aeval t p + Polynomial.aeval t q := by ext t; simp
    rw [heq]; exact hp.add hq
  | monomial n a =>
    have heq : (fun t : ℝ ↦ Polynomial.aeval t (Polynomial.monomial n a)) =
        fun t ↦ (a : ℝ) * t ^ n := by ext t; simp [Polynomial.aeval_monomial]
    rw [heq]
    have hpow : ∀ m : ℕ, ∀ j : ℕ, MemLp (fun t : ℝ ↦ t ^ m) j (gaussianReal 0 1) := by
      intro m
      induction m with
      | zero =>
        intro j
        simpa using memLp_const (1 : ℝ) (p := (j : ℝ≥0∞)) (μ := gaussianReal 0 1)
      | succ m ihm =>
        intro j
        have hstep : (fun t : ℝ ↦ t ^ (m + 1)) = fun t ↦ t * t ^ m := by ext t; rw [pow_succ']
        rw [hstep]
        have h1 : MemLp (id : ℝ → ℝ) ((2 * j : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
          (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp (ENNReal.natCast_ne_top _)
        have h2 := ihm (2 * j)
        have hht : ENNReal.HolderTriple ((2 * j : ℕ) : ℝ≥0∞)
            ((2 * j : ℕ) : ℝ≥0∞) (j : ℝ≥0∞) := by
          rcases eq_or_ne j 0 with rfl | hj
          · constructor; simp
          · constructor
            rw [Nat.cast_mul, Nat.cast_ofNat,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← two_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        exact h1.fun_mul h2
    exact (hpow n k).const_mul (a : ℝ)

private lemma memLp_prod_hermite_pi_gaussianReal {r : ℕ} (α : Fin r → ℕ) (k : ℕ) :
    MemLp (fun x : Fin r → ℝ ↦
        ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)))
      k (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  have hfactor : ∀ i : Fin r, ∀ j : ℕ,
      MemLp (fun x : Fin r → ℝ ↦
        Polynomial.aeval (x i) (Polynomial.hermite (α i))) j γr := by
    intro i j
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) i
    have h1 := memLp_aeval_poly_gaussianReal (Polynomial.hermite (α i)) j
    exact h1.comp_measurePreserving hmp
  have hprod : ∀ (S : Finset (Fin r)) (j : ℕ),
      MemLp (fun x : Fin r → ℝ ↦
        ∏ i ∈ S, Polynomial.aeval (x i) (Polynomial.hermite (α i))) j γr := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro j; simpa using memLp_const (1 : ℝ) (p := (j : ℝ≥0∞)) (μ := γr)
    | @insert a s ha ih =>
      intro j
      have heq : (fun x : Fin r → ℝ ↦ ∏ i ∈ insert a s,
            Polynomial.aeval (x i) (Polynomial.hermite (α i))) =
          fun x ↦ Polynomial.aeval (x a) (Polynomial.hermite (α a)) *
            ∏ i ∈ s, Polynomial.aeval (x i) (Polynomial.hermite (α i)) :=
        funext fun x ↦ Finset.prod_insert ha
      rw [heq]
      have hht : ENNReal.HolderTriple ((2 * j : ℕ) : ℝ≥0∞)
          ((2 * j : ℕ) : ℝ≥0∞) (j : ℝ≥0∞) := by
        rcases eq_or_ne j 0 with rfl | hj
        · constructor; simp
        · constructor
          rw [Nat.cast_mul, Nat.cast_ofNat,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact (hfactor a (2 * j)).fun_mul (ih (2 * j))
  exact hprod Finset.univ k

private lemma hasGaussianLaw_diag_std :
    HasGaussianLaw (fun t : ℝ ↦ (t, t)) (gaussianReal 0 1) :=
  (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_fun
    ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))

private lemma integral_prod_hermite_eq_zero_of_sum_ge_two {r : ℕ} {α : Fin r → ℕ}
    (hα : 2 ≤ ∑ i : Fin r, α i) :
    ∫ x : Fin r → ℝ,
      (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)))
      ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0 := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin r) (t : ℝ) ↦ Polynomial.aeval t (Polynomial.hermite (α i)))]
  have hex : ∃ i : Fin r, α i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin r, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  have h0 := integral_hermite_mul_hermite_of_hasGaussianLaw_std
    hasGaussianLaw_diag_std
    (by simp [integral_id_gaussianReal]) (by simp [integral_id_gaussianReal])
    (by simp) (by simp) (α i₀) 0
  simpa [ite_eq_right hi₀] using h0

private lemma integral_prod_hermite_mul_coord_eq_zero_of_sum_ge_two {r : ℕ} {α : Fin r → ℕ}
    (hα : 2 ≤ ∑ i : Fin r, α i) (j : Fin r) :
    ∫ x : Fin r → ℝ,
      (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i))) * x j
      ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0 := by
  have hrewrite : (fun x : Fin r → ℝ ↦
      (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i))) * x j) =
      fun x ↦ ∏ i : Fin r,
        if i = j then Polynomial.aeval (x i) (Polynomial.hermite (α i)) * x i
        else Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    ext x
    conv_lhs =>
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ Polynomial.aeval (x i) (Polynomial.hermite (α i))) (Finset.mem_univ j)]
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
    have hrest : ∏ i ∈ Finset.univ.erase j,
        (if i = j then Polynomial.aeval (x i) (Polynomial.hermite (α i)) * x i
          else Polynomial.aeval (x i) (Polynomial.hermite (α i))) =
        ∏ i ∈ Finset.univ.erase j, Polynomial.aeval (x i) (Polynomial.hermite (α i)) :=
      Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
    rw [hrest]; ring
  rw [hrewrite, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin r) (t : ℝ) ↦
      if i = j then Polynomial.aeval t (Polynomial.hermite (α i)) * t
      else Polynomial.aeval t (Polynomial.hermite (α i)))]
  by_cases hj1 : α j = 1
  · have hex : ∃ i : Fin r, i ≠ j ∧ α i ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum_eq : ∑ i : Fin r, α i = α j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have h0 : ∑ i ∈ Finset.univ.erase j, α i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hall i (Finset.mem_erase.mp hi).1
        omega
      omega
    obtain ⟨i₀, hi₀j, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp_rw [ite_eq_right hi₀j]
    have h0 := integral_hermite_mul_hermite_of_hasGaussianLaw_std
      hasGaussianLaw_diag_std
      (by simp [integral_id_gaussianReal]) (by simp [integral_id_gaussianReal])
      (by simp) (by simp) (α i₀) 0
    simpa [ite_eq_right hi₀] using h0
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [↓reduceIte]
    have h1 := integral_hermite_mul_hermite_of_hasGaussianLaw_std
      hasGaussianLaw_diag_std
      (by simp [integral_id_gaussianReal]) (by simp [integral_id_gaussianReal])
      (by simp) (by simp) (α j) 1
    simpa [Polynomial.hermite_one, ite_eq_right hj1] using h1

private lemma tendsto_diagCumulant_hermite_poly_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin r), ∫ ω, Y n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P])
    (hY0_law : P.map (Y 0) = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (hsum : ∀ i j : Fin r,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2))
    (F : Finset (Fin r → ℕ)) (hF : ∀ α ∈ F, 2 ≤ ∑ i : Fin r, α i)
    (c : (Fin r → ℕ) → ℝ) (p : ℕ) (hp : 3 ≤ p) :
    let g : (Fin r → ℝ) → ℝ := fun x ↦
      ∑ α ∈ F, c α * ∏ i : Fin r,
        Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)
    Tendsto (fun N : ℕ ↦
      diagCumulant p (fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g (Y n ω)) P)
      atTop (𝓝 0) := by
  classical
  intro g
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  have hYn_law : ∀ n : ℕ, P.map (Y n) = γr := fun n ↦
    ((identDistrib_vec_of_stat hgp hmean hstat n).map_eq).trans hY0_law
  have hcov_same : ∀ (n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y n ω i, fun ω ↦ Y n ω j; P] = if i = j then 1 else 0 := fun n i j ↦
    cov_same_time_of_map_pi_gaussianReal (hasGaussianLaw_vec_of_gp hgp n) (hYn_law n) i j
  -- Define `ρ k = √(min 1 (∑_{i,j} cov[Y k · i, Y 0 · j]²))`.
  let ρ : ℕ → ℝ := fun k ↦
    Real.sqrt (min 1 (∑ i : Fin r, ∑ j : Fin r,
      (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2))
  have hρ_nonneg : ∀ k, 0 ≤ ρ k := fun _ ↦ Real.sqrt_nonneg _
  have hρ_le_one : ∀ k, ρ k ≤ 1 := fun _ ↦ Real.sqrt_le_one.mpr (min_le_left _ _)
  have hρ_sq : Summable fun k : ℕ ↦ (ρ k) ^ 2 := by
    have hsum_all : Summable fun k : ℕ ↦
        ∑ i : Fin r, ∑ j : Fin r, (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2 :=
      summable_sum fun i _ ↦ summable_sum fun j _ ↦ hsum i j
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_all
    rw [Real.sq_sqrt (le_min zero_le_one (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact min_le_right _ _
  have hcov_le_ρ : ∀ (m n : ℕ) (i j : Fin r),
      |cov[fun ω ↦ Y m ω i, fun ω ↦ Y n ω j; P]| ≤ ρ (Nat.dist m n) := by
    intro m n i j
    have hle1 : |cov[fun ω ↦ Y m ω i, fun ω ↦ Y n ω j; P]| ≤ 1 :=
      abs_cov_le_one_of_unit_var
        ((hasGaussianLaw_vec_of_gp hgp m).eval i).memLp_two
        ((hasGaussianLaw_vec_of_gp hgp n).eval j).memLp_two
        (hmean m i) (hmean n j)
        (by rw [hcov_same m i i, ite_eq_left rfl])
        (by rw [hcov_same n j j, ite_eq_left rfl])
    have hsq_le : (cov[fun ω ↦ Y m ω i, fun ω ↦ Y n ω j; P]) ^ 2 ≤
        ∑ a : Fin r, ∑ b : Fin r,
          (cov[fun ω ↦ Y (Nat.dist m n) ω a, fun ω ↦ Y 0 ω b; P]) ^ 2 := by
      rcases le_total n m with hnm | hmn
      · have hdist : m = n + Nat.dist m n := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hnm]; omega
        conv_lhs => rw [hdist]
        rw [hstat (Nat.dist m n) n i j]
        exact (Finset.single_le_sum
          (f := fun b ↦ (cov[fun ω ↦ Y (Nat.dist m n) ω i, fun ω ↦ Y 0 ω b; P]) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun a ↦ ∑ b : Fin r,
              (cov[fun ω ↦ Y (Nat.dist m n) ω a, fun ω ↦ Y 0 ω b; P]) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      · have hdist : n = m + Nat.dist m n := by
          rw [Nat.dist_eq_sub_of_le hmn]; omega
        rw [covariance_comm]
        conv_lhs => rw [hdist]
        rw [hstat (Nat.dist m n) m j i]
        exact (Finset.single_le_sum
          (f := fun b ↦ (cov[fun ω ↦ Y (Nat.dist m n) ω j, fun ω ↦ Y 0 ω b; P]) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum
            (f := fun a ↦ ∑ b : Fin r,
              (cov[fun ω ↦ Y (Nat.dist m n) ω a, fun ω ↦ Y 0 ω b; P]) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j))
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (le_min ?_ hsq_le)
    have : |cov[fun ω ↦ Y m ω i, fun ω ↦ Y n ω j; P]| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle1 2
    simpa [sq_abs] using this
  -- Normalized coefficient `w α := c α / ∏ i, √((α i)!)`.
  let w : (Fin r → ℕ) → ℝ :=
    fun α ↦ c α / ∏ i : Fin r, Real.sqrt ((α i).factorial : ℝ)
  let Hprod : (Fin r → ℕ) → (Fin r → ℝ) → ℝ :=
    fun α x ↦ ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i))
  have hg_eq : ∀ x : Fin r → ℝ, g x = ∑ α ∈ F, w α * Hprod α x := fun x ↦ by
    dsimp only [g, w, Hprod]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
  have hHprod_mem : ∀ (α : Fin r → ℕ) (n : ℕ) (k : ℕ),
      MemLp (fun ω ↦ Hprod α (Y n ω)) k P := fun α n k ↦ by
    have hmeas : Measurable (Hprod α) := Finset.measurable_prod _ fun i _ ↦
      ((Polynomial.continuous_aeval (Polynomial.hermite (α i)) :
        Continuous (fun t : ℝ ↦ Polynomial.aeval t (Polynomial.hermite (α i)))).measurable.comp
          (measurable_pi_apply i))
    exact (memLp_map_measure_iff hmeas.aestronglyMeasurable
      (hasGaussianLaw_vec_of_gp hgp n).aemeasurable).mp
        (hYn_law n ▸ memLp_prod_hermite_pi_gaussianReal α k)
  -- For each `αvec : Fin p → F`, show `N^(-p/2) * ∑ nvec, κ(H_{αvec u}(Y_{nvec u})) → 0`.
  have hαvec_zero : ∀ αvec : Fin p → F,
      Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (-(p : ℝ) / 2)) *
        ∑ nvec : Fin p → Fin N,
          jointCumulant Finset.univ (fun u ω ↦ Hprod (αvec u).val (Y (nvec u).val ω)) P)
        atTop (𝓝 0) := by
    intro αvec
    let α : Fin p → Fin r → ℕ := fun u ↦ (αvec u).val
    have hα2 : ∀ u : Fin p, 2 ≤ ∑ i : Fin r, α u i := fun u ↦
      hF (αvec u).val (αvec u).property
    have hα1 : ∀ u : Fin p, 1 ≤ ∑ i : Fin r, α u i := fun u ↦ le_trans (by omega) (hα2 u)
    let Node := (u : Fin p) × (i : Fin r) × Fin (α u i)
    let rows : Fin p → Finset Node := fun u ↦ Finset.univ.filter fun x ↦ x.1 = u
    have hdisj : Pairwise fun a b : Fin p ↦ Disjoint (rows a) (rows b) := by
      intro a b hab
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ hab ?_
      exact (Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2
    have hne : ∀ u : Fin p, (rows u).Nonempty := fun u ↦ by
      have hex : ∃ i : Fin r, 0 < α u i := by
        by_contra hall; push Not at hall
        have h0 : ∑ i : Fin r, α u i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
        have := hα1 u; omega
      obtain ⟨i, hi⟩ := hex
      exact ⟨⟨u, i, ⟨0, hi⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let ρpart : Finpartition (Finset.univ.biUnion rows) := rowFinpartition rows hdisj hne
    let NoSelfLoop : Finset (Finpartition (Finset.univ.biUnion rows)) :=
      ((Finset.univ.filter (IsIndecomposablePartition ρpart)).filter
        (fun ν ↦ ∀ B ∈ ν.parts, B.card = 2)).filter
        (fun ν ↦ ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x.1 ≠ y.1)
    have hdiag_expand : ∀ (N : ℕ) (nvec : Fin p → Fin N),
        jointCumulant Finset.univ (fun u ω ↦ Hprod (αvec u).val (Y (nvec u).val ω)) P =
        ∑ ν ∈ NoSelfLoop,
          ∏ B ∈ ν.parts,
            jointCumulant B (fun x ω ↦ Y (nvec x.1).val ω x.2.1) P := fun N nvec ↦
      jointCumulant_prod_hermite_eq_sum_noSelfLoop (by omega)
        (hgp.comp_right fun q : Fin p × Fin r ↦ ((nvec q.1).val, q.2))
        (fun u i ↦ hmean (nvec u).val i)
        (fun u i j ↦ hcov_same (nvec u).val i j)
        α hα1
    have hswap : ∀ N : ℕ,
        ((N : ℝ) ^ (-(p : ℝ) / 2)) *
          ∑ nvec : Fin p → Fin N,
            jointCumulant Finset.univ (fun u ω ↦ Hprod (αvec u).val (Y (nvec u).val ω)) P =
        ∑ ν ∈ NoSelfLoop,
          ((N : ℝ) ^ (-(p : ℝ) / 2)) *
            ∑ nvec : Fin p → Fin N,
              ∏ B ∈ ν.parts,
                jointCumulant B (fun x ω ↦ Y (nvec x.1).val ω x.2.1) P := fun N ↦ by
      simp_rw [hdiag_expand]
      rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hswap]
    refine tendsto_finset_sum_zero NoSelfLoop fun ν hν ↦ ?_
    have hν1 := Finset.mem_filter.mp hν
    have hν2 := Finset.mem_filter.mp hν1.1
    have hν_ind : IsIndecomposablePartition ρpart ν := (Finset.mem_filter.mp hν2.1).2
    have hν_card : ∀ B ∈ ν.parts, B.card = 2 := hν2.2
    have hν_noloop : ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x.1 ≠ y.1 :=
      hν1.2
    -- Extract endpoints `(ep1 B, ep2 B)` for each two-element block `B ∈ ν.parts`.
    have hex_pair : ∀ B : ν.parts, ∃ x y : Node, x ≠ y ∧ B.val = {x, y} := fun B ↦
      Finset.card_eq_two.mp (hν_card B.val B.property)
    let ep1 : ν.parts → Node := fun B ↦ (hex_pair B).choose
    let ep2 : ν.parts → Node := fun B ↦ (hex_pair B).choose_spec.choose
    have hep_ne : ∀ B : ν.parts, ep1 B ≠ ep2 B :=
      fun B ↦ (hex_pair B).choose_spec.choose_spec.1
    have hep_eq : ∀ B : ν.parts, B.val = {ep1 B, ep2 B} :=
      fun B ↦ (hex_pair B).choose_spec.choose_spec.2
    let eu : ν.parts → Fin p := fun B ↦ (ep1 B).1
    let ev : ν.parts → Fin p := fun B ↦ (ep2 B).1
    have hnoLoop_e : ∀ B : ν.parts, eu B ≠ ev B := fun B ↦
      hν_noloop B.val B.property (ep1 B) (by rw [hep_eq B]; simp) (ep2 B)
        (by rw [hep_eq B]; simp) (hep_ne B)
    -- Connectivity of the edge graph on `Fin p`.
    let G : SimpleGraph (Fin p) :=
      { Adj := fun a b : Fin p ↦
          a ≠ b ∧ ∃ B : ν.parts, (eu B = a ∧ ev B = b) ∨ (eu B = b ∧ ev B = a)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hconn_e : G.Connected := by
      have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
      have hU_ne : (Finset.univ.biUnion rows).Nonempty := by
        obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
        exact ⟨x, Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hx⟩⟩
      have hconn_row : (partitionRowGraph ρpart ν).Connected :=
        (isIndecomposablePartition_iff_connected_partitionRowGraph hU_ne ρpart ν).mp hν_ind
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have hmem_row : ∀ u : Fin p, rows u ∈ ρpart.parts := fun u ↦ by
        rw [rowFinpartition_parts]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      obtain ⟨w⟩ := hconn_row ⟨rows a, hmem_row a⟩ ⟨rows b, hmem_row b⟩
      have hrow_inj : ∀ u₁ u₂ : Fin p, rows u₁ = rows u₂ → u₁ = u₂ := by
        intro u₁ u₂ heq
        by_contra hne_u
        obtain ⟨x, hx⟩ := hne u₁
        exact Finset.disjoint_left.mp (hdisj hne_u) hx (heq ▸ hx)
      have hwalk_trans :
          ∀ {r₁ r₂ : ρpart.parts}, (partitionRowGraph ρpart ν).Walk r₁ r₂ →
            ∀ u₁ u₂ : Fin p,
              r₁.val = rows u₁ → r₂.val = rows u₂ → G.Reachable u₁ u₂ := by
        intro r₁ r₂ q
        induction q with
        | nil =>
          intro u₁ u₂ h1 h2
          rw [hrow_inj u₁ u₂ (h1.symm.trans h2)]
        | @cons r₁ r₂ r₃ hadj q' ihq =>
          intro u₁ u₃ h1 h3
          have hr₂_mem : r₂.val ∈ Finset.univ.image rows := by
            rw [← rowFinpartition_parts rows hdisj hne]
            exact r₂.property
          obtain ⟨u₂, _, hr₂⟩ := Finset.mem_image.mp hr₂_mem
          have hstep : G.Adj u₁ u₂ := by
            obtain ⟨hne_r, B, hBν, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
              (partitionRowGraph_adj ρpart ν r₁ r₂).mp hadj
            have hne_u : u₁ ≠ u₂ := fun hu ↦
              hne_r (Subtype.ext (h1.trans (hu ▸ hr₂)))
            have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
            have hyB : y ∈ B := (Finset.mem_inter.mp hy).1
            have hxu₁ : x.1 = u₁ := by
              have hxr : x ∈ rows u₁ := h1 ▸ (Finset.mem_inter.mp hx).2
              exact (Finset.mem_filter.mp hxr).2
            have hyu₂ : y.1 = u₂ := by
              have hyr : y ∈ rows u₂ := hr₂.symm ▸ (Finset.mem_inter.mp hy).2
              exact (Finset.mem_filter.mp hyr).2
            refine ⟨hne_u, ⟨B, hBν⟩, ?_⟩
            have hBeq := hep_eq ⟨B, hBν⟩
            dsimp at hBeq
            rw [hBeq] at hxB hyB
            rcases Finset.mem_insert.mp hxB with rfl | hx2 <;>
              rcases Finset.mem_insert.mp hyB with hy1 | hy2
            · rw [hy1] at hyu₂
              exact absurd (hxu₁.symm.trans hyu₂) hne_u
            · rw [Finset.mem_singleton.mp hy2] at hyu₂
              exact Or.inl ⟨hxu₁, hyu₂⟩
            · rw [Finset.mem_singleton.mp hx2] at hxu₁
              rw [hy1] at hyu₂
              exact Or.inr ⟨hyu₂, hxu₁⟩
            · rw [Finset.mem_singleton.mp hx2] at hxu₁
              rw [Finset.mem_singleton.mp hy2] at hyu₂
              exact absurd (hxu₁.symm.trans hyu₂) hne_u
          exact hstep.reachable.trans (ihq u₂ u₃ hr₂.symm h3)
      exact hwalk_trans w a b rfl rfl
    -- Every vertex `u : Fin p` has at least `2` distinct incident blocks in `ν.parts`.
    have hdeg_e : ∀ u : Fin p,
        2 ≤ (Finset.univ.filter fun B : ν.parts ↦ eu B = u ∨ ev B = u).card := by
      intro u
      have hcard_row : (rows u).card = ∑ i : Fin r, α u i := by
        have hbij : (rows u).card = Fintype.card ((i : Fin r) × Fin (α u i)) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun x hx ↦ ⟨x.2.1, (Finset.mem_filter.mp hx).2 ▸ x.2.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ heq ↦ by
              have h1 : x₁.1 = u := (Finset.mem_filter.mp hx₁).2
              have h2 : x₂.1 = u := (Finset.mem_filter.mp hx₂).2
              rcases x₁ with ⟨u₁, i₁, k₁⟩; rcases x₂ with ⟨u₂, i₂, k₂⟩
              dsimp at h1 h2; subst h1; subst h2
              rcases Sigma.mk.inj heq with ⟨rfl, hk⟩
              cases eq_of_heq hk
              rfl)
            (fun q _ ↦ ⟨⟨u, q⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        rw [hbij, Fintype.card_sigma]
        simp [Fintype.card_fin]
      have hle_card : (rows u).card ≤
          (Finset.univ.filter fun B : ν.parts ↦ eu B = u ∨ ev B = u).card := by
        have hU_ne : Finset.univ.biUnion rows ≠ ⊥ := by
          obtain ⟨z, hz⟩ := hne u
          exact Finset.Nonempty.ne_empty
            ⟨z, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hz⟩⟩
        refine Finset.card_le_card_of_injOn
          (fun x ↦ if hx : x ∈ Finset.univ.biUnion rows then
              ⟨ν.part x, ν.part_mem.mpr hx⟩
            else ⟨(ν.parts_nonempty hU_ne).choose, (ν.parts_nonempty hU_ne).choose_spec⟩)
          (fun x hx ↦ by
            have hx' : x ∈ rows u := Finset.mem_coe.mp hx
            have hxU : x ∈ Finset.univ.biUnion rows :=
              Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx'⟩
            dsimp only
            rw [dite_eq_left hxU]
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx_in : x ∈ ν.part x := ν.mem_part_self.mpr hxU
            have hBeq := hep_eq ⟨ν.part x, ν.part_mem.mpr hxU⟩
            dsimp at hBeq
            rw [hBeq] at hx_in
            have hxu : x.1 = u := (Finset.mem_filter.mp hx').2
            rcases Finset.mem_insert.mp hx_in with h1 | h2
            · exact Or.inl (by dsimp only [eu]; rw [← h1, hxu])
            · exact Or.inr (by dsimp only [ev]; rw [← Finset.mem_singleton.mp h2, hxu]))
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have hx₁' : x₁ ∈ rows u := Finset.mem_coe.mp hx₁
            have hx₂' : x₂ ∈ rows u := Finset.mem_coe.mp hx₂
            have hx₁U : x₁ ∈ Finset.univ.biUnion rows :=
              Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx₁'⟩
            have hx₂U : x₂ ∈ Finset.univ.biUnion rows :=
              Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx₂'⟩
            dsimp only at heq
            rw [dite_eq_left hx₁U, dite_eq_left hx₂U, Subtype.mk.injEq] at heq
            by_contra hne_x
            have hx₁_in : x₁ ∈ ν.part x₁ := ν.mem_part_self.mpr hx₁U
            have hx₂_in : x₂ ∈ ν.part x₁ := heq ▸ ν.mem_part_self.mpr hx₂U
            have hrow_eq : x₁.1 = x₂.1 :=
              ((Finset.mem_filter.mp hx₁').2).trans ((Finset.mem_filter.mp hx₂').2).symm
            exact hν_noloop (ν.part x₁) (ν.part_mem.mpr hx₁U)
              x₁ hx₁_in x₂ hx₂_in hne_x hrow_eq)
      have := hα2 u; omega
    -- Bound the `ν`-term by `tendsto_inv_rpow_sum_prod_corr_zero`.
    have hpeel := tendsto_inv_rpow_sum_prod_corr_zero hp eu ev hnoLoop_e hconn_e hdeg_e
      hρ_nonneg hρ_le_one hρ_sq
    refine squeeze_zero_norm (fun N ↦ ?_) hpeel
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    calc |∑ nvec : Fin p → Fin N,
            ∏ B ∈ ν.parts, jointCumulant B (fun x ω ↦ Y (nvec x.1).val ω x.2.1) P|
        ≤ ∑ nvec : Fin p → Fin N,
            |∏ B ∈ ν.parts, jointCumulant B (fun x ω ↦ Y (nvec x.1).val ω x.2.1) P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ nvec : Fin p → Fin N,
            ∏ B : ν.parts, ρ (Nat.dist (nvec (eu B)).val (nvec (ev B)).val) := by
          refine Finset.sum_le_sum fun nvec _ ↦ ?_
          rw [Finset.abs_prod, ← Finset.prod_coe_sort ν.parts]
          refine prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun B _ ↦ ?_
          have hBeq := hep_eq B
          rw [hBeq, jointCumulant_pair (hep_ne B)]
          have hm1 : MemLp (fun ω ↦ Y (nvec (ep1 B).1).val ω (ep1 B).2.1) 2 P :=
            ((hasGaussianLaw_vec_of_gp hgp _).eval _).memLp_two
          have hm2 : MemLp (fun ω ↦ Y (nvec (ep2 B).1).val ω (ep2 B).2.1) 2 P :=
            ((hasGaussianLaw_vec_of_gp hgp _).eval _).memLp_two
          have hcov_eq := covariance_eq_sub hm1 hm2
          simp only [Pi.mul_apply] at hcov_eq
          rw [← hcov_eq]
          exact hcov_le_ρ (nvec (eu B)).val (nvec (ev B)).val (ep1 B).2.1 (ep2 B).2.1
  -- Expand `diagCumulant p` over `Fin N × F` and pull out the finite sum over `Fin p → F`.
  have hexpand_diag : ∀ N : ℕ, 1 ≤ N →
      diagCumulant p (fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g (Y n ω)) P =
      ∑ αvec : Fin p → F, (∏ u : Fin p, w (αvec u).val) *
        (((N : ℝ) ^ (-(p : ℝ) / 2)) *
          ∑ nvec : Fin p → Fin N,
            jointCumulant Finset.univ (fun u ω ↦ Hprod (αvec u).val (Y (nvec u).val ω)) P) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [diagCumulant_const_mul]
    have hpow_eq : (((N : ℝ))⁻¹.sqrt) ^ p = (N : ℝ) ^ (-(p : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (-((1 : ℝ) / 2))) p, ← Real.rpow_mul hNpos.le]
      congr 1; ring
    rw [hpow_eq]
    have hsum_fn : (fun ω ↦ ∑ n ∈ Finset.range N, g (Y n ω)) =
        fun ω ↦ ∑ q ∈ (Finset.univ : Finset (Fin N)) ×ˢ F,
          w q.2 * Hprod q.2 (Y q.1.val ω) := by
      ext ω
      rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range (fun n ↦ g (Y n ω))]
      exact Finset.sum_congr rfl fun n _ ↦ hg_eq (Y n.val ω)
    rw [hsum_fn, diagCumulant_sum p ((Finset.univ : Finset (Fin N)) ×ˢ F)
      (fun q ↦ w q.2) (fun q ω ↦ Hprod q.2 (Y q.1.val ω))
      (fun q _ ↦ hHprod_mem q.2 q.1.val p)]
    -- Split `idx : Fin p → (univ ×ˢ F)` into `(αvec, nvec)`.
    let eidx : (Fin p → ((Finset.univ : Finset (Fin N)) ×ˢ F)) ≃
        ((Fin p → F) × (Fin p → Fin N)) :=
      { toFun := fun idx ↦ (fun u ↦ ⟨(idx u).val.2, (Finset.mem_product.mp (idx u).property).2⟩,
          fun u ↦ (idx u).val.1)
        invFun := fun ⟨αvec, nvec⟩ u ↦
          ⟨(nvec u, (αvec u).val), Finset.mem_product.mpr ⟨Finset.mem_univ _, (αvec u).property⟩⟩
        left_inv := fun idx ↦ by funext u; ext <;> rfl
        right_inv := fun ⟨αvec, nvec⟩ ↦ by ext u <;> rfl }
    rw [← Equiv.sum_comp eidx.symm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun αvec _ ↦ ?_
    simp only [eidx, Equiv.coe_fn_symm_mk]
    rw [← Finset.mul_sum]
    ring
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ αvec : Fin p → F, (∏ u : Fin p, w (αvec u).val) *
        (((N : ℝ) ^ (-(p : ℝ) / 2)) *
          ∑ nvec : Fin p → Fin N,
            jointCumulant Finset.univ (fun u ω ↦ Hprod (αvec u).val (Y (nvec u).val ω)) P))
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun αvec _ ↦ by
      simpa using (hαvec_zero αvec).const_mul (∏ u : Fin p, w (αvec u).val)
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hexpand_diag N hN).symm⟩)

/-- **Central limit theorem for finite Hermite polynomials of rank at least `2`**: for a
centered stationary Gaussian sequence `Y : ℕ → Ω → Fin r → ℝ` with standard product
Gaussian marginal `Y 0 ~ γ_r` and entrywise square-summable cross-covariances, any finite
linear combination `g` of multivariate Hermite basis functions of total degree `≥ 2` has
absolutely summable lag covariances, nonnegative long-run variance `σ²`, and satisfies the
central limit theorem `N⁻¹/² ∑_{n < N} g(Y n) →ᵈ N(0, σ²)`. -/
theorem tendstoInDistribution_hermite_poly_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {Y : ℕ → Ω → Fin r → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin r), ∫ ω, Y n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin r),
      cov[fun ω ↦ Y (n + k) ω i, fun ω ↦ Y n ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P])
    (hY0_law : P.map (Y 0) = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (hsum : ∀ i j : Fin r,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) ^ 2))
    (F : Finset (Fin r → ℕ)) (hF : ∀ α ∈ F, 2 ≤ ∑ i : Fin r, α i)
    (c : (Fin r → ℕ) → ℝ) :
    let g : (Fin r → ℝ) → ℝ := fun x ↦
      ∑ α ∈ F, c α * ∏ i : Fin r,
        Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)
    Summable (fun k : ℕ ↦
      |cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P]|) ∧
    0 ≤ Var[fun ω ↦ g (Y 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P] ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g (Y n ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0
        ((Var[fun ω ↦ g (Y 0 ω); P] +
          2 * ∑' k : ℕ,
            cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P]).toNNReal)) := by
  intro g
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  have hg_meas : Measurable g :=
    Finset.measurable_sum F fun α _ ↦ measurable_const.mul <|
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((Polynomial.continuous_aeval (Polynomial.hermite (α i)) :
          Continuous (fun t : ℝ ↦
            Polynomial.aeval t (Polynomial.hermite (α i)))).measurable.comp
            (measurable_pi_apply i)).div_const _
  have hg_memLp_all : ∀ k : ℕ, MemLp g k γr := fun k ↦ by
    refine memLp_finsetSum F fun α _ ↦ ?_
    have heq : (fun x : Fin r → ℝ ↦ c α * ∏ i : Fin r,
        Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) =
        fun x ↦ (c α / ∏ i : Fin r, Real.sqrt ((α i).factorial : ℝ)) *
          ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
      ext x; rw [Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
    rw [heq]
    exact (memLp_prod_hermite_pi_gaussianReal α k).const_mul _
  have hg_mean : ∫ x, g x ∂γr = 0 := by
    dsimp only [g]
    rw [integral_finsetSum F fun α _ ↦ by
      have heq : (fun x : Fin r → ℝ ↦ c α * ∏ i : Fin r,
          Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) =
          fun x ↦ (c α / ∏ i : Fin r, Real.sqrt ((α i).factorial : ℝ)) *
            ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
        ext x; rw [Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
      rw [heq]
      exact ((memLp_prod_hermite_pi_gaussianReal α 1).const_mul _).integrable (by simp)]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have heq : (fun x : Fin r → ℝ ↦ c α * ∏ i : Fin r,
        Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) =
        fun x ↦ (c α / ∏ i : Fin r, Real.sqrt ((α i).factorial : ℝ)) *
          ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
      ext x; rw [Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
    rw [heq, integral_const_mul, integral_prod_hermite_eq_zero_of_sum_ge_two (hF α hα), mul_zero]
  have hg_orth : ∀ j : Fin r, ∫ x, g x * x j ∂γr = 0 := fun j ↦ by
    have hxj : MemLp (fun x : Fin r → ℝ ↦ x j) 2 γr := by
      have hmp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) j
      exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving
        hmp
    have hexp : (fun x : Fin r → ℝ ↦ g x * x j) =
        fun x ↦ ∑ α ∈ F, (c α / ∏ i : Fin r, Real.sqrt ((α i).factorial : ℝ)) *
          ((∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i))) * x j) := by
      ext x; dsimp only [g]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.prod_div_distrib]; ring
    rw [hexp, integral_finsetSum F fun α _ ↦ by
      have hα2 : MemLp (fun x : Fin r → ℝ ↦
          ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i))) 2 γr := by
        simpa using memLp_prod_hermite_pi_gaussianReal α 2
      exact (hα2.integrable_mul hxj).const_mul _]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [integral_const_mul,
      integral_prod_hermite_mul_coord_eq_zero_of_sum_ge_two (hF α hα) j, mul_zero]
  obtain ⟨habs_sum, _, hvar_tend, hσ_nonneg⟩ :=
    summable_abs_cov_and_tendsto_variance_normalized_sum hgp hmean hstat hY0_law hsum
      hg_meas (hg_memLp_all 2) hg_mean hg_orth
  refine ⟨habs_sum, hσ_nonneg, ?_⟩
  let σsq : ℝ := Var[fun ω ↦ g (Y 0 ω); P] +
    2 * ∑' k : ℕ, cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P]
  have hYn_law : ∀ n : ℕ, P.map (Y n) = γr := fun n ↦
    ((identDistrib_vec_of_stat hgp hmean hstat n).map_eq).trans hY0_law
  have hgY_mem : ∀ (n k : ℕ), MemLp (fun ω ↦ g (Y n ω)) k P := fun n k ↦
    (memLp_map_measure_iff hg_meas.aestronglyMeasurable
      (hasGaussianLaw_vec_of_gp hgp n).aemeasurable).mp (hYn_law n ▸ hg_memLp_all k)
  have hgY_mean : ∀ n : ℕ, ∫ ω, g (Y n ω) ∂P = 0 := fun n ↦ by
    rw [← integral_map (hasGaussianLaw_vec_of_gp hgp n).aemeasurable
      hg_meas.aestronglyMeasurable, hYn_law n, hg_mean]
  let S : ℕ → Ω → ℝ :=
    fun N ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g (Y n ω)
  have hS_aemeas : ∀ N : ℕ, AEMeasurable (S N) P := fun N ↦
    aemeasurable_const.mul (Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
      hg_meas.comp_aemeasurable (hasGaussianLaw_vec_of_gp hgp n).aemeasurable)
  have hS_int_pow :
      ∀ k : ℕ, ∀ᶠ N in atTop, Integrable (fun ω ↦ (S N ω) ^ k) P := fun k ↦
    Eventually.of_forall fun N ↦ by
      have hS_mem : MemLp (S N) k P :=
        (memLp_finsetSum (Finset.range N) fun n _ ↦ hgY_mem n k).const_mul _
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hnorm_int := hS_mem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk)
          (ENNReal.natCast_ne_top k)
        refine hnorm_int.mono' ((hS_aemeas N).pow_const k).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow, ENNReal.toReal_natCast, Real.rpow_natCast,
          Real.norm_eq_abs]
  have hS_mean : Tendsto (fun N : ℕ ↦ ∫ ω, S N ω ∂P) atTop (𝓝 0) := by
    have h0 : ∀ N : ℕ, ∫ ω, S N ω ∂P = 0 := fun N ↦ by
      dsimp only [S]
      rw [integral_const_mul,
        integral_finsetSum _ fun n _ ↦ (hgY_mem n 1).integrable (by simp)]
      simp [hgY_mean]
    simp_rw [h0]
    exact tendsto_const_nhds
  have hS_var : Tendsto (fun N : ℕ ↦ ∫ ω, (S N ω) ^ 2 ∂P) atTop
      (𝓝 ((σsq.toNNReal : ℝ≥0) : ℝ)) := by
    rw [Real.coe_toNNReal σsq hσ_nonneg]
    exact hvar_tend
  exact tendstoInDistribution_gaussianReal_of_cumulants σsq.toNNReal hS_aemeas
    ⟨aemeasurable_id, Measure.map_id⟩ hS_int_pow hS_mean hS_var
    (fun p hp ↦ tendsto_diagCumulant_hermite_poly_zero hgp hmean hstat hY0_law hsum F hF c p hp)

end PaperLib.ProbabilityTheory
