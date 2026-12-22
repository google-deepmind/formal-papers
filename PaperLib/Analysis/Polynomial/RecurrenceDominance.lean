module

public import PaperLib.Analysis.Polynomial.LocalZeroLimits
public import PaperLib.Analysis.Polynomial.RecurrenceBinet

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.Analysis.Complex.Parameter.Deriv
import TauCeti.Analysis.Complex.Parameter.Series

/-!
# Analytic Root Branches and Cauchy Power-Series Dominance for Polynomial Recurrences

For an order-$k$ complex polynomial recurrence sequence $P_n \in \mathbb{C}[X]$ defined by
`Polynomial.linearRecurrenceSeq f init`, this module develops the local analytic theory of simple
characteristic root branches and the Cauchy power-series asymptotic expansion near a unique strictly
dominant root:

* `Polynomial.exists_analytic_isRoot_of_deriv_ne_zero`: holomorphic implicit-function continuation
  of any simple characteristic root $\mu_0$ of $\chi_f(x_0)$.
* `Polynomial.analyticOnNhd_linearRecurrenceDominantCoeff`: analyticity of the dominant Binet
  coefficient $\alpha_{\mathrm{dom}}(w, \psi(w))$ along any analytic simple-root branch $\psi$.
* `Polynomial.not_isLimitOfZeros_of_strict_dom_dominantCoeff_ne_zero`,
  `Polynomial.isLimitOfZeros_of_strict_dom_dominantCoeff_eq_zero`,
  `Polynomial.isLimitOfZeros_iff_dominantCoeff_eq_zero_of_strict_dom`: complete Cauchy
  power-series and Rouché characterization of zero-limit points admitting a unique strictly
  dominant characteristic root (even when subdominant characteristic roots coalesce).

## References

* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set
open scoped Polynomial Topology NNReal ENNReal

namespace Polynomial

/-! ### Analyticity of Characteristic Coefficients, Derivatives, and Simple Root Branches -/

private lemma analyticOnNhd_poly_eval (p : ℂ[X]) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ p.eval w) Set.univ :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr p.differentiable.differentiableOn

private lemma analyticOnNhd_poly_eval_comp (p : ℂ[X]) {ψ : ℂ → ℂ} {U : Set ℂ}
    (hψ : AnalyticOnNhd ℂ ψ U) :
    AnalyticOnNhd ℂ (fun w ↦ p.eval (ψ w)) U :=
  fun w hw ↦ (analyticOnNhd_poly_eval p (ψ w) (Set.mem_univ _)).comp (hψ w hw)

private lemma analyticOnNhd_fin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℂ) {U : Set E}
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) U) :
    AnalyticOnNhd ℂ (fun x ↦ ∑ i ∈ s, g i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    have hg_eq : (fun x ↦ ∑ i ∈ insert a s, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x :=
      _root_.funext fun _ ↦ Finset.sum_insert ha
    rw [hg_eq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_coeff_charPoly {k : ℕ} (f : Fin k → ℂ[X]) (i : ℕ) :
    AnalyticOnNhd ℂ (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) Set.univ := by
  rcases lt_trichotomy i k with hik | hik_eq | hki
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) =
        fun w ↦ -(f ⟨k - 1 - i, by omega⟩).eval w :=
      _root_.funext fun w ↦ coeff_linearRecurrenceCharPoly_of_lt hik f w
    rw [heq]
    exact (analyticOnNhd_poly_eval _).neg
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) = fun _ ↦ (1 : ℂ) := by
      ext w
      have hlc := (monic_linearRecurrenceCharPoly f w).leadingCoeff
      rw [leadingCoeff, natDegree_linearRecurrenceCharPoly] at hlc
      rwa [hik_eq]
    rw [heq]
    exact analyticOnNhd_const
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) = fun _ ↦ (0 : ℂ) := by
      ext w
      refine coeff_eq_zero_of_natDegree_lt ?_
      rwa [natDegree_linearRecurrenceCharPoly]
    rw [heq]
    exact analyticOnNhd_const

private lemma analyticOnNhd_eval_charPoly_comp {k : ℕ} (f : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U) :
    AnalyticOnNhd ℂ (fun w ↦ (linearRecurrenceCharPoly f w).eval (ψ w)) U := by
  have heq : (fun w ↦ (linearRecurrenceCharPoly f w).eval (ψ w)) =
      fun w ↦ ∑ i ∈ Finset.range (k + 1),
        (linearRecurrenceCharPoly f w).coeff i * (ψ w) ^ i := by
    ext w
    exact eval_eq_sum_range' (by rw [natDegree_linearRecurrenceCharPoly]; omega) (ψ w)
  rw [heq]
  refine analyticOnNhd_fin_sum (Finset.range (k + 1)) _ fun i _ ↦ ?_
  exact ((analyticOnNhd_coeff_charPoly f i).mono (Set.subset_univ U)).mul (hψ.pow i)

private lemma analyticOnNhd_eval_deriv_charPoly_comp {k : ℕ} (f : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U) :
    AnalyticOnNhd ℂ (fun w ↦ (linearRecurrenceCharPoly f w).derivative.eval (ψ w)) U := by
  rcases eq_or_ne k 0 with rfl | hk
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).derivative.eval (ψ w)) =
        fun _ ↦ (0 : ℂ) := by
      ext w
      rw [linearRecurrenceCharPoly_def, Finset.univ_eq_empty]
      simp
    rw [heq]
    exact analyticOnNhd_const
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).derivative.eval (ψ w)) =
        fun w ↦ ∑ i ∈ Finset.range k,
          (((i : ℕ) + 1 : ℂ) * (linearRecurrenceCharPoly f w).coeff (i + 1)) * (ψ w) ^ i := by
      ext w
      have hlt : (linearRecurrenceCharPoly f w).derivative.natDegree < k := by
        have hd := natDegree_derivative_linearRecurrenceCharPoly (Nat.pos_of_ne_zero hk) f w
        omega
      rw [eval_eq_sum_range' hlt (ψ w)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_derivative]
      ring
    rw [heq]
    refine analyticOnNhd_fin_sum (Finset.range k) _ fun i _ ↦ ?_
    exact (analyticOnNhd_const.mul ((analyticOnNhd_coeff_charPoly f (i + 1)).mono
      (Set.subset_univ U))).mul (hψ.pow i)

private lemma analyticOnNhd_divByMonic_coeff {k : ℕ} (f : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U) (m : ℕ) :
    AnalyticOnNhd ℂ
      (fun w ↦ (linearRecurrenceCharPoly f w /ₘ (X - C (ψ w))).coeff m) U := by
  have heq : (fun w ↦ (linearRecurrenceCharPoly f w /ₘ (X - C (ψ w))).coeff m) =
      fun w ↦ ∑ i ∈ Finset.Icc (m + 1) k,
        (ψ w) ^ (i - (m + 1)) * (linearRecurrenceCharPoly f w).coeff i := by
    ext w
    rw [coeff_divByMonic_X_sub_C, natDegree_linearRecurrenceCharPoly]
  rw [heq]
  refine analyticOnNhd_fin_sum (Finset.Icc (m + 1) k) _ fun i _ ↦ ?_
  exact (hψ.pow _).mul ((analyticOnNhd_coeff_charPoly f i).mono (Set.subset_univ U))

/-- Along any analytic branch $\psi$ on $U \subseteq \mathbb{C}$ satisfying
$(\chi_f(w))'(\psi(w)) \ne 0$ on $U$, the dominant Binet coefficient
$w \mapsto \alpha_{\mathrm{dom}}(w, \psi(w))$ is analytic on $U$. -/
theorem analyticOnNhd_linearRecurrenceDominantCoeff {k : ℕ} (f init : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U)
    (hderiv : ∀ w ∈ U, (linearRecurrenceCharPoly f w).derivative.eval (ψ w) ≠ 0) :
    AnalyticOnNhd ℂ (fun w ↦ linearRecurrenceDominantCoeff f init w (ψ w)) U := by
  have heq : (fun w ↦ linearRecurrenceDominantCoeff f init w (ψ w)) =
      fun w ↦ (∑ m : Fin k,
        (∑ i ∈ Finset.Icc ((m : ℕ) + 1) k,
          (ψ w) ^ (i - ((m : ℕ) + 1)) * (linearRecurrenceCharPoly f w).coeff i) *
          (init m).eval w) /
        (linearRecurrenceCharPoly f w).derivative.eval (ψ w) :=
    _root_.funext fun w ↦ linearRecurrenceDominantCoeff_eq_sum_Icc_div_deriv f init w (ψ w)
  rw [heq]
  refine AnalyticOnNhd.div ?_ (analyticOnNhd_eval_deriv_charPoly_comp f hψ) hderiv
  refine analyticOnNhd_fin_sum Finset.univ _ fun m _ ↦ ?_
  have hq : AnalyticOnNhd ℂ
      (fun w ↦ ∑ i ∈ Finset.Icc ((m : ℕ) + 1) k,
        (ψ w) ^ (i - ((m : ℕ) + 1)) * (linearRecurrenceCharPoly f w).coeff i) U :=
    analyticOnNhd_fin_sum (Finset.Icc ((m : ℕ) + 1) k) _ fun i _ ↦
      (hψ.pow _).mul ((analyticOnNhd_coeff_charPoly f i).mono (Set.subset_univ U))
  exact hq.mul ((analyticOnNhd_poly_eval (init m)).mono (Set.subset_univ U))

private lemma differentiable_charPoly_eval {k : ℕ} (f : Fin k → ℂ[X]) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ (linearRecurrenceCharPoly f p.1).eval p.2) := by
  have hsum : ∀ s : Finset (Fin k),
      Differentiable ℂ (fun p : ℂ × ℂ ↦
        ∑ j ∈ s, (f j).eval p.1 * p.2 ^ (k - 1 - (j : ℕ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [show (fun p : ℂ × ℂ ↦ ∑ j ∈ insert a s, (f j).eval p.1 * p.2 ^ (k - 1 - (j : ℕ))) =
          fun p ↦ (f a).eval p.1 * p.2 ^ (k - 1 - (a : ℕ)) +
            ∑ j ∈ s, (f j).eval p.1 * p.2 ^ (k - 1 - (j : ℕ)) from
        _root_.funext fun _ ↦ Finset.sum_insert ha]
      exact (((f a).differentiable.comp differentiable_fst).mul
        (differentiable_snd.pow _)).add ih
  have heq : (fun p : ℂ × ℂ ↦ (linearRecurrenceCharPoly f p.1).eval p.2) =
      fun p : ℂ × ℂ ↦ p.2 ^ k - ∑ j : Fin k, (f j).eval p.1 * p.2 ^ (k - 1 - (j : ℕ)) := by
    ext ⟨w, z⟩
    rw [linearRecurrenceCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum]
    simp
  rw [heq]
  exact (differentiable_snd.pow k).sub (hsum Finset.univ)

/-- Holomorphic implicit-function continuation of a simple characteristic root: if $\mu_0$ is a
root of `linearRecurrenceCharPoly f x₀` with $(\chi_f(x_0))'(\mu_0) \ne 0$, there is a locally
analytic branch $\psi$ on a neighborhood of $x_0$ with $\psi(x_0) = \mu_0$ solving
$\chi_f(w)(\psi(w)) = 0$ and $(\chi_f(w))'(\psi(w)) \ne 0$. -/
theorem exists_analytic_isRoot_of_deriv_ne_zero {k : ℕ} (f : Fin k → ℂ[X]) (x₀ μ₀ : ℂ)
    (hroot : (linearRecurrenceCharPoly f x₀).IsRoot μ₀)
    (hderiv : (linearRecurrenceCharPoly f x₀).derivative.eval μ₀ ≠ 0) :
    ∃ ψ : ℂ → ℂ,
      (∀ᶠ w in 𝓝 x₀, AnalyticAt ℂ ψ w) ∧
      ψ x₀ = μ₀ ∧
      (∀ᶠ w in 𝓝 x₀, (linearRecurrenceCharPoly f w).IsRoot (ψ w)) ∧
      (∀ᶠ w in 𝓝 x₀, (linearRecurrenceCharPoly f w).derivative.eval (ψ w) ≠ 0) := by
  let G : ℂ × ℂ → ℂ := fun p ↦ (linearRecurrenceCharPoly f p.1).eval p.2
  have hG_diff : Differentiable ℂ G := differentiable_charPoly_eval f
  let u : ℂ × ℂ := (x₀, μ₀)
  have hGu : G u = 0 := IsRoot.def.mp hroot
  let d : ℂ := (linearRecurrenceCharPoly f x₀).derivative.eval μ₀
  have hinr_eq : (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ) =
      ContinuousLinearMap.inr ℂ ℂ ℂ := by ext <;> simp
  have hinr : HasFDerivAt (fun μ : ℂ ↦ (x₀, μ)) (ContinuousLinearMap.inr ℂ ℂ ℂ) μ₀ :=
    hinr_eq ▸ (hasFDerivAt_const x₀ μ₀).prodMk (hasFDerivAt_id μ₀)
  have hcomp₁ : HasFDerivAt (fun μ : ℂ ↦ (linearRecurrenceCharPoly f x₀).eval μ)
      (fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) μ₀ :=
    (hG_diff u).hasFDerivAt.comp μ₀ hinr
  have hcomp₂ : HasFDerivAt (fun μ : ℂ ↦ (linearRecurrenceCharPoly f x₀).eval μ)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d) μ₀ :=
    ((linearRecurrenceCharPoly f x₀).hasDerivAt μ₀).hasFDerivAt
  have hfderiv_eq : fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d := hcomp₁.unique hcomp₂
  have hinv : (fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hfderiv_eq]
    let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofContinuousLinearMap
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d⁻¹)
      (by
        ext
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul]
        exact inv_mul_cancel₀ hderiv)
      (by
        ext
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul]
        exact mul_inv_cancel₀ hderiv)
    exact ⟨e, rfl⟩
  obtain ⟨ϕ, hϕ_an, hϕ_val, hϕ_eq, -⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (Filter.Eventually.of_forall fun p ↦ hG_diff p) hinv
  have hemb_cont : Continuous (fun w : ℂ ↦ (w, (0 : ℂ))) := continuous_id.prodMk continuous_const
  have hemb_at : Tendsto (fun w : ℂ ↦ (w, (0 : ℂ))) (𝓝 x₀) (𝓝 (u.1, G u)) := by
    rw [show (u.1, G u) = (x₀, (0 : ℂ)) by simp [u, hGu]]
    exact hemb_cont.continuousAt
  let ψ : ℂ → ℂ := fun w ↦ ϕ (w, 0)
  have hψ_an : ∀ᶠ w in 𝓝 x₀, AnalyticAt ℂ ψ w :=
    (hemb_at.eventually hϕ_an).mono fun w hw ↦
      AnalyticAt.comp hw ((analyticAt_id (z := w)).prod analyticAt_const)
  have hψ_val : ψ x₀ = μ₀ := by simpa [ψ, u, hGu] using hϕ_val
  have hψ_root : ∀ᶠ w in 𝓝 x₀, (linearRecurrenceCharPoly f w).IsRoot (ψ w) :=
    (hemb_at.eventually hϕ_eq).mono fun w hw ↦ by simpa [ψ, G, IsRoot.def] using hw
  have hψ_deriv : ∀ᶠ w in 𝓝 x₀, (linearRecurrenceCharPoly f w).derivative.eval (ψ w) ≠ 0 := by
    obtain ⟨r, hr, hr_an⟩ := Metric.eventually_nhds_iff.mp hψ_an
    have hder_an : AnalyticOnNhd ℂ
        (fun w ↦ (linearRecurrenceCharPoly f w).derivative.eval (ψ w)) (ball x₀ r) :=
      analyticOnNhd_eval_deriv_charPoly_comp f fun w hw ↦ hr_an (mem_ball.mp hw)
    exact (hder_an x₀ (mem_ball_self hr)).continuousAt.eventually_ne
      (by simpa [hψ_val] using hderiv)
  exact ⟨ψ, hψ_an, hψ_val, hψ_root, hψ_deriv⟩

/-! ### Polynomial Reversal and Generating-Function Identities -/

private noncomputable def revPoly (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

private lemma eval_revPoly_eq_pow_mul_eval_inv {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {t : ℂ} (ht : t ≠ 0) :
    (revPoly d p).eval t = t ^ d * p.eval t⁻¹ := by
  have heval_p : p.eval t⁻¹ = ∑ i ∈ Finset.range (d + 1), p.coeff i * (t⁻¹) ^ i :=
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) t⁻¹
  rw [revPoly, eval_finsetSum, heval_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
  have hpow : t ^ d = t ^ (d - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hpow]
  have hti : t ^ i ≠ 0 := pow_ne_zero i ht
  field_simp

private lemma poly_eq_of_infinite_eval_eq {p q : ℂ[X]} {S : Set ℂ} (hS : S.Infinite)
    (heval : ∀ z ∈ S, p.eval z = q.eval z) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hfin : {z : ℂ | (p - q).eval z = 0}.Finite := by
    have heq : {z : ℂ | (p - q).eval z = 0} = ((p - q).roots.toFinset : Set ℂ) := by
      ext z
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub, IsRoot.def]
    rw [heq]
    exact (p - q).roots.toFinset.finite_toSet
  exact hS (hfin.subset fun z hz ↦ by simp [eval_sub, heval z hz])

private lemma revPoly_mul {d₁ d₂ : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ d₁)
    (hq : q.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (p * q) = revPoly d₁ p * revPoly d₂ q := by
  apply poly_eq_of_infinite_eval_eq (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)))
  intro t ht
  have ht0 : t ≠ 0 := ht.2
  have hpq : (p * q).natDegree ≤ d₁ + d₂ := (natDegree_mul_le).trans (Nat.add_le_add hp hq)
  rw [eval_revPoly_eq_pow_mul_eval_inv hpq ht0]
  simp_rw [eval_mul]
  rw [eval_revPoly_eq_pow_mul_eval_inv hp ht0, eval_revPoly_eq_pow_mul_eval_inv hq ht0, pow_add]
  ring

private lemma revPoly_X_sub_C (μ : ℂ) :
    revPoly 1 (X - C μ) = 1 - C μ * X := by
  rw [revPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X, coeff_C]
  ring

private lemma revPoly_prod_X_sub_C {ι : Type*} (s : Finset ι) (lam : ι → ℂ) :
    revPoly s.card (∏ i ∈ s, (X - C (lam i))) = ∏ i ∈ s, (1 - C (lam i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revPoly]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm s.card 1]
    have hdeg_a : (X - C (lam a)).natDegree ≤ 1 := (natDegree_X_sub_C (lam a)).le
    have hdeg_s : (∏ i ∈ s, (X - C (lam i))).natDegree ≤ s.card := by
      rw [natDegree_finsetProd_X_sub_C_eq_card]
    rw [revPoly_mul hdeg_a hdeg_s, revPoly_X_sub_C, ih]

private lemma coeff_revPoly_of_le {d i : ℕ} (hi : i ≤ d) (q : ℂ[X]) :
    (revPoly d q).coeff i = q.coeff (d - i) := by
  rw [revPoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (d - i)]
  · rw [ite_eq_left_iff]
    intro hne
    exfalso
    exact hne (by omega)
  · intro r hr hne
    rw [Finset.mem_range] at hr
    rw [ite_eq_right_iff]
    intro heq
    exfalso
    exact hne (by omega)
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

private lemma coeff_divByMonic_X_sub_C_of_le {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (c : ℂ) (m : ℕ) :
    (p /ₘ (X - C c)).coeff m =
      ∑ i ∈ Finset.Icc (m + 1) d, c ^ (i - (m + 1)) * p.coeff i := by
  rw [coeff_divByMonic_X_sub_C]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hp) fun i hi₁ hi₂ ↦ ?_
  rw [Finset.mem_Icc] at hi₁ hi₂
  have hgt : p.natDegree < i := by omega
  rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma revPoly_charPoly {k : ℕ} (f : Fin k → ℂ[X]) (w : ℂ) :
    revPoly k (linearRecurrenceCharPoly f w) =
      1 - ∑ j : Fin k, C ((f j).eval w) * X ^ ((j : ℕ) + 1) := by
  rw [revPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hck : (linearRecurrenceCharPoly f w).coeff k = 1 := by
    have hlc := (monic_linearRecurrenceCharPoly f w).leadingCoeff
    rwa [leadingCoeff, natDegree_linearRecurrenceCharPoly] at hlc
  rw [hck, C_1, add_comm]
  have hsum :
      (∑ i ∈ Finset.range k, C ((linearRecurrenceCharPoly f w).coeff i) * X ^ (k - i)) =
        -∑ j : Fin k, C ((f j).eval w) * X ^ ((j : ℕ) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    let e : Fin k ≃ Fin k :=
      { toFun := fun i ↦ ⟨k - 1 - (i : ℕ), by have := i.isLt; omega⟩
        invFun := fun j ↦ ⟨k - 1 - (j : ℕ), by have := j.isLt; omega⟩
        left_inv := fun i ↦ by ext; dsimp; have := i.isLt; omega
        right_inv := fun j ↦ by ext; dsimp; have := j.isLt; omega }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < k := j.isLt
    rw [coeff_linearRecurrenceCharPoly_of_lt (e.symm j).isLt f w]
    have hj_idx : (⟨k - 1 - ((e.symm j : Fin k) : ℕ),
        by have := (e.symm j).isLt; omega⟩ : Fin k) = j := by
      ext; dsimp [e]; omega
    have hpow : k - ((e.symm j : Fin k) : ℕ) = (j : ℕ) + 1 := by
      dsimp [e]; omega
    rw [hj_idx, hpow, C_neg, neg_mul]
  rw [hsum, sub_eq_add_neg]

private noncomputable def genDenom {k : ℕ} (f : Fin k → ℂ[X]) (w : ℂ) : ℂ[X] :=
  1 - ∑ j : Fin k, C ((f j).eval w) * X ^ ((j : ℕ) + 1)

private noncomputable def genNum {k : ℕ} (f init : Fin k → ℂ[X]) (w : ℂ) : ℂ[X] :=
  ∑ m : Fin k,
    C ((init m).eval w -
      ∑ j : Fin k, if (j : ℕ) < (m : ℕ) then
        (f j).eval w * (init ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩).eval w
      else 0) *
      X ^ (m : ℕ)

private lemma natDegree_genNum_lt {k : ℕ} (hk : 1 ≤ k) (f init : Fin k → ℂ[X]) (w : ℂ) :
    (genNum f init w).natDegree < k := by
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hk, fun m _ ↦ ?_⟩
  exact (natDegree_C_mul_X_pow_le _ _).trans_lt m.isLt

private lemma coeff_genNum_of_lt {k m : ℕ} (hm : m < k) (f init : Fin k → ℂ[X]) (w : ℂ) :
    (genNum f init w).coeff m =
      (init ⟨m, hm⟩).eval w -
        ∑ j : Fin k, if (j : ℕ) < m then
          (f j).eval w * (init ⟨m - 1 - (j : ℕ), by omega⟩).eval w
        else 0 := by
  rw [genNum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · split_ifs with heq
    · rfl
    · exfalso; dsimp only at heq; omega
  · intro i _ hi
    split_ifs with heq
    · exfalso; apply hi; ext; exact heq.symm
    · rfl
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma analyticOnNhd_coeff_genNum {k : ℕ} (f init : Fin k → ℂ[X]) (i : ℕ) :
    AnalyticOnNhd ℂ (fun w ↦ (genNum f init w).coeff i) Set.univ := by
  by_cases hik : i < k
  · have heq : (fun w ↦ (genNum f init w).coeff i) = fun w ↦
        (init ⟨i, hik⟩).eval w -
          ∑ j : Fin k, if (j : ℕ) < i then
            (f j).eval w * (init ⟨i - 1 - (j : ℕ), by omega⟩).eval w
          else 0 :=
      _root_.funext fun w ↦ coeff_genNum_of_lt hik f init w
    rw [heq]
    refine (analyticOnNhd_poly_eval _).sub
      (analyticOnNhd_fin_sum Finset.univ _ fun j _ ↦ ?_)
    by_cases hji : (j : ℕ) < i
    · simp only [hji, ↓reduceIte]
      exact (analyticOnNhd_poly_eval _).mul (analyticOnNhd_poly_eval _)
    · simp only [hji, ↓reduceIte]
      exact analyticOnNhd_const
  · have heq : (fun w ↦ (genNum f init w).coeff i) = fun _ ↦ (0 : ℂ) := by
      ext w
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [genNum]
      · exact coeff_eq_zero_of_natDegree_lt
          ((natDegree_genNum_lt hk f init w).trans_le (not_lt.mp hik))
    rw [heq]
    exact analyticOnNhd_const

private lemma genNum_eval_inv_eq {k : ℕ} (hk : 1 ≤ k) (f init : Fin k → ℂ[X]) (w μ : ℂ)
    (hμ : μ ≠ 0) :
    (genNum f init w).eval μ⁻¹ =
      (μ⁻¹) ^ (k - 1) *
        ∑ r : Fin k,
          ((linearRecurrenceCharPoly f w /ₘ (X - C μ)).coeff (r : ℕ)) * (init r).eval w := by
  let a : Fin k → ℂ := fun r ↦ (init r).eval w
  let q : Fin k → ℂ := fun r ↦ (linearRecurrenceCharPoly f w /ₘ (X - C μ)).coeff (r : ℕ)
  have hN : (genNum f init w).eval μ⁻¹ =
      (μ⁻¹) ^ (k - 1) * ∑ m : Fin k,
        (a m - ∑ j : Fin k, if (j : ℕ) < (m : ℕ) then
          (f j).eval w * a ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩
        else 0) * μ ^ (k - 1 - (m : ℕ)) := by
    rw [genNum, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : (m : ℕ) < k := m.isLt
    rw [eval_mul, eval_C, eval_pow, eval_X, ← mul_assoc, mul_comm ((μ⁻¹) ^ (k - 1)), mul_assoc]
    congr 1
    have h1 : (m : ℕ) + (k - 1 - (m : ℕ)) = k - 1 := by omega
    calc (μ⁻¹) ^ (m : ℕ)
        = (μ⁻¹) ^ (m : ℕ) * (μ⁻¹ * μ) ^ (k - 1 - (m : ℕ)) := by
          rw [inv_mul_cancel₀ hμ, one_pow, mul_one]
      _ = (μ⁻¹) ^ ((m : ℕ) + (k - 1 - (m : ℕ))) * μ ^ (k - 1 - (m : ℕ)) := by
          rw [mul_pow, pow_add, mul_assoc]
      _ = (μ⁻¹) ^ (k - 1) * μ ^ (k - 1 - (m : ℕ)) := by rw [h1]
  rw [hN]
  congr 1
  have hsplit_sum :
      (∑ m : Fin k,
        (a m - ∑ j : Fin k, if (j : ℕ) < (m : ℕ) then
          (f j).eval w * a ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩
        else 0) * μ ^ (k - 1 - (m : ℕ))) =
        (∑ r : Fin k, a r * μ ^ (k - 1 - (r : ℕ))) -
          ∑ m : Fin k, ∑ j : Fin k,
            (if (j : ℕ) < (m : ℕ) then
              (f j).eval w * μ ^ (k - 1 - (m : ℕ)) *
                a ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩
            else 0) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hswap :
      (∑ m : Fin k, ∑ j : Fin k,
        (if (j : ℕ) < (m : ℕ) then
          (f j).eval w * μ ^ (k - 1 - (m : ℕ)) *
            a ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩
        else 0)) =
        ∑ r : Fin k, a r * ∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
          (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0 := by
    let S := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ (p.2 : ℕ) < (p.1 : ℕ)
    have hL :
        (∑ m : Fin k, ∑ j : Fin k,
          (if (j : ℕ) < (m : ℕ) then
            (f j).eval w * μ ^ (k - 1 - (m : ℕ)) *
              a ⟨(m : ℕ) - 1 - (j : ℕ), by have := m.isLt; omega⟩
          else 0)) =
          ∑ p ∈ S,
            ((f p.2).eval w * μ ^ (k - 1 - (p.1 : ℕ))) *
              a ⟨(p.1 : ℕ) - 1 - (p.2 : ℕ), by have := p.1.isLt; omega⟩ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hR :
        (∑ r : Fin k, a r * ∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
          (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0) =
          ∑ p ∈ S,
            a ⟨(p.1 : ℕ) - 1 - (p.2 : ℕ), by have := p.1.isLt; omega⟩ *
              ((f p.2).eval w * μ ^ (k - 1 - (p.1 : ℕ))) := by
      let T := (Finset.univ : Finset (Fin k × Fin k)).filter
        fun p ↦ (p.2 : ℕ) < k - 1 - (p.1 : ℕ)
      have hT :
          (∑ r : Fin k, a r * ∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
            (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0) =
            ∑ p ∈ T, a p.1 * ((f p.2).eval w * μ ^ (k - 2 - (p.1 : ℕ) - (p.2 : ℕ))) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hT]
      refine Finset.sum_bij (fun p hp ↦ (⟨(p.1 : ℕ) + 1 + (p.2 : ℕ), by
          have := p.1.isLt; have := p.2.isLt; simp only [T, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp; omega⟩, p.2))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at h
        ext
        · exact by omega
        · exact h.2
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨(q.1 : ℕ) - 1 - (q.2 : ℕ), by have := q.1.isLt; omega⟩, q.2), ?_, ?_⟩
        · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have := q.1.isLt; omega
        · ext
          · dsimp; have := q.1.isLt; omega
          · rfl
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hr : (⟨(p.1 : ℕ) + 1 + (p.2 : ℕ) - 1 - (p.2 : ℕ), by
            have := p.1.isLt; omega⟩ : Fin k) = p.1 := by ext; dsimp; omega
        have hpow : k - 2 - (p.1 : ℕ) - (p.2 : ℕ) = k - 1 - ((p.1 : ℕ) + 1 + (p.2 : ℕ)) := by
          have := p.1.isLt; omega
        dsimp only
        rw [hr, hpow]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hq_formula : ∀ r : Fin k,
      q r = μ ^ (k - 1 - (r : ℕ)) -
        ∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
          (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0 := fun r ↦ by
    dsimp [q]
    rw [coeff_divByMonic_X_sub_C, natDegree_linearRecurrenceCharPoly]
    have hsplit_icc : Finset.Icc ((r : ℕ) + 1) k = insert k (Finset.Ico ((r : ℕ) + 1) k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      have hr : (r : ℕ) < k := r.isLt
      omega
    rw [hsplit_icc, Finset.sum_insert (fun h ↦ by simp at h)]
    have hck : (linearRecurrenceCharPoly f w).coeff k = 1 := by
      have hlc := (monic_linearRecurrenceCharPoly f w).leadingCoeff
      rwa [leadingCoeff, natDegree_linearRecurrenceCharPoly] at hlc
    rw [hck, mul_one, show μ ^ (k - ((r : ℕ) + 1)) = μ ^ (k - 1 - (r : ℕ)) by
      congr 1; omega, sub_eq_add_neg]
    congr 1
    let U := Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < k - 1 - (r : ℕ))
    have hU : (∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
          (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0) =
        ∑ j ∈ U, (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) := by
      rw [Finset.sum_filter]
    rw [hU, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i hi ↦ ⟨k - 1 - i, by
        simp only [Finset.mem_Ico] at hi; omega⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_Ico] at hi
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      have := r.isLt; omega
    · simp only [Finset.mem_Ico] at hi₁ hi₂
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨k - 1 - (j : ℕ), ?_, ?_⟩
      · simp only [Finset.mem_Ico]; have := j.isLt; have := r.isLt; omega
      · ext; have := j.isLt; dsimp; omega
    · simp only [Finset.mem_Ico] at hi
      rw [coeff_linearRecurrenceCharPoly_of_lt hi.2 f w, mul_neg, mul_comm]
      have hpow : i - ((r : ℕ) + 1) = k - 2 - (r : ℕ) - (k - 1 - i) := by
        have := r.isLt; omega
      rw [hpow]
  rw [hsplit_sum, hswap]
  calc (∑ r : Fin k, a r * μ ^ (k - 1 - (r : ℕ))) -
        (∑ r : Fin k, a r * (∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
          (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0))
      = ∑ r : Fin k, a r * (μ ^ (k - 1 - (r : ℕ)) -
          (∑ j : Fin k, if (j : ℕ) < k - 1 - (r : ℕ) then
            (f j).eval w * μ ^ (k - 2 - (r : ℕ) - (j : ℕ)) else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin k, q r * a r := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [← hq_formula r, mul_comm]

private lemma genNum_sub_const_mul_revPoly_div {k : ℕ} (hk : 1 ≤ k) (f init : Fin k → ℂ[X])
    (w μ : ℂ) (hμ : μ ≠ 0) (hroot : (linearRecurrenceCharPoly f w).IsRoot μ)
    (hderiv : (linearRecurrenceCharPoly f w).derivative.eval μ ≠ 0) :
    let Q := linearRecurrenceCharPoly f w /ₘ (X - C μ)
    let Qrev := revPoly (k - 1) Q
    let α := linearRecurrenceDominantCoeff f init w μ
    let R := C (-μ⁻¹) * ((genNum f init w - C α * Qrev) /ₘ (X - C μ⁻¹))
    genNum f init w = C α * Qrev + (1 - C μ * X) * R ∧
    R.natDegree ≤ k - 2 ∧
    genDenom f w = (1 - C μ * X) * Qrev := by
  intro Q Qrev α R
  have hdvd : (X - C μ) ∣ linearRecurrenceCharPoly f w := dvd_iff_isRoot.mpr hroot
  have hmul_Q : (X - C μ) * Q = linearRecurrenceCharPoly f w :=
    mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul_Q
    exact (monic_linearRecurrenceCharPoly f w).ne_zero hmul_Q.symm
  have hQ_deg : Q.natDegree = k - 1 := by
    have hdeg := natDegree_mul (X_sub_C_ne_zero μ) hQ_ne
    rw [hmul_Q, natDegree_linearRecurrenceCharPoly, natDegree_X_sub_C] at hdeg
    omega
  have hD_eq : genDenom f w = (1 - C μ * X) * Qrev := by
    have hr := revPoly_mul (natDegree_X_sub_C μ).le hQ_deg.le
    rw [hmul_Q, show 1 + (k - 1) = k by omega, revPoly_charPoly f w, revPoly_X_sub_C] at hr
    exact hr
  have hQrev_inv : Qrev.eval μ⁻¹ = (μ⁻¹) ^ (k - 1) * Q.eval μ := by
    have hr := eval_revPoly_eq_pow_mul_eval_inv hQ_deg.le (inv_ne_zero hμ)
    rwa [inv_inv] at hr
  have hQ_eval : Q.eval μ ≠ 0 := by
    rwa [eval_divByMonic_X_sub_C_self]
  have hnum_inv : (genNum f init w - C α * Qrev).eval μ⁻¹ = 0 := by
    rw [eval_sub, eval_mul, eval_C, hQrev_inv, genNum_eval_inv_eq hk f init w μ hμ]
    have hα : α * Q.eval μ =
        ∑ r : Fin k, Q.coeff (r : ℕ) * (init r).eval w := by
      dsimp [α]
      rw [linearRecurrenceDominantCoeff_def]
      exact div_mul_cancel₀ _ hQ_eval
    rw [← hα]
    ring
  have hrem_div : (X - C μ⁻¹) * ((genNum f init w - C α * Qrev) /ₘ (X - C μ⁻¹)) =
      genNum f init w - C α * Qrev :=
    mul_divByMonic_eq_iff_isRoot.mpr hnum_inv
  have hfactor : (1 - C μ * X) * C (-μ⁻¹) = X - C μ⁻¹ := by
    calc (1 - C μ * X) * C (-μ⁻¹)
        = C (-μ⁻¹) - X * (C μ * C (-μ⁻¹)) := by ring
      _ = -C μ⁻¹ - X * (-1) := by rw [← C_mul, mul_neg, mul_inv_cancel₀ hμ, C_neg, C_neg, C_1]
      _ = X - C μ⁻¹ := by ring
  have hN_eq : genNum f init w = C α * Qrev + (1 - C μ * X) * R := by
    dsimp [R]
    rw [← mul_assoc, hfactor, hrem_div]
    ring
  have hR_deg : R.natDegree ≤ k - 2 := by
    have hQrev_deg : Qrev.natDegree ≤ k - 1 := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hsub_deg : (genNum f init w - C α * Qrev).natDegree ≤ k - 1 :=
      (natDegree_sub_le _ _).trans (max_le (Nat.le_pred_of_lt (natDegree_genNum_lt hk f init w))
        ((natDegree_C_mul_le _ _).trans hQrev_deg))
    have hdiv_deg : ((genNum f init w - C α * Qrev) /ₘ (X - C μ⁻¹)).natDegree ≤ k - 2 := by
      rw [natDegree_divByMonic _ (monic_X_sub_C μ⁻¹), natDegree_X_sub_C]
      omega
    exact (natDegree_C_mul_le _ _).trans hdiv_deg
  exact ⟨hN_eq, hR_deg, hD_eq⟩

/-! ### Cauchy Power-Series Expansion for a Unique Strictly Dominant Root -/

private lemma infinite_ball_complex (x : ℂ) {r : ℝ} (hr : 0 < r) : (Metric.ball x r).Infinite := by
  let ι : ℕ → ℂ := fun n ↦ x + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : ((n : ℝ) + 2) = ((m : ℝ) + 2) :=
      mul_left_cancel₀ hr.ne' <| by
        calc r * ((n : ℝ) + 2) = r / ((m : ℝ) + 2) * ((m : ℝ) + 2) * ((n : ℝ) + 2) := by
              rw [div_mul_cancel₀ _ hm2.ne']
          _ = r / ((n : ℝ) + 2) * ((n : ℝ) + 2) * ((m : ℝ) + 2) := by
              rw [h2]; ring
          _ = r * ((m : ℝ) + 2) := by rw [div_mul_cancel₀ _ hn2.ne']
    exact_mod_cast add_right_cancel hdiv.symm
  have hmem : Set.range ι ⊆ Metric.ball x r := by
    rintro _ ⟨n, rfl⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr hn2
  exact (Set.infinite_range_of_injective hinj).mono hmem

private lemma eq_zero_of_ball_hasSum_zero {δ : ℝ} (hδ : 0 < δ) {e : ℕ → ℂ}
    (hsum : ∀ t ∈ Metric.ball (0 : ℂ) δ, HasSum (fun n ↦ e n * t ^ n) 0) :
    ∀ n : ℕ, e n = 0 := by
  let r : ℝ≥0 := ⟨δ / 2, by linarith⟩
  have hr_pos : (0 : ℝ≥0) < r := by
    change 0 < δ / 2; linarith
  let t₀ : ℂ := ((r : ℝ) : ℂ)
  have ht₀ : t₀ ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (r : ℝ) from r.val_nonneg)]
    change δ / 2 < δ; linarith
  have h_tend : Tendsto (fun n ↦ ‖FormalMultilinearSeries.ofScalars ℂ e n‖ * (r : ℝ) ^ n)
      atTop (𝓝 0) := by
    have htend0 : Tendsto (fun n ↦ ‖e n * t₀ ^ n‖) atTop (𝓝 0) := by
      have h0 := (hsum t₀ ht₀).summable.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite
      simpa using h0.norm
    refine htend0.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg r)]
  have hrad : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ e).radius :=
    FormalMultilinearSeries.le_radius_of_tendsto _ h_tend
  have hfp : HasFPowerSeriesOnBall (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ e) 0 r :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr hr_pos
      hasSum := fun {y} hy ↦ by
        have hy_ball : y ∈ Metric.ball (0 : ℂ) δ := by
          rw [Metric.mem_eball, edist_zero_right] at hy
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : ‖y‖ < (r : ℝ) := by exact_mod_cast hy
          have h2 : (r : ℝ) < δ := by change δ / 2 < δ; linarith
          linarith
        have hs := hsum y hy_ball
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] at hs ⊢
        exact hs }
  have he_series : FormalMultilinearSeries.ofScalars ℂ e = 0 := hfp.hasFPowerSeriesAt.eq_zero
  have he_fun : e = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ) (𝕜 := ℂ)).mp he_series
  intro n
  exact congrFun he_fun n

private lemma hasSum_shift_add {t a : ℂ} {b : ℕ → ℂ} {S : ℂ}
    (hS : HasSum (fun n ↦ b n * t ^ n) S) (m : ℕ) :
    HasSum (fun n ↦ (if m ≤ n then a * b (n - m) else 0) * t ^ n) (a * t ^ m * S) := by
  have hmul := (hS.mul_left (a * t ^ m))
  have hshifted :
      HasSum (fun n ↦ (if m ≤ n + m then a * b (n + m - m) * t ^ (n + m) else 0))
        (a * t ^ m * S) := by
    refine hmul.congr_fun fun n ↦ ?_
    have hle : m ≤ n + m := Nat.le_add_left m n
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_comm n m, pow_add]
    ring
  have hsum0 : ∑ i ∈ Finset.range m, (if m ≤ i then a * b (i - m) else 0) * t ^ i = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hnot : ¬ m ≤ k := not_le.mpr hk
    simp [hnot]
  rw [← hasSum_nat_add_iff' m, hsum0, sub_zero]
  refine hshifted.congr_fun fun k ↦ ?_
  have hle : m ≤ k + m := Nat.le_add_left m k
  simp [hle]

private lemma linearRecurrenceSeq_eval_eq_cauchy_expansion {k : ℕ} (hk : 1 ≤ k)
    (f init : Fin k → ℂ[X]) (w μ : ℂ) (hμ : μ ≠ 0)
    (hroot : (linearRecurrenceCharPoly f w).IsRoot μ)
    (hderiv : (linearRecurrenceCharPoly f w).derivative.eval μ ≠ 0)
    {M₂ : ℝ} (hM₂ : 0 < M₂)
    (hQrev_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) M₂⁻¹,
      (revPoly (k - 1) (linearRecurrenceCharPoly f w /ₘ (X - C μ))).eval t ≠ 0) :
    let Q := linearRecurrenceCharPoly f w /ₘ (X - C μ)
    let Qrev := revPoly (k - 1) Q
    let α := linearRecurrenceDominantCoeff f init w μ
    let R := C (-μ⁻¹) * ((genNum f init w - C α * Qrev) /ₘ (X - C μ⁻¹))
    let H := fun t : ℂ ↦ R.eval t / Qrev.eval t
    let h := fun n : ℕ ↦ cauchyPowerSeries H 0 M₂⁻¹ n (fun _ ↦ 1)
    ∀ n : ℕ, (linearRecurrenceSeq f init n).eval w = α * μ ^ n + h n := by
  intro Q Qrev α R H h
  obtain ⟨hN_eq, -, hD_eq⟩ :=
    genNum_sub_const_mul_revPoly_div hk f init w μ hμ hroot hderiv
  have hQrev_an : AnalyticOnNhd ℂ (fun t ↦ Qrev.eval t) (Metric.closedBall 0 M₂⁻¹) :=
    (analyticOnNhd_poly_eval Qrev).mono (Set.subset_univ _)
  have hR_an : AnalyticOnNhd ℂ (fun t ↦ R.eval t) (Metric.closedBall 0 M₂⁻¹) :=
    (analyticOnNhd_poly_eval R).mono (Set.subset_univ _)
  have hH_an : AnalyticOnNhd ℂ H (Metric.closedBall 0 M₂⁻¹) :=
    hR_an.div hQrev_an hQrev_ne
  let R' : ℝ≥0 := Real.toNNReal M₂⁻¹
  have hR'_coe : (R' : ℝ) = M₂⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hM₂).le
  have hR'_pos : (0 : ℝ≥0) < R' := Real.toNNReal_pos.mpr (inv_pos.mpr hM₂)
  have hH_diff' : DifferentiableOn ℂ H (Metric.closedBall 0 (R' : ℝ)) := by
    rw [hR'_coe]
    exact hH_an.differentiableOn
  have hH_fp : HasFPowerSeriesOnBall H (cauchyPowerSeries H 0 M₂⁻¹) 0 R' := by
    have hfp := hH_diff'.hasFPowerSeriesOnBall hR'_pos
    rwa [hR'_coe] at hfp
  let δ : ℝ := (1 / 2) * min M₂⁻¹ ‖μ‖⁻¹
  have hδ_pos : 0 < δ := by
    have h1 : 0 < M₂⁻¹ := inv_pos.mpr hM₂
    have h2 : 0 < ‖μ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hμ)
    dsimp [δ]
    linarith [lt_min h1 h2]
  let b : ℕ → ℂ := fun n ↦ α * μ ^ n + h n
  let d : ℕ → ℂ := fun n ↦
    b n - ∑ j : Fin k,
      (if (j : ℕ) + 1 ≤ n then (f j).eval w * b (n - 1 - (j : ℕ)) else 0)
  have hdiff_eq : ∀ n : ℕ, d n - (genNum f init w).coeff n = 0 := by
    refine eq_zero_of_ball_hasSum_zero hδ_pos fun t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hδ_le_M : δ ≤ M₂⁻¹ := by
      have hmn : 0 ≤ min M₂⁻¹ ‖μ‖⁻¹ :=
        le_min (inv_nonneg.mpr hM₂.le) (inv_nonneg.mpr (norm_nonneg μ))
      have hmin := min_le_left M₂⁻¹ ‖μ‖⁻¹
      dsimp [δ]
      linarith
    have hδ_le_μ : δ ≤ ‖μ‖⁻¹ := by
      have hmn : 0 ≤ min M₂⁻¹ ‖μ‖⁻¹ :=
        le_min (inv_nonneg.mpr hM₂.le) (inv_nonneg.mpr (norm_nonneg μ))
      have hmin := min_le_right M₂⁻¹ ‖μ‖⁻¹
      dsimp [δ]
      linarith
    have ht_M : ‖t‖ < M₂⁻¹ := lt_of_lt_of_le ht (by
      have := min_le_left M₂⁻¹ ‖μ‖⁻¹; linarith)
    have ht_μ : ‖μ * t‖ < 1 := by
      rw [norm_mul]
      calc ‖μ‖ * ‖t‖ < ‖μ‖ * δ := mul_lt_mul_of_pos_left ht (norm_pos_iff.mpr hμ)
        _ ≤ ‖μ‖ * ‖μ‖⁻¹ := mul_le_mul_of_nonneg_left hδ_le_μ (norm_nonneg μ)
        _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hμ)
    have hgeom : HasSum (fun n : ℕ ↦ (α * μ ^ n) * t ^ n) (α / (1 - μ * t)) := by
      have hg := (hasSum_geometric_of_norm_lt_one ht_μ).mul_left α
      rw [div_eq_mul_inv]
      refine hg.congr_fun fun n ↦ ?_
      rw [mul_pow]; ring
    have hH_sum : HasSum (fun n ↦ h n * t ^ n) (H t) := by
      have ht_eb : t ∈ Metric.eball (0 : ℂ) (R' : ℝ≥0∞) := by
        rw [Metric.mem_eball, edist_zero_right]
        exact_mod_cast (by rwa [hR'_coe] : ‖t‖ < (R' : ℝ))
      have hs := hH_fp.hasSum ht_eb
      simp only [zero_add] at hs
      refine hs.congr_fun fun n ↦ ?_
      have hsmul : cauchyPowerSeries H 0 M₂⁻¹ n (fun _ ↦ t) =
          t ^ n • cauchyPowerSeries H 0 M₂⁻¹ n (fun _ ↦ 1) := by
        have hm := (cauchyPowerSeries H 0 M₂⁻¹ n).map_smul_univ (fun _ ↦ t) (fun _ ↦ (1 : ℂ))
        simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hm
        exact hm
      rw [hsmul, smul_eq_mul, mul_comm]
    have hb_sum : HasSum (fun n ↦ b n * t ^ n) (α / (1 - μ * t) + H t) :=
      (hgeom.add hH_sum).congr_fun fun n ↦ by dsimp [b]; ring
    have hS_prod : (genDenom f w).eval t * (α / (1 - μ * t) + H t) =
        (genNum f init w).eval t := by
      have hQ_ne : Qrev.eval t ≠ 0 := hQrev_ne t (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; exact ht_M.le))
      have h1μ : 1 - μ * t ≠ 0 := by
        intro h0
        have h1 : ‖μ * t‖ = 1 := by
          have : μ * t = 1 := by linear_combination -h0
          rw [this, norm_one]
        linarith
      have hDeval := congrArg (eval t) hD_eq
      have hNeval := congrArg (eval t) hN_eq
      dsimp [H, R, α, Qrev, Q] at hDeval hNeval hQ_ne ⊢
      simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_add] at hDeval hNeval ⊢
      rw [hDeval, hNeval]
      field_simp
    have hshift : ∀ j : Fin k,
        HasSum (fun n ↦ (if (j : ℕ) + 1 ≤ n then (f j).eval w * b (n - 1 - (j : ℕ)) else 0) *
          t ^ n) (((f j).eval w * t ^ ((j : ℕ) + 1)) * (α / (1 - μ * t) + H t)) := fun j ↦ by
      refine (hasSum_shift_add (a := (f j).eval w) hb_sum ((j : ℕ) + 1)).congr_fun fun n ↦ ?_
      by_cases hj : (j : ℕ) + 1 ≤ n
      · have hj' : n - ((j : ℕ) + 1) = n - 1 - (j : ℕ) := by omega
        simp only [hj, ↓reduceIte, hj']
      · simp only [hj, ↓reduceIte]
    have hsum_j :
        HasSum (fun n ↦ (∑ j : Fin k,
            if (j : ℕ) + 1 ≤ n then (f j).eval w * b (n - 1 - (j : ℕ)) else 0) * t ^ n)
          ((∑ j : Fin k, (f j).eval w * t ^ ((j : ℕ) + 1)) * (α / (1 - μ * t) + H t)) := by
      rw [Finset.sum_mul]
      refine (hasSum_sum fun j _ ↦ hshift j).congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
    have hd_sum : HasSum (fun n ↦ d n * t ^ n) ((genNum f init w).eval t) := by
      have hsub := hb_sum.sub hsum_j
      have hval : (α / (1 - μ * t) + H t) -
          (∑ j : Fin k, (f j).eval w * t ^ ((j : ℕ) + 1)) * (α / (1 - μ * t) + H t) =
          (genNum f init w).eval t := by
        rw [← hS_prod, genDenom, eval_sub, eval_one, eval_finsetSum]
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        ring
      rw [hval] at hsub
      refine hsub.congr_fun fun n ↦ ?_
      dsimp [d]; ring
    have hN_sum :
        HasSum (fun n ↦ (genNum f init w).coeff n * t ^ n) ((genNum f init w).eval t) := by
      have hev : (genNum f init w).eval t =
          ∑ n ∈ Finset.range k, (genNum f init w).coeff n * t ^ n :=
        eval_eq_sum_range' (natDegree_genNum_lt hk f init w) t
      rw [hev]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_genNum_lt hk f init w).trans_le hn), zero_mul]
    simpa [sub_mul] using hd_sum.sub hN_sum
  have hd_eq : ∀ n : ℕ, d n = (genNum f init w).coeff n :=
    fun n ↦ sub_eq_zero.mp (hdiff_eq n)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdn := hd_eq n
    dsimp [d] at hdn
    by_cases hnk : n < k
    · rw [linearRecurrenceSeq_of_lt f init hnk]
      rw [coeff_genNum_of_lt hnk f init w] at hdn
      have hsum_b :
          (∑ j : Fin k,
            if (j : ℕ) + 1 ≤ n then (f j).eval w * b (n - 1 - (j : ℕ)) else 0) =
            ∑ j : Fin k, if (j : ℕ) < n then
              (f j).eval w * (init ⟨n - 1 - (j : ℕ), by omega⟩).eval w
            else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (j : ℕ) < n
        · have hj1 : (j : ℕ) + 1 ≤ n := hj
          simp only [hj1, hj, ↓reduceIte]
          have hih := ih (n - 1 - (j : ℕ)) (by omega)
          rw [linearRecurrenceSeq_of_lt f init (by omega)] at hih
          dsimp [b] at hih ⊢
          rw [hih]
        · have hj1 : ¬ (j : ℕ) + 1 ≤ n := by omega
          simp only [hj1, hj, ↓reduceIte]
      rw [hsum_b] at hdn
      have hb_eq : b n = (init ⟨n, hnk⟩).eval w := by linear_combination hdn
      exact hb_eq.symm
    · have hle : k ≤ n := le_of_not_gt hnk
      have hN0 : (genNum f init w).coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_genNum_lt hk f init w).trans_le hle)
      rw [hN0, sub_eq_zero] at hdn
      rw [linearRecurrenceSeq_of_le f init hle, eval_finsetSum]
      change (∑ i : Fin k, (f i * linearRecurrenceSeq f init (n - 1 - (i : ℕ))).eval w) = b n
      rw [hdn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) < k := j.isLt
      have hj1 : (j : ℕ) + 1 ≤ n := by omega
      simp only [hj1, ↓reduceIte]
      rw [eval_mul, ih (n - 1 - (j : ℕ)) (by omega)]

private lemma exists_cauchy_remainder_expansion {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    (j₀ : Fin k) (hdom : ∀ i : Fin k, i ≠ j₀ → ‖lam i‖ < ‖lam j₀‖) :
    ∃ (r M₂ M₁ C₀ : ℝ) (lam_dom α_dom : ℂ → ℂ) (h : ℂ → ℕ → ℂ),
      0 < r ∧ 0 < M₂ ∧ M₂ < M₁ ∧ 0 ≤ C₀ ∧
      AnalyticOnNhd ℂ lam_dom (Metric.closedBall x r) ∧
      AnalyticOnNhd ℂ α_dom (Metric.closedBall x r) ∧
      lam_dom x = lam j₀ ∧
      (∀ w ∈ Metric.closedBall x r,
        (linearRecurrenceCharPoly f w).IsRoot (lam_dom w) ∧
        (linearRecurrenceCharPoly f w).derivative.eval (lam_dom w) ≠ 0 ∧
        α_dom w = linearRecurrenceDominantCoeff f init w (lam_dom w) ∧
        M₁ ≤ ‖lam_dom w‖) ∧
      (∀ n : ℕ, AnalyticOnNhd ℂ (fun w ↦ h w n) (Metric.closedBall x r)) ∧
      (∀ w ∈ Metric.closedBall x r, ∀ n : ℕ, ‖h w n‖ ≤ C₀ * M₂ ^ n) ∧
      (∀ w ∈ Metric.closedBall x r, ∀ n : ℕ,
        (linearRecurrenceSeq f init n).eval w = α_dom w * (lam_dom w) ^ n + h w n) := by
  let μ₀ : ℂ := lam j₀
  let s_erase : Finset (Fin k) := Finset.univ.erase j₀
  have hs_ne : s_erase.Nonempty := by
    have hcard : 2 ≤ (Finset.univ : Finset (Fin k)).card := by simpa using hk
    have hecard : 1 ≤ s_erase.card := by
      dsimp [s_erase]
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
      omega
    exact Finset.card_pos.mp hecard
  let M₀ : ℝ := s_erase.sup' hs_ne fun i ↦ ‖lam i‖
  have hM₀_nonneg : 0 ≤ M₀ := by
    obtain ⟨i₀, hi₀⟩ := hs_ne
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖lam i‖) hi₀)
  have hM₀_lt : M₀ < ‖μ₀‖ := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    exact hdom i (Finset.ne_of_mem_erase hi)
  have hμ₀_pos : 0 < ‖μ₀‖ := lt_of_le_of_lt hM₀_nonneg hM₀_lt
  let M₂ : ℝ := (M₀ + ‖μ₀‖) / 2
  let M₁ : ℝ := (M₂ + ‖μ₀‖) / 2
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith
  have hM₀_M₂ : M₀ < M₂ := by dsimp [M₂]; linarith
  have hM₂_M₁ : M₂ < M₁ := by dsimp [M₁, M₂]; linarith
  have hM₁_μ₀ : M₁ < ‖μ₀‖ := by dsimp [M₁, M₂]; linarith
  have hx_root : (linearRecurrenceCharPoly f x).IsRoot μ₀ := by
    rw [IsRoot.def, hsplit, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [μ₀])
  have hdiv_x : (linearRecurrenceCharPoly f x) /ₘ (X - C μ₀) =
      ∏ i ∈ s_erase, (X - C (lam i)) := by
    have hprod : (∏ j : Fin k, (X - C (lam j))) =
        (X - C μ₀) * ∏ i ∈ s_erase, (X - C (lam i)) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (lam j)) (Finset.mem_univ j₀)).symm
    rw [hsplit, hprod]
    exact mul_divByMonic_cancel_left _ (monic_X_sub_C μ₀)
  have hx_deriv : (linearRecurrenceCharPoly f x).derivative.eval μ₀ ≠ 0 := by
    rw [← eval_divByMonic_X_sub_C_self (linearRecurrenceCharPoly f x) μ₀, hdiv_x,
      eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    have hlt := hdom i (Finset.ne_of_mem_erase hi)
    rw [← heq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨lam_dom, hlam_an_ev, hlam_x, hlam_root_ev, hlam_der_ev⟩ :=
    exists_analytic_isRoot_of_deriv_ne_zero f x μ₀ hx_root hx_deriv
  obtain ⟨R₁, hR₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hlam_an_ev.and (hlam_root_ev.and hlam_der_ev))
  have hlam_an₁ : AnalyticOnNhd ℂ lam_dom (Metric.ball x R₁) :=
    fun w hw ↦ (hball₁ (Metric.mem_ball.mp hw)).1
  have hlam_root₁ : ∀ w ∈ Metric.ball x R₁, (linearRecurrenceCharPoly f w).IsRoot (lam_dom w) :=
    fun w hw ↦ (hball₁ (Metric.mem_ball.mp hw)).2.1
  have hlam_der₁ : ∀ w ∈ Metric.ball x R₁,
      (linearRecurrenceCharPoly f w).derivative.eval (lam_dom w) ≠ 0 :=
    fun w hw ↦ (hball₁ (Metric.mem_ball.mp hw)).2.2
  have hcont_lam : ContinuousAt lam_dom x := (hlam_an₁ x (Metric.mem_ball_self hR₁)).continuousAt
  have hnorm_ev : ∀ᶠ w in 𝓝 x, M₁ < ‖lam_dom w‖ :=
    hcont_lam.norm.eventually (Ioi_mem_nhds (by simpa [hlam_x] using hM₁_μ₀))
  obtain ⟨R₂₀, hR₂₀, hball₂₀⟩ := Metric.eventually_nhds_iff.mp hnorm_ev
  let R₂ : ℝ := min R₁ R₂₀
  have hR₂ : 0 < R₂ := lt_min hR₁ hR₂₀
  have hR₂_le : R₂ ≤ R₁ := min_le_left _ _
  have hlam_an₂ : AnalyticOnNhd ℂ lam_dom (Metric.ball x R₂) :=
    hlam_an₁.mono (Metric.ball_subset_ball hR₂_le)
  have hlam_norm₂ : ∀ w ∈ Metric.ball x R₂, M₁ < ‖lam_dom w‖ := fun w hw ↦
    hball₂₀ ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
  have hlam_ne₂ : ∀ w ∈ Metric.ball x R₂, lam_dom w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp (hM₂_pos.trans (hM₂_M₁.trans (hlam_norm₂ w hw)))
  let Q : ℂ → ℂ[X] := fun w ↦ linearRecurrenceCharPoly f w /ₘ (X - C (lam_dom w))
  let Qrev : ℂ → ℂ[X] := fun w ↦ revPoly (k - 1) (Q w)
  let α_dom : ℂ → ℂ := fun w ↦ linearRecurrenceDominantCoeff f init w (lam_dom w)
  let R_poly : ℂ → ℂ[X] := fun w ↦
    C (-(lam_dom w)⁻¹) * ((genNum f init w - C (α_dom w) * Qrev w) /ₘ (X - C (lam_dom w)⁻¹))
  let H : ℂ × ℂ → ℂ := fun p ↦ (R_poly p.1).eval p.2 / (Qrev p.1).eval p.2
  have hQrev_x_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) M₂⁻¹, (Qrev x).eval t ≠ 0 := by
    intro t ht
    have hcard : s_erase.card = k - 1 := by
      dsimp [s_erase]; rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    have hQx_eq : Qrev x = ∏ i ∈ s_erase, (1 - C (lam i) * X) := by
      dsimp [Qrev, Q]
      rw [hlam_x, hdiv_x, ← hcard, revPoly_prod_X_sub_C]
    rw [hQx_eq, eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_ne_zero]
    intro heq
    have hnorm1 : ‖lam i * t‖ = 1 := by rw [← heq, norm_one]
    have hi_le : ‖lam i‖ ≤ M₀ := Finset.le_sup' (fun l ↦ ‖lam l‖) hi
    have ht_le : ‖t‖ ≤ M₂⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    have hlt1 : ‖lam i * t‖ < 1 := by
      rw [norm_mul]
      calc ‖lam i‖ * ‖t‖ ≤ M₀ * M₂⁻¹ :=
            mul_le_mul hi_le ht_le (norm_nonneg t) hM₀_nonneg
        _ < M₂ * M₂⁻¹ := mul_lt_mul_of_pos_right hM₀_M₂ (inv_pos.mpr hM₂_pos)
        _ = 1 := mul_inv_cancel₀ hM₂_pos.ne'
    linarith
  have hQrev_eval_eq : ∀ w t : ℂ,
      (Qrev w).eval t = ∑ i ∈ Finset.range k, (Q w).coeff i * t ^ (k - 1 - i) := by
    intro w t
    dsimp [Qrev, revPoly]
    rw [show (k - 1) + 1 = k by omega, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have hQrev_eval_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ (Qrev p.1).eval p.2)
      (Metric.ball x R₂ ×ˢ Set.univ) := by
    rw [show (fun p : ℂ × ℂ ↦ (Qrev p.1).eval p.2) =
        fun p ↦ ∑ i ∈ Finset.range k, (Q p.1).coeff i * p.2 ^ (k - 1 - i) from
      _root_.funext fun p ↦ hQrev_eval_eq p.1 p.2]
    refine analyticOnNhd_fin_sum (Finset.range k) _ fun i _ p hp ↦ ?_
    exact (((analyticOnNhd_divByMonic_coeff f hlam_an₂ i) p.1 hp.1).comp analyticAt_fst).mul
      (analyticAt_snd.pow _)
  have hα_an₂ : AnalyticOnNhd ℂ α_dom (Metric.ball x R₂) :=
    analyticOnNhd_linearRecurrenceDominantCoeff f init hlam_an₂
      fun w hw ↦ hlam_der₁ w (Metric.ball_subset_ball hR₂_le hw)
  have hQrev_deg : ∀ w : ℂ, (Qrev w).natDegree ≤ k - 1 := fun w ↦ by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hsub_deg : ∀ w : ℂ, (genNum f init w - C (α_dom w) * Qrev w).natDegree ≤ k - 1 :=
    fun w ↦ (natDegree_sub_le _ _).trans
      (max_le (Nat.le_pred_of_lt (natDegree_genNum_lt (by omega) f init w))
        ((natDegree_C_mul_le _ _).trans (hQrev_deg w)))
  have hR_deg : ∀ w : ℂ, (R_poly w).natDegree ≤ k - 2 := fun w ↦ by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    have hsd := hsub_deg w
    omega
  have hR_coeff : ∀ w : ℂ, ∀ m : ℕ,
      (R_poly w).coeff m =
        -(lam_dom w)⁻¹ * ∑ i ∈ Finset.Icc (m + 1) (k - 1),
          ((lam_dom w)⁻¹) ^ (i - (m + 1)) *
            ((genNum f init w).coeff i - α_dom w * (Q w).coeff (k - 1 - i)) := by
    intro w m
    dsimp [R_poly]
    rw [coeff_C_mul, coeff_divByMonic_X_sub_C_of_le (hsub_deg w)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [coeff_sub, coeff_C_mul, coeff_revPoly_of_le hi.2]
  have hlam_inv_an : AnalyticOnNhd ℂ (fun w ↦ (lam_dom w)⁻¹) (Metric.ball x R₂) :=
    hlam_an₂.inv hlam_ne₂
  have hR_coeff_an : ∀ m : ℕ,
      AnalyticOnNhd ℂ (fun w ↦ (R_poly w).coeff m) (Metric.ball x R₂) := fun m ↦ by
    rw [show (fun w ↦ (R_poly w).coeff m) = fun w ↦ -(lam_dom w)⁻¹ *
        ∑ i ∈ Finset.Icc (m + 1) (k - 1), ((lam_dom w)⁻¹) ^ (i - (m + 1)) *
          ((genNum f init w).coeff i - α_dom w * (Q w).coeff (k - 1 - i)) from
      _root_.funext fun w ↦ hR_coeff w m]
    refine hlam_inv_an.neg.mul (analyticOnNhd_fin_sum _ _ fun i _ ↦ ?_)
    exact (hlam_inv_an.pow _).mul
      (((analyticOnNhd_coeff_genNum f init i).mono (Set.subset_univ _)).sub
        (hα_an₂.mul (analyticOnNhd_divByMonic_coeff f hlam_an₂ (k - 1 - i))))
  have hR_eval_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ (R_poly p.1).eval p.2)
      (Metric.ball x R₂ ×ˢ Set.univ) := by
    rw [show (fun p : ℂ × ℂ ↦ (R_poly p.1).eval p.2) =
        fun p ↦ ∑ m ∈ Finset.range (k - 1), (R_poly p.1).coeff m * p.2 ^ m from
      _root_.funext fun p ↦ eval_eq_sum_range' (by have := hR_deg p.1; omega) p.2]
    refine analyticOnNhd_fin_sum (Finset.range (k - 1)) _ fun m _ p hp ↦ ?_
    exact ((hR_coeff_an m p.1 hp.1).comp analyticAt_fst).mul (analyticAt_snd.pow m)
  have hev_Qrev : ∀ᶠ w in 𝓝 x, ∀ t ∈ Metric.closedBall (0 : ℂ) M₂⁻¹, (Qrev w).eval t ≠ 0 := by
    refine (isCompact_closedBall (0 : ℂ) M₂⁻¹).eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have hcont_pt : ContinuousAt (fun p : ℂ × ℂ ↦ (Qrev p.1).eval p.2) (x, t) :=
      (hQrev_eval_an (x, t) ⟨Metric.mem_ball_self hR₂, trivial⟩).continuousAt
    exact hcont_pt.eventually_ne (hQrev_x_ne t ht)
  obtain ⟨r₀, hr₀, hball_r₀⟩ :=
    Metric.eventually_nhds_iff.mp (Eventually.and (Metric.ball_mem_nhds x hR₂) hev_Qrev)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀
  have hcl_r₀ : Metric.closedBall x r ⊆ Metric.ball x r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀)
  have hcl_sub : Metric.closedBall x r ⊆ Metric.ball x R₂ := fun w hw ↦
    (hball_r₀ (hcl_r₀ hw)).1
  have hQrev_ne : ∀ w ∈ Metric.closedBall x r, ∀ t ∈ Metric.closedBall (0 : ℂ) M₂⁻¹,
      (Qrev w).eval t ≠ 0 := fun w hw t ht ↦
    (hball_r₀ (hcl_r₀ hw)).2 t ht
  have hH_an_cl : AnalyticOnNhd ℂ H (Metric.closedBall x r ×ˢ Metric.closedBall (0 : ℂ) M₂⁻¹) :=
    fun p hp ↦ (hR_eval_an p ⟨hcl_sub hp.1, trivial⟩).div
      (hQrev_eval_an p ⟨hcl_sub hp.1, trivial⟩) (hQrev_ne p.1 hp.1 p.2 hp.2)
  have hH_an_sph : AnalyticOnNhd ℂ H (Metric.closedBall x r ×ˢ Metric.sphere (0 : ℂ) M₂⁻¹) :=
    hH_an_cl.mono (Set.prod_mono_right Metric.sphere_subset_closedBall)
  have hK_cp : IsCompact (Metric.closedBall x r ×ˢ Metric.closedBall (0 : ℂ) M₂⁻¹) :=
    (isCompact_closedBall x r).prod (isCompact_closedBall 0 M₂⁻¹)
  have hK_ne : (Metric.closedBall x r ×ˢ Metric.closedBall (0 : ℂ) M₂⁻¹).Nonempty :=
    ⟨(x, 0), Metric.mem_closedBall_self hr_pos.le,
      Metric.mem_closedBall_self (inv_pos.mpr hM₂_pos).le⟩
  obtain ⟨p_max, -, hp_max⟩ := hK_cp.exists_isMaxOn hK_ne (f := fun p ↦ ‖H p‖)
    hH_an_cl.continuousOn.norm
  let C₀ : ℝ := ‖H p_max‖
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  have hH_bound : ∀ w ∈ Metric.closedBall x r, ∀ t ∈ Metric.closedBall (0 : ℂ) M₂⁻¹,
      ‖H (w, t)‖ ≤ C₀ := fun w hw t ht ↦ hp_max ⟨hw, ht⟩
  let h : ℂ → ℕ → ℂ := fun w n ↦ cauchyPowerSeries (fun t ↦ H (w, t)) 0 M₂⁻¹ n (fun _ ↦ 1)
  have hh_an : ∀ n : ℕ, AnalyticOnNhd ℂ (fun w ↦ h w n) (Metric.closedBall x r) := fun n ↦
    TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one (inv_pos.mpr hM₂_pos) hH_an_sph n
  have hh_bound : ∀ w ∈ Metric.closedBall x r, ∀ n : ℕ, ‖h w n‖ ≤ C₀ * M₂ ^ n := fun w hw n ↦ by
    have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Metric.mem_closedBall]
    have hb := TauCeti.norm_cauchyPowerSeries_apply_le_of_bound (inv_pos.mpr hM₂_pos)
      (fun t ht ↦ hH_bound w hw t (Metric.sphere_subset_closedBall ht)) h1 n
    simpa [h, div_eq_mul_inv] using hb
  have hh_eq : ∀ w ∈ Metric.closedBall x r, ∀ n : ℕ,
      (linearRecurrenceSeq f init n).eval w = α_dom w * (lam_dom w) ^ n + h w n :=
    fun w hw n ↦
      linearRecurrenceSeq_eval_eq_cauchy_expansion (by omega) f init w (lam_dom w)
        (hlam_ne₂ w (hcl_sub hw)) (hlam_root₁ w (Metric.ball_subset_ball hR₂_le (hcl_sub hw)))
        (hlam_der₁ w (Metric.ball_subset_ball hR₂_le (hcl_sub hw))) hM₂_pos (hQrev_ne w hw) n
  exact ⟨r, M₂, M₁, C₀, lam_dom, α_dom, h, hr_pos, hM₂_pos, hM₂_M₁, hC₀,
    hlam_an₂.mono hcl_sub, hα_an₂.mono hcl_sub, hlam_x,
    fun w hw ↦ ⟨hlam_root₁ w (Metric.ball_subset_ball hR₂_le (hcl_sub hw)),
      hlam_der₁ w (Metric.ball_subset_ball hR₂_le (hcl_sub hw)), rfl,
      (hlam_norm₂ w (hcl_sub hw)).le⟩,
    hh_an, hh_bound, hh_eq⟩

/-- If `linearRecurrenceCharPoly f x` splits at $x \in \mathbb{C}$ with a unique strictly dominant
root $\lambda_{j_0}$ ($\|\lambda_i\| < \|\lambda_{j_0}\|$ for all $i \ne j_0$) whose dominant
Binet coefficient `linearRecurrenceDominantCoeff f init x (lam j₀)` is nonzero, then $x$ is not
a limit of zeros of `linearRecurrenceSeq f init`. -/
theorem not_isLimitOfZeros_of_strict_dom_dominantCoeff_ne_zero {k : ℕ} (hk : 2 ≤ k)
    (f init : Fin k → ℂ[X]) (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    (j₀ : Fin k) (hdom : ∀ i : Fin k, i ≠ j₀ → ‖lam i‖ < ‖lam j₀‖)
    (hα : linearRecurrenceDominantCoeff f init x (lam j₀) ≠ 0) :
    ¬ IsLimitOfZeros (linearRecurrenceSeq f init) x := by
  obtain ⟨r, M₂, M₁, C₀, lam_dom, α_dom, h, hr, hM₂, hM₂₁, hC₀, _, hα_an, hlam_x,
    hspec, -, hh_bound, hh_eq⟩ :=
    exists_cauchy_remainder_expansion hk f init x lam hsplit j₀ hdom
  have hx_cl : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hα_x : α_dom x = linearRecurrenceDominantCoeff f init x (lam j₀) := by
    rw [(hspec x hx_cl).2.2.1, hlam_x]
  have hα_ne_x : α_dom x ≠ 0 := by rwa [hα_x]
  let δ : ℝ := ‖α_dom x‖ / 2
  have hδ_pos : 0 < δ := half_pos (norm_pos_iff.mpr hα_ne_x)
  have hcont : ContinuousAt α_dom x := (hα_an x hx_cl).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont.norm.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hα_ne_x))))
  let r₀ : ℝ := min r r₁
  have hr₀ : 0 < r₀ := lt_min hr hr₁
  have hM₁_pos : 0 < M₁ := hM₂.trans hM₂₁
  have hratio_lt : M₂ / M₁ < 1 := (div_lt_one hM₁_pos).mpr hM₂₁
  have htend : Tendsto (fun n : ℕ ↦ C₀ * (M₂ / M₁) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hM₂.le hM₁_pos.le) hratio_lt).const_mul C₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
  intro hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((isLimitOfZeros_iff_eventually_exists_isRoot_ball _ x).mp hlim r₀ hr₀)
  let n : ℕ := max N N₁
  obtain ⟨w, hw_ball, hw_root⟩ := hN₁ n (le_max_right N N₁)
  have hw_cl : w ∈ Metric.closedBall x r :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left r r₁) hw_ball)
  have hw_r₁ : dist w x < r₁ := (Metric.mem_ball.mp hw_ball).trans_le (min_le_right r r₁)
  have hα_gt : δ < ‖α_dom w‖ := hball₁ hw_r₁
  have hM₁_le : M₁ ≤ ‖lam_dom w‖ := (hspec w hw_cl).2.2.2
  have hM₁_pow : 0 < M₁ ^ n := pow_pos hM₁_pos n
  have hmain_gt : δ * M₁ ^ n < ‖α_dom w * (lam_dom w) ^ n‖ := by
    rw [norm_mul, norm_pow]
    calc δ * M₁ ^ n ≤ δ * ‖lam_dom w‖ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₁_pos.le hM₁_le n) hδ_pos.le
      _ < ‖α_dom w‖ * ‖lam_dom w‖ ^ n :=
          mul_lt_mul_of_pos_right hα_gt (pow_pos (hM₁_pos.trans_le hM₁_le) n)
  have hrem_lt : ‖h w n‖ < δ * M₁ ^ n := by
    have hNn : C₀ * (M₂ / M₁) ^ n < δ := hN n (le_max_left N N₁)
    calc ‖h w n‖ ≤ C₀ * M₂ ^ n := hh_bound w hw_cl n
      _ = (C₀ * (M₂ / M₁) ^ n) * M₁ ^ n := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ hM₁_pow.ne']
      _ < δ * M₁ ^ n := mul_lt_mul_of_pos_right hNn hM₁_pow
  have hzero := hh_eq w hw_cl n
  rw [IsRoot.def.mp hw_root] at hzero
  have hnorm_eq : ‖α_dom w * (lam_dom w) ^ n‖ = ‖h w n‖ := by
    rw [eq_neg_of_add_eq_zero_left hzero.symm, norm_neg]
  linarith

/-- If `linearRecurrenceSeq f init` is minimal of order $k \ge 2$, `linearRecurrenceCharPoly f` is
separable at some point, and `linearRecurrenceCharPoly f x` splits at $x$ with a unique strictly
dominant root $\lambda_{j_0}$ whose dominant Binet coefficient vanishes, then $x$ is a limit of
zeros of `linearRecurrenceSeq f init`. -/
theorem isLimitOfZeros_of_strict_dom_dominantCoeff_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable)
    (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    (j₀ : Fin k) (hdom : ∀ i : Fin k, i ≠ j₀ → ‖lam i‖ < ‖lam j₀‖)
    (hα : linearRecurrenceDominantCoeff f init x (lam j₀) = 0) :
    IsLimitOfZeros (linearRecurrenceSeq f init) x := by
  obtain ⟨r, M₂, M₁, C₀, lam_dom, α_dom, h, hr, hM₂, hM₂₁, hC₀, hlam_an, hα_an, hlam_x,
    hspec, hh_an, hh_bound, hh_eq⟩ :=
    exists_cauchy_remainder_expansion hk f init x lam hsplit j₀ hdom
  have hx_cl : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hα_x : α_dom x = 0 := by rw [(hspec x hx_cl).2.2.1, hlam_x, hα]
  have hw₀_ex : ∃ w₀ ∈ Metric.ball x r, α_dom w₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hcof := cofinite_separable_linearRecurrenceCharPoly (by omega : 1 ≤ k) f hsep
    have hbad_fin : {w : ℂ | ¬ (linearRecurrenceCharPoly f w).Separable}.Finite :=
      Filter.eventually_cofinite.mp hcof
    let S : Set ℂ := Metric.ball x r \ {w : ℂ | ¬ (linearRecurrenceCharPoly f w).Separable}
    have hS_inf : S.Infinite := (infinite_ball_complex x hr).sdiff hbad_fin
    refine not_infinite_binetCoeff_zero_of_minimal (by omega : 1 ≤ k) f init hmin hS_inf ?_
    intro w hw
    have hw_cl : w ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hw.1
    have hw_sep : (linearRecurrenceCharPoly f w).Separable := by
      simpa using hw.2
    refine ⟨hw_sep, IsAlgClosed.splits _, lam_dom w, (hspec w hw_cl).1, ?_⟩
    rw [← (hspec w hw_cl).2.2.1]
    exact hzero w hw.1
  have hα_punct : ∀ᶠ w in 𝓝[≠] x, α_dom w ≠ 0 := by
    rcases (hα_an x hx_cl).eventually_eq_zero_or_eventually_ne_zero with hev0 | hpunct
    · exfalso
      obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ := hw₀_ex
      have hα_ball : AnalyticOnNhd ℂ α_dom (Metric.ball x r) :=
        hα_an.mono Metric.ball_subset_closedBall
      exact hw₀_ne (hα_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x r).isPreconnected (Metric.mem_ball_self hr) hev0 hw₀_ball)
    · exact hpunct
  obtain ⟨r₁, hr₁, hball_ne⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hα_punct)
  rw [isLimitOfZeros_iff_eventually_exists_isRoot_ball]
  intro ε hε
  let ε' : ℝ := min (min ε r) r₁ / 2
  have hmin_pos : 0 < min (min ε r) r₁ := lt_min (lt_min hε hr) hr₁
  have hε'_pos : 0 < ε' := half_pos hmin_pos
  have hε'_lt_ε : ε' < ε :=
    (half_lt_self hmin_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε'_lt_r : ε' < r :=
    (half_lt_self hmin_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε'_lt_r₁ : ε' < r₁ := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  have hcl_sub : Metric.closedBall x ε' ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall hε'_lt_r.le
  have hsphere_sub : Metric.sphere x ε' ⊆ Metric.closedBall x r :=
    Metric.sphere_subset_closedBall.trans hcl_sub
  have hsphere_ne : (Metric.sphere x ε').Nonempty := ⟨x + (ε' : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hε'_pos.le]⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere x ε').exists_isMinOn hsphere_ne
    (f := fun w ↦ ‖α_dom w‖) (hα_an.continuousOn.norm.mono hsphere_sub)
  let δ₀ : ℝ := ‖α_dom w_min‖
  have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr (hball_ne
    ((Metric.mem_sphere.mp hw_min_mem).trans_lt hε'_lt_r₁)
    (ne_of_mem_sphere hw_min_mem hε'_pos.ne'))
  have hM₁_pos : 0 < M₁ := hM₂.trans hM₂₁
  have hratio_lt : M₂ / M₁ < 1 := (div_lt_one hM₁_pos).mpr hM₂₁
  have htend : Tendsto (fun n : ℕ ↦ C₀ * (M₂ / M₁) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hM₂.le hM₁_pos.le) hratio_lt).const_mul C₀
  refine (htend.eventually (gt_mem_nhds hδ₀_pos)).mono fun n hn ↦ ?_
  let F : ℂ → ℂ := fun w ↦ α_dom w * (lam_dom w) ^ n
  let G : ℂ → ℂ := fun w ↦ h w n
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall x ε') :=
    (hα_an.mono hcl_sub).mul ((hlam_an.mono hcl_sub).pow n)
  have hG_an : AnalyticOnNhd ℂ G (Metric.closedBall x ε') :=
    (hh_an n).mono hcl_sub
  have hsphere_lt : ∀ w ∈ Metric.sphere x ε', ‖G w‖ < ‖F w‖ := fun w hw ↦ by
    have hw_cl : w ∈ Metric.closedBall x r := hsphere_sub hw
    have hM₁_le : M₁ ≤ ‖lam_dom w‖ := (hspec w hw_cl).2.2.2
    have hM₁_pow : 0 < M₁ ^ n := pow_pos hM₁_pos n
    have hδ₀_le : δ₀ ≤ ‖α_dom w‖ := hw_min hw
    calc ‖G w‖ = ‖h w n‖ := rfl
      _ ≤ C₀ * M₂ ^ n := hh_bound w hw_cl n
      _ = (C₀ * (M₂ / M₁) ^ n) * M₁ ^ n := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ hM₁_pow.ne']
      _ < δ₀ * M₁ ^ n := mul_lt_mul_of_pos_right hn hM₁_pow
      _ ≤ ‖α_dom w‖ * ‖lam_dom w‖ ^ n :=
          mul_le_mul hδ₀_le (pow_le_pow_left₀ hM₁_pos.le hM₁_le n) hM₁_pow.le
            (norm_nonneg (α_dom w))
      _ = ‖F w‖ := by simp only [F, norm_mul, norm_pow]
  have hFx : F x = 0 := by simp [F, hα_x]
  obtain ⟨w, hw_ball, hw_add⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hF_an hG_an hsphere_lt).mp
    ⟨x, Metric.mem_ball_self hε'_pos, hFx⟩
  have hw_cl : w ∈ Metric.closedBall x r := hcl_sub (Metric.ball_subset_closedBall hw_ball)
  refine ⟨w, Metric.ball_subset_ball hε'_lt_ε.le hw_ball, ?_⟩
  rw [IsRoot.def, hh_eq w hw_cl n]
  exact hw_add

/-- Under the minimality and separability hypotheses of `beraha_kahane_weiss_recurrence`, if
`linearRecurrenceCharPoly f x` splits at $x \in \mathbb{C}$ with a unique strictly dominant root
$\lambda_{j_0}$, then $x$ is a limit of zeros of `linearRecurrenceSeq f init` if and only if
`linearRecurrenceDominantCoeff f init x (lam j₀) = 0`. -/
theorem isLimitOfZeros_iff_dominantCoeff_eq_zero_of_strict_dom {k : ℕ} (hk : 2 ≤ k)
    (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable)
    (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    (j₀ : Fin k) (hdom : ∀ i : Fin k, i ≠ j₀ → ‖lam i‖ < ‖lam j₀‖) :
    IsLimitOfZeros (linearRecurrenceSeq f init) x ↔
      linearRecurrenceDominantCoeff f init x (lam j₀) = 0 :=
  ⟨fun hlim ↦ by_contra fun hne ↦
      not_isLimitOfZeros_of_strict_dom_dominantCoeff_ne_zero hk f init x lam hsplit j₀ hdom hne
        hlim,
    isLimitOfZeros_of_strict_dom_dominantCoeff_eq_zero hk f init hmin hsep x lam hsplit j₀ hdom⟩

end Polynomial

