module

public import PaperLib.Analysis.Fourier.Uncertainty.HigherOrder

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Higher-Order Fourier Uncertainty Inequalities: Weighted HPW and $L^p$ HW

This module establishes the higher-order Fourier Heisenberg–Pauli–Weyl (HPW) and $L^p$
Heisenberg–Weyl (HW) uncertainty inequalities on $\mathbb{R}$ and Schwartz space
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ built on
`PaperLib.Analysis.Fourier.Uncertainty.HigherOrder`:

1. **Weighted $2p$-order HPW functional and inequality** (`weightedHpwFunctional`,
   `weightedHpwFunctional_def`, `weightedHpwFunctional_one_eq`,
   `weightedHpwFunctional_order_one`, `weightedHpwFunctional_eq_two_mul_re_integral`,
   `schwartz_weightedHpwFunctional_eq_two_mul_re_integral`,
   `fourier_weighted_hpw_uncertainty_rpow`, `schwartz_fourier_weighted_hpw_uncertainty_rpow`,
   `abs_hpwFunctional_le`, `fourier_hpw_uncertainty_rpow`, `schwartz_fourier_hpw_uncertainty_rpow`).
2. **Heisenberg–Weyl (HW) $L^p$ moment and uncertainty inequalities ($p \ge 2$)**
   (`hwMoment_two_le`, `fourier_hw_uncertainty`, `schwartz_fourier_hw_uncertainty`):
   $$\frac{1}{4\pi} \left(\int_{\mathbb{R}} \|f(t)\|^2 \,\mathrm{d}t\right)^{2/p} \le
   \left(\int_{\mathbb{R}} |t - t_m|^p \|f(t)\|^2 \,\mathrm{d}t\right)^{1/p}
   \left(\int_{\mathbb{R}} |\xi - \xi_m|^p \|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi\right)^{1/p}.$$

## References

* Jia-Yin Peng, Bing-Zhao Li, *The 2p order Heisenberg-Pauli-Weyl uncertainty principles related
  to the offset linear canonical transform*, arXiv:2507.00010 (2025) (source licensed under CC
  BY 4.0).
-/

namespace MeasureTheory

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open Filter MeasureTheory Topology

private lemma norm_modulate_aux (γ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    ‖Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) * f t‖ = ‖f t‖ := by
  have h1 : ‖Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show (-((γ * t : ℝ) : ℂ)) * Complex.I = (((-(γ * t) : ℝ) : ℂ) * Complex.I) from by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, h1, one_mul]

private lemma contDiff_modulate_aux (γ : ℝ) {f : ℝ → ℂ} {p : ℕ} (hf : ContDiff ℝ p f) :
    ContDiff ℝ p (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) := by
  have hlin : ContDiff ℝ p (fun s : ℝ ↦ -((γ : ℂ) * (s : ℂ)) * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const
  exact (contDiff_iff_contDiffAt.mpr fun s ↦
    (Complex.contDiff_exp.comp hlin).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def]; push_cast; ring)).mul hf

private lemma iteratedDeriv_add_nat_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (a b : ℕ) (t : ℝ) :
    iteratedDeriv a (iteratedDeriv b f) t = iteratedDeriv (b + a) f t := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, add_comm]

private lemma iteratedDeriv_clm_comp_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {k : ℕ}
    (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ L (g s)) t = L (iteratedDeriv k g t) := by
  induction k generalizing g t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hg_le : ContDiff ℝ k g := hg.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hfun : iteratedDeriv k (fun s : ℝ ↦ L (g s)) = fun s : ℝ ↦ L (iteratedDeriv k g s) :=
      funext fun s ↦ ih hg_le s
    rw [hfun]
    have hdg : DifferentiableAt ℝ (iteratedDeriv k g) t :=
      (hg.differentiable_iteratedDeriv k (Nat.cast_lt.mpr (Nat.lt_succ_self k))).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt t hdg.hasDerivAt).deriv

private lemma contDiff_iteratedDeriv_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {k l m : ℕ} (hf : ContDiff ℝ k f) (hml : l + m ≤ k) :
    ContDiff ℝ m (iteratedDeriv l f) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hjl : l + j ≤ k := by omega
    have hcont : Continuous (iteratedDeriv (l + j) f) :=
      (hf.of_le (by exact_mod_cast hjl : (l + j : WithTop ℕ∞) ≤ k)).continuous_iteratedDeriv
        (l + j) le_rfl
    exact hcont.congr fun t ↦ (iteratedDeriv_add_nat_aux f j l t).symm
  · have hjl : l + j + 1 ≤ k := by omega
    have hdiff : Differentiable ℝ (iteratedDeriv (l + j) f) :=
      (hf.of_le (by exact_mod_cast hjl : (l + j + 1 : WithTop ℕ∞) ≤ k)).differentiable_iteratedDeriv
        (l + j) (by exact_mod_cast Nat.lt_succ_self (l + j))
    exact fun t ↦ (hdiff t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ iteratedDeriv_add_nat_aux f j l s)

private lemma coe_iterate_derivCLM_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : 𝓢(ℝ, F)) (m : ℕ) (t : ℝ) :
    ((SchwartzMap.derivCLM ℝ F)^[m] h) t = iteratedDeriv m h t := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ F h), iteratedDeriv_succ']
    rfl

private lemma schwartz_contDiff_aux (f : 𝓢(ℝ, ℂ)) (p : ℕ) : ContDiff ℝ (p : ℕ) f :=
  (f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma schwartz_integrable_iteratedDeriv_aux (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (iteratedDeriv k f) volume :=
  ((SchwartzMap.derivCLM ℝ ℂ)^[k] f).integrable.congr
    (Eventually.of_forall fun t ↦ coe_iterate_derivCLM_aux f k t)

private lemma schwartz_memLp_iteratedDeriv_aux (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    MemLp (iteratedDeriv k f) 2 volume :=
  ((SchwartzMap.derivCLM ℝ ℂ)^[k] f).memLp 2 two_ne_zero |>.ae_eq
    (Eventually.of_forall fun t ↦ coe_iterate_derivCLM_aux f k t)

private lemma schwartz_integrable_sub_pow_mul_norm_sq_aux (f : 𝓢(ℝ, ℂ)) (tₘ : ℝ) (m k : ℕ) :
    Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * m) * ‖iteratedDeriv k f t‖ ^ 2) volume := by
  have hpol : Function.HasTemperateGrowth (fun t : ℝ ↦ ((t - tₘ) ^ m : ℝ)) :=
    (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow m
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ ((t - tₘ) ^ m : ℝ))
    ((SchwartzMap.derivCLM ℝ ℂ)^[k] f)
  refine ((ψ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [ψ]
  rw [SchwartzMap.smulLeftCLM_apply_apply hpol, coe_iterate_derivCLM_aux, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm m 2]

private lemma integrable_finset_sum_aux2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux2 s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_zero_aux2 {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_range_le_aux {k : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), f j ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (k + 1)) (fun _ ↦ (1 : ℝ))
    (fun j ↦ |f j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have habs : (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), |f j|) ^ 2 := by
    rw [← sq_abs (∑ j ∈ Finset.range (k + 1), f j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact habs.trans hsq

private lemma iteratedDeriv_cexp_const_mul_aux (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ m * Complex.exp (c * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
      fun s : ℝ ↦ c ^ m * Complex.exp (c * (s : ℂ)) from funext ih]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
    rw [mul_one] at hlin
    rw [(hlin.cexp.const_mul (c ^ m)).deriv, pow_succ]
    ring

private lemma norm_sq_iteratedDeriv_modulate_le_aux (γ : ℝ) (f : ℝ → ℂ) {k : ℕ}
    (hf : ContDiff ℝ k f) (t : ℝ) :
    ‖iteratedDeriv k
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j f t‖ ^ 2 := by
  let c : ℂ := -((γ : ℂ) * Complex.I)
  have hfun : (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) =
      (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) * f := by
    ext s; simp only [Pi.mul_apply, c]; congr 2; push_cast; ring
  have hcexp : ContDiff ℝ k (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hderiv_eq :
      iteratedDeriv k
          (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t =
        Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * c ^ (k - j) * iteratedDeriv j f t := by
    rw [hfun, iteratedDeriv_mul hcexp.contDiffAt hf.contDiffAt, ← Finset.sum_range_reflect,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_cexp_const_mul_aux, show k + 1 - 1 - j = k - j from by omega,
      Nat.choose_symm hjk, Nat.sub_sub_self hjk,
      show c * (t : ℂ) = (-((γ * t : ℝ) : ℂ)) * Complex.I from by simp only [c]; push_cast; ring]
    ring
  have hnorm_c : ‖c‖ = |γ| := by
    rw [show c = ((-γ : ℝ) : ℂ) * Complex.I from by simp only [c]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
  have hpt :
      ‖iteratedDeriv k
          (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ≤
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j f t‖ := by
    rw [hderiv_eq, norm_modulate_aux γ (fun _ ↦ _) t]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hnorm_c]
  have hle := (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans
    (sq_sum_range_le_aux (k := k)
      (fun j ↦ (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j f t‖))
  refine hle.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k - j) 2, pow_mul, sq_abs, ← pow_mul]

private lemma memLp_iteratedDeriv_modulate_aux (γ : ℝ) {p k : ℕ} (hk : k ≤ p) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f) (hf_memLp : ∀ j ≤ p, MemLp (iteratedDeriv j f) 2 volume) :
    MemLp (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s)) 2 volume := by
  have hcd := contDiff_modulate_aux γ hf
  refine (memLp_two_iff_integrable_sq_norm
    ((hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).aestronglyMeasurable)).mpr ?_
  have hdom : Integrable
      (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j f t‖ ^ 2) volume :=
    Integrable.const_mul
      (integrable_finset_sum_aux2 (Finset.range (k + 1)) _ fun j hj ↦
        ((hf_memLp j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)).integrable_norm_pow
          two_ne_zero).const_mul _) _
  exact hdom.mono'
    (((hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_iteratedDeriv_modulate_le_aux γ f (hf.of_le (Nat.cast_le.mpr hk)) t)

private lemma lp_norm_sq_eq_integral_aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : Lp F 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (g x))

private lemma hasTemperateGrowth_cexp_modulate (γ : ℝ) :
    Function.HasTemperateGrowth (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ -((γ : ℂ) * (s : ℂ)) * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I)) := by
    rw [show (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ∘ fun s : ℝ ↦ -((γ : ℂ) * (s : ℂ)) * Complex.I from
      funext fun s ↦ by dsimp only [Function.comp_def]; push_cast; ring]
    exact Complex.contDiff_exp.comp hlin
  refine ⟨hcd, fun m ↦ ⟨0, (|γ| : ℝ) ^ m + 1, fun x ↦ ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I)) =
      fun s : ℝ ↦ Complex.exp ((-(γ : ℂ) * Complex.I) * (s : ℂ)) from
      funext fun s ↦ congrArg Complex.exp
        (by simp only [Complex.ofReal_mul, neg_mul, mul_assoc, mul_comm (s : ℂ) Complex.I]),
    iteratedDeriv_cexp_const_mul_aux, norm_mul, norm_pow,
    show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I from by rw [Complex.ofReal_neg],
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
    show ((-γ : ℝ) : ℂ) * Complex.I * (x : ℂ) = (((-γ * x : ℝ) : ℂ) * Complex.I) from by
      rw [Complex.ofReal_mul, Complex.ofReal_neg]; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero, mul_one]
  linarith

private noncomputable def modulateSchwartz (γ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I)) f

private lemma modulateSchwartz_apply (γ : ℝ) (f : 𝓢(ℝ, ℂ)) (s : ℝ) :
    modulateSchwartz γ f s = Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s := by
  rw [modulateSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cexp_modulate γ),
    smul_eq_mul]

private noncomputable def normSqSchwartz (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℝ) :=
  let reG : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (Complex.reCLM : ℂ →L[ℝ] ℝ) g
  let imG : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (Complex.imCLM : ℂ →L[ℝ] ℝ) g
  SchwartzMap.smulLeftCLM ℝ reG reG + SchwartzMap.smulLeftCLM ℝ imG imG

private lemma normSqSchwartz_apply (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    normSqSchwartz g s = ‖g s‖ ^ 2 := by
  dsimp only [normSqSchwartz]
  set reG : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (Complex.reCLM : ℂ →L[ℝ] ℝ) g
  set imG : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (Complex.imCLM : ℂ →L[ℝ] ℝ) g
  rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply reG.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply imG.hasTemperateGrowth, smul_eq_mul, smul_eq_mul]
  change (g s).re * (g s).re + (g s).im * (g s).im = ‖g s‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma contDiff_norm_sq_modulate_aux (γ : ℝ) {f : ℝ → ℂ} {l m : ℕ}
    (hf : ContDiff ℝ (l + m) f) :
    ContDiff ℝ m (fun s : ℝ ↦ ‖iteratedDeriv l
      (fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) := by
  set h : ℝ → ℂ := fun r : ℝ ↦ Complex.exp (-((γ * r : ℝ) : ℂ) * Complex.I) * f r
  have hcd_l := contDiff_iteratedDeriv_aux (contDiff_modulate_aux γ hf) (le_rfl : l + m ≤ l + m)
  rw [show (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) =
      fun s : ℝ ↦ (iteratedDeriv l h s).re * (iteratedDeriv l h s).re +
        (iteratedDeriv l h s).im * (iteratedDeriv l h s).im from
      funext fun s ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]
  exact ((Complex.reCLM.contDiff.comp hcd_l).mul (Complex.reCLM.contDiff.comp hcd_l)).add
    ((Complex.imCLM.contDiff.comp hcd_l).mul (Complex.imCLM.contDiff.comp hcd_l))

/-! ### Part 1: Weighted $2p$-Order HPW Functional and Uncertainty Inequality -/

/-- The weighted $2p$-order Heisenberg–Pauli–Weyl (HPW) uncertainty functional with real weight
$\omega : \mathbb{R} \to \mathbb{R}$ centered at $(t_m, \xi_m)$:
$$\widetilde{\mathcal{H}}_{p, \omega}(t_m, \xi_m; f) := \sum_{l = 0}^{\lfloor p/2 \rfloor}
(-1)^{p - l} \, \mathrm{PaperLib.Nat.waringCoeff}(p, l) \int_{\mathbb{R}}
\frac{\mathrm{d}^{p - 2l}}{\mathrm{d}t^{p - 2l}}\bigl(\omega(t)(t - t_m)^p\bigr)
\left\|\frac{\mathrm{d}^l}{\mathrm{d}t^l}\bigl(e^{-2\pi i \xi_m t} f(t)\bigr)\right\|^2
\,\mathrm{d}t.$$ -/
@[expose]
noncomputable def weightedHpwFunctional (ω : ℝ → ℝ) (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∑ l ∈ Finset.range (p / 2 + 1),
    (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
      ∫ t : ℝ, iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2

/-- Definitional unfolding of `weightedHpwFunctional`. -/
@[simp, grind =]
theorem weightedHpwFunctional_def (ω : ℝ → ℝ) (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) :
    weightedHpwFunctional ω p tₘ ξₘ f =
      ∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
          ∫ t : ℝ, iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
            ‖iteratedDeriv l (fun s : ℝ ↦
              Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 :=
  rfl

private lemma iteratedDeriv_sub_pow_aux (n k : ℕ) (tₘ t : ℝ) (hk : k ≤ n) :
    iteratedDeriv k (fun s : ℝ ↦ (s - tₘ) ^ n) t =
      ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (t - tₘ) ^ (n - k) := by
  induction k generalizing t with
  | zero => simp [Nat.div_self (Nat.factorial_pos n)]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ (s - tₘ) ^ n) =
      fun s : ℝ ↦ ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (s - tₘ) ^ (n - k) from
      funext fun s ↦ ih s (by omega)]
    have hderiv : HasDerivAt
        (fun s : ℝ ↦ ((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) * (s - tₘ) ^ (n - k))
        (((Nat.factorial n / Nat.factorial (n - k) : ℕ) : ℝ) *
          (((n - k : ℕ) : ℝ) * (t - tₘ) ^ (n - k - 1))) t := by
      simpa using (((hasDerivAt_id t).sub_const tₘ).pow (n - k)).const_mul _
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have hfac : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - (k + 1)) := by
      rw [hm, Nat.factorial_succ, show m = n - (k + 1) from by omega]
    have hmul : Nat.factorial n / Nat.factorial (n - k) * (n - k) * Nat.factorial (n - (k + 1)) =
        Nat.factorial n := by
      rw [mul_assoc, ← hfac, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
    have hdiv : Nat.factorial n / Nat.factorial (n - k) * (n - k) =
        Nat.factorial n / Nat.factorial (n - (k + 1)) :=
      (Nat.div_eq_of_eq_mul_left (Nat.factorial_pos _) hmul.symm).symm
    rw [hderiv.deriv, ← mul_assoc, ← Nat.cast_mul, hdiv, show n - k - 1 = n - (k + 1) from by omega]

/-- For unit weight $\omega(t) = 1$, `weightedHpwFunctional` reduces identically to
`hpwFunctional`. -/
theorem weightedHpwFunctional_one_eq (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) :
    weightedHpwFunctional (fun _ ↦ 1) p tₘ ξₘ f = hpwFunctional p tₘ ξₘ f := by
  rw [weightedHpwFunctional_def, hpwFunctional_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h2lp : 2 * l ≤ p := by
    rw [mul_comm]
    exact Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hint :
      (∫ t : ℝ, iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ (1 : ℝ) * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) =
      ((Nat.factorial p / Nat.factorial (2 * l) : ℕ) : ℝ) *
        ∫ t : ℝ, (t - tₘ) ^ (2 * l) *
          ‖iteratedDeriv l (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (fun s : ℝ ↦ (1 : ℝ) * (s - tₘ) ^ p) = fun s : ℝ ↦ (s - tₘ) ^ p from
      funext fun s ↦ one_mul _,
      iteratedDeriv_sub_pow_aux p (p - 2 * l) tₘ t (by omega),
      show p - (p - 2 * l) = 2 * l from by omega]
    ring
  rw [hint]; ring

/-- At order $p = 1$, `weightedHpwFunctional` equals minus the first-derivative weighted energy
integral $-\int_{\mathbb{R}} \frac{\mathrm{d}}{\mathrm{d}t}[\omega(t)(t - t_m)] \|f(t)\|^2
\,\mathrm{d}t$. -/
theorem weightedHpwFunctional_order_one (ω : ℝ → ℝ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) :
    weightedHpwFunctional ω 1 tₘ ξₘ f =
      -∫ t : ℝ, deriv (fun s : ℝ ↦ ω s * (s - tₘ)) t * ‖f t‖ ^ 2 := by
  rw [weightedHpwFunctional_def, show (1 : ℕ) / 2 + 1 = 1 from rfl, Finset.sum_range_one]
  have hwc : PaperLib.Nat.waringCoeff 1 0 = 1 := rfl
  simp only [tsub_zero, pow_one, hwc, Nat.cast_one, mul_one, mul_zero, iteratedDeriv_one,
    iteratedDeriv_zero]
  have hint :
      (∫ t : ℝ, deriv (fun s : ℝ ↦ ω s * (s - tₘ)) t *
        ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖ ^ 2) =
      ∫ t : ℝ, deriv (fun s : ℝ ↦ ω s * (s - tₘ)) t * ‖f t‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [norm_modulate_aux])
  rw [hint]; ring

/-- **Weighted integration-by-parts representation of the $2p$-order HPW functional**: for any
$p \ge 1$, real weight $\omega \in C^p(\mathbb{R}, \mathbb{R})$, centers
$t_m, \xi_m \in \mathbb{R}$, and $f \in C^p(\mathbb{R}, \mathbb{C})$ with
$\omega(t)(t - t_m)^p f(t) \in L^2(\mathbb{R})$, $f^{(k)} \in L^2(\mathbb{R})$ ($0 \le k \le p$),
and convergent IBP integrals with vanishing boundary sums at $\pm\infty$,
$$\widetilde{\mathcal{H}}_{p, \omega}(t_m, \xi_m; f) = 2 \, \mathrm{Re} \int_{\mathbb{R}}
\omega(t)(t - t_m)^p h(t) \overline{h^{(p)}(t)} \,\mathrm{d}t, \qquad
h(t) = e^{-2\pi i \xi_m t} f(t).$$ -/
theorem weightedHpwFunctional_eq_two_mul_re_integral {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (h_rhs_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) volume)
    (h_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      (ω t * (t - tₘ) ^ p) *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t) volume)
    (h_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atBot (𝓝 0)) :
    weightedHpwFunctional ω p tₘ ξₘ f =
      2 * (∫ t : ℝ, ω t * (t - tₘ) ^ p *
        (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
          starRingEnd ℂ (iteratedDeriv p (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t))).re := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd : ContDiff ℝ p h := contDiff_modulate_aux (2 * Real.pi * ξₘ) hf
  let u : ℝ → ℝ := fun s ↦ ω s * (s - tₘ) ^ p
  have hu_cd : ContDiff ℝ p u := hω.mul ((contDiff_id.sub contDiff_const).pow p)
  have hterm_ibp : ∀ l ∈ Finset.range (p / 2 + 1),
      (∫ t : ℝ, iteratedDeriv (p - 2 * l) u t * ‖iteratedDeriv l h t‖ ^ 2) =
        (-1 : ℝ) ^ (p - 2 * l) *
          ∫ t : ℝ, u t * iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t := by
    intro l hl
    have hlp : l ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h2lp : 2 * l ≤ p := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div 2 l p hlp
    have hle_lp : l + (p - 2 * l) ≤ p := by omega
    have hcd_u : ContDiff ℝ ((p - 2 * l : ℕ)) u :=
      hu_cd.of_le (Nat.cast_le.mpr (Nat.sub_le p (2 * l)))
    have hcd_v : ContDiff ℝ ((p - 2 * l : ℕ)) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) :=
      contDiff_norm_sq_modulate_aux (2 * Real.pi * ξₘ) (hf.of_le (Nat.cast_le.mpr hle_lp))
    have htop : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range (p - 2 * l),
        (-1 : ℝ) ^ r * (iteratedDeriv r u t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t))
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero_aux2 (Finset.range (p - 2 * l)) _ fun r hr ↦ by
        simpa only [mul_zero] using
          (h_bdry l hlp r (Finset.mem_range.mp hr)).1.const_mul ((-1 : ℝ) ^ r)
    have hbot : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range (p - 2 * l),
        (-1 : ℝ) ^ r * (iteratedDeriv r u t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t))
        atBot (𝓝 0) :=
      tendsto_finset_sum_zero_aux2 (Finset.range (p - 2 * l)) _ fun r hr ↦ by
        simpa only [mul_zero] using
          (h_bdry l hlp r (Finset.mem_range.mp hr)).2.const_mul ((-1 : ℝ) ^ r)
    have hibp := integral_mul_iteratedDeriv (p - 2 * l) hcd_u hcd_v
      (h_ibp_int l hlp) (h_rhs_int l hlp) htop hbot
    have hsign : (-1 : ℝ) ^ (p - 2 * l) * (-1 : ℝ) ^ (p - 2 * l) = 1 := by
      rw [← pow_add, show (p - 2 * l) + (p - 2 * l) = 2 * (p - 2 * l) from by omega, pow_mul,
        neg_one_sq, one_pow]
    calc (∫ t : ℝ, iteratedDeriv (p - 2 * l) u t * ‖iteratedDeriv l h t‖ ^ 2)
        = (-1 : ℝ) ^ (p - 2 * l) * ((-1 : ℝ) ^ (p - 2 * l) *
            ∫ t : ℝ, iteratedDeriv (p - 2 * l) u t * ‖iteratedDeriv l h t‖ ^ 2) := by
          rw [← mul_assoc, hsign, one_mul]
      _ = _ := by rw [hibp]
  have hwaring_pt : ∀ t : ℝ,
      (∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) =
      2 * (h t * starRingEnd ℂ (iteratedDeriv p h t)).re := fun t ↦ by
    have hre := congrArg Complex.re (iteratedDeriv_mul_conj_add h hp hcd t)
    have hconj : (iteratedDeriv p h t * starRingEnd ℂ (h t)).re =
        (h t * starRingEnd ℂ (iteratedDeriv p h t)).re := by
      rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [Complex.add_re, hconj, ← two_mul] at hre
    refine (hre.trans ?_).symm
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h2lp : 2 * l ≤ p := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    change ((-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) * iteratedDeriv (p - 2 * l)
      (fun s : ℝ ↦ Complex.ofRealCLM (‖iteratedDeriv l h s‖ ^ 2)) t).re = _
    have hle_lp : l + (p - 2 * l) ≤ p := by omega
    have hf_le : ContDiff ℝ (l + (p - 2 * l)) f := hf.of_le (Nat.cast_le.mpr hle_lp)
    rw [iteratedDeriv_clm_comp_aux (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
      (contDiff_norm_sq_modulate_aux _ hf_le) t]
    have hcast : (-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) *
        (Complex.ofRealCLM (iteratedDeriv (p - 2 * l)
          (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t)) =
        (((-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t : ℝ) : ℂ) := by
      change (-1 : ℂ) ^ l * ((PaperLib.Nat.waringCoeff p l : ℕ) : ℂ) *
        ((iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t : ℝ) : ℂ) = _
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [weightedHpwFunctional_def]
  have hsum_eq :
      (∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ) *
          ∫ t : ℝ, iteratedDeriv (p - 2 * l) u t * ‖iteratedDeriv l h t‖ ^ 2) =
      ∫ t : ℝ, u t * ∑ l ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
          iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t := by
    rw [show (fun t : ℝ ↦ u t * ∑ l ∈ Finset.range (p / 2 + 1),
          (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
            iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) =
        fun t : ℝ ↦ ∑ l ∈ Finset.range (p / 2 + 1),
          (-1 : ℝ) ^ l * (PaperLib.Nat.waringCoeff p l : ℝ) *
            (u t * iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) t) from
        funext fun t ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finset_sum_aux2 _ _ fun l hl ↦
        (h_ibp_int l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul _]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    conv_rhs => rw [integral_const_mul]
    rw [hterm_ibp l hl, ← mul_assoc ((-1 : ℝ) ^ (p - l) * (PaperLib.Nat.waringCoeff p l : ℝ))]
    congr 1
    have h2lp : 2 * l ≤ p := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div 2 l p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have hsign : (-1 : ℝ) ^ (p - l) * (-1 : ℝ) ^ (p - 2 * l) = (-1 : ℝ) ^ l := by
      rw [← pow_add, show (p - l) + (p - 2 * l) = l + 2 * (p - 2 * l) from by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [mul_right_comm ((-1 : ℝ) ^ (p - l)), hsign]
  rw [hsum_eq]
  simp_rw [hwaring_pt]
  have hmem1 : MemLp (fun t : ℝ ↦ ‖(u t : ℂ) * h t‖) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖(u t : ℂ) * h t‖) volume :=
      ((Complex.continuous_ofReal.comp hu_cd.continuous).mul
        hcd.continuous).norm.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [u, h]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_modulate_aux, mul_pow, sq_abs, mul_pow, ← pow_mul, mul_comm p 2]
  have hmem2 : MemLp (fun t : ℝ ↦ ‖iteratedDeriv p h t‖) 2 volume :=
    (memLp_iteratedDeriv_modulate_aux (2 * Real.pi * ξₘ) le_rfl hf hf_memLp).norm
  have hint_prod :
      Integrable (fun t : ℝ ↦ ‖((u t : ℂ) * h t) * starRingEnd ℂ (iteratedDeriv p h t)‖) volume :=
    (hmem1.integrable_mul hmem2).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]
      rw [← Complex.norm_conj (iteratedDeriv p h t), ← norm_mul])
  have hint_c : Integrable (fun t : ℝ ↦ (u t : ℂ) * (h t * starRingEnd ℂ (iteratedDeriv p h t)))
      volume :=
    hint_prod.mono'
      ((Complex.ofRealCLM.continuous.comp hu_cd.continuous).aestronglyMeasurable.mul
        (hcd.continuous.aestronglyMeasurable.mul
          (continuous_star.comp_aestronglyMeasurable
            (hcd.continuous_iteratedDeriv p le_rfl).aestronglyMeasurable)))
      (Eventually.of_forall fun t ↦ by
        rw [show (u t : ℂ) * (h t * starRingEnd ℂ (iteratedDeriv p h t)) =
          ((u t : ℂ) * h t) * starRingEnd ℂ (iteratedDeriv p h t) from by ring])
  have hre_int := integral_re hint_c
  simp only [RCLike.re_to_complex] at hre_int
  rw [show (∫ t : ℝ, u t * (2 * (h t * starRingEnd ℂ (iteratedDeriv p h t)).re)) =
      2 * ∫ t : ℝ, u t * (h t * starRingEnd ℂ (iteratedDeriv p h t)).re from by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
  congr 1
  have hre_eq :
      (∫ t : ℝ, u t * (h t * starRingEnd ℂ (iteratedDeriv p h t)).re) =
      (∫ t : ℝ, (u t : ℂ) * (h t * starRingEnd ℂ (iteratedDeriv p h t))).re := by
    rw [← hre_int]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [Complex.re_ofReal_mul])
  rw [hre_eq]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only [u, h]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, mul_assoc])

private lemma hasTemperateGrowth_iteratedDeriv_aux {u : ℝ → ℝ}
    (hu_tg : Function.HasTemperateGrowth u) (m : ℕ) :
    Function.HasTemperateGrowth (iteratedDeriv m u) := by
  refine ⟨contDiff_infty.mpr fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · exact ((hu_tg.1.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv
        (m + j) le_rfl).congr fun t ↦ (iteratedDeriv_add_nat_aux u j m t).symm
    · have hd := (hu_tg.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv
        (m + j) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + j)))
      exact fun t ↦ (hd t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ iteratedDeriv_add_nat_aux u j m s)
  · obtain ⟨k, C, _, hC⟩ := hu_tg.norm_iteratedFDeriv_le_uniform (m + n)
    refine ⟨k, C, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_add_nat_aux,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC (m + n) le_rfl x

private lemma tendsto_zero_of_schwartz_real_aux (ψ : 𝓢(ℝ, ℝ)) :
    Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ψ.decay 1 0
  have hbound : ∀ x : ℝ, x ≠ 0 → ‖ψ x‖ ≤ C / |x| := fun x hx ↦ by
    have h1 := hC x
    rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rwa [Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hx), mul_comm]
  have hlim_top : Tendsto (fun x : ℝ ↦ C / |x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact congrArg (C / ·) (abs_of_pos hx).symm
  have hlim_bot : Tendsto (fun x : ℝ ↦ C / |x|) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ C / (-x)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact congrArg (C / ·) (abs_of_neg hx).symm
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ne_atTop 0 |>.mono hbound) hlim_top),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ne_atBot 0 |>.mono hbound) hlim_bot)⟩

/-- **Weighted integration-by-parts representation of the $2p$-order HPW functional on Schwartz
space**: for any $p \ge 1$, smooth temperate-growth real weight
$\omega : \mathbb{R} \to \mathbb{R}$, centers $t_m, \xi_m \in \mathbb{R}$, and Schwartz signal
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$$\widetilde{\mathcal{H}}_{p, \omega}(t_m, \xi_m; f) = 2 \, \mathrm{Re} \int_{\mathbb{R}}
\omega(t)(t - t_m)^p h(t) \overline{h^{(p)}(t)} \,\mathrm{d}t, \qquad
h(t) = e^{-2\pi i \xi_m t} f(t).$$ -/
theorem schwartz_weightedHpwFunctional_eq_two_mul_re_integral {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    weightedHpwFunctional ω p tₘ ξₘ f =
      2 * (∫ t : ℝ, ω t * (t - tₘ) ^ p *
        (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
          starRingEnd ℂ (iteratedDeriv p (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t))).re := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hmod : ⇑(modulateSchwartz (2 * Real.pi * ξₘ) f) = h :=
    funext fun s ↦ modulateSchwartz_apply _ f s
  let u : ℝ → ℝ := fun s ↦ ω s * (s - tₘ) ^ p
  have hu_tg : Function.HasTemperateGrowth u :=
    hω.mul ((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p)
  have hder_tg : ∀ m : ℕ, Function.HasTemperateGrowth (iteratedDeriv m u) :=
    hasTemperateGrowth_iteratedDeriv_aux hu_tg
  have hsch_norm_sq : ∀ l : ℕ,
      (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) =
        normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f)) := fun l ↦
    funext fun s ↦ by
      rw [normSqSchwartz_apply, coe_iterate_derivCLM_aux, hmod]
  have hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume := by
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ u f
    refine ((ψ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg]
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul, mul_comm p 2]
  refine weightedHpwFunctional_eq_two_mul_re_integral hp
    (hω.1.of_le (WithTop.coe_le_coe.mpr le_top)) tₘ ξₘ (schwartz_contDiff_aux f p) hwt_int
    (fun k _ ↦ schwartz_memLp_iteratedDeriv_aux f k) ?_ ?_ ?_
  · intro l _
    change Integrable (fun t ↦ iteratedDeriv (p - 2 * l) u t *
      (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) volume
    rw [hsch_norm_sq l]
    exact (SchwartzMap.smulLeftCLM ℝ (iteratedDeriv (p - 2 * l) u)
      (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
        (modulateSchwartz (2 * Real.pi * ξₘ) f)))).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg _), smul_eq_mul])
  · intro l _
    change Integrable (fun t ↦ u t * iteratedDeriv (p - 2 * l)
      (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) volume
    rw [hsch_norm_sq l]
    exact (SchwartzMap.smulLeftCLM ℝ u
      ((SchwartzMap.derivCLM ℝ ℝ)^[p - 2 * l]
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))))).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg, smul_eq_mul, coe_iterate_derivCLM_aux])
  · intro l _ r _
    change Tendsto (fun t ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) atBot (𝓝 0)
    rw [hsch_norm_sq l]
    let φ : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (iteratedDeriv r u)
      ((SchwartzMap.derivCLM ℝ ℝ)^[p - 2 * l - 1 - r]
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))))
    have hφ_eq : (fun t : ℝ ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))) t) = (φ : ℝ → ℝ) := funext fun t ↦ by
      dsimp only [φ]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg r), smul_eq_mul, coe_iterate_derivCLM_aux]
    rw [hφ_eq]
    exact tendsto_zero_of_schwartz_real_aux φ

/-- **Weighted $C^p$ $2p$-order HPW uncertainty inequality**: for any $p \ge 1$, real weight
$\omega \in C^p(\mathbb{R}, \mathbb{R})$, centers $t_m, \xi_m \in \mathbb{R}$, and
$f \in C^p(\mathbb{R}, \mathbb{C})$ with $f^{(k)} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
($0 \le k \le p$), $\omega(t)(t - t_m)^p f(t) \in L^2(\mathbb{R})$, and convergent IBP integrals
with vanishing boundary sums at $\pm\infty$,
$$\left(\frac{\bigl|\widetilde{\mathcal{H}}_{p, \omega}(t_m, \xi_m; f)\bigr|}{2}\right)^{1/p}
\le 2\pi \left(\int_{\mathbb{R}} \omega(t)^2 (t - t_m)^{2p} \|f(t)\|^2
\,\mathrm{d}t\right)^{\frac{1}{2p}}
\left(\int_{\mathbb{R}} (\xi - \xi_m)^{2p}
\|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi\right)^{\frac{1}{2p}}.$$ -/
theorem fourier_weighted_hpw_uncertainty_rpow {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (h_rhs_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) volume)
    (h_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      (ω t * (t - tₘ) ^ p) *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t) volume)
    (h_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atBot (𝓝 0)) :
    (|weightedHpwFunctional ω p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / (2 * (p : ℝ))) *
        (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) ^ (1 / (2 * (p : ℝ))) := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate_aux (2 * Real.pi * ξₘ) hf
  let u : ℝ → ℝ := fun s ↦ ω s * (s - tₘ) ^ p
  have hu_cont : Continuous u := hω.continuous.mul ((continuous_id.sub continuous_const).pow p)
  let ψ₁ : ℝ → ℂ := fun t : ℝ ↦ (u t : ℂ) * h t
  let ψ₂ : ℝ → ℂ := iteratedDeriv p h
  have hmem1 : MemLp ψ₁ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    have hmeas : AEStronglyMeasurable ψ₁ volume :=
      ((Complex.ofRealCLM.continuous.comp hu_cont).mul hcd.continuous).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ₁, u, h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_modulate_aux, mul_pow, sq_abs,
      mul_pow, ← pow_mul, mul_comm p 2]
  have hmem2 : MemLp ψ₂ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact memLp_iteratedDeriv_modulate_aux (2 * Real.pi * ξₘ) le_rfl hf hf_memLp
  have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    hmem1 hmem2
  have hsq_eq : ∀ q : ℝ → ℝ, (∫ a : ℝ, q a ^ (2 : ℝ)) = ∫ a : ℝ, q a ^ (2 : ℕ) :=
    fun q ↦ integral_congr_ae (Eventually.of_forall fun a ↦ Real.rpow_two (q a))
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsq_eq, hsq_eq] at hhold
  have hint_eq : (∫ t : ℝ, ω t * (t - tₘ) ^ p *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
        starRingEnd ℂ (iteratedDeriv p h t))) =
      ∫ t : ℝ, ψ₁ t * starRingEnd ℂ (ψ₂ t) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [ψ₁, ψ₂, u, h]; push_cast; ring)
  have hnorm1 : (∫ t : ℝ, ‖ψ₁ t‖ ^ 2) = ∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [ψ₁, u, h]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_modulate_aux, mul_pow, sq_abs,
        mul_pow, ← pow_mul, mul_comm p 2])
  have hnorm2 : (∫ t : ℝ, ‖ψ₂ t‖ ^ 2) =
      (2 * Real.pi) ^ (2 * p) * ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 := by
    have hppr := integral_sub_pow_mul_norm_fourier_sq p ξₘ hf hf_int hf_memLp
    rw [hppr, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have habs_le : |weightedHpwFunctional ω p tₘ ξₘ f| / 2 ≤
      (2 * Real.pi) ^ p *
        ((∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ ξₘ hf hwt_int hf_memLp
        h_rhs_int h_ibp_int h_bdry,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), mul_div_cancel_left₀ _ two_ne_zero]
    change |((∫ t : ℝ, ω t * (t - tₘ) ^ p *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
        starRingEnd ℂ (iteratedDeriv p h t)))).re| ≤ _
    rw [hint_eq]
    have hnorm_eq : (fun a : ℝ ↦ ‖ψ₁ a * starRingEnd ℂ (ψ₂ a)‖) =
        fun a : ℝ ↦ ‖ψ₁ a‖ * ‖ψ₂ a‖ :=
      funext fun a ↦ by rw [norm_mul, Complex.norm_conj]
    have hcs : |((∫ t : ℝ, ψ₁ t * starRingEnd ℂ (ψ₂ t))).re| ≤
        Real.sqrt (∫ t : ℝ, ‖ψ₁ t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖ψ₂ t‖ ^ 2) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      rw [hnorm_eq]
      exact hhold
    refine hcs.trans_eq ?_
    rw [hnorm1, hnorm2, Real.sqrt_mul (by positivity),
      show (2 * Real.pi) ^ (2 * p) = ((2 * Real.pi) ^ p) ^ 2 from by
        rw [← pow_mul, mul_comm p 2],
      Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      mul_left_comm ((∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / 2 : ℝ)),
      ← mul_assoc]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ht_nn : 0 ≤ ∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2 :=
    integral_nonneg fun t ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (Even.pow_nonneg (even_two_mul p) (t - tₘ))) (sq_nonneg _)
  have hξ_nn : 0 ≤ ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ mul_nonneg (Even.pow_nonneg (even_two_mul p) (ξ - ξₘ)) (sq_nonneg _)
  have hrpow := Real.rpow_le_rpow (by positivity) habs_le (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 * Real.pi) p, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul ht_nn, ← Real.rpow_mul hξ_nn,
    show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) from by ring, ← mul_assoc] at hrpow
  exact hrpow

/-- **Weighted Schwartz $2p$-order HPW uncertainty inequality**: for any $p \ge 1$, real weight
$\omega : \mathbb{R} \to \mathbb{R}$ of temperate growth, centers $t_m, \xi_m \in \mathbb{R}$, and
Schwartz signal $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$$\left(\frac{\bigl|\widetilde{\mathcal{H}}_{p, \omega}(t_m, \xi_m; f)\bigr|}{2}\right)^{1/p}
\le 2\pi \left(\int_{\mathbb{R}} \omega(t)^2 (t - t_m)^{2p} \|f(t)\|^2
\,\mathrm{d}t\right)^{\frac{1}{2p}}
\left(\int_{\mathbb{R}} (\xi - \xi_m)^{2p}
\|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi\right)^{\frac{1}{2p}}.$$ -/
theorem schwartz_fourier_weighted_hpw_uncertainty_rpow {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|weightedHpwFunctional ω p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / (2 * (p : ℝ))) *
        (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) ^ (1 / (2 * (p : ℝ))) := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hmod : ⇑(modulateSchwartz (2 * Real.pi * ξₘ) f) = h :=
    funext fun s ↦ modulateSchwartz_apply _ f s
  let u : ℝ → ℝ := fun s ↦ ω s * (s - tₘ) ^ p
  have hu_tg : Function.HasTemperateGrowth u :=
    hω.mul ((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p)
  have hder_tg : ∀ m : ℕ, Function.HasTemperateGrowth (iteratedDeriv m u) :=
    hasTemperateGrowth_iteratedDeriv_aux hu_tg
  have hsch_norm_sq : ∀ l : ℕ,
      (fun s : ℝ ↦ ‖iteratedDeriv l h s‖ ^ 2) =
        normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f)) := fun l ↦
    funext fun s ↦ by
      rw [normSqSchwartz_apply, coe_iterate_derivCLM_aux, hmod]
  have hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume := by
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ u f
    refine ((ψ.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg]
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul, mul_comm p 2]
  refine fourier_weighted_hpw_uncertainty_rpow hp
    (hω.1.of_le (WithTop.coe_le_coe.mpr le_top)) tₘ ξₘ (schwartz_contDiff_aux f p)
    (fun k _ ↦ schwartz_integrable_iteratedDeriv_aux f k)
    (fun k _ ↦ schwartz_memLp_iteratedDeriv_aux f k) hwt_int ?_ ?_ ?_
  · intro l _
    change Integrable (fun t ↦ iteratedDeriv (p - 2 * l) u t *
      (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) volume
    rw [hsch_norm_sq l]
    exact (SchwartzMap.smulLeftCLM ℝ (iteratedDeriv (p - 2 * l) u)
      (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
        (modulateSchwartz (2 * Real.pi * ξₘ) f)))).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg _), smul_eq_mul])
  · intro l _
    change Integrable (fun t ↦ u t * iteratedDeriv (p - 2 * l)
      (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) volume
    rw [hsch_norm_sq l]
    exact (SchwartzMap.smulLeftCLM ℝ u
      ((SchwartzMap.derivCLM ℝ ℝ)^[p - 2 * l]
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))))).integrable.congr
      (Eventually.of_forall fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg, smul_eq_mul, coe_iterate_derivCLM_aux])
  · intro l _ r _
    change Tendsto (fun t ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (fun s ↦ ‖iteratedDeriv l h s‖ ^ 2) t) atBot (𝓝 0)
    rw [hsch_norm_sq l]
    let φ : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (iteratedDeriv r u)
      ((SchwartzMap.derivCLM ℝ ℝ)^[p - 2 * l - 1 - r]
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))))
    have hφ_eq : (fun t : ℝ ↦ iteratedDeriv r u t * iteratedDeriv (p - 2 * l - 1 - r)
        (normSqSchwartz ((SchwartzMap.derivCLM ℝ ℂ)^[l]
          (modulateSchwartz (2 * Real.pi * ξₘ) f))) t) = (φ : ℝ → ℝ) := funext fun t ↦ by
      dsimp only [φ]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg r), smul_eq_mul, coe_iterate_derivCLM_aux]
    rw [hφ_eq]
    exact tendsto_zero_of_schwartz_real_aux φ

/-- **Cauchy–Schwarz upper bound on the $2p$-order HPW functional**:
$$\bigl|\mathcal{H}_p(t_m, \xi_m; f)\bigr| \le 2 (2\pi)^p
\sqrt{\int_{\mathbb{R}} (t - t_m)^{2p} \|f(t)\|^2 \,\mathrm{d}t}
\sqrt{\int_{\mathbb{R}} (\xi - \xi_m)^{2p} \|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi}.$$ -/
theorem abs_hpwFunctional_le {p : ℕ} (hp : 1 ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    |hpwFunctional p tₘ ξₘ f| ≤
      2 * (2 * Real.pi) ^ p *
        Real.sqrt (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) *
        Real.sqrt (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) := by
  let h : ℝ → ℂ :=
    fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
  have hcd := contDiff_modulate_aux (2 * Real.pi * ξₘ) hf
  rw [hpwFunctional_eq_two_mul_re_integral hp tₘ ξₘ hf hf_memLp hf_mom, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hmem1 : MemLp (fun t : ℝ ↦ ‖t - tₘ‖ ^ p * ‖h t‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((((continuous_id.sub continuous_const).norm.pow p).aestronglyMeasurable).mul
        hcd.continuous.aestronglyMeasurable.norm)).mpr ?_
    refine (hf_mom 0 hp).congr (Eventually.of_forall fun t ↦ ?_)
    rw [iteratedDeriv_zero]
    dsimp only [h]
    have hnn : 0 ≤ ‖t - tₘ‖ ^ p *
        ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖ :=
      mul_nonneg (pow_nonneg (norm_nonneg _) p) (norm_nonneg _)
    calc (t - tₘ) ^ (2 * (p - 0)) * ‖f t‖ ^ 2
        = ((t - tₘ) ^ 2) ^ p * ‖f t‖ ^ 2 := by rw [tsub_zero, pow_mul]
      _ = (‖t - tₘ‖ ^ 2) ^ p * ‖f t‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ = (‖t - tₘ‖ ^ p) ^ 2 * ‖f t‖ ^ 2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]
      _ = (‖t - tₘ‖ ^ p *
            ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖) ^ 2 := by
          rw [norm_modulate_aux, mul_pow]
      _ = ‖‖t - tₘ‖ ^ p *
            ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖‖ ^ 2 := by
          rw [Real.norm_of_nonneg hnn]
  have hmem2 : MemLp (fun t : ℝ ↦ ‖iteratedDeriv p h t‖) 2 volume :=
    (memLp_iteratedDeriv_modulate_aux (2 * Real.pi * ξₘ) le_rfl hf hf_memLp).norm
  have hmem1' : MemLp (fun t : ℝ ↦ ‖t - tₘ‖ ^ p * ‖h t‖) (ENNReal.ofReal 2) volume := by
    rwa [show ENNReal.ofReal 2 = 2 by norm_num]
  have hmem2' : MemLp (fun t : ℝ ↦ ‖iteratedDeriv p h t‖) (ENNReal.ofReal 2) volume := by
    rwa [show ENNReal.ofReal 2 = 2 by norm_num]
  have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    hmem1' hmem2'
  have hsq_eq : ∀ q : ℝ → ℝ, (∫ a : ℝ, q a ^ (2 : ℝ)) = ∫ a : ℝ, q a ^ (2 : ℕ) :=
    fun q ↦ integral_congr_ae (Eventually.of_forall fun a ↦ Real.rpow_two (q a))
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsq_eq, hsq_eq] at hhold
  have hint_prod :
      Integrable (fun t : ℝ ↦ ‖‖t - tₘ‖ ^ p * ‖h t‖‖ * ‖‖iteratedDeriv p h t‖‖) volume :=
    (hmem1.integrable_mul hmem2).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) p) (norm_nonneg _)),
        Real.norm_of_nonneg (norm_nonneg _)])
  have hint_c : Integrable (fun t : ℝ ↦ ((t - tₘ : ℝ) : ℂ) ^ p *
      (h t * starRingEnd ℂ (iteratedDeriv p h t))) volume :=
    hint_prod.mono'
      (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow
        p).aestronglyMeasurable.mul (hcd.continuous.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable
          (hcd.continuous_iteratedDeriv p le_rfl).aestronglyMeasurable)))
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_mul, Complex.norm_conj,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) p) (norm_nonneg _)),
          Real.norm_of_nonneg (norm_nonneg _), mul_assoc])
  have habs_int :
      |(∫ t : ℝ, ((t - tₘ : ℝ) : ℂ) ^ p * (h t * starRingEnd ℂ (iteratedDeriv p h t))).re| ≤
        Real.sqrt (∫ t : ℝ, ‖‖t - tₘ‖ ^ p * ‖h t‖‖ ^ 2) *
          Real.sqrt (∫ t : ℝ, ‖‖iteratedDeriv p h t‖‖ ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    refine hhold.trans_eq' (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
    dsimp only
    have hstep :
        ‖((t - tₘ : ℝ) : ℂ) ^ p * (h t * starRingEnd ℂ (iteratedDeriv p h t))‖ =
          ‖t - tₘ‖ ^ p * (‖h t‖ * ‖starRingEnd ℂ (iteratedDeriv p h t)‖) := by
      rw [norm_mul, norm_pow, Complex.norm_real, norm_mul]
    calc ‖‖t - tₘ‖ ^ p * ‖h t‖‖ * ‖‖iteratedDeriv p h t‖‖
        = (‖t - tₘ‖ ^ p * ‖h t‖) * ‖iteratedDeriv p h t‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) p) (norm_nonneg _)),
            Real.norm_of_nonneg (norm_nonneg _)]
      _ = ‖t - tₘ‖ ^ p * (‖h t‖ * ‖starRingEnd ℂ (iteratedDeriv p h t)‖) := by
          rw [Complex.norm_conj, mul_assoc]
      _ = ‖((t - tₘ : ℝ) : ℂ) ^ p * (h t * starRingEnd ℂ (iteratedDeriv p h t))‖ :=
          hstep.symm
  have hfreq_sqrt :
      Real.sqrt (∫ t : ℝ, ‖‖iteratedDeriv p h t‖‖ ^ 2) =
        (2 * Real.pi) ^ p * Real.sqrt (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) := by
    rw [show ∫ t : ℝ, ‖‖iteratedDeriv p h t‖‖ ^ 2 =
        ((2 * Real.pi) ^ p) ^ 2 * ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 from by
        have h1 : (∫ t : ℝ, ‖‖iteratedDeriv p h t‖‖ ^ 2) = ∫ t : ℝ, ‖iteratedDeriv p h t‖ ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by simp)
        rw [h1, integral_sub_pow_mul_norm_fourier_sq p ξₘ hf hf_int hf_memLp, ← pow_mul,
          mul_comm p 2, pow_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have ht_sqrt :
      Real.sqrt (∫ t : ℝ, ‖‖t - tₘ‖ ^ p * ‖h t‖‖ ^ 2) =
        Real.sqrt (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) := by
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [h]
    have hnn : 0 ≤ ‖t - tₘ‖ ^ p *
        ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖ :=
      mul_nonneg (pow_nonneg (norm_nonneg _) p) (norm_nonneg _)
    calc ‖‖t - tₘ‖ ^ p *
          ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖‖ ^ 2
        = (‖t - tₘ‖ ^ p * ‖f t‖) ^ 2 := by rw [Real.norm_of_nonneg hnn, norm_modulate_aux]
      _ = (‖t - tₘ‖ ^ p) ^ 2 * ‖f t‖ ^ 2 := mul_pow _ _ _
      _ = (‖t - tₘ‖ ^ 2) ^ p * ‖f t‖ ^ 2 := by rw [← pow_mul, mul_comm p 2, pow_mul]
      _ = ((t - tₘ) ^ 2) ^ p * ‖f t‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ = (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2 := by rw [← pow_mul]
  have hre_int := integral_re hint_c
  simp only [RCLike.re_to_complex] at hre_int
  have hle2 := mul_le_mul_of_nonneg_left habs_int zero_le_two
  rw [ht_sqrt, hfreq_sqrt] at hle2
  have hle3 :
      2 * |(∫ t : ℝ, ((t - tₘ : ℝ) : ℂ) ^ p *
        (h t * starRingEnd ℂ (iteratedDeriv p h t))).re| ≤
      2 * (2 * Real.pi) ^ p * Real.sqrt (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) *
        Real.sqrt (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) := by
    calc 2 * |(∫ t : ℝ, ((t - tₘ : ℝ) : ℂ) ^ p *
            (h t * starRingEnd ℂ (iteratedDeriv p h t))).re|
        ≤ 2 * (Real.sqrt (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) *
            ((2 * Real.pi) ^ p *
              Real.sqrt (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2))) := hle2
      _ = 2 * (2 * Real.pi) ^ p * Real.sqrt (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) *
            Real.sqrt (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) := by
          rw [mul_left_comm (Real.sqrt _), ← mul_assoc, ← mul_assoc]
  refine hle3.trans_eq' ?_
  congr 2
  refine congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only [h]
  rw [Complex.ofReal_sub]

/-- **Weighted $2p$-order Heisenberg–Pauli–Weyl (HPW) uncertainty inequality**: for $p \ge 1$ and
$f \in C^p(\mathbb{R}, \mathbb{C})$ with $f^{(k)} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and
finite Sobolev moments,
$$\left(\frac{|\mathcal{H}_p(t_m, \xi_m; f)|}{2}\right)^{1/p} \le 2\pi
\left(\int_{\mathbb{R}} (t - t_m)^{2p} \|f(t)\|^2 \,\mathrm{d}t\right)^{\frac{1}{2p}}
\left(\int_{\mathbb{R}} (\xi - \xi_m)^{2p}
\|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi\right)^{\frac{1}{2p}}.$$ -/
theorem fourier_hpw_uncertainty_rpow {p : ℕ} (hp : 1 ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : ∀ k < p,
      Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * (p - k)) * ‖iteratedDeriv k f t‖ ^ 2) volume) :
    (|hpwFunctional p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / (2 * (p : ℝ))) *
        (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) ^ (1 / (2 * (p : ℝ))) := by
  have habs := abs_hpwFunctional_le hp tₘ ξₘ hf hf_int hf_memLp hf_mom
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hdiv : |hpwFunctional p tₘ ξₘ f| / 2 ≤
      (2 * Real.pi) ^ p *
        ((∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    simp only [Real.sqrt_eq_rpow] at habs; linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  have ht_nn : 0 ≤ ∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2 :=
    integral_nonneg fun t ↦ mul_nonneg (Even.pow_nonneg (even_two_mul p) (t - tₘ)) (sq_nonneg _)
  have hξ_nn : 0 ≤ ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 f ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ mul_nonneg (Even.pow_nonneg (even_two_mul p) (ξ - ξₘ)) (sq_nonneg _)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 * Real.pi) p, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul ht_nn, ← Real.rpow_mul hξ_nn,
    show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) from by ring, ← mul_assoc] at hrpow
  exact hrpow

/-- **Schwartz weighted $2p$-order HPW uncertainty inequality** for all
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $p \ge 1$. -/
theorem schwartz_fourier_hpw_uncertainty_rpow {p : ℕ} (hp : 1 ≤ p) (tₘ ξₘ : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    (|hpwFunctional p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (∫ t : ℝ, (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) ^ (1 / (2 * (p : ℝ))) *
        (∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) ^ (1 / (2 * (p : ℝ))) :=
  fourier_hpw_uncertainty_rpow hp tₘ ξₘ (schwartz_contDiff_aux f p)
    (fun k _ ↦ schwartz_integrable_iteratedDeriv_aux f k)
    (fun k _ ↦ schwartz_memLp_iteratedDeriv_aux f k)
    (fun k _ ↦ schwartz_integrable_sub_pow_mul_norm_sq_aux f tₘ (p - k) k)

/-! ### Part 2: Heisenberg–Weyl (HW) $L^p$ Moment and Uncertainty Inequalities ($p \ge 2$) -/

/-- **Hölder second-moment interpolation bound**: for any $p \ge 2$, $t_m \in \mathbb{R}$, and
$g \in L^2(\mathbb{R}, \mathbb{C})$ with finite $p$-th spatial energy moment,
$$\int_{\mathbb{R}} (t - t_m)^2 \|g(t)\|^2 \,\mathrm{d}t \le
\left(\int_{\mathbb{R}} |t - t_m|^p \|g(t)\|^2 \,\mathrm{d}t\right)^{2/p}
\left(\int_{\mathbb{R}} \|g(t)\|^2 \,\mathrm{d}t\right)^{1 - 2/p}.$$ -/
theorem hwMoment_two_le {p : ℕ} (hp : 2 ≤ p) (tₘ : ℝ) {g : ℝ → ℂ}
    (hg_L2 : MemLp g 2 volume)
    (hg_mom : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖g t‖ ^ 2) volume) :
    ∫ t : ℝ, (t - tₘ) ^ 2 * ‖g t‖ ^ 2 ≤
      (∫ t : ℝ, |t - tₘ| ^ p * ‖g t‖ ^ 2) ^ ((2 : ℝ) / (p : ℝ)) *
        (∫ t : ℝ, ‖g t‖ ^ 2) ^ (1 - (2 : ℝ) / (p : ℝ)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · norm_num
  · have hL2_int : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume :=
      hg_L2.integrable_norm_pow two_ne_zero
    have hM_nn : 0 ≤ ∫ t : ℝ, |t - tₘ| ^ p * ‖g t‖ ^ 2 :=
      integral_nonneg fun t ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    have hE_nn : 0 ≤ ∫ t : ℝ, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp2' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hV_int : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖g t‖ ^ 2) volume :=
      (hL2_int.add hg_mom).mono
        (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.mul
          (hg_L2.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun t ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
              (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)))]
          have hle : (t - tₘ) ^ 2 ≤ 1 + |t - tₘ| ^ p := by
            rw [← sq_abs (t - tₘ)]
            rcases le_total |t - tₘ| 1 with ht1 | ht1
            · exact (pow_le_one₀ (abs_nonneg _) ht1).trans
                (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
            · exact (pow_le_pow_right₀ ht1 hp).trans (le_add_of_nonneg_left zero_le_one)
          nlinarith [sq_nonneg ‖g t‖])
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hae : (fun t : ℝ ↦ |t - tₘ| ^ p * ‖g t‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (sq_nonneg _)) hg_mom).mp hM0.symm
      have hae2 : (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖g t‖ ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with t ht
        dsimp only [Pi.zero_apply] at ht ⊢
        rcases mul_eq_zero.mp ht with hpow | hn
        · have hzero : t - tₘ = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
          rw [hzero, sq, zero_mul, zero_mul]
        · rw [hn, mul_zero]
      rw [integral_congr_ae hae2, integral_zero, ← hM0,
        Real.zero_rpow (by positivity), zero_mul]
    · rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
      · have hae : (fun t : ℝ ↦ ‖g t‖ ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hL2_int).mp hE0.symm
        have hae2 : (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖g t‖ ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae] with t ht
          dsimp only [Pi.zero_apply] at ht ⊢
          rw [ht, mul_zero]
        rw [integral_congr_ae hae2, integral_zero, ← hE0,
          Real.zero_rpow (ne_of_gt (by rw [sub_pos, div_lt_one hp_pos]; exact hp2')), mul_zero]
      · set M : ℝ := ∫ t : ℝ, |t - tₘ| ^ p * ‖g t‖ ^ 2
        set E : ℝ := ∫ t : ℝ, ‖g t‖ ^ 2
        set s : ℝ := (E / M) ^ ((1 : ℝ) / (p : ℝ))
        have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hE_pos hM_pos) _
        have hs_pow : s ^ p = E / M := by
          dsimp only [s]
          rw [← Real.rpow_natCast ((E / M) ^ _), ← Real.rpow_mul (div_pos hE_pos hM_pos).le,
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hpq : ((p : ℝ) / 2).HolderConjugate ((p : ℝ) / ((p : ℝ) - 2)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨by linarith, ?_⟩
          field_simp; ring
        have hpt : ∀ t : ℝ, s ^ 2 * ((t - tₘ) ^ 2 * ‖g t‖ ^ 2) ≤
            ((2 : ℝ) / (p : ℝ) * s ^ p) * (|t - tₘ| ^ p * ‖g t‖ ^ 2) +
              (1 - (2 : ℝ) / (p : ℝ)) * ‖g t‖ ^ 2 := fun t ↦ by
          have hyoung := Real.young_inequality_of_nonneg
            (a := s ^ 2 * (t - tₘ) ^ 2) (b := (1 : ℝ))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one hpq
          have hlhs : (s ^ 2 * (t - tₘ) ^ 2) ^ ((p : ℝ) / 2) / ((p : ℝ) / 2) =
              (2 : ℝ) / (p : ℝ) * (s ^ p * |t - tₘ| ^ p) := by
            rw [← sq_abs (t - tₘ), ← mul_pow, ← Real.rpow_natCast (s * |t - tₘ|) 2,
              ← Real.rpow_mul (mul_nonneg hs_pos.le (abs_nonneg _)),
              show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) from by push_cast; ring,
              Real.rpow_natCast, mul_pow, div_eq_mul_inv, inv_div, mul_comm]
          have hrhs1 : (1 : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 2)) / ((p : ℝ) / ((p : ℝ) - 2)) =
              1 - (2 : ℝ) / (p : ℝ) := by
            rw [Real.one_rpow, one_div, inv_div]; field_simp
          rw [mul_one, hlhs, hrhs1] at hyoung
          have hmul := mul_le_mul_of_nonneg_right hyoung (sq_nonneg ‖g t‖)
          linarith
        have hint_le := integral_mono (hV_int.const_mul (s ^ 2))
          ((hg_mom.const_mul _).add (hL2_int.const_mul _)) hpt
        have hint_comb : s ^ 2 * (∫ t : ℝ, (t - tₘ) ^ 2 * ‖g t‖ ^ 2) ≤
            (2 : ℝ) / (p : ℝ) * s ^ p * M + (1 - (2 : ℝ) / (p : ℝ)) * E := by
          rw [integral_const_mul (μ := volume) (s ^ 2)] at hint_le
          refine hint_le.trans_eq ?_
          exact (integral_add (hg_mom.const_mul ((2 : ℝ) / (p : ℝ) * s ^ p))
            (hL2_int.const_mul (1 - (2 : ℝ) / (p : ℝ)))).trans (by
              rw [integral_const_mul (μ := volume) ((2 : ℝ) / (p : ℝ) * s ^ p),
                integral_const_mul (μ := volume) (1 - (2 : ℝ) / (p : ℝ))])
        rw [hs_pow, mul_assoc ((2 : ℝ) / (p : ℝ)), div_mul_cancel₀ E hM_pos.ne',
          show (2 : ℝ) / (p : ℝ) * E + (1 - (2 : ℝ) / (p : ℝ)) * E = E from by ring] at hint_comb
        have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
        have hdiv := div_le_div_of_nonneg_right hint_comb hs2_pos.le
        rw [mul_div_cancel_left₀ _ hs2_pos.ne'] at hdiv
        refine hdiv.trans_eq ?_
        have hs2_eq : s ^ 2 = E ^ ((2 : ℝ) / (p : ℝ)) / M ^ ((2 : ℝ) / (p : ℝ)) := by
          dsimp only [s]
          rw [Real.div_rpow hE_pos.le hM_pos.le, div_pow, ← Real.rpow_natCast (E ^ _) 2,
            ← Real.rpow_natCast (M ^ _) 2, ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hM_pos.le,
            show (1 : ℝ) / (p : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) / (p : ℝ) from by
              push_cast; field_simp]
        rw [hs2_eq, div_div_eq_mul_div, mul_comm E]
        nth_rw 1 [← Real.rpow_one E]
        rw [mul_div_assoc, ← Real.rpow_sub hE_pos]

/-- **Heisenberg–Weyl (HW) $L^p$ uncertainty inequality ($p \ge 2$)**: for $p \ge 2$, centers
$t_m, \xi_m \in \mathbb{R}$, and $f \in C^1(\mathbb{R}, \mathbb{C})$ with
$f, f' \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and finite $p$-th spatial/frequency moments,
$$\frac{1}{4\pi} \left(\int_{\mathbb{R}} \|f(t)\|^2 \,\mathrm{d}t\right)^{2/p} \le
\left(\int_{\mathbb{R}} |t - t_m|^p \|f(t)\|^2 \,\mathrm{d}t\right)^{1/p}
\left(\int_{\mathbb{R}} |\xi - \xi_m|^p \|(\mathcal{F}f)(\xi)\|^2 \,\mathrm{d}\xi\right)^{1/p}.$$ -/
theorem fourier_hw_uncertainty {p : ℕ} (hp : 2 ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f)
    (hf_int : ∀ k ≤ 1, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ 1, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖𝓕 f ξ‖ ^ 2) volume) :
    (4 * Real.pi)⁻¹ * (∫ t : ℝ, ‖f t‖ ^ 2) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (∫ t : ℝ, |t - tₘ| ^ p * ‖f t‖ ^ 2) ^ ((1 : ℝ) / (p : ℝ)) *
        (∫ ξ : ℝ, |ξ - ξₘ| ^ p * ‖𝓕 f ξ‖ ^ 2) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hE_nn : 0 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hMₜ_nn : 0 ≤ ∫ t : ℝ, |t - tₘ| ^ p * ‖f t‖ ^ 2 :=
    integral_nonneg fun t ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hMξ_nn : 0 ≤ ∫ ξ : ℝ, |ξ - ξₘ| ^ p * ‖𝓕 f ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · rw [← hE0, Real.zero_rpow (by positivity), mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hMₜ_nn _) (Real.rpow_nonneg hMξ_nn _)
  · set E : ℝ := ∫ t : ℝ, ‖f t‖ ^ 2
    set Mₜ : ℝ := ∫ t : ℝ, |t - tₘ| ^ p * ‖f t‖ ^ 2
    set M_ξ : ℝ := ∫ ξ : ℝ, |ξ - ξₘ| ^ p * ‖𝓕 f ξ‖ ^ 2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hf0_mem : MemLp f 2 volume := by
      simpa only [iteratedDeriv_zero] using hf_memLp 0 (by omega)
    have hf0_int : Integrable f volume := by
      simpa only [iteratedDeriv_zero] using hf_int 0 (by omega)
    have hF_mem : MemLp (𝓕 f) 2 volume :=
      (Lp.memLp (𝓕 (hf0_mem.toLp f) : Lp ℂ 2 volume)).ae_eq
        (hf0_int.coeFn_fourier_toLp hf0_mem)
    have hplanch : (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) = E := by
      have hae := hf0_int.coeFn_fourier_toLp hf0_mem
      have h1 : (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) =
          ∫ ξ : ℝ, ‖(𝓕 (hf0_mem.toLp f) : Lp ℂ 2 volume) ξ‖ ^ 2 :=
        integral_congr_ae (hae.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      rw [h1, ← lp_norm_sq_eq_integral_aux, Lp.norm_fourier_eq, lp_norm_sq_eq_integral_aux]
      exact integral_congr_ae (hf0_mem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
    have h2t := hwMoment_two_le hp tₘ hf0_mem hf_mom
    have h2ξ := hwMoment_two_le hp ξₘ hF_mem hF_mom
    rw [hplanch] at h2ξ
    have hE2_t : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume :=
      ((hf0_mem.integrable_norm_pow two_ne_zero).add hf_mom).mono
        (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.mul
          (hf.continuous.norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
              (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)))]
          have hle : (t - tₘ) ^ 2 ≤ 1 + |t - tₘ| ^ p := by
            rw [← sq_abs (t - tₘ)]
            rcases le_total |t - tₘ| 1 with ht1 | ht1
            · exact (pow_le_one₀ (abs_nonneg _) ht1).trans
                (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
            · exact (pow_le_pow_right₀ ht1 hp).trans (le_add_of_nonneg_left zero_le_one)
          nlinarith [sq_nonneg ‖f t‖])
    have hhpw1 := fourier_hpw_uncertainty_rpow le_rfl tₘ ξₘ hf hf_int hf_memLp
      (fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        simpa only [tsub_zero, mul_one, iteratedDeriv_zero] using hE2_t)
    have hhpw_eval : hpwFunctional 1 tₘ ξₘ f = -E := by
      rw [hpwFunctional_def, show (1 : ℕ) / 2 + 1 = 1 from rfl, Finset.sum_range_one]
      have hwc : PaperLib.Nat.waringCoeff 1 0 = 1 := rfl
      simp only [tsub_zero, pow_one, hwc, Nat.cast_one, mul_one, mul_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.div_one, pow_zero, one_mul, iteratedDeriv_zero]
      have hint_mod :
          (∫ t : ℝ, ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t‖ ^ 2) =
            E :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [norm_modulate_aux])
      rw [hint_mod, neg_one_mul]
    rw [hhpw_eval, abs_neg, abs_of_pos hE_pos, Nat.cast_one, div_one, Real.rpow_one,
      show (1 / (2 * (1 : ℝ))) = 1 / 2 from by ring] at hhpw1
    have hVₜ_nn : 0 ≤ ∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hVξ_nn : 0 ≤ ∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hE2_le : E ^ 2 ≤ (4 * Real.pi) ^ 2 *
        ((∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2) *
          (∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2)) := by
      have h2 := pow_le_pow_left₀ (div_nonneg hE_pos.le zero_le_two) hhpw1 2
      have h16 : (E / 2) ^ 2 = E ^ 2 / 4 := by ring
      have h4 : (2 * Real.pi * (∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
          (4 * Real.pi) ^ 2 / 4 *
            ((∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2) *
              (∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2)) := by
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast ((∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_natCast ((∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hVₜ_nn, ← Real.rpow_mul hVξ_nn,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 from by norm_num, Real.rpow_one, Real.rpow_one]
        ring
      rw [h16, h4] at h2
      linarith
    have hprod_le :
        (∫ t : ℝ, (t - tₘ) ^ 2 * ‖f t‖ ^ 2) * (∫ ξ : ℝ, (ξ - ξₘ) ^ 2 * ‖𝓕 f ξ‖ ^ 2) ≤
          (Mₜ * M_ξ) ^ ((2 : ℝ) / (p : ℝ)) * E ^ (2 - (4 : ℝ) / (p : ℝ)) := by
      have hm := mul_le_mul h2t h2ξ hVξ_nn
        (mul_nonneg (Real.rpow_nonneg hMₜ_nn _) (Real.rpow_nonneg hE_pos.le _))
      have h1 : Mₜ ^ ((2 : ℝ) / (p : ℝ)) * E ^ (1 - (2 : ℝ) / (p : ℝ)) *
          (M_ξ ^ ((2 : ℝ) / (p : ℝ)) * E ^ (1 - (2 : ℝ) / (p : ℝ))) =
          (Mₜ * M_ξ) ^ ((2 : ℝ) / (p : ℝ)) * E ^ (2 - (4 : ℝ) / (p : ℝ)) := by
        calc Mₜ ^ ((2 : ℝ) / (p : ℝ)) * E ^ (1 - (2 : ℝ) / (p : ℝ)) *
              (M_ξ ^ ((2 : ℝ) / (p : ℝ)) * E ^ (1 - (2 : ℝ) / (p : ℝ)))
            = (Mₜ ^ ((2 : ℝ) / (p : ℝ)) * M_ξ ^ ((2 : ℝ) / (p : ℝ))) *
                (E ^ (1 - (2 : ℝ) / (p : ℝ)) * E ^ (1 - (2 : ℝ) / (p : ℝ))) := by ring
          _ = (Mₜ * M_ξ) ^ ((2 : ℝ) / (p : ℝ)) * E ^ (2 - (4 : ℝ) / (p : ℝ)) := by
              rw [← Real.mul_rpow hMₜ_nn hMξ_nn, ← Real.rpow_add hE_pos]
              congr 2; ring
      exact hm.trans h1.le
    have hpow4 :
        E ^ ((4 : ℝ) / (p : ℝ)) ≤
          (4 * Real.pi) ^ 2 * (Mₜ * M_ξ) ^ ((2 : ℝ) / (p : ℝ)) := by
      have hcomb := hE2_le.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _))
      have hdiv_pos : 0 < E ^ (2 - (4 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos hE_pos _
      have hdiv_le : E ^ 2 / E ^ (2 - (4 : ℝ) / (p : ℝ)) ≤
          ((4 * Real.pi) ^ 2 * (Mₜ * M_ξ) ^ ((2 : ℝ) / (p : ℝ))) *
            E ^ (2 - (4 : ℝ) / (p : ℝ)) / E ^ (2 - (4 : ℝ) / (p : ℝ)) :=
        div_le_div_of_nonneg_right (hcomb.trans_eq (by ring)) hdiv_pos.le
      rw [mul_div_cancel_right₀ _ hdiv_pos.ne', ← Real.rpow_natCast E 2,
        ← Real.rpow_sub hE_pos (2 : ℕ) (2 - (4 : ℝ) / (p : ℝ)),
        show ((2 : ℕ) : ℝ) - (2 - (4 : ℝ) / (p : ℝ)) = (4 : ℝ) / (p : ℝ) from by
          norm_num] at hdiv_le
      exact hdiv_le
    have hsq_in : ((4 * Real.pi)⁻¹ * E ^ ((2 : ℝ) / (p : ℝ))) ^ 2 ≤
        (Mₜ ^ ((1 : ℝ) / (p : ℝ)) * M_ξ ^ ((1 : ℝ) / (p : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast (E ^ _) 2,
        ← Real.rpow_natCast (Mₜ ^ _) 2, ← Real.rpow_natCast (M_ξ ^ _) 2,
        ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hMₜ_nn, ← Real.rpow_mul hMξ_nn,
        show (2 : ℝ) / (p : ℝ) * ((2 : ℕ) : ℝ) = (4 : ℝ) / (p : ℝ) from by norm_num; ring,
        show (1 : ℝ) / (p : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) / (p : ℝ) from by norm_num; ring,
        ← Real.mul_rpow hMₜ_nn hMξ_nn]
      exact (mul_le_mul_of_nonneg_left hpow4 (inv_nonneg.mpr (sq_nonneg _))).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])
    exact (abs_le_of_sq_le_sq' hsq_in
      (mul_nonneg (Real.rpow_nonneg hMₜ_nn _) (Real.rpow_nonneg hMξ_nn _))).2

/-- **Schwartz Heisenberg–Weyl (HW) $L^p$ uncertainty inequality ($p \ge 2$)** for all
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $p \ge 2$. -/
theorem schwartz_fourier_hw_uncertainty {p : ℕ} (hp : 2 ≤ p) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (4 * Real.pi)⁻¹ * (∫ t : ℝ, ‖f t‖ ^ 2) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (∫ t : ℝ, |t - tₘ| ^ p * ‖f t‖ ^ 2) ^ ((1 : ℝ) / (p : ℝ)) *
        (∫ ξ : ℝ, |ξ - ξₘ| ^ p * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hmem0 : MemLp (f : ℝ → ℂ) 2 volume := f.memLp 2 two_ne_zero volume
  have hmom_t : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖f t‖ ^ 2) volume := by
    have h1 : Integrable (fun t : ℝ ↦ (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume := by
      simpa only [iteratedDeriv_zero] using schwartz_integrable_sub_pow_mul_norm_sq_aux f tₘ p 0
    exact (hmem0.integrable_norm_pow two_ne_zero |>.add h1).mono
      ((((continuous_id.sub continuous_const).abs.pow p).aestronglyMeasurable).mul
        (f.continuous.norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)),
          Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
            (mul_nonneg (Even.pow_nonneg (even_two_mul p) _) (sq_nonneg _)))]
        have h2p : |t - tₘ| ^ (2 * p) = (t - tₘ) ^ (2 * p) := by
          calc |t - tₘ| ^ (2 * p) = (|t - tₘ| ^ 2) ^ p := pow_mul |t - tₘ| 2 p
            _ = ((t - tₘ) ^ 2) ^ p := by rw [sq_abs]
            _ = (t - tₘ) ^ (2 * p) := (pow_mul (t - tₘ) 2 p).symm
        have hle : |t - tₘ| ^ p ≤ 1 + (t - tₘ) ^ (2 * p) := by
          rw [← h2p]
          rcases le_total |t - tₘ| 1 with ht1 | ht1
          · exact (pow_le_one₀ (abs_nonneg _) ht1).trans
              (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
          · exact (pow_le_pow_right₀ ht1 (by omega : p ≤ 2 * p)).trans
              (le_add_of_nonneg_left zero_le_one)
        nlinarith [sq_nonneg ‖f t‖])
  have hmom_xi : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) volume := by
    have hF_sch : Integrable (fun ξ : ℝ ↦ ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 (hmem0.toLp f) : Lp ℂ 2 volume)).integrable_norm_pow two_ne_zero |>.congr
        ((f.integrable.coeFn_fourier_toLp hmem0).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    have h2p : Integrable (fun ξ : ℝ ↦ (ξ - ξₘ) ^ (2 * p) * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2) volume :=
      integrable_sub_pow_mul_norm_fourier_sq p ξₘ (schwartz_contDiff_aux f p)
        (fun k _ ↦ schwartz_integrable_iteratedDeriv_aux f k)
        (fun k _ ↦ schwartz_memLp_iteratedDeriv_aux f k)
    have hF_cont : Continuous (fun ξ : ℝ ↦ 𝓕 (f : ℝ → ℂ) ξ) :=
      (SchwartzMap.fourierTransformCLM ℂ f).continuous.congr fun ξ ↦
        congrFun (SchwartzMap.fourier_coe f) ξ
    exact (hF_sch.add h2p).mono
      ((((continuous_id.sub continuous_const).abs.pow p).aestronglyMeasurable).mul
        (hF_cont.norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)),
          Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
            (mul_nonneg (Even.pow_nonneg (even_two_mul p) _) (sq_nonneg _)))]
        have h2p_eq : |ξ - ξₘ| ^ (2 * p) = (ξ - ξₘ) ^ (2 * p) := by
          calc |ξ - ξₘ| ^ (2 * p) = (|ξ - ξₘ| ^ 2) ^ p := pow_mul |ξ - ξₘ| 2 p
            _ = ((ξ - ξₘ) ^ 2) ^ p := by rw [sq_abs]
            _ = (ξ - ξₘ) ^ (2 * p) := (pow_mul (ξ - ξₘ) 2 p).symm
        have hle : |ξ - ξₘ| ^ p ≤ 1 + (ξ - ξₘ) ^ (2 * p) := by
          rw [← h2p_eq]
          rcases le_total |ξ - ξₘ| 1 with hξ1 | hξ1
          · exact (pow_le_one₀ (abs_nonneg _) hξ1).trans
              (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
          · exact (pow_le_pow_right₀ hξ1 (by omega : p ≤ 2 * p)).trans
              (le_add_of_nonneg_left zero_le_one)
        nlinarith [sq_nonneg ‖𝓕 (f : ℝ → ℂ) ξ‖])
  exact fourier_hw_uncertainty hp tₘ ξₘ (schwartz_contDiff_aux f 1)
    (fun k _ ↦ schwartz_integrable_iteratedDeriv_aux f k)
    (fun k _ ↦ schwartz_memLp_iteratedDeriv_aux f k) hmom_t hmom_xi

end

end MeasureTheory
