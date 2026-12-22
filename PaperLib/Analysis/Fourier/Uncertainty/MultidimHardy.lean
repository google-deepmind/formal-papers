module

public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.Analysis.Fourier.Uncertainty.Hardy
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Multidimensional Hardy Uncertainty Principle

On a finite-dimensional real inner product space $E$ equipped with Borel Lebesgue measure and the
normalized Fourier transform $(\mathcal{F} f)(\xi) = \int_E e^{-2\pi i \langle x, \xi\rangle}
f(x)\,\mathrm{d}x$, this module proves the multidimensional Hardy uncertainty principle in both
its critical Gaussian rigidity regime ($a b = \pi^2$) and its supercritical uniqueness regime
($a b > \pi^2$, $\dim_{\mathbb{R}} E \ge 1$).

Specifically:
1. **Automatic regularity and upgrade from `a.e.` to pointwise frequency decay**: if $f : E \to
   \mathbb{C}$ is a.e. strongly measurable and satisfies $\|f(x)\| \le C e^{-a \|x\|^2}$ a.e. with
   $a > 0$, then $C \ge 0$, $f \in L^1(E) \cap L^2(E)$, and $\mathcal{F} f$ is continuous; hence any
   a.e. Gaussian bound $\|\mathcal{F} f(\xi)\| \le C' e^{-b \|\xi\|^2}$ upgrades automatically to
   every $\xi \in E$.
2. **Critical regime ($a b = \pi^2$)**: by isometric coordinate transfer to $\mathbb{R}^m$ and
   dimension induction slicing $\mathbb{R}^{m+1} \simeq \mathbb{R} \times \mathbb{R}^m$ against the
   one-dimensional critical Hardy theorem (`MeasureTheory.hardy_uncertainty_eq`), $f$ equals
   $x \mapsto c e^{-a \|x\|^2}$ almost everywhere for some $c \in \mathbb{C}$.
3. **Supercritical regime ($a b > \pi^2$, `[Nontrivial E]`)**: reducing to $b_0 = \pi^2 / a < b$
   and sending frequency norm to $+\infty$ along a nonzero direction forces $f = 0$ almost
   everywhere, whereas on zero-dimensional spaces $f = 1$ is a nonzero counterexample.

## Main declarations

* `MeasureTheory.nonneg_of_ae_norm_le_gaussian`,
  `MeasureTheory.integrable_of_ae_norm_le_gaussian`,
  `MeasureTheory.memLp_two_of_ae_norm_le_gaussian`,
  `MeasureTheory.continuous_fourier_of_ae_norm_le_gaussian`,
  `MeasureTheory.norm_fourier_le_gaussian_of_ae`: automatic nonnegativity of $C$, $L^1$ and $L^2$
  membership, continuity of $\mathcal{F} f$, and upgrade from a.e. to pointwise Gaussian bounds on
  $\mathcal{F} f$.
* `MeasureTheory.hardy_uncertainty_eq_euclidean`,
  `MeasureTheory.hardy_uncertainty_eq_innerProductSpace`,
  `MeasureTheory.hardy_uncertainty_eq_of_forall_fourier_le`: critical multidimensional Hardy
  uncertainty ($a b = \pi^2$) on `EuclideanSpace ℝ (Fin m)` and general finite-dimensional real
  inner product spaces.
* `MeasureTheory.hardy_uncertainty_gt_innerProductSpace`,
  `MeasureTheory.hardy_uncertainty_gt_euclidean`,
  `MeasureTheory.hardy_uncertainty_gt_of_forall_fourier_le`: supercritical multidimensional Hardy
  uncertainty ($a b > \pi^2$) on nontrivial finite-dimensional real inner product spaces and
  `EuclideanSpace ℝ (Fin m)` for `[NeZero m]`.
* `MeasureTheory.exists_nonzero_hardy_uncertainty_gt_subsingleton`,
  `MeasureTheory.hardy_uncertainty_eq_finTwo_witness`: sharpness of `[Nontrivial E]` on
  `EuclideanSpace ℝ (Fin 0)` and explicit 2D self-dual Gaussian witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace MeasureTheory

section GaussianDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_rexp_neg_mul_sq_norm_of_pos {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (a : ℂ))
    (by simpa using ha) 0 0).norm
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

/-- If `‖f x‖ ≤ C * exp (-a * ‖x‖ ^ 2)` almost everywhere with respect to Lebesgue measure on a
finite-dimensional real inner product space `E`, then `0 ≤ C`. -/
theorem nonneg_of_ae_norm_le_gaussian {f : E → ℂ} {a C : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    0 ≤ C := by
  have huniv_pos : 0 < (volume : Measure E) Set.univ :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  have hne : ({x : E | ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (volume : Measure E) ({x : E | ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)})ᶜ = 0 :=
      ae_iff.mp hf
    rw [hemp, Set.compl_empty] at h0
    exact huniv_pos.ne' h0
  obtain ⟨x, hx⟩ := hne
  have hnn : 0 ≤ C * Real.exp (-a * ‖x‖ ^ 2) := (norm_nonneg (f x)).trans hx
  exact nonneg_of_mul_nonneg_left hnn (Real.exp_pos _)

/-- Any a.e. strongly measurable function dominated almost everywhere by a decaying Gaussian
`C * exp (-a * ‖x‖ ^ 2)` (`0 < a`) is Lebesgue integrable. -/
theorem integrable_of_ae_norm_le_gaussian {f : E → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {a C : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    Integrable f volume :=
  ((integrable_rexp_neg_mul_sq_norm_of_pos (E := E) ha).const_mul C).mono' hf_meas hf

/-- Any a.e. strongly measurable function dominated almost everywhere by a decaying Gaussian
`C * exp (-a * ‖x‖ ^ 2)` (`0 < a`) belongs to `L²(E)`. -/
theorem memLp_two_of_ae_norm_le_gaussian {f : E → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {a C : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    MemLp f 2 volume := by
  have hC : 0 ≤ C := nonneg_of_ae_norm_le_gaussian hf
  refine (memLp_two_iff_integrable_sq_norm hf_meas).mpr ?_
  refine ((integrable_rexp_neg_mul_sq_norm_of_pos (E := E) (by positivity : 0 < 2 * a)).const_mul
    (C ^ 2)).mono' (hf_meas.norm.pow 2) (hf.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖f x‖ ^ 2 ≤ (C * Real.exp (-a * ‖x‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = C ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        ring

/-- If `f : E → ℂ` is a.e. strongly measurable and dominated almost everywhere by a decaying
Gaussian `C * exp (-a * ‖x‖ ^ 2)` (`0 < a`), then its Fourier transform `𝓕 f` is continuous. -/
theorem continuous_fourier_of_ae_norm_le_gaussian {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a C : ℝ} (ha : 0 < a)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    Continuous (𝓕 f) :=
  (integrable_of_ae_norm_le_gaussian hf_meas ha hf).continuous_fourier

/-- Because `𝓕 f` is continuous when `f` has spatial Gaussian decay (`0 < a`), any
almost-everywhere Gaussian upper bound on `‖𝓕 f ξ‖` upgrades automatically to a pointwise bound
for every `ξ : E`. -/
theorem norm_fourier_le_gaussian_of_ae {f : E → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {a b C C' : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ ≤ C' * Real.exp (-b * ‖ξ‖ ^ 2)) (ξ : E) :
    ‖𝓕 f ξ‖ ≤ C' * Real.exp (-b * ‖ξ‖ ^ 2) := by
  by_contra hlt
  push Not at hlt
  let U : Set E := {η : E | C' * Real.exp (-b * ‖η‖ ^ 2) < ‖𝓕 f η‖}
  have hU_open : IsOpen U :=
    isOpen_lt (by fun_prop) (continuous_fourier_of_ae_norm_le_gaussian hf_meas ha hf).norm
  have hU_pos : 0 < (volume : Measure E) U := hU_open.measure_pos volume ⟨ξ, hlt⟩
  have hU_zero : (volume : Measure E) U = 0 := by
    have hae := ae_iff.mp hFf
    refine measure_mono_null (fun η hη ↦ ?_) hae
    exact not_le.mpr hη
  exact hU_pos.ne' hU_zero

private lemma exists_stronglyMeasurable_ae_eq_forall_norm_le {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a C : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    ∃ f' : E → ℂ, StronglyMeasurable f' ∧ f' =ᵐ[volume] f ∧
      ∀ x : E, ‖f' x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
  have hC : 0 ≤ C := nonneg_of_ae_norm_le_gaussian hf
  let g : E → ℂ := hf_meas.mk f
  let S : Set E := {x : E | ‖g x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)}
  have hS_meas : MeasurableSet S :=
    measurableSet_le hf_meas.stronglyMeasurable_mk.norm.measurable
      (by fun_prop : Continuous fun x : E ↦ C * Real.exp (-a * ‖x‖ ^ 2)).measurable
  let f' : E → ℂ := Set.indicator S g
  refine ⟨f', hf_meas.stronglyMeasurable_mk.indicator hS_meas, ?_, fun x ↦ ?_⟩
  · filter_upwards [hf_meas.ae_eq_mk, hf] with x hx_mk hx_bd
    have hxS : x ∈ S := by
      change ‖hf_meas.mk f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)
      rwa [← hx_mk]
    simp [f', Set.indicator_of_mem hxS, g, hx_mk]
  · by_cases hxS : x ∈ S
    · dsimp only [f']
      rw [Set.indicator_of_mem hxS]
      exact hxS
    · simp only [f', Set.indicator_of_notMem hxS, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le

private lemma fourier_const_mul_cexp_neg_mul_sq_norm (c : ℂ) {a b : ℝ} (ha : 0 < a)
    (hab : a * b = Real.pi ^ 2) (ξ : E) :
    𝓕 (fun x : E ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
      c * (((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  have hsmul : (fun x : E ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      c • fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := rfl
  rw [hsmul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussian_innerProductSpace (V := E) (b := (a : ℂ)) (by simpa using ha) ξ, ← mul_assoc]
  congr 1
  · congr 1
    have hdiv : (Real.pi : ℂ) / (a : ℂ) = ((Real.pi / a : ℝ) : ℂ) := by push_cast; rfl
    have hexp : (Module.finrank ℝ E : ℂ) / 2 = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, hexp, ← Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
  · congr 1
    have hb_eq : Real.pi ^ 2 / a = b := by
      rw [← hab, mul_div_cancel_left₀ b ha.ne']
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    calc -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ)
        = -(((Real.pi ^ 2 / a : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by push_cast; field_simp [ha_ne]
      _ = -(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 := by rw [hb_eq, neg_mul]

private lemma ae_eq_of_integrable_of_fourier_eq {f g : E → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hF : ∀ ξ : E, 𝓕 f ξ = 𝓕 g ξ) :
    f =ᵐ[volume] g := by
  let d : E → ℂ := f - g
  have hd : Integrable d volume := hf.sub hg
  have hFd (ξ : E) : 𝓕 d ξ = 0 := by
    rw [show d = f - g from rfl, hf.fourier_sub hg, Pi.sub_apply, hF ξ, sub_self]
  let u : Lp ℂ 1 (volume : Measure E) := hd.toL1 d
  have hFu : 𝓕 (u : 𝓢'(E, ℂ)) = ((0 : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hd hd.coeFn_toL1 φ,
      Lp.toTemperedDistribution_zero, zero_apply]
    simp [hFd]
  have hu := Lp.ae_eq_fourierInv_of_fourier_eq hFu
  have hinv0 (x : E) : 𝓕⁻ (⇑(0 : Lp ℂ 1 (volume : Measure E))) x = 0 := by
    rw [Real.fourierInv_congr_ae (Lp.coeFn_zero ℂ 1 (volume : Measure E)) x, Real.fourierInv_eq]
    simp
  filter_upwards [hd.coeFn_toL1, hu] with x hx₁ hx₂
  have hdx : d x = 0 := by rw [← hx₁, hx₂, hinv0 x]
  exact sub_eq_zero.mp hdx

end GaussianDecay

section SlicingInduction

private lemma ofReal_sq_eq_norm_sq (t : ℝ) : (t : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by
  norm_cast
  exact (sq_abs t).symm

private lemma norm_sq_consEquivL (m : ℕ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin m)) :
    ‖EuclideanSpace.consEquivL ℝ m (t, x')‖ ^ 2 = t ^ 2 + ‖x'‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    EuclideanSpace.consEquivL_apply_zero]
  simp only [EuclideanSpace.consEquivL_apply_succ]

private lemma inner_consEquivL (m : ℕ) (t τ : ℝ) (x' ξ' : EuclideanSpace ℝ (Fin m)) :
    ⟪EuclideanSpace.consEquivL ℝ m (t, x'), EuclideanSpace.consEquivL ℝ m (τ, ξ')⟫_ℝ =
      t * τ + ⟪x', ξ'⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ]
  ring_nf

private lemma integral_consEquivL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (m : ℕ)
    (F : EuclideanSpace ℝ (Fin (m + 1)) → G) :
    ∫ x, F x = ∫ p : ℝ × EuclideanSpace ℝ (Fin m), F (EuclideanSpace.consEquivL ℝ m p)
      ∂(volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  ((EuclideanSpace.measurePreserving_consEquivL m).integral_comp
    (EuclideanSpace.consEquivL ℝ m).toHomeomorph.measurableEmbedding F).symm

private lemma integrable_consEquivL_iff {G : Type*} [NormedAddCommGroup G] (m : ℕ)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → G} :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ F (EuclideanSpace.consEquivL ℝ m p))
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) ↔
      Integrable F volume :=
  (EuclideanSpace.measurePreserving_consEquivL m).integrable_comp_emb
    (EuclideanSpace.consEquivL ℝ m).toHomeomorph.measurableEmbedding

private def sliceFourier {m : ℕ} (f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  𝓕 (fun x' : EuclideanSpace ℝ (Fin m) ↦ f' (EuclideanSpace.consEquivL ℝ m (t, x'))) ξ'

private lemma sliceFourier_apply {m : ℕ} (f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    sliceFourier f' ξ' t =
      𝓕 (fun x' : EuclideanSpace ℝ (Fin m) ↦ f' (EuclideanSpace.consEquivL ℝ m (t, x'))) ξ' :=
  rfl

private lemma aestronglyMeasurable_sliceFourier {m : ℕ} {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hf'_sm : StronglyMeasurable f') (ξ' : EuclideanSpace ℝ (Fin m)) :
    AEStronglyMeasurable (sliceFourier f' ξ') volume := by
  have hchar : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((-2 * Real.pi * ⟪p.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_const.mul (Continuous.inner continuous_snd continuous_const)))).mul
      continuous_const)
  have hprod_sm : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((-2 * Real.pi * ⟪p.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        f' (EuclideanSpace.consEquivL ℝ m p)) :=
    hchar.stronglyMeasurable.mul
      (hf'_sm.comp_measurable (EuclideanSpace.consEquivL ℝ m).continuous.measurable)
  have h_eq : sliceFourier f' ξ' = fun t : ℝ ↦
      ∫ x' : EuclideanSpace ℝ (Fin m),
        Complex.exp (((-2 * Real.pi * ⟪x', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          f' (EuclideanSpace.consEquivL ℝ m (t, x')) := by
    ext t
    simp only [sliceFourier_apply, Real.fourier_eq', smul_eq_mul]
  rw [h_eq]
  exact hprod_sm.integral_prod_right'.aestronglyMeasurable

private lemma norm_sliceFourier_le {m : ℕ} {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    {a C₁ : ℝ} (ha : 0 < a)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f' x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖sliceFourier f' ξ' t‖ ≤
      (C₁ * (Real.pi / a) ^ ((m : ℝ) / 2)) * Real.exp (-a * t ^ 2) := by
  have hdom : Integrable
      (fun x' : EuclideanSpace ℝ (Fin m) ↦
        (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖x'‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_sq_norm_of_pos (E := EuclideanSpace ℝ (Fin m)) ha).const_mul _
  have hpt (x' : EuclideanSpace ℝ (Fin m)) :
      ‖f' (EuclideanSpace.consEquivL ℝ m (t, x'))‖ ≤
        (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖x'‖ ^ 2) := by
    refine (hf' (EuclideanSpace.consEquivL ℝ m (t, x'))).trans_eq ?_
    rw [norm_sq_consEquivL, mul_add, Real.exp_add]
    ring
  calc ‖sliceFourier f' ξ' t‖
      ≤ ∫ x' : EuclideanSpace ℝ (Fin m), ‖f' (EuclideanSpace.consEquivL ℝ m (t, x'))‖ :=
        Real.norm_fourier_le_integral_norm _ ξ'
    _ ≤ ∫ x' : EuclideanSpace ℝ (Fin m),
          (C₁ * Real.exp (-a * t ^ 2)) * Real.exp (-a * ‖x'‖ ^ 2) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom (.of_forall hpt)
    _ = (C₁ * (Real.pi / a) ^ ((m : ℝ) / 2)) * Real.exp (-a * t ^ 2) := by
        rw [integral_const_mul,
          GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin m)) ha,
          finrank_euclideanSpace, Fintype.card_fin]
        ring

private lemma fourier_sliceFourier {m : ℕ} {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hf'_int : Integrable f' volume) (ξ' : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    𝓕 (sliceFourier f' ξ') τ = 𝓕 f' (EuclideanSpace.consEquivL ℝ m (τ, ξ')) := by
  have hcomp_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ f' (EuclideanSpace.consEquivL ℝ m p))
      (volume.prod volume) :=
    (integrable_consEquivL_iff m).mpr hf'_int
  have hchar_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((-2 * Real.pi * ⟪EuclideanSpace.consEquivL ℝ m p,
        EuclideanSpace.consEquivL ℝ m (τ, ξ')⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_const.mul (Continuous.inner (EuclideanSpace.consEquivL ℝ m).continuous
        continuous_const)))).mul continuous_const)
  have hmod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((-2 * Real.pi * ⟪EuclideanSpace.consEquivL ℝ m p,
        EuclideanSpace.consEquivL ℝ m (τ, ξ')⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        f' (EuclideanSpace.consEquivL ℝ m p))
      (volume.prod volume) :=
    hcomp_int.bdd_mul (c := 1) hchar_cont.aestronglyMeasurable
      (.of_forall fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_eq']
  simp_rw [smul_eq_mul]
  rw [integral_consEquivL m, integral_prod _ hmod_int]
  congr 1 with t
  rw [sliceFourier_apply, Real.fourier_eq', ← integral_const_mul]
  congr 1 with x'
  rw [smul_eq_mul, inner_consEquivL, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma sliceFourier_ae_eq_gaussian {m : ℕ} {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hf'_sm : StronglyMeasurable f') {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = Real.pi ^ 2)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f' x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf' : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ‖𝓕 f' ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2))
    (ξ' : EuclideanSpace ℝ (Fin m)) :
    sliceFourier f' ξ' =ᵐ[volume] fun t : ℝ ↦
      ((Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))) *
        Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) := by
  have hC₁ : 0 ≤ C₁ := nonneg_of_ae_norm_le_gaussian (.of_forall hf')
  have hf'_int : Integrable f' volume :=
    integrable_of_ae_norm_le_gaussian hf'_sm.aestronglyMeasurable ha (.of_forall hf')
  let β : ℝ := b / (4 * Real.pi ^ 2)
  have hβ : 0 < β := div_pos hb (by positivity)
  have haβ : a * β = 1 / 4 := by
    dsimp only [β]
    rw [← mul_div_assoc, hab]
    field_simp [Real.pi_ne_zero]
  let K : ℝ := max (C₁ * (Real.pi / a) ^ ((m : ℝ) / 2)) (C₂ * Real.exp (-b * ‖ξ'‖ ^ 2))
  have hK : 0 ≤ K := le_trans (mul_nonneg hC₁ (Real.rpow_nonneg (div_pos Real.pi_pos ha).le _))
    (le_max_left _ _)
  have hg_bd (t : ℝ) : ‖sliceFourier f' ξ' t‖ ≤ K * Real.exp (-a * t ^ 2) :=
    (norm_sliceFourier_le ha hf' ξ' t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hFg_bd (u : ℝ) :
      ‖fourierTransformC (sliceFourier f' ξ') u‖ ≤ K * Real.exp (-β * u ^ 2) := by
    rw [fourierTransformC_ofReal, fourier_sliceFourier hf'_int ξ' (-u / (2 * Real.pi))]
    calc ‖𝓕 f' (EuclideanSpace.consEquivL ℝ m (-u / (2 * Real.pi), ξ'))‖
        ≤ C₂ * Real.exp (-b * ‖EuclideanSpace.consEquivL ℝ m (-u / (2 * Real.pi), ξ')‖ ^ 2) :=
          hFf' _
      _ = (C₂ * Real.exp (-b * ‖ξ'‖ ^ 2)) * Real.exp (-β * u ^ 2) := by
          rw [norm_sq_consEquivL, mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [β]
          field_simp [Real.pi_ne_zero]
          ring
      _ ≤ K * Real.exp (-β * u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  obtain ⟨A₀, hA₀⟩ := hardy_uncertainty_eq (aestronglyMeasurable_sliceFourier hf'_sm ξ')
    ha hβ hK haβ hg_bd hFg_bd
  have hzero : 𝓕 (sliceFourier f' ξ') 0 = A₀ * (Real.sqrt (Real.pi / a) : ℂ) := by
    have hA₀' : sliceFourier f' ξ' =ᵐ[volume]
        fun t : ℝ ↦ A₀ * Complex.exp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2) :=
      hA₀.trans (.of_forall fun t ↦ by dsimp only; rw [ofReal_sq_eq_norm_sq])
    rw [Real.fourier_congr_ae hA₀' 0,
      fourier_const_mul_cexp_neg_mul_sq_norm (E := ℝ) A₀ ha hab 0,
      Module.finrank_self ℝ, Nat.cast_one, ← Real.sqrt_eq_rpow]
    simp
  have hA₀_eq : A₀ =
      (Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ')) := by
    have hprod : Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / a) = 1 := by
      rw [← Real.sqrt_mul (div_pos ha Real.pi_pos).le,
        div_mul_div_cancel₀ Real.pi_ne_zero, div_self ha.ne', Real.sqrt_one]
    have hmul : (Real.sqrt (a / Real.pi) : ℂ) * 𝓕 (sliceFourier f' ξ') 0 = A₀ := by
      rw [hzero, mul_left_comm, ← Complex.ofReal_mul, hprod, Complex.ofReal_one, mul_one]
    rw [← hmul, fourier_sliceFourier hf'_int ξ' 0]
  exact hA₀.trans (.of_forall fun t ↦ by dsimp only; rw [hA₀_eq])

private def projGaussian {m : ℕ} (a : ℝ) (f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (x' : EuclideanSpace ℝ (Fin m)) : ℂ :=
  (Real.sqrt (a / Real.pi) : ℂ) *
    ∫ t : ℝ, f' (EuclideanSpace.consEquivL ℝ m (t, x')) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)

private lemma projGaussian_apply {m : ℕ} (a : ℝ) (f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (x' : EuclideanSpace ℝ (Fin m)) :
    projGaussian a f' x' =
      (Real.sqrt (a / Real.pi) : ℂ) *
        ∫ t : ℝ, f' (EuclideanSpace.consEquivL ℝ m (t, x')) *
          Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) :=
  rfl

private lemma aestronglyMeasurable_projGaussian {m : ℕ} (a : ℝ)
    {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ} (hf'_sm : StronglyMeasurable f') :
    AEStronglyMeasurable (projGaussian a f') volume := by
  have hsm_swapped : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      f' (EuclideanSpace.consEquivL ℝ m (q.2, q.1)) * Complex.exp (-(a : ℂ) * (q.2 : ℂ) ^ 2)) :=
    (hf'_sm.comp_measurable ((EuclideanSpace.consEquivL ℝ m).continuous.measurable.comp
      (measurable_snd.prodMk measurable_fst))).mul
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
        Complex.exp (-(a : ℂ) * (q.2 : ℂ) ^ 2)).stronglyMeasurable
  have h_eq : projGaussian a f' = fun x' : EuclideanSpace ℝ (Fin m) ↦
      (Real.sqrt (a / Real.pi) : ℂ) *
        ∫ t : ℝ, f' (EuclideanSpace.consEquivL ℝ m (t, x')) *
          Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) := rfl
  rw [h_eq]
  exact (hsm_swapped.integral_prod_right'.const_mul _).aestronglyMeasurable

private lemma norm_projGaussian_le {m : ℕ} {a C₁ : ℝ} (ha : 0 < a)
    {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hf' : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f' x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (x' : EuclideanSpace ℝ (Fin m)) :
    ‖projGaussian a f' x'‖ ≤
      (Real.sqrt (a / Real.pi) * C₁ * Real.sqrt (Real.pi / (2 * a))) *
        Real.exp (-a * ‖x'‖ ^ 2) := by
  have hdom : Integrable (fun t : ℝ ↦
      (C₁ * Real.exp (-a * ‖x'‖ ^ 2)) * Real.exp (-(2 * a) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).const_mul _
  have hpt (t : ℝ) : ‖f' (EuclideanSpace.consEquivL ℝ m (t, x')) *
      Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)‖ ≤
      (C₁ * Real.exp (-a * ‖x'‖ ^ 2)) * Real.exp (-(2 * a) * t ^ 2) := by
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * (t : ℂ) ^ 2).re = -a * t ^ 2 by simp [sq]]
    calc ‖f' (EuclideanSpace.consEquivL ℝ m (t, x'))‖ * Real.exp (-a * t ^ 2)
        ≤ (C₁ * Real.exp (-a * ‖EuclideanSpace.consEquivL ℝ m (t, x')‖ ^ 2)) *
            Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right (hf' _) (Real.exp_pos _).le
      _ = (C₁ * Real.exp (-a * ‖x'‖ ^ 2)) * Real.exp (-(2 * a) * t ^ 2) := by
          rw [norm_sq_consEquivL, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  dsimp only [projGaussian]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (a / Real.pi) *
        ‖∫ t : ℝ, f' (EuclideanSpace.consEquivL ℝ m (t, x')) *
          Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)‖
      ≤ Real.sqrt (a / Real.pi) *
          ∫ t : ℝ, ‖f' (EuclideanSpace.consEquivL ℝ m (t, x')) *
            Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (a / Real.pi) *
          ∫ t : ℝ, (C₁ * Real.exp (-a * ‖x'‖ ^ 2)) * Real.exp (-(2 * a) * t ^ 2) :=
        mul_le_mul_of_nonneg_left
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom (.of_forall hpt))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (a / Real.pi) * C₁ * Real.sqrt (Real.pi / (2 * a))) *
          Real.exp (-a * ‖x'‖ ^ 2) := by
        rw [integral_const_mul, integral_gaussian (2 * a)]
        ring

private lemma fourier_projGaussian {m : ℕ} {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hf'_sm : StronglyMeasurable f') {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = Real.pi ^ 2)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f' x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf' : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), ‖𝓕 f' ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2))
    (ξ' : EuclideanSpace ℝ (Fin m)) :
    𝓕 (projGaussian a f') ξ' =
      (((Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (2 * a))) : ℝ) : ℂ) *
        ((Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))) := by
  have hf'_int : Integrable f' volume :=
    integrable_of_ae_norm_le_gaussian hf'_sm.aestronglyMeasurable ha (.of_forall hf')
  have hcomp_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ f' (EuclideanSpace.consEquivL ℝ m p))
      (volume.prod volume) :=
    (integrable_consEquivL_iff m).mpr hf'_int
  have hker_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (((-2 * Real.pi * ⟪p.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(a : ℂ) * (p.1 : ℂ) ^ 2)) :=
    (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_const.mul (Continuous.inner continuous_snd continuous_const)))).mul
      continuous_const)).mul (by fun_prop)
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      (Complex.exp (((-2 * Real.pi * ⟪p.2, ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(a : ℂ) * (p.1 : ℂ) ^ 2)) *
        f' (EuclideanSpace.consEquivL ℝ m p)) (volume.prod volume) := by
    refine hcomp_int.bdd_mul (c := 1) hker_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
      show (-(a : ℂ) * (p.1 : ℂ) ^ 2).re = -a * p.1 ^ 2 by simp [sq], Real.exp_le_one_iff]
    nlinarith [sq_nonneg p.1]
  have hfub : 𝓕 (projGaussian a f') ξ' =
      (Real.sqrt (a / Real.pi) : ℂ) *
        ∫ t : ℝ, sliceFourier f' ξ' t * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) := by
    rw [Real.fourier_eq']
    simp_rw [smul_eq_mul]
    have hpull1 : (∫ x' : EuclideanSpace ℝ (Fin m),
          Complex.exp (((-2 * Real.pi * ⟪x', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            projGaussian a f' x') =
        (Real.sqrt (a / Real.pi) : ℂ) * ∫ x' : EuclideanSpace ℝ (Fin m),
          ∫ t : ℝ, (Complex.exp (((-2 * Real.pi * ⟪x', ξ'⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) *
            f' (EuclideanSpace.consEquivL ℝ m (t, x')) := by
      rw [← integral_const_mul]
      congr 1 with x'
      rw [projGaussian_apply, mul_left_comm _ (Real.sqrt (a / Real.pi) : ℂ), ← integral_const_mul]
      congr 1
      congr 1 with t
      ring
    rw [hpull1, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    congr 1
    congr 1 with t
    rw [sliceFourier_apply, Real.fourier_eq', ← integral_mul_const]
    congr 1 with x'
    rw [smul_eq_mul]
    ring
  rw [hfub]
  have hslice := sliceFourier_ae_eq_gaussian hf'_sm ha hb hab hf' hFf' ξ'
  let Aξ : ℂ := (Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))
  have hint_eq : (∫ t : ℝ, sliceFourier f' ξ' t * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2)) =
      Aξ * (Real.sqrt (Real.pi / (2 * a)) : ℂ) := by
    have hae : (fun t : ℝ ↦ sliceFourier f' ξ' t * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2))
        =ᵐ[volume] fun t : ℝ ↦ Aξ * Complex.exp (-((2 * a : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) := by
      filter_upwards [hslice] with t ht
      rw [ht, mul_assoc, ← Complex.exp_add, ← ofReal_sq_eq_norm_sq t]
      congr 2
      push_cast
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm (V := ℝ) (b := ((2 * a : ℝ) : ℂ))
        (by simpa using (by positivity : 0 < 2 * a)),
      Module.finrank_self ℝ, Nat.cast_one]
    congr 1
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos (by positivity)).le, ← Real.sqrt_eq_rpow]
  rw [hint_eq, Complex.ofReal_mul]
  ring

/-- **Multidimensional Hardy uncertainty principle on `EuclideanSpace ℝ (Fin m)` (critical regime
`a * b = π²`)**: if `f : EuclideanSpace ℝ (Fin m) → ℂ` is a.e. strongly measurable and satisfies
`‖f x‖ ≤ C₁ * exp (-a * ‖x‖ ^ 2)` a.e. and `‖𝓕 f ξ‖ ≤ C₂ * exp (-b * ‖ξ‖ ^ 2)` a.e. with
`0 < a`, `0 < b`, and `a * b = π²`, then `f` agrees almost everywhere with a scalar multiple of
`x ↦ exp (-a * ‖x‖ ^ 2)`. -/
theorem hardy_uncertainty_eq_euclidean {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = Real.pi ^ 2)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2)) :
    ∃ c : ℂ, f =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin m) ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  induction m generalizing C₁ C₂ with
  | zero =>
    refine ⟨f 0, .of_forall fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  | succ m ih =>
    have hFf_pt : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2) :=
      norm_fourier_le_gaussian_of_ae hf_meas ha hf hFf
    obtain ⟨f', hf'_sm, hf'_ae, hf'_pt⟩ := exists_stronglyMeasurable_ae_eq_forall_norm_le hf_meas hf
    have hFf'_pt (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
        ‖𝓕 f' ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2) := by
      rw [Real.fourier_congr_ae hf'_ae ξ]
      exact hFf_pt ξ
    let κ : ℝ := Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (2 * a))
    have hκ_pos : 0 < κ := mul_pos (Real.sqrt_pos.mpr (div_pos ha Real.pi_pos))
      (Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity)))
    have hproj_F_bd (ξ' : EuclideanSpace ℝ (Fin m)) :
        ‖𝓕 (projGaussian a f') ξ'‖ ≤
          (κ * (Real.sqrt (a / Real.pi) * C₂)) * Real.exp (-b * ‖ξ'‖ ^ 2) := by
      have h0 : ‖𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))‖ ≤
          C₂ * Real.exp (-b * ‖ξ'‖ ^ 2) := by
        simpa [norm_sq_consEquivL] using hFf'_pt (EuclideanSpace.consEquivL ℝ m (0, ξ'))
      rw [fourier_projGaussian hf'_sm ha hb hab hf'_pt hFf'_pt ξ', norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg (a / Real.pi))) hκ_pos.le
      dsimp only [κ] at hmul ⊢
      linarith
    obtain ⟨c₀, hc₀⟩ := ih (aestronglyMeasurable_projGaussian a hf'_sm)
      (.of_forall (norm_projGaussian_le ha hf'_pt)) (.of_forall hproj_F_bd)
    let c : ℂ := c₀ / (κ : ℂ)
    let f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
      fun x ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)
    have hF_eq (ξ : EuclideanSpace ℝ (Fin (m + 1))) : 𝓕 f' ξ = 𝓕 f₀ ξ := by
      obtain ⟨⟨τ, ξ'⟩, rfl⟩ := (EuclideanSpace.consEquivL ℝ m).surjective ξ
      have hslice : sliceFourier f' ξ' =ᵐ[volume] fun t : ℝ ↦
          ((Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))) *
            Complex.exp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2) :=
        (sliceFourier_ae_eq_gaussian hf'_sm ha hb hab hf'_pt hFf'_pt ξ').trans
          (.of_forall fun t ↦ by dsimp only; rw [ofReal_sq_eq_norm_sq])
      have hproj_F : 𝓕 (projGaussian a f') ξ' =
          c₀ * (((Real.pi / a) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (‖ξ'‖ : ℂ) ^ 2) := by
        rw [Real.fourier_congr_ae hc₀ ξ',
          fourier_const_mul_cexp_neg_mul_sq_norm (E := EuclideanSpace ℝ (Fin m)) c₀ ha hab ξ',
          finrank_euclideanSpace, Fintype.card_fin]
      have hAξ : (Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ')) =
          c * (((Real.pi / a) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (‖ξ'‖ : ℂ) ^ 2) := by
        have hrel := fourier_projGaussian hf'_sm ha hb hab hf'_pt hFf'_pt ξ'
        rw [hproj_F] at hrel
        have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
        dsimp only [c, κ] at hrel hκ_ne ⊢
        calc (Real.sqrt (a / Real.pi) : ℂ) * 𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ'))
            = ((Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (2 * a)) : ℝ) : ℂ)⁻¹ *
                (((Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (2 * a)) : ℝ) : ℂ) *
                  ((Real.sqrt (a / Real.pi) : ℂ) *
                    𝓕 f' (EuclideanSpace.consEquivL ℝ m (0, ξ')))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul]
          _ = (c₀ / ((Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (2 * a)) : ℝ) : ℂ)) *
                (((Real.pi / a) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
                  Complex.exp (-(b : ℂ) * (‖ξ'‖ : ℂ) ^ 2) := by
              rw [← hrel]
              ring
      have hf'_int : Integrable f' volume :=
        integrable_of_ae_norm_le_gaussian hf'_sm.aestronglyMeasurable ha (.of_forall hf'_pt)
      rw [← fourier_sliceFourier hf'_int ξ' τ, Real.fourier_congr_ae hslice τ,
        fourier_const_mul_cexp_neg_mul_sq_norm (E := ℝ) _ ha hab τ, hAξ,
        fourier_const_mul_cexp_neg_mul_sq_norm (E := EuclideanSpace ℝ (Fin (m + 1))) c ha hab _,
        Module.finrank_self ℝ, finrank_euclideanSpace, Fintype.card_fin]
      have hpow : ((Real.pi / a) ^ ((m : ℝ) / 2)) * ((Real.pi / a) ^ ((1 : ℝ) / 2)) =
          (Real.pi / a) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add (div_pos Real.pi_pos ha)]
        congr 1
        push_cast
        ring
      have hnorm_τ : (‖τ‖ : ℂ) ^ 2 = (τ : ℂ) ^ 2 := by
        norm_cast
        exact sq_abs τ
      have hnorm_cons : (‖EuclideanSpace.consEquivL ℝ m (τ, ξ')‖ : ℂ) ^ 2 =
          (τ : ℂ) ^ 2 + (‖ξ'‖ : ℂ) ^ 2 := by
        exact_mod_cast norm_sq_consEquivL m τ ξ'
      rw [hnorm_τ, hnorm_cons,
        show -(b : ℂ) * ((τ : ℂ) ^ 2 + (‖ξ'‖ : ℂ) ^ 2) =
          -(b : ℂ) * (‖ξ'‖ : ℂ) ^ 2 + -(b : ℂ) * (τ : ℂ) ^ 2 by ring,
        Complex.exp_add, Nat.cast_one, ← hpow, Complex.ofReal_mul]
      ring
    have hf'_int : Integrable f' volume :=
      integrable_of_ae_norm_le_gaussian hf'_sm.aestronglyMeasurable ha (.of_forall hf'_pt)
    have hf₀_int : Integrable f₀ volume := by
      refine integrable_of_ae_norm_le_gaussian (C := ‖c‖)
        (by fun_prop : Continuous f₀).aestronglyMeasurable ha (.of_forall fun x ↦ ?_)
      dsimp only [f₀]
      rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by
        simp [sq]]
    refine ⟨c, hf'_ae.symm.trans (ae_eq_of_integrable_of_fourier_eq hf'_int hf₀_int hF_eq)⟩

end SlicingInduction

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Multidimensional Hardy uncertainty principle (critical regime `a * b = π²`)**:
on any finite-dimensional real inner product space `E`, if `f : E → ℂ` is a.e. strongly measurable
and satisfies `‖f x‖ ≤ C₁ * exp (-a * ‖x‖ ^ 2)` a.e. and `‖𝓕 f ξ‖ ≤ C₂ * exp (-b * ‖ξ‖ ^ 2)` a.e.
with `0 < a`, `0 < b`, and `a * b = π²`, then `f` equals a scalar multiple of
`x ↦ exp (-a * ‖x‖ ^ 2)` almost everywhere. -/
theorem hardy_uncertainty_eq_innerProductSpace {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = Real.pi ^ 2)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2)) :
    ∃ c : ℂ, f =ᵐ[volume] fun x : E ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℂ := f ∘ e.symm
  have hg_meas : AEStronglyMeasurable g volume :=
    hf_meas.comp_measurePreserving e.symm.measurePreserving
  have hg_bd : ∀ᵐ y ∂volume, ‖g y‖ ≤ C₁ * Real.exp (-a * ‖y‖ ^ 2) := by
    filter_upwards [e.symm.measurePreserving.quasiMeasurePreserving.ae hf] with y hy
    simpa [g, Function.comp_apply, e.symm.norm_map] using hy
  have hFg_bd : ∀ᵐ η ∂volume, ‖𝓕 g η‖ ≤ C₂ * Real.exp (-b * ‖η‖ ^ 2) := by
    filter_upwards [e.symm.measurePreserving.quasiMeasurePreserving.ae hFf] with η hη
    rw [show 𝓕 g η = 𝓕 f (e.symm η) from Real.fourier_comp_linearIsometry e.symm f η]
    simpa [e.symm.norm_map] using hη
  obtain ⟨c, hc⟩ := hardy_uncertainty_eq_euclidean hg_meas ha hb hab hg_bd hFg_bd
  refine ⟨c, ?_⟩
  filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae_eq_comp hc] with x hx
  simpa [g, Function.comp_apply, e.norm_map] using hx

/-- Convenience specialization of `hardy_uncertainty_eq_innerProductSpace` with a common constant
`C` and a pointwise bound `∀ ξ : E, ‖𝓕 f ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)`. -/
theorem hardy_uncertainty_eq_of_forall_fourier_le {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = Real.pi ^ 2)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ ξ : E, ‖𝓕 f ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    ∃ c : ℂ, f =ᵐ[volume] fun x : E ↦ c * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) :=
  hardy_uncertainty_eq_innerProductSpace hf_meas ha hb hab hf (.of_forall hFf)

/-- **Multidimensional Hardy uncertainty principle (supercritical regime `a * b > π²`)**:
on any nontrivial finite-dimensional real inner product space `E`, if `f : E → ℂ` is a.e. strongly
measurable and satisfies `‖f x‖ ≤ C₁ * exp (-a * ‖x‖ ^ 2)` a.e. and
`‖𝓕 f ξ‖ ≤ C₂ * exp (-b * ‖ξ‖ ^ 2)` a.e. with `0 < a`, `0 < b`, and `π² < a * b`, then `f = 0`
almost everywhere. -/
theorem hardy_uncertainty_gt_innerProductSpace [Nontrivial E] {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : Real.pi ^ 2 < a * b)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2)) :
    f =ᵐ[volume] 0 := by
  have hC₁ : 0 ≤ C₁ := nonneg_of_ae_norm_le_gaussian hf
  have hFf_pt : ∀ ξ : E, ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2) :=
    norm_fourier_le_gaussian_of_ae hf_meas ha hf hFf
  let a₀ : ℝ := Real.pi ^ 2 / b
  have ha₀_pos : 0 < a₀ := div_pos (by positivity) hb
  have ha₀_lt : a₀ < a := (div_lt_iff₀ hb).mpr (by linarith [hab])
  have ha₀b : a₀ * b = Real.pi ^ 2 := div_mul_cancel₀ _ hb.ne'
  have hf₀ : ∀ᵐ x ∂volume, ‖f x‖ ≤ C₁ * Real.exp (-a₀ * ‖x‖ ^ 2) :=
    hf.mono fun x hx ↦ hx.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])) hC₁)
  obtain ⟨c, hc⟩ := hardy_uncertainty_eq_innerProductSpace hf_meas ha₀_pos hb ha₀b hf₀
    (.of_forall hFf_pt)
  have hc_ae : ∀ᵐ (x : E) ∂volume,
      ‖c‖ * Real.exp (-a₀ * ‖x‖ ^ 2) ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2) := by
    filter_upwards [hc, hf] with x hx_eq hx_bd
    have hnorm : ‖f x‖ = ‖c‖ * Real.exp (-a₀ * ‖x‖ ^ 2) := by
      rw [hx_eq, norm_mul, Complex.norm_exp,
        show (-(a₀ : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a₀ * ‖x‖ ^ 2 by simp [sq]]
    exact hnorm ▸ hx_bd
  have hc_pt (x : E) : ‖c‖ * Real.exp (-a₀ * ‖x‖ ^ 2) ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2) := by
    by_contra hlt
    push Not at hlt
    let U : Set E := {y : E | C₁ * Real.exp (-a * ‖y‖ ^ 2) < ‖c‖ * Real.exp (-a₀ * ‖y‖ ^ 2)}
    have hU_open : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
    have hU_pos : 0 < (volume : Measure E) U := hU_open.measure_pos volume ⟨x, hlt⟩
    have hU_zero : (volume : Measure E) U = 0 :=
      measure_mono_null (fun y hy ↦ not_le.mpr hy) (ae_iff.mp hc_ae)
    exact hU_pos.ne' hU_zero
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hbound (r : ℝ) : ‖c‖ ≤ C₁ * Real.exp (-(a - a₀) * r ^ 2) := by
      have hxr := hc_pt (r • e)
      have hnr : ‖r • e‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hnr] at hxr
      calc ‖c‖ = (‖c‖ * Real.exp (-a₀ * r ^ 2)) * Real.exp (a₀ * r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (C₁ * Real.exp (-a * r ^ 2)) * Real.exp (a₀ * r ^ 2) :=
            mul_le_mul_of_nonneg_right hxr (Real.exp_pos _).le
        _ = C₁ * Real.exp (-(a - a₀) * r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have hlim : Tendsto (fun r : ℝ ↦ C₁ * Real.exp (-(a - a₀) * r ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith [ha₀_lt]) (tendsto_pow_atTop two_ne_zero))).const_mul C₁
    linarith [ge_of_tendsto hlim (.of_forall hbound), norm_pos_iff.mpr hc_ne]
  filter_upwards [hc] with x hx
  simp [hx, hc_zero]

/-- **Multidimensional Hardy uncertainty principle on `EuclideanSpace ℝ (Fin m)` (supercritical
regime `a * b > π²`, `[NeZero m]`)**: for `m ≠ 0`, any a.e. strongly measurable function satisfying
`‖f x‖ ≤ C₁ * exp (-a * ‖x‖ ^ 2)` a.e. and `‖𝓕 f ξ‖ ≤ C₂ * exp (-b * ‖ξ‖ ^ 2)` a.e. with `0 < a`,
`0 < b`, and `π² < a * b` vanishes almost everywhere. -/
theorem hardy_uncertainty_gt_euclidean {m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C₁ C₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : Real.pi ^ 2 < a * b)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C₁ * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ ≤ C₂ * Real.exp (-b * ‖ξ‖ ^ 2)) :
    f =ᵐ[volume] 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    refine ⟨0, EuclideanSpace.single (0 : Fin m) 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v 0) h
    simp at h0
  exact hardy_uncertainty_gt_innerProductSpace hf_meas ha hb hab hf hFf

/-- Convenience specialization of `hardy_uncertainty_gt_innerProductSpace` with a common constant
`C` and a pointwise bound `∀ ξ : E, ‖𝓕 f ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)`. -/
theorem hardy_uncertainty_gt_of_forall_fourier_le [Nontrivial E] {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : Real.pi ^ 2 < a * b)
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFf : ∀ ξ : E, ‖𝓕 f ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    f =ᵐ[volume] 0 :=
  hardy_uncertainty_gt_innerProductSpace hf_meas ha hb hab hf (.of_forall hFf)

end MainTheorems

section Witnesses

/-- Sharpness of `[Nontrivial E]` in `hardy_uncertainty_gt_innerProductSpace`: on the
zero-dimensional space `EuclideanSpace ℝ (Fin 0)`, the constant function `f = 1` satisfies both
Gaussian bounds at `a = 4`, `b = 4` (`π² < 4 * 4 = 16`) yet is not almost everywhere zero. -/
theorem exists_nonzero_hardy_uncertainty_gt_subsingleton :
    ∃ f : EuclideanSpace ℝ (Fin 0) → ℂ,
      AEStronglyMeasurable f volume ∧
        Real.pi ^ 2 < (4 : ℝ) * 4 ∧
        (∀ x : EuclideanSpace ℝ (Fin 0), ‖f x‖ ≤ 1 * Real.exp (-4 * ‖x‖ ^ 2)) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin 0), ‖𝓕 f ξ‖ ≤ 1 * Real.exp (-4 * ‖ξ‖ ^ 2)) ∧
        ¬ (f =ᵐ[volume] 0) := by
  let f : EuclideanSpace ℝ (Fin 0) → ℂ := fun _ ↦ 1
  have hf_gauss : f = fun x : EuclideanSpace ℝ (Fin 0) ↦
      Complex.exp (-(4 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [Subsingleton.elim x 0]
    simp [f]
  have hFf_one (ξ : EuclideanSpace ℝ (Fin 0)) : 𝓕 f ξ = 1 := by
    rw [hf_gauss, fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 0)) (b := 4)
      (by norm_num) ξ, finrank_euclideanSpace, Fintype.card_fin, Subsingleton.elim ξ 0]
    simp
  refine ⟨f, aestronglyMeasurable_const, ?_, fun x ↦ ?_, fun ξ ↦ ?_, fun h0 ↦ ?_⟩
  · have hpi4 : Real.pi < 4 := Real.pi_le_four.lt_of_ne fun h ↦
      Real.cos_two_neg.ne (by rw [← show Real.pi / 2 = 2 by linarith, Real.cos_pi_div_two])
    nlinarith [Real.pi_pos, hpi4]
  · rw [Subsingleton.elim x 0]
    simp [f]
  · rw [hFf_one ξ, Subsingleton.elim ξ 0]
    simp
  · have h10 := Real.fourier_congr_ae h0 0
    rw [hFf_one 0, Real.fourier_eq] at h10
    simp at h10

/-- Explicit nonzero two-dimensional Gaussian witness on `EuclideanSpace ℝ (Fin 2)` at the
critical exponents `a = π`, `b = π` (`a * b = π²`). -/
theorem hardy_uncertainty_eq_finTwo_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)
    AEStronglyMeasurable f volume ∧
      Real.pi * Real.pi = Real.pi ^ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ 1 * Real.exp (-Real.pi * ‖x‖ ^ 2)) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 f ξ = f ξ) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 f ξ‖ ≤ 1 * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) ∧
      ¬ (f =ᵐ[volume] 0) := by
  intro f
  have hf_cont : Continuous f := by fun_prop
  have hFf_eq (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 f ξ = f ξ := by
    have h := fourier_const_mul_cexp_neg_mul_sq_norm (E := EuclideanSpace ℝ (Fin 2)) 1 Real.pi_pos
      (sq Real.pi).symm ξ
    have h1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) = f := by
      ext x; simp [f]
    rw [h1, finrank_euclideanSpace, Fintype.card_fin, div_self Real.pi_ne_zero] at h
    simpa [f] using h
  refine ⟨hf_cont.aestronglyMeasurable, (sq Real.pi).symm, fun x ↦ ?_, hFf_eq, fun ξ ↦ ?_,
    fun h0 ↦ ?_⟩
  · dsimp only [f]
    rw [one_mul, Complex.norm_exp, show (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2).re =
      -Real.pi * ‖x‖ ^ 2 by simp [sq]]
  · rw [hFf_eq ξ]
    dsimp only [f]
    rw [one_mul, Complex.norm_exp, show (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2).re =
      -Real.pi * ‖ξ‖ ^ 2 by simp [sq]]
  · have h10 := Real.fourier_congr_ae h0 0
    rw [hFf_eq 0, Real.fourier_eq] at h10
    simp [f] at h10

end Witnesses

end MeasureTheory
