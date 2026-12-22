module

public import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Cosine (Neumann) and Sine (Dirichlet) Modes on Bounded Intervals

Spectral mode bases, Sobolev lifts, Parseval identities, and finite-dimensional Galerkin
projection infrastructure on an arbitrary bounded open interval `(a, b) ⊂ ℝ` (`a < b`).

## Main declarations

* Cosine: `intervalCosineMode`, `intervalCosineEigenvalue`, `intervalCosineHilbertBasis`,
  `intervalCosineW1p`, `intervalCosineWkpTwo`, `inner_gradient_intervalCosineW1p`,
  `intervalCosineW1pHilbertBasis`, `exists_tendsto_contDiff_w1p_of_interval`,
  `hasSum_intervalCosineEigenvalue_mul_repr_sq`,
  `hasSum_intervalCosineEigenvalue_sq_mul_repr_sq`.
* Sine & Galerkin: `intervalSineMode`, `intervalSineEigenvalue`, `intervalSineHilbertBasis`,
  `intervalSineW1p0`, `intervalSineWkpTwo`, `inner_gradient_intervalSineW1p0`,
  `intervalSineW1p0HilbertBasis`, `intervalSineGalerkinFun`, `intervalSineGalerkinW1p0`,
  `intervalSineGalerkinWkpTwo`, `intervalSineProjCoeff`, `sum_intervalSineProjCoeff_sq_le`,
  `sum_intervalSineEigenvalue_mul_projCoeff_sq_le`, `tendsto_intervalSineGalerkinW1p0_projCoeff`,
  `hasSum_intervalSineEigenvalue_mul_repr_sq`, `tendsto_intervalSineGalerkinWkpTwo_projCoeff`.
* Witnesses: `intervalCosineEigenvalue_zero_pi_one`, `intervalSineEigenvalue_zero_pi_zero`,
  `intervalCosineW1p_zero_pi_zero_notMem_w1p0Submodule`,
  `derivIntervalRepresentativeL_intervalSineWkpTwo_zero_pi_zero_ne_zero`.

## References

* Piotr Michał Bies, Tomasz Cieślak, *Global-in-time regular unique solutions with positive
  temperature to the 1d thermoelasticity*, arXiv:2303.12522 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Shared interval calculus, Sobolev, and Parseval helpers -/

section Helpers

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo a b
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
private lemma inner_lp_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) : ⟪f, g⟫_ℝ = ∫ x in a..b, f x * g x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo hab]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
private lemma setIntegral_sq_eq_norm_sq {a b : ℝ} (hab : a ≤ b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) {f : ℝ → ℝ}
    (hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) : ∫ x in a..b, f x ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lp_eq_intervalIntegral hab,
    intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
  exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [← hx, sq])
private lemma deriv_affine_cos (c α a x : ℝ) :
    deriv (fun t : ℝ ↦ c * Real.cos (α * (t - a))) x = -(c * α * Real.sin (α * (x - a))) := by
  have harg : HasDerivAt (fun t : ℝ ↦ α * (t - a)) α x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul α
  have hd : HasDerivAt (fun t : ℝ ↦ c * Real.cos (α * (t - a)))
      (c * (-Real.sin (α * (x - a)) * α)) x := ((Real.hasDerivAt_cos _).comp x harg).const_mul c
  rw [hd.deriv]; ring
private lemma deriv_affine_sin (c α a x : ℝ) :
    deriv (fun t : ℝ ↦ c * Real.sin (α * (t - a))) x = c * α * Real.cos (α * (x - a)) := by
  have harg : HasDerivAt (fun t : ℝ ↦ α * (t - a)) α x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul α
  have hd : HasDerivAt (fun t : ℝ ↦ c * Real.sin (α * (t - a)))
      (c * (Real.cos (α * (x - a)) * α)) x := ((Real.hasDerivAt_sin _).comp x harg).const_mul c
  rw [hd.deriv]; ring
private lemma intervalRepresentativeL_eq_on_Icc {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {f : ℝ → ℝ} (hf : Continuous f)
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) (t : Icc a b) :
    W1p.intervalRepresentativeL hab u t = f t.val := by
  let w : C(Icc a b, ℝ) := ⟨fun s : Icc a b ↦ f s.val, hf.comp continuous_subtypeVal⟩
  have hw : W1p.intervalRepresentativeL hab u = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hab u w).2 ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx]; change f x = f (projIcc a b hab.le x).val
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
  exact congrArg (fun g : C(Icc a b, ℝ) ↦ g t) hw
private lemma derivIntervalRepresentativeL_eq_on_Icc {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) {g : ℝ → ℝ} (hg : Continuous g)
    (hae : (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g)
    (t : Icc a b) : Wkp.derivIntervalRepresentativeL hab u t = g t.val := by
  rw [Wkp.derivIntervalRepresentativeL_def]
  exact intervalRepresentativeL_eq_on_Icc hab (Wkp.derivW1pL a b 2 u) hg
    (by rw [Wkp.value_derivW1pL]; exact hae) t
private lemma norm_clm_real_eq_abs_apply_one (A : ℝ →L[ℝ] ℝ) : ‖A‖ = |A 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_)
    (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ))
  have hx : A x = x • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A x (1 : ℝ)
  rw [hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
private lemma norm_gradient_derivW1pL_eq_norm_iteratedGradient (a b : ℝ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖W1p.gradient (Wkp.derivW1pL a b 2 u)‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((Wkp.gradient_derivW1pL_ae u).mono fun x hx ↦ by
    dsimp only; rw [hx, norm_clm_real_eq_abs_apply_one, Real.norm_eq_abs])
private lemma integral_mul_deriv_eq_neg_of_bc (a b : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hbc : f b * g b - f a * g a = 0) :
    ∫ x in a..b, f x * deriv g x = -∫ x in a..b, deriv f x * g x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ ↦ (hg.differentiable (by norm_num) x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable a b)
    ((hg.continuous_deriv le_rfl).intervalIntegrable a b)
  linarith

private lemma exists_wkpTwo_of_eigenfunction {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {lam : ℝ} (heig : ∀ x, iteratedDeriv 2 f x = -lam * f x)
    {e : Lp ℝ 2 (volume.restrict (Ioo a b))} (he : (e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2, Wkp.value 2 w = e ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv f ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ -lam * f x := by
  have := isFiniteMeasure_Ioo a b
  obtain ⟨w, hw0, hw1, hw2⟩ := Wkp.exists_two_of_contDiffOn
    ((hf.of_le le_top).contDiffOn) (memLp_two_Ioo_of_continuous hf.continuous)
    (memLp_two_Ioo_of_continuous (hf.continuous_deriv (by simp)))
    (memLp_two_Ioo_of_continuous (hf.continuous_iteratedDeriv 2 (by simp)))
  exact ⟨w, Lp.ext (hw0.trans he.symm), hw1, hw2.mono fun x hx ↦ hx.trans (heig x)⟩
private lemma ibp_w1p_eq_neg {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbc : φ b * W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ -
      φ a * W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ∫ t in a..b, deriv φ t * W1p.value u t = -∫ t in a..b, φ t * W1p.gradient u t := by
  have := isFiniteMeasure_Ioo a b
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hibp := hw.integral_deriv_smul_eq_sub ((Lp.memLp (W1p.gradient u)).integrable one_le_two)
    ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
    (W1p.value_ae_eq_intervalRepresentativeL hab u) hab.le hφ
  have ha_p : ((W1p.intervalRepresentativeL hab u : Icc a b → ℝ) ∘ projIcc a b hab.le) a =
      W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    simp only [Function.comp_apply, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
  have hb_p : ((W1p.intervalRepresentativeL hab u : Icc a b → ℝ) ∘ projIcc a b hab.le) b =
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    simp only [Function.comp_apply, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
  simp only [smul_eq_mul] at hibp; rw [ha_p, hb_p, hbc, zero_sub] at hibp
  have hlhs : ∫ t in a..b, deriv φ t * W1p.value u t = ∫ t in a..b, deriv φ t *
      ((W1p.intervalRepresentativeL hab u : Icc a b → ℝ) ∘ projIcc a b hab.le) t := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact integral_congr_ae ((W1p.value_ae_eq_intervalRepresentativeL hab u).mono fun t ht ↦ by
      dsimp only; rw [ht]; rfl)
  linarith
private lemma inner_gradient_eigenmode_eq {a b : ℝ} (hab : a < b)
    (e v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) {lam : ℝ}
    (he_val : (W1p.value e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] φ)
    (he_grad : (W1p.gradient e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv φ)
    (heig : ∀ x, deriv (deriv φ) x = -lam * φ x)
    (hbc : deriv φ b * W1p.intervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
      deriv φ a * W1p.intervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ⟪W1p.gradient e, W1p.gradient v⟫_ℝ = lam * ⟪W1p.value e, W1p.value v⟫_ℝ := by
  have hdφ : ContDiff ℝ 1 (deriv φ) :=
    (hφ.of_le (by exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ⊤)).deriv'
  have hibp := ibp_w1p_eq_neg hab v hdφ hbc
  have hlhs : ∫ t in a..b, deriv (deriv φ) t * W1p.value v t =
      -lam * ⟪W1p.value e, W1p.value v⟫_ℝ := by
    rw [inner_lp_eq_intervalIntegral hab.le, ← intervalIntegral.integral_const_mul,
      intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact integral_congr_ae (he_val.mono fun t ht ↦ by dsimp only; rw [heig, ht]; ring)
  have hrhs : ∫ t in a..b, deriv φ t * W1p.gradient v t = ⟪W1p.gradient e, W1p.gradient v⟫_ℝ := by
    rw [inner_lp_eq_intervalIntegral hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le,
      intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact integral_congr_ae (he_grad.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hlhs, hrhs] at hibp; linarith
private lemma inner_w1p0_eq_gradient_add_value (a b : ℝ)
    (u v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ +
      ⟪W1p0.valueL u, W1p0.valueL v⟫_ℝ := by
  change ⟪(u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ = _
  rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul, W1p0.valueL_apply,
    W1p0.valueL_apply]
private lemma norm_sq_sum_smul_eq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (v : ι → H) (μ : ι → ℝ)
    (h : ∀ j k, ⟪v j, v k⟫_ℝ = if j = k then μ j else 0) :
    ‖∑ k, c k • v k‖ ^ 2 = ∑ k, μ k * c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, h j j, ite_eq_left rfl]; ring
  · intro k _ hkj; rw [real_inner_smul_left, real_inner_smul_right, h j k,
      ite_eq_right hkj.symm, mul_zero, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
private lemma hasSum_parseval_sq_derivW1pL {a b : ℝ}
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (μ : ℕ → ℝ)
    (hrepr : ∀ k, B.repr (W1p.gradient (Wkp.derivW1pL a b 2 u)) k =
      -μ k * B.repr (Wkp.value 2 u) k) :
    HasSum (fun k ↦ μ k ^ 2 * (B.repr (Wkp.value 2 u) k) ^ 2) (‖Wkp.iteratedGradient 1 u‖ ^ 2) := by
  let g := W1p.gradient (Wkp.derivW1pL a b 2 u)
  have hsum := B.hasSum_inner_mul_inner g g
  rw [real_inner_self_eq_norm_sq, norm_gradient_derivW1pL_eq_norm_iteratedGradient] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hk1 : ⟪g, B k⟫_ℝ = B.repr g k := by rw [real_inner_comm, B.repr_apply_apply]
  have hk2 : ⟪B k, g⟫_ℝ = B.repr g k := (B.repr_apply_apply g k).symm
  rw [hk1, hk2, hrepr k]; ring

private lemma orthonormal_toLp_of_intervalIntegral {a b : ℝ} (hab : a < b) (φ : ℕ → ℝ → ℝ)
    (hmem : ∀ k, MemLp (φ k) 2 (volume.restrict (Ioo a b)))
    (hmul : ∀ m n, ∫ x in a..b, φ m x * φ n x = if m = n then 1 else 0) :
    Orthonormal ℝ (fun k ↦ (hmem k).toLp (φ k)) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_lp_eq_intervalIntegral hab.le, ← hmul m n,
    intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
  exact integral_congr_ae (by
    filter_upwards [(hmem m).coeFn_toLp, (hmem n).coeFn_toLp] with x hm hn; rw [hm, hn])

private lemma integral_mul_eq_zero_of_mem_orthogonal {a b : ℝ} (hab : a < b)
    (φ : ℕ → ℝ → ℝ) (hmem : ∀ k, MemLp (φ k) 2 (volume.restrict (Ioo a b)))
    {f : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf : f ∈ (Submodule.span ℝ (Set.range fun k ↦ (hmem k).toLp (φ k)))ᗮ)
    (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k) (ψ : ℕ → ℝ → ℝ)
    (hfac : ∀ k x, c k * (f x * ψ k x) = f x * φ k x) (k : ℕ) :
    ∫ x in a..b, f x * ψ k x = 0 := by
  have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [inner_lp_eq_intervalIntegral hab.le] at hin
  have hmul0 : c k * ∫ x in a..b, f x * ψ k x = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_congr_ae ?_).trans hin
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hmem k).coeFn_toLp,
      volume.ae_ne b] with x hx hxb hxI
    rw [uIoc_of_le hab.le] at hxI
    rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, mul_comm (φ k x)]; exact hfac k x
  exact (mul_eq_zero.1 hmul0).resolve_left (hc_pos k).ne'
private lemma inner_gradient_derivW1pL_eigenmode_eq {a b : ℝ} (hab : a < b)
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))) (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hB : ⇑(B k) =ᵐ[volume.restrict (Ioo a b)] φ)
    (hbc : φ b * W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u)
        ⟨b, right_mem_Icc.2 hab.le⟩ -
      φ a * W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (e : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (he_grad : (W1p.gradient e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv φ) (lam : ℝ)
    (heig : ⟪W1p.gradient e, W1p.gradient (Wkp.firstOrder 1 u)⟫_ℝ =
      lam * ⟪B k, Wkp.value 2 u⟫_ℝ) :
    ⟪W1p.gradient (Wkp.derivW1pL a b 2 u), B k⟫_ℝ = -lam * ⟪Wkp.value 2 u, B k⟫_ℝ := by
  have hibp := ibp_w1p_eq_neg hab (Wkp.derivW1pL a b 2 u) (hφ.of_le le_top) hbc
  have hlhs : ∫ t in a..b, deriv φ t * W1p.value (Wkp.derivW1pL a b 2 u) t =
      ⟪W1p.gradient e, W1p.gradient (Wkp.firstOrder 1 u)⟫_ℝ := by
    rw [Wkp.value_derivW1pL, Wkp.firstOrder_one, inner_lp_eq_intervalIntegral hab.le,
      intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact integral_congr_ae (he_grad.mono fun t ht ↦ by dsimp only; rw [ht])
  have hrhs : ∫ t in a..b, φ t * W1p.gradient (Wkp.derivW1pL a b 2 u) t =
      ⟪W1p.gradient (Wkp.derivW1pL a b 2 u), B k⟫_ℝ := by
    rw [real_inner_comm, inner_lp_eq_intervalIntegral hab.le,
      intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact integral_congr_ae (hB.mono fun t ht ↦ by dsimp only; rw [ht])
  have hcomm : ⟪B k, Wkp.value 2 u⟫_ℝ = ⟪Wkp.value 2 u, B k⟫_ℝ := real_inner_comm _ _
  rw [hlhs, hrhs, heig, hcomm] at hibp; linarith
end Helpers
/-! ### Part 1: Cosine (Neumann) modes on `(a, b)` -/
section CosineModes

/-- Normalized $k$-th Neumann cosine mode on `(a, b)`. -/
@[expose] def intervalCosineMode (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))) *
    Real.cos (k * π * (x - a) / (b - a))
theorem intervalCosineMode_def (a b : ℝ) (k : ℕ) : intervalCosineMode a b k = fun x ↦
    (if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))) *
      Real.cos (k * π * (x - a) / (b - a)) := rfl
@[simp, grind =] theorem intervalCosineMode_apply (a b : ℝ) (k : ℕ) (x : ℝ) :
    intervalCosineMode a b k x =
      (if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))) *
        Real.cos (k * π * (x - a) / (b - a)) := rfl
theorem intervalCosineMode_zero (a b x : ℝ) :
    intervalCosineMode a b 0 x = Real.sqrt (1 / (b - a)) := by simp [intervalCosineMode_apply]
/-- The $k$-th homogeneous Neumann eigenvalue `(k π / (b - a)) ^ 2` on `(a, b)`. -/
@[expose] def intervalCosineEigenvalue (a b : ℝ) (k : ℕ) : ℝ := (k * π / (b - a)) ^ 2
theorem intervalCosineEigenvalue_def (a b : ℝ) (k : ℕ) :
    intervalCosineEigenvalue a b k = (k * π / (b - a)) ^ 2 := rfl
theorem intervalCosineEigenvalue_nonneg (a b : ℝ) (k : ℕ) :
    0 ≤ intervalCosineEigenvalue a b k := sq_nonneg _
@[simp] theorem intervalCosineEigenvalue_zero (a b : ℝ) : intervalCosineEigenvalue a b 0 = 0 := by
  simp [intervalCosineEigenvalue_def]
theorem intervalCosineEigenvalue_pos {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 0 < k) :
    0 < intervalCosineEigenvalue a b k :=
  sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.2 hk) Real.pi_pos) (sub_pos.2 hab))
/-- Every `TauCeti.PDE.intervalCosineMode` is globally smooth (`C^∞` on `ℝ`). -/
theorem contDiff_intervalCosineMode (a b : ℝ) (k : ℕ) :
    ContDiff ℝ ⊤ (intervalCosineMode a b k) := by rw [intervalCosineMode_def]; fun_prop
/-- First derivative of `TauCeti.PDE.intervalCosineMode`. -/
theorem deriv_intervalCosineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    deriv (intervalCosineMode a b k) x =
      -((if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))) *
        (k * π / (b - a)) * Real.sin (k * π * (x - a) / (b - a))) := by
  have hrew : intervalCosineMode a b k = fun t ↦ (if k = 0 then Real.sqrt (1 / (b - a)) else
      Real.sqrt (2 / (b - a))) * Real.cos ((k * π / (b - a)) * (t - a)) := by
    ext t; rw [intervalCosineMode_apply]; congr 2; ring
  rw [hrew, deriv_affine_cos, show (k : ℝ) * π / (b - a) * (x - a) =
    (k : ℝ) * π * (x - a) / (b - a) by ring]
/-- Second derivative eigenfunction identity for `TauCeti.PDE.intervalCosineMode`. -/
theorem deriv_deriv_intervalCosineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    deriv (deriv (intervalCosineMode a b k)) x =
      -intervalCosineEigenvalue a b k * intervalCosineMode a b k x := by
  set c : ℝ := if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))
  have hc : (if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))) = c := rfl
  have hrew : deriv (intervalCosineMode a b k) =
      fun t ↦ -(c * (k * π / (b - a))) * Real.sin ((k * π / (b - a)) * (t - a)) := by
    ext t; rw [deriv_intervalCosineMode, hc, show (k : ℝ) * π * (t - a) / (b - a) =
      (k : ℝ) * π / (b - a) * (t - a) by ring]; ring
  rw [hrew, deriv_affine_sin, intervalCosineEigenvalue_def, intervalCosineMode_apply, hc,
    show (k : ℝ) * π / (b - a) * (x - a) = (k : ℝ) * π * (x - a) / (b - a) by ring]; ring
theorem iteratedDeriv_two_intervalCosineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (intervalCosineMode a b k) x =
      -intervalCosineEigenvalue a b k * intervalCosineMode a b k x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_intervalCosineMode]
theorem deriv_intervalCosineMode_left (a b : ℝ) (k : ℕ) :
    deriv (intervalCosineMode a b k) a = 0 := by simp [deriv_intervalCosineMode]
theorem deriv_intervalCosineMode_right (a b : ℝ) (k : ℕ) :
    deriv (intervalCosineMode a b k) b = 0 := by
  rw [deriv_intervalCosineMode]; by_cases hab : b - a = 0
  · simp [hab]
  · rw [show (k : ℝ) * π * (b - a) / (b - a) = (k : ℝ) * π by field_simp [hab],
      Real.sin_nat_mul_pi, mul_zero, neg_zero]

theorem memLp_intervalCosineMode (a b : ℝ) (k : ℕ) :
    MemLp (intervalCosineMode a b k) 2 (volume.restrict (Ioo a b)) :=
  memLp_two_Ioo_of_continuous (contDiff_intervalCosineMode a b k).continuous

/-- Orthonormality of `TauCeti.PDE.intervalCosineMode` on `[a, b]` for `a < b`. -/
theorem intervalIntegral_intervalCosineMode_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x in a..b, intervalCosineMode a b m x * intervalCosineMode a b n x =
      if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set cm : ℝ := if m = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))
  set cn : ℝ := if n = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))
  have hmul : (fun x : ℝ ↦ intervalCosineMode a b m x * intervalCosineMode a b n x) = fun x ↦
      (cm * cn) * (Real.cos (m * π * (x - a) / (b - a)) *
        Real.cos (n * π * (x - a) / (b - a))) := by
    ext x; simp only [intervalCosineMode_apply, cm, cn]; ring
  rw [hmul, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, ← sq, TauCeti.integral_cos_sq m]
    by_cases hm : m = 0
    · subst hm; simp only [cm, cn, ↓reduceIte]; rw [← sq, Real.sq_sqrt (by positivity)]
      field_simp [hba.ne']
    · simp only [cm, cn, hm, ↓reduceIte]; rw [← sq, Real.sq_sqrt (by positivity)]
      field_simp [hba.ne']
  · simp only [hmn, ↓reduceIte, TauCeti.integral_cos_mul_cos_eq_zero hmn, mul_zero]

/-- Canonical $L^2((a, b))$-orthonormal Neumann cosine Hilbert basis on `(a, b)` (`a < b`). -/
def intervalCosineHilbertBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k ↦ (memLp_intervalCosineMode a b k).toLp (intervalCosineMode a b k))
    (orthonormal_toLp_of_intervalIntegral hab _ (memLp_intervalCosineMode a b)
      (intervalIntegral_intervalCosineMode_mul hab))
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp f 2 (volume.restrict (Ioc a b)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have hba : 0 < b - a := sub_pos.2 hab
      let ck : ℕ → ℝ := fun k ↦
        if k = 0 then Real.sqrt (1 / (b - a)) else Real.sqrt (2 / (b - a))
      have hck : ∀ k, 0 < ck k := fun k ↦ by
        by_cases hk : k = 0 <;> simp only [ck, hk, ↓reduceIte] <;>
          exact Real.sqrt_pos.2 (by positivity)
      have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero
        (hf_oc.integrable one_le_two) fun k ↦
        integral_mul_eq_zero_of_mem_orthogonal hab _ (memLp_intervalCosineMode a b) hf ck hck
          (fun k x ↦ Real.cos (k * π * (x - a) / (b - a)))
          (fun k x ↦ by simp only [intervalCosineMode_apply, ck]; ring) k
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
      exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm))
theorem coeFn_intervalCosineHilbertBasis {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(intervalCosineHilbertBasis hab k) =ᵐ[volume.restrict (Ioo a b)] intervalCosineMode a b k := by
  rw [intervalCosineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_intervalCosineMode a b k).coeFn_toLp
theorem intervalCosineHilbertBasis_repr_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (k : ℕ) :
    (intervalCosineHilbertBasis hab).repr f k = ∫ x in a..b, intervalCosineMode a b k x * f x := by
  rw [HilbertBasis.repr_apply_apply, inner_lp_eq_intervalIntegral hab.le,
    intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
  exact integral_congr_ae ((coeFn_intervalCosineHilbertBasis hab k).mono fun x hx ↦ by
    dsimp only; rw [hx])

/-! ### Sobolev lifts, weak Neumann identity, and `H¹` / `H²` Parseval identities -/

private lemma exists_intervalCosineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2, Wkp.value 2 w = intervalCosineHilbertBasis hab k ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        deriv (intervalCosineMode a b k) ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ -intervalCosineEigenvalue a b k * intervalCosineMode a b k x :=
  exists_wkpTwo_of_eigenfunction (contDiff_intervalCosineMode a b k)
    (iteratedDeriv_two_intervalCosineMode a b k) (coeFn_intervalCosineHilbertBasis hab k)

/-- Canonical `W^{2,2}(a, b)` lift of the $k$-th normalized Neumann cosine mode. -/
def intervalCosineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := (exists_intervalCosineWkpTwo hab k).choose

/-- Canonical `W^{1,2}(a, b)` lift of the $k$-th normalized Neumann cosine mode. -/
def intervalCosineW1p {a b : ℝ} (hab : a < b) (k : ℕ) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 (intervalCosineWkpTwo hab k)

@[simp] theorem value_intervalCosineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    Wkp.value 2 (intervalCosineWkpTwo hab k) = intervalCosineHilbertBasis hab k := by
  rw [intervalCosineWkpTwo]; exact (exists_intervalCosineWkpTwo hab k).choose_spec.1
@[simp] theorem value_intervalCosineW1p {a b : ℝ} (hab : a < b) (k : ℕ) :
    W1p.value (intervalCosineW1p hab k) = intervalCosineHilbertBasis hab k := by
  rw [intervalCosineW1p, Wkp.value_lowerOrder_one, value_intervalCosineWkpTwo]
theorem value_intervalCosineW1p_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (W1p.value (intervalCosineW1p hab k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      intervalCosineMode a b k := by
  rw [value_intervalCosineW1p]; exact coeFn_intervalCosineHilbertBasis hab k
theorem gradient_intervalCosineW1p_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (W1p.gradient (intervalCosineW1p hab k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      deriv (intervalCosineMode a b k) := by
  rw [intervalCosineW1p, intervalCosineWkpTwo]
  exact (exists_intervalCosineWkpTwo hab k).choose_spec.2.1
theorem iteratedGradient_intervalCosineWkpTwo_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (fun x ↦ Wkp.iteratedGradient 1 (intervalCosineWkpTwo hab k) x 1) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -intervalCosineEigenvalue a b k * intervalCosineMode a b k x := by
  rw [intervalCosineWkpTwo]; exact (exists_intervalCosineWkpTwo hab k).choose_spec.2.2

/-- **Weak Neumann eigenfunction identity** for `intervalCosineW1p`. -/
theorem inner_gradient_intervalCosineW1p {a b : ℝ} (hab : a < b) (k : ℕ)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.gradient (intervalCosineW1p hab k), W1p.gradient v⟫_ℝ =
      intervalCosineEigenvalue a b k * ⟪W1p.value (intervalCosineW1p hab k), W1p.value v⟫_ℝ :=
  inner_gradient_eigenmode_eq hab (intervalCosineW1p hab k) v (contDiff_intervalCosineMode a b k)
    (value_intervalCosineW1p_ae hab k) (gradient_intervalCosineW1p_ae hab k)
    (deriv_deriv_intervalCosineMode a b k)
    (by rw [deriv_intervalCosineMode_left, deriv_intervalCosineMode_right]; ring)

/-- Induced orthonormal `HilbertBasis` of `W^{1,2}(a, b)` from Neumann cosine modes. -/
def intervalCosineW1pHilbertBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  hilbertBasisW1pOfNeumannEigenbasis ⟨Ioo a b, isOpen_Ioo⟩
    (intervalCosineHilbertBasis hab) (intervalCosineW1p hab) (intervalCosineEigenvalue a b)
    (intervalCosineEigenvalue_nonneg a b) (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab)

@[grind =] theorem intervalCosineW1pHilbertBasis_apply {a b : ℝ} (hab : a < b) (k : ℕ) :
    intervalCosineW1pHilbertBasis hab k =
      (Real.sqrt (1 + intervalCosineEigenvalue a b k))⁻¹ • intervalCosineW1p hab k :=
  hilbertBasisW1pOfNeumannEigenbasis_apply ⟨Ioo a b, isOpen_Ioo⟩
    (intervalCosineHilbertBasis hab) (intervalCosineW1p hab) (intervalCosineEigenvalue a b)
    (intervalCosineEigenvalue_nonneg a b) (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab) k

@[grind =] theorem intervalCosineW1pHilbertBasis_repr_apply {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    (intervalCosineW1pHilbertBasis hab).repr u k =
      Real.sqrt (1 + intervalCosineEigenvalue a b k) *
        ⟪W1p.value u, intervalCosineHilbertBasis hab k⟫_ℝ :=
  hilbertBasisW1pOfNeumannEigenbasis_repr_apply ⟨Ioo a b, isOpen_Ioo⟩
    (intervalCosineHilbertBasis hab) (intervalCosineW1p hab) (intervalCosineEigenvalue a b)
    (intervalCosineEigenvalue_nonneg a b) (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab) u k

/-- **Smooth approximation in `W^{1,2}(a, b)` by finite Neumann cosine partial sums.** -/
theorem exists_tendsto_contDiff_w1p_of_interval {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∃ (φ : ℕ → ℝ → ℝ) (w : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (∀ n, ContDiff ℝ ⊤ (φ n)) ∧ (∀ n, deriv (φ n) a = 0 ∧ deriv (φ n) b = 0) ∧
      (∀ n, (W1p.value (w n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] φ n) ∧
      (∀ n, (W1p.gradient (w n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv (φ n)) ∧
      Tendsto w atTop (𝓝 u) := by
  let c : ℕ → ℝ := fun k ↦ (intervalCosineHilbertBasis hab).repr (W1p.value u) k
  let φ : ℕ → ℝ → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, c k * intervalCosineMode a b k x
  let w : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    fun n ↦ ∑ k ∈ Finset.range n, c k • intervalCosineW1p hab k
  have hφ_deriv : ∀ n x, deriv (φ n) x =
      ∑ k ∈ Finset.range n, c k * deriv (intervalCosineMode a b k) x := fun n x ↦ by
    have hd : ∀ k : ℕ, DifferentiableAt ℝ (fun t ↦ c k * intervalCosineMode a b k t) x :=
      fun k ↦ ((contDiff_intervalCosineMode a b k).differentiable (by simp) x).const_mul (c k)
    dsimp only [φ]; rw [deriv_fun_sum (fun k _ ↦ hd k)]
    exact Finset.sum_congr rfl fun k _ ↦
      deriv_const_mul (c k) ((contDiff_intervalCosineMode a b k).differentiable (by simp) x)
  refine ⟨φ, w, fun n ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul
      (contDiff_intervalCosineMode a b k), fun n ↦ ⟨?_, ?_⟩, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [hφ_deriv n a]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [deriv_intervalCosineMode_left, mul_zero]
  · rw [hφ_deriv n b]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [deriv_intervalCosineMode_right, mul_zero]
  · filter_upwards [W1p.value_finsetSum_ae (Finset.range n) (fun k ↦ c k • intervalCosineW1p hab k),
      (Filter.eventually_all_finset (Finset.range n)).2 fun k _ ↦
        (W1p.value_smul_ae (c k) (intervalCosineW1p hab k)).trans
          ((value_intervalCosineW1p_ae hab k).const_smul (c k))] with x hsum hk
    rw [show W1p.value (w n) x = ∑ k ∈ Finset.range n, W1p.value (c k • intervalCosineW1p hab k) x
      from hsum]
    exact Finset.sum_congr rfl fun k hkm ↦ hk k hkm
  · have hgrad_sum : W1p.gradient (w n) =
        ∑ k ∈ Finset.range n, c k • W1p.gradient (intervalCosineW1p hab k) := by
      simp only [w, map_sum, map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
        (fun k ↦ c k • W1p.gradient (intervalCosineW1p hab k)),
      (Filter.eventually_all_finset (Finset.range n)).2 fun k _ ↦
        (Lp.coeFn_smul (c k) (W1p.gradient (intervalCosineW1p hab k))).trans
          ((gradient_intervalCosineW1p_ae hab k).const_smul (c k))] with x hsum hk
    rw [hgrad_sum, hsum, hφ_deriv n x]; exact Finset.sum_congr rfl fun k hkm ↦ hk k hkm
  · have hterm : ∀ k : ℕ, c k • intervalCosineW1p hab k =
        (intervalCosineW1pHilbertBasis hab).repr u k • intervalCosineW1pHilbertBasis hab k :=
      fun k ↦ by
        rw [intervalCosineW1pHilbertBasis_repr_apply, intervalCosineW1pHilbertBasis_apply,
          smul_smul]
        have hpos : 0 < 1 + intervalCosineEigenvalue a b k := by
          linarith [intervalCosineEigenvalue_nonneg a b k]
        rw [mul_assoc, mul_comm ⟪W1p.value u, intervalCosineHilbertBasis hab k⟫_ℝ, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_mul]
        dsimp only [c]; rw [HilbertBasis.repr_apply_apply, real_inner_comm]
    exact (((intervalCosineW1pHilbertBasis hab).hasSum_repr u).congr_fun hterm).tendsto_sum_nat
/-- **Parseval `H¹` gradient series identity** for `intervalCosineHilbertBasis`. -/
theorem hasSum_intervalCosineEigenvalue_mul_repr_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    HasSum (fun k ↦ intervalCosineEigenvalue a b k *
        ((intervalCosineHilbertBasis hab).repr (W1p.value u) k) ^ 2) (‖W1p.gradient u‖ ^ 2) :=
  (hasSum_mul_inner_sq_norm_gradient_sq ⟨Ioo a b, isOpen_Ioo⟩
    (intervalCosineHilbertBasis hab) (intervalCosineW1p hab) (intervalCosineEigenvalue a b)
    (intervalCosineEigenvalue_nonneg a b) (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab) u).congr_fun fun k ↦ by
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
/-- **Parseval `H¹` norm identity** for `W^{1,2}(a, b)` in the Neumann cosine basis. -/
theorem norm_gradient_sq_eq_tsum_intervalCosineEigenvalue {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ‖W1p.gradient u‖ ^ 2 = ∑' k,
      intervalCosineEigenvalue a b k *
        ((intervalCosineHilbertBasis hab).repr (W1p.value u) k) ^ 2 :=
  (hasSum_intervalCosineEigenvalue_mul_repr_sq hab u).tsum_eq.symm
/-- **Neumann `H²` Fourier cosine coefficient identity.** -/
theorem intervalCosineHilbertBasis_repr_gradient_derivW1pL {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (ha : Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) (k : ℕ) :
    (intervalCosineHilbertBasis hab).repr (W1p.gradient (Wkp.derivW1pL a b 2 u)) k =
      -intervalCosineEigenvalue a b k *
        (intervalCosineHilbertBasis hab).repr (Wkp.value 2 u) k := by
  have ha' : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by rw [← Wkp.derivIntervalRepresentativeL_def]; exact ha
  have hb' : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u)
      ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by rw [← Wkp.derivIntervalRepresentativeL_def]; exact hb
  have heig := inner_gradient_intervalCosineW1p hab k (Wkp.firstOrder 1 u)
  rw [value_intervalCosineW1p, Wkp.value_firstOrder] at heig
  change ⟪W1p.gradient (intervalCosineW1p hab k), W1p.gradient (Wkp.firstOrder 1 u)⟫_ℝ =
      intervalCosineEigenvalue a b k *
        ⟪intervalCosineHilbertBasis hab k, Wkp.value 2 u⟫_ℝ at heig
  have h1 := inner_gradient_derivW1pL_eigenmode_eq hab (intervalCosineHilbertBasis hab) k u
    (intervalCosineMode a b k) (contDiff_intervalCosineMode a b k)
    (coeFn_intervalCosineHilbertBasis hab k) (by rw [ha', hb']; ring)
    (intervalCosineW1p hab k) (gradient_intervalCosineW1p_ae hab k)
    (intervalCosineEigenvalue a b k) heig
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    real_inner_comm (W1p.gradient (Wkp.derivW1pL a b 2 u)), real_inner_comm (Wkp.value 2 u)]
  exact h1
/-- **Parseval `H²` series identity for Neumann functions.** -/
theorem hasSum_intervalCosineEigenvalue_sq_mul_repr_sq {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (ha : Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    HasSum (fun k ↦ intervalCosineEigenvalue a b k ^ 2 *
        ((intervalCosineHilbertBasis hab).repr (Wkp.value 2 u) k) ^ 2)
      (‖Wkp.iteratedGradient 1 u‖ ^ 2) :=
  hasSum_parseval_sq_derivW1pL (intervalCosineHilbertBasis hab) u (intervalCosineEigenvalue a b)
    (intervalCosineHilbertBasis_repr_gradient_derivW1pL hab u ha hb)
/-- **Parseval `H²` norm identity for Neumann functions.** -/
theorem norm_iteratedGradient_sq_eq_tsum_intervalCosineEigenvalue {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (ha : Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ‖Wkp.iteratedGradient 1 u‖ ^ 2 = ∑' k, intervalCosineEigenvalue a b k ^ 2 *
      ((intervalCosineHilbertBasis hab).repr (Wkp.value 2 u) k) ^ 2 :=
  (hasSum_intervalCosineEigenvalue_sq_mul_repr_sq hab u ha hb).tsum_eq.symm

end CosineModes

/-! ### Part 2: Sine (Dirichlet) modes and finite-dimensional Galerkin spaces on `(a, b)` -/

section SineModes

/-- Normalized $k$-th Dirichlet sine mode on `(a, b)`. -/
@[expose] def intervalSineMode (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / (b - a)) * Real.sin (((k + 1 : ℕ) : ℝ) * π * (x - a) / (b - a))

theorem intervalSineMode_def (a b : ℝ) (k : ℕ) : intervalSineMode a b k = fun x ↦
    Real.sqrt (2 / (b - a)) * Real.sin (((k + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) := rfl
@[simp, grind =] theorem intervalSineMode_apply (a b : ℝ) (k : ℕ) (x : ℝ) :
    intervalSineMode a b k x =
      Real.sqrt (2 / (b - a)) * Real.sin (((k + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) := rfl
/-- The $k$-th homogeneous Dirichlet eigenvalue `((k + 1) π / (b - a)) ^ 2` on `(a, b)`. -/
@[expose] def intervalSineEigenvalue (a b : ℝ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * π / (b - a)) ^ 2
theorem intervalSineEigenvalue_def (a b : ℝ) (k : ℕ) :
    intervalSineEigenvalue a b k = (((k + 1 : ℕ) : ℝ) * π / (b - a)) ^ 2 := rfl
theorem intervalSineEigenvalue_nonneg (a b : ℝ) (k : ℕ) :
    0 ≤ intervalSineEigenvalue a b k := sq_nonneg _
theorem intervalSineEigenvalue_pos {a b : ℝ} (hab : a < b) (k : ℕ) :
    0 < intervalSineEigenvalue a b k :=
  sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.2 (Nat.succ_pos k)) Real.pi_pos) (sub_pos.2 hab))
/-- Every `TauCeti.PDE.intervalSineMode` is globally smooth (`C^∞` on `ℝ`). -/
theorem contDiff_intervalSineMode (a b : ℝ) (k : ℕ) :
    ContDiff ℝ ⊤ (intervalSineMode a b k) := by rw [intervalSineMode_def]; fun_prop
/-- First derivative of `TauCeti.PDE.intervalSineMode`. -/
theorem deriv_intervalSineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    deriv (intervalSineMode a b k) x =
      Real.sqrt (2 / (b - a)) * (((k + 1 : ℕ) : ℝ) * π / (b - a)) *
        Real.cos (((k + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) := by
  have hrew : intervalSineMode a b k = fun t ↦ Real.sqrt (2 / (b - a)) *
      Real.sin ((((k + 1 : ℕ) : ℝ) * π / (b - a)) * (t - a)) := by
    ext t; rw [intervalSineMode_apply]; congr 2; ring
  rw [hrew, deriv_affine_sin]; congr 2; ring
/-- Second derivative eigenfunction identity for `TauCeti.PDE.intervalSineMode`. -/
theorem deriv_deriv_intervalSineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    deriv (deriv (intervalSineMode a b k)) x =
      -intervalSineEigenvalue a b k * intervalSineMode a b k x := by
  have hrew : deriv (intervalSineMode a b k) =
      fun t ↦ (Real.sqrt (2 / (b - a)) * (((k + 1 : ℕ) : ℝ) * π / (b - a))) *
        Real.cos ((((k + 1 : ℕ) : ℝ) * π / (b - a)) * (t - a)) := by
    ext t; rw [deriv_intervalSineMode]; congr 2; ring
  rw [hrew, deriv_affine_cos, intervalSineEigenvalue_def, intervalSineMode_apply,
    show (((k + 1 : ℕ) : ℝ) * π / (b - a) * (x - a)) =
      (((k + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) by ring]; ring
theorem iteratedDeriv_two_intervalSineMode (a b : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (intervalSineMode a b k) x =
      -intervalSineEigenvalue a b k * intervalSineMode a b k x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_intervalSineMode]
theorem intervalSineMode_left (a b : ℝ) (k : ℕ) : intervalSineMode a b k a = 0 := by
  simp [intervalSineMode_apply]
theorem intervalSineMode_right (a b : ℝ) (k : ℕ) : intervalSineMode a b k b = 0 := by
  rw [intervalSineMode_apply]; by_cases hab : b - a = 0
  · simp [hab]
  · rw [show (((k + 1 : ℕ) : ℝ) * π * (b - a) / (b - a)) = ((k + 1 : ℕ) : ℝ) * π by
      field_simp [hab], Real.sin_nat_mul_pi, mul_zero]
theorem memLp_intervalSineMode (a b : ℝ) (k : ℕ) :
    MemLp (intervalSineMode a b k) 2 (volume.restrict (Ioo a b)) :=
  memLp_two_Ioo_of_continuous (contDiff_intervalSineMode a b k).continuous

/-- Orthonormality of `TauCeti.PDE.intervalSineMode` on `[a, b]` for `a < b`. -/
theorem intervalIntegral_intervalSineMode_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x in a..b, intervalSineMode a b m x * intervalSineMode a b n x = if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmul : (fun x : ℝ ↦ intervalSineMode a b m x * intervalSineMode a b n x) = fun x ↦
      (2 / (b - a)) * (Real.sin (((m + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * (x - a) / (b - a))) := by
    ext x; simp only [intervalSineMode_apply]
    linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * π * (x - a) / (b - a))) *
      Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)
  rw [hmul, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
  have hrew : (fun x : ℝ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * π * (x - a) / (b - a))) =
      fun x ↦ g ((π / (b - a)) * x + (-(π * a / (b - a)))) := by
    ext x; simp only [g, Nat.cast_add, Nat.cast_one]; congr 2 <;> field_simp [hba.ne'] <;> ring
  rw [hrew, intervalIntegral.integral_comp_mul_add g (div_ne_zero Real.pi_ne_zero hba.ne'),
    show π / (b - a) * a + -(π * a / (b - a)) = 0 by field_simp [hba.ne']; ring,
    show π / (b - a) * b + -(π * a / (b - a)) = π by field_simp [hba.ne']; ring,
    smul_eq_mul, TauCeti.integral_sin_succ_mul_sin_succ m n]
  by_cases hmn : m = n; · subst hmn; simp only [↓reduceIte]; field_simp [hba.ne']
  · simp [hmn]

/-- Canonical $L^2((a, b))$-orthonormal Dirichlet sine Hilbert basis on `(a, b)` (`a < b`). -/
def intervalSineHilbertBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k ↦ (memLp_intervalSineMode a b k).toLp (intervalSineMode a b k))
    (orthonormal_toLp_of_intervalIntegral hab _ (memLp_intervalSineMode a b)
      (intervalIntegral_intervalSineMode_mul hab))
    (by rw [Submodule.eq_bot_iff]; intro f hf
        have hf_oc : MemLp f 2 (volume.restrict (Ioc a b)) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
        have hba : 0 < b - a := sub_pos.2 hab
        have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
          (hf_oc.integrable one_le_two) fun k hk ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
            simpa [Nat.succ_eq_add_one] using integral_mul_eq_zero_of_mem_orthogonal hab _
              (memLp_intervalSineMode a b) hf (fun _ ↦ Real.sqrt (2 / (b - a)))
              (fun _ ↦ Real.sqrt_pos.2 (div_pos two_pos hba))
              (fun j x ↦ Real.sin (((j + 1 : ℕ) : ℝ) * π * (x - a) / (b - a)))
              (fun j x ↦ by simp only [intervalSineMode_apply]; ring) m
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
        exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm))
theorem coeFn_intervalSineHilbertBasis {a b : ℝ} (hab : a < b) (k : ℕ) :
    ⇑(intervalSineHilbertBasis hab k) =ᵐ[volume.restrict (Ioo a b)] intervalSineMode a b k := by
  rw [intervalSineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_intervalSineMode a b k).coeFn_toLp
theorem intervalSineHilbertBasis_repr_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (k : ℕ) :
    (intervalSineHilbertBasis hab).repr f k = ∫ x in a..b, intervalSineMode a b k x * f x := by
  rw [HilbertBasis.repr_apply_apply, inner_lp_eq_intervalIntegral hab.le,
    intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
  exact integral_congr_ae ((coeFn_intervalSineHilbertBasis hab k).mono fun x hx ↦ by
    dsimp only; rw [hx])

/-! ### Sobolev `H¹₀` and `H² ∩ H¹₀` lifts and Fourier calculus for sine modes -/

private lemma exists_intervalSineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2, Wkp.value 2 w = intervalSineHilbertBasis hab k ∧
      Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        deriv (intervalSineMode a b k) ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ -intervalSineEigenvalue a b k * intervalSineMode a b k x := by
  have hcd := contDiff_intervalSineMode a b k
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_wkpTwo_of_eigenfunction hcd
    (iteratedDeriv_two_intervalSineMode a b k) (coeFn_intervalSineHilbertBasis hab k)
  have hw_mem : Wkp.firstOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab,
      W1p.intervalTraceL_apply]
    have hval : (W1p.value (Wkp.firstOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        intervalSineMode a b k := by
      rw [Wkp.firstOrder_one, Wkp.value_lowerOrder_one, hw0]
      exact coeFn_intervalSineHilbertBasis hab k
    exact Prod.ext
      ((intervalRepresentativeL_eq_on_Icc hab _ hcd.continuous hval _).trans
        (intervalSineMode_left a b k))
      ((intervalRepresentativeL_eq_on_Icc hab _ hcd.continuous hval _).trans
        (intervalSineMode_right a b k))
  rw [Wkp.firstOrder_one] at hw_mem; exact ⟨w, hw0, hw_mem, hw1, hw2⟩
/-- Canonical `W^{2,2}(a, b)` lift of the $k$-th normalized Dirichlet sine mode. -/
def intervalSineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := (exists_intervalSineWkpTwo hab k).choose
/-- Canonical `W^{1,2}_0(a, b)` lift of the $k$-th normalized Dirichlet sine mode. -/
def intervalSineW1p0 {a b : ℝ} (hab : a < b) (k : ℕ) :
    W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  ⟨Wkp.lowerOrder 1 (intervalSineWkpTwo hab k), by
    rw [intervalSineWkpTwo]; exact (exists_intervalSineWkpTwo hab k).choose_spec.2.1⟩
@[simp] theorem coe_intervalSineW1p0 {a b : ℝ} (hab : a < b) (k : ℕ) :
    (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      Wkp.lowerOrder 1 (intervalSineWkpTwo hab k) := by rw [intervalSineW1p0]
@[simp] theorem value_intervalSineWkpTwo {a b : ℝ} (hab : a < b) (k : ℕ) :
    Wkp.value 2 (intervalSineWkpTwo hab k) = intervalSineHilbertBasis hab k := by
  rw [intervalSineWkpTwo]; exact (exists_intervalSineWkpTwo hab k).choose_spec.1
@[grind =] theorem valueL_intervalSineW1p0 {a b : ℝ} (hab : a < b) (k : ℕ) :
    W1p0.valueL (intervalSineW1p0 hab k) = intervalSineHilbertBasis hab k := by
  rw [W1p0.valueL_apply, coe_intervalSineW1p0, Wkp.value_lowerOrder_one, value_intervalSineWkpTwo]
theorem value_intervalSineW1p0_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (W1p.value (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] intervalSineMode a b k := by
  rw [← W1p0.valueL_apply, valueL_intervalSineW1p0]; exact coeFn_intervalSineHilbertBasis hab k
theorem gradient_intervalSineW1p0_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] deriv (intervalSineMode a b k) := by
  rw [coe_intervalSineW1p0, intervalSineWkpTwo]
  exact (exists_intervalSineWkpTwo hab k).choose_spec.2.2.1
theorem iteratedGradient_intervalSineWkpTwo_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (fun x ↦ Wkp.iteratedGradient 1 (intervalSineWkpTwo hab k) x 1) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -intervalSineEigenvalue a b k * intervalSineMode a b k x := by
  rw [intervalSineWkpTwo]; exact (exists_intervalSineWkpTwo hab k).choose_spec.2.2.2
/-- **Weak `H¹₀(a, b)` Dirichlet eigenfunction identity** for `intervalSineW1p0`. -/
theorem inner_gradient_intervalSineW1p0 {a b : ℝ} (hab : a < b) (k : ℕ)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ =
      intervalSineEigenvalue a b k * ⟪W1p0.valueL (intervalSineW1p0 hab k), W1p0.valueL v⟫_ℝ := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab v.property
  rw [W1p.intervalTraceL_apply] at htr
  have hva : W1p.intervalRepresentativeL hab (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := congrArg Prod.fst htr
  have hvb : W1p.intervalRepresentativeL hab (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := congrArg Prod.snd htr
  rw [W1p0.valueL_apply, W1p0.valueL_apply]
  exact inner_gradient_eigenmode_eq hab
    (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (contDiff_intervalSineMode a b k)
    (value_intervalSineW1p0_ae hab k) (gradient_intervalSineW1p0_ae hab k)
    (deriv_deriv_intervalSineMode a b k) (by rw [hva, hvb]; ring)
/-- Induced orthonormal `HilbertBasis` of `W^{1,2}_0(a, b)` from Dirichlet sine modes. -/
def intervalSineW1p0HilbertBasis {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ ℝ (W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  let v : ℕ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    fun k ↦ (Real.sqrt (1 + intervalSineEigenvalue a b k))⁻¹ • intervalSineW1p0 hab k
  have hinner : ∀ k (w : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      ⟪intervalSineW1p0 hab k, w⟫_ℝ = (1 + intervalSineEigenvalue a b k) *
        ⟪intervalSineHilbertBasis hab k, W1p0.valueL w⟫_ℝ := fun k w ↦ by
    rw [inner_w1p0_eq_gradient_add_value, inner_gradient_intervalSineW1p0, valueL_intervalSineW1p0]
    ring
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n
    simp only [v, real_inner_smul_left, real_inner_smul_right, hinner, valueL_intervalSineW1p0]
    rw [(orthonormal_iff_ite.1 (intervalSineHilbertBasis hab).orthonormal) m n]
    by_cases hmn : m = n
    · subst hmn
      have hpos : 0 < 1 + intervalSineEigenvalue a b m := by
        linarith [intervalSineEigenvalue_nonneg a b m]
      simp only [↓reduceIte, mul_one]; field_simp [(Real.sqrt_pos.2 hpos).ne']
      exact (Real.sq_sqrt hpos.le).symm
    · simp [hmn]
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hb0 : ∀ k, ⟪intervalSineHilbertBasis hab k, W1p0.valueL w⟫_ℝ = 0 := fun k ↦ by
      have hkw : ⟪v k, w⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨k, rfl⟩)
      dsimp only [v] at hkw; rw [real_inner_smul_left, hinner k w] at hkw
      have hpos : 0 < 1 + intervalSineEigenvalue a b k := by
        linarith [intervalSineEigenvalue_nonneg a b k]
      have hne : (Real.sqrt (1 + intervalSineEigenvalue a b k))⁻¹ *
          (1 + intervalSineEigenvalue a b k) ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hpos).ne') hpos.ne'
      exact (mul_eq_zero.mp (by rwa [← mul_assoc] at hkw)).resolve_left hne
    have hval0 : W1p0.valueL w = 0 := by
      apply (intervalSineHilbertBasis hab).repr.injective; ext k
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, hb0 k]
    exact Subtype.ext (W1p.ext_value (by
      rw [← W1p0.valueL_apply, hval0, ← W1p0.valueL_apply, map_zero]))
  HilbertBasis.mkOfOrthogonalEqBot horth hbot
@[grind =] theorem intervalSineW1p0HilbertBasis_apply {a b : ℝ} (hab : a < b) (k : ℕ) :
    intervalSineW1p0HilbertBasis hab k =
      (Real.sqrt (1 + intervalSineEigenvalue a b k))⁻¹ • intervalSineW1p0 hab k := by
  rw [intervalSineW1p0HilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
@[grind =] theorem intervalSineW1p0HilbertBasis_repr_apply {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    (intervalSineW1p0HilbertBasis hab).repr v k =
      Real.sqrt (1 + intervalSineEigenvalue a b k) *
        ⟪W1p0.valueL v, intervalSineHilbertBasis hab k⟫_ℝ := by
  have hpos : 0 < 1 + intervalSineEigenvalue a b k := by
    linarith [intervalSineEigenvalue_nonneg a b k]
  rw [HilbertBasis.repr_apply_apply, intervalSineW1p0HilbertBasis_apply, real_inner_smul_left,
    inner_w1p0_eq_gradient_add_value, inner_gradient_intervalSineW1p0, valueL_intervalSineW1p0,
    real_inner_comm (intervalSineHilbertBasis hab k) (W1p0.valueL v)]
  field_simp [(Real.sqrt_pos.2 hpos).ne']; rw [Real.sq_sqrt hpos.le]; ring
/-- **Dirichlet `H² ∩ H¹₀` Fourier sine inner-product identity.** -/
theorem inner_gradient_derivW1pL_intervalSineHilbertBasis {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    ⟪W1p.gradient (Wkp.derivW1pL a b 2 w), intervalSineHilbertBasis hab k⟫_ℝ =
      -intervalSineEigenvalue a b k * ⟪Wkp.value 2 w, intervalSineHilbertBasis hab k⟫_ℝ := by
  have heig := inner_gradient_intervalSineW1p0 hab k ⟨Wkp.lowerOrder 1 w, hw0⟩
  rw [valueL_intervalSineW1p0, W1p0.valueL_apply] at heig
  have hw0_val : W1p.value (⟨Wkp.lowerOrder 1 w, hw0⟩ :
      W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2).val = Wkp.value 2 w := Wkp.value_lowerOrder_one w
  have hfirst : (⟨Wkp.lowerOrder 1 w, hw0⟩ :
      W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2).val = Wkp.firstOrder 1 w := (Wkp.firstOrder_one w).symm
  rw [hw0_val, hfirst] at heig
  exact inner_gradient_derivW1pL_eigenmode_eq hab (intervalSineHilbertBasis hab) k w
    (intervalSineMode a b k) (contDiff_intervalSineMode a b k)
    (coeFn_intervalSineHilbertBasis hab k)
    (by rw [intervalSineMode_left, intervalSineMode_right]; ring)
    (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (gradient_intervalSineW1p0_ae hab k) (intervalSineEigenvalue a b k) heig
/-- Coefficient form of `TauCeti.PDE.inner_gradient_derivW1pL_intervalSineHilbertBasis`. -/
theorem intervalSineHilbertBasis_repr_gradient_derivW1pL {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    (intervalSineHilbertBasis hab).repr (W1p.gradient (Wkp.derivW1pL a b 2 w)) k =
      -intervalSineEigenvalue a b k * (intervalSineHilbertBasis hab).repr (Wkp.value 2 w) k := by
  have h1 : ⟪intervalSineHilbertBasis hab k, W1p.gradient (Wkp.derivW1pL a b 2 w)⟫_ℝ =
      ⟪W1p.gradient (Wkp.derivW1pL a b 2 w), intervalSineHilbertBasis hab k⟫_ℝ :=
    real_inner_comm _ _
  have h2 : ⟪intervalSineHilbertBasis hab k, Wkp.value 2 w⟫_ℝ =
      ⟪Wkp.value 2 w, intervalSineHilbertBasis hab k⟫_ℝ := real_inner_comm _ _
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h1, h2]
  exact inner_gradient_derivW1pL_intervalSineHilbertBasis hab w hw0 k

private lemma hasSum_intervalSineEigenvalue_mul_repr_sq_testFun {a b : ℝ} (hab : a < b)
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    HasSum (fun k ↦ intervalSineEigenvalue a b k * ((intervalSineHilbertBasis hab).repr
        (W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ)) k) ^ 2)
      (‖W1p.gradient (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ)‖ ^ 2) := by
  have := isFiniteMeasure_Ioo a b; let u := W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ
  have hφ2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := hφ2.of_le (by norm_num)
  have hdφ1 : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := hφ2.deriv' (n := (1 : ℕ∞ω))
  have ha0 : (φ : ℝ → ℝ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).1.ne rfl
  have hb0 : (φ : ℝ → ℝ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).2.ne rfl
  have hmem_d2 : MemLp (fun x ↦ -deriv (deriv (φ : ℝ → ℝ)) x) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuous (hdφ1.continuous_deriv le_rfl).neg
  let g : Lp ℝ 2 (volume.restrict (Ioo a b)) := hmem_d2.toLp _
  have hgu : ‖W1p.gradient u‖ ^ 2 = ⟪g, W1p.value u⟫_ℝ := by
    have hibp := integral_mul_deriv_eq_neg_of_bc a b hdφ1 hφ1 (by rw [ha0, hb0]; ring)
    rw [← real_inner_self_eq_norm_sq, inner_lp_eq_intervalIntegral hab.le,
      inner_lp_eq_intervalIntegral hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le,
      intervalIntegral_eq_setIntegral_Ioo hab.le]
    have hgrad_ae : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv (φ : ℝ → ℝ) := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, gradient_eq_deriv']
    calc ∫ x in Ioo a b, W1p.gradient u x * W1p.gradient u x
        = ∫ x in a..b, deriv (φ : ℝ → ℝ) x * deriv (φ : ℝ → ℝ) x := by
          rw [intervalIntegral_eq_setIntegral_Ioo hab.le]
          exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∫ x in a..b, (-deriv (deriv (φ : ℝ → ℝ)) x) * (φ : ℝ → ℝ) x := by
          rw [hibp, ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ by ring)
      _ = ∫ x in Ioo a b, g x * W1p.value u x := by
          rw [intervalIntegral_eq_setIntegral_Ioo hab.le]; refine integral_congr_ae ?_
          filter_upwards [hmem_d2.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (mu := volume)
            (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) φ] with x hg hu; rw [hg, hu]
  have hcoef : ∀ k : ℕ, ⟪g, intervalSineHilbertBasis hab k⟫_ℝ =
      intervalSineEigenvalue a b k * (intervalSineHilbertBasis hab).repr (W1p.value u) k :=
    fun k ↦ by
      have hs1 : ContDiff ℝ 1 (intervalSineMode a b k) :=
        (contDiff_intervalSineMode a b k).of_le (by exact_mod_cast le_top)
      have hs2 : ContDiff ℝ 1 (deriv (intervalSineMode a b k)) :=
        ((contDiff_intervalSineMode a b k).of_le (by exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ⊤)).deriv'
      have hibp1 : ∫ x in a..b, deriv (φ : ℝ → ℝ) x * deriv (intervalSineMode a b k) x =
          -∫ x in a..b, (φ : ℝ → ℝ) x * deriv (deriv (intervalSineMode a b k)) x := by
        have h := integral_mul_deriv_eq_neg_of_bc a b hφ1 hs2 (by rw [ha0, hb0]; ring); linarith
      have hibp2 := integral_mul_deriv_eq_neg_of_bc a b hdφ1 hs1
        (by rw [intervalSineMode_left, intervalSineMode_right]; ring)
      rw [real_inner_comm, ← (intervalSineHilbertBasis hab).repr_apply_apply,
        intervalSineHilbertBasis_repr_eq_intervalIntegral,
        intervalSineHilbertBasis_repr_eq_intervalIntegral]
      have h_g : ∫ x in a..b, intervalSineMode a b k x * g x =
          -∫ x in a..b, deriv (deriv (φ : ℝ → ℝ)) x * intervalSineMode a b k x := by
        rw [← intervalIntegral.integral_neg, intervalIntegral_eq_setIntegral_Ioo hab.le,
          intervalIntegral_eq_setIntegral_Ioo hab.le]
        exact integral_congr_ae (hmem_d2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
      have h_u : ∫ x in a..b, intervalSineMode a b k x * W1p.value u x =
          ∫ x in a..b, (φ : ℝ → ℝ) x * intervalSineMode a b k x := by
        rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
        exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume)
          (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) φ).mono fun x hx ↦ by
            dsimp only; rw [hx, mul_comm])
      rw [h_g, h_u, ← hibp2, hibp1, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ by
        rw [deriv_deriv_intervalSineMode]; ring)
  have hsum := (intervalSineHilbertBasis hab).hasSum_inner_mul_inner g (W1p.value u)
  rw [← hgu] at hsum; exact hsum.congr_fun fun k ↦ by
    rw [hcoef k, ← (intervalSineHilbertBasis hab).repr_apply_apply, sq]; ring

/-- **Parseval `H² ∩ H¹₀` series identity** for `w ∈ W^{2,2}(a, b)`. -/
theorem hasSum_intervalSineEigenvalue_sq_mul_repr_sq {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    HasSum (fun k ↦ intervalSineEigenvalue a b k ^ 2 *
        ((intervalSineHilbertBasis hab).repr (Wkp.value 2 w) k) ^ 2)
      (‖Wkp.iteratedGradient 1 w‖ ^ 2) :=
  hasSum_parseval_sq_derivW1pL (intervalSineHilbertBasis hab) w (intervalSineEigenvalue a b)
    (intervalSineHilbertBasis_repr_gradient_derivW1pL hab w hw0)

/-! ### Finite-dimensional Galerkin constructors, norms, stability, and convergence -/

/-- Finite-dimensional Dirichlet Galerkin function `∑ k : Fin n, c k * intervalSineMode a b k x`. -/
@[expose] def intervalSineGalerkinFun (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin n, c k * intervalSineMode a b k x
theorem intervalSineGalerkinFun_def (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    intervalSineGalerkinFun a b c = fun x ↦ ∑ k : Fin n, c k * intervalSineMode a b k x := rfl
@[simp, grind =] theorem intervalSineGalerkinFun_apply (a b : ℝ) {n : ℕ} (c : Fin n → ℝ)
    (x : ℝ) : intervalSineGalerkinFun a b c x = ∑ k : Fin n, c k * intervalSineMode a b k x := rfl
theorem contDiff_intervalSineGalerkinFun (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    ContDiff ℝ ⊤ (intervalSineGalerkinFun a b c) := by
  rw [intervalSineGalerkinFun_def]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_intervalSineMode a b k)
theorem intervalSineGalerkinFun_left (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    intervalSineGalerkinFun a b c a = 0 := by
  rw [intervalSineGalerkinFun_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [intervalSineMode_left, mul_zero]
theorem intervalSineGalerkinFun_right (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    intervalSineGalerkinFun a b c b = 0 := by
  rw [intervalSineGalerkinFun_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [intervalSineMode_right, mul_zero]
theorem deriv_intervalSineGalerkinFun (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    deriv (intervalSineGalerkinFun a b c) x =
      ∑ k : Fin n, c k * deriv (intervalSineMode a b k) x := by
  have hd : ∀ k : Fin n, DifferentiableAt ℝ (fun t ↦ c k * intervalSineMode a b k t) x :=
    fun k ↦ ((contDiff_intervalSineMode a b k).differentiable (by simp) x).const_mul (c k)
  rw [intervalSineGalerkinFun_def, deriv_fun_sum fun k _ ↦ hd k]
  exact Finset.sum_congr rfl fun k _ ↦
    deriv_const_mul (c k) ((contDiff_intervalSineMode a b k).differentiable (by simp) x)
theorem deriv_deriv_intervalSineGalerkinFun (a b : ℝ) {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    deriv (deriv (intervalSineGalerkinFun a b c)) x =
      -∑ k : Fin n, (intervalSineEigenvalue a b k * c k) * intervalSineMode a b k x := by
  rw [show deriv (intervalSineGalerkinFun a b c) = fun t ↦ ∑ k : Fin n, c k *
      deriv (intervalSineMode a b k) t from funext (deriv_intervalSineGalerkinFun a b c)]
  have hd : ∀ k : Fin n, DifferentiableAt ℝ (deriv (intervalSineMode a b k)) x := fun k ↦
    ((contDiff_intervalSineMode a b k).of_le
      (by exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ⊤)).deriv'.differentiable one_ne_zero x
  rw [deriv_fun_sum fun k _ ↦ (hd k).const_mul (c k), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [deriv_const_mul (c k) (hd k), deriv_deriv_intervalSineMode]; ring
/-- Finite-dimensional Dirichlet Galerkin lift in `W^{1,2}_0(a, b)`. -/
@[expose] def intervalSineGalerkinW1p0 {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ∑ k : Fin n, c k • intervalSineW1p0 hab k
theorem intervalSineGalerkinW1p0_def {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    intervalSineGalerkinW1p0 hab c = ∑ k : Fin n, c k • intervalSineW1p0 hab k := rfl
/-- Finite-dimensional Dirichlet Galerkin lift in `W^{2,2}(a, b)`. -/
@[expose] def intervalSineGalerkinWkpTwo {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := ∑ k : Fin n, c k • intervalSineWkpTwo hab k
theorem intervalSineGalerkinWkpTwo_def {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    intervalSineGalerkinWkpTwo hab c = ∑ k : Fin n, c k • intervalSineWkpTwo hab k := rfl
@[simp] theorem lowerOrder_intervalSineGalerkinWkpTwo {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) : Wkp.lowerOrder 1 (intervalSineGalerkinWkpTwo hab c) =
      (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
  rw [← Wkp.firstOrder_one (intervalSineGalerkinWkpTwo hab c), intervalSineGalerkinWkpTwo_def,
    intervalSineGalerkinW1p0_def, ← Wkp.firstOrderL_apply, map_sum]; push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, Wkp.firstOrderL_apply, Wkp.firstOrder_one, coe_intervalSineW1p0]
theorem value_intervalSineGalerkinW1p0_ae {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    (W1p.value (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] intervalSineGalerkinFun a b c := by
  have hval : (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      ∑ k : Fin n, c k • (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    rw [intervalSineGalerkinW1p0_def]; push_cast; rfl
  rw [hval]
  filter_upwards [W1p.value_finsetSum_ae Finset.univ
        (fun k : Fin n ↦ c k • (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun k _ ↦
        (W1p.value_smul_ae (c k)
          (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).trans
          ((value_intervalSineW1p0_ae hab k).const_smul (c k))] with x hsum hk
  rw [hsum, intervalSineGalerkinFun_apply]; exact Finset.sum_congr rfl fun k hkm ↦ hk k hkm
theorem gradient_intervalSineGalerkinW1p0_ae {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    (W1p.gradient (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] deriv (intervalSineGalerkinFun a b c) := by
  have hgrad : W1p.gradient (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      ∑ k : Fin n, c k •
        W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    rw [intervalSineGalerkinW1p0_def]; push_cast
    simp only [map_sum, map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin n ↦ c k •
          W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun k _ ↦
        (Lp.coeFn_smul (c k)
          (W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))).trans
          ((gradient_intervalSineW1p0_ae hab k).const_smul (c k))] with x hsum hk
  rw [hgrad, hsum, deriv_intervalSineGalerkinFun]; exact Finset.sum_congr rfl fun k hkm ↦ hk k hkm
private lemma gradient_derivW1pL_intervalSineGalerkinWkpTwo {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    W1p.gradient (Wkp.derivW1pL a b 2 (intervalSineGalerkinWkpTwo hab c)) =
      ∑ k : Fin n, (-intervalSineEigenvalue a b k * c k) • intervalSineHilbertBasis hab k := by
  rw [intervalSineGalerkinWkpTwo_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, map_smul]
  have hk_eq : W1p.gradient (Wkp.derivW1pL a b 2 (intervalSineWkpTwo hab k)) =
      (-intervalSineEigenvalue a b k) • intervalSineHilbertBasis hab k := by
    apply Lp.ext
    filter_upwards [Wkp.gradient_derivW1pL_ae (intervalSineWkpTwo hab k),
      iteratedGradient_intervalSineWkpTwo_ae hab k,
      Lp.coeFn_smul (-intervalSineEigenvalue a b k) (intervalSineHilbertBasis hab k),
      coeFn_intervalSineHilbertBasis hab k] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  rw [hk_eq, smul_smul, mul_comm (c k)]
theorem iteratedGradient_intervalSineGalerkinWkpTwo_ae {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    (fun x ↦ Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab c) x 1)
        =ᵐ[volume.restrict (Ioo a b)] deriv (deriv (intervalSineGalerkinFun a b c)) := by
  filter_upwards [Wkp.gradient_derivW1pL_ae (intervalSineGalerkinWkpTwo hab c),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun k : Fin n ↦ (-intervalSineEigenvalue a b k * c k) • intervalSineHilbertBasis hab k),
    (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun k _ ↦
      (Lp.coeFn_smul (-intervalSineEigenvalue a b k * c k) (intervalSineHilbertBasis hab k)).trans
        ((coeFn_intervalSineHilbertBasis hab k).const_smul _)] with x h1 h2 hk
  rw [← h1, gradient_derivW1pL_intervalSineGalerkinWkpTwo, h2, deriv_deriv_intervalSineGalerkinFun,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hkm ↦ by
    rw [hk k hkm]; change (-intervalSineEigenvalue a b k * c k) * _ = _; ring
private lemma inner_intervalSineHilbertBasis_fin {a b : ℝ} (hab : a < b) {n : ℕ} (j k : Fin n) :
    ⟪intervalSineHilbertBasis hab j, intervalSineHilbertBasis hab k⟫_ℝ =
      if j = k then 1 else 0 := by
  rw [(orthonormal_iff_ite.1 (intervalSineHilbertBasis hab).orthonormal) j k]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Fin.val_injective.ne hjk, hjk]
/-- **Exact `L²` Pythagoras identity** for `TauCeti.PDE.intervalSineGalerkinW1p0`. -/
theorem norm_value_intervalSineGalerkinW1p0_sq {a b : ℝ} (hab : a < b) {n : ℕ} (c : Fin n → ℝ) :
    ‖W1p0.valueL (intervalSineGalerkinW1p0 hab c)‖ ^ 2 = ∑ k : Fin n, c k ^ 2 := by
  have hval : W1p0.valueL (intervalSineGalerkinW1p0 hab c) =
      ∑ k : Fin n, c k • intervalSineHilbertBasis hab k := by
    rw [intervalSineGalerkinW1p0_def, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, valueL_intervalSineW1p0]
  rw [hval]; simpa using norm_sq_sum_smul_eq c (fun k : Fin n ↦ intervalSineHilbertBasis hab k)
    (fun _ ↦ 1) (inner_intervalSineHilbertBasis_fin hab)
/-- **Exact `H¹` gradient Pythagoras identity** for `TauCeti.PDE.intervalSineGalerkinW1p0`. -/
theorem norm_gradient_intervalSineGalerkinW1p0_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    ‖W1p.gradient (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 =
      ∑ k : Fin n, intervalSineEigenvalue a b k * c k ^ 2 := by
  have hgrad : W1p.gradient (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      ∑ k : Fin n, c k •
        W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    rw [intervalSineGalerkinW1p0_def]; push_cast
    simp only [map_sum, map_smul]
  rw [hgrad]; exact norm_sq_sum_smul_eq c
    (fun k : Fin n ↦ W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
    (fun k : Fin n ↦ intervalSineEigenvalue a b k) fun j k ↦ by
      rw [inner_gradient_intervalSineW1p0, valueL_intervalSineW1p0, valueL_intervalSineW1p0,
        inner_intervalSineHilbertBasis_fin hab j k]; split_ifs <;> simp
/-- **Exact `H²` second-derivative Pythagoras identity** for
`TauCeti.PDE.intervalSineGalerkinWkpTwo`. -/
theorem norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab c)‖ ^ 2 =
      ∑ k : Fin n, intervalSineEigenvalue a b k ^ 2 * c k ^ 2 := by
  rw [← norm_gradient_derivW1pL_eq_norm_iteratedGradient,
    gradient_derivW1pL_intervalSineGalerkinWkpTwo,
    norm_sq_sum_smul_eq (fun k : Fin n ↦ -intervalSineEigenvalue a b k * c k)
      (fun k : Fin n ↦ intervalSineHilbertBasis hab k) (fun _ ↦ 1)
      (inner_intervalSineHilbertBasis_fin hab)]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem intervalIntegral_intervalSineGalerkinFun_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) : ∫ x in a..b, intervalSineGalerkinFun a b c x ^ 2 = ∑ k : Fin n, c k ^ 2 := by
  rw [← norm_value_intervalSineGalerkinW1p0_sq hab c]
  exact setIntegral_sq_eq_norm_sq hab.le (W1p0.valueL (intervalSineGalerkinW1p0 hab c))
    (by rw [W1p0.valueL_apply]; exact value_intervalSineGalerkinW1p0_ae hab c)
theorem intervalIntegral_deriv_intervalSineGalerkinFun_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    ∫ x in a..b, deriv (intervalSineGalerkinFun a b c) x ^ 2 =
      ∑ k : Fin n, intervalSineEigenvalue a b k * c k ^ 2 := by
  rw [← norm_gradient_intervalSineGalerkinW1p0_sq hab c]
  exact setIntegral_sq_eq_norm_sq hab.le
    (W1p.gradient (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
    (gradient_intervalSineGalerkinW1p0_ae hab c)
theorem intervalIntegral_deriv_deriv_intervalSineGalerkinFun_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (c : Fin n → ℝ) :
    ∫ x in a..b, deriv (deriv (intervalSineGalerkinFun a b c)) x ^ 2 =
      ∑ k : Fin n, intervalSineEigenvalue a b k ^ 2 * c k ^ 2 := by
  rw [← norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq hab c,
    ← norm_gradient_derivW1pL_eq_norm_iteratedGradient]
  refine setIntegral_sq_eq_norm_sq hab.le
    (W1p.gradient (Wkp.derivW1pL a b 2 (intervalSineGalerkinWkpTwo hab c))) ?_
  filter_upwards [Wkp.gradient_derivW1pL_ae (intervalSineGalerkinWkpTwo hab c),
    iteratedGradient_intervalSineGalerkinWkpTwo_ae hab c] with x h1 h2; exact h1.trans h2
/-- The $k$-th Dirichlet Fourier sine projection coefficient `⟪e_k, f⟫_{L²}`. -/
@[expose] def intervalSineProjCoeff {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (k : ℕ) : ℝ :=
  (intervalSineHilbertBasis hab).repr f k
theorem intervalSineProjCoeff_def {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (k : ℕ) :
    intervalSineProjCoeff hab f k = (intervalSineHilbertBasis hab).repr f k := rfl
@[simp, grind =] theorem intervalSineProjCoeff_apply {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (k : ℕ) :
    intervalSineProjCoeff hab f k = (intervalSineHilbertBasis hab).repr f k := rfl
/-- **$L^2$ Bessel stability** for the truncated Dirichlet Fourier sine projection. -/
theorem sum_intervalSineProjCoeff_sq_le {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (n : ℕ) :
    ∑ k : Fin n, intervalSineProjCoeff hab f k ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ intervalSineProjCoeff hab f k ^ 2) n]
  have hsum : HasSum (fun k ↦ intervalSineProjCoeff hab f k ^ 2) (‖f‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine ((intervalSineHilbertBasis hab).hasSum_inner_mul_inner f f).congr_fun fun k ↦ ?_
    have h1 : ⟪f, intervalSineHilbertBasis hab k⟫_ℝ = (intervalSineHilbertBasis hab).repr f k := by
      rw [real_inner_comm, (intervalSineHilbertBasis hab).repr_apply_apply]
    have h2 : ⟪intervalSineHilbertBasis hab k, f⟫_ℝ = (intervalSineHilbertBasis hab).repr f k :=
      ((intervalSineHilbertBasis hab).repr_apply_apply f k).symm
    rw [h1, h2, intervalSineProjCoeff_apply, sq]
  exact sum_le_hasSum (Finset.range n) (fun _ _ ↦ sq_nonneg _) hsum
private lemma norm_gradient_sub_galerkin_sq {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ k : Fin n, c k = (intervalSineHilbertBasis hab).repr
      (W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) k) :
    ‖W1p.gradient ((v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
        (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))‖ ^ 2 =
      ‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 -
        ∑ k : Fin n, intervalSineEigenvalue a b k * c k ^ 2 := by
  have hgrad_pn : W1p.gradient (intervalSineGalerkinW1p0 hab c :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      ∑ k : Fin n, c k • W1p.gradient (intervalSineW1p0 hab k :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    rw [intervalSineGalerkinW1p0_def]; push_cast
    simp only [map_sum, map_smul]
  have hcross : ⟪W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      W1p.gradient (intervalSineGalerkinW1p0 hab c :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ =
      ∑ k : Fin n, intervalSineEigenvalue a b k * c k ^ 2 := by
    rw [hgrad_pn, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm_vg : ⟪W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ =
        ⟪W1p.gradient (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
          W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ := real_inner_comm _ _
    have hcomm : ⟪intervalSineHilbertBasis hab k, W1p0.valueL v⟫_ℝ = c k := by
      rw [hc k, W1p0.valueL_apply, (intervalSineHilbertBasis hab).repr_apply_apply]
    rw [real_inner_smul_right, hcomm_vg, inner_gradient_intervalSineW1p0,
      valueL_intervalSineW1p0, hcomm]; ring
  have hpn_sq := norm_gradient_intervalSineGalerkinW1p0_sq hab c
  rw [map_sub, norm_sub_sq_real]; linarith [hcross, hpn_sq]
/-- **$H^1_0$ Bessel stability** for the truncated Dirichlet Fourier sine projection. -/
theorem sum_intervalSineEigenvalue_mul_projCoeff_sq_le {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (n : ℕ) :
    ∑ k : Fin n, intervalSineEigenvalue a b k *
        intervalSineProjCoeff hab (W1p0.valueL v) k ^ 2 ≤
      ‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
  let c : Fin n → ℝ := fun k ↦ intervalSineProjCoeff hab (W1p0.valueL v) k
  have hc : ∀ k : Fin n, c k = (intervalSineHilbertBasis hab).repr
      (W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) k := fun k ↦ by
    dsimp only [c]; rw [intervalSineProjCoeff_apply, W1p0.valueL_apply]
  have hnn := sq_nonneg ‖W1p.gradient ((v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
    (intervalSineGalerkinW1p0 hab c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))‖
  rw [norm_gradient_sub_galerkin_sq hab v c hc] at hnn; exact sub_nonneg.1 (by linarith)
/-- **$H^2 \cap H^1_0$ Bessel stability** for the truncated Dirichlet Fourier sine projection. -/
theorem sum_intervalSineEigenvalue_sq_mul_projCoeff_sq_le {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (n : ℕ) :
    ∑ k : Fin n, intervalSineEigenvalue a b k ^ 2 *
        intervalSineProjCoeff hab (Wkp.value 2 w) k ^ 2 ≤
      ‖Wkp.iteratedGradient 1 w‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ intervalSineEigenvalue a b k ^ 2 * intervalSineProjCoeff hab (Wkp.value 2 w) k ^ 2) n]
  exact sum_le_hasSum (Finset.range n) (fun _ _ ↦ by positivity)
    (hasSum_intervalSineEigenvalue_sq_mul_repr_sq hab w hw0)
/-- Simultaneous `W^{1,2}_0(a, b)` norm stability of the truncated Dirichlet sine projection. -/
theorem norm_intervalSineGalerkinW1p0_projCoeff_le {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (n : ℕ) :
    ‖intervalSineGalerkinW1p0 hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL v) k)‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  let p := intervalSineGalerkinW1p0 hab
    (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL v) k)
  change ‖(p : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
    ‖(v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← W1p0.valueL_apply, ← W1p0.valueL_apply,
    norm_value_intervalSineGalerkinW1p0_sq, norm_gradient_intervalSineGalerkinW1p0_sq]
  exact add_le_add (sum_intervalSineProjCoeff_sq_le hab (W1p0.valueL v) n)
    (sum_intervalSineEigenvalue_mul_projCoeff_sq_le hab v n)
/-- Simultaneous `W^{2,2}(a, b)` norm stability of the truncated Dirichlet sine projection. -/
theorem norm_intervalSineGalerkinWkpTwo_projCoeff_le {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (n : ℕ) :
    ‖intervalSineGalerkinWkpTwo hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (Wkp.value 2 w) k)‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  let q := intervalSineGalerkinWkpTwo hab
    (fun k : Fin n ↦ intervalSineProjCoeff hab (Wkp.value 2 w) k)
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 q,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w,
    lowerOrder_intervalSineGalerkinWkpTwo, norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq]
  have h1 := norm_intervalSineGalerkinW1p0_projCoeff_le hab ⟨Wkp.lowerOrder 1 w, hw0⟩ n
  have h1sq : ‖(intervalSineGalerkinW1p0 hab
      (fun k : Fin n ↦ intervalSineProjCoeff hab (Wkp.value 2 w) k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ ‖Wkp.lowerOrder 1 w‖ ^ 2 := by
    rw [W1p0.valueL_apply, Wkp.value_lowerOrder_one] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h1
  exact add_le_add h1sq (sum_intervalSineEigenvalue_sq_mul_projCoeff_sq_le hab w hw0 n)

private lemma tendsto_proj_w1p_of_hasSum_grad {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hsum : HasSum (fun k ↦ intervalSineEigenvalue a b k * ((intervalSineHilbertBasis hab).repr
        (W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) k) ^ 2)
      (‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2)) :
    Tendsto (fun n ↦ (intervalSineGalerkinW1p0 hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL v) k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      atTop (𝓝 (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
  let c : ℕ → ℝ := fun k ↦
    (intervalSineHilbertBasis hab).repr (W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) k
  have hc_eq : ∀ n, (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL v) k) =
      (fun k : Fin n ↦ c k) := fun n ↦ funext fun k ↦ by
    dsimp only [c]; rw [intervalSineProjCoeff_apply, W1p0.valueL_apply]
  suffices hmain : Tendsto (fun n ↦ (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) atTop (𝓝 (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) by
    exact hmain.congr fun n ↦ by rw [hc_eq n]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  suffices hsq : Tendsto (fun n ↦ ‖(intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
      (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2) atTop (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hval_lim : Tendsto (fun n ↦ ‖W1p.value (intervalSineGalerkinW1p0 hab
      (fun k : Fin n ↦ c k) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
      W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2) atTop (𝓝 0) := by
    have hrep := ((intervalSineHilbertBasis hab).hasSum_repr
      (W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))).tendsto_sum_nat
    rw [tendsto_iff_norm_sub_tendsto_zero] at hrep
    have hpow := (continuous_pow 2).continuousAt.tendsto.comp hrep
    rw [Function.comp_def, zero_pow two_ne_zero] at hpow; refine hpow.congr fun n ↦ ?_
    have hval_eq : W1p.value (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
        ∑ k ∈ Finset.range n, c k • intervalSineHilbertBasis hab k := by
      rw [← W1p0.valueL_apply, intervalSineGalerkinW1p0_def, map_sum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ c k • intervalSineHilbertBasis hab k) n]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, valueL_intervalSineW1p0]
    rw [hval_eq]
  have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient ((intervalSineGalerkinW1p0 hab
      (fun k : Fin n ↦ c k) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
      (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ ‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 -
        ∑ k ∈ Finset.range n, intervalSineEigenvalue a b k * c k ^ 2) atTop (𝓝 0) := by
      have h0 : ‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 -
          ‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 = 0 := sub_self _
      rw [← h0]; exact tendsto_const_nhds.sub hsum.tendsto_sum_nat
    refine hsub.congr fun n ↦ ?_
    have hneg : W1p.gradient ((intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) - (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
        -W1p.gradient ((v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
          (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
            W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
      rw [← neg_sub (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), map_neg]
    rw [hneg, norm_neg, norm_gradient_sub_galerkin_sq hab v (fun k : Fin n ↦ c k) (fun _ ↦ rfl),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ intervalSineEigenvalue a b k * c k ^ 2) n]
  have hlim := hval_lim.add hgrad_lim; rw [zero_add] at hlim; refine hlim.congr fun n ↦ ?_
  have hns := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    ((intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) - (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
  have hval_sub : W1p.value ((intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) - (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
      W1p.value (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ c k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) -
      W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    map_sub _ _ _
  rw [hns, hval_sub]
/-- **`H¹₀(a, b)` convergence of truncated Dirichlet sine projections** as `n → ∞`. -/
theorem tendsto_intervalSineGalerkinW1p0_projCoeff {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : Tendsto (fun n ↦ intervalSineGalerkinW1p0 hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL v) k)) atTop (𝓝 v) := by
  rw [tendsto_subtype_rng]
  let P : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    fun n u ↦ ∑ k ∈ Finset.range n, (intervalSineHilbertBasis hab).repr (W1p.value u) k •
      (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hP_eq : ∀ n (w : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      P n (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = (intervalSineGalerkinW1p0 hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (W1p0.valueL w) k) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := fun n w ↦ by
    dsimp only [P]; rw [intervalSineGalerkinW1p0_def]; push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      (intervalSineHilbertBasis hab).repr (W1p.value (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) k •
        (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalSineProjCoeff_apply, W1p0.valueL_apply]
  have hP_lin : ∀ n u₁ u₂, P n (u₁ - u₂) = P n u₁ - P n u₂ := fun n u₁ u₂ ↦ by
    dsimp only [P]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sub, map_sub, FunLike.coe_sub, Pi.sub_apply]
    exact sub_smul (R := ℝ) (M := W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      ((intervalSineHilbertBasis hab).repr (W1p.value u₁) k)
      ((intervalSineHilbertBasis hab).repr (W1p.value u₂) k)
      (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  let S : Set (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    {u | u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧ Tendsto (fun n ↦ P n u) atTop (𝓝 u)}
  have hS_closed : IsClosed S := by
    rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun u hu ↦ ?_) subset_closure
    rw [Metric.mem_closure_iff] at hu
    have hu_mem : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
      have hcl := (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).isClosed.closure_eq
      change u ∈ (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :
          Set (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      rw [← hcl, Metric.mem_closure_iff]
      exact fun ε hε ↦ let ⟨y, hy, hyu⟩ := hu ε hε; ⟨y, hy.1, hyu⟩
    refine ⟨hu_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨y, hy, hyu⟩ := hu (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy.2 (ε / 3) (by positivity); refine ⟨N, fun n hn ↦ ?_⟩
    have hP_lip : ‖P n u - P n y‖ ≤ ‖u - y‖ := by
      rw [← hP_lin n u y, hP_eq n ⟨u - y,
        (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).sub_mem hu_mem hy.1⟩]
      exact norm_intervalSineGalerkinW1p0_projCoeff_le hab
        ⟨u - y, (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).sub_mem hu_mem hy.1⟩ n
    calc dist (P n u) u ≤ dist (P n u) (P n y) + dist (P n y) y + dist y u := by
          linarith [dist_triangle (P n u) (P n y) y, dist_triangle (P n u) y u]
      _ = ‖P n u - P n y‖ + dist (P n y) y + dist u y := by rw [dist_eq_norm, dist_comm y u]
      _ ≤ ‖u - y‖ + dist (P n y) y + dist u y := by linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [← dist_eq_norm]; linarith [hN n hn]
      _ = ε := by ring
  have h_in_S : (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∈ S :=
    w1p0Submodule_subset_of_isClosed hS_closed (fun φ ↦ by
      refine ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, ?_⟩
      let wφ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
        ⟨W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
          W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      exact (tendsto_proj_w1p_of_hasSum_grad hab wφ
        (hasSum_intervalSineEigenvalue_mul_repr_sq_testFun hab φ)).congr
          fun n ↦ (hP_eq n wφ).symm) v.property
  exact h_in_S.2.congr fun n ↦ hP_eq n v
/-- **Parseval `H¹₀` gradient series identity** for `v ∈ W^{1,2}_0(a, b)`. -/
theorem hasSum_intervalSineEigenvalue_mul_repr_sq {a b : ℝ} (hab : a < b)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    HasSum (fun k ↦ intervalSineEigenvalue a b k *
        ((intervalSineHilbertBasis hab).repr (W1p0.valueL v) k) ^ 2)
      (‖W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    mul_nonneg (intervalSineEigenvalue_nonneg a b k) (sq_nonneg _))]
  have hconv := tendsto_subtype_rng.1 (tendsto_intervalSineGalerkinW1p0_projCoeff hab v)
  have hgrad := (W1p.gradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (p := 2)).continuous.continuousAt.tendsto.comp hconv
  have hnorm := ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp hgrad
  dsimp only [Function.comp_def] at hnorm
  refine hnorm.congr fun n ↦ ?_
  rw [norm_gradient_intervalSineGalerkinW1p0_sq]
  simp only [intervalSineProjCoeff_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ intervalSineEigenvalue a b k *
    ((intervalSineHilbertBasis hab).repr (W1p0.valueL v) k) ^ 2) n
/-- **`H² ∩ H¹₀` convergence of truncated Dirichlet sine projections** in `W^{2,2}(a, b)`. -/
theorem tendsto_intervalSineGalerkinWkpTwo_projCoeff {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    Tendsto (fun n ↦ intervalSineGalerkinWkpTwo hab
        (fun k : Fin n ↦ intervalSineProjCoeff hab (Wkp.value 2 w) k)) atTop (𝓝 w) := by
  rw [Wkp.tendsto_iff_lowerOrder_iteratedGradient 1]; constructor
  · have h1 := (continuous_subtypeVal (p := fun x : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
        x ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).continuousAt.tendsto.comp
      (tendsto_intervalSineGalerkinW1p0_projCoeff hab ⟨Wkp.lowerOrder 1 w, hw0⟩)
    refine h1.congr fun n ↦ ?_
    change (intervalSineGalerkinW1p0 hab (fun k : Fin n ↦ intervalSineProjCoeff hab
        (W1p0.valueL ⟨Wkp.lowerOrder 1 w, hw0⟩) k) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = _
    rw [W1p0.valueL_apply, Wkp.value_lowerOrder_one, ← lowerOrder_intervalSineGalerkinWkpTwo]
  · let g : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (Wkp.derivW1pL a b 2 w)
    have hg := ((intervalSineHilbertBasis hab).hasSum_repr g).tendsto_sum_nat
    rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢; refine hg.congr fun n ↦ ?_
    let qn := intervalSineGalerkinWkpTwo hab
      (fun k : Fin n ↦ intervalSineProjCoeff hab (Wkp.value 2 w) k)
    have hdiff : W1p.gradient (Wkp.derivW1pL a b 2 (qn - w)) =
        (∑ k ∈ Finset.range n,
          (intervalSineHilbertBasis hab).repr g k • intervalSineHilbertBasis hab k) - g := by
      have hlin : W1p.gradient (Wkp.derivW1pL a b 2 (qn - w)) =
          W1p.gradient (Wkp.derivW1pL a b 2 qn) - g := by
        dsimp only [g]
        rw [map_sub, map_sub]
      rw [hlin]; congr 1; dsimp only [qn]
      rw [gradient_derivW1pL_intervalSineGalerkinWkpTwo, ← Fin.sum_univ_eq_sum_range
        (fun k ↦ (intervalSineHilbertBasis hab).repr g k • intervalSineHilbertBasis hab k) n]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalSineHilbertBasis_repr_gradient_derivW1pL hab w hw0 k,
          intervalSineProjCoeff_apply]
    have hnorm : ‖Wkp.iteratedGradient 1 qn - Wkp.iteratedGradient 1 w‖ =
        ‖Wkp.iteratedGradient 1 (qn - w)‖ := by
      rw [← Wkp.iteratedGradientL_apply 1 qn, ← Wkp.iteratedGradientL_apply 1 w, ← map_sub,
        Wkp.iteratedGradientL_apply]
    change ‖∑ k ∈ Finset.range n, (intervalSineHilbertBasis hab).repr g k •
        intervalSineHilbertBasis hab k - g‖ = ‖Wkp.iteratedGradient 1 qn - Wkp.iteratedGradient 1 w‖
    rw [hnorm, ← norm_gradient_derivW1pL_eq_norm_iteratedGradient, hdiff]
end SineModes

/-! ### Part 3: Nontrivial witnesses on `(0, π)` -/

section Witnesses

/-- **Eigenvalue witness (Neumann):** `intervalCosineEigenvalue 0 π 1 = 1`. -/
theorem intervalCosineEigenvalue_zero_pi_one : intervalCosineEigenvalue 0 π 1 = 1 := by
  rw [intervalCosineEigenvalue_def]; simp [Real.pi_ne_zero]
/-- **Eigenvalue witness (Dirichlet):** `intervalSineEigenvalue 0 π 0 = 1`. -/
theorem intervalSineEigenvalue_zero_pi_zero : intervalSineEigenvalue 0 π 0 = 1 := by
  rw [intervalSineEigenvalue_def]; simp [Real.pi_ne_zero]
/-- **Non-Dirichlet witness (pointwise):** `intervalCosineMode 0 π 0 0 ≠ 0`. -/
theorem intervalCosineMode_zero_pi_zero_at_zero_ne_zero : intervalCosineMode 0 π 0 0 ≠ 0 := by
  rw [intervalCosineMode_zero, sub_zero]; exact (Real.sqrt_pos.2 (div_pos one_pos Real.pi_pos)).ne'
/-- **Non-Dirichlet witness (Sobolev):** `intervalCosineW1p Real.pi_pos 0` is not in `W^{1,2}_0`. -/
theorem intervalCosineW1p_zero_pi_zero_notMem_w1p0Submodule :
    intervalCosineW1p Real.pi_pos 0 ∉ w1p0Submodule volume ⟨Ioo 0 π, isOpen_Ioo⟩ 2 := by
  intro hmem; have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos hmem
  rw [W1p.intervalTraceL_apply] at htr
  have hfst : W1p.intervalRepresentativeL Real.pi_pos (intervalCosineW1p Real.pi_pos 0)
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 := congrArg Prod.fst htr
  rw [intervalRepresentativeL_eq_on_Icc Real.pi_pos _
    (contDiff_intervalCosineMode 0 π 0).continuous (value_intervalCosineW1p_ae Real.pi_pos 0)]
    at hfst
  exact intervalCosineMode_zero_pi_zero_at_zero_ne_zero hfst
/-- **Non-Neumann witness (pointwise):** `deriv (intervalSineMode 0 π 0) 0 ≠ 0`. -/
theorem deriv_intervalSineMode_zero_pi_zero_at_zero_ne_zero :
    deriv (intervalSineMode 0 π 0) 0 ≠ 0 := by
  rw [deriv_intervalSineMode]; simp only [Nat.zero_add, Nat.cast_one, one_mul, sub_zero,
    div_self Real.pi_ne_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  exact (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)).ne'
/-- **Non-Neumann witness (Sobolev):** nonzero derivative trace of `intervalSineWkpTwo` at `0`. -/
theorem derivIntervalRepresentativeL_intervalSineWkpTwo_zero_pi_zero_ne_zero :
    Wkp.derivIntervalRepresentativeL Real.pi_pos (intervalSineWkpTwo Real.pi_pos 0)
        ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ ≠ 0 := by
  have hcont : Continuous (deriv (intervalSineMode 0 π 0)) :=
    (contDiff_intervalSineMode 0 π 0).continuous_deriv (by simp)
  rw [derivIntervalRepresentativeL_eq_on_Icc Real.pi_pos _ hcont
    (gradient_intervalSineW1p0_ae Real.pi_pos 0)]
  exact deriv_intervalSineMode_zero_pi_zero_at_zero_ne_zero
end Witnesses
end TauCeti.PDE
end
