module

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Classical Entire Paley–Wiener Space and Reproducing Kernel Hilbert Space

An entire function $f : \mathbb{C} \to \mathbb{C}$ is of *exponential type*
(`Complex.HasExponentialType`) if $|f(z)| \le A e^{B|z|}$ for some $A, B > 0$, with *exponential
type* (`Complex.expGrowthType`) equal to the infimum of all such $B > 0$; for $\sigma \ge 0$, $f$
has *exponential type at most $\sigma$* (`Complex.HasExponentialTypeLE`) iff for every
$\varepsilon > 0$ there exists $A > 0$ with $|f(z)| \le A e^{(\sigma + \varepsilon)|z|}$.

The classical Paley–Wiener theorem identifies $B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace`), the
Hilbert space of entire functions of exponential type at most $\sigma$ whose real restrictions lie
in $L^2(\mathbb{R}, \mathbb{C})$, with $L^2([-\sigma, \sigma], \mathbb{C})$ via
$f(z) = (2\pi)^{-1/2} \int_{-\sigma}^\sigma F(t)\,e^{i z t}\,\mathrm{d}t$, making $B^2_\sigma$ a
separable RKHS with sinc kernels $k_w(z) = (\sigma / \pi)\,\mathrm{sinc}(\sigma(z - \bar w))$,
proved under standard Lean axioms.

## Main declarations

* `Complex.HasExponentialTypeLE`, `Complex.HasExponentialType`, `Complex.expGrowthType`,
  `Complex.hasExponentialTypeLE_iff_expGrowthType_le`, `Complex.expGrowthType_exp_mul`
* `Complex.norm_le_exp_mul_abs_im_of_hasExponentialTypeLE`,
  `Complex.norm_le_exp_mul_abs_im_of_memLp`, `Complex.exists_norm_le_exp_mul_abs_im_of_memLp`
* `MeasureTheory.isPaleyWiener_of_differentiable_hasExponentialTypeLE`,
  `MeasureTheory.Lp.hasExponentialTypeLE_paleyWienerExt`,
  `MeasureTheory.isPaleyWiener_iff_exists_entire_hasExponentialTypeLE`,
  `MeasureTheory.isPaleyWiener_iff_exists_entire_eq_of_continuous`
* `MeasureTheory.PaleyWienerSpace`, `MeasureTheory.PaleyWienerSpace.toLp`,
  `MeasureTheory.PaleyWienerSpace.toLp_injective`,
  `MeasureTheory.PaleyWienerSpace.paleyWienerFourierInv`,
  `MeasureTheory.PaleyWienerSpace.paleyWienerFourier`,
  `MeasureTheory.PaleyWienerSpace.apply_eq_integral_paleyWienerFourier`
* `MeasureTheory.PaleyWienerSpace.reproducingKernel`,
  `MeasureTheory.PaleyWienerSpace.reproducingKernel_apply`,
  `MeasureTheory.PaleyWienerSpace.reproducingKernel_apply_of_ne`,
  `MeasureTheory.PaleyWienerSpace.inner_reproducingKernel_left`,
  `MeasureTheory.PaleyWienerSpace.norm_eval_le`,
  `MeasureTheory.PaleyWienerSpace.orthonormal_shannonKernel`,
  `MeasureTheory.PaleyWienerSpace.exists_two_orthonormal_paleyWienerSpace`

## References

* Pham Viet Hai, Waleed Noor, Osmar Reis Severiano, *Cyclicity of composition operators on the
  Paley-Wiener spaces*, arXiv:2411.01339 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Real Set
open scoped ENNReal FourierTransform InnerProductSpace Interval Topology

/-! ### 1. Exponential Type of Complex Functions -/

namespace Complex

/-- `f : ℂ → ℂ` has *exponential type at most `σ`* if
`∀ ε > 0, ∃ A > 0, ∀ z, ‖f z‖ ≤ A * exp ((σ + ε) * ‖z‖)`. -/
def HasExponentialTypeLE (σ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp ((σ + ε) * ‖z‖)

theorem hasExponentialTypeLE_def (σ : ℝ) (f : ℂ → ℂ) :
    HasExponentialTypeLE σ f =
      (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp ((σ + ε) * ‖z‖)) := by
  unfold HasExponentialTypeLE; rfl

@[simp, grind =] theorem hasExponentialTypeLE_iff {σ : ℝ} {f : ℂ → ℂ} :
    HasExponentialTypeLE σ f ↔
      ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp ((σ + ε) * ‖z‖) := by
  unfold HasExponentialTypeLE; rfl

/-- `f : ℂ → ℂ` is *of exponential type* if `∃ A > 0, B > 0, ∀ z, ‖f z‖ ≤ A * exp (B * ‖z‖)`. -/
def HasExponentialType (f : ℂ → ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)

theorem hasExponentialType_def (f : ℂ → ℂ) :
    HasExponentialType f = (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) := by
  unfold HasExponentialType; rfl

@[simp, grind =] theorem hasExponentialType_iff {f : ℂ → ℂ} :
    HasExponentialType f ↔ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖) := by
  unfold HasExponentialType; rfl

/-- The *exponential type* of `f : ℂ → ℂ`, `sInf {B > 0 | ∃ A > 0, ∀ z, ‖f z‖ ≤ A exp(B ‖z‖)}`. -/
def expGrowthType (f : ℂ → ℂ) : ℝ :=
  sInf {B : ℝ | 0 < B ∧ ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)}

theorem expGrowthType_def (f : ℂ → ℂ) :
    expGrowthType f =
      sInf {B : ℝ | 0 < B ∧ ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)} := by
  unfold expGrowthType; rfl

private lemma bddBelow_expGrowthTypeSet (f : ℂ → ℂ) :
    BddBelow {B : ℝ | 0 < B ∧ ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)} :=
  ⟨0, fun _ hB ↦ hB.1.le⟩

/-- The exponential type of any function `f : ℂ → ℂ` is nonnegative. -/
theorem expGrowthType_nonneg (f : ℂ → ℂ) : 0 ≤ expGrowthType f := by
  rw [expGrowthType_def]; exact Real.sInf_nonneg fun _ hB ↦ hB.1.le

/-- Monotonicity of `HasExponentialTypeLE` in the exponent `σ`. -/
theorem HasExponentialTypeLE.mono {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) {f : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ₁ f) : HasExponentialTypeLE σ₂ f := fun ε hε ↦
  let ⟨A, hA, hb⟩ := hf ε hε; ⟨A, hA, fun z ↦ (hb z).trans (by gcongr)⟩

/-- Every function satisfying `HasExponentialTypeLE σ` for some `σ : ℝ` has exponential type. -/
theorem HasExponentialTypeLE.hasExponentialType {σ : ℝ} {f : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ f) : HasExponentialType f :=
  let ⟨A, hA, hb⟩ := hf (|σ| + 1) (by positivity)
  ⟨A, σ + (|σ| + 1), hA, by linarith [neg_abs_le σ], hb⟩

/-- A global bound `‖f z‖ ≤ A * exp (σ * ‖z‖)` implies `HasExponentialTypeLE σ f`. -/
theorem HasExponentialTypeLE.of_norm_le_exp {σ A : ℝ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (σ * ‖z‖)) : HasExponentialTypeLE σ f := fun ε hε ↦
  ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right A 1), fun z ↦ (h z).trans
    ((mul_le_mul_of_nonneg_right (le_max_left A 1) (Real.exp_nonneg _)).trans
      (by gcongr; linarith))⟩

/-- For `0 ≤ σ`, `‖f z‖ ≤ A * exp (σ * |z.im|)` implies `HasExponentialTypeLE σ f`. -/
theorem HasExponentialTypeLE.of_norm_le_exp_mul_abs_im {σ A : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (σ * |z.im|)) : HasExponentialTypeLE σ f := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 0)).trans (h 0)
  exact HasExponentialTypeLE.of_norm_le_exp fun z ↦ (h z).trans (by gcongr; exact abs_im_le_norm z)

/-- The zero function has exponential type at most `σ` for every `σ : ℝ`. -/
theorem hasExponentialTypeLE_zero (σ : ℝ) : HasExponentialTypeLE σ 0 := fun _ _ ↦
  ⟨1, zero_lt_one, fun _ ↦ by simp [Real.exp_nonneg]⟩

/-- Any constant function has exponential type at most `σ` whenever `0 ≤ σ`. -/
theorem hasExponentialTypeLE_const (c : ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasExponentialTypeLE σ (fun _ ↦ c) :=
  HasExponentialTypeLE.of_norm_le_exp (A := ‖c‖) fun z ↦ by
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ σ * ‖z‖))
      (norm_nonneg c)

/-- Closure of `HasExponentialTypeLE σ` under addition. -/
theorem HasExponentialTypeLE.add {σ : ℝ} {f g : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ f) (hg : HasExponentialTypeLE σ g) :
    HasExponentialTypeLE σ (f + g) := fun ε hε ↦
  let ⟨Af, hAf, hbf⟩ := hf ε hε; let ⟨Ag, hAg, hbg⟩ := hg ε hε
  ⟨Af + Ag, add_pos hAf hAg, fun z ↦
    (norm_add_le (f z) (g z)).trans ((add_le_add (hbf z) (hbg z)).trans_eq (add_mul _ _ _).symm)⟩

/-- Closure of `HasExponentialTypeLE σ` under negation. -/
theorem HasExponentialTypeLE.neg {σ : ℝ} {f : ℂ → ℂ} (hf : HasExponentialTypeLE σ f) :
    HasExponentialTypeLE σ (-f) := fun ε hε ↦
  let ⟨A, hA, hb⟩ := hf ε hε; ⟨A, hA, fun z ↦ by simpa using hb z⟩

/-- Closure of `HasExponentialTypeLE σ` under subtraction. -/
theorem HasExponentialTypeLE.sub {σ : ℝ} {f g : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ f) (hg : HasExponentialTypeLE σ g) :
    HasExponentialTypeLE σ (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Closure of `HasExponentialTypeLE σ` under complex scalar multiplication. -/
theorem HasExponentialTypeLE.smul {σ : ℝ} (c : ℂ) {f : ℂ → ℂ} (hf : HasExponentialTypeLE σ f) :
    HasExponentialTypeLE σ (c • f) := fun ε hε ↦
  let ⟨A, hA, hb⟩ := hf ε hε
  ⟨(‖c‖ + 1) * A, mul_pos (by positivity) hA, fun z ↦ (norm_smul c (f z)).le.trans
    ((mul_le_mul (by linarith) (hb z) (norm_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)⟩

/-- Pointwise multiplication adds exponential types. -/
theorem HasExponentialTypeLE.mul {σ₁ σ₂ : ℝ} {f g : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ₁ f) (hg : HasExponentialTypeLE σ₂ g) :
    HasExponentialTypeLE (σ₁ + σ₂) (f * g) := fun ε hε ↦
  let ⟨Af, hAf, hbf⟩ := hf (ε / 2) (half_pos hε); let ⟨Ag, hAg, hbg⟩ := hg (ε / 2) (half_pos hε)
  ⟨Af * Ag, mul_pos hAf hAg, fun z ↦ (norm_mul (f z) (g z)).le.trans
    ((mul_le_mul (hbf z) (hbg z) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring))⟩

/-- Closure of `HasExponentialTypeLE σ` under Schwarz reflection `z ↦ star (f (star z))`. -/
theorem HasExponentialTypeLE.conj_comp_conj {σ : ℝ} {f : ℂ → ℂ} (hf : HasExponentialTypeLE σ f) :
    HasExponentialTypeLE σ (fun z ↦ star (f (star z))) := fun ε hε ↦
  let ⟨A, hA, hb⟩ := hf ε hε; ⟨A, hA, fun z ↦ by simpa using hb (star z)⟩

/-- Affine composition law: if `0 ≤ σ` and `f` has type `≤ σ`, then `z ↦ f (a * z + b)` has
exponential type `≤ ‖a‖ * σ`. -/
theorem HasExponentialTypeLE.comp_affine {σ : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ}
    (hf : HasExponentialTypeLE σ f) (a b : ℂ) :
    HasExponentialTypeLE (‖a‖ * σ) (fun z ↦ f (a * z + b)) := fun ε hε ↦ by
  let δ : ℝ := ε / (‖a‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨A₀, hA₀, hb⟩ := hf δ hδ
  refine ⟨A₀ * Real.exp ((σ + δ) * ‖b‖), mul_pos hA₀ (Real.exp_pos _), fun z ↦ ?_⟩
  have haδ : ‖a‖ * δ ≤ ε := (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans_eq
    (mul_div_cancel₀ ε (by positivity))
  have hexp : (σ + δ) * ‖a * z + b‖ ≤ (‖a‖ * σ + ε) * ‖z‖ + (σ + δ) * ‖b‖ :=
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_mul])) (by linarith)).trans
      ((by ring : (σ + δ) * (‖a‖ * ‖z‖ + ‖b‖) = (‖a‖ * σ + ‖a‖ * δ) * ‖z‖ + (σ + δ) * ‖b‖).trans_le
        (by gcongr))
  exact (hb (a * z + b)).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    hA₀.le).trans_eq (by rw [Real.exp_add]; ring))

/-- Equivalence between `HasExponentialTypeLE σ f` and
`HasExponentialType f ∧ expGrowthType f ≤ σ` for `0 ≤ σ`. -/
theorem hasExponentialTypeLE_iff_expGrowthType_le {σ : ℝ} (hσ : 0 ≤ σ) {f : ℂ → ℂ} :
    HasExponentialTypeLE σ f ↔ HasExponentialType f ∧ expGrowthType f ≤ σ := by
  refine ⟨fun hf ↦ ⟨hf.hasExponentialType, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨A, hA, hb⟩ := hf ε hε
    exact csInf_le (bddBelow_expGrowthTypeSet f) ⟨by linarith, A, hA, hb⟩
  · rintro ⟨⟨A₀, B₀, hA₀, hB₀, hb₀⟩, hle⟩ ε hε
    obtain ⟨B, ⟨_, A, hA, hb⟩, hB_lt⟩ := (csInf_lt_iff (bddBelow_expGrowthTypeSet f)
      ⟨B₀, hB₀, A₀, hA₀, hb₀⟩).mp (lt_of_le_of_lt hle (lt_add_of_pos_right σ hε))
    exact ⟨A, hA, fun z ↦ (hb z).trans (by gcongr)⟩

/-- Any entire function satisfying `HasExponentialTypeLE σ` with `σ < 0` vanishes identically. -/
theorem eq_zero_of_differentiable_of_hasExponentialTypeLE_of_neg {σ : ℝ} (hσ : σ < 0)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : HasExponentialTypeLE σ f) : f = 0 := by
  obtain ⟨A, hA, hb⟩ := htype (-σ / 2) (by linarith)
  have hbdd : IsBounded (range f) := isBounded_iff_forall_norm_le.mpr ⟨A, fun w ⟨z, hz⟩ ↦ hz ▸
    (hb z).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg z))) hA.le).trans_eq (mul_one A))⟩
  have hconst : ∀ z : ℂ, f z = f 0 := fun z ↦ hf.apply_eq_apply_of_bounded hbdd z 0
  have htend : Tendsto (fun x : ℝ ↦ A * Real.exp ((σ + -σ / 2) * x)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by linarith : σ + -σ / 2 < 0) tendsto_id))
  have hle0 : ‖f 0‖ ≤ 0 := ge_of_tendsto htend ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
    have h1 := hb (x : ℂ)
    rw [hconst (x : ℂ), Complex.norm_real, Real.norm_of_nonneg hx] at h1; exact h1)
  ext z; rw [hconst z, norm_le_zero_iff.mp hle0, Pi.zero_apply]

/-! ### 2. Phragmén–Lindelöf Strip Propagation and Boas's `L²`-to-`L^∞` Bound -/

private lemma norm_le_exp_mul_im_of_nonneg {σ M : ℝ} (hσ : 0 ≤ σ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : HasExponentialTypeLE σ f)
    (hbdd : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ M * Real.exp (σ * z.im) := by
  have htend : Tendsto (fun ε : ℝ ↦ M * Real.exp ((σ + ε) * z.im)) (𝓝[>] 0)
      (𝓝 (M * Real.exp (σ * z.im))) :=
    Tendsto.mono_left (by simpa using (Continuous.tendsto (by fun_prop :
      Continuous fun ε : ℝ ↦ M * Real.exp ((σ + ε) * z.im)) 0)) nhdsWithin_le_nhds
  refine ge_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (.of_forall fun (ε : ℝ) (hε : ε ∈ Ioi (0 : ℝ)) ↦ ?_))
  have hε : 0 < ε := hε
  obtain ⟨A, _, hb⟩ := htype ε hε
  let g : ℂ → ℂ := fun w ↦ Complex.exp (-((σ + ε : ℝ) : ℂ) * w) * f (Complex.I * w)
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_id.const_mul _).cexp).mul (hf.comp (differentiable_id.const_mul _))
  have hgn : ∀ w : ℂ, ‖g w‖ = Real.exp (-(σ + ε) * w.re) * ‖f (Complex.I * w)‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_exp]; congr 2; simp [Complex.mul_re]
  have hPL := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g) (C := M)
    (z := -Complex.I * z) hg_diff.diffContOnCl
    ⟨1, one_lt_two, σ + ε, Asymptotics.IsBigO.of_bound A (eventually_inf_principal.mpr
      (.of_forall fun w (hw : 0 < w.re) ↦ by
        rw [hgn w, Real.rpow_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.le))
          (hb _) (norm_nonneg _) zero_le_one).trans_eq (by simp)))⟩
    ⟨A, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [hgn (x : ℂ), ofReal_re]
      exact (mul_le_mul_of_nonneg_left (hb _) (Real.exp_nonneg _)).trans_eq (by
        rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx,
          ← mul_assoc, mul_comm _ A, mul_assoc, ← Real.exp_add,
          show -(σ + ε) * x + (σ + ε) * x = 0 by ring, Real.exp_zero, mul_one]))⟩
    (fun x ↦ by
      rw [hgn ((x : ℂ) * Complex.I), show Complex.I * ((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) by
        rw [← mul_assoc, mul_comm Complex.I (x : ℂ), mul_assoc, I_mul_I]; simp]
      simpa using hbdd (-x)) (by simpa using hz)
  rw [hgn (-Complex.I * z), show Complex.I * (-Complex.I * z) = z by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul],
    show (-Complex.I * z).re = z.im by simp] at hPL
  exact (by rw [← mul_assoc, ← Real.exp_add, show (σ + ε) * z.im + -(σ + ε) * z.im = 0 by ring,
    Real.exp_zero, one_mul] :
    ‖f z‖ = Real.exp ((σ + ε) * z.im) * (Real.exp (-(σ + ε) * z.im) * ‖f z‖)).trans_le
    ((mul_le_mul_of_nonneg_left hPL (Real.exp_nonneg _)).trans_eq (mul_comm _ _))

/-- **Phragmén–Lindelöf imaginary-axis propagation**: if `f : ℂ → ℂ` is entire, has exponential type
at most `σ` (`0 ≤ σ`), and `‖f x‖ ≤ M` on `ℝ`, then `‖f z‖ ≤ M * exp (σ * |z.im|)` on `ℂ`. -/
theorem norm_le_exp_mul_abs_im_of_hasExponentialTypeLE {σ M : ℝ} (hσ : 0 ≤ σ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : HasExponentialTypeLE σ f)
    (hbdd : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (σ * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]; exact norm_le_exp_mul_im_of_nonneg hσ hf htype hbdd hz
  · simpa [abs_of_nonpos hz, mul_neg] using norm_le_exp_mul_im_of_nonneg hσ
      (hf.comp differentiable_neg) (by simpa using htype.comp_affine hσ (-1) 0)
      (fun x ↦ by simpa using hbdd (-x)) (z := -z) (by simpa using hz)

private lemma hasDerivAt_unit_interval_conv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ s in (0 : ℝ)..1, φ s * f (z + s))
      (∫ s in (0 : ℝ)..1, φ s * deriv f (z₀ + s)) z₀ := by
  have hf'_cont : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  let F : ℂ → ℝ → ℂ := fun z s ↦ φ s * f (z + s)
  let F' : ℂ → ℝ → ℂ := fun z s ↦ φ s * deriv f (z + s)
  have hpair_cont : Continuous fun p : ℂ × ℝ ↦ F' p.1 p.2 :=
    (hφ.comp continuous_snd).mul
      (hf'_cont.comp (continuous_fst.add (continuous_ofReal.comp continuous_snd)))
  obtain ⟨K, hK⟩ := (isCompact_closedBall z₀ 1 |>.prod isCompact_uIcc).exists_bound_of_continuousOn
    hpair_cont.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun _ ↦
      (hφ.mul (hf.continuous.comp (continuous_const.add continuous_ofReal))).aestronglyMeasurable)
    ((hφ.mul (hf.continuous.comp (continuous_const.add continuous_ofReal))).intervalIntegrable 0 1)
    ((hφ.mul (hf'_cont.comp (continuous_const.add continuous_ofReal))).aestronglyMeasurable)
    (.of_forall fun s hs z hz ↦ hK (z, s) ⟨ball_subset_closedBall hz, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (.of_forall fun s _ z _ ↦ by
      simpa [F, F'] using
        ((hf (z + s)).hasDerivAt.comp z (hasDerivAt_id z |>.add_const _)).const_mul (φ s))).2

private lemma norm_unit_interval_conv_real_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφ_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ s‖ ≤ 1) (x : ℝ) :
    ‖∫ s in (0 : ℝ)..1, φ s * f ((x : ℂ) + s)‖ ≤ ‖hl2.toLp (fun t : ℝ ↦ f t)‖ := by
  let fR : ℝ → ℂ := fun t ↦ f t
  have hfR_cont : Continuous fR := hf.continuous.comp continuous_ofReal
  have hshift_l2 : MemLp (fun s : ℝ ↦ fR (x + s)) 2 volume :=
    hl2.comp_measurePreserving (measurePreserving_add_left volume x)
  let μ₁ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : Fact (volume (Ioc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _)
    (by simpa using memLp_const (μ := μ₁) (p := 2) (1 : ℝ))
    (by simpa using hshift_l2.norm.restrict (Ioc 0 1))
  simp only [one_mul, one_rpow, integral_const, smul_eq_mul, mul_one] at hH
  have hμ₁ : μ₁.real univ = 1 := by simp [μ₁, measureReal_restrict_apply MeasurableSet.univ]
  rw [hμ₁, Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow] at hH
  have hsq_le : ∫ s in Ioc (0 : ℝ) 1, ‖fR (x + s)‖ ^ (2 : ℝ) ≤ ‖hl2.toLp fR‖ ^ 2 := by
    rw [show (fun s : ℝ ↦ ‖fR (x + s)‖ ^ (2 : ℝ)) = fun s : ℝ ↦ ‖fR (x + s)‖ ^ 2 by
      ext s; exact Real.rpow_two _]
    have hint_le := setIntegral_le_integral hshift_l2.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _) (s := Ioc (0 : ℝ) 1)
    have htrans := integral_add_left_eq_self (μ := volume) (fun t : ℝ ↦ ‖fR t‖ ^ 2) x
    have hnorm : ‖hl2.toLp fR‖ ^ 2 = ∫ t : ℝ, ‖fR t‖ ^ 2 := by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) (hl2.toLp fR)).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (hl2.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (fR t))
    linarith
  have hint_le : ‖∫ s in (0 : ℝ)..1, φ s * f ((x : ℂ) + s)‖ ≤
      ∫ s in Ioc (0 : ℝ) 1, ‖fR (x + s)‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcont1 : Continuous fun s : ℝ ↦ φ s * f ((x : ℂ) + s) :=
      hφ.mul (hf.continuous.comp (continuous_const.add continuous_ofReal))
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hcont1.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm)
      ((hfR_cont.comp (continuous_const.add continuous_id)).norm.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, (ofReal_add x s).symm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ_le s (Ioc_subset_Icc_self hs))
  exact hint_le.trans
    (hH.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))))

/-- **Boas's quantitative `L²`-to-`L^∞` exponential-type bound**: if `f : ℂ → ℂ` is entire, has
exponential type at most `σ` (`0 ≤ σ`), and its restriction to `ℝ` belongs to `L²(ℝ)`, then
`‖f z‖ ≤ ‖f|_ℝ‖₂ * (1 + exp σ) * exp (σ * |z.im|)` for all `z : ℂ`. -/
theorem norm_le_exp_mul_abs_im_of_memLp {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : HasExponentialTypeLE σ f)
    (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) (z : ℂ) :
    ‖f z‖ ≤ ‖hl2.toLp (fun x : ℝ ↦ f x)‖ * (1 + Real.exp σ) * Real.exp (σ * |z.im|) := by
  let M : ℝ := ‖hl2.toLp (fun x : ℝ ↦ f x)‖
  let φ₁ : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ)
  have hφ₁_cont : Continuous φ₁ := by fun_prop
  have hφ₁_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ₁ s‖ ≤ 1 := fun s hs ↦ by
    simp only [φ₁, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let g : ℂ → ℂ := fun w ↦ ∫ s in (0 : ℝ)..1, (1 : ℂ) * f (w + s)
  let G₁ : ℂ → ℂ := fun w ↦ ∫ s in (0 : ℝ)..1, φ₁ s * f (w + s)
  have hG₁_deriv : ∀ w : ℂ, HasDerivAt G₁ (∫ s in (0 : ℝ)..1, φ₁ s * deriv f (w + s)) w :=
    hasDerivAt_unit_interval_conv hf hφ₁_cont
  have hG₁_diff : Differentiable ℂ G₁ := fun w ↦ (hG₁_deriv w).differentiableAt
  have hG₁_type : HasExponentialTypeLE σ G₁ := fun ε hε ↦ by
    obtain ⟨A₀, hA₀, hb⟩ := htype ε hε
    refine ⟨A₀ * Real.exp (σ + ε), mul_pos hA₀ (Real.exp_pos _), fun w ↦ ?_⟩
    have hconst : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖φ₁ s * f (w + s)‖ ≤ A₀ * Real.exp (σ + ε) * Real.exp ((σ + ε) * ‖w‖) := fun s hs ↦ by
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)
      have hws : ‖w + (s : ℂ)‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans
        (by rw [Complex.norm_real, Real.norm_of_nonneg hsIcc.1]; linarith [hsIcc.2])
      calc ‖φ₁ s * f (w + s)‖ = ‖φ₁ s‖ * ‖f (w + s)‖ := norm_mul _ _
        _ ≤ 1 * (A₀ * Real.exp ((σ + ε) * ‖w + s‖)) :=
            mul_le_mul (hφ₁_le s hsIcc) (hb (w + s)) (norm_nonneg _) zero_le_one
        _ ≤ A₀ * Real.exp ((σ + ε) * (‖w‖ + 1)) := by rw [one_mul]; gcongr
        _ = A₀ * Real.exp (σ + ε) * Real.exp ((σ + ε) * ‖w‖) := by
            rw [mul_add, mul_one, Real.exp_add]; ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hconst
  have hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ M :=
    norm_unit_interval_conv_real_le hf hl2 continuous_const (fun _ _ ↦ by simp)
  have hG₁_im : ∀ w : ℂ, ‖G₁ w‖ ≤ M * Real.exp (σ * |w.im|) :=
    norm_le_exp_mul_abs_im_of_hasExponentialTypeLE hσ hG₁_diff hG₁_type
      (norm_unit_interval_conv_real_le hf hl2 hφ₁_cont hφ₁_le)
  have hderiv_bdd : ∀ x : ℝ, ‖deriv G₁ x‖ ≤ M * Real.exp σ := fun x ↦
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hG₁_diff.diffContOnCl
      fun w hw ↦ (hG₁_im w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have him : |w.im| ≤ 1 := (by simp : |w.im| = |(w - x).im|).trans_le
          ((abs_im_le_norm _).trans_eq (mem_sphere_iff_norm.mp hw))
        nlinarith)) (norm_nonneg _))).trans_eq (div_one _)
  have hibp : ∀ w : ℂ, deriv G₁ w = g w - f w := fun w ↦ by
    rw [(hG₁_deriv w).deriv]
    let H : ℝ → ℂ := fun s ↦ φ₁ s * f (w + s)
    have hH_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt H (-(1 : ℂ) * f (w + s) + φ₁ s * deriv f (w + s)) s := fun s _ ↦ by
      have hd1 : HasDerivAt φ₁ (-1 : ℂ) s := by
        simpa [φ₁] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (1 : ℂ)
      have hf2 : HasDerivAt (fun t : ℝ ↦ f (w + t)) (deriv f (w + s)) s := by
        simpa using
          ((hf (w + s)).hasDerivAt.comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add w)).comp_ofReal
      exact hd1.mul hf2
    have hf_cont : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ -(1 : ℂ) * f (w + s)) volume 0 1 :=
      (continuous_const.mul
        (hf.continuous.comp (continuous_const.add continuous_ofReal))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ φ₁ s * deriv f (w + s)) volume 0 1 :=
      (hφ₁_cont.mul (hf_cont.comp (continuous_const.add continuous_ofReal))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint1.add hint2)
    have hneg : (∫ s in (0 : ℝ)..1, -(1 : ℂ) * f (w + s)) = -g w := by
      simp [g, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_add hint1 hint2, hneg] at hftc
    simp only [H, φ₁, sub_self, ofReal_zero, zero_mul, sub_zero, ofReal_one, one_mul,
      add_zero] at hftc
    linear_combination hftc
  refine norm_le_exp_mul_abs_im_of_hasExponentialTypeLE hσ hf htype (fun x ↦ ?_) z
  rw [show f x = g x - deriv G₁ x by linear_combination hibp x]
  exact (norm_sub_le _ _).trans ((add_le_add (hg_bdd x) (hderiv_bdd x)).trans_eq (by ring))

/-- **Boas's `L²`-to-`L^∞` bound**: any entire function of exponential type at most `σ` (`0 ≤ σ`)
whose restriction to `ℝ` belongs to `L²(ℝ)` satisfies `‖f z‖ ≤ C * exp (σ * |z.im|)` on `ℂ` for some
constant `C : ℝ`. -/
theorem exists_norm_le_exp_mul_abs_im_of_memLp {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : HasExponentialTypeLE σ f)
    (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) :
    ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|) :=
  ⟨‖hl2.toLp (fun x : ℝ ↦ f x)‖ * (1 + Real.exp σ),
    norm_le_exp_mul_abs_im_of_memLp hσ hf htype hl2⟩

end Complex

/-! ### 3. Classical Converse and Two-Way Paley–Wiener Theorem -/

namespace MeasureTheory

section ConversePaleyWiener

private lemma norm_sq_one_sub_I_mul (δ : ℝ) (z : ℂ) :
    ‖(1 : ℂ) - Complex.I * (δ : ℂ) * z‖ ^ 2 = (1 + δ * z.im) ^ 2 + (δ * z.re) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - Complex.I * (δ : ℂ) * z).re = 1 + δ * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have him : ((1 : ℂ) - Complex.I * (δ : ℂ) * z).im = -(δ * z.re) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, him]; ring

private lemma one_sub_I_mul_ne_zero {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -δ⁻¹ < z.im) :
    (1 : ℂ) - Complex.I * (δ : ℂ) * z ≠ 0 := fun h0 ↦ by
  have hsq := norm_sq_one_sub_I_mul δ z
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have h1 : -(δ * δ⁻¹) < δ * z.im := by simpa [mul_neg] using mul_lt_mul_of_pos_left hz hδ
  rw [mul_inv_cancel₀ hδ.ne'] at h1
  nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + δ * z.im), sq_nonneg (δ * z.re)]

private lemma fourier_damped_eq_zero_of_lt {σ C δ ξ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|))
    (hξ : ξ < -(σ / (2 * Real.pi))) :
    𝓕 (fun x : ℝ ↦ f x * ((1 : ℂ) - Complex.I * (δ : ℂ) * (x : ℂ))⁻¹ ^ 2) ξ = 0 := by
  let H : ℂ → ℂ := fun z ↦
    f z * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) *
      ((1 : ℂ) - Complex.I * (δ : ℂ) * z)⁻¹ ^ 2
  have h2pi_ξ : 2 * Real.pi * ξ + σ ≤ 0 := by
    have h1 := mul_lt_mul_of_pos_right hξ (by positivity : (0 : ℝ) < 2 * Real.pi)
    rw [neg_mul, div_mul_cancel₀ _ (by positivity)] at h1; linarith
  have hH_diff_at : ∀ z : ℂ, -δ⁻¹ < z.im → DifferentiableAt ℂ H z := fun z hz ↦
    (((hf z).mul ((differentiableAt_id.const_mul _).cexp)).mul
      (((differentiableAt_const (1 : ℂ) |>.sub (differentiableAt_id.const_mul _)).inv
        (one_sub_I_mul_ne_zero hδ hz)).pow 2))
  have hH_norm_uhp : ∀ z : ℂ, 0 ≤ z.im →
      ‖H z‖ ≤ C / ((1 + δ * z.im) ^ 2 + (δ * z.re) ^ 2) := fun z hz ↦ by
    have hexp_re : (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z).re = 2 * Real.pi * ξ * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    have hf_exp : ‖f z‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z)‖ ≤ C := by
      rw [Complex.norm_exp, hexp_re]
      refine (mul_le_mul_of_nonneg_right (hbound z) (Real.exp_nonneg _)).trans ?_
      rw [abs_of_nonneg hz, mul_assoc, ← Real.exp_add,
        show σ * z.im + 2 * Real.pi * ξ * z.im = (2 * Real.pi * ξ + σ) * z.im by ring]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg h2pi_ξ hz)) hC).trans_eq (mul_one _)
    have hden_pos : 0 < (1 + δ * z.im) ^ 2 + (δ * z.re) ^ 2 := by
      have : 1 ≤ 1 + δ * z.im := by linarith [mul_nonneg hδ.le hz]
      nlinarith [sq_nonneg (δ * z.re)]
    have hH_eq : ‖H z‖ = (‖f z‖ * ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z)‖) /
        ((1 + δ * z.im) ^ 2 + (δ * z.re) ^ 2) := by
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, norm_sq_one_sub_I_mul]
    rw [hH_eq]; exact div_le_div_of_nonneg_right hf_exp hden_pos.le
  have hH_real_int : Integrable (fun x : ℝ ↦ H x) volume := by
    have hH_cont : Continuous fun x : ℝ ↦ H x := continuous_iff_continuousAt.mpr fun x ↦
      (hH_diff_at (x : ℂ) (by simp [inv_pos.mpr hδ])).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    exact ((integrable_inv_one_add_sq.comp_mul_left' hδ.ne').const_mul C).mono'
      hH_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [div_eq_mul_inv] using hH_norm_uhp (x : ℂ) (by simp))
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, H x) atTop (𝓝 (∫ x : ℝ, H x)) :=
    intervalIntegral_tendsto_integral hH_real_int tendsto_neg_atTop_atBot tendsto_id
  have htend_zero : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, H x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_R : ∀ᶠ R : ℝ in atTop, ‖∫ x in (-R)..R, H x‖ ≤ (4 * C / δ ^ 2) * R⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      let z₁ : ℂ := ((-R : ℝ) : ℂ); let z₂ : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
      have hdiff_rect : DifferentiableOn ℂ H ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) := fun w hw ↦ by
        simp only [z₁, z₂, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, uIcc_of_le hR.le] at hw
        exact (hH_diff_at w (lt_of_lt_of_le (neg_neg_of_pos (inv_pos.mpr hδ)) hw.2.1))
          |>.differentiableWithinAt
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₁ z₂ hdiff_rect
      simp only [z₁, z₂, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul] at hcauchy
      have hbot_eq : ∫ x in (-R)..R, H x =
          (∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)) -
            Complex.I • (∫ y in (0 : ℝ)..R, H ((R : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I • (∫ y in (0 : ℝ)..R, H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        linear_combination hcauchy
      have htop : ‖∫ x in (-R)..R, H ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
          (C / (δ * R) ^ 2) * (2 * R) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
          (hH_norm_uhp _ (by simpa using hR.le)).trans
            (div_le_div_of_nonneg_left hC (sq_pos_of_pos (mul_pos hδ hR)) ?_)).trans_eq
          (by rw [sub_neg_eq_add, abs_of_pos (by linarith), two_mul])
        have hre : ((x : ℂ) + (R : ℂ) * Complex.I).re = x := by simp
        have him : ((x : ℂ) + (R : ℂ) * Complex.I).im = R := by simp
        rw [hre, him]; nlinarith [sq_nonneg (δ * x), mul_pos hδ hR]
      have hvert (x₀ : ℝ) (hx₀ : x₀ ^ 2 = R ^ 2) :
          ‖∫ y in (0 : ℝ)..R, H ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (C / (δ * R) ^ 2) * R := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_).trans_eq
          (by rw [sub_zero, abs_of_pos hR])
        rw [uIoc_of_le hR.le] at hy
        refine (hH_norm_uhp _ (by simpa using hy.1.le)).trans
          (div_le_div_of_nonneg_left hC (sq_pos_of_pos (mul_pos hδ hR)) ?_)
        have hre : ((x₀ : ℂ) + (y : ℂ) * Complex.I).re = x₀ := by simp
        have him : ((x₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        have hdx : (δ * x₀) ^ 2 = (δ * R) ^ 2 := by rw [mul_pow, hx₀, ← mul_pow]
        rw [hre, him]; nlinarith [sq_nonneg (1 + δ * y)]
      rw [hbot_eq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      simp only [norm_smul, Complex.norm_I, one_mul]
      exact (add_le_add (add_le_add htop (hvert R rfl)) (hvert (-R) (neg_sq R))).trans_eq
        (by field_simp [hδ.ne', hR.ne']; ring)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound_R ?_
    have hmul0 := (tendsto_const_nhds (x := 4 * C / δ ^ 2)).mul tendsto_inv_atTop_zero
    rwa [mul_zero] at hmul0
  rw [Real.fourier_eq', ← tendsto_nhds_unique htend_int htend_zero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [H, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [show Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) by congr 1; push_cast; ring]
  ring

private lemma fourier_ae_zero_Iio_of_exp_abs_im_le {σ C : ℝ} (hC : 0 ≤ C)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|))
    (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) :
    ∀ᵐ ξ ∂volume, ξ < -(σ / (2 * Real.pi)) →
      (Lp.fourierTransformₗᵢ ℝ ℂ (hl2.toLp (fun x : ℝ ↦ f x))) ξ = 0 := by
  let fR : ℝ → ℂ := fun x ↦ f x
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  let ψ : ℕ → ℝ → ℂ := fun n x ↦ f x * ((1 : ℂ) - Complex.I * (δ n : ℂ) * (x : ℂ))⁻¹ ^ 2
  have hψ_le : ∀ n x, ‖ψ n x‖ ≤ ‖fR x‖ := fun n x ↦ by
    have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * (δ n : ℂ) * (x : ℂ)‖ ^ 2 := by
      rw [norm_sq_one_sub_I_mul]; simp only [Complex.ofReal_im, mul_zero, add_zero, one_pow,
        Complex.ofReal_re]; linarith [sq_nonneg (δ n * x)]
    exact (by simp [ψ, fR, inv_pow] :
      ‖ψ n x‖ = ‖fR x‖ * (‖(1 : ℂ) - Complex.I * (δ n : ℂ) * (x : ℂ)‖ ^ 2)⁻¹).trans_le
      ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden) (norm_nonneg _)).trans_eq
        (mul_one _))
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
    (hf.continuous.comp Complex.continuous_ofReal).mul
      (Continuous.pow (Continuous.inv₀ (by fun_prop) fun _ ↦
        one_sub_I_mul_ne_zero (hδ n) (by simp [inv_pos.mpr (hδ n)])) 2)
  have hψ1 : ∀ n, Integrable (ψ n) volume := fun n ↦ by
    refine ((integrable_inv_one_add_sq.comp_mul_left' (hδ n).ne').const_mul C).mono'
      (hψ_cont n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [ψ]; rw [norm_mul, norm_pow, norm_inv, inv_pow,
      show ‖(1 : ℂ) - Complex.I * (δ n : ℂ) * (x : ℂ)‖ ^ 2 = 1 + (δ n * x) ^ 2 by
        simpa using norm_sq_one_sub_I_mul (δ n) (x : ℂ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hbound x) (inv_nonneg.mpr (by positivity))
  have hψ2 : ∀ n, MemLp (ψ n) 2 volume := fun n ↦
    hl2.norm.mono' (hψ_cont n).aestronglyMeasurable (.of_forall (hψ_le n))
  let g : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ (hl2.toLp fR)
  let gn : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun n ↦ Lp.fourierTransformₗᵢ ℝ ℂ ((hψ2 n).toLp (ψ n))
  have hgn_zero : ∀ n, ∀ᵐ ξ ∂volume, ξ < -(σ / (2 * Real.pi)) → gn n ξ = 0 := fun n ↦ by
    filter_upwards [(hψ1 n).coeFn_fourier_toLp (hψ2 n)] with ξ hcoe hξ
    exact hcoe.trans (fourier_damped_eq_zero_of_lt hC (hδ n) hf hbound hξ)
  have hlp_sq : ∀ u : Lp ℂ 2 (volume : Measure ℝ), ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 := fun u ↦ by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner u u)]
    exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  have htend_sq : Tendsto (fun n : ℕ ↦ ‖gn n - g‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖gn n - g‖ ^ 2 = ∫ x : ℝ, ‖ψ n x - fR x‖ ^ 2 := fun n ↦ by
      rw [show ‖gn n - g‖ = ‖(hψ2 n).toLp (ψ n) - hl2.toLp fR‖ by
        dsimp only [gn, g]; rw [← map_sub, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map], hlp_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hψ2 n).toLp (ψ n)) (hl2.toLp fR),
        (hψ2 n).coeFn_toLp, hl2.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    simp_rw [heq]
    have hpt : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ ‖ψ n x - fR x‖ ^ 2) atTop (𝓝 0) :=
      .of_forall fun x ↦ by
        have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hsub0 : Tendsto (fun n : ℕ ↦
            (1 : ℂ) - Complex.I * (δ n : ℂ) * (x : ℂ)) atTop (𝓝 1) := by
          have hdC := Complex.continuous_ofReal.continuousAt.tendsto.comp hδ0
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds.mul hdC).mul tendsto_const_nhds)
        have hψx : Tendsto (fun n : ℕ ↦ ψ n x) atTop (𝓝 (fR x)) := by
          simpa [ψ, fR] using
            (tendsto_const_nhds (x := fR x)).mul ((hsub0.inv₀ one_ne_zero).pow 2)
        simpa using ((hψx.sub (tendsto_const_nhds (x := fR x))).norm).pow 2
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 4 * ‖fR x‖ ^ 2)
      (fun n ↦ Continuous.aestronglyMeasurable
        (by have := hψ_cont n; have : Continuous fR := hf.continuous.comp Complex.continuous_ofReal
            fun_prop))
      (hl2.norm.integrable_sq.const_mul 4)
      (fun n ↦ .of_forall fun x ↦ by
        change ‖‖ψ n x - fR x‖ ^ 2‖ ≤ 4 * ‖fR x‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          ((add_le_add (hψ_le n x) le_rfl).trans_eq (two_mul _).symm)) 2).trans_eq (by ring)) hpt
  let S : Set ℝ := Iio (-(σ / (2 * Real.pi)))
  have hint_S_le : ∀ n, ∫ ξ in S, ‖g ξ‖ ^ 2 ≤ ‖gn n - g‖ ^ 2 := fun n ↦ by
    rw [show ∫ ξ in S, ‖g ξ‖ ^ 2 = ∫ ξ in S, ‖(gn n - g) ξ‖ ^ 2 from integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae (hgn_zero n),
        ae_restrict_of_ae (Lp.coeFn_sub (gn n) g)] with ξ hξS h0 hsub
      rw [hsub, Pi.sub_apply, h0 hξS, zero_sub, norm_neg]), hlp_sq (gn n - g)]
    exact setIntegral_le_integral (Lp.memLp (gn n - g)).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
  have hint_S_zero : ∫ ξ in S, ‖g ξ‖ ^ 2 = 0 :=
    le_antisymm (ge_of_tendsto' htend_sq hint_S_le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_S := (ae_restrict_iff' measurableSet_Iio).mp
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp g).norm.integrable_sq.restrict)).mp hint_S_zero)
  filter_upwards [hae_S] with ξ hξ hlt; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hξ hlt))

/-- **Converse Paley–Wiener Theorem**: if `0 ≤ σ`, `f : ℂ → ℂ` is entire,
`HasExponentialTypeLE σ f`, and `x ↦ f x` belongs to `L²(ℝ)`, then `x ↦ f x` belongs to
`IsPaleyWiener (σ / (2 * π))`. -/
theorem isPaleyWiener_of_differentiable_hasExponentialTypeLE {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (htype : Complex.HasExponentialTypeLE σ f)
    (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) :
    MeasureTheory.IsPaleyWiener (σ / (2 * Real.pi)) (fun x : ℝ ↦ f x) := by
  obtain ⟨C₀, hC₀⟩ := Complex.exists_norm_le_exp_mul_abs_im_of_memLp hσ hf htype hl2
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|) := fun z ↦
    (hC₀ z).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.exp_nonneg _))
  refine (isPaleyWiener_iff_lp hl2).mpr (Lp.isPaleyWiener_iff.mpr ?_)
  have hleft := fourier_ae_zero_Iio_of_exp_abs_im_le hC hf hbound hl2
  let fneg : ℂ → ℂ := fun z ↦ f (-z)
  have hfneg_l2 : MemLp (fun x : ℝ ↦ fneg x) 2 volume :=
    (hl2.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
      (.of_forall fun x ↦ by simp [fneg])
  have hleft_neg := fourier_ae_zero_Iio_of_exp_abs_im_le hC (hf.comp differentiable_neg)
    (fun z ↦ by simpa [fneg] using hbound (-z)) hfneg_l2
  have hc_neg : (-1 : ℝ) ≠ 0 := by norm_num
  have hdil_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) hc_neg (hl2.toLp (fun x : ℝ ↦ f x)) =
      hfneg_l2.toLp (fun x : ℝ ↦ fneg x) := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc_neg
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) hc_neg (hl2.toLp (fun x : ℝ ↦ f x)),
      hqmp.ae_eq_comp hl2.coeFn_toLp, hfneg_l2.coeFn_toLp] with x h1 h2 h3
    simp only [Function.comp_apply, neg_one_smul] at h1 h2; rw [h1, h2, h3]; simp [fneg]
  have hF_neg : Lp.fourierTransformₗᵢ ℝ ℂ (hfneg_l2.toLp (fun x : ℝ ↦ fneg x)) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) hc_neg
        (Lp.fourierTransformₗᵢ ℝ ℂ (hl2.toLp (fun x : ℝ ↦ f x))) := by
    rw [← hdil_eq, Lp.fourierTransform_dilateLinearIsometryEquiv hc_neg]; congr 2; norm_num
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hae_dil : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hfneg_l2.toLp (fun x : ℝ ↦ fneg x))) : ℝ → ℂ)
      =ᵐ[volume] fun η ↦ (Lp.fourierTransformₗᵢ ℝ ℂ (hl2.toLp (fun x : ℝ ↦ f x))) (-η) := by
    rw [hF_neg]
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) hc_neg
      (Lp.fourierTransformₗᵢ ℝ ℂ (hl2.toLp (fun x : ℝ ↦ f x)))] with η hη
    simpa using hη
  filter_upwards [hleft, hmp.quasiMeasurePreserving.ae hleft_neg,
    hmp.quasiMeasurePreserving.ae_eq_comp hae_dil] with ξ hl h1 h2 hlt
  rcases lt_abs.mp hlt with hpos | hneg
  · dsimp only [Function.comp_apply] at h1 h2; rw [neg_neg] at h2
    exact h2.symm.trans (h1 (neg_lt_neg hpos))
  · exact hl (lt_neg.mp hneg)
namespace Lp
/-- Forward exponential-type bound: for every `B : ℝ` and `f ∈ L²(ℝ, ℂ)`, the canonical entire
extension `Lp.paleyWienerExt B f` has exponential type at most `2π B`. -/
theorem hasExponentialTypeLE_paleyWienerExt (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Complex.HasExponentialTypeLE (2 * Real.pi * B) (paleyWienerExt B f) := by
  by_cases hB : 0 ≤ B
  · exact Complex.HasExponentialTypeLE.of_norm_le_exp_mul_abs_im (by positivity)
      (norm_paleyWienerExt_le hB f)
  · have hempty : Icc (-B) B = ∅ := Icc_eq_empty (by linarith)
    have hzero : paleyWienerExt B f = 0 := by ext z; simp [paleyWienerExt_apply, hempty]
    rw [hzero]; exact Complex.hasExponentialTypeLE_zero _
end Lp
/-- **Classical Paley–Wiener Characterization** (`0 ≤ σ`): `g : ℝ → ℂ` belongs to
`IsPaleyWiener (σ / (2 * π))` iff it agrees a.e. on `ℝ` with an entire function `F : ℂ → ℂ` of
exponential type at most `σ` whose restriction to `ℝ` lies in `L²(ℝ)`. -/
theorem isPaleyWiener_iff_exists_entire_hasExponentialTypeLE {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℂ} :
    IsPaleyWiener (σ / (2 * Real.pi)) g ↔
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Complex.HasExponentialTypeLE σ F ∧
        MemLp (fun x : ℝ ↦ F x) 2 volume ∧ g =ᵐ[volume] fun x : ℝ ↦ F x := by
  refine ⟨fun hg ↦ ?_, fun ⟨F, hF_diff, hF_type, hF_l2, hae⟩ ↦
    (isPaleyWiener_of_differentiable_hasExponentialTypeLE hσ hF_diff hF_type hF_l2).of_ae_eq
      hae.symm⟩
  let u := hg.memLp_two.toLp g; let F := Lp.paleyWienerExt (σ / (2 * Real.pi)) u
  have hae : g =ᵐ[volume] fun x : ℝ ↦ F x :=
    hg.memLp_two.coeFn_toLp.symm.trans hg.lp_isPaleyWiener.coeFn_ae_eq_paleyWienerExt
  have htype : Complex.HasExponentialTypeLE σ F := by
    have h := Lp.hasExponentialTypeLE_paleyWienerExt (σ / (2 * Real.pi)) u
    rwa [mul_div_cancel₀ σ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h
  exact ⟨F, Lp.differentiable_paleyWienerExt _ u, htype, hg.memLp_two.ae_eq hae, hae⟩

/-- Continuous-function form of the **Paley–Wiener Characterization** (`0 ≤ σ`). -/
theorem isPaleyWiener_iff_exists_entire_eq_of_continuous {σ : ℝ} (hσ : 0 ≤ σ)
    {g : ℝ → ℂ} (hg_cont : Continuous g) :
    IsPaleyWiener (σ / (2 * Real.pi)) g ↔
      MemLp g 2 volume ∧
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Complex.HasExponentialTypeLE σ F ∧
          ∀ x : ℝ, F x = g x := by
  refine ⟨fun hg ↦ ?_, fun ⟨hg_l2, F, hF_diff, hF_type, hF_eq⟩ ↦ by
    have hF_l2 : MemLp (fun x : ℝ ↦ F x) 2 volume := by simpa [hF_eq] using hg_l2
    simpa [hF_eq] using isPaleyWiener_of_differentiable_hasExponentialTypeLE hσ hF_diff hF_type
      hF_l2⟩
  obtain ⟨F, hF_diff, hF_eq, hF_bd⟩ := hg.exists_entire_extension
    (div_nonneg hσ (by positivity)) hg_cont
  exact ⟨hg.memLp_two, F, hF_diff,
    Complex.HasExponentialTypeLE.of_norm_le_exp_mul_abs_im hσ
      (A := Real.sqrt (2 * (σ / (2 * Real.pi))) * ‖hg.memLp_two.toLp g‖) fun z ↦ by
        simpa [mul_div_cancel₀ σ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] using hF_bd z, hF_eq⟩
end ConversePaleyWiener
/-! ### 4. The Entire Paley–Wiener Hilbert Space `PaleyWienerSpace σ` (`B²_σ`) -/
/-- The classical Paley–Wiener space `B²_σ` of entire functions `f : ℂ → ℂ` of exponential type at
most `σ` whose restrictions to `ℝ` belong to `L²(ℝ, ℂ)`. -/
structure PaleyWienerSpace (σ : ℝ) where
  /-- The underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on all of `ℂ`. -/
  differentiable' : Differentiable ℂ toFun
  /-- Exponential type at most `σ`. -/
  hasExponentialTypeLE' : Complex.HasExponentialTypeLE σ toFun
  /-- Square-integrability of the restriction to `ℝ`. -/
  memLp' : MemLp (fun x : ℝ ↦ toFun x) 2 volume
namespace PaleyWienerSpace
section HilbertSpace
variable {σ : ℝ}

/-- Function-like coercion from `PaleyWienerSpace σ` to `ℂ → ℂ`. -/
instance instFunLike : FunLike (PaleyWienerSpace σ) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : PaleyWienerSpace σ) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem mk_apply (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ht : Complex.HasExponentialTypeLE σ f) (hl2 : MemLp (fun x : ℝ ↦ f x) 2 volume) (z : ℂ) :
    (⟨f, hf, ht, hl2⟩ : PaleyWienerSpace σ) z = f z := rfl

/-- Extensionality for `PaleyWienerSpace σ`. -/
@[ext] theorem ext {f g : PaleyWienerSpace σ} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h

/-- Every element of `PaleyWienerSpace σ` is an entire function on `ℂ`. -/
@[fun_prop] theorem differentiable (f : PaleyWienerSpace σ) : Differentiable ℂ f :=
  f.differentiable'

/-- Every element of `PaleyWienerSpace σ` is continuous on `ℂ`. -/
@[fun_prop] theorem continuous (f : PaleyWienerSpace σ) : Continuous f :=
  f.differentiable.continuous

/-- Every element of `PaleyWienerSpace σ` has exponential type at most `σ`. -/
theorem hasExponentialTypeLE (f : PaleyWienerSpace σ) : Complex.HasExponentialTypeLE σ f :=
  f.hasExponentialTypeLE'

/-- The real restriction of every element of `PaleyWienerSpace σ` lies in `L²(ℝ, ℂ)`. -/
theorem memLp (f : PaleyWienerSpace σ) : MemLp (fun x : ℝ ↦ f x) 2 volume := f.memLp'

/-- The real restriction of every `f : PaleyWienerSpace σ` satisfies
`MeasureTheory.IsPaleyWiener (σ / (2 * π))`. -/
theorem isPaleyWiener (f : PaleyWienerSpace σ) :
    MeasureTheory.IsPaleyWiener (σ / (2 * Real.pi)) (fun x : ℝ ↦ f x) := by
  by_cases hσ : 0 ≤ σ
  · exact isPaleyWiener_of_differentiable_hasExponentialTypeLE hσ f.differentiable
      f.hasExponentialTypeLE f.memLp
  · have hzero := Complex.eq_zero_of_differentiable_of_hasExponentialTypeLE_of_neg
      (lt_of_not_ge hσ) f.differentiable f.hasExponentialTypeLE
    have hfun : (fun x : ℝ ↦ f x) = 0 := by ext x; simp [hzero]
    rw [hfun]; exact isPaleyWiener_zero (σ / (2 * Real.pi))

/-- Zero element of `PaleyWienerSpace σ`. -/
instance instZero : Zero (PaleyWienerSpace σ) :=
  ⟨⟨0, differentiable_const 0, Complex.hasExponentialTypeLE_zero σ, MemLp.zero⟩⟩

/-- Pointwise addition on `PaleyWienerSpace σ`. -/
instance instAdd : Add (PaleyWienerSpace σ) :=
  ⟨fun f g ↦ ⟨f + g, f.differentiable.add g.differentiable,
    f.hasExponentialTypeLE.add g.hasExponentialTypeLE, f.memLp.add g.memLp⟩⟩

/-- Pointwise negation on `PaleyWienerSpace σ`. -/
instance instNeg : Neg (PaleyWienerSpace σ) :=
  ⟨fun f ↦ ⟨-f, f.differentiable.neg, f.hasExponentialTypeLE.neg, f.memLp.neg⟩⟩

/-- Pointwise subtraction on `PaleyWienerSpace σ`. -/
instance instSub : Sub (PaleyWienerSpace σ) :=
  ⟨fun f g ↦ ⟨f - g, f.differentiable.sub g.differentiable,
    f.hasExponentialTypeLE.sub g.hasExponentialTypeLE, f.memLp.sub g.memLp⟩⟩

/-- Pointwise complex scalar multiplication on `PaleyWienerSpace σ`. -/
instance instSMulComplex : SMul ℂ (PaleyWienerSpace σ) :=
  ⟨fun c f ↦ ⟨c • ⇑f, f.differentiable.const_smul c, f.hasExponentialTypeLE.smul c,
    f.memLp.const_smul c⟩⟩

/-- Natural-number scalar multiplication on `PaleyWienerSpace σ`. -/
instance instNSMul : SMul ℕ (PaleyWienerSpace σ) := ⟨fun n f ↦ (n : ℂ) • f⟩

/-- Integer scalar multiplication on `PaleyWienerSpace σ`. -/
instance instZSMul : SMul ℤ (PaleyWienerSpace σ) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : PaleyWienerSpace σ) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : PaleyWienerSpace σ) (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : PaleyWienerSpace σ) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : PaleyWienerSpace σ) (z : ℂ) : (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : PaleyWienerSpace σ) (z : ℂ) :
    (c • f) z = c * f z := rfl

/-- Additive abelian group structure on `PaleyWienerSpace σ`. -/
instance instAddCommGroup : AddCommGroup (PaleyWienerSpace σ) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ funext fun z ↦ by change (n : ℂ) * f z = n • f z; rw [nsmul_eq_mul])
    (fun f n ↦ funext fun z ↦ by change (n : ℂ) * f z = n • f z; rw [zsmul_eq_mul])

/-- Complex vector-space structure on `PaleyWienerSpace σ`. -/
instance instModuleComplex : Module ℂ (PaleyWienerSpace σ) :=
  Function.Injective.module ℂ { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- When `σ < 0`, `PaleyWienerSpace σ` is trivial (`Subsingleton`). -/
theorem subsingleton_of_lt_zero (hσ : σ < 0) : Subsingleton (PaleyWienerSpace σ) :=
  ⟨fun f g ↦ ext fun z ↦ by
    have hf0 := Complex.eq_zero_of_differentiable_of_hasExponentialTypeLE_of_neg hσ
      f.differentiable f.hasExponentialTypeLE
    have hg0 := Complex.eq_zero_of_differentiable_of_hasExponentialTypeLE_of_neg hσ
      g.differentiable g.hasExponentialTypeLE
    simp [hf0, hg0]⟩

private lemma eq_zero_of_eq_zero_on_real {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hreal : ∀ x : ℝ, h x = 0) : ∀ z : ℂ, h z = 0 := by
  have han : AnalyticOnNhd ℂ h univ := hh.differentiableOn.analyticOnNhd isOpen_univ
  let u : ℕ → ℂ := fun n ↦ (((n : ℝ) + 1)⁻¹ : ℝ)
  have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [u, Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0,
      .of_forall fun n ↦ by
        simp only [u, mem_compl_iff, mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), h w = 0 := by
    rw [Filter.Frequently]; intro hev; obtain ⟨n, hn⟩ := (hu_tend.eventually hev).exists
    exact hn (by simpa [u] using hreal (((n : ℝ) + 1)⁻¹))
  exact fun z ↦ han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ z)

/-- The canonical complex-linear embedding `PaleyWienerSpace σ →ₗ[ℂ] Lp ℂ 2 volume`. -/
def toLp : PaleyWienerSpace σ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := f.memLp.toLp (fun x : ℝ ↦ f x)
  map_add' f g := MemLp.toLp_add f.memLp g.memLp
  map_smul' c f := by
    rw [RingHom.id_apply]; refine Lp.ext ?_
    filter_upwards [(c • f).memLp.coeFn_toLp, Lp.coeFn_smul c (f.memLp.toLp (fun x : ℝ ↦ f x)),
      f.memLp.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (by rw [h2, Pi.smul_apply, h3, smul_apply, smul_eq_mul])

theorem toLp_def (f : PaleyWienerSpace σ) :
    f.toLp = f.memLp.toLp (fun x : ℝ ↦ f x) := by unfold toLp; rfl

theorem coeFn_toLp (f : PaleyWienerSpace σ) :
    (f.toLp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ f x := f.memLp.coeFn_toLp

/-- For every `f : PaleyWienerSpace σ`, `f.toLp` belongs to `Lp.IsPaleyWiener (σ / (2 * π))`. -/
theorem lp_isPaleyWiener (f : PaleyWienerSpace σ) :
    Lp.IsPaleyWiener (σ / (2 * Real.pi)) f.toLp := (isPaleyWiener_iff_lp f.memLp).mp f.isPaleyWiener

/-- Every `f : PaleyWienerSpace σ` coincides on all of `ℂ` with `Lp.paleyWienerExt` of `f.toLp`. -/
theorem eq_paleyWienerExt (f : PaleyWienerSpace σ) (z : ℂ) :
    f z = Lp.paleyWienerExt (σ / (2 * Real.pi)) f.toLp z := by
  let g : ℂ → ℂ := Lp.paleyWienerExt (σ / (2 * Real.pi)) f.toLp
  have hreal : ∀ x : ℝ, (f - g) x = 0 := fun x ↦ by
    have heq := f.isPaleyWiener.eq_paleyWienerExt_of_continuous
      (f.continuous.comp Complex.continuous_ofReal) x
    have hto : f.isPaleyWiener.memLp_two.toLp (⇑f ∘ Complex.ofReal) = f.toLp :=
      Lp.ext (f.isPaleyWiener.memLp_two.coeFn_toLp.trans f.coeFn_toLp.symm)
    rw [hto] at heq; exact sub_eq_zero.mpr heq
  exact sub_eq_zero.mp (eq_zero_of_eq_zero_on_real
    (f.differentiable.sub (Lp.differentiable_paleyWienerExt _ _)) hreal z)

/-- The `L²(ℝ)` restriction map `toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (σ := σ)) := fun f g hfg ↦
  ext fun z ↦ by rw [f.eq_paleyWienerExt z, g.eq_paleyWienerExt z, hfg]

/-- Normed additive abelian group structure on `PaleyWienerSpace σ` induced by `L²(ℝ)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PaleyWienerSpace σ) :=
  NormedAddCommGroup.induced (PaleyWienerSpace σ) (Lp ℂ 2 (volume : Measure ℝ)) toLp toLp_injective

/-- Complex normed-space structure on `PaleyWienerSpace σ`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (PaleyWienerSpace σ) :=
  NormedSpace.induced ℂ (PaleyWienerSpace σ) (Lp ℂ 2 (volume : Measure ℝ)) toLp

/-- Real normed-space structure on `PaleyWienerSpace σ`. -/
instance instNormedSpaceReal : NormedSpace ℝ (PaleyWienerSpace σ) := NormedSpace.complexToReal

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PaleyWienerSpace σ) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

/-- Inner product on `PaleyWienerSpace σ` induced by `L²(ℝ, ℂ)`. -/
instance instInner : Inner ℂ (PaleyWienerSpace σ) := ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℂ⟩

private lemma inner_eq_toLp (f g : PaleyWienerSpace σ) : ⟪f, g⟫_ℂ = ⟪f.toLp, g.toLp⟫_ℂ := rfl

/-- Complex inner-product-space structure on `PaleyWienerSpace σ`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (PaleyWienerSpace σ) where
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toLp
  conj_inner_symm f g := inner_conj_symm f.toLp g.toLp
  add_left f g h := by simp only [inner_eq_toLp, map_add, inner_add_left]
  smul_left f g c := by simp only [inner_eq_toLp, map_smul, inner_smul_left]

@[simp, grind =] theorem norm_toLp (f : PaleyWienerSpace σ) : ‖f.toLp‖ = ‖f‖ := rfl

@[simp, grind =] theorem inner_toLp (f g : PaleyWienerSpace σ) : ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ :=
  rfl

/-- Squared `PaleyWienerSpace` norm as the `L²(ℝ)` integral `∫ x : ℝ, ‖f x‖ ^ 2`. -/
theorem norm_sq_eq_integral (f : PaleyWienerSpace σ) : ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [← norm_toLp, (inner_self_eq_norm_sq (𝕜 := ℂ) f.toLp).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner f.toLp f.toLp)]
  exact integral_congr_ae (f.coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [hx]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

/-- `PaleyWienerSpace` inner product as the `L²(ℝ)` integral `∫ x : ℝ, star (f x) * g x`. -/
theorem inner_eq_integral (f g : PaleyWienerSpace σ) :
    ⟪f, g⟫_ℂ = ∫ x : ℝ, star (f x) * g x := by
  rw [inner_eq_toLp, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp, g.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- `toLp` bundled as a complex linear isometry `PaleyWienerSpace σ →ₗᵢ[ℂ] Lp ℂ 2 volume`. -/
def toLpLinearIsometry : PaleyWienerSpace σ →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := toLp
  norm_map' _ := rfl

/-- Second-countability of `PaleyWienerSpace σ` inherited via `toLpLinearIsometry`. -/
instance instSecondCountableTopology : SecondCountableTopology (PaleyWienerSpace σ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact toLpLinearIsometry.isometry.isUniformInducing.isInducing.secondCountableTopology

/-- Separability of `PaleyWienerSpace σ` for every `σ : ℝ`. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace (PaleyWienerSpace σ) := inferInstance

end HilbertSpace

/-! ### 5. Unitary Angular-Frequency Fourier Equivalence and Reproducing Kernel -/

section FourierAndRKHS

private lemma norm_exp_I_mul_le_of_mem_Icc {σ : ℝ} (z : ℂ) {t : ℝ} (ht : t ∈ Icc (-σ) σ) :
    ‖Complex.exp (Complex.I * z * (t : ℂ))‖ ≤ Real.exp (σ * |z.im|) := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * z * (t : ℂ)).re = -(z.im * t) := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre]; refine Real.exp_le_exp.mpr ?_
  calc -(z.im * t) ≤ |-(z.im * t)| := le_abs_self _
    _ = |z.im| * |t| := by rw [abs_neg, abs_mul]
    _ ≤ |z.im| * σ := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
    _ = σ * |z.im| := mul_comm _ _

private lemma hasDerivAt_integral_Icc_exp {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * z * (t : ℂ)))
      (∫ t in Icc (-σ) σ,
        F t * (Complex.exp (Complex.I * z₀ * (t : ℂ)) * (Complex.I * (t : ℂ)))) z₀ := by
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hF_int : Integrable (⇑F) μ := (Lp.memLp F).integrable one_le_two
  let G : ℂ → ℝ → ℂ := fun z t ↦ F t * Complex.exp (Complex.I * z * (t : ℂ))
  let G' : ℂ → ℝ → ℂ :=
    fun z t ↦ F t * (Complex.exp (Complex.I * z * (t : ℂ)) * (Complex.I * (t : ℂ)))
  let C : ℝ := σ * Real.exp (σ * (‖z₀‖ + 1))
  have hG_int : Integrable (G z₀) μ :=
    IntegrableOn.mul_continuousOn hF_int (Continuous.continuousOn (by fun_prop)) isCompact_Icc
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ ball z₀ 1, ‖G' z t‖ ≤ C * ‖F t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
    have hzim : |z.im| ≤ ‖z₀‖ + 1 :=
      (Complex.abs_im_le_norm z).trans
        ((dist_zero_right z).symm.trans_le ((dist_triangle z z₀ 0).trans
          (by rw [dist_zero_right]; linarith [mem_ball.mp hz])))
    have hexp : ‖Complex.exp (Complex.I * z * (t : ℂ))‖ ≤ Real.exp (σ * (‖z₀‖ + 1)) :=
      (norm_exp_I_mul_le_of_mem_Icc z ht).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzim hσ))
    have ht_le : ‖Complex.I * (t : ℂ)‖ ≤ σ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ht
    dsimp only [G', C]; rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hexp ht_le (norm_nonneg _) (Real.exp_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun _ ↦
      hF_int.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    hG_int (hF_int.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    h_bound (hF_int.norm.const_mul C) (.of_forall fun t z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (t : ℂ)) (Complex.I * (t : ℂ)) z := by
        simpa [mul_comm, mul_assoc] using
          ((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)
      exact (hlin.cexp).const_mul (F t))).2

private lemma memLp_indicator_restrict {σ : ℝ} (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    MemLp ((Icc (-σ) σ).indicator ⇑F) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)

private lemma integrable_indicator_restrict {σ : ℝ} (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    Integrable ((Icc (-σ) σ).indicator ⇑F) (volume : Measure ℝ) := by
  have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact IntegrableOn.integrable_indicator ((Lp.memLp F).integrable one_le_two) measurableSet_Icc

private lemma bochnerFourierInv_indicator_eq {σ : ℝ}
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) (x : ℝ) :
    bochnerFourierInv ((Icc (-σ) σ).indicator ⇑F) x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) := by
  rw [bochnerFourierInv_apply, Module.finrank_self, Nat.cast_one]
  have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  rw [hpow, Complex.real_smul, Complex.ofReal_inv, ← integral_indicator measurableSet_Icc]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-σ) σ
  · simp only [indicator_of_mem ht, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [mul_comm]; congr 2; push_cast; ring
  · simp [indicator_of_notMem ht]

/-- Angular-frequency Paley–Wiener synthesis map `F ↦ (2π)^{-1/2} ∫_{-σ}^σ F(t) e^{izt} dt` from
`L²([-σ, σ], ℂ)` into `PaleyWienerSpace σ` (`0 ≤ σ`). -/
def paleyWienerFourierInv {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) : PaleyWienerSpace σ where
  toFun z := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * z * (t : ℂ))
  differentiable' z := ((hasDerivAt_integral_Icc_exp hσ F z).const_mul _).differentiableAt
  hasExponentialTypeLE' := by
    have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hF_int := (Lp.memLp F).integrable one_le_two
    refine Complex.HasExponentialTypeLE.of_norm_le_exp_mul_abs_im hσ
      (A := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Icc (-σ) σ, ‖F t‖) fun z ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_assoc, mul_comm (∫ _ in _, _) _]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (IntegrableOn.mul_continuousOn hF_int (Continuous.continuousOn (by fun_prop))
        isCompact_Icc).norm (hF_int.norm.const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [norm_mul, mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_le_of_mem_Icc z ht) (norm_nonneg _)))
  memLp' :=
    (Lp.memLp ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm ((memLp_indicator_restrict F).toLp _))).ae_eq
      (((integrable_indicator_restrict F).coeFn_bochnerPlancherelEquiv_symm_toLp
        (memLp_indicator_restrict F)).mono fun x hx ↦ hx.trans (bochnerFourierInv_indicator_eq F x))

theorem paleyWienerFourierInv_def {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) (z : ℂ) :
    paleyWienerFourierInv hσ F z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * z * (t : ℂ)) := by
  unfold paleyWienerFourierInv; rfl

@[simp, grind =] theorem paleyWienerFourierInv_apply {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) (z : ℂ) :
    paleyWienerFourierInv hσ F z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * z * (t : ℂ)) := by
  unfold paleyWienerFourierInv; rfl

private lemma toLp_paleyWienerFourierInv {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (paleyWienerFourierInv hσ F).toLp = (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
      ((memLp_indicator_restrict F).toLp ((Icc (-σ) σ).indicator ⇑F)) := by
  apply Lp.ext
  filter_upwards [(paleyWienerFourierInv hσ F).coeFn_toLp,
    (integrable_indicator_restrict F).coeFn_bochnerPlancherelEquiv_symm_toLp
      (memLp_indicator_restrict F)] with x hx1 hx2
  exact hx1.trans ((bochnerFourierInv_indicator_eq F x).symm.trans hx2.symm)

private lemma bochnerPlancherel_ae_zero_of_notMem {σ : ℝ} (f : PaleyWienerSpace σ) :
    ∀ᵐ t ∂volume, t ∉ Icc (-σ) σ → (Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp) t = 0 := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
      (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae
      (Lp.isPaleyWiener_iff.mp f.lp_isPaleyWiener)] with t h1 h2 hnot
  have hlt : σ < |t| := by
    by_cases hσ : 0 ≤ σ
    · rw [mem_Icc, ← abs_le] at hnot; exact lt_of_not_ge hnot
    · exact lt_of_lt_of_le (lt_of_not_ge hσ) (abs_nonneg t)
  rw [h1, h2 (by
    rw [smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
      div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hlt (by positivity)), smul_zero]

/-- **Angular-frequency Paley–Wiener Unitary Fourier Equivalence** (`0 ≤ σ`): the isometric
isomorphism `PaleyWienerSpace σ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Icc (-σ) σ))`. -/
def paleyWienerFourier {σ : ℝ} (hσ : 0 ≤ σ) :
    PaleyWienerSpace σ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) :=
  LinearIsometryEquiv.symm
    { toFun := paleyWienerFourierInv hσ
      map_add' := fun F G ↦ ext fun z ↦ by
        have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
        have hcexp : ContinuousOn (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ)))
            (Icc (-σ) σ) := Continuous.continuousOn (by fun_prop)
        have hF_int := IntegrableOn.mul_continuousOn ((Lp.memLp F).integrable one_le_two) hcexp
          isCompact_Icc
        have hG_int := IntegrableOn.mul_continuousOn ((Lp.memLp G).integrable one_le_two) hcexp
          isCompact_Icc
        simp only [paleyWienerFourierInv_apply, add_apply, ← mul_add, ← integral_add hF_int hG_int]
        congr 1; exact integral_congr_ae ((Lp.coeFn_add F G).mono fun t ht ↦ by
          dsimp only; rw [ht, Pi.add_apply, add_mul])
      map_smul' := fun c F ↦ ext fun z ↦ by
        dsimp only [RingHom.id_apply]
        rw [paleyWienerFourierInv_apply, smul_apply, paleyWienerFourierInv_apply,
          mul_left_comm c, ← integral_const_mul c]
        congr 1; exact integral_congr_ae ((Lp.coeFn_smul c F).mono fun t ht ↦ by
          dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc])
      invFun := fun f ↦
        ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp)).restrict (Icc (-σ) σ)).toLp
          (Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp)
      left_inv := fun F ↦ by
        dsimp only
        have hbe : Lp.bochnerPlancherelEquiv ℝ ℂ (paleyWienerFourierInv hσ F).toLp =
            (memLp_indicator_restrict F).toLp ((Icc (-σ) σ).indicator ⇑F) := by
          rw [toLp_paleyWienerFourierInv hσ F, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
        apply Lp.ext
        filter_upwards [((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ
            (paleyWienerFourierInv hσ F).toLp)).restrict (Icc (-σ) σ)).coeFn_toLp,
          ae_restrict_of_ae (hbe ▸ (memLp_indicator_restrict F).coeFn_toLp),
          ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht_mem
        exact ht1.trans (ht2.trans (indicator_of_mem ht_mem _))
      right_inv := fun f ↦ by
        apply toLp_injective; rw [toLp_paleyWienerFourierInv hσ]
        set b := Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp
        let F := ((Lp.memLp b).restrict (Icc (-σ) σ)).toLp b
        suffices (memLp_indicator_restrict F).toLp ((Icc (-σ) σ).indicator ⇑F) = b by
          rw [this, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply]
        apply Lp.ext
        filter_upwards [(memLp_indicator_restrict F).coeFn_toLp,
          (ae_restrict_iff' measurableSet_Icc).mp ((Lp.memLp b).restrict (Icc (-σ) σ)).coeFn_toLp,
          bochnerPlancherel_ae_zero_of_notMem f] with t h1 h2 h3
        rw [h1]; by_cases ht : t ∈ Icc (-σ) σ
        · rw [indicator_of_mem ht, h2 ht]
        · rw [indicator_of_notMem ht, h3 ht]
      norm_map' := fun F ↦ by
        change ‖(paleyWienerFourierInv hσ F).toLp‖ = ‖F‖
        rw [toLp_paleyWienerFourierInv hσ F, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.norm_map,
          Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_indicator_restrict F).coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet] }

@[simp, grind =] theorem paleyWienerFourier_symm_apply {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) (z : ℂ) :
    (paleyWienerFourier hσ).symm F z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ t in Icc (-σ) σ, F t * Complex.exp (Complex.I * z * (t : ℂ)) := by
  unfold paleyWienerFourier; exact paleyWienerFourierInv_apply hσ F z

theorem coeFn_paleyWienerFourier {σ : ℝ} (hσ : 0 ≤ σ) (f : PaleyWienerSpace σ) :
    (paleyWienerFourier hσ f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      (Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp : ℝ → ℂ) := by
  unfold paleyWienerFourier
  exact ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ f.toLp)).restrict (Icc (-σ) σ)).coeFn_toLp

/-- **Paley–Wiener Fourier Inversion Formula** (`0 ≤ σ`). -/
theorem apply_eq_integral_paleyWienerFourier {σ : ℝ} (hσ : 0 ≤ σ)
    (f : PaleyWienerSpace σ) (z : ℂ) :
    f z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ t in Icc (-σ) σ, paleyWienerFourier hσ f t * Complex.exp (Complex.I * z * (t : ℂ)) := by
  conv_lhs => rw [← (paleyWienerFourier hσ).symm_apply_apply f]
  exact paleyWienerFourier_symm_apply hσ (paleyWienerFourier hσ f) z

/-- Hilbert-space completeness of `PaleyWienerSpace σ` for every `σ : ℝ`. -/
instance instCompleteSpace {σ : ℝ} : CompleteSpace (PaleyWienerSpace σ) := by
  by_cases hσ : 0 ≤ σ
  · exact (completeSpace_congr (e := (paleyWienerFourier hσ).toHomeomorph.toEquiv)
      (paleyWienerFourier hσ).isometry.isUniformEmbedding).mpr inferInstance
  · have : Subsingleton (PaleyWienerSpace σ) := subsingleton_of_lt_zero (lt_of_not_ge hσ)
    infer_instance

private lemma memLp_reproducingKernelSpectrum {σ : ℝ} (w : ℂ) :
    MemLp (fun t : ℝ ↦
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * star w * (t : ℂ)))
      2 (volume.restrict (Icc (-σ) σ)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-σ) σ)) := ⟨by simp⟩
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (σ * |w.im|)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show -Complex.I * star w * (t : ℂ) = Complex.I * (-star w) * (t : ℂ) by ring]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_exp_I_mul_le_of_mem_Icc (-star w) ht)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The **Paley–Wiener Reproducing Kernel** `k_w ∈ B²_σ` (`0 ≤ σ`) centered at `w ∈ ℂ`. -/
def reproducingKernel {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) : PaleyWienerSpace σ :=
  (paleyWienerFourier hσ).symm ((memLp_reproducingKernelSpectrum w).toLp fun t : ℝ ↦
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * star w * (t : ℂ)))

/-- Spectral formula for `reproducingKernel hσ w`: `(2π)^{-1/2} exp (-i w̄ t)` a.e. on `[-σ, σ]`. -/
theorem coeFn_paleyWienerFourier_reproducingKernel {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) :
    (paleyWienerFourier hσ (reproducingKernel hσ w) : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * star w * (t : ℂ)) := by
  unfold reproducingKernel; rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_reproducingKernelSpectrum w).coeFn_toLp

private lemma integral_Icc_exp_I_mul {σ : ℝ} (hσ : 0 ≤ σ) (u : ℂ) :
    (∫ t in Icc (-σ) σ, Complex.exp (Complex.I * u * (t : ℂ))) =
      2 * (σ : ℂ) * PaperLib.Complex.sinc ((σ : ℂ) * u) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -σ ≤ σ)]
  by_cases hsu : (σ : ℂ) * u = 0
  · rcases mul_eq_zero.mp hsu with hσ0 | hu0
    · have h0 := Complex.ofReal_eq_zero.mp hσ0; subst h0; simp
    · subst hu0
      simp only [mul_zero, zero_mul, Complex.exp_zero, PaperLib.Complex.sinc_zero, mul_one,
        intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
      push_cast; ring
  · have hσC : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul hsu
    have hu : u ≠ 0 := right_ne_zero_of_mul hsu
    have hIu : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu
    let G : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * u * (t : ℂ)) / (Complex.I * u)
    have hG_deriv : ∀ t ∈ uIcc (-σ) σ,
        HasDerivAt G (Complex.exp (Complex.I * u * (t : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * u * (s : ℂ)) (Complex.I * u) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * u)
      convert hlin.cexp.div_const (Complex.I * u) using 1; field_simp [hIu]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (Continuous.intervalIntegrable (by fun_prop) (-σ) σ),
      PaperLib.Complex.sinc_of_ne_zero hsu]
    dsimp only [G]
    have hsin : Complex.exp (Complex.I * u * (σ : ℂ)) -
        Complex.exp (Complex.I * u * ((-σ : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((σ : ℂ) * u) := by
      rw [Complex.sin]; push_cast
      rw [show -((σ : ℂ) * u) * Complex.I = -(Complex.I * u * (σ : ℂ)) by ring,
        show (σ : ℂ) * u * Complex.I = Complex.I * u * (σ : ℂ) by ring,
        show Complex.I * u * -(σ : ℂ) = -(Complex.I * u * (σ : ℂ)) by ring]
      ring_nf; simp [Complex.I_sq]; ring
    rw [← sub_div, hsin]; field_simp [hu, hsu, hσC, Complex.I_ne_zero]

/-- Closed-form sinc formula for `reproducingKernel`:
`reproducingKernel hσ w z = (σ / π) * PaperLib.Complex.sinc (σ * (z - star w))`. -/
@[simp, grind =] theorem reproducingKernel_apply {σ : ℝ} (hσ : 0 ≤ σ) (w z : ℂ) :
    reproducingKernel hσ w z =
      ((σ / Real.pi : ℝ) : ℂ) * PaperLib.Complex.sinc ((σ : ℂ) * (z - star w)) := by
  unfold reproducingKernel; rw [paleyWienerFourier_symm_apply]
  have hint_eq : (∫ t in Icc (-σ) σ, ((memLp_reproducingKernelSpectrum (σ := σ) w).toLp fun t : ℝ ↦
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * star w * (t : ℂ))) t *
        Complex.exp (Complex.I * z * (t : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ t in Icc (-σ) σ, Complex.exp (Complex.I * (z - star w) * (t : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [(memLp_reproducingKernelSpectrum (σ := σ) w).coeFn_toLp] with t ht
    rw [ht, mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hint_eq, ← mul_assoc, integral_Icc_exp_I_mul hσ (z - star w)]
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by norm_cast; exact Real.mul_self_sqrt (by positivity)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; rw [← mul_inv, hsq]; field_simp [hpi]

/-- Quotient sine formula for `reproducingKernel` away from `star w`. -/
theorem reproducingKernel_apply_of_ne {σ : ℝ} (hσ : 0 ≤ σ) {w z : ℂ} (h : z ≠ star w) :
    reproducingKernel hσ w z =
      Complex.sin ((σ : ℂ) * (z - star w)) / ((Real.pi : ℂ) * (z - star w)) := by
  rw [reproducingKernel_apply]
  have hsub : z - star w ≠ 0 := sub_ne_zero.mpr h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hσ0 : σ = 0
  · subst hσ0; simp
  · have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ0
    rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hσC hsub)]
    push_cast; field_simp [hpi, hσC, hsub]

/-- **Reproducing Property (left)**: `⟪reproducingKernel hσ w, f⟫_ℂ = f w`. -/
@[simp, grind =] theorem inner_reproducingKernel_left {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ)
    (f : PaleyWienerSpace σ) : ⟪reproducingKernel hσ w, f⟫_ℂ = f w := by
  rw [← (paleyWienerFourier hσ).inner_map_map, L2.inner_def,
    apply_eq_integral_paleyWienerFourier hσ f w, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_paleyWienerFourier_reproducingKernel hσ w] with t ht
  rw [ht, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    show (starRingEnd ℂ) (-Complex.I * star w * (t : ℂ)) = Complex.I * w * (t : ℂ) by
      simp [map_mul] ]
  ring

/-- **Reproducing Property (right)**: `⟪f, reproducingKernel hσ w⟫_ℂ = star (f w)`. -/
@[simp, grind =] theorem inner_reproducingKernel_right {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ)
    (f : PaleyWienerSpace σ) : ⟪f, reproducingKernel hσ w⟫_ℂ = star (f w) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left, Complex.star_def]

/-- For every `0 < σ` and `w : ℂ`, `reproducingKernel hσ.le w` is nonzero in
`PaleyWienerSpace σ`. -/
theorem reproducingKernel_ne_zero {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    reproducingKernel hσ.le w ≠ 0 := fun h0 ↦ by
  have heval : reproducingKernel hσ.le w (star w) = 0 := by rw [h0, zero_apply]
  rw [reproducingKernel_apply, sub_self, mul_zero, PaperLib.Complex.sinc_zero, mul_one,
    Complex.ofReal_eq_zero] at heval
  linarith [div_pos hσ Real.pi_pos]

/-- **Point-Evaluation Cauchy–Schwarz Bound**: `‖f w‖ ≤ ‖reproducingKernel hσ w‖ * ‖f‖`. -/
theorem norm_eval_le {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) (f : PaleyWienerSpace σ) :
    ‖f w‖ ≤ ‖reproducingKernel hσ w‖ * ‖f‖ := by
  rw [← inner_reproducingKernel_left hσ w f]; exact norm_inner_le_norm _ _

/-- Squared norm of `reproducingKernel hσ w` for real evaluation points (`w.im = 0`). -/
theorem norm_reproducingKernel_sq_of_im_eq_zero {σ : ℝ} (hσ : 0 ≤ σ) {w : ℂ} (hw : w.im = 0) :
    ‖reproducingKernel hσ w‖ ^ 2 = σ / Real.pi := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) (reproducingKernel hσ w)).symm,
    inner_reproducingKernel_left, reproducingKernel_apply, Complex.star_def,
    Complex.conj_eq_iff_im.mpr hw, sub_self, mul_zero, PaperLib.Complex.sinc_zero, mul_one,
    RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- **Shannon Orthonormal Family** in `PaleyWienerSpace σ` (`0 < σ`). -/
theorem orthonormal_shannonKernel {σ : ℝ} (hσ : 0 < σ) :
    Orthonormal ℂ (fun n : ℤ ↦ ((Real.sqrt (Real.pi / σ) : ℝ) : ℂ) •
      reproducingKernel hσ.le (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_smul_left, inner_smul_right, inner_reproducingKernel_left, reproducingKernel_apply,
    Complex.conj_ofReal, show star (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ) =
      (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ) from Complex.conj_ofReal _]
  have harg : (σ : ℂ) * ((((m : ℝ) * (Real.pi / σ) : ℝ) : ℂ) -
      (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)) = ((((m - n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by
    push_cast; have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'; field_simp [hσC]
  have hmul1 : ((Real.sqrt (Real.pi / σ) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / σ) : ℝ) : ℂ) *
      ((σ / Real.pi : ℝ) : ℂ) = 1 := by
    norm_cast; rw [Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hσ.le)]
    field_simp [Real.pi_ne_zero, hσ.ne']
  rw [harg, ← mul_assoc, ← mul_assoc, hmul1, one_mul, PaperLib.Complex.sinc_ofReal]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hne := mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)) Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero]

/-- For every `0 < σ`, `PaleyWienerSpace σ` contains two orthonormal vectors. -/
theorem exists_two_orthonormal_paleyWienerSpace {σ : ℝ} (hσ : 0 < σ) :
    ∃ u v : PaleyWienerSpace σ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 :=
  have h := orthonormal_shannonKernel hσ; ⟨_, _, h.1 0, h.1 1, h.2 (by decide : (0 : ℤ) ≠ 1)⟩

/-- For every `0 < σ`, `PaleyWienerSpace σ` is nontrivial. -/
theorem nontrivial_of_pos {σ : ℝ} (hσ : 0 < σ) : Nontrivial (PaleyWienerSpace σ) :=
  ⟨⟨reproducingKernel hσ.le 0, 0, reproducingKernel_ne_zero hσ 0⟩⟩

/-- For every `0 < σ`, `PaleyWienerSpace σ` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_of_pos {σ : ℝ} (hσ : 0 < σ) :
    ¬ FiniteDimensional ℂ (PaleyWienerSpace σ) := fun _ ↦
  have : Finite ℤ := (orthonormal_shannonKernel hσ).linearIndependent.finite; not_finite ℤ
end FourierAndRKHS
/-! ### 6. Separating Witnesses and Sharpness Counterexamples -/
/-- Positive benchmark witness on `B²_π`: `reproducingKernel π_nonneg 0 0 = 1`. -/
theorem reproducingKernel_pi_zero_apply_zero : reproducingKernel Real.pi_pos.le 0 0 = 1 := by
  rw [reproducingKernel_apply, star_zero, sub_zero, mul_zero, PaperLib.Complex.sinc_zero, mul_one,
    div_self Real.pi_ne_zero, Complex.ofReal_one]
end PaleyWienerSpace
end MeasureTheory

namespace Complex

/-- Exact exponential type of `z ↦ exp (c * z)`: `expGrowthType (fun z ↦ exp (c * z)) = ‖c‖`. -/
theorem expGrowthType_exp_mul (c : ℂ) :
    expGrowthType (fun z : ℂ ↦ Complex.exp (c * z)) = ‖c‖ := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (c * z)
  have hle_type : HasExponentialTypeLE ‖c‖ f :=
    HasExponentialTypeLE.of_norm_le_exp (A := 1) fun z ↦ by
      rw [one_mul, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm (c * z)).trans_eq (norm_mul c z))
  have hub : expGrowthType f ≤ ‖c‖ :=
    ((hasExponentialTypeLE_iff_expGrowthType_le (norm_nonneg c)).mp hle_type).2
  by_cases hc : c = 0
  · change expGrowthType f = ‖c‖
    rw [hc, norm_zero] at hub ⊢; exact le_antisymm hub (expGrowthType_nonneg f)
  · refine le_antisymm hub ?_
    obtain ⟨A₀, B₀, hA₀, hB₀, hb₀⟩ := hle_type.hasExponentialType
    refine le_csInf ⟨B₀, hB₀, A₀, hA₀, hb₀⟩ fun B ⟨_, A, _, hb⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    let d : ℝ := ‖c‖ * (‖c‖ - B)
    have hd : 0 < d := mul_pos (norm_pos_iff.mpr hc) (sub_pos.mpr hlt)
    let M : ℝ := max A 1; have hM1 : 1 ≤ M := le_max_right A 1
    let t : ℝ := (Real.log M + 1) / d
    have ht : 0 < t := div_pos (by linarith [Real.log_nonneg hM1]) hd
    have hval := hb ((t : ℂ) * star c); dsimp only at hval
    have hc_eq : c * ((t : ℂ) * star c) = ((t * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul]
    have hnorm_eq : ‖(t : ℂ) * star c‖ = t * ‖c‖ := by
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [hc_eq, Complex.norm_exp, Complex.ofReal_re, hnorm_eq] at hval
    have hdiv : Real.exp (t * d) ≤ A := by
      rw [show t * ‖c‖ ^ 2 = t * d + B * (t * ‖c‖) by simp [d]; ring, Real.exp_add] at hval
      exact le_of_mul_le_mul_right hval (Real.exp_pos _)
    rw [div_mul_cancel₀ _ hd.ne', Real.exp_add,
      Real.exp_log (lt_of_lt_of_le zero_lt_one hM1)] at hdiv
    nlinarith [le_max_left A 1, Real.one_lt_exp_iff.mpr zero_lt_one]

/-- Witness: `z ↦ exp (2 i z)` has exact exponential type `2`. -/
theorem expGrowthType_exp_two_I :
    expGrowthType (fun z : ℂ ↦ Complex.exp (2 * Complex.I * z)) = 2 := by
  simpa using expGrowthType_exp_mul (2 * Complex.I)

/-- Negative witness: `z ↦ exp (2 i z)` fails `HasExponentialTypeLE 1`. -/
theorem not_hasExponentialTypeLE_one_exp_two_I :
    ¬ HasExponentialTypeLE 1 (fun z : ℂ ↦ Complex.exp (2 * Complex.I * z)) := fun h ↦ by
  have hle := ((hasExponentialTypeLE_iff_expGrowthType_le zero_le_one).mp h).2
  rw [expGrowthType_exp_two_I] at hle; norm_num at hle

/-- The entire complex Gaussian `z ↦ exp (-z ^ 2)` restricts to an `L²(ℝ)` function. -/
theorem memLp_two_exp_neg_sq : MemLp (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (Continuous.aestronglyMeasurable (by fun_prop))).mpr
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).congr (.of_forall fun x ↦ ?_))
  dsimp only; rw [Complex.norm_exp, ← Real.exp_natCast_mul]; congr 1
  rw [show -(x : ℂ) ^ 2 = ((-(x ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  push_cast; ring

/-- Sharpness witness: `z ↦ exp (-z ^ 2)` is entire and in `L²(ℝ)`, yet `¬ HasExponentialType`. -/
theorem not_hasExponentialType_exp_neg_sq :
    ¬ HasExponentialType (fun z : ℂ ↦ Complex.exp (-z ^ 2)) := by
  rintro ⟨A, B, _, _, hb⟩
  let M : ℝ := max A 1; have hM1 : 1 ≤ M := le_max_right A 1
  let t : ℝ := B + Real.log M + 1
  have ht1 : 1 ≤ t := by linarith [Real.log_nonneg hM1]
  have hval := hb ((t : ℂ) * Complex.I); dsimp only at hval
  have hsq_eq : -((t : ℂ) * Complex.I) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hnorm_eq : ‖(t : ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht1)]
  rw [hsq_eq, Complex.norm_exp, Complex.ofReal_re, hnorm_eq] at hval
  have hdiff_ge : Real.log M + 1 ≤ t ^ 2 - B * t :=
    (one_mul (Real.log M + 1)).symm.trans_le
      ((mul_le_mul_of_nonneg_right ht1 (by linarith [Real.log_nonneg hM1])).trans_eq
        (by simp [t]; ring))
  have hdiv : Real.exp (t ^ 2 - B * t) ≤ A := by
    rw [show t ^ 2 = (t ^ 2 - B * t) + B * t by ring, Real.exp_add] at hval
    exact le_of_mul_le_mul_right hval (Real.exp_pos _)
  have hgt : M * Real.exp 1 ≤ A :=
    (by rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hM1)] :
      M * Real.exp 1 = Real.exp (Real.log M + 1)).trans_le
      ((Real.exp_le_exp.mpr hdiff_ge).trans hdiv)
  nlinarith [le_max_left A 1, Real.one_lt_exp_iff.mpr zero_lt_one]

end Complex
