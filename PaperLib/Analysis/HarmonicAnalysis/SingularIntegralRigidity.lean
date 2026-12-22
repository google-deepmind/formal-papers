module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Scaling Rigidity of Translation- and Dilation-Invariant Singular Integral Operators

A fundamental rigidity principle in Euclidean harmonic analysis (Loukas Grafakos,
*Classical Fourier Analysis*, 3rd ed., Springer GTM 249, Chapter 2 & Chapter 4; Elias M. Stein,
*Singular Integrals and Differentiability Properties of Functions*, Chapter II) states that a
nontrivial operator on $\mathbb{R}^n$ that commutes with positive dilations—in particular, a
Calderón–Zygmund principal-value singular integral operator
$$(T_\Omega f)(x) = \lim_{\varepsilon \to 0^+}
  \int_{\|y\| > \varepsilon} \frac{\Omega(y / \|y\|)}{\|y\|^n}\,f(x - y)\,\mathrm{d}\mu(y)$$
—can map $L^p(\mu)$ boundedly into $L^q(\mu)$ only when $p = q$. More generally, a nontrivial
operator homogeneous of degree $\alpha \in \mathbb{R}$ under positive dilations forces the
Hardy–Littlewood–Sobolev scaling relation $\frac{1}{p} - \frac{1}{q} = \frac{\alpha}{n}$.

This module develops this rigidity theorem on any nontrivial finite-dimensional real normed space
$E$ (of dimension $d = \dim_{\mathbb{R}} E \ge 1$), equipped with an additive Haar measure $\mu$
and complex normed (in particular, Banach) target space $F$:

1. **General $L^p$ dilation scaling** (`MeasureTheory.eLpNorm_comp_smul`,
   `MeasureTheory.eLpNorm_comp_smul_of_pos`): for every $p \in [0, \infty]$ and $t \ne 0$,
   $$\|g(t\,\cdot)\|_{L^p(\mu)} = |t^d|^{-1/p} \|g\|_{L^p(\mu)}.$$
2. **Homogeneous scaling rigidity** (`MeasureTheory.eq_of_rpow_scaling_le`,
   `MeasureTheory.sub_inv_eq_of_dilation_homogeneous_eLpNorm_le`,
   `MeasureTheory.eq_exponents_of_dilation_comm_eLpNorm_le`): testing an $L^p \to L^q$ estimate on
   dilated inputs $f_t(z) = f(t z)$ for all $t > 0$ yields the exact scaling relation
   $(1/p).\mathrm{toReal} - (1/q).\mathrm{toReal} = \alpha / d$, and hence $p = q$ whenever
   $\alpha = 0$ and $p, q \ne 0$ (in particular, $1 \le p, q \le \infty$).
3. **Calderón–Zygmund singular integral operators** (`MeasureTheory.singularIntegralTrunc`,
   `MeasureTheory.singularIntegralPV`): we prove exact translation invariance and positive
   dilation commutation for $F$-valued functions with respect to any additive Haar measure $\mu$,
   and deduce Grafakos's $L^p \to L^q$ rigidity theorem on arbitrary dilation-invariant classes
   $\mathcal{S}$, on Schwartz spaces $\mathcal{S}(E; F)$, and on $\mathbb{R}^n$.
4. **Witnesses and sharpness**: we compute the explicit nonzero 1D Hilbert principal-value
   singular integral of $x \mapsto x e^{-x^2}$ at $x = 0$ (yielding $-\sqrt{\pi} \ne 0$), and
   verify that when $\Omega = 0$ the $L^p \to L^q$ bound holds for every pair $(p, q)$ including
   $p = 1 \ne 2 = q$, demonstrating sharpness of the nontriviality hypothesis.

## Main declarations

* `MeasureTheory.eLpNorm_comp_smul`, `MeasureTheory.eLpNorm_comp_smul_of_pos`: exact $L^p$
  dilation scaling law for all $p \in [0, \infty]$ on finite-dimensional real normed spaces with
  an additive Haar measure.
* `MeasureTheory.eq_of_rpow_scaling_le`: real exponent rigidity from a scaling inequality over all
  $t > 0$.
* `MeasureTheory.sub_inv_eq_of_dilation_homogeneous_eLpNorm_le`,
  `MeasureTheory.eq_exponents_of_dilation_comm_eLpNorm_le`: general scaling rigidity for
  dilation-homogeneous and dilation-commuting operators.
* `MeasureTheory.singularIntegralTrunc`, `MeasureTheory.singularIntegralPV`: truncated and
  principal-value Calderón–Zygmund singular integral operators for vector-valued functions and
  arbitrary measures on finite-dimensional real normed spaces.
* `MeasureTheory.singularIntegralTrunc_translate`, `MeasureTheory.singularIntegralPV_translate`:
  translation invariance.
* `MeasureTheory.singularIntegralTrunc_dilation`, `MeasureTheory.singularIntegralPV_dilation`:
  commutation with positive dilations for additive Haar measures.
* `MeasureTheory.singularIntegralPV_eq_exponents_of_eLpNorm_le`,
  `MeasureTheory.singularIntegralPV_schwartz_eq_exponents`,
  `MeasureTheory.singularIntegralPV_euclideanSpace_eq_exponents`: Grafakos's singular integral
  $L^p \to L^q$ rigidity theorem forcing $p = q$.
* `MeasureTheory.singularIntegralPV_hilbert_oddGaussian_zero`,
  `MeasureTheory.singularIntegralPV_zero_kernel_eLpNorm_le`,
  `MeasureTheory.exists_ne_exponents_singularIntegralPV_zero_kernel`: nontrivial Hilbert-kernel
  witness and sharpness counterexample for $\Omega = 0$.
-/

public section

open scoped ENNReal NNReal Pointwise
open Filter Set Topology

namespace MeasureTheory

section Scaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- **General $L^p$ dilation scaling law**: for any additive Haar measure `μ` on a
finite-dimensional real normed space `E`, any `p : ℝ≥0∞`, and any nonzero `t : ℝ`,
`eLpNorm (fun x ↦ g (t • x)) p μ = ENNReal.ofReal (|t ^ d|⁻¹ ^ (1 / p).toReal) * eLpNorm g p μ`. -/
theorem eLpNorm_comp_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → F) (p : ℝ≥0∞) {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (fun x : E ↦ g (t • x)) p μ =
      ENNReal.ofReal (|t ^ Module.finrank ℝ E|⁻¹ ^ (1 / p).toReal) * eLpNorm g p μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 t ht)).toMeasurableEquiv
  have h1 : eLpNorm (g ∘ e) p μ = eLpNorm g p (Measure.map e μ) :=
    (e.measurableEmbedding.eLpNorm_map_measure (g := g) (p := p) (μ := μ)).symm
  have hpos : 0 < |t ^ Module.finrank ℝ E|⁻¹ :=
    inv_pos.mpr (abs_pos.mpr (pow_ne_zero _ ht))
  have hmap : Measure.map e μ = ENNReal.ofReal |t ^ Module.finrank ℝ E|⁻¹ • μ := by
    change Measure.map (fun x : E ↦ t • x) μ = _
    rw [Measure.map_addHaar_smul μ ht, abs_inv]
  have hc : ENNReal.ofReal |t ^ Module.finrank ℝ E|⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [show (fun x : E ↦ g (t • x)) = g ∘ e from rfl, h1, hmap,
    eLpNorm_smul_measure_of_ne_zero hc g p μ, smul_eq_mul, ← ENNReal.ofReal_rpow_of_pos hpos]

/-- Positive-dilation specialization of `eLpNorm_comp_smul`. -/
theorem eLpNorm_comp_smul_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → F) (p : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x : E ↦ g (t • x)) p μ =
      ENNReal.ofReal (((t ^ Module.finrank ℝ E)⁻¹) ^ (1 / p).toReal) * eLpNorm g p μ := by
  rw [eLpNorm_comp_smul μ g p ht.ne', abs_of_pos (pow_pos ht _)]

/-- **Exponent rigidity from a real scaling inequality**: if `0 < A`, `0 ≤ K`, `d ≠ 0`, and
`(t ^ d)⁻¹ ^ α * A ≤ (t ^ d)⁻¹ ^ β * K` for all `t > 0`, then `α = β`. -/
theorem eq_of_rpow_scaling_le {d : ℕ} (hd : d ≠ 0) {A K α β : ℝ}
    (hA : 0 < A) (hK : 0 ≤ K)
    (hscale : ∀ t : ℝ, 0 < t → ((t ^ d : ℝ)⁻¹) ^ α * A ≤ ((t ^ d : ℝ)⁻¹) ^ β * K) :
    α = β := by
  by_contra hne
  let B : ℝ := K + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := β - α
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let s : ℝ := (A / (2 * B)) ^ δ⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hA (mul_pos zero_lt_two hB)) _
  let t : ℝ := s⁻¹ ^ ((1 : ℝ) / d)
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hs) _
  have htn : (t ^ d : ℝ)⁻¹ = s := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [← Real.rpow_natCast t d, ← Real.rpow_mul (inv_nonneg.mpr hs.le),
      one_div_mul_cancel hd0, Real.rpow_one, inv_inv]
  have hs0 := hscale t ht
  rw [htn] at hs0
  have hmul : s ^ β = s ^ α * s ^ δ := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp only [δ]
    ring
  have hstep : s ^ α * A ≤ s ^ α * (B * s ^ δ) := by
    calc s ^ α * A ≤ s ^ β * K := hs0
      _ = s ^ α * (K * s ^ δ) := by rw [hmul]; ring
      _ ≤ s ^ α * (B * s ^ δ) := by
        gcongr
        dsimp only [B]
        linarith
  have hle : A ≤ B * s ^ δ := le_of_mul_le_mul_left hstep (Real.rpow_pos_of_pos hs _)
  have hpow : B * s ^ δ = A / 2 := by
    dsimp only [s]
    rw [← Real.rpow_mul (div_nonneg hA.le (mul_nonneg zero_lt_two.le hB.le)),
      inv_mul_cancel₀ hδ, Real.rpow_one]
    field_simp
  linarith

/-- **General homogeneous scaling rigidity**: if an operator `T` on a dilation-closed family `S`
of functions `E → F` into `E → G` (with `Nontrivial E`) satisfies
`eLpNorm (T (f ∘ (t • ·))) q μ = ENNReal.ofReal (t ^ (-α)) * eLpNorm (fun x ↦ T f (t • x)) q μ`
and an $L^p \to L^q$ bound on `S` with a nontrivial finite-$L^p$-norm witness `f ∈ S`, then
`(1 / p).toReal - (1 / q).toReal = α / Module.finrank ℝ E`. -/
theorem sub_inv_eq_of_dilation_homogeneous_eLpNorm_le {G : Type*} [NormedAddCommGroup G]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set (E → F)) (hS_dil : ∀ t : ℝ, 0 < t → ∀ f ∈ S, (fun z : E ↦ f (t • z)) ∈ S)
    (T : (E → F) → (E → G)) {p q : ℝ≥0∞} {α C : ℝ} (hC : 0 ≤ C)
    (hT_hom : ∀ t : ℝ, 0 < t → ∀ f ∈ S,
      eLpNorm (T (fun z : E ↦ f (t • z))) q μ =
        ENNReal.ofReal (t ^ (-α)) * eLpNorm (fun x : E ↦ T f (t • x)) q μ)
    (hT_bound : ∀ h ∈ S, eLpNorm (T h) q μ ≤ ENNReal.ofReal C * eLpNorm h p μ)
    {f : E → F} (hfS : f ∈ S)
    (hf_p : eLpNorm f p μ < ⊤)
    (hTf_pos : 0 < eLpNorm (T f) q μ) :
    (1 / p).toReal - (1 / q).toReal = α / (Module.finrank ℝ E : ℝ) := by
  have hTf_top : eLpNorm (T f) q μ < ⊤ :=
    lt_of_le_of_lt (hT_bound f hfS) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_p)
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hd_ne : Module.finrank ℝ E ≠ 0 := hd_pos.ne'
  have hd_real : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  let d : ℕ := Module.finrank ℝ E
  let A : ℝ := (eLpNorm (T f) q μ).toReal
  let K : ℝ := C * (eLpNorm f p μ).toReal
  have hA : 0 < A := ENNReal.toReal_pos hTf_pos.ne' hTf_top.ne
  have hK : 0 ≤ K := mul_nonneg hC ENNReal.toReal_nonneg
  have hexp : (1 / q).toReal + α / (d : ℝ) = (1 / p).toReal := by
    refine eq_of_rpow_scaling_le hd_ne hA hK fun t ht ↦ ?_
    have hft : (fun z : E ↦ f (t • z)) ∈ S := hS_dil t ht f hfS
    have h1 := hT_bound (fun z : E ↦ f (t • z)) hft
    rw [hT_hom t ht f hfS, eLpNorm_comp_smul_of_pos μ (T f) q ht,
      eLpNorm_comp_smul_of_pos μ f p ht] at h1
    have hpow_eq : t ^ (-α) * ((t ^ d : ℝ)⁻¹) ^ (1 / q).toReal =
        ((t ^ d : ℝ)⁻¹) ^ ((1 / q).toReal + α / (d : ℝ)) := by
      have htd : (t ^ d : ℝ)⁻¹ = t ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast t d, Real.rpow_neg ht.le]
      rw [htd, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1
      have hd' : (d : ℝ) ≠ 0 := hd_real
      field_simp [hd']
      ring
    have hfin : ENNReal.ofReal C *
        (ENNReal.ofReal (((t ^ d : ℝ)⁻¹) ^ (1 / p).toReal) * eLpNorm f p μ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_p.ne)
    have htr := ENNReal.toReal_mono hfin h1
    have htα_nonneg : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
    have hrp_nonneg : ∀ r : ℝ, 0 ≤ ((t ^ d : ℝ)⁻¹) ^ r :=
      fun r ↦ Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg ht.le d)) r
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal htα_nonneg, ENNReal.toReal_ofReal (hrp_nonneg _),
      ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal (hrp_nonneg _)] at htr
    have hL : ((t ^ d : ℝ)⁻¹) ^ ((1 / q).toReal + α / (d : ℝ)) * A =
        t ^ (-α) * (((t ^ d : ℝ)⁻¹) ^ (1 / q).toReal * A) := by
      rw [← hpow_eq]; ring
    have hR : ((t ^ d : ℝ)⁻¹) ^ (1 / p).toReal * K =
        C * (((t ^ d : ℝ)⁻¹) ^ (1 / p).toReal * (eLpNorm f p μ).toReal) := by
      dsimp only [K]; ring
    rw [hL, hR]
    exact htr
  linarith

/-- **Degree-zero dilation-commuting $L^p \to L^q$ rigidity** for nonzero exponents: any
nontrivial operator on a dilation-closed family `S` that commutes with positive dilations and
satisfies an $L^p \to L^q$ bound (`p ≠ 0`, `q ≠ 0`) forces `p = q`. -/
theorem eq_exponents_of_dilation_comm_eLpNorm_le_of_ne_zero {G : Type*} [NormedAddCommGroup G]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set (E → F)) (hS_dil : ∀ t : ℝ, 0 < t → ∀ f ∈ S, (fun z : E ↦ f (t • z)) ∈ S)
    (T : (E → F) → (E → G)) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hT_dil : ∀ t : ℝ, 0 < t → ∀ f ∈ S, ∀ x : E, T (fun z : E ↦ f (t • z)) x = T f (t • x))
    (hT_bound : ∀ h ∈ S, eLpNorm (T h) q μ ≤ ENNReal.ofReal C * eLpNorm h p μ)
    {f : E → F} (hfS : f ∈ S)
    (hf_p : eLpNorm f p μ < ⊤)
    (hTf_pos : 0 < eLpNorm (T f) q μ) :
    p = q := by
  have hsub := sub_inv_eq_of_dilation_homogeneous_eLpNorm_le μ S hS_dil T (α := 0) hC
    (fun t ht g hg ↦ by
      have hfun : T (fun z : E ↦ g (t • z)) = fun x : E ↦ T g (t • x) :=
        funext fun x ↦ hT_dil t ht g hg x
      rw [hfun]
      simp)
    hT_bound hfS hf_p hTf_pos
  simp only [zero_div, sub_eq_zero] at hsub
  have hinveq : (1 / p : ℝ≥0∞) = 1 / q :=
    (ENNReal.toReal_eq_toReal_iff'
      (by simp [one_div, hp])
      (by simp [one_div, hq])).mp hsub
  simpa [one_div] using hinveq

/-- **Degree-zero dilation-commuting $L^p \to L^q$ rigidity**: any nontrivial operator on a
dilation-closed family `S` that commutes with positive dilations and satisfies an $L^p \to L^q$
bound (`1 ≤ p`, `1 ≤ q`) forces `p = q`. -/
theorem eq_exponents_of_dilation_comm_eLpNorm_le {G : Type*} [NormedAddCommGroup G]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set (E → F)) (hS_dil : ∀ t : ℝ, 0 < t → ∀ f ∈ S, (fun z : E ↦ f (t • z)) ∈ S)
    (T : (E → F) → (E → G)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (hT_dil : ∀ t : ℝ, 0 < t → ∀ f ∈ S, ∀ x : E, T (fun z : E ↦ f (t • z)) x = T f (t • x))
    (hT_bound : ∀ h ∈ S, eLpNorm (T h) q μ ≤ ENNReal.ofReal C * eLpNorm h p μ)
    {f : E → F} (hfS : f ∈ S)
    (hf_p : eLpNorm f p μ < ⊤)
    (hTf_pos : 0 < eLpNorm (T f) q μ) :
    p = q :=
  eq_exponents_of_dilation_comm_eLpNorm_le_of_ne_zero μ S hS_dil T
    (fun h ↦ not_le_of_gt zero_lt_one (h ▸ hp))
    (fun h ↦ not_le_of_gt zero_lt_one (h ▸ hq))
    hC hT_dil hT_bound hfS hf_p hTf_pos

end Scaling

section SingularIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Truncated Calderón–Zygmund singular integral operator on a finite-dimensional real normed space
`E` with measure `μ` and complex normed target `F`:
`(singularIntegralTrunc μ Ω ε f) x = ∫_{‖y‖ > ε} (Ω(y / ‖y‖) / ‖y‖^d) • f(x - y) dμ(y)`,
where `d = Module.finrank ℝ E`. -/
@[nolint unusedArguments]
noncomputable def singularIntegralTrunc [FiniteDimensional ℝ E] (μ : Measure E) (Ω : E → ℂ)
    (ε : ℝ) (f : E → F) (x : E) : F :=
  ∫ y in {y : E | ε < ‖y‖},
    (Ω (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ E) • f (x - y) ∂μ

variable [FiniteDimensional ℝ E]

/-- Unfolding lemma for `singularIntegralTrunc`. -/
theorem singularIntegralTrunc_def (μ : Measure E) (Ω : E → ℂ) (ε : ℝ) (f : E → F) (x : E) :
    singularIntegralTrunc μ Ω ε f x =
      ∫ y in {y : E | ε < ‖y‖},
        (Ω (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ E) • f (x - y) ∂μ := by
  rw [singularIntegralTrunc]

/-- Principal-value Calderón–Zygmund singular integral operator on a finite-dimensional real normed
space `E` with measure `μ` and complex normed target `F`:
`(singularIntegralPV μ Ω f) x = lim_{ε → 0⁺} singularIntegralTrunc μ Ω ε f x`. -/
noncomputable def singularIntegralPV (μ : Measure E) (Ω : E → ℂ) (f : E → F) (x : E) : F :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦ singularIntegralTrunc μ Ω ε f x

/-- Unfolding lemma for `singularIntegralPV`. -/
theorem singularIntegralPV_def (μ : Measure E) (Ω : E → ℂ) (f : E → F) (x : E) :
    singularIntegralPV μ Ω f x =
      limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦ singularIntegralTrunc μ Ω ε f x := by
  rw [singularIntegralPV]

/-- The truncated singular integral with zero kernel vanishes identically. -/
@[simp, grind =]
theorem singularIntegralTrunc_zero_kernel (μ : Measure E) (ε : ℝ) (f : E → F) (x : E) :
    singularIntegralTrunc μ (0 : E → ℂ) ε f x = 0 := by
  simp [singularIntegralTrunc]

/-- The principal-value singular integral with zero kernel vanishes identically. -/
@[simp, grind =]
theorem singularIntegralPV_zero_kernel (μ : Measure E) (f : E → F) (x : E) :
    singularIntegralPV μ (0 : E → ℂ) f x = 0 := by
  rw [singularIntegralPV_def]
  simp only [singularIntegralTrunc_zero_kernel]
  exact tendsto_const_nhds.limUnder_eq

/-- The truncated singular integral of the zero function vanishes identically. -/
@[simp, grind =]
theorem singularIntegralTrunc_zero_fun (μ : Measure E) (Ω : E → ℂ) (ε : ℝ) (x : E) :
    singularIntegralTrunc μ Ω ε (0 : E → F) x = 0 := by
  simp [singularIntegralTrunc]

/-- The principal-value singular integral of the zero function vanishes identically. -/
@[simp, grind =]
theorem singularIntegralPV_zero_fun (μ : Measure E) (Ω : E → ℂ) (x : E) :
    singularIntegralPV μ Ω (0 : E → F) x = 0 := by
  rw [singularIntegralPV_def]
  simp only [singularIntegralTrunc_zero_fun]
  exact tendsto_const_nhds.limUnder_eq

/-- **Translation invariance** of the truncated singular integral operator:
`singularIntegralTrunc μ Ω ε (fun z ↦ f (z - a)) x = singularIntegralTrunc μ Ω ε f (x - a)`. -/
@[simp]
theorem singularIntegralTrunc_translate [BorelSpace E] (μ : Measure E)
    (Ω : E → ℂ) (ε : ℝ) (f : E → F) (a x : E) :
    singularIntegralTrunc μ Ω ε (fun z ↦ f (z - a)) x =
      singularIntegralTrunc μ Ω ε f (x - a) := by
  rw [singularIntegralTrunc_def, singularIntegralTrunc_def]
  refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet ?_
  intro y _
  dsimp only
  rw [sub_right_comm]

/-- **Translation invariance** of the principal-value singular integral operator:
`singularIntegralPV μ Ω (fun z ↦ f (z - a)) x = singularIntegralPV μ Ω f (x - a)`. -/
@[simp]
theorem singularIntegralPV_translate [BorelSpace E] (μ : Measure E)
    (Ω : E → ℂ) (f : E → F) (a x : E) :
    singularIntegralPV μ Ω (fun z ↦ f (z - a)) x = singularIntegralPV μ Ω f (x - a) := by
  rw [singularIntegralPV_def, singularIntegralPV_def]
  simp_rw [singularIntegralTrunc_translate]

/-- **Positive dilation covariance** of the truncated singular integral operator with respect to
any additive Haar measure `μ`: for every `t > 0`,
`singularIntegralTrunc μ Ω ε (fun z ↦ f (t • z)) x = singularIntegralTrunc μ Ω (t * ε) f (t • x)`.
-/
theorem singularIntegralTrunc_dilation [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : E → ℂ) (ε : ℝ) (f : E → F) {t : ℝ} (ht : 0 < t) (x : E) :
    singularIntegralTrunc μ Ω ε (fun z ↦ f (t • z)) x =
      singularIntegralTrunc μ Ω (t * ε) f (t • x) := by
  let g : E → F := fun u ↦ (Ω (‖u‖⁻¹ • u) / (‖u‖ : ℂ) ^ Module.finrank ℝ E) • f (t • x - u)
  let h : E → F := fun u ↦ (t ^ Module.finrank ℝ E : ℝ) • g u
  have hcomp : ∀ y : E, h (t • y) =
      (Ω (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ E) • f (t • (x - y)) := by
    intro y
    have hn : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hunit : (t * ‖y‖)⁻¹ • (t • y) = ‖y‖⁻¹ • y := by
      rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    have hpow : ((t ^ Module.finrank ℝ E : ℝ) : ℂ) *
          (Ω (‖y‖⁻¹ • y) / ((t * ‖y‖ : ℝ) : ℂ) ^ Module.finrank ℝ E) =
        Ω (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ E := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      rw [mul_div_assoc', mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ htC)]
    simp only [h, g, hn, hunit, smul_sub]
    rw [← Complex.coe_smul, smul_smul, hpow]
  have hset : t • {y : E | ε < ‖y‖} = {u : E | t * ε < ‖u‖} := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      change t * ε < ‖t • y‖
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_lt_mul_of_pos_left hy ht
    · intro hu
      refine ⟨t⁻¹ • u, ?_, smul_inv_smul₀ ht.ne' u⟩
      change ε < ‖t⁻¹ • u‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      exact (lt_inv_mul_iff₀' ht).mpr (by rw [mul_comm]; exact hu)
  rw [singularIntegralTrunc_def, singularIntegralTrunc_def]
  simp_rw [← hcomp]
  rw [Measure.setIntegral_comp_smul_of_pos μ h _ ht, hset]
  have hpull : ∫ u in {u : E | t * ε < ‖u‖}, h u ∂μ =
      (t ^ Module.finrank ℝ E : ℝ) • ∫ u in {u : E | t * ε < ‖u‖}, g u ∂μ :=
    integral_smul (t ^ Module.finrank ℝ E : ℝ) g
  rw [hpull, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

/-- **Positive dilation invariance** of the principal-value singular integral operator with respect
to any additive Haar measure `μ`: for every `t > 0`,
`singularIntegralPV μ Ω (fun z ↦ f (t • z)) x = singularIntegralPV μ Ω f (t • x)`. -/
theorem singularIntegralPV_dilation [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : E → ℂ) (f : E → F) {t : ℝ} (ht : 0 < t) (x : E) :
    singularIntegralPV μ Ω (fun z ↦ f (t • z)) x = singularIntegralPV μ Ω f (t • x) := by
  have hmap : Filter.map (fun ε : ℝ ↦ t * ε) (nhdsWithin 0 (Set.Ioi 0)) =
      nhdsWithin 0 (Set.Ioi 0) := by
    ext s
    constructor
    · intro hs
      have hcont : ContinuousWithinAt (fun u : ℝ ↦ t⁻¹ * u) (Set.Ioi 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      have hmaps : Set.MapsTo (fun u : ℝ ↦ t⁻¹ * u) (Set.Ioi 0) (Set.Ioi 0) :=
        fun u hu ↦ mul_pos (inv_pos.mpr ht) hu
      have hmem := (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont.tendsto,
        eventually_nhdsWithin_of_forall hmaps⟩) hs
      filter_upwards [hmem] with u hu
      simpa [mul_inv_cancel_left₀ ht.ne'] using hu
    · intro hs
      have hcont : ContinuousWithinAt (fun ε : ℝ ↦ t * ε) (Set.Ioi 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      have hmaps : Set.MapsTo (fun ε : ℝ ↦ t * ε) (Set.Ioi 0) (Set.Ioi 0) :=
        fun ε hε ↦ mul_pos ht hε
      exact (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont.tendsto,
        eventually_nhdsWithin_of_forall hmaps⟩) hs
  rw [singularIntegralPV_def, singularIntegralPV_def]
  simp_rw [singularIntegralTrunc_dilation μ Ω _ f ht x]
  change lim ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).map
    ((fun u ↦ singularIntegralTrunc μ Ω u f (t • x)) ∘ fun ε ↦ t * ε)) = _
  rw [← Filter.map_map, hmap]
  rfl

/-- **Grafakos's Singular Integral $L^p \to L^q$ Rigidity Theorem** on any nontrivial
finite-dimensional real normed space `E` with an additive Haar measure `μ`, complex normed target
`F`, and arbitrary dilation-invariant function class `S`: if `singularIntegralPV μ Ω` is bounded
from `L^p(μ)` to `L^q(μ)` (`1 ≤ p`, `1 ≤ q`) on `S` and acts nontrivially on some `f ∈ S` of
finite `L^p` norm, then `p = q`. -/
theorem singularIntegralPV_eq_exponents_of_eLpNorm_le [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : E → ℂ) (S : Set (E → F))
    (hS_dil : ∀ t : ℝ, 0 < t → ∀ g ∈ S, (fun z : E ↦ g (t • z)) ∈ S)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf0 : ∃ f ∈ S, eLpNorm f p μ < ⊤ ∧ 0 < eLpNorm (singularIntegralPV μ Ω f) q μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ S,
      eLpNorm (singularIntegralPV μ Ω h) q μ ≤ ENNReal.ofReal C * eLpNorm h p μ) :
    p = q := by
  obtain ⟨f, hfS, hf_p, hf_pos⟩ := hf0
  obtain ⟨C, hC, hT⟩ := hbound
  exact eq_exponents_of_dilation_comm_eLpNorm_le μ S hS_dil
    (singularIntegralPV μ Ω) hp hq hC
    (fun t ht g _ x ↦ singularIntegralPV_dilation μ Ω g ht x)
    hT hfS hf_p hf_pos

/-- **Schwartz-space specialization of Grafakos's $L^p \to L^q$ Rigidity Theorem**: for any
nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ` and complex
normed target `F`, boundedness of `singularIntegralPV μ Ω` from `L^p(μ)` to `L^q(μ)`
(`1 ≤ p`, `1 ≤ q`) on `SchwartzMap E F` with a nontrivial Schwartz witness forces `p = q`. -/
theorem singularIntegralPV_schwartz_eq_exponents [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : E → ℂ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf0 : ∃ f : SchwartzMap E F, 0 < eLpNorm (singularIntegralPV μ Ω f) q μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SchwartzMap E F,
      eLpNorm (singularIntegralPV μ Ω h) q μ ≤ ENNReal.ofReal C * eLpNorm h p μ) :
    p = q := by
  obtain ⟨f, hf_pos⟩ := hf0
  obtain ⟨C, hC, hT⟩ := hbound
  let S : Set (E → F) := Set.range (fun h : SchwartzMap E F ↦ (h : E → F))
  have hS_dil : ∀ t : ℝ, 0 < t → ∀ g ∈ S, (fun z : E ↦ g (t • z)) ∈ S := by
    rintro t ht _ ⟨h, rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')) h, ?_⟩
    ext z
    rfl
  exact singularIntegralPV_eq_exponents_of_eLpNorm_le μ Ω S hS_dil hp hq
    ⟨f, ⟨f, rfl⟩, f.eLpNorm_lt_top p μ, hf_pos⟩
    ⟨C, hC, by rintro _ ⟨h, rfl⟩; exact hT h⟩

/-- **Grafakos's Singular Integral $L^p \to L^q$ Rigidity Theorem on $\mathbb{R}^n$**:
for any $n \ge 1$, complex normed target `F`, and kernel $\Omega : \mathbb{R}^n \to \mathbb{C}$,
the principal-value singular integral operator `singularIntegralPV volume Ω` commutes with
translations and positive dilations, and any nontrivial bounded $L^p(\mathbb{R}^n; F) \to
L^q(\mathbb{R}^n; F)$ estimate (`1 ≤ p`, `1 ≤ q`) on $\mathcal{S}(\mathbb{R}^n; F)$ forces
$p = q$. -/
theorem singularIntegralPV_euclideanSpace_eq_exponents {n : ℕ} [NeZero n]
    (Ω : EuclideanSpace ℝ (Fin n) → ℂ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf0 : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) F,
      0 < eLpNorm (singularIntegralPV volume Ω f) q volume)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SchwartzMap (EuclideanSpace ℝ (Fin n)) F,
      eLpNorm (singularIntegralPV volume Ω h) q volume ≤
        ENNReal.ofReal C * eLpNorm h p volume) :
    (∀ (a : EuclideanSpace ℝ (Fin n)) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) F)
      (x : EuclideanSpace ℝ (Fin n)),
      singularIntegralPV volume Ω (fun z ↦ f (z - a)) x =
        singularIntegralPV volume Ω f (x - a)) ∧
    (∀ (t : ℝ), 0 < t → ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) F)
      (x : EuclideanSpace ℝ (Fin n)),
      singularIntegralPV volume Ω (fun z ↦ f (t • z)) x =
        singularIntegralPV volume Ω f (t • x)) ∧
    p = q :=
  ⟨fun a f x ↦ singularIntegralPV_translate volume Ω f a x,
   fun _ ht f x ↦ singularIntegralPV_dilation volume Ω f ht x,
   singularIntegralPV_schwartz_eq_exponents volume Ω hp hq hf0 hbound⟩

end SingularIntegral

section Witnesses

/-- **Nontrivial Hilbert-kernel principal-value witness**: on `ℝ`, with the odd unit-sphere kernel
`Ω(u) = (u : ℂ)` (the 1D Hilbert transform kernel) and the odd Gaussian `f(x) = x * exp(-x²)`,
the principal-value singular integral at `0` evaluates to `-√π ≠ 0`. -/
theorem singularIntegralPV_hilbert_oddGaussian_zero :
    singularIntegralPV (volume : Measure ℝ) (fun u : ℝ ↦ (u : ℂ))
      (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) 0 =
      -((Real.sqrt Real.pi : ℝ) : ℂ) := by
  let Ω : ℝ → ℂ := fun u ↦ (u : ℂ)
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)
  have htrunc : ∀ ε : ℝ, 0 < ε →
      singularIntegralTrunc (volume : Measure ℝ) Ω ε f 0 =
        ∫ y : ℝ, Set.indicator {y : ℝ | ε < ‖y‖}
          (fun y : ℝ ↦ -Complex.exp (-(y : ℂ) ^ 2)) y := by
    intro ε hε
    rw [singularIntegralTrunc_def, ← integral_indicator
      (isOpen_lt continuous_const continuous_norm).measurableSet]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ {y : ℝ | ε < ‖y‖}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hy_pos : 0 < ‖y‖ := hε.trans hy
      have hy_ne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have hsq : (‖y‖ : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact_mod_cast sq_abs y
      simp only [Ω, f, Module.finrank_self, pow_one, smul_eq_mul, zero_sub,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg, neg_sq]
      field_simp [hy_ne]
      rw [hsq]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hint_gauss : Integrable (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  have htend : Tendsto (fun ε : ℝ ↦ singularIntegralTrunc (volume : Measure ℝ) Ω ε f 0)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (∫ y : ℝ, -Complex.exp (-(y : ℂ) ^ 2))) := by
    have htend_ind : Tendsto (fun ε : ℝ ↦
          ∫ y : ℝ, Set.indicator {y : ℝ | ε < ‖y‖}
            (fun y : ℝ ↦ -Complex.exp (-(y : ℂ) ^ 2)) y)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (∫ y : ℝ, -Complex.exp (-(y : ℂ) ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2)) ?_ ?_ hint_gauss ?_
      · exact Eventually.of_forall fun ε ↦
          ((Complex.continuous_exp.comp (by fun_prop)).neg.aestronglyMeasurable).indicator
            (isOpen_lt continuous_const continuous_norm).measurableSet
      · exact Eventually.of_forall fun ε ↦ .of_forall fun y ↦ by
          by_cases hy : y ∈ {y : ℝ | ε < ‖y‖}
          · rw [Set.indicator_of_mem hy, norm_neg,
              show -(y : ℂ) ^ 2 = ((-(1 : ℝ) * y ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_ofReal]
          · rw [Set.indicator_of_notMem hy, norm_zero]
            exact Real.exp_nonneg _
      · have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
          rw [mem_ae_iff, compl_compl]
          exact measure_singleton (0 : ℝ)
        filter_upwards [hzero] with y hy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hy_pos] with ε hε
        exact (Set.indicator_of_mem (hε.2 : y ∈ {y : ℝ | ε < ‖y‖})
          (fun y : ℝ ↦ -Complex.exp (-(y : ℂ) ^ 2))).symm
    refine htend_ind.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (htrunc ε hε).symm
  rw [singularIntegralPV_def, htend.limUnder_eq, integral_neg]
  congr 1
  have hreal : ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2) =
      ((∫ y : ℝ, Real.exp (-(1 : ℝ) * y ^ 2) : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_gauss
    dsimp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hreal, integral_gaussian (1 : ℝ)]
  simp

/-- The Hilbert principal-value witness at `0` is nonzero. -/
theorem singularIntegralPV_hilbert_oddGaussian_zero_ne_zero :
    singularIntegralPV (volume : Measure ℝ) (fun u : ℝ ↦ (u : ℂ))
      (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) 0 ≠ 0 := by
  rw [singularIntegralPV_hilbert_oddGaussian_zero]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

/-- **Sharpness counterexample for the nontriviality hypothesis**: when `Ω = 0`, the singular
integral operator `singularIntegralPV μ 0` maps `L^p(μ)` boundedly into `L^q(μ)` with any constant
`C : ℝ` (in particular `C = 0`) for *every* pair of exponents `p, q : ℝ≥0∞`, including
`p = 1 ≠ 2 = q`. -/
theorem singularIntegralPV_zero_kernel_eLpNorm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (μ : Measure E) (p q : ℝ≥0∞) (C : ℝ) (h : E → F) :
    eLpNorm (singularIntegralPV μ (0 : E → ℂ) h) q μ ≤
      ENNReal.ofReal C * eLpNorm h p μ := by
  have hfun : singularIntegralPV μ (0 : E → ℂ) h = 0 :=
    funext fun x ↦ singularIntegralPV_zero_kernel μ h x
  rw [hfun, eLpNorm_zero]
  exact bot_le

/-- Concrete witness that `p ≠ q` can occur without the nontriviality hypothesis:
for `Ω = 0`, `p = 1`, `q = 2`, we have `1 ≤ p`, `1 ≤ q`, `p ≠ q`, and the `L^1 → L^2` bound holds
with constant `0` on all Schwartz functions. -/
theorem exists_ne_exponents_singularIntegralPV_zero_kernel :
    ∃ p q : ℝ≥0∞, 1 ≤ p ∧ 1 ≤ q ∧ p ≠ q ∧
      ∀ h : SchwartzMap ℝ ℂ,
        eLpNorm (singularIntegralPV (volume : Measure ℝ) (0 : ℝ → ℂ) h) q volume ≤
          ENNReal.ofReal 0 * eLpNorm h p volume :=
  ⟨1, 2, le_rfl, by norm_num, by norm_num,
    fun h ↦ singularIntegralPV_zero_kernel_eLpNorm_le volume 1 2 0 h⟩

end Witnesses

end MeasureTheory
