module

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.Chaining

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# $L^2(\mu)$-Bracketing, Hilbert Normalization, Gassiat's Inequality, and Uniform Chaining

Reusable Layer 3 extensions of `PaperLib.Probability.EmpiricalProcess.Bracketing` and
`PaperLib.Probability.EmpiricalProcess.Chaining`:
1. Gassiat's deterministic log-likelihood ratio inequalities
   (`Real.log_one_add_le_sub_half_negPart_sq`, `Real.sum_log_div_le_half_sq_div_sum_negPart_sq`).
2. Real-valued $L^2(\mu)$ seminorm `ProbabilityTheory.l2Norm`, Cauchy–Schwarz and Minkowski
   inequalities, $L^2(\mu)$ brackets `ProbabilityTheory.IsL2Bracket`, finite covers
   `ProbabilityTheory.IsL2BracketingCover`, bracketing numbers
   `ProbabilityTheory.bracketingNumberL2`, and the probability-space $L^2 \to L^1$ bridge.
3. Lipschitz parametric $L^2$-bracketing bounds (van der Vaart, Example 19.7) and polynomial
   $O(\varepsilon^{-p})$ bracketing growth on bounded subsets of `EuclideanSpace ℝ (Fin p)`.
4. Hilbert-sphere normalization `ProbabilityTheory.l2Normalize` and two-factor Lipschitz control.
5. Normalized weighted sub-Gaussian empirical processes
   `ProbabilityTheory.normalizedWeightedProcess`, uniform Euclidean chaining bounds independent of
   cardinality and sample size, compact continuous-parameter corollaries via monotone convergence,
   and `[Nontrivial]` witnesses.

## Main declarations

- `Real.log_one_add_le_sub_half_negPart_sq`, `Real.sum_log_div_le_half_sq_div_sum_negPart_sq`,
  `Real.sum_log_div_le_half_sum_sq_div_sum_negPart_sq`.
- `ProbabilityTheory.l2Norm`, `ProbabilityTheory.IsL2Bracket`,
  `ProbabilityTheory.IsL2BracketingCover`, `ProbabilityTheory.bracketingNumberL2`,
  `ProbabilityTheory.bracketingNumber_le_bracketingNumberL2`.
- `ProbabilityTheory.bracketingNumberL2_image_le_coveringNumber_of_lipschitz`,
  `ProbabilityTheory.bracketingNumberL2_image_le_externalCoveringNumber_of_lipschitz`,
  `ProbabilityTheory.bracketingNumberL2_image_le_externalCoveringNumber_of_lipschitz_on`,
  `ProbabilityTheory.exists_polynomial_bracketingNumberL2_of_bounded_euclidean`.
- `ProbabilityTheory.l2Normalize`, `ProbabilityTheory.l2Norm_l2Normalize_sub_le`,
  `ProbabilityTheory.l2Norm_l2Normalize_sub_le_of_le`.
- `ProbabilityTheory.normalizedWeightedProcess`,
  `ProbabilityTheory.isSubgaussianIncrementProcess_normalizedWeightedProcess`,
  `ProbabilityTheory.integral_sup'_abs_normalizedWeightedProcess_le_of_lipschitz`,
  `ProbabilityTheory.integrable_sSup_abs_normalizedWeightedProcess_of_compact_lipschitz`,
  `ProbabilityTheory.integral_sSup_abs_normalizedWeightedProcess_le_of_compact_lipschitz`.
- `ProbabilityTheory.exists_nontrivial_isL2Bracket_separation`,
  `ProbabilityTheory.exists_nontrivial_l2Normalize_active_witness`,
  `ProbabilityTheory.exists_gassiat_log_ratio_active_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Gassiat's Deterministic Log-Likelihood Ratio Inequalities -/

namespace Real

/-- For every $t > -1$, $\log(1 + t) \le t - \frac{1}{2} \max(-t, 0)^2$. -/
theorem log_one_add_le_sub_half_negPart_sq {t : ℝ} (ht : -1 < t) :
    Real.log (1 + t) ≤ t - (1 / 2) * (max (-t) 0) ^ 2 := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [max_eq_right (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)]
  · rw [max_eq_left (by linarith), neg_sq]
    let φ : ℝ → ℝ := fun x ↦ x - (1 / 2) * x ^ 2 - Real.log (1 + x)
    have hderiv : ∀ x ∈ Set.Icc t 0, HasDerivAt φ (-x ^ 2 / (1 + x)) x := fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - (1 / 2) * y ^ 2) (1 - x) x := by
        convert (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul (1 / 2)) using 1; ring
      convert hd1.sub (((hasDerivAt_id' x).const_add 1).log h1x) using 1; field_simp [h1x]; ring
    have h0le : φ 0 ≤ φ t := antitoneOn_of_deriv_nonpos (convex_Icc t 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx; rw [(hderiv x hx').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith [hx'.1]))
      ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    dsimp only [φ] at h0le
    simp only [zero_pow two_ne_zero, mul_zero, sub_zero, add_zero, Real.log_one] at h0le; linarith

/-- Gassiat's deterministic log-likelihood ratio inequality on a finite set $s$. -/
theorem sum_log_div_le_half_sq_div_sum_negPart_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2) :
    ∑ i ∈ s, Real.log (g i / f i) ≤
      (1 / 2) * (max (∑ i ∈ s, (g i / f i - 1) / c) 0) ^ 2 /
        ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2 := by
  let sc : ι → ℝ := fun i ↦ (g i / f i - 1) / c
  have hterm : ∀ i ∈ s,
      Real.log (g i / f i) ≤ c * sc i - (1 / 2) * c ^ 2 * (max (-sc i) 0) ^ 2 := fun i hi ↦ by
    have hdiv : 0 < g i / f i := div_pos (hg i hi) (hf i hi)
    have hrew : g i / f i = 1 + c * sc i := by simp only [sc]; field_simp [hc.ne']; ring
    have hmax : max (-(c * sc i)) 0 = c * max (-sc i) 0 := by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_neg]
    rw [hrew]
    exact (Real.log_one_add_le_sub_half_negPart_sq (by linarith)).trans_eq (by rw [hmax]; ring)
  set A : ℝ := ∑ i ∈ s, sc i; set B : ℝ := ∑ i ∈ s, (max (-sc i) 0) ^ 2
  have hsum : ∑ i ∈ s, Real.log (g i / f i) ≤ c * A - (1 / 2) * c ^ 2 * B :=
    (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hle_max : c * A - (1 / 2) * c ^ 2 * B ≤ c * max A 0 - (1 / 2) * c ^ 2 * B := by
    linarith [mul_le_mul_of_nonneg_left (le_max_left A 0) hc.le]
  have hquad : c * max A 0 - (1 / 2) * c ^ 2 * B ≤ (1 / 2) * (max A 0) ^ 2 / B := by
    rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg (max A 0 - c * B)]
  exact hsum.trans (hle_max.trans hquad)

/-- Squared-sum corollary of Gassiat's deterministic log-likelihood ratio inequality. -/
theorem sum_log_div_le_half_sum_sq_div_sum_negPart_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2) :
    ∑ i ∈ s, Real.log (g i / f i) ≤
      (1 / 2) * (∑ i ∈ s, (g i / f i - 1) / c) ^ 2 /
        ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2 := by
  refine (sum_log_div_le_half_sq_div_sum_negPart_sq s f g hf hg hc hpos).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hpos.le)
  set A : ℝ := ∑ i ∈ s, (g i / f i - 1) / c
  rcases le_or_gt 0 A with hA | hA
  · rw [max_eq_left hA]
  · rw [max_eq_right hA.le, zero_pow two_ne_zero]; exact sq_nonneg A

end Real

namespace ProbabilityTheory

/-! ### 2. $L^2(\mu)$ Seminorm, Brackets, Bracketing Covers, and Bracketing Numbers -/

section L2Norm
variable {α : Type*} [MeasurableSpace α]
/-- Real-valued $L^2(\mu)$ seminorm $\|f\|_{L^2(\mu)} := \sqrt{\int f(a)^2\,\mathrm{d}\mu(a)}$. -/
def l2Norm (μ : Measure α) (f : α → ℝ) : ℝ := √(∫ a, (f a) ^ 2 ∂μ)

/-- Definitional expansion of `l2Norm`. -/
lemma l2Norm_def (μ : Measure α) (f : α → ℝ) : l2Norm μ f = √(∫ a, (f a) ^ 2 ∂μ) := rfl

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg (μ : Measure α) (f : α → ℝ) : 0 ≤ l2Norm μ f := Real.sqrt_nonneg _

/-- The $L^2(\mu)$ seminorm of the zero function vanishes. -/
@[simp, grind =] theorem l2Norm_zero (μ : Measure α) : l2Norm μ (0 : α → ℝ) = 0 := by
  simp [l2Norm_def]

/-- Squaring `l2Norm μ f` recovers the second moment $\int f^2\,\mathrm{d}\mu$. -/
theorem l2Norm_sq (μ : Measure α) (f : α → ℝ) : l2Norm μ f ^ 2 = ∫ a, (f a) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun a ↦ sq_nonneg (f a))

/-- Absolute homogeneity of `l2Norm` under real scalar multiplication. -/
theorem l2Norm_smul (μ : Measure α) (c : ℝ) (f : α → ℝ) :
    l2Norm μ (c • f) = |c| * l2Norm μ f := by
  rw [l2Norm_def, l2Norm_def, show (fun a ↦ ((c • f) a) ^ 2) = fun a ↦ c ^ 2 * (f a) ^ 2 by
      ext a; simp [Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `l2Norm`. -/
@[simp, grind =] theorem l2Norm_neg (μ : Measure α) (f : α → ℝ) : l2Norm μ (-f) = l2Norm μ f := by
  rw [l2Norm_def, l2Norm_def]; simp only [Pi.neg_apply, neg_sq]

/-- Pointwise absolute value invariance of `l2Norm`. -/
@[simp] theorem l2Norm_abs (μ : Measure α) (f : α → ℝ) :
    l2Norm μ (fun a ↦ |f a|) = l2Norm μ f := by
  rw [l2Norm_def, l2Norm_def]; simp only [sq_abs]

/-- On a probability space, `l2Norm` of a constant function equals its absolute value. -/
@[simp] theorem l2Norm_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    l2Norm μ (fun _ ↦ c) = |c| := by
  rw [l2Norm_def, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq_eq_abs]

private lemma integrable_mul_of_memLp_two {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun a ↦ f a * g a) μ := by
  refine ((hf.integrable_sq.add hg.integrable_sq).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  exact ⟨by nlinarith [sq_nonneg (f a + g a)], by nlinarith [sq_nonneg (f a - g a)]⟩

/-- Cauchy–Schwarz inequality for `l2Norm` on `MemLp · 2 μ`. -/
theorem integral_abs_mul_le_l2Norm_mul {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, |f a * g a| ∂μ ≤ l2Norm μ f * l2Norm μ g := by
  have hfg : Integrable (fun a ↦ |f a * g a|) μ := (integrable_mul_of_memLp_two hf hg).abs
  set A : ℝ := ∫ a, (f a) ^ 2 ∂μ; set B : ℝ := ∫ a, |f a * g a| ∂μ; set C : ℝ := ∫ a, (g a) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun a ↦ sq_nonneg (f a)
  have hB : 0 ≤ B := integral_nonneg fun a ↦ abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have h1 : Integrable (fun a ↦ t ^ 2 * (f a) ^ 2) μ := hf.integrable_sq.const_mul (t ^ 2)
    have h2 : Integrable (fun a ↦ (2 * t) * |f a * g a|) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun a ↦ t ^ 2 * (f a) ^ 2 - (2 * t) * |f a * g a|) μ := h1.sub h2
    have hnn : 0 ≤ ∫ a, (t ^ 2 * (f a) ^ 2 - (2 * t) * |f a * g a| + (g a) ^ 2) ∂μ :=
      integral_nonneg fun a ↦ by
        rw [show t ^ 2 * (f a) ^ 2 - (2 * t) * |f a * g a| + (g a) ^ 2 = (t * |f a| - |g a|) ^ 2 by
          rw [abs_mul]; nlinarith [sq_abs (f a), sq_abs (g a)]]
        exact sq_nonneg _
    rwa [integral_add h12 hg.integrable_sq, integral_sub h1 h2, integral_const_mul,
      integral_const_mul] at hnn
  have hBsq : B ^ 2 ≤ A * C := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne; have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBne)
        have hq := hquad ((C + 1) / (2 * B))
        rw [← hA0, mul_zero, zero_sub,
          show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [hBpos.ne']] at hq; linarith
      rw [hB0, ← hA0]; norm_num
    · have hq := mul_nonneg hApos.le (hquad (B / A))
      rw [show A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 by
        field_simp [hApos.ne']; ring] at hq; linarith
  rw [← sq_le_sq₀ hB (mul_nonneg (l2Norm_nonneg μ f) (l2Norm_nonneg μ g)),
    mul_pow, l2Norm_sq, l2Norm_sq]
  exact hBsq

/-- Cauchy–Schwarz $L^2 \to L^1$ comparison on a probability space. -/
theorem integral_abs_le_l2Norm {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫ a, |f a| ∂μ ≤ l2Norm μ f := by
  simpa using integral_abs_mul_le_l2Norm_mul hf (memLp_const (1 : ℝ))

/-- Minkowski's triangle inequality for `l2Norm` on `MemLp · 2 μ`. -/
theorem l2Norm_add_le {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Norm μ (f + g) ≤ l2Norm μ f + l2Norm μ g := by
  have hfg := integrable_mul_of_memLp_two hf hg
  have h2fg : Integrable (fun a ↦ 2 * (f a * g a)) μ := hfg.const_mul 2
  have h12 : Integrable (fun a ↦ (f a) ^ 2 + 2 * (f a * g a)) μ := hf.integrable_sq.add h2fg
  have hcs : ∫ a, f a * g a ∂μ ≤ l2Norm μ f * l2Norm μ g :=
    (integral_mono hfg hfg.abs fun a ↦ le_abs_self _).trans (integral_abs_mul_le_l2Norm_mul hf hg)
  rw [← sq_le_sq₀ (l2Norm_nonneg μ (f + g)) (add_nonneg (l2Norm_nonneg μ f) (l2Norm_nonneg μ g)),
    l2Norm_sq, show (fun a ↦ ((f + g) a) ^ 2) = fun a ↦ (f a) ^ 2 + 2 * (f a * g a) + (g a) ^ 2 by
      ext a; simp only [Pi.add_apply]; ring,
    integral_add h12 hg.integrable_sq, integral_add hf.integrable_sq h2fg, integral_const_mul,
    ← l2Norm_sq μ f, ← l2Norm_sq μ g]
  nlinarith

/-- Subtraction triangle inequality for `l2Norm` on `MemLp · 2 μ`. -/
theorem l2Norm_sub_le {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Norm μ (f - g) ≤ l2Norm μ f + l2Norm μ g := by
  simpa only [sub_eq_add_neg, l2Norm_neg] using l2Norm_add_le hf hg.neg

/-- Reverse triangle inequality for `l2Norm` on `MemLp · 2 μ`. -/
theorem abs_l2Norm_sub_l2Norm_le {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |l2Norm μ f - l2Norm μ g| ≤ l2Norm μ (f - g) := by
  have h1 : l2Norm μ f ≤ l2Norm μ (f - g) + l2Norm μ g := by
    simpa only [sub_add_cancel] using l2Norm_add_le (hf.sub hg) hg
  have h2 : l2Norm μ g ≤ l2Norm μ (f - g) + l2Norm μ f := by
    rw [← l2Norm_neg μ (f - g), neg_sub]
    simpa only [sub_add_cancel] using l2Norm_add_le (hg.sub hf) hf
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
end L2Norm

section L2Bracketing
variable {α : Type*} [MeasurableSpace α]
/-- An $L^2(\mu)$ $\varepsilon$-bracket $(l, u)$: $l, u \in L^2(\mu)$, $l \le u$, and
$\|u - l\|_{L^2(\mu)} \le \varepsilon$. -/
def IsL2Bracket (μ : Measure α) (ε : ℝ) (l u : α → ℝ) : Prop :=
  MemLp l 2 μ ∧ MemLp u 2 μ ∧ (∀ a, l a ≤ u a) ∧ l2Norm μ (fun a ↦ u a - l a) ≤ ε

/-- Definitional expansion of `IsL2Bracket`. -/
lemma isL2Bracket_def (μ : Measure α) (ε : ℝ) (l u : α → ℝ) : IsL2Bracket μ ε l u =
    (MemLp l 2 μ ∧ MemLp u 2 μ ∧ (∀ a, l a ≤ u a) ∧ l2Norm μ (fun a ↦ u a - l a) ≤ ε) := rfl

/-- Characterization of `IsL2Bracket`. -/
@[simp, grind =] theorem isL2Bracket_iff {μ : Measure α} {ε : ℝ} {l u : α → ℝ} :
    IsL2Bracket μ ε l u ↔
      MemLp l 2 μ ∧ MemLp u 2 μ ∧ (∀ a, l a ≤ u a) ∧ l2Norm μ (fun a ↦ u a - l a) ≤ ε := Iff.rfl

/-- Monotonicity of `IsL2Bracket` in the scale parameter $\varepsilon$. -/
theorem IsL2Bracket.mono_eps {μ : Measure α} {ε₁ ε₂ : ℝ} {l u : α → ℝ}
    (h : IsL2Bracket μ ε₁ l u) (hε : ε₁ ≤ ε₂) : IsL2Bracket μ ε₂ l u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hε⟩

/-- Any $f \in L^2(\mu)$ forms a degenerate $L^2(\mu)$ $\varepsilon$-bracket for
$\varepsilon \ge 0$. -/
theorem isL2Bracket_self {μ : Measure α} {ε : ℝ} {f : α → ℝ} (hf : MemLp f 2 μ) (hε : 0 ≤ ε) :
    IsL2Bracket μ ε f f :=
  ⟨hf, hf, fun _ ↦ le_rfl, by simpa only [sub_self, show (fun _ : α ↦ (0 : ℝ)) = 0 from rfl,
    l2Norm_zero] using hε⟩

/-- Cauchy–Schwarz $L^2 \to L^1$ bridge on a probability space. -/
theorem IsL2Bracket.isL1Bracket {μ : Measure α} [IsProbabilityMeasure μ] {ε : ℝ} {l u : α → ℝ}
    (h : IsL2Bracket μ ε l u) : IsL1Bracket μ ε l u := by
  rw [isL1Bracket_iff]
  refine ⟨h.1.integrable one_le_two, h.2.1.integrable one_le_two, h.2.2.1, ?_⟩
  rw [show (fun a ↦ u a - l a) = fun a ↦ |u a - l a| from
    funext fun a ↦ (abs_of_nonneg (sub_nonneg.mpr (h.2.2.1 a))).symm]
  exact (integral_abs_le_l2Norm (h.2.1.sub h.1)).trans h.2.2.2

/-- Finite $L^2(\mu)$ $\varepsilon$-bracketing cover $B$ of $\mathcal{F}$. -/
def IsL2BracketingCover (μ : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : Prop :=
  (∀ p ∈ B, IsL2Bracket μ ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2

/-- Definitional expansion of `IsL2BracketingCover`. -/
lemma isL2BracketingCover_def (μ : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : IsL2BracketingCover μ ε ℱ B =
      ((∀ p ∈ B, IsL2Bracket μ ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2) := rfl

/-- Characterization of `IsL2BracketingCover`. -/
@[simp, grind =] theorem isL2BracketingCover_iff {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} : IsL2BracketingCover μ ε ℱ B ↔
      (∀ p ∈ B, IsL2Bracket μ ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2 := Iff.rfl

/-- The empty bracket family $L^2(\mu)$-covers the empty function class at every scale. -/
theorem isL2BracketingCover_empty_both (μ : Measure α) (ε : ℝ) :
    IsL2BracketingCover μ ε (∅ : Set (α → ℝ)) ∅ := by simp

/-- Enlarging $\varepsilon_1 \le \varepsilon_2$ preserves `IsL2BracketingCover`. -/
theorem IsL2BracketingCover.mono_eps {μ : Measure α} {ε₁ ε₂ : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsL2BracketingCover μ ε₁ ℱ B) (hε : ε₁ ≤ ε₂) :
    IsL2BracketingCover μ ε₂ ℱ B := ⟨fun p hp ↦ (hB.1 p hp).mono_eps hε, hB.2⟩

/-- Restricting to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves
`IsL2BracketingCover`. -/
theorem IsL2BracketingCover.mono_set {μ : Measure α} {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsL2BracketingCover μ ε 𝒢 B) (hsub : ℱ ⊆ 𝒢) :
    IsL2BracketingCover μ ε ℱ B := ⟨hB.1, fun f hf ↦ hB.2 f (hsub hf)⟩

/-- Union of finite $L^2(\mu)$ $\varepsilon$-bracketing covers of $\mathcal{F}$ and
$\mathcal{G}$. -/
theorem IsL2BracketingCover.union {μ : Measure α} {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    {B₁ B₂ : Finset ((α → ℝ) × (α → ℝ))} [DecidableEq ((α → ℝ) × (α → ℝ))]
    (h₁ : IsL2BracketingCover μ ε ℱ B₁) (h₂ : IsL2BracketingCover μ ε 𝒢 B₂) :
    IsL2BracketingCover μ ε (ℱ ∪ 𝒢) (B₁ ∪ B₂) :=
  ⟨fun p hp ↦ (Finset.mem_union.mp hp).elim (h₁.1 p) (h₂.1 p), fun f hf ↦ hf.elim
    (fun hf₁ ↦ let ⟨p, hp, hpf⟩ := h₁.2 f hf₁; ⟨p, Finset.mem_union_left B₂ hp, hpf⟩)
    (fun hf₂ ↦ let ⟨p, hp, hpf⟩ := h₂.2 f hf₂; ⟨p, Finset.mem_union_right B₁ hp, hpf⟩)⟩

/-- On a probability space, every $L^2(\mu)$ cover is an $L^1(\mu)$ bracketing cover. -/
theorem IsL2BracketingCover.isBracketingCover {μ : Measure α} [IsProbabilityMeasure μ] {ε : ℝ}
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsL2BracketingCover μ ε ℱ B) :
    IsBracketingCover μ ε ℱ B :=
  isBracketingCover_iff.mpr ⟨fun p hp ↦ (hB.1 p hp).isL1Bracket, hB.2⟩

/-- The $L^2(\mu)$ bracketing number
$N_{[\,]}(\varepsilon, \mathcal{F}, L^2(\mu)) \in \mathbb{N} \cup \{\infty\}$. -/
def bracketingNumberL2 (μ : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
    {B | IsL2BracketingCover μ ε ℱ B})

/-- Definitional expansion of `bracketingNumberL2`. -/
lemma bracketingNumberL2_def (μ : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumberL2 μ ε ℱ = sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsL2BracketingCover μ ε ℱ B}) := rfl

/-- Every finite $L^2(\mu)$ $\varepsilon$-bracketing cover $B$ bounds `bracketingNumberL2`. -/
theorem bracketingNumberL2_le_card {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsL2BracketingCover μ ε ℱ B) :
    bracketingNumberL2 μ ε ℱ ≤ B.card := csInf_le (OrderBot.bddBelow _) ⟨B, hB, rfl⟩

/-- The $L^2(\mu)$ bracketing number of the empty class is $0$. -/
@[simp, grind =] theorem bracketingNumberL2_empty (μ : Measure α) (ε : ℝ) :
    bracketingNumberL2 μ ε (∅ : Set (α → ℝ)) = 0 :=
  nonpos_iff_eq_zero.mp (by
    simpa using bracketingNumberL2_le_card (isL2BracketingCover_empty_both μ ε))

/-- `bracketingNumberL2 μ ε ℱ = 0` iff $\mathcal{F} = \emptyset$. -/
@[simp] theorem bracketingNumberL2_eq_zero_iff {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumberL2 μ ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bracketingNumberL2_empty μ ε⟩
  by_contra hne; obtain ⟨f, hf⟩ := ne_empty_iff_nonempty.mp hne
  have hone : (1 : ℕ∞) ≤ bracketingNumberL2 μ ε ℱ := by
    rw [bracketingNumberL2_def]
    refine le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr ?_
    obtain ⟨p, hp, _⟩ := hB.2 f hf; exact Nat.succ_le_of_lt (Finset.Nonempty.card_pos ⟨p, hp⟩)
  exact absurd (hone.trans_eq h0) (by simp)

/-- `bracketingNumberL2 μ ε ℱ` is strictly positive iff $\mathcal{F}$ is nonempty. -/
theorem bracketingNumberL2_pos_iff {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    0 < bracketingNumberL2 μ ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, bracketingNumberL2_eq_zero_iff]; exact ne_empty_iff_nonempty

/-- `bracketingNumberL2 μ ε ℱ < ⊤` iff a finite $L^2(\mu)$ cover exists. -/
theorem bracketingNumberL2_lt_top_iff {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumberL2 μ ε ℱ < ⊤ ↔ ∃ B, IsL2BracketingCover μ ε ℱ B := by
  rw [lt_top_iff_ne_top, bracketingNumberL2_def]
  refine ⟨fun hne ↦ ?_, fun ⟨B, hB⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top B.card) (bracketingNumberL2_le_card hB)⟩
  by_contra! hall
  have hemp : ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsL2BracketingCover μ ε ℱ B}) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨B, hB, _⟩ ↦ hall B hB
  exact hne (by rw [hemp, sInf_empty])

/-- Attainment of the minimum cardinality whenever `bracketingNumberL2 μ ε ℱ < ⊤`. -/
theorem exists_isL2BracketingCover_card_eq {μ : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    (h : bracketingNumberL2 μ ε ℱ < ⊤) :
    ∃ B, IsL2BracketingCover μ ε ℱ B ∧ (B.card : ℕ∞) = bracketingNumberL2 μ ε ℱ := by
  obtain ⟨B₀, hB₀⟩ := bracketingNumberL2_lt_top_iff.mp h
  exact csInf_mem (s := (fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
    {B | IsL2BracketingCover μ ε ℱ B}) ⟨B₀.card, B₀, hB₀, rfl⟩

/-- A singleton $\{f\}$ with $f \in L^2(\mu)$ has $L^2(\mu)$ bracketing number $1$ for
$\varepsilon \ge 0$. -/
theorem bracketingNumberL2_singleton {μ : Measure α} {ε : ℝ} {f : α → ℝ}
    (hf : MemLp f 2 μ) (hε : 0 ≤ ε) : bracketingNumberL2 μ ε {f} = 1 := by
  classical
  have hcov : IsL2BracketingCover μ ε {f} {(f, f)} :=
    ⟨fun p hp ↦ (Finset.mem_singleton.mp hp).symm ▸ isL2Bracket_self hf hε,
     fun g hg ↦ ⟨(f, f), Finset.mem_singleton_self (f, f),
       (mem_singleton_iff.mp hg) ▸ self_mem_functionBracket f⟩⟩
  exact le_antisymm (by simpa using bracketingNumberL2_le_card hcov)
    (Order.one_le_iff_pos.mpr (bracketingNumberL2_pos_iff.mpr (singleton_nonempty f)))

/-- Monotonicity of `bracketingNumberL2` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem bracketingNumberL2_mono_set {μ : Measure α} (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)}
    (hsub : ℱ ⊆ 𝒢) : bracketingNumberL2 μ ε ℱ ≤ bracketingNumberL2 μ ε 𝒢 := by
  rcases eq_top_or_lt_top (bracketingNumberL2 μ ε 𝒢) with htop | hlt
  · simp [htop]
  · obtain ⟨B, hB, hcard⟩ := exists_isL2BracketingCover_card_eq hlt
    exact hcard ▸ bracketingNumberL2_le_card (hB.mono_set hsub)

/-- Antitonicity of `bracketingNumberL2` under $\varepsilon_1 \le \varepsilon_2$. -/
theorem bracketingNumberL2_anti_eps {μ : Measure α} {ε₁ ε₂ : ℝ} (ℱ : Set (α → ℝ))
    (hε : ε₁ ≤ ε₂) : bracketingNumberL2 μ ε₂ ℱ ≤ bracketingNumberL2 μ ε₁ ℱ := by
  rcases eq_top_or_lt_top (bracketingNumberL2 μ ε₁ ℱ) with htop | hlt
  · simp [htop]
  · obtain ⟨B, hB, hcard⟩ := exists_isL2BracketingCover_card_eq hlt
    exact hcard ▸ bracketingNumberL2_le_card (hB.mono_eps hε)

/-- Subadditivity of `bracketingNumberL2` over binary unions $\mathcal{F} \cup \mathcal{G}$. -/
theorem bracketingNumberL2_union_le (μ : Measure α) (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumberL2 μ ε (ℱ ∪ 𝒢) ≤ bracketingNumberL2 μ ε ℱ + bracketingNumberL2 μ ε 𝒢 := by
  classical
  rcases eq_top_or_lt_top (bracketingNumberL2 μ ε ℱ) with h₁ | h₁
  · simp [h₁]
  rcases eq_top_or_lt_top (bracketingNumberL2 μ ε 𝒢) with h₂ | h₂
  · simp [h₂]
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isL2BracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isL2BracketingCover_card_eq h₂
  exact (bracketingNumberL2_le_card (hB₁.union hB₂)).trans
    ((Nat.cast_le.mpr (Finset.card_union_le B₁ B₂)).trans_eq (by push_cast; rw [hcard₁, hcard₂]))

/-- Probability-space $L^1 \le L^2$ bracketing number comparison. -/
theorem bracketingNumber_le_bracketingNumberL2 {μ : Measure α} [IsProbabilityMeasure μ] (ε : ℝ)
    (ℱ : Set (α → ℝ)) : bracketingNumber μ ε ℱ ≤ bracketingNumberL2 μ ε ℱ := by
  rcases eq_top_or_lt_top (bracketingNumberL2 μ ε ℱ) with htop | hlt
  · simp [htop]
  · obtain ⟨B, hB, hcard⟩ := exists_isL2BracketingCover_card_eq hlt
    exact hcard ▸ bracketingNumber_le_card hB.isBracketingCover
end L2Bracketing

/-! ### 3. Lipschitz Parametric $L^2$-Bracketing and Polynomial Euclidean Growth -/

section LipschitzL2Bracketing
variable {α Θ : Type*} [MeasurableSpace α] [PseudoMetricSpace Θ]

/-- Constructive Lipschitz-in-parameter $L^2(\mu)$ bracketing cover from a finite $\delta$-cover. -/
theorem isL2BracketingCover_image_lipschitzBrackets [DecidableEq ((α → ℝ) × (α → ℝ))]
    {μ : Measure α} {M : α → ℝ} (hM_lp : MemLp M 2 μ) (hM_nonneg : ∀ a, 0 ≤ M a)
    {f : Θ → α → ℝ} {S : Set Θ} {δ : ℝ≥0} {J : Finset Θ} (hf_lp : ∀ θ ∈ J, MemLp (f θ) 2 μ)
    (hlip : ∀ θ ∈ S, ∀ θ' ∈ J, ∀ a, |f θ a - f θ' a| ≤ dist θ θ' * M a)
    (hcov : Metric.IsCover δ S (J : Set Θ)) :
    IsL2BracketingCover μ (2 * (δ : ℝ) * l2Norm μ M) (f '' S) (lipschitzBrackets f M δ J) := by
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨θ, hθJ, rfl⟩ := mem_lipschitzBrackets_iff.mp hp
    have hθ := hf_lp θ hθJ; have hδM : MemLp ((δ : ℝ) • M) 2 μ := hM_lp.const_smul (δ : ℝ)
    refine ⟨hθ.sub hδM, hθ.add hδM, fun a ↦ by dsimp; linarith [mul_nonneg hδ (hM_nonneg a)], ?_⟩
    rw [show (fun a ↦ (f θ + (δ : ℝ) • M) a - (f θ - (δ : ℝ) • M) a) = (2 * (δ : ℝ)) • M by
        ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      l2Norm_smul, abs_of_nonneg (by positivity)]
  · rintro _ ⟨θ, hθS, rfl⟩
    have hmem := hcov.subset_iUnion_closedBall hθS
    simp only [mem_iUnion, Finset.mem_coe, Metric.mem_closedBall] at hmem
    obtain ⟨θ', hθ'J, hdist⟩ := hmem
    refine ⟨(f θ' - (δ : ℝ) • M, f θ' + (δ : ℝ) • M),
      mem_lipschitzBrackets_iff.mpr ⟨θ', hθ'J, rfl⟩, ?_⟩
    rw [mem_functionBracket_iff]; intro a
    have ha := abs_sub_le_iff.mp
      ((hlip θ hθS θ' hθ'J a).trans (mul_le_mul_of_nonneg_right hdist (hM_nonneg a)))
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

private lemma two_mul_toNNReal_div_le {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) :
    2 * (Real.toNNReal (ε / (2 * L)) : ℝ) * L ≤ ε := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp [hε]
  · rw [Real.coe_toNNReal _ (by positivity)]
    exact (show 2 * (ε / (2 * L)) * L = ε by field_simp [hLpos.ne']).le

/-- Internal covering-number $L^2(\mu)$-bracketing bound for a family Lipschitz on $S$
(van der Vaart, Example 19.7), handling both $\|M\|_{L^2(\mu)} > 0$ and $\|M\|_{L^2(\mu)} = 0$. -/
theorem bracketingNumberL2_image_le_coveringNumber_of_lipschitz
    {μ : Measure α} {M : α → ℝ} (hM_lp : MemLp M 2 μ) (hM_nonneg : ∀ a, 0 ≤ M a)
    {f : Θ → α → ℝ} {S : Set Θ} (hf_lp : ∀ θ ∈ S, MemLp (f θ) 2 μ)
    (hlip : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ a, |f θ₁ a - f θ₂ a| ≤ dist θ₁ θ₂ * M a)
    {ε : ℝ} (hε : 0 ≤ ε) :
    bracketingNumberL2 μ ε (f '' S) ≤
      Metric.coveringNumber (Real.toNNReal (ε / (2 * l2Norm μ M))) S := by
  classical
  let δ : ℝ≥0 := Real.toNNReal (ε / (2 * l2Norm μ M))
  rw [Metric.coveringNumber]
  refine le_iInf fun C ↦ le_iInf fun hCS ↦ le_iInf fun hCcov ↦ ?_
  by_cases hfin : C.Finite
  · let J : Finset Θ := hfin.toFinset; have hJS : (J : Set Θ) ⊆ S := by simpa [J] using hCS
    have hcov : IsL2BracketingCover μ ε (f '' S) (lipschitzBrackets f M δ J) :=
      (isL2BracketingCover_image_lipschitzBrackets hM_lp hM_nonneg
        (fun θ hθ ↦ hf_lp θ (hJS hθ)) (fun θ₁ h₁ θ₂ h₂ ↦ hlip θ₁ h₁ θ₂ (hJS h₂))
        (by simpa [J] using hCcov)).mono_eps (two_mul_toNNReal_div_le hε (l2Norm_nonneg μ M))
    exact ((bracketingNumberL2_le_card hcov).trans
      (mod_cast card_lipschitzBrackets_le f M δ J)).trans_eq hfin.encard_eq_coe_toFinset_card.symm
  · rw [Set.Infinite.encard_eq hfin]; exact le_top

/-- External covering-number $L^2(\mu)$-bracketing bound for a globally Lipschitz family on
$\Theta$, handling both $\|M\|_{L^2(\mu)} > 0$ and $\|M\|_{L^2(\mu)} = 0$. -/
theorem bracketingNumberL2_image_le_externalCoveringNumber_of_lipschitz
    {μ : Measure α} {M : α → ℝ} (hM_lp : MemLp M 2 μ) (hM_nonneg : ∀ a, 0 ≤ M a)
    {f : Θ → α → ℝ} (hf_lp : ∀ θ, MemLp (f θ) 2 μ)
    (hlip : ∀ θ₁ θ₂ a, |f θ₁ a - f θ₂ a| ≤ dist θ₁ θ₂ * M a) (S : Set Θ) {ε : ℝ} (hε : 0 ≤ ε) :
    bracketingNumberL2 μ ε (f '' S) ≤
      Metric.externalCoveringNumber (Real.toNNReal (ε / (2 * l2Norm μ M))) S := by
  classical
  let δ : ℝ≥0 := Real.toNNReal (ε / (2 * l2Norm μ M))
  rw [Metric.externalCoveringNumber]
  refine le_iInf₂ fun C hCcov ↦ ?_
  by_cases hfin : C.Finite
  · let J : Finset Θ := hfin.toFinset
    have hcov : IsL2BracketingCover μ ε (f '' S) (lipschitzBrackets f M δ J) :=
      (isL2BracketingCover_image_lipschitzBrackets hM_lp hM_nonneg
        (fun θ _ ↦ hf_lp θ) (fun θ₁ _ θ₂ _ ↦ hlip θ₁ θ₂)
        (by simpa [J] using hCcov)).mono_eps (two_mul_toNNReal_div_le hε (l2Norm_nonneg μ M))
    exact ((bracketingNumberL2_le_card hcov).trans
      (mod_cast card_lipschitzBrackets_le f M δ J)).trans_eq hfin.encard_eq_coe_toFinset_card.symm
  · rw [Set.Infinite.encard_eq hfin]; exact le_top

/-- External covering-number $L^2(\mu)$-bracketing bound for a family Lipschitz only on $S$. -/
theorem bracketingNumberL2_image_le_externalCoveringNumber_of_lipschitz_on
    {μ : Measure α} {M : α → ℝ} (hM_lp : MemLp M 2 μ) (hM_nonneg : ∀ a, 0 ≤ M a)
    {f : Θ → α → ℝ} {S : Set Θ} (hf_lp : ∀ θ ∈ S, MemLp (f θ) 2 μ)
    (hlip : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ a, |f θ₁ a - f θ₂ a| ≤ dist θ₁ θ₂ * M a)
    {ε : ℝ} (hε : 0 ≤ ε) :
    bracketingNumberL2 μ ε (f '' S) ≤
      Metric.externalCoveringNumber (Real.toNNReal (ε / (4 * l2Norm μ M))) S := by
  have h1 := bracketingNumberL2_image_le_coveringNumber_of_lipschitz hM_lp hM_nonneg hf_lp hlip hε
  have h2 : 2 * Real.toNNReal (ε / (4 * l2Norm μ M)) = Real.toNNReal (ε / (2 * l2Norm μ M)) := by
    apply NNReal.coe_injective; have hL : 0 ≤ l2Norm μ M := l2Norm_nonneg μ M
    push_cast; rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring
  exact h1.trans (h2 ▸ Metric.coveringNumber_two_mul_le_externalCoveringNumber _ S)

/-- Polynomial $L^2(\mu)$-bracketing growth for a Lipschitz family indexed by a bounded subset $S$
of $\mathbb{R}^p$: $\exists C > 0$ with
$N_{[\,]}(\varepsilon, f(S), L^2(\mu)) \le \lceil C / \varepsilon^p \rceil$
for all $\varepsilon \in (0, 1]$. -/
theorem exists_polynomial_bracketingNumberL2_of_bounded_euclidean {p : ℕ} {μ : Measure α}
    {M : α → ℝ} (hM_lp : MemLp M 2 μ) (hM_nonneg : ∀ a, 0 ≤ M a)
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : Bornology.IsBounded S)
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} (hf_lp : ∀ θ ∈ S, MemLp (f θ) 2 μ)
    (hlip : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, ∀ a, |f θ₁ a - f θ₂ a| ≤ dist θ₁ θ₂ * M a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      bracketingNumberL2 μ ε (f '' S) ≤ (Nat.ceil (C / ε ^ p) : ℕ∞) := by
  classical
  obtain ⟨r, hr⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  let R : ℝ≥0 := Real.toNNReal (max r 0)
  have hSR : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (R : ℝ) :=
    hr.trans (Metric.closedBall_subset_closedBall
      (by rw [Real.coe_toNNReal _ (le_max_right r 0)]; exact le_max_left r 0))
  rcases (l2Norm_nonneg μ M).eq_or_lt with hM0 | hMpos
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    have hceil : (1 : ℕ∞) ≤ (Nat.ceil (1 / ε ^ p) : ℕ∞) := Nat.cast_le.mpr
      (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have : (1 : ℝ) ≤ 1 / ε ^ p := (one_le_div (pow_pos hε.1 p)).mpr (pow_le_one₀ hε.1.le hε.2)
        linarith [Nat.ceil_eq_zero.mp h0])
    rcases S.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
    · simp
    · let J : Finset (EuclideanSpace ℝ (Fin p)) := {θ₀}
      have hcov : Metric.IsCover (2 * R) S (J : Set (EuclideanSpace ℝ (Fin p))) := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        intro θ hθ; refine mem_iUnion.mpr ⟨θ₀, mem_iUnion.mpr ⟨by simp [J], ?_⟩⟩
        rw [Metric.mem_closedBall]; push_cast
        linarith [dist_triangle_right θ θ₀ 0, Metric.mem_closedBall.mp (hSR hθ),
          Metric.mem_closedBall.mp (hSR hθ₀)]
      have hbr : IsL2BracketingCover μ ε (f '' S) (lipschitzBrackets f M (2 * R) J) :=
        (isL2BracketingCover_image_lipschitzBrackets hM_lp hM_nonneg
          (fun θ hθ ↦ by rw [Finset.mem_singleton.mp hθ]; exact hf_lp θ₀ hθ₀)
          (fun θ₁ h₁ θ₂ h₂ ↦ by rw [Finset.mem_singleton.mp h₂]; exact hlip θ₁ h₁ θ₀ hθ₀)
          hcov).mono_eps (by rw [← hM0, mul_zero]; exact hε.1.le)
      exact ((bracketingNumberL2_le_card hbr).trans
        (Nat.cast_le.mpr ((card_lipschitzBrackets_le f M (2 * R) J).trans (by simp [J])))).trans
        hceil
  · let L : ℝ := l2Norm μ M; let C : ℝ := (1 + 4 * (R : ℝ) * L) ^ p
    refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
    let δ : ℝ≥0 := Real.toNNReal (ε / (2 * L))
    have hδ_val : (δ : ℝ) = ε / (2 * L) := Real.coe_toNNReal _ (div_nonneg hε.1.le (by positivity))
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by
      have : 0 < ε / (2 * L) := div_pos hε.1 (by positivity)
      rw [← hδ_val, h0, NNReal.coe_zero] at this; exact lt_irrefl 0 this
    have hvol := TauCeti.coveringNumber_le_of_subset_closedBall (ε := δ) hSR
    rw [finrank_euclideanSpace_fin] at hvol
    have hreal : (1 + 2 * (R : ℝ) / (δ : ℝ)) ^ p ≤ C / ε ^ p := by
      have hbase : 1 + 2 * (R : ℝ) / (δ : ℝ) ≤ (1 + 4 * (R : ℝ) * L) / ε := by
        rw [hδ_val, show 2 * (R : ℝ) / (ε / (2 * L)) = 4 * (R : ℝ) * L / ε by
          field_simp [hε.1.ne', hMpos.ne']; ring, add_div]
        gcongr; exact (one_le_div hε.1).mpr hε.2
      exact (pow_le_pow_left₀ (by positivity) hbase p).trans_eq (div_pow _ _ p)
    have hcast : (1 + 2 * (R : ℝ≥0∞) / (δ : ℝ≥0∞)) ^ p =
        ENNReal.ofReal ((1 + 2 * (R : ℝ) / (δ : ℝ)) ^ p) := by
      rw [ENNReal.ofReal_pow (by positivity),
        show (1 + 2 * (R : ℝ) / (δ : ℝ)) = ((1 + 2 * R / δ : ℝ≥0) : ℝ) by simp,
        ENNReal.ofReal_coe_nnreal]; simp [ENNReal.coe_div hδ_ne]
    have henn : (Metric.coveringNumber δ S : ℝ≥0∞) ≤ (Nat.ceil (C / ε ^ p) : ℝ≥0∞) :=
      (hvol.trans_eq hcast).trans ((ENNReal.ofReal_le_ofReal hreal).trans
        ((ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans_eq (ENNReal.ofReal_natCast _)))
    exact (bracketingNumberL2_image_le_coveringNumber_of_lipschitz hM_lp hM_nonneg hf_lp hlip
      hε.1.le).trans (ENat.toENNReal_le.mp (by simpa using henn))

end LipschitzL2Bracketing

/-! ### 4. Hilbert-Sphere Normalization and Two-Factor Lipschitz Control -/

section L2Normalize
variable {α : Type*} [MeasurableSpace α]
/-- $L^2(\mu)$-normalization onto the Hilbert unit sphere ($0$ when $\|f\|_{L^2(\mu)} = 0$). -/
def l2Normalize (μ : Measure α) (f : α → ℝ) : α → ℝ :=
  if l2Norm μ f = 0 then 0 else (l2Norm μ f)⁻¹ • f

/-- Definitional expansion of `l2Normalize`. -/
lemma l2Normalize_def (μ : Measure α) (f : α → ℝ) :
    l2Normalize μ f = if l2Norm μ f = 0 then 0 else (l2Norm μ f)⁻¹ • f := rfl

/-- Normalization of the zero function is zero. -/
@[simp, grind =] theorem l2Normalize_zero (μ : Measure α) :
    l2Normalize μ (0 : α → ℝ) = 0 := by simp [l2Normalize_def]

/-- Explicit scalar formula for `l2Normalize` whenever $\|f\|_{L^2(\mu)} \ne 0$. -/
theorem l2Normalize_of_l2Norm_ne_zero {μ : Measure α} {f : α → ℝ} (h : l2Norm μ f ≠ 0) :
    l2Normalize μ f = (l2Norm μ f)⁻¹ • f := by simp [l2Normalize_def, h]

/-- Pointwise evaluation formula for `l2Normalize`. -/
@[simp, grind =] theorem l2Normalize_apply (μ : Measure α) (f : α → ℝ) (a : α) :
    l2Normalize μ f a = if l2Norm μ f = 0 then 0 else (l2Norm μ f)⁻¹ * f a := by
  by_cases h : l2Norm μ f = 0 <;> simp [l2Normalize_def, h]

/-- Every function with $\|f\|_{L^2(\mu)} \ne 0$ normalizes to unit $L^2(\mu)$ seminorm. -/
theorem l2Norm_l2Normalize {μ : Measure α} {f : α → ℝ} (h : l2Norm μ f ≠ 0) :
    l2Norm μ (l2Normalize μ f) = 1 := by
  rw [l2Normalize_of_l2Norm_ne_zero h, l2Norm_smul,
    abs_of_nonneg (inv_nonneg.mpr (l2Norm_nonneg μ f)), inv_mul_cancel₀ h]

/-- `l2Normalize` preserves `MemLp · 2 μ`. -/
theorem memLp_l2Normalize {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (l2Normalize μ f) 2 μ := by
  by_cases h : l2Norm μ f = 0
  · simp [l2Normalize_def, h]
  · rw [l2Normalize_of_l2Norm_ne_zero h]; exact hf.const_smul _

/-- Two-factor Hilbert-sphere Lipschitz inequality for `l2Normalize`. -/
theorem l2Norm_l2Normalize_sub_le {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_pos : 0 < l2Norm μ f) (hg_pos : 0 < l2Norm μ g) :
    l2Norm μ (fun a ↦ l2Normalize μ f a - l2Normalize μ g a) ≤
      2 * l2Norm μ (fun a ↦ f a - g a) / l2Norm μ f := by
  set nf : ℝ := l2Norm μ f; set ng : ℝ := l2Norm μ g
  rw [show (fun a ↦ l2Normalize μ f a - l2Normalize μ g a) =
      nf⁻¹ • (f - g) + (nf⁻¹ - ng⁻¹) • g by
    rw [l2Normalize_of_l2Norm_ne_zero hf_pos.ne', l2Normalize_of_l2Norm_ne_zero hg_pos.ne']
    ext a; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring]
  have htri := l2Norm_add_le ((hf.sub hg).const_smul nf⁻¹) (hg.const_smul (nf⁻¹ - ng⁻¹))
  rw [l2Norm_smul, l2Norm_smul, abs_of_pos (inv_pos.mpr hf_pos),
    show |nf⁻¹ - ng⁻¹| * ng = |nf - ng| / nf by
      rw [show nf⁻¹ - ng⁻¹ = (ng - nf) / (nf * ng) by field_simp [hf_pos.ne', hg_pos.ne'],
        abs_div, abs_of_pos (mul_pos hf_pos hg_pos), abs_sub_comm]
      field_simp [hf_pos.ne', hg_pos.ne']] at htri
  have hdiv := div_le_div_of_nonneg_right (abs_l2Norm_sub_l2Norm_le hf hg) hf_pos.le
  have heq : l2Norm μ (f - g) = l2Norm μ (fun a ↦ f a - g a) := rfl
  linarith [show nf⁻¹ * l2Norm μ (f - g) + l2Norm μ (f - g) / nf =
    2 * l2Norm μ (fun a ↦ f a - g a) / nf by rw [heq]; ring]

/-- Lower-threshold corollary of `l2Norm_l2Normalize_sub_le` when
$\varepsilon \le \|f\|_{L^2(\mu)}$. -/
theorem l2Norm_l2Normalize_sub_le_of_le {μ : Measure α} {f g : α → ℝ} {ε : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hε : 0 < ε)
    (hεf : ε ≤ l2Norm μ f) (hg_pos : 0 < l2Norm μ g) :
    l2Norm μ (fun a ↦ l2Normalize μ f a - l2Normalize μ g a) ≤
      2 * l2Norm μ (fun a ↦ f a - g a) / ε :=
  (l2Norm_l2Normalize_sub_le hf hg (hε.trans_le hεf) hg_pos).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (l2Norm_nonneg μ _)) hε hεf)
end L2Normalize

/-! ### 5. Sub-Gaussian Weighted Empirical Processes and Uniform Euclidean Chaining -/

section WeightedEmpiricalProcess
variable {α Ω : Type*}
/-- Normalized weighted empirical process
$Z_n(g)(\omega) := n^{-1/2} \sum_{m=1}^n \xi_m(\omega)\, g(x_m)$ on `EmpiricalL2 x`. -/
def normalizedWeightedProcess (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (g : EmpiricalL2 x) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ m : Fin n, ξ m ω * (toEmpiricalL2 x).symm g (x m)

/-- Definitional expansion of `normalizedWeightedProcess`. -/
lemma normalizedWeightedProcess_def (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (g : EmpiricalL2 x) (ω : Ω) :
    normalizedWeightedProcess n ξ x g ω =
      (√(n : ℝ))⁻¹ * ∑ m : Fin n, ξ m ω * (toEmpiricalL2 x).symm g (x m) := rfl

/-- `normalizedWeightedProcess` vanishes at $0$. -/
@[simp, grind =] theorem normalizedWeightedProcess_zero (n : ℕ) (ξ : Fin n → Ω → ℝ)
    (x : Fin n → α) (ω : Ω) : normalizedWeightedProcess n ξ x 0 ω = 0 := by
  simp [normalizedWeightedProcess_def]

/-- Additivity of `normalizedWeightedProcess`. -/
@[simp] theorem normalizedWeightedProcess_add (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (g h : EmpiricalL2 x) (ω : Ω) :
    normalizedWeightedProcess n ξ x (g + h) ω =
      normalizedWeightedProcess n ξ x g ω + normalizedWeightedProcess n ξ x h ω := by
  simp only [normalizedWeightedProcess_def, toEmpiricalL2_symm_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Negation equivariance of `normalizedWeightedProcess`. -/
@[simp] theorem normalizedWeightedProcess_neg (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (g : EmpiricalL2 x) (ω : Ω) :
    normalizedWeightedProcess n ξ x (-g) ω = -normalizedWeightedProcess n ξ x g ω := by
  simp only [normalizedWeightedProcess_def, toEmpiricalL2_symm_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

/-- Subtraction equivariance of `normalizedWeightedProcess`. -/
@[simp] theorem normalizedWeightedProcess_sub (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (g h : EmpiricalL2 x) (ω : Ω) :
    normalizedWeightedProcess n ξ x (g - h) ω =
      normalizedWeightedProcess n ξ x g ω - normalizedWeightedProcess n ξ x h ω := by
  simp only [normalizedWeightedProcess_def, toEmpiricalL2_symm_sub, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

/-- Scalar homogeneity of `normalizedWeightedProcess`. -/
@[simp] theorem normalizedWeightedProcess_smul (n : ℕ) (ξ : Fin n → Ω → ℝ) (x : Fin n → α)
    (c : ℝ) (g : EmpiricalL2 x) (ω : Ω) :
    normalizedWeightedProcess n ξ x (c • g) ω = c * normalizedWeightedProcess n ξ x g ω := by
  rw [normalizedWeightedProcess_def, normalizedWeightedProcess_def]
  simp only [toEmpiricalL2_symm_smul, Pi.smul_apply, smul_eq_mul,
    show ∀ m : Fin n, ξ m ω * (c * (toEmpiricalL2 x).symm g (x m)) =
      c * (ξ m ω * (toEmpiricalL2 x).symm g (x m)) from fun _ ↦ by ring, ← Finset.mul_sum]; ring

/-- Measurability of `normalizedWeightedProcess` under coordinatewise measurable multipliers. -/
theorem measurable_normalizedWeightedProcess [MeasurableSpace Ω] (n : ℕ) {ξ : Fin n → Ω → ℝ}
    (hmeas : ∀ m, Measurable (ξ m)) (x : Fin n → α) (g : EmpiricalL2 x) :
    Measurable (normalizedWeightedProcess n ξ x g) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦
    (hmeas m).mul measurable_const)

/-- Under independent $v$-sub-Gaussian multipliers $(\xi_m)_{m < n}$, `normalizedWeightedProcess`
has $\sqrt{v}$-sub-Gaussian increments with respect to `EmpiricalL2 x`. -/
theorem isSubgaussianIncrementProcess_normalizedWeightedProcess [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) {ξ : Fin n → Ω → ℝ} {v : ℝ≥0} (x : Fin n → α)
    (hindep : iIndepFun ξ P) (hmeas : ∀ m, Measurable (ξ m))
    (hsubg : ∀ m, HasSubgaussianMGF (ξ m) v P) :
    IsSubgaussianIncrementProcess (normalizedWeightedProcess n ξ x) (NNReal.sqrt v) P := by
  rw [isSubgaussianIncrementProcess_iff]
  refine ⟨fun g ↦ measurable_normalizedWeightedProcess n hmeas x g, fun u w ↦ ?_⟩
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun m : Fin n ↦
    (√(n : ℝ))⁻¹ * ((toEmpiricalL2 x).symm u (x m) - (toEmpiricalL2 x).symm w (x m))
  have ha_norm : ‖a‖₊ = nnDist u w := NNReal.coe_injective <| by
    rw [coe_nnNorm, coe_nnDist, EuclideanSpace.norm_eq,
      show dist u w = empiricalL2Dist x ((toEmpiricalL2 x).symm u) ((toEmpiricalL2 x).symm w) by
        simpa only [Equiv.apply_symm_apply] using
          dist_toEmpiricalL2 x ((toEmpiricalL2 x).symm u) ((toEmpiricalL2 x).symm w)]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (empiricalL2Dist_nonneg _ _ _)).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), empiricalL2Dist_sq,
      empiricalExpectation_def, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [a, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hproj :=
    (isSubgaussianVec_euclideanSpace_of_iIndepFun hindep hsubg).hasSubgaussianMGF_inner a
  rw [show ‖a‖₊ ^ 2 * v = (NNReal.sqrt v * nnDist u w) ^ 2 by
    rw [ha_norm, mul_pow, NNReal.sq_sqrt, mul_comm]] at hproj
  refine hproj.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, a, normalizedWeightedProcess_def]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Unit-variance-proxy specialization ($v = 1$) of
`isSubgaussianIncrementProcess_normalizedWeightedProcess`. -/
theorem isSubgaussianIncrementProcess_normalizedWeightedProcess_one [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) {ξ : Fin n → Ω → ℝ} (x : Fin n → α)
    (hindep : iIndepFun ξ P) (hmeas : ∀ m, Measurable (ξ m))
    (hsubg : ∀ m, HasSubgaussianMGF (ξ m) 1 P) :
    IsSubgaussianIncrementProcess (normalizedWeightedProcess n ξ x) 1 P := by
  simpa using isSubgaussianIncrementProcess_normalizedWeightedProcess n x hindep hmeas hsubg

private lemma coe_nnreal_sqrt (v : ℝ≥0) : ((NNReal.sqrt v : ℝ≥0) : ℝ) = √(v : ℝ) :=
  (sq_eq_sq₀ (NNReal.coe_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [← NNReal.coe_pow, NNReal.sq_sqrt, Real.sq_sqrt v.coe_nonneg])

private lemma sum_dyadic_Icc_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 ∧
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ m ∧
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih.1, ih.2, pow_succ]
      push_cast; constructor <;> ring
  have hp : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  have hp2 : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by positivity
  exact ⟨by linarith [(h K).1], by linarith [(h K).2]⟩

private lemma empiricalL2Dist_le_of_pointwise_mul {n : ℕ} (x : Fin n → α)
    {f g M : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ m : Fin n, |f (x m) - g (x m)| ≤ c * M (x m)) :
    empiricalL2Dist x f g ≤ c * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) := by
  rw [← sq_le_sq₀ (empiricalL2Dist_nonneg x f g) (mul_nonneg hc (Real.sqrt_nonneg _)),
    empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin, mul_pow,
    Real.sq_sqrt (by positivity),
    show c ^ 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) =
      (n : ℝ)⁻¹ * ∑ m : Fin n, (c * M (x m)) ^ 2 by
        rw [mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  rw [← sq_abs (f (x m) - g (x m))]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt m) 2

private lemma sqrt_log_two_mul_covering_le_linear {p n : ℕ} (x : Fin n → α)
    {F : Finset (EuclideanSpace ℝ (Fin p))} (hF : F.Nonempty)
    {t₀ : EuclideanSpace ℝ (Fin p)} {R : ℝ} (hR : 0 < R)
    (hFball : (F : Set (EuclideanSpace ℝ (Fin p))) ⊆ Metric.closedBall t₀ R)
    {g : EuclideanSpace ℝ (Fin p) → α → ℝ} {L D_env : ℝ} (hL : 0 < L) (hD_env : 0 < D_env)
    {M : α → ℝ} (hlip : ∀ t ∈ F, ∀ s ∈ F, ∀ a, |g t a - g s a| ≤ L * ‖t - s‖ * M a)
    (hMn_pos : 0 < √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)) (k : ℕ) (hk1 : 1 ≤ k) :
    let M_n : ℝ := √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
    let S : Set (EmpiricalL2 x) := (fun t ↦ toEmpiricalL2 x (g t)) '' (F : Set _)
    √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (2 * D_env * M_n / 2 ^ k)) S).toNat :
      ℝ))) ≤ √(Real.log 2 + (p : ℝ) * Real.log (1 + L * R / D_env)) +
        √((p : ℝ) * Real.log 2) * (k : ℝ) := by
  classical
  intro M_n S
  let D : ℝ := 2 * D_env * M_n; let r_k : ℝ := 2 * D_env / (L * 2 ^ k)
  let r_nn : ℝ≥0 := Real.toNNReal r_k
  have hrnn_coe : (r_nn : ℝ) = r_k := Real.coe_toNNReal r_k (by positivity)
  have hrnn_ne : r_nn ≠ 0 := fun h0 ↦
    (show 0 < r_k by positivity).ne' (by simpa [h0] using hrnn_coe.symm)
  have hFball' : (F : Set (EuclideanSpace ℝ (Fin p))) ⊆ Metric.closedBall t₀ (Real.toNNReal R) := by
    simpa [Real.coe_toNNReal R hR.le] using hFball
  obtain ⟨N, hNF, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hrnn_ne hFball'
  rw [finrank_euclideanSpace_fin, Real.coe_toNNReal R hR.le, hrnn_coe] at hNcard
  let N' : Finset (EmpiricalL2 x) := N.image fun t ↦ toEmpiricalL2 x (g t)
  have hN'sub : (N' : Set (EmpiricalL2 x)) ⊆ S := by
    rintro u hu; simp only [N', S, Finset.coe_image, mem_image, Finset.mem_coe] at hu ⊢
    obtain ⟨t, htN, rfl⟩ := hu; exact ⟨t, hNF htN, rfl⟩
  have hN'cov : Metric.IsCover (Real.toNNReal (D / 2 ^ k)) S (N' : Set (EmpiricalL2 x)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨t, htF, rfl⟩
    have hmem := hNcov.subset_iUnion_closedBall htF
    simp only [mem_iUnion, Finset.mem_coe, Metric.mem_closedBall] at hmem
    obtain ⟨s, hsN, hts⟩ := hmem
    refine mem_iUnion.mpr ⟨toEmpiricalL2 x (g s), mem_iUnion.mpr
      ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsN, rfl⟩), ?_⟩⟩
    rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (by positivity)]
    have hts' : ‖t - s‖ ≤ r_k := by rwa [← dist_eq_norm, ← hrnn_coe]
    calc empiricalL2Dist x (g t) (g s)
      _ ≤ (L * ‖t - s‖) * M_n := empiricalL2Dist_le_of_pointwise_mul x (by positivity)
          fun m ↦ hlip t (Finset.mem_coe.mp htF) s (Finset.mem_coe.mp (hNF hsN)) (x m)
      _ ≤ (L * r_k) * M_n := by gcongr
      _ = D / 2 ^ k := by simp only [D, r_k]; field_simp [hL.ne']
  have hcov_le : Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S ≤ (N'.card : ℕ∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hN'cov.coveringNumber_le_encard hN'sub
  have hcov_toNat : ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat : ℝ) ≤ N.card := by
    have hle : (Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat ≤ N'.card := by
      simpa using ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top N'.card)
    exact_mod_cast hle.trans Finset.card_image_le
  have hcov_pos : 0 < ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat : ℝ) := by
    have hne := ne_top_of_le_ne_top (ENat.natCast_ne_top N'.card) hcov_le
    have hS_ne : S.Nonempty := (Finset.coe_nonempty.mpr hF).image _
    have hpos : 0 < Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S :=
      Metric.coveringNumber_pos_iff.mpr hS_ne
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
      hpos.ne' ((ENat.natCast_toNat hne).symm.trans (by rw [h0]; rfl)))
  have hbase : 1 + 2 * R / r_k ≤ (1 + L * R / D_env) * (2 : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [show 2 * R / r_k = (L * R / D_env) * (2 : ℝ) ^ k by
      simp only [r_k]; field_simp [hD_env.ne', hL.ne']]; nlinarith
  let a : ℝ := Real.log 2 + (p : ℝ) * Real.log (1 + L * R / D_env)
  let b : ℝ := (p : ℝ) * Real.log 2
  have ha_nn : 0 ≤ a := add_nonneg (Real.log_nonneg one_le_two)
    (mul_nonneg (Nat.cast_nonneg p)
      (Real.log_nonneg (by linarith [show 0 ≤ L * R / D_env by positivity])))
  have hb_nn : 0 ≤ b := mul_nonneg (Nat.cast_nonneg p) (Real.log_nonneg one_le_two)
  have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat : ℝ)) ≤
      a + b * (k : ℝ) := by
    calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat : ℝ))
      _ ≤ Real.log (2 * ((1 + L * R / D_env) * (2 : ℝ) ^ k) ^ p) := Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left ((hcov_toNat.trans hNcard).trans
            (pow_le_pow_left₀ (by positivity) hbase p)) zero_le_two)
      _ = a + b * (k : ℝ) := by
        rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]; simp only [a, b]; ring
  have hk_le : √(b * (k : ℝ)) ≤ √b * (k : ℝ) := by
    rw [Real.sqrt_mul hb_nn]
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith)
      (Real.sqrt_nonneg b)
  have hsqrt_add : √(a + b * (k : ℝ)) ≤ √a + √(b * (k : ℝ)) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (add_nonneg ha_nn (mul_nonneg hb_nn (Nat.cast_nonneg k)))]
    nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt (mul_nonneg hb_nn (Nat.cast_nonneg k)),
      Real.sqrt_nonneg a, Real.sqrt_nonneg (b * (k : ℝ))]
  exact (Real.sqrt_le_sqrt hlog_le).trans (hsqrt_add.trans (by linarith))

/-- Uniform Euclidean chaining bound for `normalizedWeightedProcess` over any finite parameter set
$F \subseteq \overline{B}(t_0, R) \subset \mathbb{R}^p$ with $t_0 \in F$ and $g_{t_0} = 0$,
independent of $|F|$ and the sample size $n$. -/
theorem integral_sup'_abs_normalizedWeightedProcess_le_of_lipschitz
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {ξ : Fin n → Ω → ℝ} {v : ℝ≥0} (x : Fin n → α)
    (hindep : iIndepFun ξ P) (hmeas : ∀ m, Measurable (ξ m))
    (hsubg : ∀ m, HasSubgaussianMGF (ξ m) v P)
    {F : Finset (EuclideanSpace ℝ (Fin p))} {t₀ : EuclideanSpace ℝ (Fin p)} (ht₀ : t₀ ∈ F)
    {R : ℝ} (hR : 0 < R) (hFball : (F : Set (EuclideanSpace ℝ (Fin p))) ⊆ Metric.closedBall t₀ R)
    {g : EuclideanSpace ℝ (Fin p) → α → ℝ} (hg0 : g t₀ = 0)
    {L D_env : ℝ} (hL : 0 ≤ L) (hD_env : 0 < D_env) {M : α → ℝ}
    (hlip : ∀ t ∈ F, ∀ s ∈ F, ∀ a, |g t a - g s a| ≤ L * ‖t - s‖ * M a)
    (henv : ∀ t ∈ F, ∀ a, |g t a| ≤ D_env * M a) :
    let M_n : ℝ := √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
    ∫ ω, F.sup' ⟨t₀, ht₀⟩ (fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|) ∂P ≤
      24 * √((p : ℝ) + 1) * √(v : ℝ) * D_env * M_n *
        (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by
  classical
  intro M_n
  have hMn_nn : 0 ≤ M_n := Real.sqrt_nonneg _
  let X : EmpiricalL2 x → Ω → ℝ := normalizedWeightedProcess n ξ x
  have hX := isSubgaussianIncrementProcess_normalizedWeightedProcess n x hindep hmeas hsubg
  let S : Finset (EmpiricalL2 x) := F.image fun t ↦ toEmpiricalL2 x (g t)
  have h0S : (0 : EmpiricalL2 x) ∈ S := Finset.mem_image.mpr ⟨t₀, ht₀, by simp [hg0]⟩
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hsup_eq : ∀ ω, F.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X (toEmpiricalL2 x (g t)) ω|) =
      S.sup' hS (fun u ↦ |X u ω - X 0 ω|) := fun ω ↦ le_antisymm
    (Finset.sup'_le ⟨t₀, ht₀⟩ _ fun t ht ↦ by
      simpa only [X, normalizedWeightedProcess_zero, sub_zero] using
        Finset.le_sup' (s := S) (fun u ↦ |X u ω - X 0 ω|) (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    (Finset.sup'_le hS _ fun u hu ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      simpa only [X, normalizedWeightedProcess_zero, sub_zero] using
        Finset.le_sup' (s := F) (fun t ↦ |X (toEmpiricalL2 x (g t)) ω|) ht)
  change ∫ ω, F.sup' ⟨t₀, ht₀⟩ (fun t ↦ |X (toEmpiricalL2 x (g t)) ω|) ∂P ≤ _
  simp_rw [hsup_eq]
  have hrhs_nn : 0 ≤ 24 * √((p : ℝ) + 1) * √(v : ℝ) * D_env * M_n *
      (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by positivity
  have hdiam_env : ∀ u ∈ S, ∀ w ∈ S, dist u w ≤ 2 * D_env * M_n := fun u hu w hw ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    rw [dist_toEmpiricalL2]
    exact empiricalL2Dist_le_of_pointwise_mul x (by positivity) fun m ↦ by
      have htri : |g t (x m) - g s (x m)| ≤ |g t (x m)| + |g s (x m)| := by
        simpa [sub_eq_add_neg] using abs_add_le (g t (x m)) (-g s (x m))
      linarith [henv t ht (x m), henv s hs (x m)]
  rcases hMn_nn.eq_or_lt with hMn0 | hMn_pos
  · have hz := hX.integral_sup'_abs_sub_le_absDudleyEntropyIntegral hS h0S (D := 0) le_rfl
      fun u hu w hw ↦ by simpa [← hMn0] using hdiam_env u hu w hw
    rw [absDudleyEntropyIntegral_of_nonpos le_rfl, mul_zero] at hz; exact hz.trans hrhs_nn
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hz := hX.integral_sup'_abs_sub_le_absDudleyEntropyIntegral hS h0S (D := 0) le_rfl
      fun u hu w hw ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        rw [dist_toEmpiricalL2]
        simpa using empiricalL2Dist_le_of_pointwise_mul (M := M) x le_rfl fun m ↦ by
          simpa using hlip t ht s hs (x m)
    rw [absDudleyEntropyIntegral_of_nonpos le_rfl, mul_zero] at hz; exact hz.trans hrhs_nn
  let D : ℝ := 2 * D_env * M_n; have hD_pos : 0 < D := by positivity
  let a : ℝ := Real.log 2 + (p : ℝ) * Real.log (1 + L * R / D_env)
  let b : ℝ := (p : ℝ) * Real.log 2
  have hS_coe : (S : Set (EmpiricalL2 x)) = (fun t ↦ toEmpiricalL2 x (g t)) '' (F : Set _) := by
    simp [S]
  have hstep : ∀ K : ℕ, ∫ ω, S.sup' hS (fun u ↦ |X u ω - X 0 ω|) ∂P ≤
      6 * √(v : ℝ) * D * (√a + 2 * √b) +
        (√(v : ℝ) * D * √(2 * Real.log (2 * S.card))) * (1 / 2 : ℝ) ^ K := fun K ↦ by
    have hdy := hX.integral_sup'_abs_sub_le_dyadicSum hS h0S hD_pos hdiam_env K
    rw [coe_nnreal_sqrt v] at hdy
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
        √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
          (S : Set (EmpiricalL2 x))).toNat : ℝ))) ≤ D * (√a + 2 * √b) := by
      calc ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
            √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k))
              (S : Set (EmpiricalL2 x))).toNat : ℝ)))
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * (√a + √b * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hS_coe ▸
            sqrt_log_two_mul_covering_le_linear x ⟨t₀, ht₀⟩ hR hFball hL_pos hD_env hlip
              hMn_pos k (Finset.mem_Icc.mp hk).1) (by positivity)
        _ = D * (√a * ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k +
            √b * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [one_div, inv_pow, div_eq_mul_inv]; ring
        _ ≤ D * (√a * 1 + √b * 2) := by
          gcongr
          · exact (sum_dyadic_Icc_le K).1
          · exact (sum_dyadic_Icc_le K).2
        _ = D * (√a + 2 * √b) := by ring
    refine hdy.trans (le_of_le_of_eq (add_le_add
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)) le_rfl) ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]; ring
  have hlim : ∫ ω, S.sup' hS (fun u ↦ |X u ω - X 0 ω|) ∂P ≤ 6 * √(v : ℝ) * D * (√a + 2 * √b) :=
    ge_of_tendsto (f := fun K : ℕ ↦ 6 * √(v : ℝ) * D * (√a + 2 * √b) +
      (√(v : ℝ) * D * √(2 * Real.log (2 * S.card))) * (1 / 2 : ℝ) ^ K)
      (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _))
      (Filter.Eventually.of_forall hstep)
  have hlog2_le_one : Real.log 2 ≤ 1 :=
    (Real.log_le_log zero_lt_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 1)
  have ha_le : a ≤ ((p : ℝ) + 1) * (Real.log (2 * (1 + 4 * L * R / D_env)) + 1) := by
    have hq : 0 ≤ L * R / D_env := by positivity
    have h4 : 4 * L * R / D_env = 4 * (L * R / D_env) := by ring
    have hlm : Real.log (1 + L * R / D_env) ≤ Real.log (2 * (1 + 4 * L * R / D_env)) :=
      Real.log_le_log (by positivity) (by rw [h4]; linarith)
    have hl2 : Real.log 2 ≤ Real.log (2 * (1 + 4 * L * R / D_env)) :=
      Real.log_le_log zero_lt_two (by rw [h4]; linarith)
    simp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hsqrt_a : √a ≤ √((p : ℝ) + 1) * √(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) :=
    (Real.sqrt_le_sqrt ha_le).trans_eq (Real.sqrt_mul (by positivity) _)
  have hsqrt_b : √b ≤ √((p : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by simp only [b]; nlinarith [Nat.cast_nonneg (α := ℝ) p])
  have hcomb : √a + 2 * √b ≤
      2 * √((p : ℝ) + 1) * (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by
    have : 0 ≤ √((p : ℝ) + 1) * √(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) := by positivity
    linarith
  exact (hlim.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))).trans_eq
    (by simp only [D]; ring)

private lemma continuousOn_abs_normalizedWeightedProcess {p n : ℕ} {ξ : Fin n → Ω → ℝ}
    (x : Fin n → α) {K : Set (EuclideanSpace ℝ (Fin p))} {g : EuclideanSpace ℝ (Fin p) → α → ℝ}
    (hg_cont : ∀ a, ContinuousOn (fun t ↦ g t a) K) (ω : Ω) :
    ContinuousOn (fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|) K := by
  have hfin : ∀ s : Finset (Fin n),
      ContinuousOn (fun t ↦ ∑ m ∈ s, ξ m ω * g t (x m)) K := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert m s hms ih =>
      have hadd : ContinuousOn (fun t ↦ ξ m ω * g t (x m) + ∑ j ∈ s, ξ j ω * g t (x j)) K :=
        (continuousOn_const.mul (hg_cont (x m))).add ih
      simpa only [Finset.sum_insert hms] using hadd
  exact (continuousOn_const.mul (hfin Finset.univ)).abs

private lemma integrable_sup'_of_integrable [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s _ hs' ih =>
    convert (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) using 1
    ext ω; exact Finset.sup'_cons hs' (fun i ↦ f i ω)

section CompactWeightedChaining
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ} {ξ : Fin n → Ω → ℝ} {v : ℝ≥0} (x : Fin n → α)
  (hindep : iIndepFun ξ P) (hmeas : ∀ m, Measurable (ξ m))
  (hsubg : ∀ m, HasSubgaussianMGF (ξ m) v P)
  {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
  {t₀ : EuclideanSpace ℝ (Fin p)} (ht₀ : t₀ ∈ K)
  {R : ℝ} (hR : 0 < R) (hKball : K ⊆ Metric.closedBall t₀ R)
  {g : EuclideanSpace ℝ (Fin p) → α → ℝ} (hg0 : g t₀ = 0)
  (hg_cont : ∀ a, ContinuousOn (fun t ↦ g t a) K)
  {L D_env : ℝ} (hL : 0 ≤ L) (hD_env : 0 < D_env) {M : α → ℝ}
  (hlip : ∀ t ∈ K, ∀ s ∈ K, ∀ a, |g t a - g s a| ≤ L * ‖t - s‖ * M a)
  (henv : ∀ t ∈ K, ∀ a, |g t a| ≤ D_env * M a)
include hindep hmeas hsubg hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv

private lemma lintegral_sSup_abs_normalizedWeightedProcess_le :
    let M_n : ℝ := √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
    let S : Ω → ℝ := fun ω ↦
      sSup ((fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|) '' K)
    Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      ∫⁻ ω, ENNReal.ofReal (S ω) ∂P ≤
        ENNReal.ofReal (24 * √((p : ℝ) + 1) * √(v : ℝ) * D_env * M_n *
          (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1)) := by
  classical
  intro M_n S
  let Z : EuclideanSpace ℝ (Fin p) → Ω → ℝ := fun t ω ↦
    |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|
  have : Nonempty ↥K := ⟨⟨t₀, ht₀⟩⟩
  let d : ℕ → ↥K := TopologicalSpace.denseSeq ↥K
  let F : ℕ → Finset (EuclideanSpace ℝ (Fin p)) := fun k ↦
    insert t₀ ((Finset.range (k + 1)).image fun j ↦ (d j : EuclideanSpace ℝ (Fin p)))
  have ht₀F : ∀ k, t₀ ∈ F k := fun _ ↦ Finset.mem_insert_self _ _
  have hFK : ∀ k, (F k : Set (EuclideanSpace ℝ (Fin p))) ⊆ K := fun k t ht ↦ by
    simp only [F, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
      Finset.mem_coe, Finset.mem_range] at ht
    rcases ht with rfl | ⟨j, _, rfl⟩
    · exact ht₀
    · exact (d j).property
  have hFmono : Monotone F := fun k₁ k₂ hle t ht ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht ⊢
    rcases ht with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, by omega, rfl⟩
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (F k).sup' ⟨t₀, ht₀F k⟩ (fun t ↦ Z t ω)
  have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦
    (abs_nonneg _).trans (Finset.le_sup' (s := F k) (fun t ↦ Z t ω) (ht₀F k))
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ by
    convert Finset.measurable_sup' ⟨t₀, ht₀F k⟩ fun t _ ↦
      continuous_abs.measurable.comp
        (measurable_normalizedWeightedProcess n hmeas x (toEmpiricalL2 x (g t))) using 1
    ext ω
    exact (Finset.sup'_apply ⟨t₀, ht₀F k⟩
      (fun t ↦ abs ∘ normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t))) ω).symm
  have hY_mono : Monotone Y := fun k₁ k₂ hle ω ↦
    Finset.sup'_mono (fun t ↦ Z t ω) (hFmono hle) ⟨t₀, ht₀F k₁⟩
  have hS_bdd : ∀ ω, BddAbove ((fun t ↦ Z t ω) '' K) := fun ω ↦
    (hK.image_of_continuousOn (continuousOn_abs_normalizedWeightedProcess x hg_cont ω)).bddAbove
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    (abs_nonneg _).trans (le_csSup (hS_bdd ω) ⟨t₀, ht₀, rfl⟩)
  have hY_le_S : ∀ k ω, Y k ω ≤ S ω := fun k ω ↦
    Finset.sup'_le ⟨t₀, ht₀F k⟩ _ fun t ht ↦
      le_csSup (hS_bdd ω) ⟨t, hFK k (Finset.mem_coe.mpr ht), rfl⟩
  have htendsto : ∀ ω, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (S ω)) := fun ω ↦ by
    have hci : ⨆ k, Y k ω = S ω := by
      refine le_antisymm (ciSup_le fun k ↦ hY_le_S k ω) (csSup_le (Nonempty.image _ ⟨t₀, ht₀⟩) ?_)
      rintro _ ⟨t, htK, rfl⟩; by_contra! hgt
      let U : Set ↥K := {u : ↥K | ⨆ k, Y k ω < Z (u : EuclideanSpace ℝ (Fin p)) ω}
      have hU_open : IsOpen U := isOpen_lt continuous_const
        (continuousOn_abs_normalizedWeightedProcess x hg_cont ω).domRestrict
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ↥K).exists_mem_open hU_open
        ⟨⟨t, htK⟩, hgt⟩
      rw [Set.mem_ofPred_eq] at hj
      have h1 : Z (d j : EuclideanSpace ℝ (Fin p)) ω ≤ Y j ω :=
        Finset.le_sup' (s := F j) (fun t ↦ Z t ω) (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩))
      have h2 : Y j ω ≤ ⨆ k, Y k ω := le_ciSup ⟨S ω, by rintro _ ⟨k, rfl⟩; exact hY_le_S k ω⟩ j
      linarith
    rw [← hci]
    exact tendsto_atTop_ciSup (fun k₁ k₂ hle ↦ hY_mono hle ω)
      ⟨S ω, by rintro _ ⟨k, rfl⟩; exact hY_le_S k ω⟩
  have hS_meas : Measurable S :=
    measurable_of_tendsto_metrizable hY_meas (tendsto_pi_nhds.mpr htendsto)
  have hS_iSup : (fun ω ↦ ENNReal.ofReal (S ω)) = fun ω ↦ ⨆ k, ENNReal.ofReal (Y k ω) := by
    ext ω
    refine le_antisymm
      (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (S ω)).comp (htendsto ω))
        (Filter.Eventually.of_forall fun k ↦ le_iSup (fun j ↦ ENNReal.ofReal (Y j ω)) k))
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hY_le_S k ω))
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦ by
    have hX := isSubgaussianIncrementProcess_normalizedWeightedProcess n x hindep hmeas hsubg
    exact integrable_sup'_of_integrable ⟨t₀, ht₀F k⟩ fun t _ ↦
      ((hX.integrable_sub (toEmpiricalL2 x (g t)) 0).congr (ae_of_all _ fun ω ↦ by simp)).abs
  refine ⟨hS_meas, hS_nn, ?_⟩
  rw [hS_iSup, lintegral_iSup (fun k ↦ (hY_meas k).ennreal_ofReal)
    (fun k₁ k₂ hle ω ↦ ENNReal.ofReal_le_ofReal (hY_mono hle ω))]
  refine iSup_le fun k ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hY_int k) (ae_of_all _ (hY_nn k))]
  exact ENNReal.ofReal_le_ofReal
    (integral_sup'_abs_normalizedWeightedProcess_le_of_lipschitz x hindep hmeas hsubg
      (ht₀F k) hR ((hFK k).trans hKball) hg0 hL hD_env
      (fun t ht s hs ↦ hlip t (hFK k (Finset.mem_coe.mpr ht)) s (hFK k (Finset.mem_coe.mpr hs)))
      (fun t ht ↦ henv t (hFK k (Finset.mem_coe.mpr ht))))

/-- Integrability of the continuous-parameter supremum of `|normalizedWeightedProcess|` over a
compact Euclidean set $K \subseteq \overline{B}(t_0, R)$ under Lipschitz and envelope bounds. -/
theorem integrable_sSup_abs_normalizedWeightedProcess_of_compact_lipschitz :
    Integrable (fun ω ↦
      sSup ((fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|) '' K)) P := by
  obtain ⟨hS_meas, hS_nn, hlint⟩ := lintegral_sSup_abs_normalizedWeightedProcess_le x hindep
    hmeas hsubg hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv
  exact ⟨hS_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hS_nn)).mpr (hlint.trans_lt ENNReal.ofReal_lt_top)⟩

/-- Continuous-parameter uniform chaining bound for `normalizedWeightedProcess` over a compact
Euclidean subset $K \subseteq \overline{B}(t_0, R)$ with $t_0 \in K$ and $g_{t_0} = 0$. -/
theorem integral_sSup_abs_normalizedWeightedProcess_le_of_compact_lipschitz :
    let M_n : ℝ := √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
    ∫ ω, sSup ((fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω|) '' K) ∂P ≤
      24 * √((p : ℝ) + 1) * √(v : ℝ) * D_env * M_n *
        (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by
  intro M_n
  obtain ⟨_, hS_nn, hlint⟩ := lintegral_sSup_abs_normalizedWeightedProcess_le x hindep hmeas
    hsubg hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv
  have hS_int := integrable_sSup_abs_normalizedWeightedProcess_of_compact_lipschitz x hindep hmeas
    hsubg hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hS_nn) hS_int.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
end CompactWeightedChaining
end WeightedEmpiricalProcess

/-! ### 6. Concrete `[Nontrivial]` Separation and Active Witnesses -/

section SeparationWitnesses

/-- Concrete `[Nontrivial]` separation witness for `IsL2Bracket`, `IsL2BracketingCover`, and
`bracketingNumberL2` on $(\mathbb{R}, \lambda|_{[0, 1]})$. -/
theorem exists_nontrivial_isL2Bracket_separation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      IsL2Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) ∧
      ¬ IsL2Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      bracketingNumberL2 P (1 / 2) {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (1 / 2 : ℝ))} = 1 ∧
      bracketingNumberL2 P (1 / 2) (finiteIndicatorClass ℝ) = ⊤ := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hpos : IsL2Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) :=
    ⟨memLp_const 0, memLp_const (1 / 2), fun _ ↦ by norm_num, by
      simp only [sub_zero, l2Norm_const]; norm_num⟩
  have hneg : ¬ IsL2Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := fun h ↦ by
    have hle := h.2.2.2; simp only [sub_zero, l2Norm_const] at hle; norm_num at hle
  have hcov : IsL2BracketingCover P (1 / 2) {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (1 / 2 : ℝ))}
      {(fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 2 : ℝ))} :=
    ⟨fun p hp ↦ (Finset.mem_singleton.mp hp).symm ▸ hpos, fun f hf ↦
      ⟨(fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 2 : ℝ)), Finset.mem_singleton_self _, by
        rw [mem_functionBracket_iff]; rcases hf with rfl | rfl <;> intro a <;> norm_num⟩⟩
  have hbr1 : bracketingNumberL2 P (1 / 2)
      {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (1 / 2 : ℝ))} = 1 :=
    le_antisymm (by simpa using bracketingNumberL2_le_card hcov)
      (Order.one_le_iff_pos.mpr (bracketingNumberL2_pos_iff.mpr ⟨fun _ ↦ 0, by simp⟩))
  have hbr_top : bracketingNumberL2 P (1 / 2) (finiteIndicatorClass ℝ) = ⊤ :=
    top_unique ((bracketingNumber_finiteIndicatorClass_eq_top P
      (by norm_num : (1 / 2 : ℝ) < 1)).symm.le.trans
      (bracketingNumber_le_bracketingNumberL2 (1 / 2) (finiteIndicatorClass ℝ)))
  exact ⟨inferInstance, hP, hpos, hneg, hbr1, hbr_top⟩

/-- Active `[Nontrivial]` witness for `l2Norm_l2Normalize_sub_le` on
$(\mathbb{R}, \lambda|_{[0, 1]})$. -/
theorem exists_nontrivial_l2Normalize_active_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1)
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧ MemLp f 2 P ∧ MemLp g 2 P ∧
      0 < l2Norm P f ∧ 0 < l2Norm P g ∧
      0 < l2Norm P (fun a ↦ l2Normalize P f a - l2Normalize P g a) ∧
      l2Norm P (fun a ↦ l2Normalize P f a - l2Normalize P g a) ≤
        2 * l2Norm P (fun a ↦ f a - g a) / l2Norm P f := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1)
  have hf_lp : MemLp f 2 P := memLp_const 1
  have hg_lp : MemLp g 2 P := hf_lp.mono'
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f, g]
      by_cases ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem ha]; norm_num
      · rw [Set.indicator_of_notMem ha]; norm_num)
  have hnf : l2Norm P f = 1 := by simp [f]
  have hng : l2Norm P g = √(1 / 2) := by
    rw [l2Norm_def, show (fun a ↦ (g a) ^ 2) = g from funext fun a ↦ by
        by_cases ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)
        · rw [show g a = 1 from Set.indicator_of_mem ha _]; norm_num
        · rw [show g a = 0 from Set.indicator_of_notMem ha _]; norm_num,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num
  have hf_pos : 0 < l2Norm P f := by rw [hnf]; norm_num
  have hg_pos : 0 < l2Norm P g := by rw [hng]; positivity
  have hdiff_pos : 0 < l2Norm P (fun a ↦ l2Normalize P f a - l2Normalize P g a) := by
    rw [l2Norm_def, Real.sqrt_pos]
    have hnormf : l2Normalize P f = f := by
      rw [l2Normalize_of_l2Norm_ne_zero hf_pos.ne', hnf, inv_one, one_smul]
    have hnormg : l2Normalize P g = (√(1 / 2))⁻¹ • g := by
      rw [l2Normalize_of_l2Norm_ne_zero hg_pos.ne', hng]
    have hge : ∀ a, (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) a ≤
        (l2Normalize P f a - l2Normalize P g a) ^ 2 := fun a ↦ by
      by_cases ha : a ∈ Set.Ioc (1 / 2 : ℝ) 1
      · have hnot : a ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [ha.1, h.2]
        rw [Set.indicator_of_mem ha, hnormf, hnormg, Pi.smul_apply, smul_eq_mul]
        dsimp only [f, g]; rw [Set.indicator_of_notMem hnot]; norm_num
      · rw [Set.indicator_of_notMem ha]; exact sq_nonneg _
    have hInt : ∫ a, (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) a ∂P = 1 / 2 := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))),
        Real.volume_Ioc]
      norm_num
    have hInt_rhs : Integrable (fun a ↦ (l2Normalize P f a - l2Normalize P g a) ^ 2) P :=
      ((memLp_l2Normalize hf_lp).sub (memLp_l2Normalize hg_lp)).integrable_sq
    have hInt_lhs : Integrable ((Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const 1).indicator measurableSet_Ioc
    linarith [integral_mono hInt_lhs hInt_rhs hge, hInt]
  exact ⟨inferInstance, hP, hf_lp, hg_lp, hf_pos, hg_pos, hdiff_pos,
    l2Norm_l2Normalize_sub_le hf_lp hg_lp hf_pos hg_pos⟩

/-- Active witness for Gassiat's deterministic log-likelihood ratio inequality
`Real.sum_log_div_le_half_sq_div_sum_negPart_sq` on a two-point sample. -/
theorem exists_gassiat_log_ratio_active_witness :
    let s : Finset (Fin 2) := Finset.univ
    let f : Fin 2 → ℝ := fun _ ↦ 1
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 2
    let c : ℝ := 1
    (∀ i ∈ s, 0 < f i) ∧ (∀ i ∈ s, 0 < g i) ∧ 0 < c ∧
      0 < ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2 ∧
      0 < ∑ i ∈ s, (g i / f i - 1) / c ∧
      ∑ i ∈ s, Real.log (g i / f i) ≤
        (1 / 2) * (max (∑ i ∈ s, (g i / f i - 1) / c) 0) ^ 2 /
          ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2 := by
  intro s f g c
  have hf : ∀ i ∈ s, 0 < f i := fun _ _ ↦ zero_lt_one
  have hg : ∀ i ∈ s, 0 < g i := fun i _ ↦ by fin_cases i <;> norm_num [g]
  have hc : 0 < c := zero_lt_one
  have hden : 0 < ∑ i ∈ s, (max (-((g i / f i - 1) / c)) 0) ^ 2 := by
    simp [s, f, g, c, Fin.sum_univ_two]; norm_num
  have hnum : 0 < ∑ i ∈ s, (g i / f i - 1) / c := by simp [s, f, g, c, Fin.sum_univ_two]
  exact ⟨hf, hg, hc, hden, hnum,
    Real.sum_log_div_le_half_sq_div_sum_negPart_sq s f g hf hg hc hden⟩
end SeparationWitnesses

end ProbabilityTheory
