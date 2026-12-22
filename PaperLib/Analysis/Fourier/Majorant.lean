module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import PaperLib.Analysis.Fourier.Modulus
import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Hardy–Littlewood Upper Majorant Theory on the Additive Circle

Hardy–Littlewood upper majorant theory on `AddCircle T` (`[Fact (0 < T)]`) with
normalized Haar probability measure `haarAddCircle`, building on `AddCircle.IsFourierMajorant` and
`AddCircle.trigIdempotent` from `PaperLib.Analysis.HarmonicIdempotentConcentration`.

## Main declarations

- `AddCircle.HasUpperMajorantProperty`, `AddCircle.hasUpperMajorantProperty_iff`,
  `AddCircle.not_hasUpperMajorantProperty_of_nonpos`,
  `AddCircle.eLpNorm_le_iff_integral_norm_rpow_le`,
  `AddCircle.eLpNorm_lt_iff_integral_norm_rpow_lt`,
  `AddCircle.eLpNorm_le_iff_intervalIntegral_norm_rpow_le`,
  `AddCircle.eLpNorm_lt_iff_intervalIntegral_norm_rpow_lt`.
- `AddCircle.trigExpSum`, `AddCircle.fourierCoeff_trigExpSum`,
  `AddCircle.trigExpSum_one_eq_trigIdempotent`, `AddCircle.isFourierMajorant_trigExpSum_iff`,
  `AddCircle.eLpNorm_fourier_mul`,
  `AddCircle.eLpNorm_comp_neg`, `AddCircle.integral_comp_zsmul`, `AddCircle.eLpNorm_comp_zsmul`.
- `AddCircle.IsFourierMajorant.integral_norm_pow_two_mul_le`,
  `AddCircle.hasUpperMajorantProperty_two_mul`.
- `AddCircle.integral_norm_rpow_trigExpSum_le_of_card_le_two`,
  `AddCircle.eLpNorm_trigExpSum_le_of_card_le_two`.
- `AddCircle.hlCubicMajorant`, `AddCircle.hlCubicSignedMid`, `AddCircle.hlCubicSignedTop`,
  `AddCircle.eLpNorm_hlCubicMajorant_lt_hlCubicSignedTop`,
  `AddCircle.eLpNorm_hlCubicMajorant_lt_hlCubicSignedMid`,
  `AddCircle.not_hasUpperMajorantProperty_three`.
- `AddCircle.msMajorant`, `AddCircle.msSignedPM`, `AddCircle.msSignedMP`, `AddCircle.msSignedMM`,
  `AddCircle.eLpNorm_msMajorant_eq_msSignedPM_of_even`,
  `AddCircle.eLpNorm_msMajorant_lt_msSignedMM`,
  `AddCircle.eLpNorm_msMajorant_lt_msSignedPM_of_odd`,
  `AddCircle.eLpNorm_msMajorant_lt_msSignedMP_of_even`,
  `AddCircle.not_hasUpperMajorantProperty_of_gt_two`.
- `AddCircle.HasThreeTermIdempotentCounterexample`, `AddCircle.MockenhauptThreeTermConjecture`,
  `AddCircle.not_hasUpperMajorantProperty_of_mockenhauptThreeTermConjecture`,
  `AddCircle.hasThreeTermIdempotentCounterexample_three`,
  `AddCircle.not_hasThreeTermIdempotentCounterexample_two_mul`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace AddCircle

/-! ### Part 1: The Upper Majorant Property and $L^p$ Integral Bridges -/

/-- **Hardy–Littlewood Upper Majorant Property** on `AddCircle T`: $0 < p$ and every continuous
$f, g : \mathrm{AddCircle}\,T \to \mathbb{C}$ with `IsFourierMajorant f g` satisfy
$\|f\|_{L^p} \le \|g\|_{L^p}$. -/
def HasUpperMajorantProperty (T : ℝ) [Fact (0 < T)] (p : ℝ) : Prop :=
  0 < p ∧ ∀ f g : AddCircle T → ℂ, Continuous f → Continuous g → IsFourierMajorant f g →
    eLpNorm f (ENNReal.ofReal p) haarAddCircle ≤ eLpNorm g (ENNReal.ofReal p) haarAddCircle

/-- Definitional characterization of `AddCircle.HasUpperMajorantProperty`. -/
@[simp, grind =] theorem hasUpperMajorantProperty_iff (T : ℝ) [Fact (0 < T)] (p : ℝ) :
    HasUpperMajorantProperty T p ↔
      0 < p ∧ ∀ f g : AddCircle T → ℂ, Continuous f → Continuous g → IsFourierMajorant f g →
        eLpNorm f (ENNReal.ofReal p) haarAddCircle ≤ eLpNorm g (ENNReal.ofReal p) haarAddCircle :=
  Iff.rfl

private lemma norm_e {T : ℝ} (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma cont_rpow {T : ℝ} {p : ℝ} (hp : 0 ≤ p) (a b : ℂ) (m : ℤ) :
    Continuous (fun x : AddCircle T ↦ ‖a + b * fourier m x‖ ^ p) :=
  ((continuous_const.add (continuous_const.mul (fourier m).continuous)).norm).rpow_const
    fun _ ↦ Or.inr hp

section UpperMajorantProperty
variable {T : ℝ} [Fact (0 < T)]

private lemma memLp_c {f : AddCircle T → ℂ} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp f q haarAddCircle :=
  (hf.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    haarAddCircle).mono_exponent le_top

private lemma int_c {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma eLpNorm_eq_rpow {f : AddCircle T → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) haarAddCircle =
      ENNReal.ofReal ((∫ x : AddCircle T, ‖f x‖ ^ p ∂haarAddCircle) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]

private lemma int_rpow_unit (f : UnitAddCircle → ℂ) (p : ℝ) :
    (∫ x : UnitAddCircle, ‖f x‖ ^ p ∂haarAddCircle) =
      ∫ x in (0 : ℝ)..1, ‖f (x : UnitAddCircle)‖ ^ p := by
  rw [integral_haarAddCircle, inv_one, one_smul]
  simpa only [zero_add] using integral_norm_rpow_unitAddCircle_eq_intervalIntegral f p 0

/-- Comparing `eLpNorm` at `ENNReal.ofReal p` ($p > 0$) is equivalent to
$\int \|f\|^p \le \int \|g\|^p$. -/
theorem eLpNorm_le_iff_integral_norm_rpow_le {f g : AddCircle T → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal p) haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) haarAddCircle ≤ eLpNorm g (ENNReal.ofReal p) haarAddCircle ↔
      (∫ x : AddCircle T, ‖f x‖ ^ p ∂haarAddCircle) ≤
        ∫ x : AddCircle T, ‖g x‖ ^ p ∂haarAddCircle := by
  have hfn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂haarAddCircle := integral_nonneg fun _ ↦ by positivity
  have hgn : 0 ≤ ∫ x, ‖g x‖ ^ p ∂haarAddCircle := integral_nonneg fun _ ↦ by positivity
  rw [eLpNorm_eq_rpow hp hf, eLpNorm_eq_rpow hp hg,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hgn _),
    Real.rpow_le_rpow_iff hfn hgn (one_div_pos.mpr hp)]

/-- Strict inequality of `eLpNorm` at `ENNReal.ofReal p` ($p > 0$) is equivalent to
$\int \|f\|^p < \int \|g\|^p$. -/
theorem eLpNorm_lt_iff_integral_norm_rpow_lt {f g : AddCircle T → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal p) haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) haarAddCircle < eLpNorm g (ENNReal.ofReal p) haarAddCircle ↔
      (∫ x : AddCircle T, ‖f x‖ ^ p ∂haarAddCircle) <
        ∫ x : AddCircle T, ‖g x‖ ^ p ∂haarAddCircle := by
  have hfn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂haarAddCircle := integral_nonneg fun _ ↦ by positivity
  have hgn : 0 ≤ ∫ x, ‖g x‖ ^ p ∂haarAddCircle := integral_nonneg fun _ ↦ by positivity
  rw [eLpNorm_eq_rpow hp hf, eLpNorm_eq_rpow hp hg,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hfn _),
    Real.rpow_lt_rpow_iff hfn hgn (one_div_pos.mpr hp)]

/-- On `UnitAddCircle` ($p > 0$), `eLpNorm f ≤ eLpNorm g` iff
$\int_0^1 \|f\|^p \le \int_0^1 \|g\|^p$. -/
theorem eLpNorm_le_iff_intervalIntegral_norm_rpow_le {f g : UnitAddCircle → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal p) haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) haarAddCircle ≤ eLpNorm g (ENNReal.ofReal p) haarAddCircle ↔
      (∫ x in (0 : ℝ)..1, ‖f (x : UnitAddCircle)‖ ^ p) ≤
        ∫ x in (0 : ℝ)..1, ‖g (x : UnitAddCircle)‖ ^ p := by
  rw [eLpNorm_le_iff_integral_norm_rpow_le hp hf hg, int_rpow_unit, int_rpow_unit]

/-- On `UnitAddCircle` ($p > 0$), `eLpNorm f < eLpNorm g` iff
$\int_0^1 \|f\|^p < \int_0^1 \|g\|^p$. -/
theorem eLpNorm_lt_iff_intervalIntegral_norm_rpow_lt {f g : UnitAddCircle → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) haarAddCircle)
    (hg : MemLp g (ENNReal.ofReal p) haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) haarAddCircle < eLpNorm g (ENNReal.ofReal p) haarAddCircle ↔
      (∫ x in (0 : ℝ)..1, ‖f (x : UnitAddCircle)‖ ^ p) <
        ∫ x in (0 : ℝ)..1, ‖g (x : UnitAddCircle)‖ ^ p := by
  rw [eLpNorm_lt_iff_integral_norm_rpow_lt hp hf hg, int_rpow_unit, int_rpow_unit]

/-- Non-positive exponents $p \le 0$ never satisfy `AddCircle.HasUpperMajorantProperty`. -/
theorem not_hasUpperMajorantProperty_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ¬ HasUpperMajorantProperty T p := fun h ↦ not_lt_of_ge hp h.1

end UpperMajorantProperty

/-! ### Part 2: Finite Exponential Sums and Haar $L^p$ Symmetries -/

section TrigExpSum
variable {T : ℝ}

/-- A finite exponential sum $\sum_{n \in S} c(n)\,e_n(x)$ on `AddCircle T`. -/
noncomputable def trigExpSum (S : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ S, c n * fourier n x

lemma trigExpSum_def (S : Finset ℤ) (c : ℤ → ℂ) :
    trigExpSum (T := T) S c = fun x ↦ ∑ n ∈ S, c n * fourier n x := rfl

@[simp, grind =] lemma trigExpSum_apply (S : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    trigExpSum S c x = ∑ n ∈ S, c n * fourier n x := rfl

/-- `AddCircle.trigExpSum` over the empty frequency set vanishes identically. -/
@[simp] theorem trigExpSum_empty (c : ℤ → ℂ) (x : AddCircle T) :
    trigExpSum (T := T) ∅ c x = 0 := by simp

/-- `AddCircle.trigExpSum` over a singleton $\{n\}$ equals $c(n)\,e_n(x)$. -/
theorem trigExpSum_singleton (n : ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    trigExpSum (T := T) {n} c x = c n * fourier n x := by simp

/-- `AddCircle.trigExpSum` with constant coefficient $1$ equals `AddCircle.trigIdempotent`. -/
theorem trigExpSum_one_eq_trigIdempotent (S : Finset ℤ) :
    trigExpSum (T := T) S (fun _ ↦ 1) = trigIdempotent S := by
  ext x; simp [trigExpSum_apply, trigIdempotent_apply]

/-- Continuity of `AddCircle.trigExpSum` on `AddCircle T`. -/
@[fun_prop] theorem continuous_trigExpSum (S : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (trigExpSum (T := T) S c) := by rw [trigExpSum_def]; fun_prop

private lemma fourier_apply_add (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
    TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]

private lemma fourier_one_pow (n : ℕ) (x : AddCircle T) :
    (fourier 1 x) ^ n = fourier (n : ℤ) x := by
  induction n with | zero => simp | succ m ih => rw [pow_succ, ih, ← fourier_add]; norm_cast

private lemma fourier_zsmul (m n : ℤ) (x : AddCircle T) :
    fourier m (n • x) = fourier (m * n) x := by rw [fourier_apply, fourier_apply, mul_smul]

end TrigExpSum

section TrigExpSumHaar
variable {T : ℝ} [Fact (0 < T)]

/-- Haar integrability of `AddCircle.trigExpSum` on `AddCircle T`. -/
theorem integrable_trigExpSum (S : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (trigExpSum (T := T) S c) haarAddCircle := int_c (continuous_trigExpSum S c)

/-- $L^p$ membership of `AddCircle.trigExpSum` on `AddCircle T` for all $q \in [0, \infty]$. -/
theorem memLp_trigExpSum (S : Finset ℤ) (c : ℤ → ℂ) (q : ℝ≥0∞) :
    MemLp (trigExpSum (T := T) S c) q haarAddCircle := memLp_c (continuous_trigExpSum S c) q

/-- Explicit Fourier coefficients of `AddCircle.trigExpSum`: $c(n)$ for $n \in S$ and $0$ else. -/
@[simp, grind =] theorem fourierCoeff_trigExpSum (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (trigExpSum (T := T) S c) n = if n ∈ S then c n else 0 := by
  have hf : ∀ m ∈ S, Integrable (fun x : AddCircle T ↦ c m * fourier m x) haarAddCircle :=
    fun m _ ↦ int_c (continuous_const.mul (fourier m).continuous)
  rw [show trigExpSum (T := T) S c = ∑ m ∈ S, fun x : AddCircle T ↦ c m * fourier m x by
      ext x; simp [trigExpSum_apply],
    fourierCoeff_sum S (fun m x ↦ c m * fourier m x) hf, Finset.sum_apply,
    Finset.sum_congr (g := fun m ↦ if n = m then c m else 0) rfl fun m _ ↦ by
      rw [fourierCoeff_const_mul (fun x : AddCircle T ↦ fourier m x) (c m) n,
        fourierCoeff_fourier, Pi.single_apply]; split_ifs <;> simp]
  simp

/-- Modewise characterization of `AddCircle.IsFourierMajorant` on the same support $S$. -/
theorem isFourierMajorant_trigExpSum_iff (S : Finset ℤ) (c d : ℤ → ℂ) :
    IsFourierMajorant (trigExpSum (T := T) S c) (trigExpSum (T := T) S d) ↔
      ∀ n ∈ S, (d n).im = 0 ∧ ‖c n‖ ≤ (d n).re := by
  rw [isFourierMajorant_iff]
  refine ⟨fun ⟨_, _, h⟩ n hn ↦ by simpa [fourierCoeff_trigExpSum, hn] using h n,
    fun h ↦ ⟨integrable_trigExpSum S c, integrable_trigExpSum S d, fun n ↦ by
      rw [fourierCoeff_trigExpSum, fourierCoeff_trigExpSum]; split_ifs with hn
      · exact h n hn
      · simp⟩⟩

/-- Frequency modulation $x \mapsto e_m(x)\,f(x)$ preserves `eLpNorm` on `AddCircle T`. -/
theorem eLpNorm_fourier_mul {f : AddCircle T → ℂ} (hf : AEStronglyMeasurable f haarAddCircle)
    (m : ℤ) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ fourier m x * f x) q haarAddCircle = eLpNorm f q haarAddCircle :=
  eLpNorm_congr_norm_ae (((fourier m).continuous.aestronglyMeasurable).mul hf) hf
    (Eventually.of_forall fun _ ↦ by rw [norm_mul, norm_e, one_mul])

/-- Circle reflection $x \mapsto -x$ preserves `eLpNorm` on `AddCircle T`. -/
theorem eLpNorm_comp_neg {f : AddCircle T → ℂ} (hf : AEStronglyMeasurable f haarAddCircle)
    (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ f (-x)) q haarAddCircle = eLpNorm f q haarAddCircle :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_neg haarAddCircle)

/-- Nonzero integer dilation $x \mapsto m \cdot x$ preserves Haar integrals on `AddCircle T`. -/
theorem integral_comp_zsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle T → E} (hf : AEStronglyMeasurable f haarAddCircle) {m : ℤ} (hm : m ≠ 0) :
    (∫ x : AddCircle T, f (m • x) ∂haarAddCircle) = ∫ x : AddCircle T, f x ∂haarAddCircle := by
  have hmp := Measure.measurePreserving_zsmul (μ := haarAddCircle (T := T)) hm
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at h; exact h.symm

/-- Nonzero integer dilation $x \mapsto m \cdot x$ preserves `eLpNorm` on `AddCircle T`. -/
theorem eLpNorm_comp_zsmul {f : AddCircle T → ℂ} (hf : AEStronglyMeasurable f haarAddCircle)
    {m : ℤ} (hm : m ≠ 0) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ f (m • x)) q haarAddCircle = eLpNorm f q haarAddCircle :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_zsmul haarAddCircle hm)

end TrigExpSumHaar

/-! ### Part 3: Hardy–Littlewood Even-Integer Majorization Theorem -/

section EvenIntegerMajorization
variable {T : ℝ} [Fact (0 < T)]

private lemma int_norm_sq_eq_tsum {f : AddCircle T → ℂ} (hf : MemLp f 2 haarAddCircle) :
    (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) = ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := by
  have h1 : (∫ x : AddCircle T, ‖(hf.toLp f) x‖ ^ 2 ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [← h1, ← tsum_sq_fourierCoeff (hf.toLp f)]
  congr 1; ext n; rw [fourierCoeff_congr_ae hf.coeFn_toLp]

private lemma summable_sq_fc {f : AddCircle T → ℂ} (hf : MemLp f 2 haarAddCircle) :
    Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ 2 :=
  ((hasSum_sq_fourierCoeff (hf.toLp f)).congr_fun fun n ↦ by
    rw [fourierCoeff_congr_ae hf.coeFn_toLp]).summable

/-- **Hardy–Littlewood Even-Integer Majorization (Integral Form)**: for $k \ge 1$ and continuous
$f, g$ with `IsFourierMajorant f g`, $\int \|f\|^{2k} \le \int \|g\|^{2k}$. -/
theorem IsFourierMajorant.integral_norm_pow_two_mul_le {f g : AddCircle T → ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hf : Continuous f) (hg : Continuous g) (h : IsFourierMajorant f g) :
    (∫ x : AddCircle T, ‖f x‖ ^ (2 * k) ∂haarAddCircle) ≤
      ∫ x : AddCircle T, ‖g x‖ ^ (2 * k) ∂haarAddCircle := by
  have hpow := h.pow_of_continuous hk hf hg
  have hfk2 := memLp_c (hf.pow k) 2; have hgk2 := memLp_c (hg.pow k) 2
  have hrew : ∀ u : AddCircle T → ℂ, (∫ x, ‖u x‖ ^ (2 * k) ∂haarAddCircle) =
      ∫ x, ‖(u ^ k) x‖ ^ 2 ∂haarAddCircle := fun u ↦ integral_congr_ae (Eventually.of_forall
    fun _ ↦ by dsimp only; rw [Pi.pow_apply, norm_pow, ← pow_mul, mul_comm])
  rw [hrew f, hrew g, int_norm_sq_eq_tsum hfk2, int_norm_sq_eq_tsum hgk2]
  exact (summable_sq_fc hfk2).tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((hpow.norm_fourierCoeff_le_re n).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2)
    (summable_sq_fc hgk2)

/-- **Hardy–Littlewood Even-Integer Majorization Theorem**: every positive even integer $p = 2k$
($k \ge 1$) satisfies `AddCircle.HasUpperMajorantProperty` on `AddCircle T`. -/
theorem hasUpperMajorantProperty_two_mul {k : ℕ} (hk : 1 ≤ k) :
    HasUpperMajorantProperty T (2 * (k : ℝ)) := by
  have hp : 0 < 2 * (k : ℝ) := by positivity
  refine ⟨hp, fun f g hf hg hmaj ↦ ?_⟩
  rw [eLpNorm_le_iff_integral_norm_rpow_le hp (memLp_c hf _) (memLp_c hg _)]
  have hcast : ∀ u : AddCircle T → ℂ, (∫ x, ‖u x‖ ^ (2 * (k : ℝ)) ∂haarAddCircle) =
      ∫ x, ‖u x‖ ^ (2 * k) ∂haarAddCircle := fun u ↦ integral_congr_ae (Eventually.of_forall
    fun _ ↦ by dsimp only; rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast])
  rw [hcast f, hcast g]; exact hmaj.integral_norm_pow_two_mul_le hk hf hg

end EvenIntegerMajorization

/-! ### Part 4: Unconditional Two-Term Majorization for All $p > 0$ -/

section TwoTermMajorization
variable {T : ℝ} [Fact (0 < T)]

private lemma exists_e1_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ a : AddCircle T, fourier 1 a = z := by
  obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle (Fact.out : 0 < T).ne').surjective
    ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  rw [AddCircle.homeomorphCircle_apply] at ha
  exact ⟨a, by rw [fourier_one]; exact congrArg (fun w : Circle ↦ (w : ℂ)) ha⟩

private lemma summable_choose_pow (p : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |Ring.choose (p / 2) n * r ^ n| := by
  let a : ℂ := ((p / 2 : ℝ) : ℂ)
  have hrad : ENNReal.ofReal r < (binomialSeries ℂ a).radius :=
    lt_of_lt_of_le (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1)
      binomialSeries_radius_ge_one
  have hsm := (binomialSeries ℂ a).summable_norm_mul_pow hrad
  simp only [Real.coe_toNNReal r hr0] at hsm
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsm
  have h1 := (binomialSeries ℂ a n).le_opNorm (fun _ ↦ (r : ℂ))
  rw [binomialSeries_apply, show (List.ofFn (fun _ : Fin n ↦ (r : ℂ))).prod = (r : ℂ) ^ n by
      simp [List.prod_replicate], smul_eq_mul,
    show Ring.choose a n = ((Ring.choose (p / 2) n : ℝ) : ℂ) by
      simpa [a] using (Complex.ofReal_choose (p / 2) n).symm,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using h1

private lemma int_rpow_one_add_r (p : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ x : AddCircle T, ‖(1 : ℂ) + (r : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) =
      ∑' n : ℕ, (Ring.choose (p / 2) n * r ^ n) ^ 2 := by
  let a : ℂ := ((p / 2 : ℝ) : ℂ); let c : ℕ → ℂ := fun n ↦ (Ring.choose (p / 2) n * r ^ n : ℝ)
  let F : AddCircle T → ℂ := fun x ↦ (1 + (r : ℂ) * fourier 1 x) ^ a
  have hrf : ∀ x : AddCircle T, ‖(r : ℂ) * fourier 1 x‖ = r := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_e, mul_one]
  have hhs : ∀ x : AddCircle T, HasSum (fun n : ℕ ↦ c n * fourier (n : ℤ) x) (F x) := fun x ↦ by
    have hps := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hrf x]
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1)
    simp only [zero_add] at hps; refine hps.congr_fun fun n ↦ ?_
    rw [binomialSeries_apply, show (List.ofFn (fun _ : Fin n ↦ (r : ℂ) * fourier 1 x)).prod =
        ((r : ℂ) * fourier 1 x) ^ n by simp [List.prod_replicate], mul_pow, fourier_one_pow,
      smul_eq_mul, show Ring.choose a n = ((Ring.choose (p / 2) n : ℝ) : ℂ) by
        simpa [a] using (Complex.ofReal_choose (p / 2) n).symm]; simp [c, mul_assoc]
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_const.add (continuousAt_const.mul (fourier 1).continuous.continuousAt)).cpow
      continuousAt_const (Or.inl (by
        dsimp only [Pi.add_apply, Pi.mul_apply]; rw [Complex.add_re, Complex.one_re]
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (hrf x))).1]))
  let cZ : ℤ → ℂ := fun m ↦ match m with | Int.ofNat n => c n | Int.negSucc _ => 0
  have hcZ0 : ∀ m : ℤ, m ∉ Set.range (fun n : ℕ ↦ (n : ℤ)) → cZ m = 0 := by
    rintro (n | n) hn; exacts [absurd ⟨n, rfl⟩ hn, rfl]
  have hfc : fourierCoeff F = cZ := fourierCoeff_eq_of_hasSum_of_summable_norm
    (fun x ↦ (Nat.cast_injective.hasSum_iff (f := fun m : ℤ ↦ fourier m x • cZ m) fun m hm ↦ by
      rw [hcZ0 m hm, smul_zero]).mp ((hhs x).congr_fun fun n ↦ by
        dsimp only [Function.comp_apply, cZ]; rw [smul_eq_mul, mul_comm]))
    ((Nat.cast_injective.summable_iff (f := fun m : ℤ ↦ ‖cZ m‖) fun m hm ↦ by
      rw [hcZ0 m hm, norm_zero]).mp (by
        simpa only [Function.comp_def, Int.ofNat_eq_natCast, cZ, c, Complex.norm_real,
          Real.norm_eq_abs] using summable_choose_pow p hr0 hr1))
  have hnsq : ∀ x : AddCircle T, ‖F x‖ ^ 2 = ‖(1 : ℂ) + (r : ℂ) * fourier 1 x‖ ^ p := fun x ↦ by
    rw [show ‖F x‖ = ‖(1 : ℂ) + (r : ℂ) * fourier 1 x‖ ^ (p / 2) from Complex.norm_cpow_real _ _,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ (hnsq x).symm),
    int_norm_sq_eq_tsum (memLp_c hFc 2),
    ← Nat.cast_injective.tsum_eq (f := fun m : ℤ ↦ ‖fourierCoeff F m‖ ^ 2) fun m hm ↦ by
      simp only [Function.mem_support, ne_eq] at hm; by_contra hnr
      exact hm (by rw [congr_fun hfc m, hcZ0 m hnr, norm_zero, zero_pow two_ne_zero])]
  congr 1; ext n; rw [congr_fun hfc (n : ℤ)]
  dsimp only [cZ, c]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma int_rpow_one_add_mono {p : ℝ} (hp : 0 < p) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    (∫ x : AddCircle T, ‖(1 : ℂ) + (r₁ : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
      ∫ x : AddCircle T, ‖(1 : ℂ) + (r₂ : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := by
  have hsq : ∀ {s : ℝ}, 0 ≤ s → s < 1 →
      Summable fun n : ℕ ↦ (Ring.choose (p / 2) n * s ^ n) ^ 2 := fun {s} hs0 hs1 ↦ by
    have hsm := summable_choose_pow p hs0 hs1
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hsm.mul_left (∑' k : ℕ, |Ring.choose (p / 2) k * s ^ k|))
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hsm.le_tsum n fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  have hlt : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ < 1 →
      (∫ x : AddCircle T, ‖(1 : ℂ) + (s₁ : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
        ∫ x : AddCircle T, ‖(1 : ℂ) + (s₂ : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
    fun hs₁ hs₁₂ hs₂ ↦ by
    rw [int_rpow_one_add_r p hs₁ (hs₁₂.trans_lt hs₂), int_rpow_one_add_r p (hs₁.trans hs₁₂) hs₂]
    exact (hsq hs₁ (hs₁₂.trans_lt hs₂)).tsum_le_tsum (fun n ↦ by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hs₁ n) (pow_le_pow_left₀ hs₁ hs₁₂ n) 2) (sq_nonneg _))
      (hsq (hs₁.trans hs₁₂) hs₂)
  rcases lt_or_eq_of_le hr₂ with hr₂_lt | rfl; · exact hlt hr₁ hr₁₂ hr₂_lt
  rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁_lt; · exact le_rfl
  let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have htend : Tendsto seq atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; congr 1; ring
    simpa [seq] using tendsto_const_nhds.sub hdiv
  have hlim : Tendsto (fun k : ℕ ↦
        ∫ x : AddCircle T, ‖(1 : ℂ) + (seq k : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) atTop
      (𝓝 (∫ x : AddCircle T, ‖(1 : ℂ) + (1 : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ p)
      (fun k ↦ (cont_rpow hp.le 1 (seq k) 1).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · have h0 : 0 ≤ seq k := sub_nonneg.mpr
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      have h1 : seq k ≤ 1 := sub_le_self _ (by positivity)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans ?_) hp.le
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_e, mul_one]; linarith
    · have hconv : Tendsto (fun k : ℕ ↦ (1 : ℂ) + (seq k : ℂ) * fourier 1 x) atTop
          (𝓝 ((1 : ℂ) + (1 : ℂ) * fourier 1 x)) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp htend).mul tendsto_const_nhds)
      exact hconv.norm.rpow_const (Or.inr hp.le)
  simpa only [Complex.ofReal_one] using ge_of_tendsto hlim
    (htend.eventually (lt_mem_nhds hr₁_lt) |>.mono fun k hk ↦
      hlt hr₁ hk.le (sub_lt_self _ (by positivity)))

private lemma int_rpow_two_symm {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    (∫ x : AddCircle T, ‖(a : ℂ) + (b : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖(b : ℂ) + (a : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := by
  rw [← integral_comp_zsmul (cont_rpow hp.le b a 1).aestronglyMeasurable (m := -1) (by omega)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [fourier_zsmul, one_mul,
      show (a : ℂ) + (b : ℂ) * fourier 1 x = fourier 1 x * ((b : ℂ) + (a : ℂ) * fourier (-1) x) by
        rw [mul_add, mul_left_comm, ← fourier_add, add_neg_cancel, fourier_zero, mul_one]; ring,
      norm_mul, norm_e, one_mul])

private lemma int_rpow_two_mono {p : ℝ} (hp : 0 < p) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haA : a ≤ A) (hbB : b ≤ B) :
    (∫ x : AddCircle T, ‖(a : ℂ) + (b : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
      ∫ x : AddCircle T, ‖(A : ℂ) + (B : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := by
  have hstep : ∀ {u v w : ℝ}, 0 ≤ u → 0 ≤ v → v ≤ w →
      (∫ x : AddCircle T, ‖(u : ℂ) + (v : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
        ∫ x : AddCircle T, ‖(u : ℂ) + (w : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := by
    intro u v w hu hv hvw
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have h0 : ∀ t : ℝ, 0 ≤ t →
          (∫ x : AddCircle T, ‖(0 : ℂ) + (t : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) = t ^ p :=
        fun t ht ↦ by
        rw [show (fun x : AddCircle T ↦ ‖(0 : ℂ) + (t : ℂ) * fourier 1 x‖ ^ p) = fun _ ↦ t ^ p by
            ext x; rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, norm_e,
              mul_one], integral_const, probReal_univ, one_smul]
      simp only [Complex.ofReal_zero]
      rw [h0 v hv, h0 w (hv.trans hvw)]; exact Real.rpow_le_rpow hv hvw hp.le
    · have hbelow : ∀ {v' w' : ℝ}, 0 ≤ v' → v' ≤ w' → w' ≤ u →
          (∫ x : AddCircle T, ‖(u : ℂ) + (v' : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
            ∫ x : AddCircle T, ‖(u : ℂ) + (w' : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
        fun {v' w'} hv' hvw' hwu' ↦ by
        have hsc : ∀ d : ℝ,
            (∫ x : AddCircle T, ‖(u : ℂ) + (d : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) =
              u ^ p * ∫ x : AddCircle T, ‖(1 : ℂ) + ((d / u : ℝ) : ℂ) * fourier 1 x‖ ^ p
                ∂haarAddCircle := fun d ↦ by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [show (u : ℂ) + (d : ℂ) * fourier 1 x =
                (u : ℂ) * ((1 : ℂ) + ((d / u : ℝ) : ℂ) * fourier 1 x) by
              rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul,
                mul_div_cancel₀ _ hu_pos.ne'],
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
              Real.mul_rpow hu_pos.le (norm_nonneg _)])
        rw [hsc v', hsc w']; exact mul_le_mul_of_nonneg_left
          (int_rpow_one_add_mono hp (div_nonneg hv' hu_pos.le)
            (div_le_div_of_nonneg_right hvw' hu_pos.le) ((div_le_one hu_pos).mpr hwu'))
          (Real.rpow_nonneg hu_pos.le p)
      have habove : ∀ {v' w' : ℝ}, u ≤ v' → v' ≤ w' →
          (∫ x : AddCircle T, ‖(u : ℂ) + (v' : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle) ≤
            ∫ x : AddCircle T, ‖(u : ℂ) + (w' : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
        fun {v' w'} huv' hvw' ↦ by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
          (int_c (cont_rpow hp.le u w' 1))
          (Eventually.of_forall fun x ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        have hcos : -1 ≤ (fourier 1 x).re :=
          (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (norm_e 1 x))).1
        have hsq : (fourier 1 x).re ^ 2 + (fourier 1 x).im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (fourier 1 x)
          rw [Complex.normSq_apply, norm_e, one_pow] at this; linarith
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
        linear_combination mul_nonneg (sub_nonneg.mpr hvw')
          (show 0 ≤ w' + v' + 2 * u * (fourier 1 x).re by nlinarith) + (w' ^ 2 - v' ^ 2) * hsq.symm
      rcases le_total w u with hwu | huw; · exact hbelow hv hvw hwu
      rcases le_total v u with hvu | huv
      · exact (hbelow hv hvu le_rfl).trans (habove le_rfl huw)
      · exact habove huv hvw
  calc (∫ x : AddCircle T, ‖(a : ℂ) + (b : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle)
    _ ≤ ∫ x : AddCircle T, ‖(a : ℂ) + (B : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := hstep ha hb hbB
    _ = ∫ x : AddCircle T, ‖(B : ℂ) + (a : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
      int_rpow_two_symm hp a B
    _ ≤ ∫ x : AddCircle T, ‖(B : ℂ) + (A : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
      hstep (hb.trans hbB) ha haA
    _ = ∫ x : AddCircle T, ‖(A : ℂ) + (B : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle :=
      int_rpow_two_symm hp B A

private lemma int_rpow_pair_eq {p : ℝ} (hp : 0 < p) (c₁ c₂ : ℂ) {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) :
    (∫ x : AddCircle T, ‖c₁ * fourier m₁ x + c₂ * fourier m₂ x‖ ^ p ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖(‖c₁‖ : ℂ) + (‖c₂‖ : ℂ) * fourier 1 x‖ ^ p ∂haarAddCircle := by
  have h1 : (∫ x : AddCircle T, ‖c₁ * fourier m₁ x + c₂ * fourier m₂ x‖ ^ p ∂haarAddCircle) =
      ∫ x : AddCircle T, ‖c₁ + c₂ * fourier 1 x‖ ^ p ∂haarAddCircle := by
    rw [← integral_comp_zsmul (cont_rpow hp.le c₁ c₂ 1).aestronglyMeasurable
      (sub_ne_zero.mpr hne.symm)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [fourier_zsmul, one_mul,
        show c₁ * fourier m₁ x + c₂ * fourier m₂ x =
            fourier m₁ x * (c₁ + c₂ * fourier (m₂ - m₁) x) by
          rw [mul_add, mul_comm (fourier m₁ x) c₁, mul_left_comm, ← fourier_add, add_sub_cancel],
        norm_mul, norm_e, one_mul])
  rw [h1]; by_cases hc₁ : c₁ = 0
  · subst hc₁; simp only [zero_add, norm_zero, Complex.ofReal_zero]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c₂)])
  · by_cases hc₂ : c₂ = 0
    · subst hc₂; simp only [zero_mul, add_zero, norm_zero, Complex.ofReal_zero]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c₁)])
    · have h1n : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc₁)
      have h2n : (‖c₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc₂)
      have hu1 : ‖c₁ / (‖c₁‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hc₁)]
      obtain ⟨a, ha⟩ := exists_e1_eq (T := T) (by
        rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hc₂), div_self (norm_ne_zero_iff.mpr hc₁), mul_one] :
        ‖(c₂ / (‖c₂‖ : ℂ)) * ((‖c₁‖ : ℂ) / c₁)‖ = 1)
      rw [← integral_add_right_eq_self (μ := haarAddCircle)
        (fun x : AddCircle T ↦ ‖(‖c₁‖ : ℂ) + (‖c₂‖ : ℂ) * fourier 1 x‖ ^ p) a]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [show c₁ + c₂ * fourier 1 x =
              (c₁ / (‖c₁‖ : ℂ)) * ((‖c₁‖ : ℂ) + (‖c₂‖ : ℂ) * fourier 1 (x + a)) by
            rw [fourier_apply_add, ha]; field_simp [hc₁, h1n, h2n], norm_mul, hu1, one_mul])

/-- **Unconditional Two-Term Majorization (Integral Form)**: for every $p > 0$ and $|S| \le 2$,
`IsFourierMajorant (trigExpSum S c) (trigExpSum S d)` implies
$\int \|P_c\|^p \le \int \|P_d\|^p$. -/
theorem integral_norm_rpow_trigExpSum_le_of_card_le_two {p : ℝ} (hp : 0 < p) {S : Finset ℤ}
    (hcard : S.card ≤ 2) {c d : ℤ → ℂ}
    (hmaj : IsFourierMajorant (trigExpSum (T := T) S c) (trigExpSum (T := T) S d)) :
    (∫ x : AddCircle T, ‖trigExpSum S c x‖ ^ p ∂haarAddCircle) ≤
      ∫ x : AddCircle T, ‖trigExpSum S d x‖ ^ p ∂haarAddCircle := by
  have hcoeff := (isFourierMajorant_trigExpSum_iff S c d).mp hmaj
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]; simp
  · rcases Finset.card_eq_one.mp h1 with ⟨m, rfl⟩
    have hev : ∀ u : ℤ → ℂ, (∫ x : AddCircle T, ‖trigExpSum {m} u x‖ ^ p ∂haarAddCircle) =
        ‖u m‖ ^ p := fun u ↦ by
      rw [show (fun x : AddCircle T ↦ ‖trigExpSum {m} u x‖ ^ p) = fun _ ↦ ‖u m‖ ^ p by
        ext x; rw [trigExpSum_singleton, norm_mul, norm_e, mul_one],
        integral_const, probReal_univ, one_smul]
    rw [hev c, hev d]
    exact Real.rpow_le_rpow (norm_nonneg _) ((hcoeff m (by simp)).2.trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))) hp.le
  · rcases Finset.card_eq_two.mp h2 with ⟨m₁, m₂, hne, rfl⟩
    simp_rw [trigExpSum_apply, Finset.sum_pair hne]
    rw [int_rpow_pair_eq hp (c m₁) (c m₂) hne, int_rpow_pair_eq hp (d m₁) (d m₂) hne]
    exact int_rpow_two_mono hp (norm_nonneg _) (norm_nonneg _)
      ((hcoeff m₁ (by simp)).2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
      ((hcoeff m₂ (by simp)).2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

/-- **Unconditional Two-Term Majorization (`eLpNorm` Form)**: for every $p > 0$ and $|S| \le 2$,
`IsFourierMajorant` on `trigExpSum S` implies the $L^p$ upper majorant inequality. -/
theorem eLpNorm_trigExpSum_le_of_card_le_two {p : ℝ} (hp : 0 < p) {S : Finset ℤ}
    (hcard : S.card ≤ 2) {c d : ℤ → ℂ}
    (hmaj : IsFourierMajorant (trigExpSum (T := T) S c) (trigExpSum (T := T) S d)) :
    eLpNorm (trigExpSum (T := T) S c) (ENNReal.ofReal p) haarAddCircle ≤
      eLpNorm (trigExpSum (T := T) S d) (ENNReal.ofReal p) haarAddCircle := by
  rw [eLpNorm_le_iff_integral_norm_rpow_le hp (memLp_trigExpSum S c _) (memLp_trigExpSum S d _)]
  exact integral_norm_rpow_trigExpSum_le_of_card_le_two hp hcard hmaj

end TwoTermMajorization

/-! ### Part 5: Hardy–Littlewood $p = 3$ Cubic Counterexample -/

section HLCubicCounterexample
variable {T : ℝ}

/-- Hardy–Littlewood's $\{0, 1, 3\}$ idempotent cubic majorant $1 + e_1 + e_3$. -/
noncomputable def hlCubicMajorant (x : AddCircle T) : ℂ := trigIdempotent {0, 1, 3} x

/-- Hardy–Littlewood's middle-signed cubic polynomial $1 - e_1 + e_3$. -/
noncomputable def hlCubicSignedMid (x : AddCircle T) : ℂ :=
  trigExpSum {0, 1, 3} (fun n ↦ if n = 1 then -1 else 1) x

/-- Hardy–Littlewood's top-signed cubic polynomial $1 + e_1 - e_3$. -/
noncomputable def hlCubicSignedTop (x : AddCircle T) : ℂ :=
  trigExpSum {0, 1, 3} (fun n ↦ if n = 3 then -1 else 1) x

lemma hlCubicMajorant_def : hlCubicMajorant (T := T) = trigIdempotent {0, 1, 3} := rfl

lemma hlCubicSignedMid_def :
    hlCubicSignedMid (T := T) = trigExpSum {0, 1, 3} (fun n ↦ if n = 1 then -1 else 1) := rfl

lemma hlCubicSignedTop_def :
    hlCubicSignedTop (T := T) = trigExpSum {0, 1, 3} (fun n ↦ if n = 3 then -1 else 1) := rfl

private lemma trigExpSum_013 (c : ℤ → ℂ) (x : AddCircle T) :
    trigExpSum {0, 1, 3} c x = c 0 + c 1 * fourier 1 x + c 3 * fourier 3 x := by
  rw [trigExpSum_apply, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton,
    fourier_zero, mul_one, add_assoc]

@[simp, grind =] lemma hlCubicMajorant_apply (x : AddCircle T) :
    hlCubicMajorant x = 1 + fourier 1 x + fourier 3 x := by
  rw [hlCubicMajorant, ← trigExpSum_one_eq_trigIdempotent, trigExpSum_013]; ring

@[simp, grind =] lemma hlCubicSignedMid_apply (x : AddCircle T) :
    hlCubicSignedMid x = 1 - fourier 1 x + fourier 3 x := by
  rw [hlCubicSignedMid, trigExpSum_013]
  simp only [show (0 : ℤ) ≠ 1 by decide, show (3 : ℤ) ≠ 1 by decide, ↓reduceIte]; ring

@[simp, grind =] lemma hlCubicSignedTop_apply (x : AddCircle T) :
    hlCubicSignedTop x = 1 + fourier 1 x - fourier 3 x := by
  rw [hlCubicSignedTop, trigExpSum_013]
  simp only [show (0 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 3 by decide, ↓reduceIte]; ring

/-- Continuity of `AddCircle.hlCubicMajorant`. -/
@[fun_prop] theorem continuous_hlCubicMajorant : Continuous (hlCubicMajorant (T := T)) :=
  continuous_trigIdempotent {0, 1, 3}

/-- Continuity of `AddCircle.hlCubicSignedMid`. -/
@[fun_prop] theorem continuous_hlCubicSignedMid : Continuous (hlCubicSignedMid (T := T)) :=
  continuous_trigExpSum {0, 1, 3} _

/-- Continuity of `AddCircle.hlCubicSignedTop`. -/
@[fun_prop] theorem continuous_hlCubicSignedTop : Continuous (hlCubicSignedTop (T := T)) :=
  continuous_trigExpSum {0, 1, 3} _

end HLCubicCounterexample

section HLCubicCounterexampleProof
variable {T : ℝ} [Fact (0 < T)]

/-- `hlCubicSignedTop` ($1 + e_1 - e_3$) is majorized by `hlCubicMajorant` ($1 + e_1 + e_3$). -/
theorem isFourierMajorant_hlCubicSignedTop :
    IsFourierMajorant (hlCubicSignedTop (T := T)) (hlCubicMajorant (T := T)) := by
  rw [hlCubicSignedTop_def, hlCubicMajorant_def, ← trigExpSum_one_eq_trigIdempotent,
    isFourierMajorant_trigExpSum_iff]; intro n _; split_ifs <;> simp

/-- `hlCubicSignedMid` ($1 - e_1 + e_3$) is majorized by `hlCubicMajorant` ($1 + e_1 + e_3$). -/
theorem isFourierMajorant_hlCubicSignedMid :
    IsFourierMajorant (hlCubicSignedMid (T := T)) (hlCubicMajorant (T := T)) := by
  rw [hlCubicSignedMid_def, hlCubicMajorant_def, ← trigExpSum_one_eq_trigIdempotent,
    isFourierMajorant_trigExpSum_iff]; intro n _; split_ifs <;> simp

private lemma fourier_half_period (m : ℕ) (x : AddCircle T) :
    fourier (m : ℤ) (x + ((T / 2 : ℝ) : AddCircle T)) = ((-1 : ℂ) ^ m) * fourier (m : ℤ) x := by
  rw [fourier_apply_add, mul_comm]; congr 1; rw [fourier_coe_apply]
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * ((T / 2 : ℝ) : ℂ) / (T : ℂ) =
      (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hT],
    Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

/-- Half-period translation $x \mapsto x + T/2$ sends `hlCubicSignedMid` to `hlCubicSignedTop`. -/
theorem hlCubicSignedMid_add_half_period (x : AddCircle T) :
    hlCubicSignedMid (x + ((T / 2 : ℝ) : AddCircle T)) = hlCubicSignedTop x := by
  rw [hlCubicSignedMid_apply, hlCubicSignedTop_apply]
  have h1 := fourier_half_period (T := T) 1 x; have h3 := fourier_half_period (T := T) 3 x
  simp only [Nat.cast_one, pow_one, neg_one_mul] at h1
  rw [show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num, neg_one_mul] at h3
  rw [h1, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, h3]; ring

/-- `hlCubicSignedMid` and `hlCubicSignedTop` have identical `eLpNorm` for every exponent. -/
theorem eLpNorm_hlCubicSignedMid_eq_hlCubicSignedTop (q : ℝ≥0∞) :
    eLpNorm (hlCubicSignedMid (T := T)) q haarAddCircle =
      eLpNorm (hlCubicSignedTop (T := T)) q haarAddCircle := by
  rw [← eLpNorm_comp_add_right (hlCubicSignedMid (T := T)) ((T / 2 : ℝ) : AddCircle T)]
  congr 1; ext x; exact hlCubicSignedMid_add_half_period x

private lemma int_norm_sq_fin {N : ℕ} (c : Fin N → ℂ) :
    (∫ x : AddCircle T, ‖∑ i : Fin N, c i * fourier (i.val : ℤ) x‖ ^ 2 ∂haarAddCircle) =
      ∑ i : Fin N, ‖c i‖ ^ 2 := by
  let S : Finset ℤ := Finset.univ.image (fun i : Fin N ↦ (i.val : ℤ))
  let cZ : ℤ → ℂ := fun n ↦ if h : 0 ≤ n ∧ n.toNat < N then c ⟨n.toNat, h.2⟩ else 0
  have heq : ∀ x : AddCircle T, (∑ i : Fin N, c i * fourier (i.val : ℤ) x) =
      trigExpSum S cZ x := fun x ↦ by
    rw [trigExpSum_apply, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [cZ, i.isLt]
  simp_rw [heq]; rw [int_norm_sq_eq_tsum (memLp_trigExpSum S cZ 2),
    show (fun n : ℤ ↦ ‖fourierCoeff (trigExpSum (T := T) S cZ) n‖ ^ 2) =
        fun n : ℤ ↦ if n ∈ S then ‖cZ n‖ ^ 2 else 0 by
      ext n; rw [fourierCoeff_trigExpSum]; split_ifs <;> simp,
    tsum_eq_sum (s := S) (fun n hn ↦ by simp [hn]),
    Finset.sum_congr (g := fun n ↦ ‖cZ n‖ ^ 2) rfl fun n hn ↦ ite_eq_left hn,
    Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [cZ, i.isLt]

private lemma hlCubic_moments (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (∫ x : AddCircle T, ‖(1 : ℂ) + fourier 1 x + s * fourier 3 x‖ ^ 2 ∂haarAddCircle) = 3 ∧
    (∫ x : AddCircle T, ‖(1 : ℂ) + fourier 1 x + s * fourier 3 x‖ ^ 4 ∂haarAddCircle) = 15 ∧
    (∫ x : AddCircle T, ‖(1 : ℂ) + fourier 1 x + s * fourier 3 x‖ ^ 6 ∂haarAddCircle) =
      if s = 1 then 99 else 87 := by
  have hev : ∀ (k N : ℕ) (c : Fin N → ℂ),
      (∀ x : AddCircle T, ((1 : ℂ) + fourier 1 x + s * fourier 3 x) ^ k =
        ∑ i : Fin N, c i * fourier (i.val : ℤ) x) →
      (∫ x : AddCircle T, ‖(1 : ℂ) + fourier 1 x + s * fourier 3 x‖ ^ (k * 2) ∂haarAddCircle) =
        ∑ i : Fin N, ‖c i‖ ^ 2 := fun k N c hP ↦ by
    have hp : ∀ x : AddCircle T, ‖(1 : ℂ) + fourier 1 x + s * fourier 3 x‖ ^ (k * 2) =
        ‖∑ i : Fin N, c i * fourier (i.val : ℤ) x‖ ^ 2 := fun x ↦ by rw [pow_mul, ← norm_pow, hP]
    simp_rw [hp]; exact int_norm_sq_fin (T := T) c
  have h3 : ∀ x : AddCircle T, fourier (3 : ℤ) x = (fourier 1 x) ^ 3 :=
    fun x ↦ (fourier_one_pow 3 x).symm
  rw [hev 1 4 ![1, 1, 0, s] (by
        intro x; rw [h3]; simp_rw [← fourier_one_pow]; simp [Fin.sum_univ_succ]; ring),
      hev 2 7 ![1, 2, 1, 2 * s, 2 * s, 0, s ^ 2] (by
        intro x; rw [h3]; simp_rw [← fourier_one_pow]; simp [Fin.sum_univ_succ]; ring),
      hev 3 10 ![1, 3, 3, 1 + 3 * s, 6 * s, 3 * s, 3 * s ^ 2, 3 * s ^ 2, 0, s ^ 3] (by
        intro x; rw [h3]; simp_rw [← fourier_one_pow]; simp [Fin.sum_univ_succ]; ring)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero]
  rcases hs with rfl | rfl <;> norm_num

private lemma int_sextic {f : AddCircle T → ℂ} (hf : Continuous f) (a0 a2 a4 a6 : ℝ) :
    (∫ x : AddCircle T,
        a0 + a2 * ‖f x‖ ^ 2 + a4 * ‖f x‖ ^ 4 - a6 * ‖f x‖ ^ 6 ∂haarAddCircle) =
      a0 + a2 * (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) +
        a4 * (∫ x : AddCircle T, ‖f x‖ ^ 4 ∂haarAddCircle) -
        a6 * (∫ x : AddCircle T, ‖f x‖ ^ 6 ∂haarAddCircle) := by
  have hi : ∀ n : ℕ, Integrable (fun x : AddCircle T ↦ ‖f x‖ ^ n) haarAddCircle :=
    fun n ↦ int_c (hf.norm.pow n)
  have h0 : Integrable (fun _ : AddCircle T ↦ a0) haarAddCircle := integrable_const _
  have h2 : Integrable (fun x : AddCircle T ↦ a2 * ‖f x‖ ^ 2) haarAddCircle := (hi 2).const_mul _
  have h4 : Integrable (fun x : AddCircle T ↦ a4 * ‖f x‖ ^ 4) haarAddCircle := (hi 4).const_mul _
  have h6 : Integrable (fun x : AddCircle T ↦ a6 * ‖f x‖ ^ 6) haarAddCircle := (hi 6).const_mul _
  have h02 : Integrable (fun x : AddCircle T ↦ a0 + a2 * ‖f x‖ ^ 2) haarAddCircle := h0.add h2
  have h024 : Integrable (fun x : AddCircle T ↦ a0 + a2 * ‖f x‖ ^ 2 + a4 * ‖f x‖ ^ 4)
      haarAddCircle := h02.add h4
  rw [integral_sub h024 h6, integral_add h02 h4, integral_add h0 h2,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **Hardy–Littlewood $p = 3$ Cubic Reversal (Integral Form)**:
$\int \|1 + e_1 + e_3\|^3\,d\mu < \int \|1 + e_1 - e_3\|^3\,d\mu$ on `AddCircle T`. -/
theorem integral_norm_pow_three_hlCubicMajorant_lt_hlCubicSignedTop :
    (∫ x : AddCircle T, ‖hlCubicMajorant x‖ ^ (3 : ℕ) ∂haarAddCircle) <
      ∫ x : AddCircle T, ‖hlCubicSignedTop x‖ ^ (3 : ℕ) ∂haarAddCircle := by
  obtain ⟨m2p, m4p, m6p⟩ := hlCubic_moments (T := T) 1 (Or.inl rfl)
  obtain ⟨m2m, m4m, m6m⟩ := hlCubic_moments (T := T) (-1) (Or.inr rfl)
  have hp_eq : ∀ x : AddCircle T, hlCubicMajorant x = 1 + fourier 1 x + 1 * fourier 3 x :=
    fun x ↦ by rw [hlCubicMajorant_apply, one_mul]
  have hm_eq : ∀ x : AddCircle T, hlCubicSignedTop x = 1 + fourier 1 x + (-1) * fourier 3 x :=
    fun x ↦ by rw [hlCubicSignedTop_apply]; ring
  simp only [← hp_eq, ↓reduceIte] at m2p m4p m6p
  simp only [← hm_eq, ite_eq_right (show (-1 : ℂ) ≠ 1 by norm_num)] at m2m m4m m6m
  have hup := int_sextic (T := T) continuous_hlCubicMajorant 0 (99 / 128) (205 / 576) (125 / 10368)
  have hlo := int_sextic (T := T) continuous_hlCubicSignedTop
    (-(32 / 125)) (14 / 15) (35 / 108) (125 / 11664)
  rw [m2p, m4p, m6p] at hup; rw [m2m, m4m, m6m] at hlo
  have hup_int : (∫ x : AddCircle T, ‖hlCubicMajorant x‖ ^ (3 : ℕ) ∂haarAddCircle) ≤
      0 + (99 / 128 : ℝ) * 3 + (205 / 576 : ℝ) * 15 - (125 / 10368 : ℝ) * 99 := by
    rw [← hup]; refine integral_mono (int_c (continuous_hlCubicMajorant.norm.pow 3))
      (int_c (by fun_prop)) fun x ↦ ?_
    set t : ℝ := ‖hlCubicMajorant x‖ / 3
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) (by norm_num)
    have ht1 : t ≤ 1 := by
      rw [div_le_one (by norm_num : (0 : ℝ) < 3), hlCubicMajorant_apply]
      have h1 := norm_add_le ((1 : ℂ) + fourier 1 x) (fourier 3 x)
      have h2 := norm_add_le (1 : ℂ) (fourier 1 x)
      rw [norm_e] at h1
      rw [norm_one, norm_e] at h2
      linarith
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h5t : 0 ≤ 5 * t + 11 := by linarith
    have hpoly : 0 ≤ t ^ 2 * (5 * t - 3) ^ 2 * (1 - t) * (5 * t + 11) / 384 := by positivity
    linarith [show (0 : ℝ) + (99 / 128 : ℝ) * ‖hlCubicMajorant x‖ ^ 2 +
        (205 / 576 : ℝ) * ‖hlCubicMajorant x‖ ^ 4 - (125 / 10368 : ℝ) * ‖hlCubicMajorant x‖ ^ 6 -
        ‖hlCubicMajorant x‖ ^ (3 : ℕ) =
        27 * (t ^ 2 * (5 * t - 3) ^ 2 * (1 - t) * (5 * t + 11) / 384) by dsimp only [t]; ring]
  have hlo_int : -(32 / 125 : ℝ) + (14 / 15 : ℝ) * 3 + (35 / 108 : ℝ) * 15 -
      (125 / 11664 : ℝ) * 87 ≤
      ∫ x : AddCircle T, ‖hlCubicSignedTop x‖ ^ (3 : ℕ) ∂haarAddCircle := by
    rw [← hlo]; refine integral_mono (int_c (by fun_prop))
      (int_c (continuous_hlCubicSignedTop.norm.pow 3)) fun x ↦ ?_
    set t : ℝ := ‖hlCubicSignedTop x‖ / 3
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) (by norm_num)
    have hq : 0 ≤ 25 * t ^ 2 + 60 * t + 8 := by positivity
    have hpoly : 0 ≤ (5 * t - 2) ^ 2 * (5 * t - 4) ^ 2 * (25 * t ^ 2 + 60 * t + 8) / 54000 := by
      positivity
    linarith [show ‖hlCubicSignedTop x‖ ^ (3 : ℕ) - (-(32 / 125 : ℝ) +
        (14 / 15 : ℝ) * ‖hlCubicSignedTop x‖ ^ 2 + (35 / 108 : ℝ) * ‖hlCubicSignedTop x‖ ^ 4 -
        (125 / 11664 : ℝ) * ‖hlCubicSignedTop x‖ ^ 6) =
        27 * ((5 * t - 2) ^ 2 * (5 * t - 4) ^ 2 * (25 * t ^ 2 + 60 * t + 8) / 54000) by
      dsimp only [t]; ring]
  linarith

/-- **Hardy–Littlewood $p = 3$ Cubic Reversal (`hlCubicSignedTop`)**:
$\|1 + e_1 + e_3\|_{L^3} < \|1 + e_1 - e_3\|_{L^3}$ on `AddCircle T`. -/
theorem eLpNorm_hlCubicMajorant_lt_hlCubicSignedTop :
    eLpNorm (hlCubicMajorant (T := T)) 3 haarAddCircle <
      eLpNorm (hlCubicSignedTop (T := T)) 3 haarAddCircle := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    eLpNorm_lt_iff_integral_norm_rpow_lt (by norm_num : (0 : ℝ) < 3)
      (memLp_c continuous_hlCubicMajorant _) (memLp_c continuous_hlCubicSignedTop _)]
  have hcast : ∀ u : AddCircle T → ℂ, (∫ x, ‖u x‖ ^ (3 : ℝ) ∂haarAddCircle) =
      ∫ x, ‖u x‖ ^ (3 : ℕ) ∂haarAddCircle := fun u ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; norm_cast)
  rw [hcast, hcast]; exact integral_norm_pow_three_hlCubicMajorant_lt_hlCubicSignedTop

/-- **Hardy–Littlewood $p = 3$ Cubic Reversal (`hlCubicSignedMid`)**:
$\|1 + e_1 + e_3\|_{L^3} < \|1 - e_1 + e_3\|_{L^3}$ on `AddCircle T`. -/
theorem eLpNorm_hlCubicMajorant_lt_hlCubicSignedMid :
    eLpNorm (hlCubicMajorant (T := T)) 3 haarAddCircle <
      eLpNorm (hlCubicSignedMid (T := T)) 3 haarAddCircle := by
  rw [eLpNorm_hlCubicSignedMid_eq_hlCubicSignedTop]
  exact eLpNorm_hlCubicMajorant_lt_hlCubicSignedTop

/-- Failure of `AddCircle.HasUpperMajorantProperty` at $p = 3$ on `AddCircle T`. -/
theorem not_hasUpperMajorantProperty_three : ¬ HasUpperMajorantProperty T 3 := fun h ↦ by
  have hle := h.2 hlCubicSignedTop hlCubicMajorant continuous_hlCubicSignedTop
    continuous_hlCubicMajorant isFourierMajorant_hlCubicSignedTop
  rw [ENNReal.ofReal_ofNat] at hle
  exact not_lt_of_ge hle eLpNorm_hlCubicMajorant_lt_hlCubicSignedTop

end HLCubicCounterexampleProof

/-! ### Part 6: Mockenhaupt–Schlag 4-Term Counterexample Theorem -/

section MockenhauptSchlagDefs
variable {T : ℝ}

/-- Mockenhaupt–Schlag four-term idempotent majorant $(1 + e_k)(1 + e_{k+1})$. -/
noncomputable def msMajorant (k : ℕ) (x : AddCircle T) : ℂ :=
  (1 + fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x)

/-- Mockenhaupt–Schlag $(+,-)$ signed variant $(1 + e_k)(1 - e_{k+1})$. -/
noncomputable def msSignedPM (k : ℕ) (x : AddCircle T) : ℂ :=
  (1 + fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x)

/-- Mockenhaupt–Schlag $(-,+)$ signed variant $(1 - e_k)(1 + e_{k+1})$. -/
noncomputable def msSignedMP (k : ℕ) (x : AddCircle T) : ℂ :=
  (1 - fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x)

/-- Mockenhaupt–Schlag $(-,-)$ signed variant $(1 - e_k)(1 - e_{k+1})$. -/
noncomputable def msSignedMM (k : ℕ) (x : AddCircle T) : ℂ :=
  (1 - fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x)

lemma msMajorant_def (k : ℕ) : msMajorant (T := T) k =
    fun x ↦ (1 + fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x) := rfl

@[simp, grind =] lemma msMajorant_apply (k : ℕ) (x : AddCircle T) :
    msMajorant k x = (1 + fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x) := rfl

lemma msSignedPM_def (k : ℕ) : msSignedPM (T := T) k =
    fun x ↦ (1 + fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x) := rfl

@[simp, grind =] lemma msSignedPM_apply (k : ℕ) (x : AddCircle T) :
    msSignedPM k x = (1 + fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x) := rfl

lemma msSignedMP_def (k : ℕ) : msSignedMP (T := T) k =
    fun x ↦ (1 - fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x) := rfl

@[simp, grind =] lemma msSignedMP_apply (k : ℕ) (x : AddCircle T) :
    msSignedMP k x = (1 - fourier (k : ℤ) x) * (1 + fourier ((k + 1 : ℕ) : ℤ) x) := rfl

lemma msSignedMM_def (k : ℕ) : msSignedMM (T := T) k =
    fun x ↦ (1 - fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x) := rfl

@[simp, grind =] lemma msSignedMM_apply (k : ℕ) (x : AddCircle T) :
    msSignedMM k x = (1 - fourier (k : ℤ) x) * (1 - fourier ((k + 1 : ℕ) : ℤ) x) := rfl

/-- Continuity of `AddCircle.msMajorant`. -/
@[fun_prop] theorem continuous_msMajorant (k : ℕ) : Continuous (msMajorant (T := T) k) := by
  rw [msMajorant_def]; fun_prop

/-- Continuity of `AddCircle.msSignedPM`. -/
@[fun_prop] theorem continuous_msSignedPM (k : ℕ) : Continuous (msSignedPM (T := T) k) := by
  rw [msSignedPM_def]; fun_prop

/-- Continuity of `AddCircle.msSignedMP`. -/
@[fun_prop] theorem continuous_msSignedMP (k : ℕ) : Continuous (msSignedMP (T := T) k) := by
  rw [msSignedMP_def]; fun_prop

/-- Continuity of `AddCircle.msSignedMM`. -/
@[fun_prop] theorem continuous_msSignedMM (k : ℕ) : Continuous (msSignedMM (T := T) k) := by
  rw [msSignedMM_def]; fun_prop

end MockenhauptSchlagDefs

section MockenhauptSchlagProof
variable {T : ℝ} [Fact (0 < T)]

private lemma isFourierMajorant_ms_product {k : ℕ} (hk : 1 ≤ k) (s₁ s₂ : ℂ)
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) :
    IsFourierMajorant
      (fun x : AddCircle T ↦ (1 + s₁ * fourier (k : ℤ) x) * (1 + s₂ * fourier ((k + 1 : ℕ) : ℤ) x))
      (msMajorant (T := T) k) := by
  have hfac : ∀ (m : ℤ) (hm : m ≠ 0) (s : ℂ) (hs : ‖s‖ = 1),
      IsFourierMajorant (fun x : AddCircle T ↦ 1 + s * fourier m x)
        (fun x : AddCircle T ↦ 1 + fourier m x) := fun m hm s hs ↦ by
    rw [show (fun x : AddCircle T ↦ 1 + s * fourier m x) =
        trigExpSum {0, m} (fun n ↦ if n = m then s else 1) by
          ext x; rw [trigExpSum_apply, Finset.sum_pair hm.symm, fourier_zero]; simp [hm.symm],
      show (fun x : AddCircle T ↦ 1 + fourier m x) = trigExpSum {0, m} (fun _ ↦ 1) by
          ext x; rw [trigExpSum_apply, Finset.sum_pair hm.symm, fourier_zero, one_mul, one_mul],
      isFourierMajorant_trigExpSum_iff]
    intro n _; split_ifs <;> simp [hs]
  exact (hfac (k : ℤ) (by omega) s₁ hs₁).mul_of_continuous
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (hfac ((k + 1 : ℕ) : ℤ) (by omega) s₂ hs₂)

/-- For every $k \ge 1$, `msSignedPM k` is majorized by `msMajorant k`. -/
theorem isFourierMajorant_msSignedPM {k : ℕ} (hk : 1 ≤ k) :
    IsFourierMajorant (msSignedPM (T := T) k) (msMajorant (T := T) k) := by
  simpa only [msSignedPM_def, one_mul, neg_one_mul, ← sub_eq_add_neg] using
    isFourierMajorant_ms_product (T := T) hk 1 (-1) (by simp) (by simp)

/-- For every $k \ge 1$, `msSignedMP k` is majorized by `msMajorant k`. -/
theorem isFourierMajorant_msSignedMP {k : ℕ} (hk : 1 ≤ k) :
    IsFourierMajorant (msSignedMP (T := T) k) (msMajorant (T := T) k) := by
  simpa only [msSignedMP_def, one_mul, neg_one_mul, ← sub_eq_add_neg] using
    isFourierMajorant_ms_product (T := T) hk (-1) 1 (by simp) (by simp)

/-- For every $k \ge 1$, `msSignedMM k` is majorized by `msMajorant k`. -/
theorem isFourierMajorant_msSignedMM {k : ℕ} (hk : 1 ≤ k) :
    IsFourierMajorant (msSignedMM (T := T) k) (msMajorant (T := T) k) := by
  simpa only [msSignedMM_def, neg_one_mul, ← sub_eq_add_neg] using
    isFourierMajorant_ms_product (T := T) hk (-1) (-1) (by simp) (by simp)

private lemma eLpNorm_ms_shift_half {k : ℕ} (s₁ s₂ : ℂ) (q : ℝ≥0∞) :
    eLpNorm (fun x : AddCircle T ↦
        (1 + s₁ * fourier (k : ℤ) x) * (1 + s₂ * fourier ((k + 1 : ℕ) : ℤ) x)) q haarAddCircle =
      eLpNorm (fun x : AddCircle T ↦
        (1 + (-1 : ℂ) ^ k * s₁ * fourier (k : ℤ) x) *
          (1 + (-1 : ℂ) ^ (k + 1) * s₂ * fourier ((k + 1 : ℕ) : ℤ) x)) q haarAddCircle := by
  rw [← eLpNorm_comp_add_right (fun x : AddCircle T ↦
      (1 + s₁ * fourier (k : ℤ) x) * (1 + s₂ * fourier ((k + 1 : ℕ) : ℤ) x))
    ((T / 2 : ℝ) : AddCircle T)]
  congr 1; ext x; rw [fourier_half_period k x, fourier_half_period (k + 1) x]; ring

/-- For even $k$, half-period translation gives $\|M_k\|_{L^q} = \|S^{+,-}_k\|_{L^q}$. -/
theorem eLpNorm_msMajorant_eq_msSignedPM_of_even {k : ℕ} (hev : Even k) (q : ℝ≥0∞) :
    eLpNorm (msMajorant (T := T) k) q haarAddCircle =
      eLpNorm (msSignedPM (T := T) k) q haarAddCircle := by
  simpa only [msMajorant_def, msSignedPM_def, hev.neg_one_pow, hev.add_one.neg_one_pow,
    one_mul, neg_one_mul, ← sub_eq_add_neg] using eLpNorm_ms_shift_half (T := T) (k := k) 1 1 q

private lemma eLpNorm_msSignedPM_eq_msSignedMM_of_odd {k : ℕ} (hodd : Odd k) (q : ℝ≥0∞) :
    eLpNorm (msSignedPM (T := T) k) q haarAddCircle =
      eLpNorm (msSignedMM (T := T) k) q haarAddCircle := by
  simpa only [msSignedPM_def, msSignedMM_def, hodd.neg_one_pow, hodd.add_one.neg_one_pow,
    one_mul, neg_one_mul, ← sub_eq_add_neg] using eLpNorm_ms_shift_half (T := T) (k := k) 1 (-1) q

private lemma eLpNorm_msSignedMP_eq_msSignedMM_of_even {k : ℕ} (hev : Even k) (q : ℝ≥0∞) :
    eLpNorm (msSignedMP (T := T) k) q haarAddCircle =
      eLpNorm (msSignedMM (T := T) k) q haarAddCircle := by
  simpa only [msSignedMP_def, msSignedMM_def, hev.neg_one_pow, hev.add_one.neg_one_pow,
    one_mul, neg_one_mul, ← sub_eq_add_neg] using eLpNorm_ms_shift_half (T := T) (k := k) (-1) 1 q

private noncomputable def twoCosCoeff (p : ℝ) (m : ℤ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    (2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * (m : ℝ) * u)

private lemma cont_two_cos {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun u : ℝ ↦ (2 * Real.cos (Real.pi * u)) ^ p :=
  (continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr hp

private lemma twoCosCoeff_neg (p : ℝ) (m : ℤ) : twoCosCoeff p (-m) = twoCosCoeff p m :=
  intervalIntegral.integral_congr fun u _ ↦ by
    rw [Int.cast_neg, show 2 * Real.pi * -(m : ℝ) * u = -(2 * Real.pi * (m : ℝ) * u) by ring,
      Real.cos_neg]

private lemma norm_one_add_e1 (t : ℝ) :
    ‖(1 : ℂ) + fourier (T := (1 : ℝ)) 1 (t : UnitAddCircle)‖ = 2 * |Real.cos (Real.pi * t)| := by
  rw [TauCeti.fourier_coe_apply_eq_cos_add_sin, Int.cast_one, mul_one, div_one,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, mul_one, zero_add, add_zero]
  have hcos2 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
  rw [mul_pow, sq_abs]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t) + 2 * hcos2

private lemma fc_norm_one_add_e1 {p : ℝ} (hp : 0 < p) (m : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ ((‖(1 : ℂ) + fourier 1 x‖ ^ p : ℝ) : ℂ)) m =
      (twoCosCoeff p m : ℂ) := by
  have hT : 0 < T := Fact.out
  rw [fourierCoeff_eq_intervalIntegral _ m (-T / 2), show -T / 2 + T = T / 2 by ring, one_div]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ fourier (-m) (t : AddCircle T) •
      ((‖(1 : ℂ) + fourier 1 (t : AddCircle T)‖ ^ p : ℝ) : ℂ))
    (a := -1 / 2) (b := 1 / 2) (c := T) hT.ne'
  rw [show T * (-1 / 2 : ℝ) = -T / 2 by ring, show T * (1 / 2 : ℝ) = T / 2 by ring] at hsub
  rw [← hsub]
  have harg : ∀ (n : ℤ) (u : ℝ),
      fourier n ((T * u : ℝ) : AddCircle T) = fourier n (u : UnitAddCircle) := fun n u ↦ by
    rw [fourier_coe_apply, fourier_coe_apply]; congr 1
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'; push_cast; field_simp [hTc]
  have hcongr : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        fourier (-m) ((T * u : ℝ) : AddCircle T) •
          ((‖(1 : ℂ) + fourier 1 ((T * u : ℝ) : AddCircle T)‖ ^ p : ℝ) : ℂ)) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((((2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ) -
        (((2 * Real.cos (Real.pi * u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ) *
          Complex.I) := intervalIntegral.integral_congr fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    rw [harg (-m) u, harg 1 u, norm_one_add_e1,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩),
      smul_eq_mul, fourier_coe_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (u : ℂ) / (1 : ℝ) =
        ((-(2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    push_cast; ring
  have hcr := cont_two_cos hp.le
  have hre : IntervalIntegrable (fun u : ℝ ↦
      (((2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ))
      volume (-1 / 2) (1 / 2) :=
    (Complex.continuous_ofReal.comp (hcr.mul (by fun_prop))).intervalIntegrable _ _
  have him : IntervalIntegrable (fun u : ℝ ↦
      (((2 * Real.cos (Real.pi * u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ) *
        Complex.I) volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.comp (hcr.mul (by fun_prop))).mul
      continuous_const).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub hre him, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him0 : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (2 * Real.cos (Real.pi * u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * u)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ (2 * Real.cos (Real.pi * u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * u))
      (a := -1 / 2) (b := 1 / 2)
    have hneg : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (2 * Real.cos (Real.pi * -u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * -u)) =
        -(∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (2 * Real.cos (Real.pi * u)) ^ p * Real.sin (2 * Real.pi * (m : ℝ) * u)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [mul_neg, mul_neg, Real.cos_neg, Real.sin_neg, mul_neg]
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at hcomp
    linarith
  rw [him0, Complex.ofReal_zero, zero_mul, sub_zero]; rfl

private lemma twoCosCoeff_zero_pos {p : ℝ} (hp : 0 < p) : 0 < twoCosCoeff p 0 := by
  dsimp only [twoCosCoeff]
  rw [intervalIntegral.integral_congr (g := fun u ↦ (2 * Real.cos (Real.pi * u)) ^ p)
    fun _ _ ↦ by simp]
  exact intervalIntegral.integral_pos (by norm_num) (cont_two_cos hp.le).continuousOn
    (fun u hu ↦ Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩)) p)
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p]⟩

private lemma twoCosCoeff_rec {p : ℝ} (hp : 0 < p) (m : ℕ) :
    (p / 2 + (m : ℝ) + 1) * twoCosCoeff p ((m + 1 : ℕ) : ℤ) =
      (p / 2 - (m : ℝ)) * twoCosCoeff p (m : ℤ) := by
  let F : ℝ → ℝ := fun u ↦
    (2 * Real.cos (Real.pi * u)) ^ (p + 1) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * u)
  let G : ℝ → ℝ := fun u ↦ Real.pi * (2 * Real.cos (Real.pi * u)) ^ p *
    ((2 * (m : ℝ) - p) * Real.cos (2 * Real.pi * (m : ℝ) * u) +
      (2 * (m : ℝ) + p + 2) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u))
  have hcr := cont_two_cos hp.le
  have hFc : ContinuousOn F (Set.Icc (-1 / 2) (1 / 2)) :=
    ((cont_two_cos (by linarith : 0 ≤ p + 1)).mul (by fun_prop)).continuousOn
  have hFd : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt F (G u) u := fun u hu ↦ by
    have h2c : 0 < 2 * Real.cos (Real.pi * u) := mul_pos two_pos (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩)
    have hdp : HasDerivAt (fun v : ℝ ↦ (2 * Real.cos (Real.pi * v)) ^ (p + 1))
        ((p + 1) * (2 * Real.cos (Real.pi * u)) ^ p * (-2 * Real.pi * Real.sin (Real.pi * u)))
        u := by
      have hcos : HasDerivAt (fun v : ℝ ↦ 2 * Real.cos (Real.pi * v))
          (-2 * Real.pi * Real.sin (Real.pi * u)) u :=
        (((Real.hasDerivAt_cos (Real.pi * u)).comp u
          (by simpa using (hasDerivAt_id u).const_mul Real.pi)).const_mul 2).congr_deriv (by ring)
      have h1 := hcos.rpow_const (p := p + 1) (Or.inl h2c.ne')
      rw [add_sub_cancel_right] at h1; exact h1.congr_deriv (by ring)
    have hds : HasDerivAt (fun v : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * Real.pi * v))
        ((2 * (m : ℝ) + 1) * Real.pi * Real.cos ((2 * (m : ℝ) + 1) * Real.pi * u)) u :=
      ((Real.hasDerivAt_sin _).comp u
        (by simpa using (hasDerivAt_id u).const_mul ((2 * (m : ℝ) + 1) * Real.pi))).congr_deriv
        (by ring)
    refine (hdp.mul hds).congr_deriv ?_; dsimp only [G]; rw [Real.rpow_add h2c, Real.rpow_one]
    have ha : 2 * Real.pi * (m : ℝ) * u = (2 * (m : ℝ) + 1) * Real.pi * u - Real.pi * u := by ring
    have hb : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u =
        (2 * (m : ℝ) + 1) * Real.pi * u + Real.pi * u := by push_cast; ring
    have h1 : 2 * Real.sin (Real.pi * u) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * u) =
        Real.cos (2 * Real.pi * (m : ℝ) * u) - Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) := by
      rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
    have h2 : 2 * Real.cos (Real.pi * u) * Real.cos ((2 * (m : ℝ) + 1) * Real.pi * u) =
        Real.cos (2 * Real.pi * (m : ℝ) * u) + Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) := by
      rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
    linear_combination -(p + 1) * Real.pi * (2 * Real.cos (Real.pi * u)) ^ p * h1 +
      (2 * (m : ℝ) + 1) * Real.pi * (2 * Real.cos (Real.pi * u)) ^ p * h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hFc hFd
    ((show Continuous G by dsimp only [G]; fun_prop).intervalIntegrable _ _)
  have hFe : F (1 / 2) = 0 ∧ F (-1 / 2) = 0 := by
    dsimp only [F]
    simp only [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
      mul_zero, Real.zero_rpow (by linarith : p + 1 ≠ 0), zero_mul, and_self]
  rw [hFe.1, hFe.2, sub_self] at hftc
  have hint : ∀ c : ℝ, IntervalIntegrable
      (fun u : ℝ ↦ (2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * c * u))
      volume (-1 / 2) (1 / 2) := fun _ ↦ (hcr.mul (by fun_prop)).intervalIntegrable _ _
  rw [show G = fun u ↦ Real.pi * ((2 * (m : ℝ) - p) *
        ((2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * (m : ℝ) * u)) +
        (2 * (m : ℝ) + p + 2) *
        ((2 * Real.cos (Real.pi * u)) ^ p * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u))) by
      ext u; dsimp only [G]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have h0 := (mul_eq_zero.mp hftc).resolve_left Real.pi_ne_zero
  change (2 * (m : ℝ) - p) * twoCosCoeff p (m : ℤ) +
    (2 * (m : ℝ) + p + 2) * twoCosCoeff p ((m + 1 : ℕ) : ℤ) = 0 at h0
  linarith

private lemma twoCosCoeff_ne_zero {p : ℝ} (hp : 0 < p)
    (hne : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) (n : ℕ) : twoCosCoeff p (n : ℤ) ≠ 0 := by
  induction n with
  | zero => exact (twoCosCoeff_zero_pos hp).ne'
  | succ m ih =>
    intro h0; have hrec := twoCosCoeff_rec hp m; rw [h0, mul_zero] at hrec
    exact mul_ne_zero (fun h ↦ hne m (by linarith)) ih hrec.symm

private lemma twoCosCoeff_sign {p : ℝ} (hp : 0 < p) (hne : ∀ m : ℕ, p ≠ 2 * (m : ℝ))
    {a : ℕ} (ha : p / 2 < (a : ℝ)) (d : ℕ) :
    0 < ((-1 : ℝ) ^ d) * (twoCosCoeff p (a : ℤ) * twoCosCoeff p ((a + d : ℕ) : ℤ)) := by
  induction d with
  | zero =>
    simp only [pow_zero, one_mul, add_zero]
    exact mul_self_pos.mpr (twoCosCoeff_ne_zero hp hne a)
  | succ d ih =>
    have hrec := twoCosCoeff_rec hp (a + d)
    have hden : 0 < p / 2 + ((a + d : ℕ) : ℝ) + 1 := by positivity
    have hnum : p / 2 - ((a + d : ℕ) : ℝ) < 0 := by
      have : (a : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a d
      linarith
    have hstep : twoCosCoeff p (((a + (d + 1) : ℕ) : ℤ)) =
        ((p / 2 - ((a + d : ℕ) : ℝ)) / (p / 2 + ((a + d : ℕ) : ℝ) + 1)) *
          twoCosCoeff p ((a + d : ℕ) : ℤ) := by
      rw [show a + (d + 1) = (a + d) + 1 by omega]; field_simp [hden.ne']; linarith
    rw [hstep, pow_succ,
      show ((-1 : ℝ) ^ d * (-1)) * (twoCosCoeff p (a : ℤ) *
          (((p / 2 - ((a + d : ℕ) : ℝ)) / (p / 2 + ((a + d : ℕ) : ℝ) + 1)) *
            twoCosCoeff p ((a + d : ℕ) : ℤ))) =
        (-(p / 2 - ((a + d : ℕ) : ℝ)) / (p / 2 + ((a + d : ℕ) : ℝ) + 1)) *
          ((-1 : ℝ) ^ d * (twoCosCoeff p (a : ℤ) * twoCosCoeff p ((a + d : ℕ) : ℤ))) by ring]
    exact mul_pos (div_pos (by linarith) hden) ih

private lemma fc_comp_nsmul {f : AddCircle T → ℂ} (hf : Continuous f) {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ f (k • x)) n =
      if (k : ℤ) ∣ n then fourierCoeff f (n / (k : ℤ)) else 0 := by
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  by_cases hdvd : (k : ℤ) ∣ n
  · rw [ite_eq_left hdvd]; rcases hdvd with ⟨q, rfl⟩
    rw [Int.mul_ediv_cancel_left q hk_ne, fourierCoeff, fourierCoeff,
      show (fun x : AddCircle T ↦ fourier (-((k : ℤ) * q)) x • f (k • x)) =
        fun x : AddCircle T ↦ (fun y : AddCircle T ↦ fourier (-q) y • f y) ((k : ℤ) • x) by
          ext x; dsimp only; rw [fourier_zsmul (-q) (k : ℤ) x, natCast_zsmul,
            show -q * (k : ℤ) = -((k : ℤ) * q) by ring]]
    exact integral_comp_zsmul (((fourier (-q)).continuous.smul hf).aestronglyMeasurable) hk_ne
  · rw [ite_eq_right hdvd]
    let a : AddCircle T := ((T / (k : ℝ) : ℝ) : AddCircle T)
    have hka : k • a = 0 := by
      dsimp only [a]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega)), AddCircle.coe_period]
    have hsh : fourierCoeff (fun x : AddCircle T ↦ f (k • x)) n =
        fourier n a * fourierCoeff (fun x : AddCircle T ↦ f (k • x)) n := by
      have hcomp := fourierCoeff_comp_add_right (fun x : AddCircle T ↦ f (k • x)) a n
      rw [smul_eq_mul] at hcomp; rw [← hcomp]; congr 1; ext x; rw [smul_add, hka, add_zero]
    have hfa : fourier n a ≠ 1 := fun h1 ↦ by
      dsimp only [a] at h1; rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨r, hr⟩
      have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
      have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : (n : ℂ) = (r : ℂ) * (k : ℂ) := (div_eq_iff hkc).mp
        (mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
            (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0) (by
          have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((T / (k : ℝ) : ℝ) : ℂ) / (T : ℂ) =
              (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) / (k : ℂ)) := by
            push_cast; field_simp [hT, hkc]
          rw [← this, hr]; ring))
      have hint : n = r * (k : ℤ) := by exact_mod_cast hrat
      exact hdvd ⟨r, by linarith⟩
    exact (mul_eq_zero.mp (by linear_combination hsh :
      (1 - fourier n a) * fourierCoeff (fun x : AddCircle T ↦ f (k • x)) n = 0)).resolve_left
      (sub_ne_zero.mpr hfa.symm)

private lemma fc_norm_one_add_sub {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) (b : Bool) (n : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦
        ((‖(1 : ℂ) + (if b then -1 else 1) * fourier (k : ℤ) x‖ ^ p : ℝ) : ℂ)) n =
      if (k : ℤ) ∣ n then
        (if b then (-1 : ℂ) ^ (n / (k : ℤ)).natAbs else 1) * (twoCosCoeff p (n / (k : ℤ)) : ℂ)
      else 0 := by
  let g : AddCircle T → ℂ := fun y ↦ ((‖(1 : ℂ) + fourier 1 y‖ ^ p : ℝ) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (by simpa only [one_mul] using cont_rpow (T := T) hp.le 1 1 1)
  let a : AddCircle T := if b then ((T / 2 : ℝ) : AddCircle T) else 0
  let h : AddCircle T → ℂ := fun y ↦ g (y + a)
  have hh : Continuous h := hg.comp (continuous_id.add continuous_const)
  have hfun : (fun x : AddCircle T ↦
      ((‖(1 : ℂ) + (if b then -1 else 1) * fourier (k : ℤ) x‖ ^ p : ℝ) : ℂ)) =
      fun x : AddCircle T ↦ h (k • x) := by
    ext x; dsimp only [h, g, a]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, ← natCast_zsmul, fourier_zsmul]
    · simp only [↓reduceIte]
      have h1 := fourier_half_period (T := T) 1 (k • x)
      simp only [Nat.cast_one, pow_one] at h1
      rw [h1, ← natCast_zsmul, fourier_zsmul, one_mul]
  rw [hfun, fc_comp_nsmul hh hk n]
  by_cases hdvd : (k : ℤ) ∣ n
  · rw [ite_eq_left hdvd, ite_eq_left hdvd]; set q : ℤ := n / (k : ℤ)
    rw [show fourierCoeff h q = fourier q a * fourierCoeff g q by
        simpa [h, smul_eq_mul] using fourierCoeff_comp_add_right g a q, fc_norm_one_add_e1 hp q]
    congr 1; cases b
    · simp [a]
    · simp only [a, ↓reduceIte]
      rcases Int.natAbs_eq q with hpos | hneg
      · conv_lhs => rw [hpos]
        simpa using fourier_half_period (T := T) q.natAbs 0
      · have h1 := fourier_half_period (T := T) q.natAbs 0
        simp only [zero_add, fourier_eval_zero, mul_one] at h1
        have h2 : fourier q ((T / 2 : ℝ) : AddCircle T) =
            starRingEnd ℂ (fourier (q.natAbs : ℤ) ((T / 2 : ℝ) : AddCircle T)) := by
          conv_lhs => rw [hneg]; exact fourier_neg
        rw [h2, h1, map_pow, map_neg, map_one]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]

private lemma int_ms_signed_eq_tsum {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (∫ x : AddCircle T,
      ‖(1 + (if b then -1 else 1) * fourier (k : ℤ) x) *
        (1 + (if b then -1 else 1) * fourier ((k + 1 : ℕ) : ℤ) x)‖ ^ p ∂haarAddCircle) =
      ∑' r : ℤ, (if b then (-1 : ℝ) ^ r.natAbs else 1) *
        (twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) * twoCosCoeff p (r * (k : ℤ))) := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hinj : Function.Injective (fun r : ℤ ↦ r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ))) :=
    mul_left_injective₀ (by positivity)
  let s : ℂ := if b then -1 else 1
  let uc : AddCircle T → ℂ := fun x ↦ ((‖(1 : ℂ) + s * fourier (k : ℤ) x‖ ^ p : ℝ) : ℂ)
  let vc : AddCircle T → ℂ := fun x ↦ ((‖(1 : ℂ) + s * fourier ((k + 1 : ℕ) : ℤ) x‖ ^ p : ℝ) : ℂ)
  have hu2 : MemLp uc 2 haarAddCircle :=
    memLp_c (Complex.continuous_ofReal.comp (cont_rpow hp.le 1 s (k : ℤ))) 2
  have hv2 : MemLp vc 2 haarAddCircle :=
    memLp_c (Complex.continuous_ofReal.comp (cont_rpow hp.le 1 s ((k + 1 : ℕ) : ℤ))) 2
  have hsum := Complex.hasSum_re (hu2.hasSum_fourierCoeff_mul hv2 0)
  have hlhs : (fourierCoeff (uc * vc) 0).re = ∫ x : AddCircle T,
      ‖(1 + (if b then -1 else 1) * fourier (k : ℤ) x) *
        (1 + (if b then -1 else 1) * fourier ((k + 1 : ℕ) : ℤ) x)‖ ^ p ∂haarAddCircle := by
    have hint : Integrable (fun x : AddCircle T ↦
        ‖(1 + s * fourier (k : ℤ) x) * (1 + s * fourier ((k + 1 : ℕ) : ℤ) x)‖ ^ p)
        haarAddCircle := int_c (by
      have h1 := cont_rpow (T := T) hp.le 1 s (k : ℤ)
      have h2 := cont_rpow (T := T) hp.le 1 s ((k + 1 : ℕ) : ℤ)
      exact (h1.mul h2).congr fun x ↦ by
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; rfl)
    have hmul : fourierCoeff (uc * vc) 0 = ((∫ x : AddCircle T, ‖(1 + s * fourier (k : ℤ) x) *
        (1 + s * fourier ((k + 1 : ℕ) : ℤ) x)‖ ^ p ∂haarAddCircle : ℝ) : ℂ) := by
      rw [fourierCoeff, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [neg_zero, fourier_zero, one_smul, Pi.mul_apply, uc, vc, Complex.ofRealCLM_apply,
          ← Complex.ofReal_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])
    rw [hmul, Complex.ofReal_re]
  rw [← hlhs, ← hsum.tsum_eq, ← hinj.tsum_eq (fun n hn ↦ by
      simp only [Function.mem_support, ne_eq] at hn; by_contra hnr; refine hn ?_
      dsimp only [uc, vc, s]; rw [zero_sub, fc_norm_one_add_sub hp hk b n,
        fc_norm_one_add_sub hp hk1 b (-n)]
      by_cases h1 : (k : ℤ) ∣ n
      · by_cases h2 : ((k + 1 : ℕ) : ℤ) ∣ -n
        · rcases h1 with ⟨a, rfl⟩
          have hcop : IsCoprime (k : ℤ) ((k + 1 : ℕ) : ℤ) := ⟨-1, 1, by push_cast; ring⟩
          rcases hcop.symm.dvd_of_dvd_mul_left (dvd_neg.mp h2) with ⟨r, rfl⟩
          exact absurd ⟨r, by ring⟩ hnr
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, Complex.zero_re]
      · rw [ite_eq_right h1, zero_mul, Complex.zero_re])]
  congr 1; ext r
  have hd1 : (k : ℤ) ∣ r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ)) := ⟨r * ((k + 1 : ℕ) : ℤ), by ring⟩
  have hd2 : ((k + 1 : ℕ) : ℤ) ∣ -(r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ))) := ⟨-r * (k : ℤ), by ring⟩
  have hq1 : r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ)) / (k : ℤ) = r * ((k + 1 : ℕ) : ℤ) := by
    rw [show r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ)) = (r * ((k + 1 : ℕ) : ℤ)) * (k : ℤ) by ring,
      Int.mul_ediv_cancel _ (by omega)]
  have hq2 : -(r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ))) / ((k + 1 : ℕ) : ℤ) = -(r * (k : ℤ)) := by
    rw [show -(r * ((k : ℤ) * ((k + 1 : ℕ) : ℤ))) = (-(r * (k : ℤ))) * ((k + 1 : ℕ) : ℤ) by ring,
      Int.mul_ediv_cancel _ (by omega)]
  dsimp only [uc, vc, s]; rw [zero_sub, fc_norm_one_add_sub hp hk b, fc_norm_one_add_sub hp hk1 b,
    ite_eq_left hd1, ite_eq_left hd2, hq1, hq2, twoCosCoeff_neg, Int.natAbs_neg]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp only [↓reduceIte]
    have hnat : (r * ((k + 1 : ℕ) : ℤ)).natAbs + (r * (k : ℤ)).natAbs =
        r.natAbs + 2 * (r.natAbs * k) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
    have hneg1 : ((-1 : ℝ) ^ (r * ((k + 1 : ℕ) : ℤ)).natAbs) *
        ((-1 : ℝ) ^ (r * (k : ℤ)).natAbs) = (-1 : ℝ) ^ r.natAbs := by
      rw [← pow_add, hnat, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hcast : ((-1 : ℂ) ^ (r * ((k + 1 : ℕ) : ℤ)).natAbs *
          (twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) : ℂ)) *
        ((-1 : ℂ) ^ (r * (k : ℤ)).natAbs * (twoCosCoeff p (r * (k : ℤ)) : ℂ)) =
        ((((-1 : ℝ) ^ (r * ((k + 1 : ℕ) : ℤ)).natAbs * (-1 : ℝ) ^ (r * (k : ℤ)).natAbs) *
          (twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) * twoCosCoeff p (r * (k : ℤ))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re, hneg1]

/-- **Mockenhaupt–Schlag 4-Term Counterexample (`msSignedMM`)**: for every $p > 2$ with
$p \notin 2\mathbb{N}$ and every integer $k$ with $p < 2k$,
$\|(1 + e_k)(1 + e_{k+1})\|_{L^p} < \|(1 - e_k)(1 - e_{k+1})\|_{L^p}$ on `AddCircle T`. -/
theorem eLpNorm_msMajorant_lt_msSignedMM {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {k : ℕ} (hpk : p < 2 * (k : ℝ)) :
    eLpNorm (msMajorant (T := T) k) (ENNReal.ofReal p) haarAddCircle <
      eLpNorm (msSignedMM (T := T) k) (ENNReal.ofReal p) haarAddCircle := by
  have hp0 : 0 < p := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) < (k : ℝ) by linarith).le
  rw [eLpNorm_lt_iff_integral_norm_rpow_lt hp0 (memLp_c (continuous_msMajorant k) _)
      (memLp_c (continuous_msSignedMM k) _),
    show (∫ x : AddCircle T, ‖msMajorant k x‖ ^ p ∂haarAddCircle) =
      ∑' r : ℤ, twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) * twoCosCoeff p (r * (k : ℤ)) by
      simpa only [msMajorant_apply, Bool.false_eq_true, ↓reduceIte, one_mul] using
        int_ms_signed_eq_tsum (T := T) hp0 hk1 false,
    show (∫ x : AddCircle T, ‖msSignedMM k x‖ ^ p ∂haarAddCircle) =
      ∑' r : ℤ, ((-1 : ℝ) ^ r.natAbs) *
        (twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) * twoCosCoeff p (r * (k : ℤ))) by
      simpa only [msSignedMM_apply, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] using
        int_ms_signed_eq_tsum (T := T) hp0 hk1 true]
  let a : ℤ → ℝ := fun r ↦ twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ)) * twoCosCoeff p (r * (k : ℤ))
  let b : ℤ → ℝ := fun r ↦ ((-1 : ℝ) ^ r.natAbs) * a r
  have hsq : Summable fun m : ℤ ↦ twoCosCoeff p m ^ 2 := by
    let g : UnitAddCircle → ℂ := fun x ↦ ((‖(1 : ℂ) + fourier 1 x‖ ^ p : ℝ) : ℂ)
    have hg : Continuous g := Complex.continuous_ofReal.comp
      (by simpa only [one_mul] using cont_rpow (T := (1 : ℝ)) hp0.le 1 1 1)
    exact (summable_sq_fc (memLp_c hg 2)).congr fun m ↦ by
      dsimp only [g]; rw [fc_norm_one_add_e1 hp0 m, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have habs_a : Summable fun r : ℤ ↦ |a r| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ ?_)
      (((hsq.comp_injective (mul_left_injective₀ (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0))).add
        (hsq.comp_injective (mul_left_injective₀ (by omega : (k : ℤ) ≠ 0)))).mul_left (1 / 2))
    dsimp only [a, Pi.add_apply, Function.comp_apply]; rw [abs_mul]
    nlinarith [sq_nonneg (|twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ))| - |twoCosCoeff p (r * (k : ℤ))|),
      sq_abs (twoCosCoeff p (r * ((k + 1 : ℕ) : ℤ))), sq_abs (twoCosCoeff p (r * (k : ℤ)))]
  have hle : ∀ r : ℤ, a r ≤ b r := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr; · simp [b]
    have ha_rk : p / 2 < ((r.natAbs * k : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ ((r.natAbs * k : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left k (Int.natAbs_pos.mpr hr)
      linarith
    have hpos : 0 < b r := by
      have hsym : a r = twoCosCoeff p ((r.natAbs * k : ℕ) : ℤ) *
          twoCosCoeff p (((r.natAbs * k + r.natAbs : ℕ) : ℤ)) := by
        dsimp only [a]; rw [show r.natAbs * k + r.natAbs = r.natAbs * (k + 1) by ring, mul_comm]
        rcases Int.natAbs_eq r with hp_r | hn_r
        · conv_lhs => rw [hp_r]
          push_cast; rfl
        · conv_lhs => rw [hn_r]
          rw [neg_mul, neg_mul, twoCosCoeff_neg, twoCosCoeff_neg]; push_cast; rfl
      dsimp only [b]; rw [hsym]; exact twoCosCoeff_sign hp0 hnot_even ha_rk r.natAbs
    by_cases hev : Even r.natAbs
    · rw [show b r = (-1 : ℝ) ^ r.natAbs * a r from rfl, hev.neg_one_pow, one_mul]
    · rw [show b r = (-1 : ℝ) ^ r.natAbs * a r from rfl,
        (Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_one_mul] at hpos ⊢; linarith
  have hlt1 : a 1 < b 1 := by
    have hsign := twoCosCoeff_sign hp0 hnot_even (a := k) (by linarith) 1
    have ha1 : a 1 = twoCosCoeff p (k : ℤ) * twoCosCoeff p ((k + 1 : ℕ) : ℤ) := by
      dsimp only [a]; rw [one_mul, one_mul, mul_comm]
    have hb1 : b 1 = -a 1 := by dsimp only [b]; simp
    simp only [pow_one, neg_one_mul] at hsign; linarith
  have hsb : Summable b := Summable.of_abs (habs_a.congr fun r ↦ by
    dsimp only [b]; symm; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
  exact (Summable.of_abs habs_a).tsum_lt_tsum (i := 1) hle hlt1 hsb

/-- **Mockenhaupt–Schlag 4-Term Counterexample (`msSignedPM`, odd $k$)**: for $p > 2$ with
$p \notin 2\mathbb{N}$ and odd $k$ with $p < 2k$,
$\|(1 + e_k)(1 + e_{k+1})\|_{L^p} < \|(1 + e_k)(1 - e_{k+1})\|_{L^p}$. -/
theorem eLpNorm_msMajorant_lt_msSignedPM_of_odd {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {k : ℕ} (hodd : Odd k) (hpk : p < 2 * (k : ℝ)) :
    eLpNorm (msMajorant (T := T) k) (ENNReal.ofReal p) haarAddCircle <
      eLpNorm (msSignedPM (T := T) k) (ENNReal.ofReal p) haarAddCircle := by
  rw [eLpNorm_msSignedPM_eq_msSignedMM_of_odd hodd]
  exact eLpNorm_msMajorant_lt_msSignedMM hp hnot_even hpk

/-- **Mockenhaupt–Schlag 4-Term Counterexample (`msSignedMP`, even $k$)**: for $p > 2$ with
$p \notin 2\mathbb{N}$ and even $k$ with $p < 2k$,
$\|(1 + e_k)(1 + e_{k+1})\|_{L^p} < \|(1 - e_k)(1 + e_{k+1})\|_{L^p}$. -/
theorem eLpNorm_msMajorant_lt_msSignedMP_of_even {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {k : ℕ} (hev : Even k) (hpk : p < 2 * (k : ℝ)) :
    eLpNorm (msMajorant (T := T) k) (ENNReal.ofReal p) haarAddCircle <
      eLpNorm (msSignedMP (T := T) k) (ENNReal.ofReal p) haarAddCircle := by
  rw [eLpNorm_msSignedMP_eq_msSignedMM_of_even hev]
  exact eLpNorm_msMajorant_lt_msSignedMM hp hnot_even hpk

/-- **Failure of the Upper Majorant Property for all Non-Even $p > 2$**: every $p > 2$ with
$p \notin 2\mathbb{N}$ fails `AddCircle.HasUpperMajorantProperty` on `AddCircle T`. -/
theorem not_hasUpperMajorantProperty_of_gt_two {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) : ¬ HasUpperMajorantProperty T p := fun h ↦ by
  let k : ℕ := ⌊p / 2⌋₊ + 1
  have hpk : p < 2 * (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p / 2); dsimp only [k]; push_cast; linarith
  exact not_lt_of_ge
    (h.2 (msSignedMM k) (msMajorant k) (continuous_msSignedMM k) (continuous_msMajorant k)
      (isFourierMajorant_msSignedMM (Nat.le_add_left 1 _)))
    (eLpNorm_msMajorant_lt_msSignedMM hp hnot_even hpk)

end MockenhauptSchlagProof

/-! ### Part 7: Three-Term Idempotent Counterexample Predicate and Open Conjecture -/

/-- An exponent $p \in \mathbb{R}$ admits a *three-term idempotent counterexample* on `AddCircle T`
if there exist a three-element frequency set $A \subset \mathbb{Z}$ and a continuous function $f$
majorized by `trigIdempotent A` with $\|\mathrm{trigIdempotent}\,A\|_{L^p} < \|f\|_{L^p}$. -/
def HasThreeTermIdempotentCounterexample (T : ℝ) [Fact (0 < T)] (p : ℝ) : Prop :=
  ∃ (A : Finset ℤ) (f : AddCircle T → ℂ),
    A.card = 3 ∧ Continuous f ∧ IsFourierMajorant f (trigIdempotent (T := T) A) ∧
      eLpNorm (trigIdempotent (T := T) A) (ENNReal.ofReal p) haarAddCircle <
        eLpNorm f (ENNReal.ofReal p) haarAddCircle

/-- Definitional characterization of `AddCircle.HasThreeTermIdempotentCounterexample`. -/
@[simp, grind =] theorem hasThreeTermIdempotentCounterexample_iff (T : ℝ) [Fact (0 < T)] (p : ℝ) :
    HasThreeTermIdempotentCounterexample T p ↔
      ∃ (A : Finset ℤ) (f : AddCircle T → ℂ),
        A.card = 3 ∧ Continuous f ∧ IsFourierMajorant f (trigIdempotent (T := T) A) ∧
          eLpNorm (trigIdempotent (T := T) A) (ENNReal.ofReal p) haarAddCircle <
            eLpNorm f (ENNReal.ofReal p) haarAddCircle :=
  Iff.rfl

/-- **Mockenhaupt's Three-Term Idempotent Conjecture** ((under standard Lean axioms) open conjecture
predicate):
every $p > 0$ with $p \notin 2\mathbb{N}$ admits a three-term idempotent counterexample on
`AddCircle T`. -/
def MockenhauptThreeTermConjecture (T : ℝ) [Fact (0 < T)] : Prop :=
  ∀ p : ℝ, 0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) → HasThreeTermIdempotentCounterexample T p

/-- Definitional characterization of `AddCircle.MockenhauptThreeTermConjecture`. -/
@[simp, grind =] theorem mockenhauptThreeTermConjecture_iff (T : ℝ) [Fact (0 < T)] :
    MockenhauptThreeTermConjecture T ↔
      ∀ p : ℝ, 0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) → HasThreeTermIdempotentCounterexample T p :=
  Iff.rfl

section ThreeTermConjecture
variable {T : ℝ} [Fact (0 < T)]

/-- Conditional implication: `MockenhauptThreeTermConjecture T` refutes
`HasUpperMajorantProperty T p` at every positive non-even exponent $p > 0$. -/
theorem not_hasUpperMajorantProperty_of_mockenhauptThreeTermConjecture
    (hconj : MockenhauptThreeTermConjecture T) :
    ∀ p : ℝ, 0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) → ¬ HasUpperMajorantProperty T p := by
  intro p hp hne hmaj
  obtain ⟨A, f, -, hf_cont, hf_maj, hlt⟩ := hconj p hp hne
  exact not_lt_of_ge (hmaj.2 f (trigIdempotent A) hf_cont (continuous_trigIdempotent A) hf_maj) hlt

/-- Positive witness for `AddCircle.HasThreeTermIdempotentCounterexample` at $p = 3$ via
Hardy–Littlewood's $\{0, 1, 3\}$ cubic trinomial. -/
theorem hasThreeTermIdempotentCounterexample_three : HasThreeTermIdempotentCounterexample T 3 := by
  refine ⟨{0, 1, 3}, hlCubicSignedTop, by decide, continuous_hlCubicSignedTop,
    isFourierMajorant_hlCubicSignedTop, ?_⟩
  rw [ENNReal.ofReal_ofNat]; exact eLpNorm_hlCubicMajorant_lt_hlCubicSignedTop

/-- Negative witness for `AddCircle.HasThreeTermIdempotentCounterexample` at every positive even
integer $p = 2m$ ($m \ge 1$). -/
theorem not_hasThreeTermIdempotentCounterexample_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasThreeTermIdempotentCounterexample T (2 * (m : ℝ)) := by
  rintro ⟨A, f, -, hf_cont, hf_maj, hlt⟩
  exact not_lt_of_ge ((hasUpperMajorantProperty_two_mul (T := T) hm).2 f (trigIdempotent A)
    hf_cont (continuous_trigIdempotent A) hf_maj) hlt

end ThreeTermConjecture

end AddCircle
