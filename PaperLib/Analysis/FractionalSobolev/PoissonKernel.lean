module

public import PaperLib.Analysis.FractionalSobolev.CaffarelliSilvestre
public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.Sobolev.FractionalDirichlet

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fractional Poisson Kernel, Weighted Tail Space, and Approximate Identity

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `0 < s < 1`, this module develops the weighted tail space `L_s(E)` and the
Caffarelli--Silvestre fractional Poisson convolution extension `U(x, y) = (P_y^s * g)(x)`:

1. **Weighted tail space `MemWeightedLs s g`**:
   consists of Lebesgue measurable functions `g : E → ℝ` satisfying
   `∫ x, |g x| / (1 + ‖x‖^{n + 2s}) < ∞`, with norm `weightedLsNorm s g`. We establish local
   integrability (`0 < s`), vector-space and lattice closure properties, inclusion of bounded
   measurable functions and of every Lebesgue space `L^p(E)` (`1 ≤ p ≤ ∞`), and domain-authentic
   nontrivial witnesses separating `L_s(E)` from `L^2(E)` and from `L^0(E)`.
2. **Fractional Poisson kernel `fracPoissonKernel s y` and exact constant identities**:
   `P_y^s(x) = p_{n, s} y^{2s} / (‖x‖² + y²)^{(n + 2s) / 2}` with
   `p_{n, s} = Γ(n / 2 + s) / (π^{n / 2} Γ(s))`. Using Gamma subordination of Gaussians and
   Tonelli's theorem, we prove the exact mass-one normalization `∫ x, P_y^s(x) dx = 1` for all
   `s > 0, y > 0`, the classical half-order identity `p_{1, 1 / 2} = π⁻¹`, the Gamma-reflection
   formula `fractionalKernelConst_two_mul_eq_paper_const`, the boundary-flux ratio
   `two_mul_mul_fracPoissonConst_div_fractionalKernelConst`, and the exact Fourier--Gagliardo
   proportionality identity `gagliardoConst E s = ENNReal.ofReal (2 / fractionalKernelConst n (2s))`
   via `fourier_gaussian_innerProductSpace`.
3. **Caffarelli--Silvestre Poisson extension `csPoissonExtension s g` and trace recovery**:
   pointwise tail bounds for `P_y^s(x - z)`, absolute integrability for all `g ∈ L_s(E)` and
   `y > 0`, `L^1_{\mathrm{loc}}` approximate-identity convergence `(P_y^s * g) → g` on every ball
   as `y → 0⁺`, and uniqueness of the boundary trace (`ae_eq_zero_of_csPoissonExtension_eq_zero`).

## Main declarations

* `TauCeti.RealFracSobolev.MemWeightedLs`, `TauCeti.RealFracSobolev.memWeightedLs_iff`,
  `TauCeti.RealFracSobolev.MemWeightedLs.locallyIntegrable`,
  `TauCeti.RealFracSobolev.MemWeightedLs.of_bounded`,
  `TauCeti.RealFracSobolev.memWeightedLs_of_memLp`,
  `TauCeti.RealFracSobolev.exists_memWeightedLs_not_memLp`,
  `TauCeti.RealFracSobolev.not_memWeightedLs_one_add_norm_rpow`,
  `TauCeti.RealFracSobolev.weightedLsNorm`, `TauCeti.RealFracSobolev.weightedLsNorm_def`:
  weighted tail space `L_s(E)`, embeddings, witnesses, and weighted `L^1` norm.
* `TauCeti.RealFracSobolev.fracPoissonConst`, `TauCeti.RealFracSobolev.fracPoissonConst_pos`,
  `TauCeti.RealFracSobolev.fracPoissonConst_one_half_one`,
  `TauCeti.RealFracSobolev.fracPoissonKernel`, `TauCeti.RealFracSobolev.fracPoissonKernel_scaling`,
  `TauCeti.RealFracSobolev.integral_fracPoissonKernel`:
  fractional Poisson kernel, scaling invariance, and mass-one normalization.
* `TauCeti.RealFracSobolev.fractionalKernelConst_two_mul_eq_paper_const`,
  `TauCeti.RealFracSobolev.two_mul_mul_fracPoissonConst_div_fractionalKernelConst`,
  `TauCeti.RealFracSobolev.gagliardoConst_eq_two_div_fractionalKernelConst`:
  exact Gamma identities for `MeasureTheory.fractionalKernelConst` and `gagliardoConst`.
* `TauCeti.RealFracSobolev.csPoissonExtension`,
  `TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul`,
  `TauCeti.RealFracSobolev.tendsto_setIntegral_norm_csPoissonExtension_sub`,
  `TauCeti.RealFracSobolev.ae_eq_zero_of_csPoissonExtension_eq_zero`:
  Caffarelli--Silvestre convolution extension, `L^1_{\mathrm{loc}}` convergence, and trace
  uniqueness.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section NormHelpers

private theorem one_le_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    1 ≤ 1 + ‖x‖ ^ r :=
  le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) r)

private theorem pos_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    0 < 1 + ‖x‖ ^ r :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm_rpow x r)

private theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra h
  have h0 : ∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(r * t)) = 0 := integral_undef h
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one hr) a) (Real.Gamma_pos_of_pos ha)
  linarith

end NormHelpers

section WeightedTailSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership in the fractional weighted tail space `L_s(E)`: `g` is a.e. strongly measurable and
`x ↦ g x / (1 + ‖x‖^{dim E + 2s})` is Lebesgue integrable on `E`. -/
def MemWeightedLs (s : ℝ) (g : E → ℝ) : Prop :=
  AEStronglyMeasurable g volume ∧
    Integrable (fun x : E ↦ g x / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume

@[simp, grind =]
theorem memWeightedLs_iff (s : ℝ) (g : E → ℝ) :
    MemWeightedLs s g ↔
      AEStronglyMeasurable g volume ∧
        Integrable (fun x : E ↦ g x / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume :=
  Iff.rfl

/-- Underlying a.e. strong measurability of a function in `L_s(E)`. -/
theorem MemWeightedLs.aestronglyMeasurable {s : ℝ} {g : E → ℝ} (hg : MemWeightedLs s g) :
    AEStronglyMeasurable g volume :=
  hg.1

/-- Weighted global integrability of a function in `L_s(E)`. -/
theorem MemWeightedLs.integrable_weighted {s : ℝ} {g : E → ℝ} (hg : MemWeightedLs s g) :
    Integrable (fun x : E ↦ g x / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume :=
  hg.2

private theorem aestronglyMeasurable_div_weight {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable
      (fun x : E ↦ g x / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ α)⁻¹) :=
    (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hα0)).inv₀
      fun x ↦ (pos_one_add_norm_rpow x α).ne'
  exact (hg.mul hw.aestronglyMeasurable).congr (.of_forall fun x ↦ (div_eq_mul_inv (g x) _).symm)

private theorem integrable_inv_one_add_norm_rpow {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : E ↦ 1 / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα : (Module.finrank ℝ E : ℝ) < α := by dsimp only [α]; linarith
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hcont : Continuous (fun x : E ↦ 1 / (1 + ‖x‖ ^ α)) :=
    continuous_const.div (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hα0.le))
      fun x ↦ (pos_one_add_norm_rpow x α).ne'
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (pos_one_add_norm_rpow x α).le)]
    exact div_le_one_of_le₀ (one_le_one_add_norm_rpow x α) (pos_one_add_norm_rpow x α).le
  · have hdom : Integrable (fun x : E ↦ 2 ^ α * (1 + ‖x‖) ^ (-α)) volume :=
      (integrable_one_add_norm (μ := (volume : Measure E)) hα).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (pos_one_add_norm_rpow x α).le)]
    have hle : (1 + ‖x‖) ^ α ≤ 2 ^ α * (1 + ‖x‖ ^ α) := by
      by_cases hx : ‖x‖ ≤ 1
      · calc (1 + ‖x‖) ^ α ≤ 2 ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ ≤ 2 ^ α * (1 + ‖x‖ ^ α) :=
              le_mul_of_one_le_right (by positivity) (one_le_one_add_norm_rpow x α)
      · push Not at hx
        calc (1 + ‖x‖) ^ α ≤ (2 * ‖x‖) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ = 2 ^ α * ‖x‖ ^ α := Real.mul_rpow zero_le_two (norm_nonneg x)
          _ ≤ 2 ^ α * (1 + ‖x‖ ^ α) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      div_le_div_iff₀ (pos_one_add_norm_rpow x α) (Real.rpow_pos_of_pos (by positivity) α)]
    linarith

/-- Every function in `L_s(E)` (`0 < s`) is locally integrable on `E`. -/
theorem MemWeightedLs.locallyIntegrable {s : ℝ} {g : E → ℝ} (hs : 0 < s)
    (hg : MemWeightedLs s g) : LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα0 : 0 < α := by dsimp only [α]; positivity
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set M : ℝ := 1 + max 1 R ^ α
  have hdom : IntegrableOn (fun x : E ↦ M * ‖g x / (1 + ‖x‖ ^ α)‖) K volume :=
    (hg.integrable_weighted.norm.const_mul M).integrableOn
  refine hdom.mono' hg.aestronglyMeasurable.restrict
    ((ae_restrict_iff' hK.isClosed.measurableSet).mpr (.of_forall fun x hx ↦ ?_))
  have hxR : ‖x‖ ≤ max 1 R :=
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right 1 R)
  have hM : 1 + ‖x‖ ^ α ≤ M := by
    dsimp only [M]
    gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x α),
    ← mul_div_assoc, le_div_iff₀ (pos_one_add_norm_rpow x α), mul_comm |g x|]
  exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)

/-- The zero function belongs to `L_s(E)`. -/
theorem MemWeightedLs.zero (s : ℝ) : MemWeightedLs s (0 : E → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- The zero function belongs to `L_s(E)`. -/
theorem memWeightedLs_zero (s : ℝ) : MemWeightedLs s (0 : E → ℝ) :=
  MemWeightedLs.zero s

/-- Closure of `L_s(E)` under pointwise addition. -/
theorem MemWeightedLs.add {s : ℝ} {f g : E → ℝ} (hf : MemWeightedLs s f)
    (hg : MemWeightedLs s g) : MemWeightedLs s (f + g) :=
  ⟨hf.1.add hg.1, (hf.2.add hg.2).congr (.of_forall fun _ ↦ (add_div _ _ _).symm)⟩

/-- Closure of `L_s(E)` under pointwise negation. -/
theorem MemWeightedLs.neg {s : ℝ} {g : E → ℝ} (hg : MemWeightedLs s g) :
    MemWeightedLs s (-g) :=
  ⟨hg.1.neg, hg.2.neg.congr (.of_forall fun _ ↦ (neg_div _ _).symm)⟩

/-- Closure of `L_s(E)` under pointwise subtraction. -/
theorem MemWeightedLs.sub {s : ℝ} {f g : E → ℝ} (hf : MemWeightedLs s f)
    (hg : MemWeightedLs s g) : MemWeightedLs s (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Closure of `L_s(E)` under scalar multiplication. -/
theorem MemWeightedLs.smul {s : ℝ} (c : ℝ) {g : E → ℝ} (hg : MemWeightedLs s g) :
    MemWeightedLs s (c • g) :=
  ⟨hg.1.const_smul c, (hg.2.const_mul c).congr (.of_forall fun _ ↦ (mul_div_assoc _ _ _).symm)⟩

/-- Closure of `L_s(E)` under pointwise absolute value. -/
theorem MemWeightedLs.abs {s : ℝ} {g : E → ℝ} (hg : MemWeightedLs s g) :
    MemWeightedLs s (fun x ↦ |g x|) :=
  ⟨hg.1.norm, hg.2.norm.congr (.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x _)])⟩

/-- Closure of `L_s(E)` under restriction by a measurable set indicator. -/
theorem MemWeightedLs.indicator {s : ℝ} {A : Set E} (hA : MeasurableSet A) {g : E → ℝ}
    (hg : MemWeightedLs s g) : MemWeightedLs s (A.indicator g) :=
  ⟨hg.1.indicator hA, (hg.2.indicator hA).congr (.of_forall fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx])⟩

/-- Almost-everywhere congruence invariance of `MemWeightedLs`. -/
theorem MemWeightedLs.congr_ae {s : ℝ} {f g : E → ℝ} (hf : MemWeightedLs s f)
    (hfg : f =ᵐ[volume] g) : MemWeightedLs s g :=
  ⟨hf.1.congr hfg, hf.2.congr (hfg.mono fun x hx ↦ by dsimp only; rw [hx])⟩

/-- Every essentially bounded a.e. strongly measurable function belongs to `L_s(E)` (`0 < s`). -/
theorem MemWeightedLs.of_bounded {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {C : ℝ} (hg_bdd : ∀ᵐ x ∂volume, |g x| ≤ C) :
    MemWeightedLs s g := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  refine ⟨hg_meas, ?_⟩
  refine ((integrable_inv_one_add_norm_rpow (E := E) hs).const_mul (max C 0)).mono'
    (aestronglyMeasurable_div_weight hs hg_meas) ?_
  filter_upwards [hg_bdd] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x α)]
  calc |g x| / (1 + ‖x‖ ^ α)
      ≤ max C 0 / (1 + ‖x‖ ^ α) :=
        div_le_div_of_nonneg_right (hx.trans (le_max_left C 0)) (pos_one_add_norm_rpow x α).le
    _ = max C 0 * (1 / (1 + ‖x‖ ^ α)) := by ring

/-- Every `L^p(E)` function (`1 ≤ p ≤ ∞`) belongs to `L_s(E)` for every `0 < s`. -/
theorem memWeightedLs_of_memLp {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : E → ℝ}
    (hg : MemLp g p volume) : MemWeightedLs s g := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hfin : eLpNormEssSup g volume ≠ ⊤ :=
      eLpNorm_exponent_top hg.aestronglyMeasurable ▸ hg.eLpNorm_ne_top
    refine MemWeightedLs.of_bounded hs hg.aestronglyMeasurable
      (C := (eLpNormEssSup g volume).toReal) ?_
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
    rw [Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
  · set q : ℝ := p.toReal
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq1 : 1 ≤ q := by
      simpa [q] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    have hdom : Integrable (fun x : E ↦ 1 / (1 + ‖x‖ ^ α) + ‖g x‖ ^ q) volume :=
      (integrable_inv_one_add_norm_rpow (E := E) hs).add (hg.integrable_norm_rpow hp0 hp_top)
    refine ⟨hg.aestronglyMeasurable,
      hdom.mono' (aestronglyMeasurable_div_weight hs hg.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x α), ← Real.norm_eq_abs]
    have hle_pow : ‖g x‖ ≤ 1 + ‖g x‖ ^ q := by
      by_cases h1 : ‖g x‖ ≤ 1
      · linarith [Real.rpow_nonneg (norm_nonneg (g x)) q]
      · push Not at h1
        have hq : ‖g x‖ ≤ ‖g x‖ ^ q := by
          simpa using Real.rpow_le_rpow_of_exponent_le h1.le hq1
        linarith
    calc ‖g x‖ / (1 + ‖x‖ ^ α)
        ≤ (1 + ‖g x‖ ^ q) / (1 + ‖x‖ ^ α) :=
          div_le_div_of_nonneg_right hle_pow (pos_one_add_norm_rpow x α).le
      _ = 1 / (1 + ‖x‖ ^ α) + ‖g x‖ ^ q / (1 + ‖x‖ ^ α) := add_div _ _ _
      _ ≤ 1 / (1 + ‖x‖ ^ α) + ‖g x‖ ^ q := by
          gcongr
          exact div_le_self (Real.rpow_nonneg (norm_nonneg (g x)) q) (one_le_one_add_norm_rpow x α)

/-- Every constant function belongs to `L_s(E)` (`0 < s`). -/
theorem memWeightedLs_const {s : ℝ} (hs : 0 < s) (c : ℝ) :
    MemWeightedLs (E := E) s (fun _ ↦ c) :=
  MemWeightedLs.of_bounded hs aestronglyMeasurable_const (.of_forall fun _ ↦ le_rfl)

/-- Positive non-vacuity witness: on any nontrivial finite-dimensional space `E`, the constant
function `1` belongs to `L_s(E)` (`0 < s`) but does not belong to `L^2(E)`. -/
theorem exists_memWeightedLs_not_memLp [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    ∃ g : E → ℝ, MemWeightedLs s g ∧ ¬ MemLp g 2 volume := by
  refine ⟨fun _ ↦ 1, memWeightedLs_const hs 1, fun hmem ↦ ?_⟩
  have hint : Integrable (fun _ : E ↦ (1 : ℝ)) volume := by
    simpa using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rcases integrable_const_iff.mp hint with h0 | hfin
  · norm_num at h0
  · exact hfin.measure_univ_lt_top.ne
      (measure_univ_of_isAddLeftInvariant (μ := (volume : Measure E)))

/-- Negative non-vacuity witness: on any nontrivial finite-dimensional space `E`, the growth
function `x ↦ 1 + ‖x‖^{dim E + 2s}` does not belong to `L_s(E)`. -/
theorem not_memWeightedLs_one_add_norm_rpow [Nontrivial E] (s : ℝ) :
    ¬ MemWeightedLs s (fun x : E ↦ 1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  intro hg
  have hint : Integrable (fun _ : E ↦ (1 : ℝ)) volume :=
    hg.integrable_weighted.congr (.of_forall fun x ↦ div_self (pos_one_add_norm_rpow x _).ne')
  rcases integrable_const_iff.mp hint with h0 | hfin
  · norm_num at h0
  · exact hfin.measure_univ_lt_top.ne
      (measure_univ_of_isAddLeftInvariant (μ := (volume : Measure E)))

/-- The weighted `L_s(E)` norm `∫ x, |g x| / (1 + ‖x‖^{dim E + 2s})`. -/
def weightedLsNorm (s : ℝ) (g : E → ℝ) : ℝ :=
  ∫ x : E, |g x| / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))

/-- Definitional formula for `weightedLsNorm`. -/
theorem weightedLsNorm_def (s : ℝ) (g : E → ℝ) :
    weightedLsNorm s g = ∫ x : E, |g x| / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by rfl

/-- Nonnegativity of `weightedLsNorm`. -/
theorem weightedLsNorm_nonneg (s : ℝ) (g : E → ℝ) : 0 ≤ weightedLsNorm s g :=
  integral_nonneg fun x ↦ div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow x _).le

@[simp]
theorem weightedLsNorm_zero (s : ℝ) : weightedLsNorm (E := E) s 0 = 0 := by
  simp [weightedLsNorm_def]

end WeightedTailSpace

section PoissonConstants

/-- Normalization constant `p_{n, s} = Γ(n / 2 + s) / (π^{n / 2} Γ(s))` of the fractional
Poisson kernel on `ℝ^n × (0, ∞)`. -/
def fracPoissonConst (n : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + s) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma s)

/-- Definitional formula for `fracPoissonConst`. -/
theorem fracPoissonConst_def (n : ℕ) (s : ℝ) :
    fracPoissonConst n s =
      Real.Gamma ((n : ℝ) / 2 + s) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma s) := by rfl

/-- For every `n : ℕ` and `0 < s`, `fracPoissonConst n s > 0`. -/
theorem fracPoissonConst_pos (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 < fracPoissonConst n s := by
  rw [fracPoissonConst_def]
  have := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + s by positivity)
  have := Real.Gamma_pos_of_pos hs
  have := Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)
  positivity

/-- Classical 1D half-Laplacian Poisson constant: `p_{1, 2⁻¹} = π⁻¹`. -/
@[simp]
theorem fracPoissonConst_one_half_one : fracPoissonConst 1 (2 : ℝ)⁻¹ = Real.pi⁻¹ := by
  rw [fracPoissonConst_def]
  have htop : (1 : ℝ) / 2 + 2⁻¹ = 1 := by ring
  rw [Nat.cast_one, htop, Real.Gamma_one, ← one_div (2 : ℝ), Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring,
    Real.rpow_one, one_div]

/-- **Gamma-reflection identity for `MeasureTheory.fractionalKernelConst`**: for `n : ℕ` and
`0 < s < 1`, `fractionalKernelConst n (2s) = 4^s Γ(n / 2 + s) / (π^{n / 2} |Γ(-s)|)`. -/
theorem fractionalKernelConst_two_mul_eq_paper_const (n : ℕ) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    MeasureTheory.fractionalKernelConst n (2 * s) =
      4 ^ s * Real.Gamma ((n : ℝ) / 2 + s) / (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) := by
  rw [MeasureTheory.fractionalKernelConst_def]
  have h2pow : 2 * s * (2 : ℝ) ^ (2 * s - 1) = s * 4 ^ s := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s) := by
      have := Real.rpow_add two_pos 1 (2 * s - 1)
      rw [Real.rpow_one] at this; rw [← this]; congr 1; ring
    have h2 : (2 : ℝ) ^ (2 * s) = 4 ^ s := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    calc 2 * s * (2 : ℝ) ^ (2 * s - 1)
        = s * ((2 : ℝ) * (2 : ℝ) ^ (2 * s - 1)) := by ring
      _ = s * 4 ^ s := by rw [h1, h2]
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_neg : Real.Gamma (-s) < 0 := by nlinarith [Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)]
  have habs : Real.Gamma (1 - (2 * s) / 2) = s * |Real.Gamma (-s)| := by
    rw [mul_div_cancel_left₀ s two_ne_zero, abs_of_neg hg_neg, hrec]; ring
  rw [h2pow, habs, show ((n : ℝ) + 2 * s) / 2 = (n : ℝ) / 2 + s by ring]
  field_simp [hs₀.ne']

/-- Exact Caffarelli--Silvestre boundary-flux ratio:
`2 s p_{n, s} / fractionalKernelConst n (2s) = caffarelliSilvestreConst s` for `0 < s < 1`. -/
theorem two_mul_mul_fracPoissonConst_div_fractionalKernelConst (n : ℕ) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    2 * s * fracPoissonConst n s / MeasureTheory.fractionalKernelConst n (2 * s) =
      caffarelliSilvestreConst s := by
  rw [fracPoissonConst_def, MeasureTheory.fractionalKernelConst_def, caffarelliSilvestreConst_def,
    show ((n : ℝ) + 2 * s) / 2 = (n : ℝ) / 2 + s by ring, show 1 - (2 * s) / 2 = 1 - s by ring,
    show (2 : ℝ) ^ (1 - 2 * s) = ((2 : ℝ) ^ (2 * s - 1))⁻¹ by
      rw [show 1 - 2 * s = -(2 * s - 1) by ring, Real.rpow_neg zero_le_two]]
  have hg1 := (Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + s by positivity)).ne'
  have hg2 := (Real.Gamma_pos_of_pos hs₀).ne'
  have hg3 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)).ne'
  have hpi := (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne'
  have h2p := (Real.rpow_pos_of_pos two_pos (2 * s - 1)).ne'
  field_simp [hg1, hg2, hg3, hpi, hs₀.ne', h2p]

end PoissonConstants

section PoissonKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fractional Poisson kernel
`P_y^s(x) = p_{dim E, s} y^{2s} / (‖x‖² + y²)^{(dim E + 2s) / 2}` on `E` for `y > 0`. -/
def fracPoissonKernel (s y : ℝ) (x : E) : ℝ :=
  fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
    (‖x‖ ^ 2 + y ^ 2) ^ (((Module.finrank ℝ E : ℝ) + 2 * s) / 2)

/-- Definitional formula for `fracPoissonKernel`. -/
theorem fracPoissonKernel_def (s y : ℝ) (x : E) :
    fracPoissonKernel s y x =
      fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
        (‖x‖ ^ 2 + y ^ 2) ^ (((Module.finrank ℝ E : ℝ) + 2 * s) / 2) := by rfl

/-- Strict positivity of `fracPoissonKernel s y x` for `0 < s` and `0 < y`. -/
theorem fracPoissonKernel_pos {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (x : E) :
    0 < fracPoissonKernel s y x := by
  rw [fracPoissonKernel_def]
  have := fracPoissonConst_pos (Module.finrank ℝ E) hs
  have : 0 < ‖x‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  positivity

/-- Nonnegativity of `fracPoissonKernel s y x` for `0 < s` and `0 ≤ y`. -/
theorem fracPoissonKernel_nonneg {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (x : E) :
    0 ≤ fracPoissonKernel s y x := by
  rw [fracPoissonKernel_def]
  exact div_nonneg (mul_nonneg (fracPoissonConst_pos (Module.finrank ℝ E) hs).le
    (Real.rpow_nonneg hy _)) (Real.rpow_nonneg (by positivity) _)

@[simp]
theorem fracPoissonKernel_neg (s y : ℝ) (x : E) :
    fracPoissonKernel s y (-x) = fracPoissonKernel s y x := by simp [fracPoissonKernel_def]

/-- Scaling identity: for `y > 0`, `P_y^s(x) = y^{-dim E} P_1^s(y⁻¹ • x)`. -/
theorem fracPoissonKernel_scaling {s y : ℝ} (hy : 0 < y) (x : E) :
    fracPoissonKernel s y x =
      y ^ (-(Module.finrank ℝ E : ℝ)) * fracPoissonKernel s 1 (y⁻¹ • x) := by
  rw [fracPoissonKernel_def, fracPoissonKernel_def]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hnorm : ‖y⁻¹ • x‖ ^ 2 + 1 ^ 2 = y ^ (-(2 : ℝ)) * (‖x‖ ^ 2 + y ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy), mul_pow, one_pow,
      Real.rpow_neg hy.le, Real.rpow_two, inv_pow]
    field_simp [hy.ne']
  have hexp : -(2 : ℝ) * ((n + 2 * s) / 2) = -n - 2 * s := by ring
  have hden_pos : 0 < (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2) :=
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)) _
  have hy_pow : y ^ (-n) / y ^ (-n - 2 * s) = y ^ (2 * s) := by
    rw [← Real.rpow_sub hy, show -n - (-n - 2 * s) = 2 * s by ring]
  rw [hnorm, Real.one_rpow, mul_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le, hexp]
  calc fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
        (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2)
      = fracPoissonConst (Module.finrank ℝ E) s * (y ^ (-n) / y ^ (-n - 2 * s)) /
          (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2) := by rw [hy_pow]
    _ = y ^ (-n) * (fracPoissonConst (Module.finrank ℝ E) s /
          (y ^ (-n - 2 * s) * (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2))) := by
          field_simp [(Real.rpow_pos_of_pos hy _).ne', hden_pos.ne']

/-- Pointwise upper bound `P_y^s(x) ≤ p_{n, s} y^{-n}` for `0 < s` and `0 < y`. -/
theorem fracPoissonKernel_le_const {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (x : E) :
    fracPoissonKernel s y x ≤
      fracPoissonConst (Module.finrank ℝ E) s * y ^ (-(Module.finrank ℝ E : ℝ)) := by
  rw [fracPoissonKernel_def]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hc := (fracPoissonConst_pos (Module.finrank ℝ E) hs).le
  have hden : (y ^ 2) ^ ((n + 2 * s) / 2) ≤ (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2) :=
    Real.rpow_le_rpow (sq_pos_of_pos hy).le (by linarith [sq_nonneg ‖x‖]) (by positivity)
  have hy_pow : (y ^ 2) ^ ((n + 2 * s) / 2) = y ^ (n + 2 * s) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]
    congr 1; ring
  calc fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
        (‖x‖ ^ 2 + y ^ 2) ^ ((n + 2 * s) / 2)
      ≤ fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) / (y ^ 2) ^ ((n + 2 * s) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = fracPoissonConst (Module.finrank ℝ E) s * (y ^ (2 * s) / y ^ (n + 2 * s)) := by
        rw [hy_pow, mul_div_assoc]
    _ = fracPoissonConst (Module.finrank ℝ E) s * y ^ (-n) := by
        rw [← Real.rpow_sub hy, show 2 * s - (n + 2 * s) = -n by ring]

/-- Continuity of `x ↦ fracPoissonKernel s y x` for `y > 0`. -/
theorem continuous_fracPoissonKernel (s : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fracPoissonKernel (E := E) s y) := by
  rw [funext (fracPoissonKernel_def s y)]
  refine continuous_const.div ?_ fun x ↦ ?_
  · exact ((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne'
  · exact (Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)) _).ne'

/-- Pointwise tail bound: when `‖z‖ ≥ 1` and `‖z‖ ≥ 2 ‖x‖`, for `0 < s` and `0 < y`,
`P_y^s(x - z) ≤ 2 · 2^{n + 2s} p_{n, s} y^{2s} / (1 + ‖z‖^{n + 2s})`. -/
theorem fracPoissonKernel_sub_le_tail {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {x z : E}
    (hz1 : 1 ≤ ‖z‖) (hzx : 2 * ‖x‖ ≤ ‖z‖) :
    fracPoissonKernel s y (x - z) ≤
      2 * 2 ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
        y ^ (2 * s) / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  rw [fracPoissonKernel_def]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n + 2 * s
  have hα0 : 0 < α := by dsimp only [α, n]; positivity
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hdiff : ‖z‖ / 2 ≤ ‖x - z‖ := by
    have htri : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by
      have := norm_sub_norm_le z x
      rwa [norm_sub_rev] at this
    linarith
  have hsq : (‖z‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := by
    have h1 : (‖z‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - z)]) hdiff
    linarith [sq_nonneg y]
  have hrpow : ((‖z‖ / 2) ^ 2) ^ (α / 2) ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow (by positivity) hsq (by positivity)
  have hsimp : ((‖z‖ / 2) ^ 2) ^ (α / 2) = ‖z‖ ^ α / 2 ^ α := by
    rw [← Real.rpow_natCast (‖z‖ / 2) 2, ← Real.rpow_mul (by positivity),
      show (2 : ℕ) * (α / 2) = α by push_cast; ring, Real.div_rpow (norm_nonneg z) zero_le_two]
  have h1add : 1 + ‖z‖ ^ α ≤ 2 * ‖z‖ ^ α := by
    have hge1 : 1 ≤ ‖z‖ ^ α := Real.one_le_rpow hz1 hα0.le
    linarith
  have hc_nn : 0 ≤ fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) :=
    mul_nonneg (fracPoissonConst_pos (Module.finrank ℝ E) hs).le (Real.rpow_nonneg hy.le _)
  calc fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
        (‖x - z‖ ^ 2 + y ^ 2) ^ (α / 2)
      ≤ fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) / (‖z‖ ^ α / 2 ^ α) := by
        rw [← hsimp]
        exact div_le_div_of_nonneg_left hc_nn (by positivity) hrpow
    _ = 2 ^ α * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) / ‖z‖ ^ α := by
        field_simp [(Real.rpow_pos_of_pos two_pos α).ne', (Real.rpow_pos_of_pos hz_pos α).ne']
    _ ≤ 2 * 2 ^ α * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) /
          (1 + ‖z‖ ^ α) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hz_pos α) (pos_one_add_norm_rpow z α)]
        set B : ℝ := 2 ^ α * (fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s))
        have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg zero_le_two α) hc_nn
        calc 2 ^ α * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) * (1 + ‖z‖ ^ α)
            = B * (1 + ‖z‖ ^ α) := by dsimp only [B]; ring
          _ ≤ B * (2 * ‖z‖ ^ α) := mul_le_mul_of_nonneg_left h1add hB
          _ = 2 * 2 ^ α * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) * ‖z‖ ^ α := by
              dsimp only [B]; ring

private theorem norm_fracPoissonKernel_mul_compl_le {s y r : ℝ} (hs : 0 < s) (hy : 0 < y)
    (g : E → ℝ) {x : E} (hx : x ∈ ball (0 : E) r) (z : E) :
    ‖fracPoissonKernel s y (x - z) * (closedBall (0 : E) (max 1 (2 * r)))ᶜ.indicator g z‖ ≤
      (2 * 2 ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
        y ^ (2 * s)) * (|g z| / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := by
  set R : ℝ := max 1 (2 * r)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  by_cases hzA : z ∈ closedBall (0 : E) R
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hzA), mul_zero, norm_zero]
    have := fracPoissonConst_pos (Module.finrank ℝ E) hs
    have := pos_one_add_norm_rpow z (n + 2 * s)
    positivity
  · rw [indicator_of_mem (mem_compl hzA), norm_mul,
      Real.norm_of_nonneg (fracPoissonKernel_nonneg hs hy.le _), Real.norm_eq_abs]
    have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hzA
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 * r)).trans hzR.le
    have hxr : ‖x‖ < r := mem_ball_zero_iff.mp hx
    have hzx : 2 * ‖x‖ ≤ ‖z‖ := by linarith [le_max_right 1 (2 * r)]
    calc fracPoissonKernel s y (x - z) * |g z|
        ≤ (2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
            y ^ (2 * s) / (1 + ‖z‖ ^ (n + 2 * s))) * |g z| :=
          mul_le_mul_of_nonneg_right (fracPoissonKernel_sub_le_tail hs hy hz1 hzx) (abs_nonneg _)
      _ = (2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
            y ^ (2 * s)) * (|g z| / (1 + ‖z‖ ^ (n + 2 * s))) := by ring

end PoissonKernelBasic

section NormalizationAndGagliardo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `fracPoissonKernel s y` on `E` for `0 < s` and `0 < y`. -/
theorem integrable_fracPoissonKernel {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    Integrable (fracPoissonKernel (E := E) s y) volume := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hcont := continuous_fracPoissonKernel (E := E) s hy
  have hball : IntegrableOn (fracPoissonKernel (E := E) s y) (closedBall 0 1) volume :=
    hcont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall (0 : E) 1)
  have hcompl : IntegrableOn (fracPoissonKernel (E := E) s y) (closedBall (0 : E) 1)ᶜ volume := by
    set C : ℝ :=
      2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s)
    have hdom : IntegrableOn (fun x : E ↦ C * (1 / (1 + ‖x‖ ^ (n + 2 * s))))
        (closedBall (0 : E) 1)ᶜ volume :=
      ((integrable_inv_one_add_norm_rpow (E := E) hs).const_mul C).integrableOn
    refine hdom.mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet).mpr
        (.of_forall fun z hz ↦ ?_))
    have hz1 : 1 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [Real.norm_of_nonneg (fracPoissonKernel_nonneg hs hy.le z)]
    have htail := fracPoissonKernel_sub_le_tail hs hy (x := (0 : E)) hz1.le
      (by simp [hz1.le.trans' zero_le_one])
    simpa only [zero_sub, fracPoissonKernel_neg, C, mul_one_div] using htail
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
  exact hball.union hcompl

private theorem integrable_rexp_neg_mul_sq_norm {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Real.exp (-t * ‖x‖ ^ 2)) volume := by
  by_contra h
  have h0 : ∫ x : E, Real.exp (-t * ‖x‖ ^ 2) = 0 := integral_undef h
  have hval := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) ht
  have hpos : 0 < (Real.pi / t) ^ (Module.finrank ℝ E / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _
  linarith

/-- **Exact mass-one normalization of the fractional Poisson kernel**: for every `0 < s` and
`0 < y`, `∫ x : E, fracPoissonKernel s y x = 1`. -/
theorem integral_fracPoissonKernel {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    ∫ x : E, fracPoissonKernel (E := E) s y x = 1 := by
  set n : ℕ := Module.finrank ℝ E
  set β : ℝ := (n : ℝ) / 2 + s
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hint := integrable_fracPoissonKernel (E := E) hs hy
  have hint_k : Integrable (fun x : E ↦ ((‖x‖ ^ 2 + y ^ 2) ^ β)⁻¹) volume := by
    have hc_ne : fracPoissonConst n s * y ^ (2 * s) ≠ 0 :=
      mul_ne_zero (fracPoissonConst_pos n hs).ne' (Real.rpow_pos_of_pos hy _).ne'
    refine (hint.const_mul (fracPoissonConst n s * y ^ (2 * s))⁻¹).congr (.of_forall fun x ↦ ?_)
    dsimp only [fracPoissonKernel, n, β]
    rw [show ((Module.finrank ℝ E : ℝ) + 2 * s) / 2 = (Module.finrank ℝ E : ℝ) / 2 + s by ring,
      div_eq_mul_inv, inv_mul_cancel_left₀ hc_ne]
  have hpt1 : ∀ x : E, ENNReal.ofReal (((‖x‖ ^ 2 + y ^ 2) ^ β)⁻¹) =
      ENNReal.ofReal ((Real.Gamma β)⁻¹) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (β - 1) *
          Real.exp (-((‖x‖ ^ 2 + y ^ 2) * t))) := fun x ↦ by
    have hr : 0 < ‖x‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
    have hint_t := integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hr
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; positivity),
      ← ENNReal.ofReal_mul (by positivity),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hr, one_div, Real.inv_rpow hr.le]
    congr 1
    field_simp [(Real.Gamma_pos_of_pos hβ).ne']
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (x : E) (t : ℝ) ↦
        ENNReal.ofReal (t ^ (β - 1) * Real.exp (-((‖x‖ ^ 2 + y ^ 2) * t))))
      (volume.prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_snd.pow_const _).mul
      (Real.measurable_exp.comp
        (((measurable_fst.norm.pow_const 2).add measurable_const).mul measurable_snd).neg)
  have hinner_x : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ x : E, ENNReal.ofReal (t ^ (β - 1) * Real.exp (-((‖x‖ ^ 2 + y ^ 2) * t)))) =
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
          (t ^ (s - 1) * Real.exp (-(y ^ 2 * t)))) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hsplit : ∀ x : E,
        ENNReal.ofReal (t ^ (β - 1) * Real.exp (-((‖x‖ ^ 2 + y ^ 2) * t))) =
          ENNReal.ofReal (t ^ (β - 1) * Real.exp (-(y ^ 2 * t))) *
            ENNReal.ofReal (Real.exp (-t * ‖x‖ ^ 2)) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      congr 3; ring
    simp_rw [hsplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_rexp_neg_mul_sq_norm ht0)
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) ht0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow Real.pi_pos.le ht0.le]
    have ht_pow : t ^ (β - 1) / t ^ ((n : ℝ) / 2) = t ^ (s - 1) := by
      rw [← Real.rpow_sub ht0]
      congr 1; dsimp only [β]; ring
    calc t ^ (β - 1) * Real.exp (-(y ^ 2 * t)) * (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2))
        = Real.pi ^ ((n : ℝ) / 2) * ((t ^ (β - 1) / t ^ ((n : ℝ) / 2)) *
            Real.exp (-(y ^ 2 * t))) := by ring
      _ = Real.pi ^ ((n : ℝ) / 2) * (t ^ (s - 1) * Real.exp (-(y ^ 2 * t))) := by rw [ht_pow]
  have hlin_eq : ENNReal.ofReal (∫ x : E, ((‖x‖ ^ 2 + y ^ 2) ^ β)⁻¹) =
      ENNReal.ofReal ((Real.Gamma β)⁻¹ * Real.pi ^ ((n : ℝ) / 2) *
        (1 / y ^ 2) ^ s * Real.Gamma s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ by positivity)]
    simp_rw [hpt1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas_prod,
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner_x t ht]
    have hint_s := integrableOn_rpow_mul_exp_neg_mul_Ioi hs (sq_pos_of_pos hy)
    have hpull : ∀ t : ℝ, ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) *
        (t ^ (s - 1) * Real.exp (-(y ^ 2 * t)))) =
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) *
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(y ^ 2 * t))) := fun t ↦
      ENNReal.ofReal_mul (by positivity)
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := ht; positivity),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs (sq_pos_of_pos hy),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hk_val : ∫ x : E, ((‖x‖ ^ 2 + y ^ 2) ^ β)⁻¹ =
      (Real.Gamma β)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (1 / y ^ 2) ^ s * Real.Gamma s :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity) (by positivity)).mp
      hlin_eq
  have hrewrite : (fun x : E ↦ fracPoissonKernel s y x) =
      fun x : E ↦ (fracPoissonConst n s * y ^ (2 * s)) * ((‖x‖ ^ 2 + y ^ 2) ^ β)⁻¹ := by
    ext x
    dsimp only [fracPoissonKernel, n, β]
    rw [show ((Module.finrank ℝ E : ℝ) + 2 * s) / 2 = (Module.finrank ℝ E : ℝ) / 2 + s by ring,
      div_eq_mul_inv]
  rw [hrewrite, integral_const_mul, hk_val, fracPoissonConst_def]
  have hy_inv : (1 / y ^ 2) ^ s = (y ^ (2 * s))⁻¹ := by
    rw [one_div, Real.inv_rpow (sq_nonneg y), ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]
    push_cast; rfl
  have hgβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hgs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hyp : y ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [hy_inv]
  dsimp only [β] at hgβ ⊢
  field_simp [hgβ, hgs, hpi, hyp]

/-- Gaussian oscillatory integral along a unit vector `e : E`:
`∫ h, exp(-t ‖h‖²) (4 sin²(π ⟪h, e⟫)) = 2 (π / t)^{n / 2} (1 - exp(-π² / t))`. -/
private theorem integral_rexp_mul_four_sin_sq {t : ℝ} (ht : 0 < t) {e : E} (he : ‖e‖ = 1) :
    (∫ h : E, Real.exp (-t * ‖h‖ ^ 2) * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) =
      2 * (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (1 - Real.exp (-Real.pi ^ 2 / t)) := by
  have hint_g := integrable_rexp_neg_mul_sq_norm (E := E) ht
  have hint_c : Integrable
      (fun v : E ↦ Complex.exp (↑(-2 * Real.pi * ⟪v, e⟫_ℝ) * Complex.I) •
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) volume := by
    refine hint_g.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ ?_)
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcast : -(t : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-t * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_exp, Complex.ofReal_re]
  have hfour := fourier_gaussian_innerProductSpace (V := E) (b := (t : ℂ))
    (by simpa using ht) e
  rw [Real.fourier_eq'] at hfour
  have hre := congrArg Complex.reCLM hfour
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  have hlhs : (∫ v : E, Complex.reCLM
      (Complex.exp (↑(-2 * Real.pi * ⟪v, e⟫_ℝ) * Complex.I) •
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2))) =
      ∫ v : E, Real.exp (-t * ‖v‖ ^ 2) * Real.cos (2 * Real.pi * ⟪v, e⟫_ℝ) := by
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [Complex.reCLM_apply]
    have hcast : -(t : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-t * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [smul_eq_mul, hcast, ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, show -2 * Real.pi * ⟪v, e⟫_ℝ = -(2 * Real.pi * ⟪v, e⟫_ℝ) by ring,
      Real.cos_neg]
  have hrhs : Complex.reCLM
      ((Real.pi / (t : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖e‖ : ℂ) ^ 2 / (t : ℂ))) =
      (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi ^ 2 / t) := by
    rw [he]
    have h1 : (Real.pi / (t : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) =
        (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
      push_cast; rfl
    have h2 : Complex.exp (-(Real.pi : ℂ) ^ 2 * ((1 : ℝ) : ℂ) ^ 2 / (t : ℂ)) =
        ((Real.exp (-Real.pi ^ 2 / t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have hint_cos : Integrable
      (fun h : E ↦ Real.exp (-t * ‖h‖ ^ 2) * Real.cos (2 * Real.pi * ⟪h, e⟫_ℝ)) volume := by
    refine hint_g.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun h ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have htrig : ∀ h : E,
      Real.exp (-t * ‖h‖ ^ 2) * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2) =
        2 * (Real.exp (-t * ‖h‖ ^ 2) -
          Real.exp (-t * ‖h‖ ^ 2) * Real.cos (2 * Real.pi * ⟪h, e⟫_ℝ)) := fun h ↦ by
    have hcos : Real.cos (2 * Real.pi * ⟪h, e⟫_ℝ) =
        1 - 2 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2 := by
      rw [show 2 * Real.pi * ⟪h, e⟫_ℝ = 2 * (Real.pi * ⟪h, e⟫_ℝ) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * ⟪h, e⟫_ℝ)]
    rw [hcos]; ring
  simp_rw [htrig]
  rw [integral_const_mul, integral_sub hint_g hint_cos,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) ht, hre]
  ring

/-- One-dimensional subordination integral: for `0 < s < 1` and `a > 0`,
`∫ t in (0, ∞), t^{s - 1} (1 - exp(-a / t)) = (a^s / s) Γ(1 - s)`. -/
private theorem lintegral_rpow_one_sub_exp_div {s a : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : 0 < a) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * (1 - Real.exp (-a / t)))) =
      ENNReal.ofReal (a ^ s / s * Real.Gamma (1 - s)) := by
  have h1sub : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (s - 1) * (1 - Real.exp (-a / t))) =
        ∫⁻ τ in Ioi (0 : ℝ),
          ENNReal.ofReal ((Ioo 0 (a / t)).indicator
            (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hat : 0 < a / t := div_pos ha ht0
    have hint_exp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Ioo 0 (a / t)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have heval : ∫ τ in Ioo 0 (a / t), Real.exp (-τ) = 1 - Real.exp (-a / t) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le,
        intervalIntegral.integral_comp_neg, integral_exp]
      simp [neg_div]
    have hind_int : IntegrableOn
        (fun τ : ℝ ↦ (Ioo 0 (a / t)).indicator (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ)
        (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      exact hint_exp.const_mul (t ^ (s - 1))
    rw [← ofReal_integral_eq_lintegral_ofReal hind_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
        by_cases hτ : τ ∈ Ioo 0 (a / t)
        · simp only [indicator_of_mem hτ]; positivity
        · simp [hτ])]
    have hset : ∫ τ in Ioi 0,
        (Ioo 0 (a / t)).indicator (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ =
        ∫ τ in Ioo 0 (a / t), t ^ (s - 1) * Real.exp (-τ) := by
      rw [← integral_indicator measurableSet_Ioo]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦
        indicator_of_notMem (s := Ioo 0 (a / t)) (fun hm ↦ hτ hm.1) _
    rw [hset, integral_const_mul, heval]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h1sub t ht]
  have hmeas : AEMeasurable
      (Function.uncurry fun t τ : ℝ ↦
        ENNReal.ofReal ((Ioo 0 (a / t)).indicator (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 (a / p.1)} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (measurableSet_lt measurable_snd (measurable_const.div measurable_fst))
    refine Measurable.ite hset_meas ?_ measurable_const
    exact (measurable_fst.pow_const _).mul (Real.measurable_exp.comp measurable_snd.neg)
  rw [lintegral_lintegral_swap hmeas]
  have hinner_t : ∀ τ ∈ Ioi (0 : ℝ),
      (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((Ioo 0 (a / t)).indicator (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ)) =
        ENNReal.ofReal (a ^ s / s * (Real.exp (-τ) * τ ^ ((1 - s) - 1))) := fun τ hτ ↦ by
    have hτ0 : 0 < τ := hτ
    have haτ : 0 < a / τ := div_pos ha hτ0
    have hswap_ind : ∀ t ∈ Ioi (0 : ℝ),
        (Ioo 0 (a / t)).indicator (fun τ ↦ t ^ (s - 1) * Real.exp (-τ)) τ =
          (Ioo 0 (a / τ)).indicator (fun t ↦ t ^ (s - 1) * Real.exp (-τ)) t := fun t ht ↦ by
      have ht0 : 0 < t := ht
      have hiff : τ ∈ Ioo 0 (a / t) ↔ t ∈ Ioo 0 (a / τ) := by
        simp only [mem_Ioo, hτ0, ht0, true_and, lt_div_iff₀ ht0, lt_div_iff₀ hτ0, mul_comm]
      by_cases h1 : τ ∈ Ioo 0 (a / t)
      · rw [indicator_of_mem h1, indicator_of_mem (hiff.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (hiff.not.mp h1)]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      congrArg ENNReal.ofReal (hswap_ind t ht)]
    have hrpow_ioo : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioo 0 (a / τ)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le haτ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hind_int : IntegrableOn
        (fun t : ℝ ↦ (Ioo 0 (a / τ)).indicator (fun t ↦ t ^ (s - 1) * Real.exp (-τ)) t)
        (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      exact hrpow_ioo.mul_const (Real.exp (-τ))
    rw [← ofReal_integral_eq_lintegral_ofReal hind_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        by_cases hm : t ∈ Ioo 0 (a / τ)
        · have ht0 : 0 < t := hm.1
          simp only [indicator_of_mem hm]; positivity
        · simp [hm])]
    have hset : ∫ t in Ioi 0,
        (Ioo 0 (a / τ)).indicator (fun t ↦ t ^ (s - 1) * Real.exp (-τ)) t =
        (∫ t in (0 : ℝ)..(a / τ), t ^ (s - 1)) * Real.exp (-τ) := by
      have h2 : ∫ t in Ioi 0,
          (Ioo 0 (a / τ)).indicator (fun t ↦ t ^ (s - 1) * Real.exp (-τ)) t =
          ∫ t, (Ioo 0 (a / τ)).indicator (fun t ↦ t ^ (s - 1) * Real.exp (-τ)) t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          indicator_of_notMem (s := Ioo 0 (a / τ)) (fun hm ↦ ht hm.1) _
      rw [h2, integral_indicator measurableSet_Ioo, integral_mul_const,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haτ.le]
    rw [hset, integral_rpow (Or.inl (by linarith))]
    congr 1
    rw [show s - 1 + 1 = s by ring, Real.zero_rpow hs₀.ne', sub_zero,
      Real.div_rpow ha.le hτ0.le, show (1 - s) - 1 = -s by ring, Real.rpow_neg hτ0.le]
    field_simp [hs₀.ne', (Real.rpow_pos_of_pos hτ0 s).ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ hinner_t τ hτ]
  have hpull : ∀ τ : ℝ,
      ENNReal.ofReal (a ^ s / s * (Real.exp (-τ) * τ ^ ((1 - s) - 1))) =
        ENNReal.ofReal (a ^ s / s) * ENNReal.ofReal (Real.exp (-τ) * τ ^ ((1 - s) - 1)) :=
    fun τ ↦ ENNReal.ofReal_mul (by positivity)
  simp_rw [hpull]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent (sub_pos.mpr hs₁))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
        have hτ0 : 0 < τ := hτ; positivity),
    ← Real.Gamma_eq_integral (sub_pos.mpr hs₁), ← ENNReal.ofReal_mul (by positivity)]

/-- **Exact evaluation of the Fourier--Gagliardo proportionality constant**: for any nontrivial
finite-dimensional real inner product space `E` and `0 < s < 1`,
`gagliardoConst E s = ENNReal.ofReal (2 / MeasureTheory.fractionalKernelConst (dim E) (2s))`. -/
theorem gagliardoConst_eq_two_div_fractionalKernelConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    gagliardoConst E s =
      ENNReal.ofReal (2 / MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  set e : E := ‖x₀‖⁻¹ • x₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  rw [gagliardoConst_eq he]
  set n : ℕ := Module.finrank ℝ E
  set β : ℝ := (n : ℝ) / 2 + s
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  have hsub_ae : (∫⁻ h : E, ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) *
      ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) =
      ENNReal.ofReal ((Real.Gamma β)⁻¹) *
        ∫⁻ h : E, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
            (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
    dsimp only
    have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hsq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos hnp
    have hrpow_eq : ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) = ENNReal.ofReal (((‖h‖ ^ 2) ^ β)⁻¹) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnp]
      congr 1
      rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul hnp.le, ← Real.rpow_neg hnp.le]
      congr 1; dsimp only [β]; push_cast; ring
    rw [hrpow_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hint_t := integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hsq
    have hconv : (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
        (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) =
        fun t : ℝ ↦ (t ^ (β - 1) * Real.exp (-(‖h‖ ^ 2 * t))) *
          (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2) := by
      ext t
      rw [show -t * ‖h‖ ^ 2 = -(‖h‖ ^ 2 * t) by ring]
    have hsub_h : ((‖h‖ ^ 2) ^ β)⁻¹ * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2) =
        (Real.Gamma β)⁻¹ * ∫ t in Ioi (0 : ℝ),
          t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2) := by
      rw [hconv, integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hsq,
        one_div, Real.inv_rpow hsq.le]
      field_simp [(Real.Gamma_pos_of_pos hβ).ne']
    have hint_prod : IntegrableOn
        (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
          (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) (Ioi 0) := by
      rw [hconv]
      exact hint_t.mul_const _
    rw [hsub_h, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_prod
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := ht; positivity)]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (h : E) (t : ℝ) ↦
        ENNReal.ofReal (t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
          (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)))
      (volume.prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hm1 : Measurable fun p : E × ℝ ↦ p.2 ^ (β - 1) := measurable_snd.pow_const _
    have hm2 : Measurable fun p : E × ℝ ↦ Real.exp (-p.2 * ‖p.1‖ ^ 2) :=
      Real.measurable_exp.comp (measurable_snd.neg.mul (measurable_fst.norm.pow_const 2))
    have hm3 : Measurable fun p : E × ℝ ↦ 4 * Real.sin (Real.pi * ⟪p.1, e⟫_ℝ) ^ 2 := by
      have hc : Continuous fun x : E ↦ 4 * Real.sin (Real.pi * ⟪x, e⟫_ℝ) ^ 2 := by fun_prop
      exact hc.measurable.comp measurable_fst
    exact (hm1.mul hm2).mul hm3
  have hinner_h : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ h : E, ENNReal.ofReal (t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
          (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2))) =
        ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2)) *
          ENNReal.ofReal (t ^ (s - 1) * (1 - Real.exp (-Real.pi ^ 2 / t))) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hpull : ∀ h : E,
        ENNReal.ofReal (t ^ (β - 1) * Real.exp (-t * ‖h‖ ^ 2) *
            (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) =
          ENNReal.ofReal (t ^ (β - 1)) *
            ENNReal.ofReal (Real.exp (-t * ‖h‖ ^ 2) *
              (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) := fun h ↦ by
      rw [mul_assoc]
      exact ENNReal.ofReal_mul (by positivity)
    simp_rw [hpull]
    have hint_sin : Integrable
        (fun h : E ↦ Real.exp (-t * ‖h‖ ^ 2) * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2))
        volume := by
      refine ((integrable_rexp_neg_mul_sq_norm (E := E) ht0).const_mul 4).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun h ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc Real.exp (-t * ‖h‖ ^ 2) * (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)
          ≤ Real.exp (-t * ‖h‖ ^ 2) * (4 * 1) := by gcongr; exact Real.sin_sq_le_one _
        _ = 4 * Real.exp (-t * ‖h‖ ^ 2) := by ring
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint_sin (.of_forall fun _ ↦ by positivity),
      integral_rexp_mul_four_sin_sq ht0 he]
    have hexp_le : Real.exp (-Real.pi ^ 2 / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) ht0.le)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow Real.pi_pos.le ht0.le]
    have ht_pow : t ^ (β - 1) / t ^ ((n : ℝ) / 2) = t ^ (s - 1) := by
      rw [← Real.rpow_sub ht0]
      congr 1; dsimp only [β]; ring
    calc t ^ (β - 1) * (2 * (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2)) *
          (1 - Real.exp (-Real.pi ^ 2 / t)))
        = 2 * Real.pi ^ ((n : ℝ) / 2) *
            ((t ^ (β - 1) / t ^ ((n : ℝ) / 2)) * (1 - Real.exp (-Real.pi ^ 2 / t))) := by ring
      _ = 2 * Real.pi ^ ((n : ℝ) / 2) * (t ^ (s - 1) * (1 - Real.exp (-Real.pi ^ 2 / t))) := by
            rw [ht_pow]
  change ENNReal.ofReal ((2 * Real.pi) ^ (-(2 * s))) *
      (∫⁻ h : E, ‖h‖ₑ ^ (-((n : ℝ) + 2 * s)) *
        ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, e⟫_ℝ) ^ 2)) = _
  rw [hsub_ae, lintegral_lintegral_swap hmeas_prod,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner_h t ht,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_one_sub_exp_div hs₀ hs₁ (sq_pos_of_pos Real.pi_pos),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [MeasureTheory.fractionalKernelConst_def]
  have hpi2 : (Real.pi ^ 2) ^ s = Real.pi ^ (2 * s) := by
    rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le]
    push_cast; rfl
  have h2pi : (2 * Real.pi) ^ (-(2 * s)) * Real.pi ^ (2 * s) = 2 ^ (-(2 * s)) := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le, mul_assoc,
      ← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have harg : ((n : ℝ) + 2 * s) / 2 = β := by dsimp only [β]; ring
  have hhalf : 1 - (2 * s) / 2 = 1 - s := by ring
  have hgβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hg1 : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)).ne'
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hs_ne : s ≠ 0 := hs₀.ne'
  have h2p_ne : (2 : ℝ) ^ (2 * s - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [hpi2, harg, hhalf]
  field_simp [hgβ, hg1, hpi, hs_ne, h2p_ne]
  calc 2 * (2 * Real.pi) ^ (-(2 * s)) * Real.pi ^ (2 * s) * (2 : ℝ) ^ (2 * s - 1)
      = ((2 * Real.pi) ^ (-(2 * s)) * Real.pi ^ (2 * s)) *
          ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * s - 1)) := by rw [Real.rpow_one]; ring
    _ = 1 := by
          rw [h2pi, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          norm_num

end NormalizationAndGagliardo

section PoissonExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Caffarelli--Silvestre fractional Poisson convolution extension
`U(x, y) = (P_y^s * g)(x) = ∫ z : E, fracPoissonKernel s y (x - z) * g z`. -/
def csPoissonExtension (s : ℝ) (g : E → ℝ) (x : E) (y : ℝ) : ℝ :=
  ∫ z : E, fracPoissonKernel s y (x - z) * g z

/-- Definitional formula for `csPoissonExtension`. -/
theorem csPoissonExtension_def (s : ℝ) (g : E → ℝ) (x : E) (y : ℝ) :
    csPoissonExtension s g x y = ∫ z : E, fracPoissonKernel s y (x - z) * g z := by
  rfl

@[simp]
theorem csPoissonExtension_zero (s : ℝ) (x : E) (y : ℝ) :
    csPoissonExtension s (0 : E → ℝ) x y = 0 := by
  simp [csPoissonExtension_def]

/-- Almost-everywhere congruence invariance of `csPoissonExtension`. -/
theorem csPoissonExtension_congr_ae {s : ℝ} {f g : E → ℝ} (hfg : f =ᵐ[volume] g) (x : E)
    (y : ℝ) : csPoissonExtension s f x y = csPoissonExtension s g x y := by
  rw [csPoissonExtension_def, csPoissonExtension_def]
  exact integral_congr_ae (hfg.mono fun z hz ↦ by dsimp only; rw [hz])

/-- For every `0 < s`, `0 < y`, `g ∈ L_s(E)`, and `x : E`, the convolution integrand
`z ↦ fracPoissonKernel s y (x - z) * g z` is Lebesgue integrable on `E`. -/
theorem integrable_fracPoissonKernel_mul {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : MemWeightedLs s g) (x : E) :
    Integrable (fun z : E ↦ fracPoissonKernel s y (x - z) * g z) volume := by
  set R : ℝ := max 1 (2 * ‖x‖)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hmeas : AEStronglyMeasurable (fun z : E ↦ fracPoissonKernel s y (x - z) * g z) volume :=
    ((continuous_fracPoissonKernel s hy).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hball : IntegrableOn (fun z : E ↦ fracPoissonKernel s y (x - z) * g z)
      (closedBall 0 R) volume := by
    have hg_loc := (hg.locallyIntegrable hs).integrableOn_isCompact (isCompact_closedBall (0 : E) R)
    refine (hg_loc.norm.const_mul
      (fracPoissonConst (Module.finrank ℝ E) s * y ^ (-n))).mono' hmeas.restrict ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (fracPoissonKernel_nonneg hs hy.le _)]
    exact mul_le_mul_of_nonneg_right (fracPoissonKernel_le_const hs hy _) (norm_nonneg _)
  have hcompl : IntegrableOn (fun z : E ↦ fracPoissonKernel s y (x - z) * g z)
      (closedBall (0 : E) R)ᶜ volume := by
    set C : ℝ := 2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s)
    refine ((hg.integrable_weighted.norm.const_mul C).integrableOn).mono' hmeas.restrict
      ((ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet).mpr
        (.of_forall fun z hz ↦ ?_))
    have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 * ‖x‖)).trans hzR.le
    have hzx : 2 * ‖x‖ ≤ ‖z‖ := (le_max_right 1 (2 * ‖x‖)).trans hzR.le
    rw [norm_mul, Real.norm_of_nonneg (fracPoissonKernel_nonneg hs hy.le _),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow z _)]
    calc fracPoissonKernel s y (x - z) * |g z|
        ≤ (C / (1 + ‖z‖ ^ (n + 2 * s))) * |g z| :=
          mul_le_mul_of_nonneg_right (fracPoissonKernel_sub_le_tail hs hy hz1 hzx) (abs_nonneg _)
      _ = C * (|g z| / (1 + ‖z‖ ^ (n + 2 * s))) := by ring
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R)]
  exact hball.union hcompl

/-- Additivity of `csPoissonExtension` on `L_s(E)` (`0 < s`, `0 < y`). -/
theorem csPoissonExtension_add {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {f g : E → ℝ}
    (hf : MemWeightedLs s f) (hg : MemWeightedLs s g) (x : E) :
    csPoissonExtension s (f + g) x y =
      csPoissonExtension s f x y + csPoissonExtension s g x y := by
  rw [csPoissonExtension_def, csPoissonExtension_def, csPoissonExtension_def,
    ← integral_add (integrable_fracPoissonKernel_mul hs hy hf x)
      (integrable_fracPoissonKernel_mul hs hy hg x)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

private theorem integrable_csPoissonExtension_of_integrable {s y : ℝ} (hs : 0 < s) (hy : 0 < y)
    {h : E → ℝ} (hh : Integrable h volume) :
    Integrable (fun x : E ↦ csPoissonExtension s h x y) volume := by
  have hp_prod : Integrable (Function.uncurry fun x w : E ↦
      fracPoissonKernel s y w * h (x - w)) (volume.prod volume) := by
    have hprod0 : Integrable (fun p : E × E ↦ h p.1 * fracPoissonKernel s y p.2)
        (volume.prod volume) := hh.mul_prod (integrable_fracPoissonKernel hs hy)
    exact ((measurePreserving_sub_prod volume volume).integrable_comp_of_integrable hprod0).congr
      (.of_forall fun p ↦ by dsimp only [Function.uncurry, Function.comp_apply]; ring)
  refine hp_prod.integral_prod_left.congr (.of_forall fun x ↦ ?_)
  dsimp only [csPoissonExtension, Function.uncurry]
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun z : E ↦ fracPoissonKernel s y (x - z) * h z) volume x

/-- Global `L^1(E)` approximate-identity bound and convergence for `h ∈ L^1(E)`:
`∫ x, |csPoissonExtension s h x y - h x| → 0` as `y → 0⁺`. -/
private theorem tendsto_integral_norm_csPoissonExtension_sub_of_integrable {s : ℝ} (hs : 0 < s)
    {h : E → ℝ} (hh : Integrable h volume) :
    Tendsto (fun y : ℝ ↦ ∫ x : E, |csPoissonExtension s h x y - h x|) (𝓝[>] 0) (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    have hzero : ∀ x : E, |csPoissonExtension s h x y - h x| = 0 := fun x ↦ by
      rw [csPoissonExtension_def]
      have hconst : (fun z : E ↦ fracPoissonKernel s y (x - z) * h z) =
          fun z : E ↦ fracPoissonKernel s y z * h x := by
        ext z
        rw [Subsingleton.elim (x - z) z, Subsingleton.elim z x]
      rw [hconst, integral_mul_const, integral_fracPoissonKernel hs hy0, one_mul, sub_self,
        abs_zero]
    simp [hzero]
  · have hh_lp : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
    set hLp : Lp ℝ 1 (volume : Measure E) := hh_lp.toLp h
    have hh_ae : (hLp : E → ℝ) =ᵐ[volume] h := hh_lp.coeFn_toLp
    set G : ℝ → E → ℝ := fun y u ↦ ∫ x : E, |h (x - y • u) - h x|
    have hG_eq_norm : ∀ y : ℝ, ∀ u : E,
        G y u = ‖(volume : Measure E).translateLp 1 (-(y • u)) hLp - hLp‖ := fun y u ↦ by
      have hae_t : (((volume : Measure E).translateLp 1 (-(y • u)) hLp - hLp :
          Lp ℝ 1 (volume : Measure E)) : E → ℝ) =ᵐ[volume]
          ((fun x : E ↦ h (x - y • u)) - h) := by
        filter_upwards [Lp.coeFn_sub ((volume : Measure E).translateLp 1 (-(y • u)) hLp) hLp,
          Measure.coeFn_translateLp (-(y • u)) hLp,
          (measurePreserving_add_right volume (-(y • u))).quasiMeasurePreserving.ae_eq_comp hh_ae,
          hh_ae] with x h1 h2 h3 h4
        simp only [Function.comp_apply] at h2 h3
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3, h4, ← sub_eq_add_neg]
      rw [Lp.norm_def, eLpNorm_congr_ae hae_t,
        eLpNorm_one_eq_lintegral_eNorm
          ((hh.comp_sub_right (y • u)).sub hh).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm
          ((hh.comp_sub_right (y • u)).sub hh).aestronglyMeasurable]
      simp_rw [Pi.sub_apply, Real.norm_eq_abs]; rfl
    have hG_cont : ∀ y : ℝ, Continuous (G y) := fun y ↦ by
      rw [funext (hG_eq_norm y)]
      exact continuous_norm.comp
        (((Measure.continuous_translateLp (mu := (volume : Measure E)) (p := 1)
          ENNReal.one_ne_top hLp).comp (continuous_const.smul continuous_id).neg).sub
          continuous_const)
    have hG_bdd : ∀ y : ℝ, ∀ u : E, 0 ≤ G y u ∧ G y u ≤ 2 * ‖hLp‖ := fun y u ↦ by
      rw [hG_eq_norm y u]
      refine ⟨norm_nonneg _, ?_⟩
      calc ‖(volume : Measure E).translateLp 1 (-(y • u)) hLp - hLp‖
          ≤ ‖(volume : Measure E).translateLp 1 (-(y • u)) hLp‖ + ‖hLp‖ := norm_sub_le _ _
        _ = ‖hLp‖ + ‖hLp‖ := by rw [LinearIsometryEquiv.norm_map]
        _ = 2 * ‖hLp‖ := (two_mul _).symm
    have hupper : ∀ y : ℝ, 0 < y →
        ∫ x : E, |csPoissonExtension s h x y - h x| ≤
          ∫ u : E, fracPoissonKernel s 1 u * G y u := fun y hy ↦ by
      have hp_sub : ∀ x : E, csPoissonExtension s h x y - h x =
          ∫ w : E, fracPoissonKernel s y w * (h (x - w) - h x) := fun x ↦ by
        have hshift := integral_sub_left_eq_self
          (fun z : E ↦ fracPoissonKernel s y (x - z) * h z) volume x
        simp only [sub_sub_cancel] at hshift
        have hw_int : Integrable (fun w : E ↦ fracPoissonKernel s y w * h (x - w)) volume := by
          have := (integrable_fracPoissonKernel_mul hs hy
            (memWeightedLs_of_memLp hs le_rfl hh_lp) x).comp_sub_left x
          simpa only [Function.comp_def, sub_sub_cancel] using this
        have hx_int : Integrable (fun w : E ↦ fracPoissonKernel s y w * h x) volume :=
          (integrable_fracPoissonKernel hs hy).mul_const (h x)
        have hx_eq : h x = ∫ w : E, fracPoissonKernel s y w * h x := by
          rw [integral_mul_const, integral_fracPoissonKernel (E := E) hs hy, one_mul]
        rw [csPoissonExtension_def, ← hshift]
        conv_lhs => rhs; rw [hx_eq]
        rw [← integral_sub hw_int hx_int]
        exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; ring)
      have hprod_int : Integrable
          (Function.uncurry fun x w : E ↦ fracPoissonKernel s y w * |h (x - w) - h x|)
          (volume.prod volume) := by
        have hmeas_p : AEStronglyMeasurable
            (Function.uncurry fun x w : E ↦ fracPoissonKernel s y w * |h (x - w) - h x|)
            (volume.prod volume) := by
          have hm1 : AEStronglyMeasurable (fun p : E × E ↦ fracPoissonKernel s y p.2)
              (volume.prod volume) :=
            ((continuous_fracPoissonKernel s hy).comp continuous_snd).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun p : E × E ↦ h (p.1 - p.2))
              (volume.prod volume) :=
            (hh.aestronglyMeasurable.comp_fst).comp_measurePreserving
              (measurePreserving_sub_prod volume volume)
          exact hm1.mul ((hm2.sub hh.aestronglyMeasurable.comp_fst).norm)
        refine ⟨hmeas_p, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas_p.eNorm]
        have hinner_w : ∀ w : E,
            (∫⁻ x : E, ‖fracPoissonKernel s y w * |h (x - w) - h x|‖ₑ) ≤
              ENNReal.ofReal (fracPoissonKernel s y w * (2 * ‖hLp‖)) := fun w ↦ by
          have hsub_int : Integrable (fun x : E ↦ h (x - w) - h x) volume :=
            (hh.comp_sub_right w).sub hh
          have hpull : ∀ x : E, ‖fracPoissonKernel s y w * |h (x - w) - h x|‖ₑ =
              ENNReal.ofReal (fracPoissonKernel s y w) * ‖h (x - w) - h x‖ₑ := fun x ↦ by
            rw [eNorm_mul, Real.eNorm_eq_ofReal (fracPoissonKernel_nonneg hs hy.le w),
              Real.eNorm_eq_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
          simp_rw [hpull]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int]
          simp_rw [Real.norm_eq_abs]
          have h1w : (∫ x : E, |h (x - w) - h x|) = G 1 w := by simp [G]
          rw [h1w, ENNReal.ofReal_mul (fracPoissonKernel_nonneg hs hy.le w)]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hG_bdd 1 w).2) zero_le
        calc (∫⁻ w : E, ∫⁻ x : E, ‖fracPoissonKernel s y w * |h (x - w) - h x|‖ₑ)
            ≤ ∫⁻ w : E, ENNReal.ofReal (fracPoissonKernel s y w * (2 * ‖hLp‖)) :=
              lintegral_mono hinner_w
          _ = ENNReal.ofReal (∫ w : E, fracPoissonKernel s y w * (2 * ‖hLp‖)) :=
              (ofReal_integral_eq_lintegral_ofReal
                ((integrable_fracPoissonKernel hs hy).mul_const _)
                (.of_forall fun w ↦ mul_nonneg (fracPoissonKernel_nonneg hs hy.le w)
                  (by positivity))).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hx_le : ∀ x : E, |csPoissonExtension s h x y - h x| ≤
          ∫ w : E, fracPoissonKernel s y w * |h (x - w) - h x| := fun x ↦ by
        rw [hp_sub x, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun w ↦ ?_))
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (fracPoissonKernel_nonneg hs hy.le w), Real.norm_eq_abs]
      have hint_err : Integrable (fun x : E ↦ |csPoissonExtension s h x y - h x|) volume :=
        ((integrable_csPoissonExtension_of_integrable hs hy hh).sub hh).norm
      calc ∫ x : E, |csPoissonExtension s h x y - h x|
          ≤ ∫ x : E, ∫ w : E, fracPoissonKernel s y w * |h (x - w) - h x| :=
            integral_mono hint_err hprod_int.integral_prod_left hx_le
        _ = ∫ w : E, ∫ x : E, fracPoissonKernel s y w * |h (x - w) - h x| :=
            integral_integral_swap hprod_int
        _ = ∫ w : E, fracPoissonKernel s y w * G 1 w :=
            integral_congr_ae
              (.of_forall fun w ↦ by dsimp only [G]; rw [one_smul, integral_const_mul])
        _ = ∫ u : E, fracPoissonKernel s 1 u * G y u := by
            have hlhs_chg : (∫ u : E, fracPoissonKernel s y (y • u) * G 1 (y • u)) =
                (y ^ Module.finrank ℝ E)⁻¹ * ∫ w : E, fracPoissonKernel s y w * G 1 w := by
              have hsmul2 := Measure.integral_comp_smul (μ := (volume : Measure E))
                (fun w : E ↦ fracPoissonKernel s y w * G 1 w) y
              rwa [abs_of_pos (inv_pos.mpr (pow_pos hy _)), smul_eq_mul] at hsmul2
            have heq_w : ∫ w : E, fracPoissonKernel s y w * G 1 w =
                y ^ Module.finrank ℝ E * ∫ u : E, fracPoissonKernel s y (y • u) * G 1 (y • u) := by
              rw [hlhs_chg, mul_inv_cancel_left₀ (pow_pos hy _).ne']
            rw [heq_w, ← integral_const_mul]
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            dsimp only [G]
            rw [one_smul, fracPoissonKernel_scaling hy (y • u), inv_smul_smul₀ hy.ne',
              ← mul_assoc, ← mul_assoc, ← Real.rpow_natCast y (Module.finrank ℝ E),
              ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, one_mul]
    have htend_rhs : Tendsto (fun y : ℝ ↦ ∫ u : E, fracPoissonKernel s 1 u * G y u)
        (𝓝[>] 0) (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = ∫ u : E, fracPoissonKernel s 1 u * (0 : ℝ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ fracPoissonKernel s 1 u * (2 * ‖hLp‖))
        (Eventually.of_forall fun y ↦
          ((continuous_fracPoissonKernel s zero_lt_one).mul (hG_cont y)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ .of_forall fun u ↦ by
          rw [Real.norm_of_nonneg
            (mul_nonneg (fracPoissonKernel_nonneg hs zero_le_one u) (hG_bdd y u).1)]
          exact mul_le_mul_of_nonneg_left (hG_bdd y u).2
            (fracPoissonKernel_nonneg hs zero_le_one u))
        ((integrable_fracPoissonKernel hs zero_lt_one).mul_const _)
        (.of_forall fun u ↦ ?_)
      have hcont_t : Continuous (fun y : ℝ ↦ G y u) := by
        simp_rw [fun y ↦ hG_eq_norm y u]
        exact continuous_norm.comp
          (((Measure.continuous_translateLp (mu := (volume : Measure E)) (p := 1)
            ENNReal.one_ne_top hLp).comp (continuous_id.smul continuous_const).neg).sub
            continuous_const)
      have hG0 : G 0 u = 0 := by
        rw [hG_eq_norm 0 u, zero_smul, neg_zero, Measure.translateLp_zero, sub_self, norm_zero]
      have ht0 : Tendsto (fun y : ℝ ↦ G y u) (𝓝[>] 0) (𝓝 0) := by
        simpa [hG0] using (hcont_t.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ht0.const_mul (fracPoissonKernel s 1 u)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_nhdsWithin_iff.mpr (.of_forall fun y hy ↦ hupper y hy))

/-- **`L^1_{\mathrm{loc}}` approximate-identity trace convergence**: for every `0 < s`,
`g ∈ L_s(E)`, and radius `r > 0`,
`∫ x in ball 0 r, |csPoissonExtension s g x y - g x| → 0` as `y → 0⁺`. -/
theorem tendsto_setIntegral_norm_csPoissonExtension_sub {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : MemWeightedLs s g) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y : ℝ ↦ ∫ x in ball (0 : E) r, |csPoissonExtension s g x y - g x|)
      (𝓝[>] 0) (𝓝 0) := by
  set R : ℝ := max 1 (2 * r)
  set A : Set E := closedBall (0 : E) R
  set g_in : E → ℝ := A.indicator g
  set g_out : E → ℝ := Aᶜ.indicator g
  have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet
  have hg_in_Ls : MemWeightedLs s g_in := hg.indicator hA_meas
  have hg_out_Ls : MemWeightedLs s g_out := hg.indicator hA_meas.compl
  have hg_in_int : Integrable g_in volume := by
    rw [integrable_indicator_iff hA_meas]
    exact (hg.locallyIntegrable hs).integrableOn_isCompact (isCompact_closedBall (0 : E) R)
  have hg_sum : g = g_in + g_out := (Set.indicator_self_add_compl A g).symm
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set K : ℝ := 2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s * weightedLsNorm s g
  have hbound : ∀ y : ℝ, 0 < y →
      ∫ x in ball (0 : E) r, |csPoissonExtension s g x y - g x| ≤
        (∫ x : E, |csPoissonExtension s g_in x y - g_in x|) +
          volume.real (ball (0 : E) r) * (K * y ^ (2 * s)) := fun y hy ↦ by
    have hsplit_x : ∀ x ∈ ball (0 : E) r,
        |csPoissonExtension s g x y - g x| ≤
          |csPoissonExtension s g_in x y - g_in x| + K * y ^ (2 * s) := fun x hx ↦ by
      have hxA : x ∈ A := by
        rw [mem_ball_zero_iff] at hx
        rw [mem_closedBall_zero_iff]
        linarith [le_max_right 1 (2 * r)]
      have hgx : g x = g_in x := (indicator_of_mem hxA g).symm
      have hcs : csPoissonExtension s g x y =
          csPoissonExtension s g_in x y + csPoissonExtension s g_out x y := by
        conv_lhs => rw [hg_sum]
        exact csPoissonExtension_add hs hy hg_in_Ls hg_out_Ls x
      have htail : |csPoissonExtension s g_out x y| ≤ K * y ^ (2 * s) := by
        rw [csPoissonExtension_def, ← Real.norm_eq_abs]
        have hout_int := integrable_fracPoissonKernel_mul hs hy hg_out_Ls x
        calc ‖∫ z : E, fracPoissonKernel s y (x - z) * g_out z‖
            ≤ ∫ z : E, ‖fracPoissonKernel s y (x - z) * g_out z‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z : E, (2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
                y ^ (2 * s)) * (|g z| / (1 + ‖z‖ ^ (n + 2 * s))) :=
              integral_mono hout_int.norm (hg.abs.integrable_weighted.const_mul _)
                fun z ↦ norm_fracPoissonKernel_mul_compl_le hs hy g hx z
          _ = K * y ^ (2 * s) := by
              rw [integral_const_mul, ← weightedLsNorm_def]
              dsimp only [K]; ring
      rw [hcs, hgx, show csPoissonExtension s g_in x y + csPoissonExtension s g_out x y - g_in x =
        (csPoissonExtension s g_in x y - g_in x) + csPoissonExtension s g_out x y by ring]
      exact (abs_add_le _ _).trans (add_le_add_right htail _)
    have hcs_in_int := integrable_csPoissonExtension_of_integrable hs hy hg_in_int
    have hin_int : Integrable (fun x : E ↦ |csPoissonExtension s g_in x y - g_in x|) volume :=
      (hcs_in_int.sub hg_in_int).norm
    have hconst_int : IntegrableOn (fun _ : E ↦ K * y ^ (2 * s)) (ball 0 r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hg_err_int : IntegrableOn
        (fun x : E ↦ |csPoissonExtension s g x y - g x|) (ball 0 r) volume := by
      have hcont_out : ContinuousOn (fun x : E ↦ csPoissonExtension s g_out x y) (ball 0 r) := by
        intro x₀ hx₀
        refine ContinuousAt.continuousWithinAt ?_
        have hxr₀ : ‖x₀‖ < r := mem_ball_zero_iff.mp hx₀
        refine continuousAt_of_dominated
          (bound := fun z ↦ (2 * 2 ^ (n + 2 * s) * fracPoissonConst (Module.finrank ℝ E) s *
            y ^ (2 * s)) * (|g z| / (1 + ‖z‖ ^ (n + 2 * s)))) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun x ↦
            ((continuous_fracPoissonKernel s hy).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hg_out_Ls.aestronglyMeasurable
        · filter_upwards [ball_mem_nhds x₀ (sub_pos.mpr hxr₀)] with x hx
          have hx_ball : x ∈ ball (0 : E) r := by
            rw [mem_ball_zero_iff]
            have hd : ‖x - x₀‖ < r - ‖x₀‖ := by simpa [dist_eq_norm] using hx
            linarith [norm_le_norm_sub_add x x₀]
          exact .of_forall fun z ↦ norm_fracPoissonKernel_mul_compl_le hs hy g hx_ball z
        · exact hg.abs.integrable_weighted.const_mul _
        · exact .of_forall fun z ↦
            (((continuous_fracPoissonKernel s hy).comp
              (continuous_id.sub continuous_const)).mul continuous_const).continuousAt
      have hm_err : AEStronglyMeasurable
          (fun x : E ↦ |csPoissonExtension s g x y - g x|) (volume.restrict (ball 0 r)) := by
        have hbase : AEStronglyMeasurable
            (fun x : E ↦ (csPoissonExtension s g_in x y - g_in x) +
              csPoissonExtension s g_out x y) (volume.restrict (ball 0 r)) :=
          (hcs_in_int.sub hg_in_int).aestronglyMeasurable.restrict.add
            (hcont_out.aestronglyMeasurable isOpen_ball.measurableSet)
        refine hbase.norm.congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
          (.of_forall fun x hx ↦ ?_))
        have hxA : x ∈ A := by
          rw [mem_ball_zero_iff] at hx
          rw [mem_closedBall_zero_iff]
          linarith [le_max_right 1 (2 * r)]
        have hgx : g x = g_in x := (indicator_of_mem hxA g).symm
        have hcs : csPoissonExtension s g x y =
            csPoissonExtension s g_in x y + csPoissonExtension s g_out x y := by
          conv_lhs => rw [hg_sum]
          exact csPoissonExtension_add hs hy hg_in_Ls hg_out_Ls x
        dsimp only [Real.norm_eq_abs]
        rw [hcs, hgx]
        congr 1; ring
      refine (hin_int.integrableOn.add hconst_int).mono' hm_err
        ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun x hx ↦ ?_))
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hsplit_x x hx
    calc ∫ x in ball (0 : E) r, |csPoissonExtension s g x y - g x|
        ≤ ∫ x in ball (0 : E) r,
            (|csPoissonExtension s g_in x y - g_in x| + K * y ^ (2 * s)) :=
          setIntegral_mono_on hg_err_int
            (hin_int.integrableOn.add hconst_int)
            isOpen_ball.measurableSet hsplit_x
      _ = (∫ x in ball (0 : E) r, |csPoissonExtension s g_in x y - g_in x|) +
            ∫ _ in ball (0 : E) r, K * y ^ (2 * s) :=
          integral_add hin_int.integrableOn hconst_int
      _ ≤ (∫ x : E, |csPoissonExtension s g_in x y - g_in x|) +
            volume.real (ball (0 : E) r) * (K * y ^ (2 * s)) := by
          refine add_le_add (setIntegral_le_integral hin_int (.of_forall fun _ ↦ abs_nonneg _)) ?_
          rw [setIntegral_const, smul_eq_mul]
  have ht1 := tendsto_integral_norm_csPoissonExtension_sub_of_integrable hs hg_in_int
  have ht2 : Tendsto (fun y : ℝ ↦ volume.real (ball (0 : E) r) * (K * y ^ (2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun y : ℝ ↦ y ^ (2 * s)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_rpow_const (by positivity : 0 ≤ 2 * s)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using (hrpow.const_mul K).const_mul (volume.real (ball (0 : E) r))
  have ht_sum : Tendsto
      (fun y : ℝ ↦ (∫ x : E, |csPoissonExtension s g_in x y - g_in x|) +
        volume.real (ball (0 : E) r) * (K * y ^ (2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_sum
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (eventually_nhdsWithin_iff.mpr (.of_forall fun y hy ↦ hbound y hy))

/-- **Boundary trace uniqueness for the Caffarelli--Silvestre Poisson extension**: if `0 < s`,
`g ∈ L_s(E)`, and `csPoissonExtension s g x y = 0` for all `x ∈ E` and `y > 0`, then `g = 0`
almost everywhere on `E`. -/
theorem ae_eq_zero_of_csPoissonExtension_eq_zero {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : MemWeightedLs s g)
    (hU : ∀ x : E, ∀ y : ℝ, 0 < y → csPoissonExtension s g x y = 0) :
    g =ᵐ[volume] 0 := by
  have hball_zero : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (ball (0 : E) (k + 1))), g x = 0 := fun k ↦ by
    have hr : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have htend := tendsto_setIntegral_norm_csPoissonExtension_sub hs hg hr
    have hconst :
        (fun y : ℝ ↦ ∫ x in ball (0 : E) (k + 1), |csPoissonExtension s g x y - g x|) =ᶠ[𝓝[>] 0]
          fun _ ↦ ∫ x in ball (0 : E) (k + 1), |g x| := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ by
        rw [hU x y hy, zero_sub, abs_neg]
    have hint_zero : ∫ x in ball (0 : E) (k + 1), |g x| = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) htend
    have hg_int : IntegrableOn (fun x : E ↦ |g x|) (ball (0 : E) (k + 1)) volume :=
      IntegrableOn.mono_set
        (((hg.locallyIntegrable hs).integrableOn_isCompact
          (isCompact_closedBall (0 : E) (k + 1))).norm) ball_subset_closedBall
    have hae_abs := (setIntegral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ abs_nonneg _) hg_int).mp hint_zero
    exact hae_abs.mono fun x hx ↦ abs_eq_zero.mp hx
  have huniv : (⋃ k : ℕ, ball (0 : E) ((k : ℝ) + 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    exact ⟨⌊‖x‖⌋₊, by exact_mod_cast Nat.lt_floor_add_one ‖x‖⟩
  suffices ∀ᵐ x ∂(volume.restrict (⋃ k : ℕ, ball (0 : E) ((k : ℝ) + 1))), g x = 0 by
    rwa [huniv, Measure.restrict_univ] at this
  rw [ae_restrict_iUnion_iff]
  exact hball_zero

end PoissonExtension

end TauCeti.RealFracSobolev
