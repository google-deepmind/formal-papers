module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
public import PaperLib.Probability.Process.KolmogorovChentsov
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quantitative Brownian Hölder Moments and Weighted Path Series

This module establishes uniform quantitative $L^p$ moment bounds on the dyadic Hölder seminorms
of arbitrary real Brownian motions on $[0, K]$ and deduces almost-sure summability and uniform
$\gamma$-Hölder path regularity (`0 < γ < 1/2`) for countably infinite weighted sums
$\sum_{i} w_i |B_s^i - B_t^i|^r$ (`0 < r`) without requiring independence across $i$:

1. **AE-Kolmogorov upgrade for pre-Brownian motion**:
   `IsPreBrownianReal.isAEKolmogorovProcess_pow_two_mul` upgrades arbitrary-even-order moment bounds
   from measurable coordinates to arbitrary `IsPreBrownianReal` processes.
2. **Dyadic Hölder seminorm and uniform $L^{2n}$ moment bound**:
   `ProbabilityTheory.dyadicHolderNorm` and `ProbabilityTheory.brownianHolderConst` enjoy a
   universal $L^{2n}(P)$ moment bound `lintegral_dyadicHolderNorm_rpow_two_mul_le` depending only
   on `(K, γ, n)` whenever `2 ≤ n` and `0 ≤ γ < (n - 1) / (2 * n)`, yielding `P`-almost-sure
   finiteness, `γ`-Hölder continuity on `[0, K]`, and uniform `L^r(P)` moment bounds for all
   `0 < r ≤ 2 * n`.
3. **Weighted countable Brownian Hölder series**:
   for any countable family `(B i)` of real Brownian motions (`IsBrownianReal (B i) P`), any
   summable nonnegative weights `w : ι → ℝ`, `1 ≤ K`, `0 < r`, and `0 < γ < 1/2`, Tonelli's
   theorem gives `P`-almost-sure summability of `w i * brownianHolderConst K γ (B i) ω ^ r` and
   the uniform `γ`-Hölder bound `(∑' i, w i * |B i s ω - B i t ω|^r)^(1/r) ≤ C(ω) |s - t|^γ` on
   `[0, K]` (with the `r = 3` specialization `ae_tsum_cube_sub_le`).
4. **Domain-authentic Wiener-space witness and sharpness**:
   `exists_infinitePi_gluedWiener_holderMoment_witness` instantiates the weighted infinite series
   on `Measure.infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi)`, paired with sharpness bounds for
   `(n - 1) / (2 * n) < 1 / 2` and non-summable constant weights.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.isAEKolmogorovProcess_pow_two_mul`.
* `ProbabilityTheory.dyadicHolderNorm`, `ProbabilityTheory.brownianHolderCoeff`,
  `ProbabilityTheory.brownianHolderConst`, `ProbabilityTheory.brownianDyadicLpBound`,
  `ProbabilityTheory.brownianHolderMomentCap`.
* `ProbabilityTheory.IsPreBrownianReal.aemeasurable_dyadicHolderNorm`,
  `ProbabilityTheory.IsPreBrownianReal.lintegral_dyadicHolderNorm_rpow_two_mul_le`,
  `ProbabilityTheory.IsPreBrownianReal.ae_dyadicHolderNorm_lt_top`,
  `ProbabilityTheory.IsBrownianReal.ae_abs_sub_le_brownianHolderConst`,
  `ProbabilityTheory.IsPreBrownianReal.integrable_brownianHolderConst_rpow`,
  `ProbabilityTheory.IsPreBrownianReal.integral_brownianHolderConst_rpow_le`.
* `ProbabilityTheory.IsBrownianReal.ae_summable_holderConst_rpow`,
  `ProbabilityTheory.IsBrownianReal.ae_tsum_rpow_sub_le`,
  `ProbabilityTheory.IsBrownianReal.ae_tsum_cube_sub_le`.
* `ProbabilityTheory.exists_infinitePi_gluedWiener_holderMoment_witness`,
  `ProbabilityTheory.kolmogorovRatio_lt_half`,
  `ProbabilityTheory.not_summable_const_integral_abs_sub_cube`.

## References

* Hirofumi Osada, Ryosuke Tsuboi, *Dyson's model in infinite dimensions is irreducible*,
  arXiv:2107.10775 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. AE-Kolmogorov Upgrade for Pre-Brownian Motion -/

section AEKolmogorovUpgrade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Every pre-Brownian motion satisfies `IsAEKolmogorovProcess` with exponents `(2 * n, n)` and
constant `(2 * n - 1)!!` for every `0 < n`, without requiring everywhere-measurable coordinates. -/
theorem IsPreBrownianReal.isAEKolmogorovProcess_pow_two_mul (hW : IsPreBrownianReal W P)
    {n : ℕ} (hn : 0 < n) :
    IsAEKolmogorovProcess W P (2 * n : ℝ) (n : ℝ) ((2 * n - 1).doubleFactorial : ℝ≥0) := by
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ (hW.aemeasurable t).mk (W t) ω
  have hae : ∀ t, W t =ᵐ[P] W' t := fun t ↦ (hW.aemeasurable t).ae_eq_mk
  have hW' : IsPreBrownianReal W' P := hW.congr hae
  have hmeas' : ∀ t, Measurable (W' t) := fun t ↦ (hW.aemeasurable t).measurable_mk
  exact ⟨W', hW'.isKolmogorovProcess_pow_two_mul hmeas' hn, hae⟩

end AEKolmogorovUpgrade

/-! ### 2. Dyadic Hölder Seminorm and Quantitative Moment Bounds -/

section DyadicHolderDefs

variable {Ω : Type*}

/-- Scale-normalized dyadic `γ`-Hölder seminorm on `[0, K]` in `ℝ≥0∞`:
`⨆ m : ℕ, ENNReal.ofReal (2 ^ (γ * m)) * ⨆ k : Fin (K * 2 ^ m), edist (W (k / 2^m) ω) ...`. -/
def dyadicHolderNorm (K : ℕ) (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
    ⨆ k : Fin (K * 2 ^ m),
      edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)

/-- Definitional unfolding of `dyadicHolderNorm`. -/
theorem dyadicHolderNorm_def (K : ℕ) (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    dyadicHolderNorm K γ W ω =
      ⨆ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
        ⨆ k : Fin (K * 2 ^ m),
          edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω) := rfl

/-- On the trivial interval `K = 0`, `dyadicHolderNorm 0 γ W ω = 0`. -/
@[simp, grind =]
theorem dyadicHolderNorm_zero (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    dyadicHolderNorm 0 γ W ω = 0 := by
  simp [dyadicHolderNorm_def]

/-- Deterministic chaining prefactor `K ^ (1 - γ) * ((2 ^ γ + 1) / (1 - 2 ^ (-γ)))` mapping the
dyadic Hölder seminorm to the full `[0, K]` `γ`-Hölder constant. -/
def brownianHolderCoeff (K : ℕ) (γ : ℝ) : ℝ :=
  (K : ℝ) ^ (1 - γ) * (((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)))

/-- Definitional unfolding of `brownianHolderCoeff`. -/
theorem brownianHolderCoeff_def (K : ℕ) (γ : ℝ) :
    brownianHolderCoeff K γ = (K : ℝ) ^ (1 - γ) * (((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ))) :=
  rfl

/-- Nonnegativity of `brownianHolderCoeff K γ` whenever `0 < γ`. -/
theorem brownianHolderCoeff_nonneg (K : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ brownianHolderCoeff K γ := by
  rw [brownianHolderCoeff_def]
  have hlt : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)
    (div_nonneg (by positivity) (sub_nonneg.mpr hlt.le))

/-- Real-valued pathwise `γ`-Hölder constant on `[0, K]` induced by `dyadicHolderNorm K γ W ω`. -/
def brownianHolderConst (K : ℕ) (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  brownianHolderCoeff K γ * (dyadicHolderNorm K γ W ω).toReal

/-- Definitional unfolding of `brownianHolderConst`. -/
theorem brownianHolderConst_def (K : ℕ) (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianHolderConst K γ W ω = brownianHolderCoeff K γ * (dyadicHolderNorm K γ W ω).toReal := rfl

/-- At `K = 0`, `brownianHolderConst 0 γ W ω = 0`. -/
@[simp, grind =]
theorem brownianHolderConst_zero (γ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianHolderConst 0 γ W ω = 0 := by
  simp [brownianHolderConst_def]

/-- Nonnegativity of `brownianHolderConst K γ W ω` whenever `0 < γ`. -/
theorem brownianHolderConst_nonneg (K : ℕ) {γ : ℝ} (hγ : 0 < γ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ brownianHolderConst K γ W ω :=
  mul_nonneg (brownianHolderCoeff_nonneg K hγ) ENNReal.toReal_nonneg

/-- Universal `ℝ≥0∞`-valued `2n`-th moment bound on `dyadicHolderNorm K γ W`. -/
def brownianDyadicLpBound (K : ℕ) (γ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) /
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ))))

/-- Definitional unfolding of `brownianDyadicLpBound`. -/
theorem brownianDyadicLpBound_def (K : ℕ) (γ : ℝ) (n : ℕ) :
    brownianDyadicLpBound K γ n =
      (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) /
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ)))) := rfl

/-- At `K = 0`, `brownianDyadicLpBound 0 γ n = 0`. -/
@[simp, grind =]
theorem brownianDyadicLpBound_zero (γ : ℝ) (n : ℕ) : brownianDyadicLpBound 0 γ n = 0 := by
  simp [brownianDyadicLpBound_def]

/-- Universal real `L^r` moment bound on `brownianHolderConst K γ W` for `0 < r ≤ 2 * n`. -/
def brownianHolderMomentCap (K : ℕ) (γ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  brownianHolderCoeff K γ ^ r * (1 + (brownianDyadicLpBound K γ n).toReal)

/-- Definitional unfolding of `brownianHolderMomentCap`. -/
theorem brownianHolderMomentCap_def (K : ℕ) (γ : ℝ) (n : ℕ) (r : ℝ) :
    brownianHolderMomentCap K γ n r =
      brownianHolderCoeff K γ ^ r * (1 + (brownianDyadicLpBound K γ n).toReal) := rfl

/-- Nonnegativity of `brownianHolderMomentCap K γ n r` whenever `0 < γ`. -/
theorem brownianHolderMomentCap_nonneg (K : ℕ) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (r : ℝ) :
    0 ≤ brownianHolderMomentCap K γ n r :=
  mul_nonneg (Real.rpow_nonneg (brownianHolderCoeff_nonneg K hγ) r)
    (add_nonneg zero_le_one ENNReal.toReal_nonneg)

end DyadicHolderDefs

section DyadicHolderMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma aemeasurable_edist_preBrownian (hW : IsPreBrownianReal W P) (s t : ℝ≥0) :
    AEMeasurable (fun ω ↦ edist (W s ω) (W t ω)) P :=
  (hW.isAEKolmogorovProcess_pow_two_mul Nat.one_pos).aemeasurable_edist

/-- `dyadicHolderNorm K γ W` is `P`-a.e. measurable for any pre-Brownian motion `W`. -/
theorem IsPreBrownianReal.aemeasurable_dyadicHolderNorm (hW : IsPreBrownianReal W P)
    (K : ℕ) (γ : ℝ) :
    AEMeasurable (dyadicHolderNorm K γ W) P := by
  refine AEMeasurable.iSup fun m ↦ AEMeasurable.const_mul ?_ _
  exact AEMeasurable.iSup fun k ↦ aemeasurable_edist_preBrownian hW _ _

private lemma lintegral_dyadic_term_le (hW : IsPreBrownianReal W P) (K : ℕ) (γ : ℝ)
    {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ∫⁻ ω, (ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
        ⨆ k : Fin (K * 2 ^ m),
          edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^
          (2 * (n : ℝ)) ∂P ≤
      (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ)))) ^ m := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  have hp_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hkol := hW.isAEKolmogorovProcess_pow_two_mul hn_pos
  have hmax := hkol.lintegral_iSup_dyadic_edist_rpow_le K m
  have hpow_const :
      ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) ^ (2 * (n : ℝ)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have hpow_sub :
      ((2 : ℝ≥0∞) ^ m)⁻¹ ^ ((n : ℝ) - 1) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) * (m : ℝ)))) := by
    have hinv : ((2 : ℝ≥0∞) ^ m)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hinv, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have hrhs_eq :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
          ((K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) * (m : ℝ))))) =
        (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ)))) ^ m := by
    have hgeom :
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) * (m : ℝ)))) =
          (ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ)))) ^ m := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ))) m,
        ← Real.rpow_mul zero_le_two]
      congr 2; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
          ((K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) * (m : ℝ)))))
        = (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) * (m : ℝ))))) := by ring
      _ = _ := by rw [hgeom]
  have hfun :
      (fun ω ↦ (ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
          ⨆ k : Fin (K * 2 ^ m),
            edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^
            (2 * (n : ℝ))) =
        fun ω ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
          (⨆ k : Fin (K * 2 ^ m),
            edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^
              (2 * (n : ℝ)) := by
    ext ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hpow_const]
  have hmeas_sup :
      AEMeasurable (fun ω ↦
        (⨆ k : Fin (K * 2 ^ m),
          edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^
            (2 * (n : ℝ))) P :=
    (AEMeasurable.iSup fun _ ↦ aemeasurable_edist_preBrownian hW _ _).pow_const _
  rw [hfun, lintegral_const_mul'' _ hmeas_sup]
  calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
        ∫⁻ ω, (⨆ k : Fin (K * 2 ^ m),
          edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^
            (2 * (n : ℝ)) ∂P
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ) * γ * (m : ℝ))) *
          ((K : ℝ≥0∞) * (((2 * n - 1).doubleFactorial : ℝ≥0) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ m)⁻¹ ^ ((n : ℝ) - 1)) := by
        gcongr
    _ = _ := by rw [ENNReal.coe_natCast, hpow_sub]; exact hrhs_eq

/-- Finiteness `brownianDyadicLpBound K γ n < ⊤` whenever `γ < (n - 1) / (2 * n)` and
`2 ≤ n`. -/
theorem brownianDyadicLpBound_lt_top (K : ℕ) {γ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hγ : γ < ((n : ℝ) - 1) / (2 * (n : ℝ))) :
    brownianDyadicLpBound K γ n < ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
  have hgap : 0 < ((n : ℝ) - 1) - 2 * (n : ℝ) * γ := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hγ
    linarith
  have hr_lt : ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hgap))
  have hdenom_ne : 1 - ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ))) ≠ 0 :=
    (tsub_pos_iff_lt.mpr hr_lt).ne'
  rw [brownianDyadicLpBound_def, div_eq_mul_inv]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) (ENNReal.natCast_lt_top _))
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hdenom_ne))

/-- **Universal $L^{2n}(P)$ moment bound for `dyadicHolderNorm`**: for every pre-Brownian motion `W`
and `n ≥ 2`, `∫⁻ ω, dyadicHolderNorm K γ W ω ^ (2 * n) ∂P ≤ brownianDyadicLpBound K γ n`. -/
theorem IsPreBrownianReal.lintegral_dyadicHolderNorm_rpow_two_mul_le
    (hW : IsPreBrownianReal W P) (K : ℕ) (γ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ω, dyadicHolderNorm K γ W ω ^ (2 * (n : ℝ)) ∂P ≤ brownianDyadicLpBound K γ n := by
  have hp_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
    positivity
  let term : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    (ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
      ⨆ k : Fin (K * 2 ^ m),
        edist (W ((k.val : ℝ≥0) / 2 ^ m) ω) (W (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ^ (2 * (n : ℝ))
  have hpoint : ∀ ω, dyadicHolderNorm K γ W ω ^ (2 * (n : ℝ)) ≤ ∑' m : ℕ, term m ω := fun ω ↦ by
    rw [dyadicHolderNorm_def, ENNReal.iSup_rpow_of_pos hp_pos]
    exact iSup_le fun m ↦ le_tsum (f := fun j ↦ term j ω) m
  have hmeas_term : ∀ m, AEMeasurable (term m) P := fun m ↦
    ((AEMeasurable.const_mul
      (AEMeasurable.iSup fun k ↦ aemeasurable_edist_preBrownian hW _ _) _).pow_const _)
  calc ∫⁻ ω, dyadicHolderNorm K γ W ω ^ (2 * (n : ℝ)) ∂P
      ≤ ∫⁻ ω, ∑' m : ℕ, term m ω ∂P := lintegral_mono hpoint
    _ = ∑' m : ℕ, ∫⁻ ω, term m ω ∂P := lintegral_tsum hmeas_term
    _ ≤ ∑' m : ℕ, (K : ℝ≥0∞) * ((2 * n - 1).doubleFactorial : ℝ≥0∞) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) - 1) - 2 * (n : ℝ) * γ)))) ^ m :=
        tsum_le_tsum (fun m ↦ lintegral_dyadic_term_le hW K γ hn m)
    _ = brownianDyadicLpBound K γ n := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, brownianDyadicLpBound_def,
          div_eq_mul_inv]

/-- For every pre-Brownian motion `W`, `n ≥ 2`, and `γ < (n - 1) / (2 * n)`,
`dyadicHolderNorm K γ W ω < ⊤` for `P`-almost every `ω`. -/
theorem IsPreBrownianReal.ae_dyadicHolderNorm_lt_top (hW : IsPreBrownianReal W P) (K : ℕ)
    {γ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hγ : γ < ((n : ℝ) - 1) / (2 * (n : ℝ))) :
    ∀ᵐ ω ∂P, dyadicHolderNorm K γ W ω < ⊤ := by
  have hlt_top : ∫⁻ ω, dyadicHolderNorm K γ W ω ^ (2 * (n : ℝ)) ∂P < ⊤ :=
    (hW.lintegral_dyadicHolderNorm_rpow_two_mul_le K γ hn).trans_lt
      (brownianDyadicLpBound_lt_top K hn hγ)
  filter_upwards [ae_lt_top' ((hW.aemeasurable_dyadicHolderNorm K γ).pow_const _) hlt_top.ne]
    with ω hω
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hp_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
    positivity
  rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hω
  exact lt_irrefl ⊤ hω

/-- **Almost-sure quantitative `γ`-Hölder regularity on `[0, K]`**: for any `IsBrownianReal W P`,
`1 ≤ K`, `2 ≤ n`, and `0 < γ < (n - 1) / (2 * n)`, `P`-almost surely
`|W s ω - W t ω| ≤ brownianHolderConst K γ W ω * |(s : ℝ) - t| ^ γ` for all `s, t ∈ [0, K]`. -/
theorem IsBrownianReal.ae_abs_sub_le_brownianHolderConst (hW : IsBrownianReal W P)
    {K : ℕ} (hK : 1 ≤ K) {γ : ℝ} {n : ℕ} (hγ0 : 0 < γ) (hn : 2 ≤ n)
    (hγ : γ < ((n : ℝ) - 1) / (2 * (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) K, ∀ t ∈ Set.Icc (0 : ℝ≥0) K,
      |W s ω - W t ω| ≤ brownianHolderConst K γ W ω * |(s : ℝ) - (t : ℝ)| ^ γ := by
  filter_upwards [hW.cont, hW.toIsPreBrownianReal.ae_dyadicHolderNorm_lt_top K hn hγ]
    with ω hcont hfin s hs t ht
  set C₀ : ℝ := (dyadicHolderNorm K γ W ω).toReal
  have hC₀ : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have hinc : ∀ (m k : ℕ), k < K * 2 ^ m →
      dist (W ((k : ℝ≥0) / 2 ^ m) ω) (W (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω) ≤
        C₀ * (2 : ℝ) ^ (-γ * (m : ℝ)) := fun m k hk ↦ by
    have hle :
        ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
            edist (W ((k : ℝ≥0) / 2 ^ m) ω) (W (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω) ≤
          dyadicHolderNorm K γ W ω := by
      refine le_trans ?_ (le_iSup (fun m' : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (γ * (m' : ℝ))) *
        ⨆ k' : Fin (K * 2 ^ m'),
          edist (W ((k'.val : ℝ≥0) / 2 ^ m') ω) (W (((k'.val + 1 : ℕ) : ℝ≥0) / 2 ^ m') ω)) m)
      gcongr
      exact le_iSup (fun k' : Fin (K * 2 ^ m) ↦
        edist (W ((k'.val : ℝ≥0) / 2 ^ m) ω) (W (((k'.val + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)) ⟨k, hk⟩
    have hpow_pos : 0 < (2 : ℝ) ^ (γ * (m : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hmul_le :
        (2 : ℝ) ^ (γ * (m : ℝ)) *
            dist (W ((k : ℝ≥0) / 2 ^ m) ω) (W (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω) ≤ C₀ := by
      have hed := ENNReal.toReal_mono hfin.ne hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow_pos.le, edist_dist,
        ENNReal.toReal_ofReal dist_nonneg] at hed
    calc dist (W ((k : ℝ≥0) / 2 ^ m) ω) (W (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω)
        ≤ C₀ * ((2 : ℝ) ^ (γ * (m : ℝ)))⁻¹ := (le_mul_inv_iff₀ hpow_pos).mpr (by linarith)
      _ = C₀ * (2 : ℝ) ^ (-γ * (m : ℝ)) := by
          rw [← Real.rpow_neg zero_le_two]; congr 2; ring
  have hlim : ∀ u ∈ Set.Icc (0 : ℝ≥0) K,
      Tendsto (fun m ↦ W (dyadicFloorTime m u) ω) atTop (𝓝 (W u ω)) := fun u _ ↦
    (hcont.continuousAt.tendsto).comp (tendsto_dyadicFloorTime u)
  obtain ⟨-, -, hglob⟩ := dist_le_of_tendsto_dyadicFloorTime (f := fun t ↦ W t ω)
    (g := fun t ↦ W t ω) hC₀ hγ0 hinc hlim
  have hg := hglob hK hs ht
  rw [Real.dist_eq, NNReal.dist_eq, ← brownianHolderCoeff_def] at hg
  dsimp only [C₀] at hg
  rwa [← brownianHolderConst_def] at hg

private lemma rpow_le_one_add_rpow_of_le {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hrs : r ≤ s) :
    x ^ r ≤ 1 + x ^ s := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hr).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx s))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hrs).trans (le_add_of_nonneg_left zero_le_one)

/-- **Integrability of `brownianHolderConst ^ r`**: for any `IsPreBrownianReal W P`, `2 ≤ n`,
`0 < γ < (n - 1) / (2 * n)`, and `0 ≤ r ≤ 2 * n`, `ω ↦ brownianHolderConst K γ W ω ^ r`
belongs to `L¹(P)`. -/
theorem IsPreBrownianReal.integrable_brownianHolderConst_rpow (hW : IsPreBrownianReal W P)
    (K : ℕ) {γ : ℝ} {n : ℕ} (hγ0 : 0 < γ) (hn : 2 ≤ n)
    (hγ : γ < ((n : ℝ) - 1) / (2 * (n : ℝ))) {r : ℝ} (hr0 : 0 ≤ r) (hrn : r ≤ 2 * (n : ℝ)) :
    Integrable (fun ω ↦ brownianHolderConst K γ W ω ^ r) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae_meas : AEStronglyMeasurable (fun ω ↦ brownianHolderConst K γ W ω ^ r) P :=
    (((hW.aemeasurable_dyadicHolderNorm K γ).ennreal_toReal.const_mul _).pow_const
      r).aestronglyMeasurable
  have hp_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
    positivity
  have hlin_bound : ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ))) ∂P ≤
      brownianDyadicLpBound K γ n := by
    refine (lintegral_mono fun ω ↦ ?_).trans
      (hW.lintegral_dyadicHolderNorm_rpow_two_mul_le K γ hn)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by positivity)
  have hC_nn : 0 ≤ brownianHolderCoeff K γ := brownianHolderCoeff_nonneg K hγ0
  have hbound : ∫⁻ ω, ‖brownianHolderConst K γ W ω ^ r‖ₑ ∂P ≤
      ENNReal.ofReal (brownianHolderCoeff K γ ^ r) * (1 + brownianDyadicLpBound K γ n) := by
    calc ∫⁻ ω, ‖brownianHolderConst K γ W ω ^ r‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ r) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [brownianHolderConst_def, Real.mul_rpow hC_nn ENNReal.toReal_nonneg,
            Real.eNorm_of_nonneg (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn r)]
      _ = ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ r) ∂P :=
          lintegral_const_mul'' _
            (((hW.aemeasurable_dyadicHolderNorm K γ).ennreal_toReal.pow_const r).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ∫⁻ ω, (1 + ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ)))) ∂P := by
          gcongr with ω
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (rpow_le_one_add_rpow_of_le ENNReal.toReal_nonneg hr0 hrn)
      _ = ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ((1 : ℝ≥0∞) +
              ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ))) ∂P) := by
          simp only [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      _ ≤ ENNReal.ofReal (brownianHolderCoeff K γ ^ r) * (1 + brownianDyadicLpBound K γ n) := by
          gcongr
  refine ⟨hae_meas, ?_⟩
  rw [HasFiniteIntegral]
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, brownianDyadicLpBound_lt_top K hn hγ⟩))

/-- **Universal $L^r(P)$ moment bound for `brownianHolderConst`**: for any `IsPreBrownianReal W P`,
`2 ≤ n`, `0 < γ < (n - 1) / (2 * n)`, and `0 ≤ r ≤ 2 * n`,
`∫ ω, brownianHolderConst K γ W ω ^ r ∂P ≤ brownianHolderMomentCap K γ n r`, uniformly in
`(Ω, P, W)`. -/
theorem IsPreBrownianReal.integral_brownianHolderConst_rpow_le
    (hW : IsPreBrownianReal W P) (K : ℕ) {γ : ℝ} {n : ℕ} (hγ0 : 0 < γ) (hn : 2 ≤ n)
    (hγ : γ < ((n : ℝ) - 1) / (2 * (n : ℝ))) {r : ℝ} (hr0 : 0 ≤ r) (hrn : r ≤ 2 * (n : ℝ)) :
    ∫ ω, brownianHolderConst K γ W ω ^ r ∂P ≤ brownianHolderMomentCap K γ n r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint := hW.integrable_brownianHolderConst_rpow K hγ0 hn hγ hr0 hrn
  have hnonneg : ∀ ω, 0 ≤ brownianHolderConst K γ W ω ^ r := fun ω ↦
    Real.rpow_nonneg (brownianHolderConst_nonneg K hγ0 W ω) r
  have hp_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
    positivity
  have hC_nn : 0 ≤ brownianHolderCoeff K γ := brownianHolderCoeff_nonneg K hγ0
  have hlin_bound : ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ))) ∂P ≤
      brownianDyadicLpBound K γ n := by
    refine (lintegral_mono fun ω ↦ ?_).trans
      (hW.lintegral_dyadicHolderNorm_rpow_two_mul_le K γ hn)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by positivity)
  have henn :
      ENNReal.ofReal (∫ ω, brownianHolderConst K γ W ω ^ r ∂P) ≤
        ENNReal.ofReal (brownianHolderCoeff K γ ^ r) * (1 + brownianDyadicLpBound K γ n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
    calc ∫⁻ ω, ENNReal.ofReal (brownianHolderConst K γ W ω ^ r) ∂P
        = ∫⁻ ω, ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ r) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [brownianHolderConst_def, Real.mul_rpow hC_nn ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn r)]
      _ = ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ r) ∂P :=
          lintegral_const_mul'' _
            (((hW.aemeasurable_dyadicHolderNorm K γ).ennreal_toReal.pow_const r).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ∫⁻ ω, (1 + ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ)))) ∂P := by
          gcongr with ω
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (rpow_le_one_add_rpow_of_le ENNReal.toReal_nonneg hr0 hrn)
      _ = ENNReal.ofReal (brownianHolderCoeff K γ ^ r) *
            ((1 : ℝ≥0∞) +
              ∫⁻ ω, ENNReal.ofReal ((dyadicHolderNorm K γ W ω).toReal ^ (2 * (n : ℝ))) ∂P) := by
          simp only [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      _ ≤ ENNReal.ofReal (brownianHolderCoeff K γ ^ r) * (1 + brownianDyadicLpBound K γ n) := by
          gcongr
  have htop_bound : 1 + brownianDyadicLpBound K γ n ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, brownianDyadicLpBound_lt_top K hn hγ⟩).ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop_bound) henn
  rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hC_nn r),
    ENNReal.toReal_add ENNReal.one_ne_top (brownianDyadicLpBound_lt_top K hn hγ).ne,
    ENNReal.toReal_one] at hreal
  exact hreal.trans_eq (brownianHolderMomentCap_def K γ n r).symm

end DyadicHolderMoments

/-! ### 3. Countable Weighted Brownian Hölder Series -/

section WeightedSeries

private lemma exists_kolmogorov_order_for_holder {r γ : ℝ} (hγ : γ < 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ r ≤ 2 * (n : ℝ) ∧ γ < ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hgap : 0 < 1 - 2 * γ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 2 (r / 2)) (1 / (1 - 2 * γ)))
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hN
    exact Nat.ceil_le.mp (by exact_mod_cast this.le)
  have hNr : r ≤ 2 * (N : ℝ) := by
    have : r / 2 < (N : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hN
    linarith
  have hNgap : 1 / (1 - 2 * γ) < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN2
  have hmul : 1 < (N : ℝ) * (1 - 2 * γ) := (div_lt_iff₀ hgap).mp hNgap
  refine ⟨N, hN2, hNr, (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mpr ?_⟩
  linarith

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf_nn : ∀ i, 0 ≤ f i)
    (h : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  have hnn : Summable (fun i ↦ (f i).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [ENNReal.ofReal] using h)
  refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
  simp [Real.coe_toNNReal _ (hf_nn i)]

/-- **Almost-sure summability of weighted Brownian Hölder constants**: for any countable family of
Brownian motions `(B i)`, nonnegative summable weights `w`, `0 < γ < 1 / 2`, and `0 < r`,
`w i * brownianHolderConst K γ (B i) ω ^ r` is `P`-almost surely summable. -/
theorem IsBrownianReal.ae_summable_holderConst_rpow {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (K : ℕ) {γ r : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hr : 0 < r) :
    ∀ᵐ ω ∂P, Summable (fun i ↦ w i * brownianHolderConst K γ (B i) ω ^ r) := by
  obtain ⟨n, hn, hrn, hγn⟩ := exists_kolmogorov_order_for_holder (r := r) hγ
  let g : ι → Ω → ℝ≥0∞ := fun i ω ↦
    ENNReal.ofReal (w i * brownianHolderConst K γ (B i) ω ^ r)
  have hg_meas : ∀ i, AEMeasurable (g i) P := fun i ↦
    (((((hB i).toIsPreBrownianReal.aemeasurable_dyadicHolderNorm K γ).ennreal_toReal.const_mul
      _).pow_const r).const_mul (w i)).ennreal_ofReal
  have hg_int : ∀ i, ∫⁻ ω, g i ω ∂P ≤
      ENNReal.ofReal (w i) * ENNReal.ofReal (brownianHolderMomentCap K γ n r) := fun i ↦ by
    have hint :=
      (hB i).toIsPreBrownianReal.integrable_brownianHolderConst_rpow K hγ0 hn hγn hr.le hrn
    have hmom :=
      (hB i).toIsPreBrownianReal.integral_brownianHolderConst_rpow_le K hγ0 hn hγn hr.le hrn
    have hnonneg : ∀ ω, 0 ≤ brownianHolderConst K γ (B i) ω ^ r := fun ω ↦
      Real.rpow_nonneg (brownianHolderConst_nonneg K hγ0 _ ω) r
    have heq_g : ∀ ω, g i ω =
        ENNReal.ofReal (w i) * ENNReal.ofReal (brownianHolderConst K γ (B i) ω ^ r) :=
      fun ω ↦ ENNReal.ofReal_mul (hw_nn i)
    simp_rw [heq_g]
    rw [lintegral_const_mul'' _ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmom) bot_le
  have hw_enn : (∑' i : ι, ENNReal.ofReal (w i)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
    exact ENNReal.ofReal_lt_top
  have htsum_int : ∫⁻ ω, ∑' i : ι, g i ω ∂P < ⊤ := by
    rw [lintegral_tsum hg_meas]
    calc (∑' i : ι, ∫⁻ ω, g i ω ∂P)
        ≤ ∑' i : ι, ENNReal.ofReal (w i) * ENNReal.ofReal (brownianHolderMomentCap K γ n r) :=
          tsum_le_tsum hg_int
      _ = (∑' i : ι, ENNReal.ofReal (w i)) * ENNReal.ofReal (brownianHolderMomentCap K γ n r) :=
          ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hw_enn ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) htsum_int.ne] with ω hω
  exact summable_of_tsum_ofReal_ne_top
    (fun i ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (brownianHolderConst_nonneg K hγ0 _ ω) r))
    hω.ne

/-- **Uniform `γ`-Hölder bound for weighted countable Brownian increment series**: for any countable
family of real Brownian motions `(B i)` (`IsBrownianReal (B i) P`), summable nonnegative weights
`w`, `1 ≤ K`, `0 < r`, and `0 < γ < 1 / 2`, for `P`-almost every `ω` there exists `C ≥ 0` such that
`(∑' i, w i * |B i s ω - B i t ω| ^ r) ^ (1 / r) ≤ C * |s - t| ^ γ` for all `s, t ∈ [0, K]`. -/
theorem IsBrownianReal.ae_tsum_rpow_sub_le {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    {K : ℕ} (hK : 1 ≤ K) {γ r : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ≥0) K, ∀ t ∈ Set.Icc (0 : ℝ≥0) K,
      Summable (fun i ↦ w i * |B i s ω - B i t ω| ^ r) ∧
        (∑' i, w i * |B i s ω - B i t ω| ^ r) ^ (1 / r) ≤ C * |(s : ℝ) - (t : ℝ)| ^ γ := by
  obtain ⟨n, hn, _, hγn⟩ := exists_kolmogorov_order_for_holder (r := r) hγ
  have hae_hold : ∀ᵐ ω ∂P, ∀ i : ι, ∀ s ∈ Set.Icc (0 : ℝ≥0) K, ∀ t ∈ Set.Icc (0 : ℝ≥0) K,
      |B i s ω - B i t ω| ≤ brownianHolderConst K γ (B i) ω * |(s : ℝ) - (t : ℝ)| ^ γ :=
    ae_all_iff.mpr fun i ↦ (hB i).ae_abs_sub_le_brownianHolderConst hK hγ0 hn hγn
  have hae_sum := IsBrownianReal.ae_summable_holderConst_rpow hB hw_nn hw_sum K hγ0 hγ hr
  filter_upwards [hae_hold, hae_sum] with ω hhold hsum
  let S : ℝ := ∑' i, w i * brownianHolderConst K γ (B i) ω ^ r
  have hS_nn : 0 ≤ S := tsum_nonneg fun i ↦
    mul_nonneg (hw_nn i) (Real.rpow_nonneg (brownianHolderConst_nonneg K hγ0 _ ω) r)
  refine ⟨S ^ (1 / r), Real.rpow_nonneg hS_nn _, fun s hs t ht ↦ ?_⟩
  have hterm : ∀ i : ι, w i * |B i s ω - B i t ω| ^ r ≤
      (w i * brownianHolderConst K γ (B i) ω ^ r) * |(s : ℝ) - (t : ℝ)| ^ (r * γ) := fun i ↦ by
    have hhi := hhold i s hs t ht
    have hrpow : |B i s ω - B i t ω| ^ r ≤
        brownianHolderConst K γ (B i) ω ^ r * |(s : ℝ) - (t : ℝ)| ^ (r * γ) := by
      calc |B i s ω - B i t ω| ^ r
          ≤ (brownianHolderConst K γ (B i) ω * |(s : ℝ) - (t : ℝ)| ^ γ) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) hhi hr.le
        _ = brownianHolderConst K γ (B i) ω ^ r * (|(s : ℝ) - (t : ℝ)| ^ γ) ^ r :=
            Real.mul_rpow (brownianHolderConst_nonneg K hγ0 _ ω)
              (Real.rpow_nonneg (abs_nonneg _) γ)
        _ = brownianHolderConst K γ (B i) ω ^ r * |(s : ℝ) - (t : ℝ)| ^ (r * γ) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_comm γ r]
    calc w i * |B i s ω - B i t ω| ^ r
        ≤ w i * (brownianHolderConst K γ (B i) ω ^ r * |(s : ℝ) - (t : ℝ)| ^ (r * γ)) :=
          mul_le_mul_of_nonneg_left hrpow (hw_nn i)
      _ = (w i * brownianHolderConst K γ (B i) ω ^ r) * |(s : ℝ) - (t : ℝ)| ^ (r * γ) := by ring
  have hsummable : Summable (fun i ↦ w i * |B i s ω - B i t ω| ^ r) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (abs_nonneg _) r))
      hterm (hsum.mul_right _)
  refine ⟨hsummable, ?_⟩
  have htsum_le : ∑' i, w i * |B i s ω - B i t ω| ^ r ≤ S * |(s : ℝ) - (t : ℝ)| ^ (r * γ) :=
    (hsummable.tsum_le_tsum hterm (hsum.mul_right _)).trans_eq (tsum_mul_right)
  have hpow_le : (∑' i, w i * |B i s ω - B i t ω| ^ r) ^ (1 / r) ≤
      (S * |(s : ℝ) - (t : ℝ)| ^ (r * γ)) ^ (1 / r) :=
    Real.rpow_le_rpow (tsum_nonneg fun i ↦
      mul_nonneg (hw_nn i) (Real.rpow_nonneg (abs_nonneg _) r)) htsum_le (by positivity)
  refine hpow_le.trans_eq ?_
  rw [Real.mul_rpow hS_nn (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
    show r * γ * (1 / r) = γ by field_simp [hr.ne']]

/-- **Cubic (`r = 3`) specialization of `IsBrownianReal.ae_tsum_rpow_sub_le`**: for any countable
family of real Brownian motions `(B i)` and summable nonnegative weights `w`, `P`-almost surely
`(∑' i, w i * |B i s ω - B i t ω| ^ 3) ^ (1 / 3 : ℝ) ≤ C * |s - t| ^ γ` on `[0, K]` for any
`0 < γ < 1 / 2`. -/
theorem IsBrownianReal.ae_tsum_cube_sub_le {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    {K : ℕ} (hK : 1 ≤ K) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ≥0) K, ∀ t ∈ Set.Icc (0 : ℝ≥0) K,
      Summable (fun i ↦ w i * |B i s ω - B i t ω| ^ 3) ∧
        (∑' i, w i * |B i s ω - B i t ω| ^ 3) ^ (1 / 3 : ℝ) ≤ C * |(s : ℝ) - (t : ℝ)| ^ γ := by
  simpa only [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun x ↦ Real.rpow_natCast x 3] using
    IsBrownianReal.ae_tsum_rpow_sub_le hB hw_nn hw_sum hK hγ0 hγ (r := 3) (by norm_num)

end WeightedSeries

/-! ### 4. Wiener-Space Witness and Sharpness Bounds -/

section Witnesses

/-- **Domain-authentic Wiener-space witness**: on the infinite product Wiener space
`Measure.infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi)`, the independent glued Brownian motions
`B j t ω = gluedWienerProcess t (ω j)` satisfy the uniform cubic `1/4`-Hölder weighted series bound
with weight `(j + 1 : ℝ) ^ (-2)` on `[0, 1]`. -/
theorem exists_infinitePi_gluedWiener_holderMoment_witness :
    let Ω₀ := ℕ → ℕ → C(unitInterval, ℝ)
    let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let B : ℕ → ℝ≥0 → Ω₀ → ℝ := fun j t ω ↦ gluedWienerProcess t (ω j)
    let w : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2
    Nontrivial Ω₀ ∧ IsProbabilityMeasure P₀ ∧ (∀ j, IsBrownianReal (B j) P₀) ∧
      ∀ᵐ ω ∂P₀, ∃ C ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
        Summable (fun j ↦ w j * |B j s ω - B j t ω| ^ 3) ∧
          (∑' j, w j * |B j s ω - B j t ω| ^ 3) ^ (1 / 3 : ℝ) ≤
            C * |(s : ℝ) - (t : ℝ)| ^ (1 / 4 : ℝ) := by
  intro Ω₀ P₀ B w
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  have hB : ∀ j, IsBrownianReal (B j) P₀ := fun j ↦ by
    have hmp : MeasurePreserving (Function.eval j) P₀ stdWienerInfinitePi :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi) j
    refine ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw⟩,
      Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)⟩
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by positivity
  have hw_sum : Summable w := by
    have hps : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by
      simpa only [← inv_pow] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact (summable_nat_add_iff 1).mpr hps
  refine ⟨inferInstance, hP₀, hB, ?_⟩
  simpa using IsBrownianReal.ae_tsum_cube_sub_le hB hw_nn hw_sum (K := 1) le_rfl (γ := 1 / 4)
    (by norm_num) (by norm_num)

/-- **Exponent sharpness**: for every integer order `n : ℕ` with `1 ≤ n`, the Kolmogorov–Chentsov
Hölder exponent `(n - 1) / (2 * n)` is strictly below `1 / 2`. -/
theorem kolmogorovRatio_lt_half {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 1) / (2 * (n : ℝ)) < 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  linarith

/-- **Weight sharpness**: without a summable weight (for `w ≡ 1`), the expected cubic increments
`∫ ω, |B j 1 ω - B j 0 ω|^3 ∂P` stay equal to `2 * √(2 / π) > 0` and are not summable. -/
theorem not_summable_const_integral_abs_sub_cube {ι Ω : Type*} [Infinite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P) :
    ¬ Summable (fun i ↦ ∫ ω, |B i 1 ω - B i 0 ω| ^ 3 ∂P) := by
  have hconst : ∀ i : ι, ∫ ω, |B i 1 ω - B i 0 ω| ^ 3 ∂P =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * Gamma 2 / √π := fun i ↦ by
    have hlaw : HasLaw (B i 1 - B i 0) (gaussianReal 0 1) P := by
      simpa using (hB i).hasLaw_sub 1 0
    have hint := hlaw.integral_comp (f := fun x : ℝ ↦ |x| ^ 3) (by fun_prop)
    have hgauss : ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 1 =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * Gamma 2 / √π := by
      simpa [show ((3 : ℝ) + 1) / 2 = 2 by norm_num] using
        TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 3
    exact hint.trans hgauss
  simp_rw [hconst]
  have hpos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) * Gamma 2 / √π := by
    have hg : Gamma 2 = 1 := by simp
    rw [hg]
    positivity
  intro hs
  exact hpos.ne' (tendsto_nhds_unique (f := fun _ : ι ↦ (2 : ℝ) ^ ((3 : ℝ) / 2) * Gamma 2 / √π)
    (l := cofinite) tendsto_const_nhds hs.tendsto_cofinite_zero)

end Witnesses

end ProbabilityTheory
