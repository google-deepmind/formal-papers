module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import PaperLib.Analysis.Fourier.TorusMultiplier
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import TauCeti.Analysis.Fourier.Torus.Decay
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Real-Order Periodic Sobolev Spaces on the Unit Torus: Basic Theory

Constructs the real-order periodic Sobolev spaces $H^s(\mathbb{T}^d)$ on
`UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`) with normalized Haar probability measure `volume`.
`MemFracSobolev s f` characterizes `f : Lp ℂ 2 volume` with
`Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2`, where
`torusBracketSq k = 1 + ∑ i : d, (k i : ℝ) ^ 2`. `FracSobolev d s` wraps `val : Lp ℂ 2 volume`
and `mem : MemFracSobolev s val`. Via `toSeq : FracSobolev d s →ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2`,
it is a complex inner product space for all `s : ℝ` and a complete complex Hilbert space for
`0 ≤ s` (while for `s < 0` with `Nonempty d`, it models the dense `L²` subspace with the `H^s`
norm). Includes `C^m`/`C^∞` regularity embeddings, fractional Fourier multipliers, a two-way
bridge to `UnitAddTorus.PeriodicSobolev d 1 m`, and witnesses on `UnitAddTorus (Fin 2)`.

## Main declarations

* `UnitAddTorus.torusBracketSq`, `UnitAddTorus.torusBracketSq_def`,
  `UnitAddTorus.torusBracketSq_apply`, `UnitAddTorus.torusBracketSq_zero`,
  `UnitAddTorus.torusBracketSq_neg`, `UnitAddTorus.one_le_torusBracketSq`,
  `UnitAddTorus.torusBracketSq_pos`, `UnitAddTorus.one_add_norm_sq_le_torusBracketSq`,
  `UnitAddTorus.torusBracketSq_le_one_add_card_mul_norm_sq`: squared weights and bounds.
* `UnitAddTorus.MemFracSobolev`, `UnitAddTorus.memFracSobolev_def`,
  `UnitAddTorus.memFracSobolev_iff`, `UnitAddTorus.memFracSobolev_zero_order`,
  `UnitAddTorus.memFracSobolev_zero`, `UnitAddTorus.MemFracSobolev.add`,
  `UnitAddTorus.MemFracSobolev.smul`, `UnitAddTorus.MemFracSobolev.neg`,
  `UnitAddTorus.MemFracSobolev.sub`, `UnitAddTorus.MemFracSobolev.of_le`,
  `UnitAddTorus.continuous_of_contDiff_lift`, `UnitAddTorus.memFracSobolev_nat_of_contDiff`,
  `UnitAddTorus.memFracSobolev_of_smoothFunctions`: membership and `C^m`/`C^∞` regularity.
* `UnitAddTorus.FracSobolev`, `UnitAddTorus.FracSobolev.toSeqLM`,
  `UnitAddTorus.FracSobolev.toSeq`, `UnitAddTorus.FracSobolev.hasSum_inner`,
  `UnitAddTorus.FracSobolev.hasSum_norm_sq`, `UnitAddTorus.FracSobolev.instCompleteSpace`,
  `UnitAddTorus.FracSobolev.completeSpace_of_nonneg`, `UnitAddTorus.FracSobolev.toL2`,
  `UnitAddTorus.FracSobolev.toLower`, `UnitAddTorus.FracSobolev.ofCoefficients`,
  `UnitAddTorus.FracSobolev.mFourierCoeff_ofCoefficients`,
  `UnitAddTorus.FracSobolev.eq_of_mFourierCoeff_eq`, `UnitAddTorus.FracSobolev.freqTrunc`,
  `UnitAddTorus.FracSobolev.tendsto_freqTrunc`: Hilbert space, completeness, synthesis, and density.
* `UnitAddTorus.memFracSobolev_scalarMultiplierCLM`,
  `UnitAddTorus.FracSobolev.fracMultiplierCLM`, `UnitAddTorus.FracSobolev.fracMultiplierCLMOfLe`,
  `UnitAddTorus.FracSobolev.fracMultiplierCLMOfBounded`: fractional Fourier multipliers.
* `UnitAddTorus.mFourierCoeff_ofReal_periodicL2`,
  `UnitAddTorus.memFracSobolev_ofReal_iff_memPeriodicSobolev`,
  `UnitAddTorus.PeriodicSobolev.toFracSobolev`, `UnitAddTorus.FracSobolev.toPeriodicSobolevRe`:
  bridge to `UnitAddTorus.PeriodicSobolev d 1 m`.
* `UnitAddTorus.FracSobolev.singleMode`, `UnitAddTorus.FracSobolev.exists_nonzero_finTwo`,
  `UnitAddTorus.FracSobolev.exists_memFracSobolev_not_memFracSobolev`,
  `UnitAddTorus.FracSobolev.exists_zero_not_one_finTwo`: non-vacuity and sharpness witnesses.

## References

* Sally Zhu, Zhenhao Li, *On the Smoothness and Regularity of the Chess Billiard Flow and the
  Poincaré Problem*, arXiv:2210.13384 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Squared Frequency Weights `torusBracketSq` -/

section Weight

variable {d : Type*} [Fintype d]

/-- **Squared Japanese bracket weight** `1 + ∑ i : d, (k i : ℝ) ^ 2` for `k : d → ℤ`. -/
def torusBracketSq (k : d → ℤ) : ℝ := 1 + ∑ i : d, (k i : ℝ) ^ 2

/-- Definitional unfolding of `torusBracketSq`. -/
theorem torusBracketSq_def :
    (torusBracketSq : (d → ℤ) → ℝ) = fun k ↦ 1 + ∑ i : d, (k i : ℝ) ^ 2 := by rfl

/-- Evaluation formula for `torusBracketSq`. -/
@[simp, grind =]
theorem torusBracketSq_apply (k : d → ℤ) :
    torusBracketSq k = 1 + ∑ i : d, (k i : ℝ) ^ 2 := by rfl

/-- At zero frequency, `torusBracketSq 0 = 1`. -/
theorem torusBracketSq_zero : torusBracketSq (0 : d → ℤ) = 1 := by
  simp only [torusBracketSq_apply, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]

/-- `torusBracketSq` is even in `k`. -/
theorem torusBracketSq_neg (k : d → ℤ) : torusBracketSq (-k) = torusBracketSq k := by
  simp only [torusBracketSq_apply, Pi.neg_apply, Int.cast_neg, neg_sq]

/-- Lower bound `1 ≤ torusBracketSq k`. -/
theorem one_le_torusBracketSq (k : d → ℤ) : 1 ≤ torusBracketSq k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict positivity `0 < torusBracketSq k`. -/
theorem torusBracketSq_pos (k : d → ℤ) : 0 < torusBracketSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_torusBracketSq k)

/-- Lower comparison bound with the sup norm: `1 + ‖k‖ ^ 2 ≤ torusBracketSq k`. -/
theorem one_add_norm_sq_le_torusBracketSq (k : d → ℤ) : 1 + ‖k‖ ^ 2 ≤ torusBracketSq k := by
  rw [torusBracketSq_apply]; refine add_le_add_right ?_ 1
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [Subsingleton.elim k 0]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ ‖k i‖₊
  have hnorm : ‖k‖ = |(k i : ℝ)| := by
    rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm, Int.norm_eq_abs]
  rw [hnorm, sq_abs]
  exact Finset.single_le_sum (f := fun j : d ↦ (k j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- Upper comparison bound: `torusBracketSq k ≤ 1 + (Fintype.card d : ℝ) * ‖k‖ ^ 2`. -/
theorem torusBracketSq_le_one_add_card_mul_norm_sq (k : d → ℤ) :
    torusBracketSq k ≤ 1 + (Fintype.card d : ℝ) * ‖k‖ ^ 2 := by
  rw [torusBracketSq_apply]; refine add_le_add_right ?_ 1
  calc ∑ i : d, (k i : ℝ) ^ 2
      ≤ ∑ _i : d, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (k i : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Int.norm_eq_abs] using norm_le_pi_norm k i) 2
    _ = (Fintype.card d : ℝ) * ‖k‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Strict positivity of `torusBracketSq k ^ s`. -/
theorem torusBracketSq_rpow_pos (s : ℝ) (k : d → ℤ) : 0 < torusBracketSq k ^ s :=
  Real.rpow_pos_of_pos (torusBracketSq_pos k) s

/-- Nonnegativity of `torusBracketSq k ^ s`. -/
theorem torusBracketSq_rpow_nonneg (s : ℝ) (k : d → ℤ) : 0 ≤ torusBracketSq k ^ s :=
  (torusBracketSq_rpow_pos s k).le

/-- For `0 ≤ s`, `1 ≤ torusBracketSq k ^ s`. -/
theorem one_le_torusBracketSq_rpow {s : ℝ} (hs : 0 ≤ s) (k : d → ℤ) :
    1 ≤ torusBracketSq k ^ s := Real.one_le_rpow (one_le_torusBracketSq k) hs

/-- Exponent monotonicity: `s₁ ≤ s₂ → torusBracketSq k ^ s₁ ≤ torusBracketSq k ^ s₂`. -/
theorem torusBracketSq_rpow_le_rpow {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (k : d → ℤ) :
    torusBracketSq k ^ s₁ ≤ torusBracketSq k ^ s₂ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_torusBracketSq k) h

/-- Multiplicativity in the exponent of `torusBracketSq k ^ s`. -/
theorem torusBracketSq_rpow_add (s₁ s₂ : ℝ) (k : d → ℤ) :
    torusBracketSq k ^ (s₁ + s₂) = torusBracketSq k ^ s₁ * torusBracketSq k ^ s₂ :=
  Real.rpow_add (torusBracketSq_pos k) s₁ s₂

/-- Negative exponent equals reciprocal: `torusBracketSq k ^ (-s) = (torusBracketSq k ^ s)⁻¹`. -/
theorem torusBracketSq_rpow_neg (s : ℝ) (k : d → ℤ) :
    torusBracketSq k ^ (-s) = (torusBracketSq k ^ s)⁻¹ :=
  Real.rpow_neg (torusBracketSq_pos k).le s

end Weight

/-! ### 2. Internal Fourier Bridge for `volume` on `UnitAddTorus d` -/

section VolumeFourierBridge

private def lpCastVol {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVol {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastVol h f) k = mFourierCoeff f k := by subst h; rfl

private theorem integral_conj_mul_lpCastVol {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastVol h f) t) * (lpCastVol h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by subst h; rfl

variable {d : Type*} [Fintype d]

private def mFourierReprVol :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))).trans mFourierBasis.repr

private theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierReprVol f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)

private theorem hasSum_sq_mFourierCoeff_vol (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun k ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  let e := lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))
  have hprod : HasSum (fun k ↦ conj (mFourierCoeff f k) * mFourierCoeff f k)
      (∫ t, conj (f t) * f t) := by
    have hL : (fun k ↦ conj (mFourierCoeff (e f) k) * mFourierCoeff (e f) k) =
        fun k ↦ conj (mFourierCoeff f k) * mFourierCoeff f k :=
      funext fun k ↦ by rw [mFourierCoeff_lpCastVol]
    exact hL ▸ (integral_conj_mul_lpCastVol
      (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d)) f f) ▸
      hasSum_prod_mFourierCoeff (e f) (e f)
  have hL : (fun k ↦ Complex.reCLM (conj (mFourierCoeff f k) * mFourierCoeff f k)) =
      fun k ↦ ‖mFourierCoeff f k‖ ^ 2 :=
    funext fun k ↦ by rw [Complex.reCLM_apply, Complex.conj_mul', ← ofReal_pow, ofReal_re]
  have hR : Complex.reCLM (∫ t, conj (f t) * f t) = ‖f‖ ^ 2 := by
    have hint : (∫ t, conj (f t) * f t) = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm])
    rw [hint, Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  simpa only [hL, hR] using Complex.reCLM.hasSum hprod

private theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem mFourierCoeff_zero_lp (k : d → ℤ) :
    mFourierCoeff (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) k = 0 := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 volume),
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [Pi.zero_apply, smul_zero, integral_zero]

private theorem mFourierCoeff_add_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact mFourierCoeff_add
    ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two) k

private theorem mFourierCoeff_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f), mFourierCoeff_smul, smul_eq_mul]

private theorem mFourierCoeff_sub_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  have hneg : mFourierCoeff (-g) k = -mFourierCoeff g k := by
    simpa only [neg_one_smul, neg_one_mul] using mFourierCoeff_smul_lp (-1 : ℂ) g k
  rw [sub_eq_add_neg, mFourierCoeff_add_lp, hneg, sub_eq_add_neg]

end VolumeFourierBridge

/-! ### 3. Sobolev Membership Predicate `MemFracSobolev` -/

section Membership

variable {d : Type*} [Fintype d]

/-- **Real-order periodic Sobolev membership** on `UnitAddTorus d`:
`Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2`. -/
def MemFracSobolev (s : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) : Prop :=
  Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2

/-- Definitional unfolding of `MemFracSobolev`. -/
theorem memFracSobolev_def (s : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    MemFracSobolev s f ↔
      Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2 := by rfl

/-- Characterization of `MemFracSobolev`. -/
@[simp, grind =]
theorem memFracSobolev_iff (s : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    MemFracSobolev s f ↔
      Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2 := by rfl

/-- Every `L²` function on `UnitAddTorus d` satisfies `MemFracSobolev 0`. -/
theorem memFracSobolev_zero_order (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    MemFracSobolev 0 f := by
  rw [memFracSobolev_iff]
  exact (hasSum_sq_mFourierCoeff_vol f).summable.congr fun k ↦ by
    simp only [Real.rpow_zero, one_mul]

/-- The zero function satisfies `MemFracSobolev s` for every `s : ℝ`. -/
theorem memFracSobolev_zero (s : ℝ) :
    MemFracSobolev s (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) := by
  rw [memFracSobolev_iff]
  refine summable_zero.congr fun k ↦ ?_
  rw [mFourierCoeff_zero_lp, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- `MemFracSobolev` is closed under addition. -/
theorem MemFracSobolev.add {s : ℝ} {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemFracSobolev s f) (hg : MemFracSobolev s g) : MemFracSobolev s (f + g) := by
  rw [memFracSobolev_iff] at hf hg ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s k) (sq_nonneg _))
    (fun k ↦ ?_) ((hf.add hg).mul_left 2)
  rw [mFourierCoeff_add_lp]
  have hsq : ‖mFourierCoeff f k + mFourierCoeff g k‖ ^ 2 ≤
      2 * (‖mFourierCoeff f k‖ ^ 2 + ‖mFourierCoeff g k‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (mFourierCoeff f k) (mFourierCoeff g k)) 2
    nlinarith [sq_nonneg (‖mFourierCoeff f k‖ - ‖mFourierCoeff g k‖)]
  calc torusBracketSq k ^ s * ‖mFourierCoeff f k + mFourierCoeff g k‖ ^ 2
      ≤ torusBracketSq k ^ s * (2 * (‖mFourierCoeff f k‖ ^ 2 + ‖mFourierCoeff g k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (torusBracketSq_rpow_nonneg s k)
    _ = _ := by ring

/-- `MemFracSobolev` is closed under complex scalar multiplication. -/
theorem MemFracSobolev.smul {s : ℝ} (c : ℂ) {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemFracSobolev s f) : MemFracSobolev s (c • f) := by
  rw [memFracSobolev_iff] at hf ⊢
  refine (hf.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [mFourierCoeff_smul_lp, norm_mul, mul_pow]; ring

/-- `MemFracSobolev` is closed under negation. -/
theorem MemFracSobolev.neg {s : ℝ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemFracSobolev s f) : MemFracSobolev s (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℂ)

/-- `MemFracSobolev` is closed under subtraction. -/
theorem MemFracSobolev.sub {s : ℝ} {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemFracSobolev s f) (hg : MemFracSobolev s g) : MemFracSobolev s (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Regularity monotonicity: `s₁ ≤ s₂` implies `MemFracSobolev s₂ f → MemFracSobolev s₁ f`. -/
theorem MemFracSobolev.of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s₂ f) :
    MemFracSobolev s₁ f := by
  rw [memFracSobolev_iff] at hf ⊢
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s₁ k)
    (sq_nonneg _)) (fun k ↦ mul_le_mul_of_nonneg_right (torusBracketSq_rpow_le_rpow h k)
    (sq_nonneg _)) hf

/-- Every `L²` function satisfies `MemFracSobolev s` for any nonpositive order `s ≤ 0`. -/
theorem memFracSobolev_of_nonpos {s : ℝ} (hs : s ≤ 0)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) : MemFracSobolev s f :=
  (memFracSobolev_zero_order f).of_le hs

/-- A function `f : UnitAddTorus d → ℂ` with `C^m` lift (`m : ℕ`) is continuous. -/
theorem continuous_of_contDiff_lift {m : ℕ} {f : UnitAddTorus d → ℂ}
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) : Continuous f :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hf.continuous

private theorem summable_coord_pow_mul_norm_sq_of_contDiff {m : ℕ} {f : UnitAddTorus d → ℂ}
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) (i : d) :
    Summable fun k : d → ℤ ↦ (k i : ℝ) ^ (2 * m) * ‖mFourierCoeff f k‖ ^ 2 := by
  classical
  obtain ⟨g, hg_cont, hg⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv f
    (hf.continuous_iteratedFDeriv le_rfl) fun _ : Fin m ↦ Pi.single i (1 : ℝ)
  let G : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
    (hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp g
  have hcoeff (k : d → ℤ) :
      mFourierCoeff G k = (2 * Real.pi * Complex.I * (k i : ℂ)) ^ m * mFourierCoeff f k := by
    rw [mFourierCoeff_congr_ae (MemLp.coeFn_toLp _) k]
    have hprod := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv hf
      (fun _ : Fin m ↦ Pi.single i (1 : ℝ)) hg k
    have hsum : ∑ j : d, (k j : ℂ) * (((Pi.single i (1 : ℝ) : d → ℝ) j : ℝ) : ℂ) = k i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    simpa only [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hprod
  have hconst_pos : 0 < (2 * Real.pi) ^ (2 * m) := by positivity
  refine ((hasSum_sq_mFourierCoeff_vol G).summable.mul_left (((2 * Real.pi) ^ (2 * m))⁻¹)).congr
    fun k ↦ ?_
  have hfactor : ‖(2 * Real.pi * Complex.I * (k i : ℂ) : ℂ)‖ ^ (2 * m) =
      (2 * Real.pi) ^ (2 * m) * (k i : ℝ) ^ (2 * m) := by
    have h1 : ‖(2 * Real.pi * Complex.I * (k i : ℂ) : ℂ)‖ = 2 * Real.pi * |(k i : ℝ)| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [h1, mul_pow, pow_mul, pow_mul, sq_abs, ← pow_mul (2 * Real.pi) 2 m,
      ← pow_mul (k i : ℝ) 2 m]
  rw [hcoeff, norm_mul, norm_pow, mul_pow _ ‖mFourierCoeff f k‖ 2, ← pow_mul _ m 2,
    mul_comm m 2, hfactor, mul_assoc ((2 * Real.pi) ^ (2 * m)),
    ← mul_assoc _ ((2 * Real.pi) ^ (2 * m)), inv_mul_cancel₀ hconst_pos.ne', one_mul]

private theorem torusBracketSq_pow_le_coord (m : ℕ) (k : d → ℤ) :
    torusBracketSq k ^ m ≤
      (2 : ℝ) ^ m * (1 + (Fintype.card d : ℝ) ^ m * ∑ i : d, (k i : ℝ) ^ (2 * m)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, mul_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hnorm_pow : ‖k‖ ^ (2 * m) ≤ ∑ i : d, (k i : ℝ) ^ (2 * m) := by
    rcases isEmpty_or_nonempty d with hd | hd
    · simp [Subsingleton.elim k 0, mul_ne_zero two_ne_zero hm.ne']
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ ‖k i‖₊
    have hni₀ : ‖k‖ = |(k i₀ : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hi₀, coe_nnNorm, Int.norm_eq_abs]
    rw [hni₀, pow_mul, sq_abs, ← pow_mul]
    exact Finset.single_le_sum (f := fun i : d ↦ (k i : ℝ) ^ (2 * m))
      (fun i _ ↦ by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg ((k i : ℝ) ^ m))
      (Finset.mem_univ i₀)
  have hadd := add_pow_le zero_le_one
    (mul_nonneg (Nat.cast_nonneg (Fintype.card d)) (sq_nonneg ‖k‖)) m
  rw [one_pow] at hadd
  calc torusBracketSq k ^ m
      ≤ (1 + (Fintype.card d : ℝ) * ‖k‖ ^ 2) ^ m :=
        pow_le_pow_left₀ (torusBracketSq_pos k).le
          (torusBracketSq_le_one_add_card_mul_norm_sq k) m
    _ ≤ (2 : ℝ) ^ m * (1 + ((Fintype.card d : ℝ) * ‖k‖ ^ 2) ^ m) :=
        hadd.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.sub_le m 1)) (by positivity))
    _ = (2 : ℝ) ^ m * (1 + (Fintype.card d : ℝ) ^ m * ‖k‖ ^ (2 * m)) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 m]
    _ ≤ (2 : ℝ) ^ m * (1 + (Fintype.card d : ℝ) ^ m * ∑ i : d, (k i : ℝ) ^ (2 * m)) := by gcongr

/-- Any `Lp` class agreeing a.e. with a function `f` whose lift is `C^m` (`m : ℕ`) satisfies
`MemFracSobolev (m : ℝ)`. -/
theorem memFracSobolev_nat_of_contDiff_ae {m : ℕ} {f : UnitAddTorus d → ℂ}
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
    {F : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hF : (F : UnitAddTorus d → ℂ) =ᵐ[volume] f) : MemFracSobolev (m : ℝ) F := by
  rw [memFracSobolev_iff]
  let F₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
    ((continuous_of_contDiff_lift hf).memLp_of_hasCompactSupport (.of_compactSpace _)).toLp f
  have hF₀ (k : d → ℤ) : mFourierCoeff F₀ k = mFourierCoeff f k :=
    mFourierCoeff_congr_ae (MemLp.coeFn_toLp _) k
  have hsum0 : Summable fun k : d → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2 := by
    simpa only [hF₀] using (hasSum_sq_mFourierCoeff_vol F₀).summable
  have hsum_coord : Summable fun k : d → ℤ ↦
      (∑ i : d, (k i : ℝ) ^ (2 * m)) * ‖mFourierCoeff f k‖ ^ 2 :=
    (summable_sum fun i _ ↦ summable_coord_pow_mul_norm_sq_of_contDiff hf i).congr
      fun k ↦ (Finset.sum_mul _ _ _).symm
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg (m : ℝ) k) (sq_nonneg _)) (fun k ↦ ?_)
    ((hsum0.add (hsum_coord.mul_left ((Fintype.card d : ℝ) ^ m))).mul_left ((2 : ℝ) ^ m))
  rw [mFourierCoeff_congr_ae hF k, Real.rpow_natCast]
  calc torusBracketSq k ^ m * ‖mFourierCoeff f k‖ ^ 2
      ≤ (2 : ℝ) ^ m * (1 + (Fintype.card d : ℝ) ^ m * ∑ i : d, (k i : ℝ) ^ (2 * m)) *
          ‖mFourierCoeff f k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (torusBracketSq_pow_le_coord m k) (sq_nonneg _)
    _ = _ := by ring

/-- If `f : UnitAddTorus d → ℂ` has `C^m` lift (`m : ℕ`), then its `L²` element belongs to
`MemFracSobolev (m : ℝ)`. -/
theorem memFracSobolev_nat_of_contDiff {m : ℕ} {f : UnitAddTorus d → ℂ} (hf_cont : Continuous f)
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :
    MemFracSobolev (m : ℝ)
      ((hf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp f) :=
  memFracSobolev_nat_of_contDiff_ae hf (MemLp.coeFn_toLp _)

/-- If `f : UnitAddTorus d → ℂ` has `C^m` lift (`m : ℕ`) and `s ≤ m`, then its `L²` element
satisfies `MemFracSobolev s`. -/
theorem memFracSobolev_of_contDiff {s : ℝ} {m : ℕ} (hs : s ≤ m) {f : UnitAddTorus d → ℂ}
    (hf_cont : Continuous f)
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :
    MemFracSobolev s ((hf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp f) :=
  (memFracSobolev_nat_of_contDiff hf_cont hf).of_le hs

/-- Every `f ∈ TauCeti.UnitAddTorus.smoothFunctions d` belongs to `MemFracSobolev s` for all
`s : ℝ`. -/
theorem memFracSobolev_of_smoothFunctions (s : ℝ) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    MemFracSobolev s (((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      hf).memLp_of_hasCompactSupport (.of_compactSpace _)).toLp f) := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  exact memFracSobolev_of_contDiff hm (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf)
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).of_le (mod_cast le_top))

end Membership

/-! ### 4. Bundled Sobolev Space `FracSobolev d s` and Hilbert Structure -/

/-- **Real-order periodic Sobolev space** $H^s(\mathbb{T}^d)$ of order `s : ℝ` on
`UnitAddTorus d`, modeled as `val : Lp ℂ 2 volume` with `MemFracSobolev s val`. -/
@[ext]
structure FracSobolev (d : Type*) [Fintype d] (s : ℝ) where
  /-- The underlying `L²(UnitAddTorus d, ℂ)` function. -/
  val : Lp ℂ 2 (volume : Measure (UnitAddTorus d))
  /-- Weighted Fourier summability of order `s`. -/
  mem : MemFracSobolev s val

namespace FracSobolev

section Algebraic

variable {d : Type*} [Fintype d] {s : ℝ}

/-- Injectivity of `FracSobolev.val`. -/
theorem val_injective : Function.Injective
    (FracSobolev.val : FracSobolev d s → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :=
  fun _ _ h ↦ FracSobolev.ext h

instance instZero : Zero (FracSobolev d s) := ⟨⟨0, memFracSobolev_zero s⟩⟩

instance instAdd : Add (FracSobolev d s) := ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add v.mem⟩⟩

instance instNeg : Neg (FracSobolev d s) := ⟨fun u ↦ ⟨-u.val, u.mem.neg⟩⟩

instance instSub : Sub (FracSobolev d s) := ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub v.mem⟩⟩

instance instSMulComplex : SMul ℂ (FracSobolev d s) := ⟨fun c u ↦ ⟨c • u.val, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (FracSobolev d s) := ⟨fun n u ↦ (n : ℂ) • u⟩

instance instSMulInt : SMul ℤ (FracSobolev d s) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp] theorem val_zero : (0 : FracSobolev d s).val = 0 := by rfl

@[simp] theorem val_add (u v : FracSobolev d s) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : FracSobolev d s) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : FracSobolev d s) : (u - v).val = u.val - v.val := by rfl

@[simp] theorem val_smul (c : ℂ) (u : FracSobolev d s) : (c • u).val = c • u.val := by rfl

instance instAddCommGroup : AddCommGroup (FracSobolev d s) :=
  fast_instance% val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℂ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℂ n u.val)
    (fun u n ↦ by change (n : ℂ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℂ n u.val)

instance instModuleComplex : Module ℂ (FracSobolev d s) :=
  fast_instance% val_injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_weightedCoeffs (u : FracSobolev d s) :
    Memℓp (fun k : d → ℤ ↦ ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff u.val k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine ((memFracSobolev_iff s u.val).1 u.mem).congr fun k ↦ ?_
  have hsq : ‖((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff u.val k‖ ^ 2 =
      torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg (s / 2) k),
      mul_pow, ← Real.rpow_two (torusBracketSq k ^ _), ← Real.rpow_mul (torusBracketSq_pos k).le]
    congr 2; ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear map sending `u : FracSobolev d s` to its weighted Fourier sequence in `ℓ²`. -/
def toSeqLM : FracSobolev d s →ₗ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff u.val k,
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; change ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (u + v).val k = _
    rw [val_add, mFourierCoeff_add_lp, mul_add]; rfl
  map_smul' c u := by
    ext k; change ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (c • u).val k = _
    rw [val_smul, mFourierCoeff_smul_lp]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lp.coe_mk]; ring

/-- Injectivity of `toSeqLM`. -/
theorem toSeqLM_injective : Function.Injective (toSeqLM (d := d) (s := s)) := by
  intro u v huv; apply FracSobolev.ext; refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  have hne : ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (torusBracketSq_rpow_pos (s / 2) k).ne'
  exact mul_left_cancel₀ hne (congrArg (fun x : lp (fun _ : d → ℤ ↦ ℂ) 2 ↦ x k) huv)

instance instNormedAddCommGroup : NormedAddCommGroup (FracSobolev d s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeqLM toSeqLM_injective

instance instNormedSpace : NormedSpace ℂ (FracSobolev d s) :=
  fast_instance% NormedSpace.induced ℂ _ _ toSeqLM

instance instInnerProductSpace : InnerProductSpace ℂ (FracSobolev d s) :=
  fast_instance% InnerProductSpace.induced (toSeqLM (d := d) (s := s))

/-- Linear isometric embedding `FracSobolev d s →ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2`. -/
def toSeq : FracSobolev d s →ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toLinearMap := toSeqLM
  norm_map' _ := rfl

@[simp] theorem toSeq_apply (u : FracSobolev d s) (k : d → ℤ) :
    toSeq u k = ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff u.val k := by rfl

/-- `toSeq` preserves norms. -/
theorem norm_toSeq (u : FracSobolev d s) : ‖toSeq u‖ = ‖u‖ := by rfl

/-- `toSeq` is injective. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (s := s)) := toSeqLM_injective

/-- Complex Fourier Parseval formula for the inner product on `FracSobolev d s`. -/
theorem hasSum_inner (u v : FracSobolev d s) :
    HasSum (fun k : d → ℤ ↦
        ((torusBracketSq k ^ s : ℝ) : ℂ) *
          (conj (mFourierCoeff u.val k) * mFourierCoeff v.val k))
      ⟪u, v⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (toSeq u) (toSeq v)
  have hinner : ⟪toSeq u, toSeq v⟫_ℂ = ⟪u, v⟫_ℂ := rfl
  rw [hinner] at h; refine h.congr_fun fun k ↦ ?_
  rw [toSeq_apply, toSeq_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hpow : ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) =
      ((torusBracketSq k ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← torusBracketSq_rpow_add]; congr 2; ring
  rw [← hpow]; ring

/-- Inner product on `FracSobolev d s` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : FracSobolev d s) :
    ⟪u, v⟫_ℂ = ∑' k : d → ℤ,
      ((torusBracketSq k ^ s : ℝ) : ℂ) *
        (conj (mFourierCoeff u.val k) * mFourierCoeff v.val k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Complex Fourier Plancherel formula for `‖u‖ ^ 2` on `FracSobolev d s`. -/
theorem hasSum_norm_sq (u : FracSobolev d s) :
    HasSum (fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2) (‖u‖ ^ 2) := by
  have hL : (fun k : d → ℤ ↦ Complex.reCLM (((torusBracketSq k ^ s : ℝ) : ℂ) *
        (conj (mFourierCoeff u.val k) * mFourierCoeff u.val k))) =
      fun k ↦ torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2 := funext fun k ↦ by
    rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hR : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  simpa only [hL, hR] using Complex.reCLM.hasSum (hasSum_inner u u)

/-- Squared-norm series formula on `FracSobolev d s`. -/
theorem norm_sq_eq_tsum (u : FracSobolev d s) :
    ‖u‖ ^ 2 = ∑' k : d → ℤ, torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Fourier coefficient bound
`‖mFourierCoeff u.val k‖ ≤ torusBracketSq k ^ (-(s / 2)) * ‖u‖`. -/
theorem norm_mFourierCoeff_le (u : FracSobolev d s) (k : d → ℤ) :
    ‖mFourierCoeff u.val k‖ ≤ torusBracketSq k ^ (-(s / 2)) * ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toSeq u) k
  rw [toSeq_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (torusBracketSq_rpow_nonneg (s / 2) k), norm_toSeq] at h
  rwa [torusBracketSq_rpow_neg, le_inv_mul_iff₀ (torusBracketSq_rpow_pos (s / 2) k)]

/-- The `k`-th Fourier coefficient as a continuous linear functional on `FracSobolev d s`. -/
def mFourierCoeffCLM (k : d → ℤ) : FracSobolev d s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mFourierCoeff u.val k
      map_add' := fun u v ↦ by rw [val_add, mFourierCoeff_add_lp]
      map_smul' := fun c u ↦ by
        rw [val_smul, RingHom.id_apply, smul_eq_mul, mFourierCoeff_smul_lp] }
    (torusBracketSq k ^ (-(s / 2))) (fun u ↦ norm_mFourierCoeff_le u k)

@[simp] theorem mFourierCoeffCLM_apply (k : d → ℤ) (u : FracSobolev d s) :
    mFourierCoeffCLM k u = mFourierCoeff u.val k := by rfl

end Algebraic

/-! ### 5. Completeness (`0 ≤ s`), Inclusions, Synthesis, and Truncation -/

section CompletenessAndInclusions

variable {d : Type*} [Fintype d]

/-- For `0 ≤ s`, `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : FracSobolev d s) : ‖u.val‖ ≤ ‖u‖ := by
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_torusBracketSq_rpow hs k))
      (hasSum_sq_mFourierCoeff_vol u.val) (hasSum_norm_sq u)
  nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Continuous complex-linear inclusion `FracSobolev d s →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`. -/
def toL2 {s : ℝ} (hs : 0 ≤ s) :
    FracSobolev d s →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  LinearMap.mkContinuous
    { toFun := FracSobolev.val
      map_add' := fun _ _ ↦ val_add _ _
      map_smul' := fun _ _ ↦ val_smul _ _ }
    1 (fun u ↦ by rw [one_mul]; exact norm_val_le_of_nonneg hs u)

@[simp] theorem toL2_apply {s : ℝ} (hs : 0 ≤ s) (u : FracSobolev d s) :
    toL2 hs u = u.val := by rfl

/-- `toL2` is injective. -/
theorem toL2_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (toL2 (d := d) hs) :=
  val_injective

/-- Norm bound `‖toL2 hs u‖ ≤ ‖u‖` for `0 ≤ s`. -/
theorem norm_toL2_le {s : ℝ} (hs : 0 ≤ s) (u : FracSobolev d s) : ‖toL2 hs u‖ ≤ ‖u‖ :=
  norm_val_le_of_nonneg hs u

@[simp] theorem norm_zero_order (u : FracSobolev d 0) : ‖u‖ = ‖u.val‖ := by
  have hL2 : HasSum (fun k : d → ℤ ↦ torusBracketSq k ^ (0 : ℝ) * ‖mFourierCoeff u.val k‖ ^ 2)
      (‖u.val‖ ^ 2) := by
    simpa only [Real.rpow_zero, one_mul] using hasSum_sq_mFourierCoeff_vol u.val
  have heq : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 := (hasSum_norm_sq u).unique hL2
  nlinarith [norm_nonneg u, norm_nonneg u.val]

private theorem tendsto_mFourierCoeff_of_tendsto_L2
    {u : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    {v : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hv : Tendsto u atTop (𝓝 v)) (k : d → ℤ) :
    Tendsto (fun n ↦ mFourierCoeff (u n) k) atTop (𝓝 (mFourierCoeff v k)) := by
  have heval : Continuous (fun w : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ↦
      mFourierCoeff w k) := by
    rw [Metric.continuous_iff]; intro w ε hε; refine ⟨ε, hε, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm, ← mFourierCoeff_sub_lp]
    have hts := hasSum_sq_mFourierCoeff_vol (w' - w)
    have hsq : ‖mFourierCoeff (w' - w) k‖ ^ 2 ≤ ‖w' - w‖ ^ 2 :=
      hts.tsum_eq ▸ hts.summable.le_tsum k fun _ _ ↦ sq_nonneg _
    have hle : ‖mFourierCoeff (w' - w) k‖ ≤ ‖w' - w‖ := by
      nlinarith [norm_nonneg (mFourierCoeff (w' - w) k), norm_nonneg (w' - w)]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hw')
  exact (heval.tendsto v).comp hv

private theorem isClosed_range_toSeq {s : ℝ} (hs : 0 ≤ s) :
    IsClosed (Set.range (toSeq (d := d) (s := s))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have hucauchy : CauchySeq u := by
    have hiso : Isometry (toSeq (d := d) (s := s)) :=
      AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hfy.cauchySeq) ε hε
    exact ⟨N, fun a ha b hb ↦ by rw [← hiso.dist_eq, hu a, hu b]; exact hN a ha b hb⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toL2 hs).uniformContinuous.comp_cauchySeq hucauchy)
  have hy_eq (k : d → ℤ) : y k = ((torusBracketSq k ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff v k := by
    have heval : Continuous (fun z : lp (fun _ : d → ℤ ↦ ℂ) 2 ↦ z k) := by
      rw [Metric.continuous_iff]; intro z ε hε; refine ⟨ε, hε, fun w hw ↦ ?_⟩
      rw [dist_eq_norm] at hw ⊢
      exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw
    have h1 : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
      simpa only [Function.comp_def, hu] using (heval.tendsto y).comp hfy
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (tendsto_mFourierCoeff_of_tendsto_L2 hv k))
  have hv_mem : MemFracSobolev s v := by
    rw [memFracSobolev_iff]
    refine ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.memℓp).congr fun k ↦ ?_
    rw [hy_eq k, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (torusBracketSq_rpow_nonneg (s / 2) k), mul_pow,
      ← Real.rpow_two (torusBracketSq k ^ _), ← Real.rpow_mul (torusBracketSq_pos k).le]
    congr 2; ring
  exact ⟨⟨v, hv_mem⟩, by ext k; exact (hy_eq k).symm⟩

/-- Completeness of `FracSobolev d s` for `0 ≤ s` (`[Fact (0 ≤ s)]`). -/
instance instCompleteSpace {s : ℝ} [hs : Fact (0 ≤ s)] : CompleteSpace (FracSobolev d s) := by
  have hiso : Isometry (toSeq (d := d) (s := s)) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).2
    (isClosed_range_toSeq hs.out).isComplete

/-- Explicit-hypothesis completeness of `FracSobolev d s` when `0 ≤ s`. -/
theorem completeSpace_of_nonneg {s : ℝ} (hs : 0 ≤ s) : CompleteSpace (FracSobolev d s) := by
  have : Fact (0 ≤ s) := ⟨hs⟩; exact instCompleteSpace

/-- Continuous contractive inclusion `FracSobolev d s₂ →L[ℂ] FracSobolev d s₁` for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : FracSobolev d s₂ →L[ℂ] FracSobolev d s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ FracSobolev.ext (val_add _ _)
      map_smul' := fun _ _ ↦ FracSobolev.ext (val_smul _ _) }
    1 fun u ↦ by
      rw [one_mul]; let u' : FracSobolev d s₁ := ⟨u.val, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right (torusBracketSq_rpow_le_rpow h k)
          (sq_nonneg _)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

@[simp] theorem val_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : FracSobolev d s₂) :
    (toLower h u).val = u.val := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : Function.Injective (toLower (d := d) h) :=
  fun _ _ huv ↦ FracSobolev.ext (congrArg (FracSobolev.val (s := s₁)) huv)

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : FracSobolev d s₂) :
    ‖toLower h u‖ ≤ ‖u‖ :=
  (toLower h).le_opNorm u |>.trans <| by
    have hop : ‖toLower (d := d) h‖ ≤ 1 := by
      dsimp only [toLower]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg u)

@[simp] theorem toLower_refl {s : ℝ} (u : FracSobolev d s) : toLower le_rfl u = u := by rfl

@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : FracSobolev d s₃) : toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by rfl

/-- **Fourier synthesis** in `FracSobolev d s` from `H^s`-summable and `L²`-summable `c`. -/
def ofCoefficients {s : ℝ} (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) : FracSobolev d s :=
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hl2
  ⟨mFourierReprVol.symm ⟨c, hmem⟩, by
    rw [memFracSobolev_iff]
    refine hs.congr fun k ↦ ?_
    have hk : mFourierCoeff (mFourierReprVol.symm ⟨c, hmem⟩) k = c k := by
      rw [← mFourierReprVol_apply, mFourierReprVol.apply_symm_apply, lp.coe_mk]
    rw [hk]⟩

@[simp] theorem mFourierCoeff_ofCoefficients {s : ℝ} (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) (k : d → ℤ) :
    mFourierCoeff (ofCoefficients c hs hl2).val k = c k := by
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hl2
  change mFourierCoeff (mFourierReprVol.symm ⟨c, hmem⟩) k = c k
  rw [← mFourierReprVol_apply, mFourierReprVol.apply_symm_apply, lp.coe_mk]

/-- Fourier synthesis in `FracSobolev d s` when `0 ≤ s`. -/
def ofCoefficientsOfNonneg {s : ℝ} (hs0 : 0 ≤ s) (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2) : FracSobolev d s :=
  ofCoefficients c hs <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_torusBracketSq_rpow hs0 k)) hs

@[simp] theorem mFourierCoeff_ofCoefficientsOfNonneg {s : ℝ} (hs0 : 0 ≤ s) (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2) (k : d → ℤ) :
    mFourierCoeff (ofCoefficientsOfNonneg hs0 c hs).val k = c k :=
  mFourierCoeff_ofCoefficients c hs _ k

/-- **Fourier uniqueness** on `FracSobolev d s`. -/
theorem eq_of_mFourierCoeff_eq {s : ℝ} {u v : FracSobolev d s}
    (h : ∀ k : d → ℤ, mFourierCoeff u.val k = mFourierCoeff v.val k) : u = v :=
  FracSobolev.ext (UnitAddTorus.eq_of_mFourierCoeff_eq h)

/-- Finite-frequency truncation of `u : FracSobolev d s` to `S : Finset (d → ℤ)`. -/
def freqTrunc {s : ℝ} (S : Finset (d → ℤ)) (u : FracSobolev d s) : FracSobolev d s := by
  classical
  exact ofCoefficients (fun k ↦ if k ∈ S then mFourierCoeff u.val k else 0)
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])

/-- Fourier coefficients of `freqTrunc S u`. -/
theorem mFourierCoeff_freqTrunc {s : ℝ} (S : Finset (d → ℤ)) (u : FracSobolev d s)
    (k : d → ℤ) [Decidable (k ∈ S)] :
    mFourierCoeff (freqTrunc S u).val k = if k ∈ S then mFourierCoeff u.val k else 0 := by
  classical
  dsimp only [freqTrunc]
  rw [mFourierCoeff_ofCoefficients]
  by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte]

/-- Finite-frequency truncations converge to `u` in `FracSobolev d s`. -/
theorem tendsto_freqTrunc {s : ℝ} (u : FracSobolev d s) :
    Tendsto (fun S : Finset (d → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  have hts := hasSum_norm_sq u
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 hts (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S₀, fun S hS ↦ ?_⟩; rw [dist_eq_norm]
  have hdiff_sq : ‖freqTrunc S u - u‖ ^ 2 < ε ^ 2 := by
    let a : (d → ℤ) → ℝ := fun k ↦ torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2
    have hsum_diff : HasSum (fun k : d → ℤ ↦ if k ∈ S then (0 : ℝ) else a k)
        (‖freqTrunc S u - u‖ ^ 2) :=
      (hasSum_norm_sq (freqTrunc S u - u)).congr_fun fun k ↦ by
        rw [val_sub, mFourierCoeff_sub_lp, mFourierCoeff_freqTrunc]
        by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte, sub_self, zero_sub, norm_neg, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, a]
    have hfin : HasSum (fun k : d → ℤ ↦ if k ∈ S then a k else 0) (∑ k ∈ S, a k) := by
      have h0 : HasSum (fun k : d → ℤ ↦ if k ∈ S then a k else 0)
          (∑ k ∈ S, if k ∈ S then a k else 0) :=
        hasSum_sum_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
      have hsum : ∑ k ∈ S, (if k ∈ S then a k else 0) = ∑ k ∈ S, a k :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]
      rwa [hsum] at h0
    have hsplit : ∑ k ∈ S, a k + ‖freqTrunc S u - u‖ ^ 2 = ‖u‖ ^ 2 :=
      ((hfin.add hsum_diff).congr_fun fun k ↦ by
        by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte, add_zero, zero_add, a]).unique hts
    have hclose := hS₀ S hS; rw [Real.dist_eq, abs_lt] at hclose; linarith
  nlinarith [norm_nonneg (freqTrunc S u - u)]

end CompletenessAndInclusions

/-! ### 6. Fractional Fourier Multipliers -/

section Multipliers

variable {d : Type*} [Fintype d]

private theorem nonneg_of_symbol_bound {s₁ s₂ C : ℝ} {σ : (d → ℤ) → ℂ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) : 0 ≤ C := by
  have h0 := (norm_nonneg (σ 0)).trans (hσ 0)
  rwa [torusBracketSq_zero, Real.one_rpow, mul_one] at h0

private theorem norm_sq_symbol_le {s₁ s₂ C : ℝ} {σ : (d → ℤ) → ℂ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) (k : d → ℤ) :
    ‖σ k‖ ^ 2 ≤ C ^ 2 * torusBracketSq k ^ (s₁ - s₂) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hσ k) 2
  rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ _), ← Real.rpow_mul (torusBracketSq_pos k).le,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h1
  exact h1

private theorem weighted_sq_mul_le_of_symbol_bound {s₁ s₂ C : ℝ} {σ : (d → ℤ) → ℂ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    torusBracketSq k ^ s₂ * ‖σ k * mFourierCoeff f k‖ ^ 2 ≤
      C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff f k‖ ^ 2) := by
  rw [norm_mul, mul_pow]
  calc torusBracketSq k ^ s₂ * (‖σ k‖ ^ 2 * ‖mFourierCoeff f k‖ ^ 2)
      ≤ torusBracketSq k ^ s₂ *
          (C ^ 2 * torusBracketSq k ^ (s₁ - s₂) * ‖mFourierCoeff f k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_sq_symbol_le hσ k) (sq_nonneg _))
          (torusBracketSq_rpow_nonneg s₂ k)
    _ = C ^ 2 * ((torusBracketSq k ^ s₂ * torusBracketSq k ^ (s₁ - s₂)) *
          ‖mFourierCoeff f k‖ ^ 2) := by ring
    _ = C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff f k‖ ^ 2) := by
        rw [← torusBracketSq_rpow_add, add_sub_cancel]

/-- Membership preservation under bounded scalar Fourier multipliers satisfying
`‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)`. -/
theorem memFracSobolev_scalarMultiplierCLM {s₁ s₂ : ℝ} {σ : (d → ℤ) → ℂ}
    (hm : ∃ B, ∀ k, ‖σ k‖ ≤ B) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s₁ f) :
    MemFracSobolev s₂ (scalarMultiplierCLM σ hm f) := by
  rw [memFracSobolev_iff] at hf ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s₂ k) (sq_nonneg _))
    (fun k ↦ by
      rw [mFourierCoeff_scalarMultiplierCLM]; exact weighted_sq_mul_le_of_symbol_bound hσ f k)
    (hf.mul_left (C ^ 2))

private def mkFracMultiplierCLM {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (hL2 : ∀ u : FracSobolev d s₁, Summable fun k : d → ℤ ↦ ‖σ k * mFourierCoeff u.val k‖ ^ 2) :
    FracSobolev d s₁ →L[ℂ] FracSobolev d s₂ :=
  have hC : 0 ≤ C := nonneg_of_symbol_bound hσ
  have hHs (u : FracSobolev d s₁) :
      Summable fun k : d → ℤ ↦ torusBracketSq k ^ s₂ * ‖σ k * mFourierCoeff u.val k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s₂ k) (sq_nonneg _))
      (fun k ↦ weighted_sq_mul_le_of_symbol_bound hσ u.val k)
      (((memFracSobolev_iff s₁ u.val).1 u.mem).mul_left (C ^ 2))
  let f : FracSobolev d s₁ → FracSobolev d s₂ := fun u ↦
    FracSobolev.ofCoefficients (fun k ↦ σ k * mFourierCoeff u.val k) (hHs u) (hL2 u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [f, FracSobolev.mFourierCoeff_ofCoefficients, val_add, mFourierCoeff_add_lp,
          mul_add]
      map_smul' := fun c u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        simp only [f, RingHom.id_apply, FracSobolev.mFourierCoeff_ofCoefficients, val_smul,
          mFourierCoeff_smul_lp]; ring }
    C fun u ↦ by
      change ‖f u‖ ≤ C * ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) (FracSobolev.hasSum_norm_sq (f u))
          ((FracSobolev.hasSum_norm_sq u).mul_left (C ^ 2))
        simp only [f, FracSobolev.mFourierCoeff_ofCoefficients]
        exact weighted_sq_mul_le_of_symbol_bound hσ u.val k
      have hrhs : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg u)
      nlinarith [norm_nonneg (f u), hrhs]

/-- **Fractional Fourier multiplier** `FracSobolev d s₁ →L[ℂ] FracSobolev d s₂` for `0 ≤ s₂`
and symbol `‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)`. -/
def fracMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    FracSobolev d s₁ →L[ℂ] FracSobolev d s₂ :=
  mkFracMultiplierCLM σ hσ fun u ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [norm_mul, mul_pow]
    have h2 : torusBracketSq k ^ (s₁ - s₂) ≤ torusBracketSq k ^ s₁ :=
      torusBracketSq_rpow_le_rpow (by linarith) k
    calc ‖σ k‖ ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2
        ≤ C ^ 2 * torusBracketSq k ^ (s₁ - s₂) * ‖mFourierCoeff u.val k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_sq_symbol_le hσ k) (sq_nonneg _)
      _ ≤ C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
            (sq_nonneg _))
    (((memFracSobolev_iff s₁ u.val).1 u.mem).mul_left (C ^ 2))

@[simp] theorem mFourierCoeff_fracMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ)
    {C : ℝ} (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : FracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (fracMultiplierCLM hs₂ σ hσ u).val k = σ k * mFourierCoeff u.val k := by
  dsimp only [fracMultiplierCLM, mkFracMultiplierCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mFourierCoeff_ofCoefficients _ _ _ k

/-- Operator-norm bound `‖fracMultiplierCLM hs₂ σ hσ‖ ≤ C`. -/
theorem norm_fracMultiplierCLM_le {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    ‖fracMultiplierCLM hs₂ σ hσ‖ ≤ C := by
  dsimp only [fracMultiplierCLM, mkFracMultiplierCLM]
  exact LinearMap.mkContinuous_norm_le _ (nonneg_of_symbol_bound hσ) _

/-- **Smoothing fractional Fourier multiplier** `FracSobolev d s₁ →L[ℂ] FracSobolev d s₂` for
`s₁ ≤ s₂` and symbol `‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)`. -/
def fracMultiplierCLMOfLe {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (σ : (d → ℤ) → ℂ) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    FracSobolev d s₁ →L[ℂ] FracSobolev d s₂ :=
  mkFracMultiplierCLM σ hσ fun u ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [norm_mul, mul_pow]
    have hle : torusBracketSq k ^ ((s₁ - s₂) / 2) ≤ 1 := by
      simpa only [Real.rpow_zero] using torusBracketSq_rpow_le_rpow (show (s₁ - s₂) / 2 ≤ 0 by
        linarith) k
    have h1 : ‖σ k‖ ≤ C := (hσ k).trans (mul_le_of_le_one_right (nonneg_of_symbol_bound hσ) hle)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _))
    ((hasSum_sq_mFourierCoeff_vol u.val).summable.mul_left (C ^ 2))

@[simp] theorem mFourierCoeff_fracMultiplierCLMOfLe {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (σ : (d → ℤ) → ℂ) {C : ℝ} (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : FracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (fracMultiplierCLMOfLe hs σ hσ u).val k = σ k * mFourierCoeff u.val k := by
  dsimp only [fracMultiplierCLMOfLe, mkFracMultiplierCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mFourierCoeff_ofCoefficients _ _ _ k

/-- **Bounded fractional Fourier multiplier** `FracSobolev d s₁ →L[ℂ] FracSobolev d s₂` for
arbitrary orders `s₁, s₂` when `σ` is uniformly bounded and satisfies the `s₁ - s₂` bound. -/
def fracMultiplierCLMOfBounded {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ)
    (hm : ∃ B, ∀ k, ‖σ k‖ ≤ B) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    FracSobolev d s₁ →L[ℂ] FracSobolev d s₂ :=
  mkFracMultiplierCLM σ hσ fun u ↦ by
    obtain ⟨B, hB⟩ := hm
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2) (sq_nonneg _))
      ((hasSum_sq_mFourierCoeff_vol u.val).summable.mul_left (B ^ 2))

@[simp] theorem mFourierCoeff_fracMultiplierCLMOfBounded {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ)
    (hm : ∃ B, ∀ k, ‖σ k‖ ≤ B) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : FracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (fracMultiplierCLMOfBounded σ hm hσ u).val k = σ k * mFourierCoeff u.val k := by
  dsimp only [fracMultiplierCLMOfBounded, mkFracMultiplierCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mFourierCoeff_ofCoefficients _ _ _ k

end Multipliers

end FracSobolev

/-! ### 7. Bridge to `UnitAddTorus.PeriodicSobolev d 1 m` -/

section PeriodicSobolevBridge

private def ofRealPeriodicLp {d : ℕ} (u : Lp ℝ 2 (periodicBoxMeasure d 1)) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
    (periodicL2ToVolCLE d zero_lt_one u)

private theorem ofRealPeriodicLp_ae {d : ℕ} (u : Lp ℝ 2 (periodicBoxMeasure d 1)) :
    (ofRealPeriodicLp u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (u x : ℂ) := by
  dsimp only [ofRealPeriodicLp]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (periodicL2ToVolCLE d zero_lt_one u),
    coeFn_periodicL2ToVolCLE zero_lt_one u] with x h1 h2
  rw [h1]; exact congrArg Complex.ofReal h2

/-- Fourier coefficients of the complexification of a real `L²` function equal
`torusCosCoeff u k + torusSinCoeff u k * I`. -/
theorem mFourierCoeff_ofReal_periodicL2 {d : ℕ} (u : Lp ℝ 2 (periodicBoxMeasure d 1))
    (k : Fin d → ℤ) :
    mFourierCoeff (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (periodicL2ToVolCLE d zero_lt_one u)) k =
      ((torusCosCoeff u k : ℝ) : ℂ) + ((torusSinCoeff u k : ℝ) : ℂ) * I := by
  change mFourierCoeff (ofRealPeriodicLp u) k = _
  rw [mFourierCoeff_congr_ae (ofRealPeriodicLp_ae u) k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hu : Integrable (u : UnitAddTorus (Fin d) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE d zero_lt_one u)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE zero_lt_one u)
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x • (u x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hu).bdd_smul 1
      (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
  apply Complex.ext
  · rw [show (∫ x, mFourier (-k) x • (u x : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-k) x • (u x : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint, torusCosCoeff_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero])
  · rw [show (∫ x, mFourier (-k) x • (u x : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-k) x • (u x : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint, torusSinCoeff_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add])

private theorem sq_norm_ofRealPeriodicLp {d : ℕ} (u : Lp ℝ 2 (periodicBoxMeasure d 1))
    (k : Fin d → ℤ) :
    ‖mFourierCoeff (ofRealPeriodicLp u) k‖ ^ 2 = torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 := by
  have h := mFourierCoeff_ofReal_periodicL2 u k
  change mFourierCoeff (ofRealPeriodicLp u) k = _ at h
  rw [h, Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private theorem torusBracketSq_le_one_add_periodicFreqSq {d : ℕ} (k : Fin d → ℤ) :
    torusBracketSq k ≤ 1 + periodicFreqSq 1 k := by
  rw [torusBracketSq_apply, periodicFreqSq_def]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
  rw [div_one, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi))

private theorem one_add_periodicFreqSq_pow_le {d : ℕ} (m : ℕ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq 1 k) ^ m ≤ (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m := by
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi)
  have h1 : 1 + periodicFreqSq 1 k ≤ (2 * Real.pi) ^ 2 * torusBracketSq k := by
    rw [torusBracketSq_apply, periodicFreqSq_def]
    calc 1 + ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / 1) ^ 2
        = 1 + (2 * Real.pi) ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [div_one, mul_pow]
      _ ≤ (2 * Real.pi) ^ 2 * 1 + (2 * Real.pi) ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by
            gcongr; rwa [mul_one]
      _ = (2 * Real.pi) ^ 2 * (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) := by ring
  have hp := pow_le_pow_left₀ (one_le_one_add_periodicFreqSq 1 k |> le_trans zero_le_one) h1 m
  rwa [mul_pow, ← pow_mul] at hp

/-- Equivalence of `MemFracSobolev (m : ℝ)` on the complexification and `MemPeriodicSobolev 1 m`. -/
theorem memFracSobolev_ofReal_iff_memPeriodicSobolev {d m : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d 1)) :
    MemFracSobolev (m : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
      (periodicL2ToVolCLE d zero_lt_one u)) ↔ MemPeriodicSobolev 1 m u := by
  rw [memFracSobolev_iff, memPeriodicSobolev_iff]
  change (Summable fun k : Fin d → ℤ ↦ torusBracketSq k ^ (m : ℝ) *
      ‖mFourierCoeff (ofRealPeriodicLp u) k‖ ^ 2) ↔ _
  simp_rw [sq_norm_ofRealPeriodicLp, Real.rpow_natCast]
  refine ⟨fun h ↦ Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos 1 m k).le (by positivity)) (fun k ↦ ?_)
      (h.mul_left ((2 * Real.pi) ^ (2 * m))),
    fun h ↦ Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (torusBracketSq_pos k).le m) (by positivity))
      (fun k ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (torusBracketSq_pos k).le
        (torusBracketSq_le_one_add_periodicFreqSq k) m) (by positivity)) h⟩
  calc (1 + periodicFreqSq 1 k) ^ m * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)
      ≤ (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m *
          (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) :=
        mul_le_mul_of_nonneg_right (one_add_periodicFreqSq_pow_le m k) (by positivity)
    _ = _ := by ring

/-- Canonical continuous real-linear embedding
`PeriodicSobolev d 1 m →L[ℝ] FracSobolev (Fin d) m`. -/
def PeriodicSobolev.toFracSobolev {d m : ℕ} :
    PeriodicSobolev d 1 m →L[ℝ] FracSobolev (Fin d) (m : ℝ) :=
  let f : PeriodicSobolev d 1 m → FracSobolev (Fin d) (m : ℝ) := fun u ↦
    ⟨ofRealPeriodicLp u.val, (memFracSobolev_ofReal_iff_memPeriodicSobolev u.val).2 u.mem⟩
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ FracSobolev.ext <| by
        change ofRealPeriodicLp (u + v).val = ofRealPeriodicLp u.val + ofRealPeriodicLp v.val
        simp only [ofRealPeriodicLp, PeriodicSobolev.val_add, map_add]
      map_smul' := fun c u ↦ FracSobolev.ext <| by
        change ofRealPeriodicLp (c • u).val = c • ofRealPeriodicLp u.val
        simp only [ofRealPeriodicLp, PeriodicSobolev.val_smul, map_smul] }
    1 fun u ↦ by
      rw [one_mul]; change ‖f u‖ ≤ ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (FracSobolev.hasSum_norm_sq (f u))
          (PeriodicSobolev.hasSum_norm_sq u)
        change torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff (ofRealPeriodicLp u.val) k‖ ^ 2 ≤
          1 ^ d * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
        rw [sq_norm_ofRealPeriodicLp, Real.rpow_natCast, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (torusBracketSq_pos k).le
          (torusBracketSq_le_one_add_periodicFreqSq k) m) (by positivity)
      nlinarith [norm_nonneg (f u), norm_nonneg u]

@[simp] theorem PeriodicSobolev.val_toFracSobolev {d m : ℕ} (u : PeriodicSobolev d 1 m) :
    (u.toFracSobolev).val =
      Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (periodicL2ToVolCLE d zero_lt_one u.val) := by rfl

/-- `PeriodicSobolev.toFracSobolev` is injective. -/
theorem PeriodicSobolev.toFracSobolev_injective {d m : ℕ} :
    Function.Injective (PeriodicSobolev.toFracSobolev (d := d) (m := m)) := by
  intro u v huv; apply PeriodicSobolev.ext; apply (periodicL2ToVolCLE d zero_lt_one).injective
  have hae : (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (periodicL2ToVolCLE d zero_lt_one u.val) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (periodicL2ToVolCLE d zero_lt_one v.val) := by
    rw [← PeriodicSobolev.val_toFracSobolev u, ← PeriodicSobolev.val_toFracSobolev v, huv]
  apply Lp.ext
  filter_upwards [hae, Complex.ofRealCLM.coeFn_compLpL (periodicL2ToVolCLE d zero_lt_one u.val),
    Complex.ofRealCLM.coeFn_compLpL (periodicL2ToVolCLE d zero_lt_one v.val)] with x h1 h2 h3
  exact Complex.ofReal_injective (h2.symm.trans (h1.trans h3))

/-- Contraction bound `‖u.toFracSobolev‖ ≤ ‖u‖`. -/
theorem PeriodicSobolev.norm_toFracSobolev_le {d m : ℕ} (u : PeriodicSobolev d 1 m) :
    ‖u.toFracSobolev‖ ≤ ‖u‖ :=
  (PeriodicSobolev.toFracSobolev.le_opNorm u).trans <| by
    have hop : ‖(PeriodicSobolev.toFracSobolev : PeriodicSobolev d 1 m →L[ℝ] _)‖ ≤ 1 := by
      dsimp only [PeriodicSobolev.toFracSobolev]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg u)

/-- Reverse norm comparison `‖u‖ ≤ (2 * π) ^ m * ‖u.toFracSobolev‖`. -/
theorem PeriodicSobolev.norm_le_two_pi_pow_mul_toFracSobolev {d m : ℕ}
    (u : PeriodicSobolev d 1 m) : ‖u‖ ≤ (2 * Real.pi) ^ m * ‖u.toFracSobolev‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ((2 * Real.pi) ^ m * ‖u.toFracSobolev‖) ^ 2 := by
    have hpow2 : ((2 * Real.pi) ^ m) ^ 2 = (2 * Real.pi) ^ (2 * m) := by
      rw [← pow_mul, mul_comm m 2]
    rw [mul_pow, hpow2]
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq u)
      ((FracSobolev.hasSum_norm_sq u.toFracSobolev).mul_left ((2 * Real.pi) ^ (2 * m)))
    have hnorm : ‖mFourierCoeff (u.toFracSobolev).val k‖ ^ 2 =
        torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by
      rw [PeriodicSobolev.val_toFracSobolev]; exact sq_norm_ofRealPeriodicLp u.val k
    rw [one_pow, one_mul, hnorm, Real.rpow_natCast]
    calc (1 + periodicFreqSq 1 k) ^ m * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
        ≤ (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (one_add_periodicFreqSq_pow_le m k) (by positivity)
      _ = _ := by ring
  have hrhs : 0 ≤ (2 * Real.pi) ^ m * ‖u.toFracSobolev‖ :=
    mul_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi) m) (norm_nonneg _)
  nlinarith [norm_nonneg u, hrhs]

private theorem sq_norm_add_conj_div_two_le (a b : ℂ) :
    ‖(a + conj b) / 2‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [norm_div, Complex.norm_ofNat, div_pow]
  have htri : ‖a + conj b‖ ≤ ‖a‖ + ‖b‖ := by
    simpa only [Complex.norm_conj] using norm_add_le a (conj b)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem mFourierCoeff_re_lp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    mFourierCoeff (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d))) f)) k =
      (mFourierCoeff f k + conj (mFourierCoeff f (-k))) / 2 := by
  let fConj := (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume f
  have hae : (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d))) f) :
        UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ((1 / 2 : ℂ) • (f + fConj) : Lp ℂ 2 volume) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 volume f),
      Complex.reCLM.coeFn_compLpL f, Lp.coeFn_smul (1 / 2 : ℂ) (f + fConj), Lp.coeFn_add f fConj,
      (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f] with x h1 h2 h3 h4 h5
    have hre_eq : Complex.ofRealCLM (Complex.reCLM (f x)) = (f x + conj (f x)) / 2 := by
      apply Complex.ext <;> simp
    have hcj (z : ℂ) : (Complex.conjCLE.toContinuousLinearMap) z = conj z := rfl
    rw [h1, h2, hre_eq, h3, Pi.smul_apply, h4, Pi.add_apply, h5, hcj]
    simp only [smul_eq_mul]
    ring
  rw [mFourierCoeff_congr_ae hae k, mFourierCoeff_smul_lp, mFourierCoeff_add_lp]
  have hconj : mFourierCoeff fConj k = conj (mFourierCoeff f (-k)) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hcj (z : ℂ) : (Complex.conjCLE.toContinuousLinearMap) z = conj z := rfl
    have h1 : ∫ x, mFourier (-k) x • fConj x = ∫ x, conj (mFourier (- -k) x • f x) :=
      integral_congr_ae (((Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f).mono
        fun x hx ↦ by
          dsimp only [fConj]
          rw [hx]
          dsimp only
          rw [hcj]; simp only [neg_neg, smul_eq_mul, map_mul, ← mFourier_neg])
    rw [h1]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (((Lp.memLp f).integrable one_le_two).bdd_smul 1
        (mFourier (- -k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_mFourier_apply _ x).le))
  rw [hconj]; ring

private def rePeriodicLp {d m : ℕ} (f : FracSobolev (Fin d) (m : ℝ)) :
    Lp ℝ 2 (periodicBoxMeasure d 1) :=
  (periodicL2ToVolCLE d zero_lt_one).symm
    (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d))) f.val)

private theorem sq_norm_rePeriodicLp {d m : ℕ} (f : FracSobolev (Fin d) (m : ℝ)) (k : Fin d → ℤ) :
    torusCosCoeff (rePeriodicLp f) k ^ 2 + torusSinCoeff (rePeriodicLp f) k ^ 2 =
      ‖(mFourierCoeff f.val k + conj (mFourierCoeff f.val (-k))) / 2‖ ^ 2 := by
  rw [← sq_norm_ofRealPeriodicLp]
  have hcomp : ofRealPeriodicLp (rePeriodicLp f) =
      Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
        (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d))) f.val) := by
    simp only [ofRealPeriodicLp, rePeriodicLp, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcomp, mFourierCoeff_re_lp]

private theorem memPeriodicSobolev_rePeriodicLp {d m : ℕ} (f : FracSobolev (Fin d) (m : ℝ)) :
    MemPeriodicSobolev 1 m (rePeriodicLp f) := by
  rw [← memFracSobolev_ofReal_iff_memPeriodicSobolev, memFracSobolev_iff]
  change Summable fun k : Fin d → ℤ ↦ torusBracketSq k ^ (m : ℝ) *
    ‖mFourierCoeff (ofRealPeriodicLp (rePeriodicLp f)) k‖ ^ 2
  have hneg : Summable fun k : Fin d → ℤ ↦
      torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f.val (-k)‖ ^ 2 :=
    ((Equiv.neg (Fin d → ℤ)).summable_iff.2 ((memFracSobolev_iff (m : ℝ) f.val).1 f.mem)).congr
      fun k ↦ by simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg (m : ℝ) k) (sq_nonneg _)) (fun k ↦ ?_)
    ((((memFracSobolev_iff (m : ℝ) f.val).1 f.mem).add hneg).div_const 2)
  rw [sq_norm_ofRealPeriodicLp, sq_norm_rePeriodicLp]
  calc torusBracketSq k ^ (m : ℝ) *
        ‖(mFourierCoeff f.val k + conj (mFourierCoeff f.val (-k))) / 2‖ ^ 2
      ≤ torusBracketSq k ^ (m : ℝ) *
          ((‖mFourierCoeff f.val k‖ ^ 2 + ‖mFourierCoeff f.val (-k)‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (sq_norm_add_conj_div_two_le _ _)
          (torusBracketSq_rpow_nonneg (m : ℝ) k)
    _ = _ := by ring

/-- Continuous real-linear projection `FracSobolev (Fin d) m →L[ℝ] PeriodicSobolev d 1 m`
by taking the real part. -/
def FracSobolev.toPeriodicSobolevRe {d m : ℕ} :
    FracSobolev (Fin d) (m : ℝ) →L[ℝ] PeriodicSobolev d 1 m :=
  let g : FracSobolev (Fin d) (m : ℝ) → PeriodicSobolev d 1 m := fun f ↦
    ⟨rePeriodicLp f, memPeriodicSobolev_rePeriodicLp f⟩
  LinearMap.mkContinuous
    { toFun := g
      map_add' := fun f₁ f₂ ↦ PeriodicSobolev.ext <| by
        change rePeriodicLp (f₁ + f₂) = rePeriodicLp f₁ + rePeriodicLp f₂
        simp only [rePeriodicLp, FracSobolev.val_add, map_add]
      map_smul' := fun r f ↦ PeriodicSobolev.ext <| by
        change rePeriodicLp (r • f) = r • rePeriodicLp f
        dsimp only [rePeriodicLp]
        have hval : (r • f).val = (r : ℂ) • f.val := by
          rw [← Complex.coe_smul r f, FracSobolev.val_smul]
        have hre : Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))
            ((r : ℂ) • f.val) = r • Complex.reCLM.compLpL 2 volume f.val := by
          apply Lp.ext
          filter_upwards [Complex.reCLM.coeFn_compLpL ((r : ℂ) • f.val),
            Lp.coeFn_smul r (Complex.reCLM.compLpL 2 volume f.val),
            Complex.reCLM.coeFn_compLpL f.val, Lp.coeFn_smul (r : ℂ) f.val] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3, h4]
          simp only [Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hval, hre, map_smul] }
    ((2 * Real.pi) ^ m) fun f ↦ by
      change ‖g f‖ ≤ (2 * Real.pi) ^ m * ‖f‖
      have hsq : ‖g f‖ ^ 2 ≤ ((2 * Real.pi) ^ m * ‖f‖) ^ 2 := by
        have hpow2 : ((2 * Real.pi) ^ m) ^ 2 = (2 * Real.pi) ^ (2 * m) := by
          rw [← pow_mul, mul_comm m 2]
        rw [mul_pow, hpow2]
        have hneg : HasSum (fun k : Fin d → ℤ ↦
              torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f.val (-k)‖ ^ 2) (‖f‖ ^ 2) :=
          ((Equiv.neg (Fin d → ℤ)).hasSum_iff.2 (FracSobolev.hasSum_norm_sq f)).congr_fun
            fun k ↦ by simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg]
        have hrhs : HasSum (fun k : Fin d → ℤ ↦ (2 * Real.pi) ^ (2 * m) *
              ((torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f.val k‖ ^ 2 +
                torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f.val (-k)‖ ^ 2) / 2))
            ((2 * Real.pi) ^ (2 * m) * ‖f‖ ^ 2) := by
          have hadd := ((FracSobolev.hasSum_norm_sq f).add hneg).div_const 2
          rw [add_self_div_two] at hadd; exact hadd.mul_left ((2 * Real.pi) ^ (2 * m))
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (g f)) hrhs
        change 1 ^ d * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff (rePeriodicLp f) k ^ 2 + torusSinCoeff (rePeriodicLp f) k ^ 2) ≤ _
        rw [one_pow, one_mul, sq_norm_rePeriodicLp]
        calc (1 + periodicFreqSq 1 k) ^ m *
              ‖(mFourierCoeff f.val k + conj (mFourierCoeff f.val (-k))) / 2‖ ^ 2
            ≤ (2 * Real.pi) ^ (2 * m) * torusBracketSq k ^ m *
                ((‖mFourierCoeff f.val k‖ ^ 2 + ‖mFourierCoeff f.val (-k)‖ ^ 2) / 2) :=
              mul_le_mul (one_add_periodicFreqSq_pow_le m k) (sq_norm_add_conj_div_two_le _ _)
                (sq_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (torusBracketSq_pos k).le m))
          _ = _ := by rw [Real.rpow_natCast]; ring
      have hrhs : 0 ≤ (2 * Real.pi) ^ m * ‖f‖ :=
        mul_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi) m) (norm_nonneg f)
      nlinarith [norm_nonneg (g f), hrhs]

@[simp] theorem FracSobolev.toPeriodicSobolevRe_toFracSobolev {d m : ℕ}
    (u : PeriodicSobolev d 1 m) : u.toFracSobolev.toPeriodicSobolevRe = u := by
  apply PeriodicSobolev.ext; apply (periodicL2ToVolCLE d zero_lt_one).injective
  change (periodicL2ToVolCLE d zero_lt_one) (rePeriodicLp u.toFracSobolev) = _
  simp only [rePeriodicLp, ContinuousLinearEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (u.toFracSobolev).val,
    Complex.ofRealCLM.coeFn_compLpL (periodicL2ToVolCLE d zero_lt_one u.val)] with x h1 h2
  change _ = periodicL2ToVolCLE d zero_lt_one u.val x
  rw [h1, PeriodicSobolev.val_toFracSobolev]
  change (Complex.ofRealCLM.compLpL 2 volume (periodicL2ToVolCLE d zero_lt_one u.val) x).re = _
  rw [h2]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- Operator-norm bound `‖f.toPeriodicSobolevRe‖ ≤ (2 * π) ^ m * ‖f‖`. -/
theorem FracSobolev.norm_toPeriodicSobolevRe_le {d m : ℕ} (f : FracSobolev (Fin d) (m : ℝ)) :
    ‖f.toPeriodicSobolevRe‖ ≤ (2 * Real.pi) ^ m * ‖f‖ :=
  (FracSobolev.toPeriodicSobolevRe.le_opNorm f).trans <| by
    have hop : ‖(FracSobolev.toPeriodicSobolevRe : FracSobolev (Fin d) (m : ℝ) →L[ℝ] _)‖ ≤
        (2 * Real.pi) ^ m := by
      dsimp only [FracSobolev.toPeriodicSobolevRe]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _
    exact mul_le_mul_of_nonneg_right hop (norm_nonneg f)

end PeriodicSobolevBridge

/-! ### 8. Single-Mode Witnesses and Order-Separation Counterexamples -/

section Witnesses

namespace FracSobolev

variable {d : Type*} [Fintype d]

private theorem mFourierCoeff_smul_mFourier_toLp (k n : d → ℤ) (c : ℂ) :
    mFourierCoeff (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ
      (c • mFourier k)) n = if n = k then c else 0 := by
  let fCont : C(UnitAddTorus d, ℂ) := c • mFourier k
  have hae : ((ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ fCont :
      Lp ℂ 2 volume) : UnitAddTorus d → ℂ) =ᵐ[volume] fCont := ContinuousMap.coeFn_toLp volume fCont
  rw [mFourierCoeff_congr_ae hae n]
  change mFourierCoeff (fun x ↦ c * mFourier k x) n = _
  rw [show (fun x : UnitAddTorus d ↦ c * mFourier k x) = c • (mFourier k : UnitAddTorus d → ℂ)
      from rfl, mFourierCoeff_smul, smul_eq_mul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hn : n = k
  · subst hn; simp
  · simp [hn]

/-- **Single Fourier mode** `c • mFourier k` viewed inside `FracSobolev d s`. -/
def singleMode (s : ℝ) (k : d → ℤ) (c : ℂ) : FracSobolev d s :=
  ⟨ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus d)) ℂ (c • mFourier k), by
    rw [memFracSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    have hnk : n ≠ k := by simpa using hn
    rw [mFourierCoeff_smul_mFourier_toLp k n c]; simp [hnk]⟩

@[simp] theorem mFourierCoeff_singleMode (s : ℝ) (k n : d → ℤ) (c : ℂ) :
    mFourierCoeff (singleMode s k c).val n = if n = k then c else 0 :=
  mFourierCoeff_smul_mFourier_toLp k n c

/-- Exact norm formula `‖singleMode s k c‖ = torusBracketSq k ^ (s / 2) * ‖c‖`. -/
theorem norm_singleMode (s : ℝ) (k : d → ℤ) (c : ℂ) :
    ‖singleMode s k c‖ = torusBracketSq k ^ (s / 2) * ‖c‖ := by
  have hts := hasSum_norm_sq (singleMode s k c)
  have hsingle : HasSum (fun n : d → ℤ ↦
      torusBracketSq n ^ s * ‖mFourierCoeff (singleMode s k c).val n‖ ^ 2)
      (torusBracketSq k ^ s * ‖c‖ ^ 2) := by
    refine (hasSum_ite_eq k (torusBracketSq k ^ s * ‖c‖ ^ 2)).congr_fun fun n ↦ ?_
    rw [mFourierCoeff_singleMode]; by_cases hn : n = k <;> simp [hn]
  have hsq : ‖singleMode s k c‖ ^ 2 = (torusBracketSq k ^ (s / 2) * ‖c‖) ^ 2 := by
    rw [hts.unique hsingle, mul_pow, ← Real.rpow_two (torusBracketSq k ^ _),
      ← Real.rpow_mul (torusBracketSq_pos k).le]
    congr 2; ring
  nlinarith [norm_nonneg (singleMode s k c),
    mul_nonneg (torusBracketSq_rpow_nonneg (s / 2) k) (norm_nonneg c)]

/-- `singleMode s k c` is nonzero whenever `c ≠ 0`. -/
theorem singleMode_ne_zero (s : ℝ) (k : d → ℤ) {c : ℂ} (hc : c ≠ 0) :
    singleMode s k c ≠ 0 := fun h ↦ by
  have hcoeff := congrArg (fun u : FracSobolev d s ↦ mFourierCoeff u.val k) h
  rw [mFourierCoeff_singleMode, val_zero, mFourierCoeff_zero_lp] at hcoeff; simp [hc] at hcoeff

/-- **Non-vacuity witness** on `UnitAddTorus (Fin 2)`: `FracSobolev (Fin 2) s` contains a nonzero
element of norm `3 ^ (s / 2)`. -/
theorem exists_nonzero_finTwo (s : ℝ) :
    ∃ u : FracSobolev (Fin 2) s, u ≠ 0 ∧ ‖u‖ = (3 : ℝ) ^ (s / 2) := by
  refine ⟨singleMode s (fun _ ↦ 1) 1, singleMode_ne_zero s _ one_ne_zero, ?_⟩
  rw [norm_singleMode, norm_one, mul_one]
  have hb : torusBracketSq (fun _ : Fin 2 ↦ (1 : ℤ)) = 3 := by
    simp only [torusBracketSq_apply, Int.cast_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
  rw [hb]

/-- **Strict order separation** on `UnitAddTorus (Fin 2)`: for any `s₁ < s₂` with `0 < s₂`, there
exists an element `u : FracSobolev (Fin 2) s₁` not belonging to `MemFracSobolev s₂`. -/
theorem exists_memFracSobolev_not_memFracSobolev {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hlt : s₁ < s₂) :
    ∃ u : FracSobolev (Fin 2) s₁, ¬ MemFracSobolev s₂ u.val := by
  classical
  let t : ℝ := max s₁ 0
  have ht0 : 0 ≤ t := le_max_right s₁ 0
  have hts₁ : s₁ ≤ t := le_max_left s₁ 0
  have hlt' : t < s₂ := max_lt hlt hs₂
  let mode : ℕ → (Fin 2 → ℤ) := fun n ↦ ![((2 ^ n : ℕ) : ℤ), 0]
  have hmode_inj : Function.Injective mode := fun a b hab ↦ by
    have h0 := congrFun hab 0; simp only [mode, Matrix.cons_val_zero] at h0
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h0)
  let amp : ℕ → ℂ := fun n ↦ ((torusBracketSq (mode n) ^ (-((t + s₂) / 4)) : ℝ) : ℂ)
  let c : (Fin 2 → ℤ) → ℂ := fun k ↦ if h : ∃ n : ℕ, mode n = k then amp h.choose else 0
  have hc_mode (n : ℕ) : c (mode n) = amp n := by
    simp only [c]; split_ifs with h'
    · exact congrArg amp (hmode_inj h'.choose_spec)
    · exfalso; exact h' ⟨n, rfl⟩
  have hbr_ge (n : ℕ) : (4 : ℝ) ^ n ≤ torusBracketSq (mode n) := by
    rw [torusBracketSq_apply, Fin.sum_univ_two]
    simp only [mode, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_pow, Nat.cast_ofNat,
      Int.cast_pow, Int.cast_ofNat, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [← pow_mul, mul_comm n 2, show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
    linarith
  have hamp_norm (n : ℕ) : ‖amp n‖ ^ 2 = torusBracketSq (mode n) ^ (-((t + s₂) / 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg _ _),
      ← Real.rpow_two (torusBracketSq (mode n) ^ _), ← Real.rpow_mul (torusBracketSq_pos _).le]
    congr 2; ring
  have hsum_nat : Summable fun n : ℕ ↦ torusBracketSq (mode n) ^ t * ‖amp n‖ ^ 2 := by
    have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(s₂ - t))) ^ n :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (torusBracketSq_rpow_nonneg t _) (sq_nonneg _)) (fun n ↦ ?_) hgeom
    rw [hamp_norm, ← torusBracketSq_rpow_add, show t + -((t + s₂) / 2) = -((s₂ - t) / 2) by ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (hbr_ge n) (by linarith)).trans_eq ?_
    calc ((4 : ℝ) ^ n) ^ (-((s₂ - t) / 2))
        = (((2 : ℝ) ^ (2 : ℝ)) ^ (n : ℝ)) ^ (-((s₂ - t) / 2)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ) * (-((s₂ - t) / 2))) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← mul_assoc]
      _ = (2 : ℝ) ^ ((-(s₂ - t)) * (n : ℝ)) := by congr 1; ring
      _ = ((2 : ℝ) ^ (-(s₂ - t))) ^ n := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_t : Summable fun k : Fin 2 → ℤ ↦ torusBracketSq k ^ t * ‖c k‖ ^ 2 := by
    refine (Function.Injective.summable_iff hmode_inj fun k hk ↦ ?_).1
      (hsum_nat.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [hc_mode])
    have hc0 : c k = 0 := by
      simp only [c]; split_ifs with h'
      · exfalso; exact hk ⟨h'.choose, h'.choose_spec⟩
      · rfl
    simp [hc0]
  let u_t : FracSobolev (Fin 2) t := ofCoefficientsOfNonneg ht0 c hsum_t
  refine ⟨toLower hts₁ u_t, fun hu2 ↦ ?_⟩
  rw [memFracSobolev_iff] at hu2
  have hnat2 : Summable fun n : ℕ ↦ torusBracketSq (mode n) ^ s₂ * ‖amp n‖ ^ 2 :=
    (hu2.comp_injective hmode_inj).congr fun n ↦ by
      dsimp only [Function.comp_apply, u_t]
      rw [val_toLower, mFourierCoeff_ofCoefficientsOfNonneg, hc_mode]
  have hge1 : ∀ n : ℕ, 1 ≤ torusBracketSq (mode n) ^ s₂ * ‖amp n‖ ^ 2 := fun n ↦ by
    rw [hamp_norm, ← torusBracketSq_rpow_add, show s₂ + -((t + s₂) / 2) = (s₂ - t) / 2 by ring]
    exact one_le_torusBracketSq_rpow (by linarith) (mode n)
  linarith [ge_of_tendsto hnat2.tendsto_atTop_zero (Eventually.of_forall hge1)]

/-- Concrete separation witness: there exists an element of `FracSobolev (Fin 2) 0` not belonging
to `MemFracSobolev 1`. -/
theorem exists_zero_not_one_finTwo :
    ∃ u : FracSobolev (Fin 2) 0, ¬ MemFracSobolev 1 u.val :=
  exists_memFracSobolev_not_memFracSobolev zero_lt_one zero_lt_one

end FracSobolev

end Witnesses

end UnitAddTorus
