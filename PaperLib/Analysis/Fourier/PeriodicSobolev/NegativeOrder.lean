module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Negative-Order Zero-Mean Periodic Sobolev Spaces and Wasserstein Comparison

This module develops the zero-mean negative-order periodic Sobolev Hilbert spaces
`PeriodicNegSobolev d L s` ($\dot{H}^{-s}_{\mathrm{per}}([0, L]^d)$) for arbitrary dimension
`d : ℕ`, period `L > 0`, and real order `s : ℝ`, general-dimension Hilbert–Schmidt lattice
summability for `s > d / 2`, duality pairing and Hilbert-basis Parseval identities, measure
difference embeddings `measureDiffNegSobolev`, and the Wasserstein-$W_2$ comparison bound for
`s > d / 2 + 1`.

## Main declarations

* `UnitAddTorus.MemPeriodicNegSobolev`, `UnitAddTorus.PeriodicNegSobolev`,
  `UnitAddTorus.PeriodicNegSobolev.norm_sq_eq_tsum`, `UnitAddTorus.PeriodicNegSobolev.cosCoeffCLM`,
  `UnitAddTorus.PeriodicNegSobolev.sinCoeffCLM`, `UnitAddTorus.PeriodicNegSobolev.toLower`:
  zero-mean negative-order periodic Sobolev Hilbert spaces and continuous inclusions.
* `UnitAddTorus.summable_inv_one_add_periodicFreqSq_rpow`,
  `UnitAddTorus.summable_periodicFreqSq_mul_inv_one_add_periodicFreqSq_rpow`: general-dimension
  Hilbert–Schmidt lattice summability ($s > d/2$) and gradient-weighted summability ($s > d/2 + 1$).
* `UnitAddTorus.PeriodicNegSobolev.rieszNegToPos`, `UnitAddTorus.PeriodicNegSobolev.dualPairing`,
  `UnitAddTorus.PeriodicNegSobolev.hasSum_sq_dualPairing_hilbertBasis`,
  `UnitAddTorus.PeriodicNegSobolev.periodicZeroMeanSubspaceEquiv`,
  `UnitAddTorus.PeriodicNegSobolev.dualPairingSobolev`: Riesz isomorphism, duality pairing,
  Cauchy–Schwarz, Hilbert-basis Parseval identity, and $\dot{H}^m_{\mathrm{per}}$ identification.
* `UnitAddTorus.measureCosCoeff`, `UnitAddTorus.measureSinCoeff`,
  `UnitAddTorus.measureDiffNegSobolev`: Fourier coefficients of finite measures and embedding of
  equal-mass measure differences into $\dot{H}^{-s}_{\mathrm{per}}([0, L]^d)$ for $s > d/2$.
* `UnitAddTorus.norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq`,
  `UnitAddTorus.exists_norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq`,
  `UnitAddTorus.norm_measureDiffNegSobolev_map_ofLp_sq_le_mul_wassersteinEDist_sq`,
  `UnitAddTorus.pos_norm_measureDiffNegSobolev_dirac_volume`: Wasserstein-$W_2$ comparison bounds
  for $s > d/2 + 1$ and concrete nontriviality witness.

## References

* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Zero-Mean Negative-Order Periodic Sobolev Space `PeriodicNegSobolev d L s` -/

section NegSobolevSpace

/-- Membership predicate characterizing real cosine/sine Fourier coefficient sequences in
$\dot{H}^{-s}_{\mathrm{per}}([0, L]^d)$: even cosine coefficients, odd sine coefficients, zero mean
(`c 0 = 0`), and `Summable (fun k ↦ (1 + periodicFreqSq L k) ^ (-s) * (c k ^ 2 + sCoeff k ^ 2))`. -/
def MemPeriodicNegSobolev {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧ c 0 = 0 ∧
  Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ (-s) * (c k ^ 2 + sCoeff k ^ 2)

/-- Definitional unfolding of `MemPeriodicNegSobolev`. -/
theorem memPeriodicNegSobolev_def {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicNegSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧ c 0 = 0 ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ (-s) * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

/-- Characterization of `MemPeriodicNegSobolev`. -/
@[simp] theorem memPeriodicNegSobolev_iff {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicNegSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧ c 0 = 0 ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ (-s) * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

private theorem one_add_periodicFreqSq_rpow_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

/-- The zero coefficient sequence belongs to `MemPeriodicNegSobolev L s`. -/
theorem memPeriodicNegSobolev_zero (d : ℕ) (L s : ℝ) : MemPeriodicNegSobolev (d := d) L s 0 0 :=
  ⟨fun _ ↦ rfl, fun _ ↦ neg_zero.symm, rfl, by simp⟩

/-- `MemPeriodicNegSobolev` is closed under pointwise addition. -/
theorem MemPeriodicNegSobolev.add {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicNegSobolev L s c₁ s₁) (h₂ : MemPeriodicNegSobolev L s c₂ s₂) :
    MemPeriodicNegSobolev L s (c₁ + c₂) (s₁ + s₂) := by
  rcases h₁ with ⟨hc₁, hs₁, hc0₁, hsum₁⟩; rcases h₂ with ⟨hc₂, hs₂, hc0₂, hsum₂⟩
  refine ⟨fun k ↦ by simp [hc₁ k, hc₂ k], fun k ↦ by simp [hs₁ k, hs₂ k]; ring,
    by simp [hc0₁, hc0₂], Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L (-s) k).le (by positivity))
      (fun k ↦ ?_) ((hsum₁.add hsum₂).mul_left 2)⟩
  have hw := (one_add_periodicFreqSq_rpow_pos L (-s) k).le
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (c₁ k - c₂ k), sq_nonneg (s₁ k - s₂ k)]

/-- `MemPeriodicNegSobolev` is closed under scalar multiplication. -/
theorem MemPeriodicNegSobolev.smul {d : ℕ} {L s : ℝ} (r : ℝ) {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicNegSobolev L s c sCoeff) :
    MemPeriodicNegSobolev L s (r • c) (r • sCoeff) := by
  rcases h with ⟨hc, hs, hc0, hsum⟩
  exact ⟨fun k ↦ by simp [hc k], fun k ↦ by simp [hs k], by simp [hc0],
    (hsum.mul_left (r ^ 2)).congr fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- `MemPeriodicNegSobolev` is closed under negation. -/
theorem MemPeriodicNegSobolev.neg {d : ℕ} {L s : ℝ} {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicNegSobolev L s c sCoeff) : MemPeriodicNegSobolev L s (-c) (-sCoeff) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- `MemPeriodicNegSobolev` is closed under subtraction. -/
theorem MemPeriodicNegSobolev.sub {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicNegSobolev L s c₁ s₁) (h₂ : MemPeriodicNegSobolev L s c₂ s₂) :
    MemPeriodicNegSobolev L s (c₁ - c₂) (s₁ - s₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Regularity monotonicity for negative-order Sobolev sequences (`s₁ ≤ s₂`). -/
theorem MemPeriodicNegSobolev.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c sCoeff : (Fin d → ℤ) → ℝ} (hu : MemPeriodicNegSobolev L s₁ c sCoeff) :
    MemPeriodicNegSobolev L s₂ c sCoeff :=
  ⟨hu.1, hu.2.1, hu.2.2.1, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L (-s₂) k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) (neg_le_neg h))
      (by positivity)) hu.2.2.2⟩

/-- **Zero-mean negative-order periodic Sobolev Hilbert space**
$\dot{H}^{-s}_{\mathrm{per}}([0, L]^d)$ of real periodic distributions on the $d$-torus of
period `L : ℝ`, represented by even cosine and odd sine Fourier coefficients with zero mean and
finite weighted energy. -/
@[ext]
structure PeriodicNegSobolev (d : ℕ) (L s : ℝ) where
  /-- Real cosine Fourier coefficients. -/
  cosCoeff : (Fin d → ℤ) → ℝ
  /-- Real sine Fourier coefficients. -/
  sinCoeff : (Fin d → ℤ) → ℝ
  /-- Parity, zero-mean, and weighted $\ell^2$ summability. -/
  mem : MemPeriodicNegSobolev L s cosCoeff sinCoeff

namespace PeriodicNegSobolev

section BasicAccess

variable {d : ℕ} {L s : ℝ}

/-- Cosine Fourier coefficients of `u : PeriodicNegSobolev d L s` are even. -/
theorem cosCoeff_neg (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    u.cosCoeff (-k) = u.cosCoeff k := u.mem.1 k

/-- Sine Fourier coefficients of `u : PeriodicNegSobolev d L s` are odd. -/
theorem sinCoeff_neg (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    u.sinCoeff (-k) = -u.sinCoeff k := u.mem.2.1 k

/-- Zero-frequency cosine coefficient vanishes in `PeriodicNegSobolev d L s`. -/
@[simp] theorem cosCoeff_zero (u : PeriodicNegSobolev d L s) : u.cosCoeff 0 = 0 := u.mem.2.2.1

/-- Zero-frequency sine coefficient vanishes in `PeriodicNegSobolev d L s`. -/
@[simp] theorem sinCoeff_zero (u : PeriodicNegSobolev d L s) : u.sinCoeff 0 = 0 := by
  have h := u.sinCoeff_neg 0; rw [neg_zero] at h; linarith

/-- Weighted $\ell^2$ summability of Fourier coefficients in `PeriodicNegSobolev d L s`. -/
theorem summable_weighted_sq (u : PeriodicNegSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := u.mem.2.2.2

/-- Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ (-s)) ^ (1/2)`. -/
def modeScaleNeg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ (-s))

/-- Definitional unfolding of `modeScaleNeg`. -/
theorem modeScaleNeg_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScaleNeg d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ (-s)) := by rfl

/-- `modeScaleNeg` is nonnegative. -/
theorem modeScaleNeg_nonneg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : 0 ≤ modeScaleNeg d L s k :=
  Real.sqrt_nonneg _

/-- `modeScaleNeg` is strictly positive when `0 < L`. -/
theorem modeScaleNeg_pos {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) :
    0 < modeScaleNeg d L s k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_rpow_pos L (-s) k))

/-- Squared `modeScaleNeg` equals `L ^ d * (1 + periodicFreqSq L k) ^ (-s)` when `0 ≤ L`. -/
theorem modeScaleNeg_sq {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScaleNeg d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ (-s) :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_rpow_pos L (-s) k).le)

instance instZero : Zero (PeriodicNegSobolev d L s) := ⟨⟨0, 0, memPeriodicNegSobolev_zero d L s⟩⟩

instance instAdd : Add (PeriodicNegSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff + v.cosCoeff, u.sinCoeff + v.sinCoeff, u.mem.add v.mem⟩⟩

instance instNeg : Neg (PeriodicNegSobolev d L s) :=
  ⟨fun u ↦ ⟨-u.cosCoeff, -u.sinCoeff, u.mem.neg⟩⟩

instance instSub : Sub (PeriodicNegSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff - v.cosCoeff, u.sinCoeff - v.sinCoeff, u.mem.sub v.mem⟩⟩

instance instSMulReal : SMul ℝ (PeriodicNegSobolev d L s) :=
  ⟨fun c u ↦ ⟨c • u.cosCoeff, c • u.sinCoeff, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicNegSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicNegSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Cosine coefficients of `0` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem zero_cosCoeff (k : Fin d → ℤ) : (0 : PeriodicNegSobolev d L s).cosCoeff k = 0 := rfl

/-- Sine coefficients of `0` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem zero_sinCoeff (k : Fin d → ℤ) : (0 : PeriodicNegSobolev d L s).sinCoeff k = 0 := rfl

/-- Cosine coefficients of `u + v` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem add_cosCoeff (u v : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (u + v).cosCoeff k = u.cosCoeff k + v.cosCoeff k := rfl

/-- Sine coefficients of `u + v` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem add_sinCoeff (u v : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (u + v).sinCoeff k = u.sinCoeff k + v.sinCoeff k := rfl

/-- Cosine coefficients of `-u` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem neg_cosCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (-u).cosCoeff k = -u.cosCoeff k := rfl

/-- Sine coefficients of `-u` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem neg_sinCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (-u).sinCoeff k = -u.sinCoeff k := rfl

/-- Cosine coefficients of `u - v` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem sub_cosCoeff (u v : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (u - v).cosCoeff k = u.cosCoeff k - v.cosCoeff k := rfl

/-- Sine coefficients of `u - v` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem sub_sinCoeff (u v : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (u - v).sinCoeff k = u.sinCoeff k - v.sinCoeff k := rfl

/-- Cosine coefficients of `c • u` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem smul_cosCoeff (c : ℝ) (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (c • u).cosCoeff k = c * u.cosCoeff k := rfl

/-- Sine coefficients of `c • u` in `PeriodicNegSobolev d L s`. -/
@[simp] theorem smul_sinCoeff (c : ℝ) (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (c • u).sinCoeff k = c * u.sinCoeff k := rfl

instance instAddCommGroup : AddCommGroup (PeriodicNegSobolev d L s) :=
  Function.Injective.addCommGroup
    (fun u : PeriodicNegSobolev d L s ↦ (u.cosCoeff, u.sinCoeff))
    (fun _ _ h ↦ PeriodicNegSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ Prod.ext (funext fun k ↦ (nsmul_eq_mul n (u.cosCoeff k)).symm)
      (funext fun k ↦ (nsmul_eq_mul n (u.sinCoeff k)).symm))
    (fun u n ↦ Prod.ext (funext fun k ↦ (Int.cast_smul_eq_zsmul ℝ n (u.cosCoeff k)))
      (funext fun k ↦ (Int.cast_smul_eq_zsmul ℝ n (u.sinCoeff k))))

instance instModuleReal : Module ℝ (PeriodicNegSobolev d L s) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : PeriodicNegSobolev d L s ↦ (u.cosCoeff, u.sinCoeff), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ PeriodicNegSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    fun _ _ ↦ rfl

end BasicAccess

section HilbertInstances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem memℓp_weightedCoeffs (u : PeriodicNegSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScaleNeg d L s k * u.cosCoeff k,
        modeScaleNeg d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.summable_weighted_sq.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScaleNeg d L s k * u.cosCoeff k,
      modeScaleNeg d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScaleNeg_sq hL.out.le]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicNegSobolev d L s` into the real `ℓ²` sequence space of
weighted cosine/sine Fourier coefficient pairs. -/
def toSeq : PeriodicNegSobolev d L s →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScaleNeg d L s k * u.cosCoeff k, modeScaleNeg d L s k * u.sinCoeff k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScaleNeg d L s k * (u + v).cosCoeff k =
        modeScaleNeg d L s k * u.cosCoeff k + modeScaleNeg d L s k * v.cosCoeff k
      rw [add_cosCoeff, mul_add]
    · change modeScaleNeg d L s k * (u + v).sinCoeff k =
        modeScaleNeg d L s k * u.sinCoeff k + modeScaleNeg d L s k * v.sinCoeff k
      rw [add_sinCoeff, mul_add]
  map_smul' c u := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScaleNeg d L s k * (c • u).cosCoeff k =
        c * (modeScaleNeg d L s k * u.cosCoeff k)
      rw [smul_cosCoeff]; ring
    · change modeScaleNeg d L s k * (c • u).sinCoeff k =
        c * (modeScaleNeg d L s k * u.sinCoeff k)
      rw [smul_sinCoeff]; ring

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (s := s)) := fun u v huv ↦ by
  apply PeriodicNegSobolev.ext <;> funext k <;>
    refine mul_left_cancel₀ (modeScaleNeg_pos hL.out s k).ne' ?_
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).1) huv
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).2) huv

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicNegSobolev d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicNegSobolev d L s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicNegSobolev d L s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (s := s))

/-- Real Fourier Parseval formula for the inner product on `PeriodicNegSobolev d L s`. -/
theorem hasSum_inner (u v : PeriodicNegSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_; symm
  change ⟪(WithLp.toLp 2 (modeScaleNeg d L s k * u.cosCoeff k,
      modeScaleNeg d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScaleNeg d L s k * v.cosCoeff k,
      modeScaleNeg d L s k * v.sinCoeff k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  calc modeScaleNeg d L s k * v.cosCoeff k * (modeScaleNeg d L s k * u.cosCoeff k) +
        modeScaleNeg d L s k * v.sinCoeff k * (modeScaleNeg d L s k * u.sinCoeff k)
      = modeScaleNeg d L s k ^ 2 *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by
        rw [modeScaleNeg_sq hL.out.le s k]

/-- Inner product on `PeriodicNegSobolev d L s` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicNegSobolev d L s) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
        (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicNegSobolev d L s`. -/
theorem hasSum_norm_sq (u : PeriodicNegSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicNegSobolev d L s`. -/
theorem norm_sq_eq_tsum (u : PeriodicNegSobolev d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun k ↦ by ring

private theorem isClosed_range_toSeq :
    IsClosed (Set.range (toSeq (d := d) (L := L) (s := s))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have heval (k : Fin d → ℤ) :
      Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ z k) := by
    rw [Metric.continuous_iff]
    exact fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ by
      rw [dist_eq_norm] at hw ⊢; exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
  have hcoord (k : Fin d → ℤ) : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
    simpa only [Function.comp_def, hu] using ((heval k).tendsto y).comp hfy
  let c : (Fin d → ℤ) → ℝ := fun k ↦ (modeScaleNeg d L s k)⁻¹ * (WithLp.ofLp (y k)).1
  let sCoeff : (Fin d → ℤ) → ℝ := fun k ↦ (modeScaleNeg d L s k)⁻¹ * (WithLp.ofLp (y k)).2
  have hL2 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hcos_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).cosCoeff k) atTop (𝓝 (c k)) := by
    refine (((continuous_fst.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScaleNeg d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScaleNeg d L s k)⁻¹ * (modeScaleNeg d L s k * (u n).cosCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScaleNeg_pos hL.out s k).ne', one_mul]
  have hsin_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).sinCoeff k) atTop (𝓝 (sCoeff k)) := by
    refine (((continuous_snd.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScaleNeg d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScaleNeg d L s k)⁻¹ * (modeScaleNeg d L s k * (u n).sinCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScaleNeg_pos hL.out s k).ne', one_mul]
  have hmem : MemPeriodicNegSobolev L s c sCoeff := by
    refine ⟨fun k ↦ tendsto_nhds_unique ((hcos_tend (-k)).congr fun n ↦ (u n).cosCoeff_neg k)
      (hcos_tend k), fun k ↦ tendsto_nhds_unique ((hsin_tend (-k)).congr fun n ↦
      (u n).sinCoeff_neg k) (hsin_tend k).neg,
      tendsto_nhds_unique ((hcos_tend 0).congr fun n ↦ (u n).cosCoeff_zero) tendsto_const_nhds, ?_⟩
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.memℓp
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    have hms_ne (k : Fin d → ℤ) : modeScaleNeg d L s k ≠ 0 := (modeScaleNeg_pos hL.out s k).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [c, sCoeff]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hms2 := modeScaleNeg_sq hL.out.le s k
    have hw : (1 + periodicFreqSq L k) ^ (-s) ≠ 0 := (one_add_periodicFreqSq_rpow_pos L (-s) k).ne'
    calc (L ^ d)⁻¹ * ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)
        = (1 + periodicFreqSq L k) ^ (-s) * ((L ^ d * (1 + periodicFreqSq L k) ^ (-s))⁻¹ *
            ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)) := by field_simp [hpos, hw]
      _ = (1 + periodicFreqSq L k) ^ (-s) *
            (((modeScaleNeg d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).1 ^ 2 +
              ((modeScaleNeg d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).2 ^ 2) := by
          rw [← hms2]; field_simp [hms_ne k]
  refine ⟨⟨c, sCoeff, hmem⟩, ?_⟩
  ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change modeScaleNeg d L s k * c k = (WithLp.ofLp (y k)).1
    dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ (modeScaleNeg_pos hL.out s k).ne', one_mul]
  · change modeScaleNeg d L s k * sCoeff k = (WithLp.ofLp (y k)).2
    dsimp only [sCoeff]
    rw [← mul_assoc, mul_inv_cancel₀ (modeScaleNeg_pos hL.out s k).ne', one_mul]

/-- `PeriodicNegSobolev d L s` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (PeriodicNegSobolev d L s) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm (toSeq (d := d) (L := L) (s := s))
      fun _ ↦ rfl).isUniformInducing).2 isClosed_range_toSeq.isComplete

private theorem abs_coeff_le_norm_div (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    |u.cosCoeff k| ≤ (modeScaleNeg d L s k)⁻¹ * ‖u‖ ∧
      |u.sinCoeff k| ≤ (modeScaleNeg d L s k)⁻¹ * ‖u‖ := by
  have hpos := modeScaleNeg_pos hL.out s k
  have hts := hasSum_norm_sq u
  have hle : modeScaleNeg d L s k ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [modeScaleNeg_sq hL.out.le]
    have h1 := hts.summable.le_tsum k fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
      (one_add_periodicFreqSq_rpow_pos L (-s) j).le) (by positivity)
    rwa [hts.tsum_eq] at h1
  have hstep : ∀ x : ℝ, x ^ 2 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 →
      |x| ≤ (modeScaleNeg d L s k)⁻¹ * ‖u‖ := fun x hx ↦ by
    have hsq' : (modeScaleNeg d L s k * |x|) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hle
    exact (le_inv_mul_iff₀ hpos).2 (by nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg x)])
  exact ⟨hstep _ (le_add_of_nonneg_right (sq_nonneg _)),
    hstep _ (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The `k`-th cosine Fourier coefficient as a continuous linear functional. -/
def cosCoeffCLM (k : Fin d → ℤ) : PeriodicNegSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.cosCoeff k, fun u v ↦ add_cosCoeff u v k⟩, fun c u ↦ smul_cosCoeff c u k⟩
    (modeScaleNeg d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).1

/-- The `k`-th sine Fourier coefficient as a continuous linear functional. -/
def sinCoeffCLM (k : Fin d → ℤ) : PeriodicNegSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.sinCoeff k, fun u v ↦ add_sinCoeff u v k⟩, fun c u ↦ smul_sinCoeff c u k⟩
    (modeScaleNeg d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).2

/-- Evaluation of `cosCoeffCLM`. -/
@[simp] theorem cosCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicNegSobolev d L s) :
    cosCoeffCLM k u = u.cosCoeff k := by rfl

/-- Evaluation of `sinCoeffCLM`. -/
@[simp] theorem sinCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicNegSobolev d L s) :
    sinCoeffCLM k u = u.sinCoeff k := by rfl

/-- Continuous linear inclusion `PeriodicNegSobolev d L s₁ →L[ℝ] PeriodicNegSobolev d L s₂`
for `s₁ ≤ s₂` (reflecting `-s₂ ≤ -s₁`), preserving Fourier coefficients and contracting norm. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicNegSobolev d L s₁ →L[ℝ] PeriodicNegSobolev d L s₂ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩,
      fun _ _ ↦ PeriodicNegSobolev.ext rfl rfl⟩, fun _ _ ↦ PeriodicNegSobolev.ext rfl rfl⟩
    1 fun u ↦ by
      rw [one_mul]
      let u' : PeriodicNegSobolev d L s₂ := ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_le_one_add_periodicFreqSq L k) (neg_le_neg h)) (pow_nonneg hL.out.le d))
        (by positivity)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves `cosCoeff`. -/
@[simp] theorem toLower_cosCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicNegSobolev d L s₁)
    (k : Fin d → ℤ) : (toLower h u).cosCoeff k = u.cosCoeff k := by rfl

/-- `toLower` preserves `sinCoeff`. -/
@[simp] theorem toLower_sinCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicNegSobolev d L s₁)
    (k : Fin d → ℤ) : (toLower h u).sinCoeff k = u.sinCoeff k := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) (L := L) h) := fun _ _ huv ↦
  PeriodicNegSobolev.ext
    (funext fun k ↦ by simpa only [toLower_cosCoeff] using congrArg (fun w ↦ w.cosCoeff k) huv)
    (funext fun k ↦ by simpa only [toLower_sinCoeff] using congrArg (fun w ↦ w.sinCoeff k) huv)

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicNegSobolev d L s₁) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ by
    simpa only [toLower_cosCoeff, toLower_sinCoeff] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_one_add_periodicFreqSq L k) (neg_le_neg h)) (pow_nonneg hL.out.le d))
      (add_nonneg (sq_nonneg (u.cosCoeff k)) (sq_nonneg (u.sinCoeff k))))
    (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- `toLower` at `le_rfl` is the identity. -/
@[simp] theorem toLower_refl (u : PeriodicNegSobolev d L s) : toLower le_rfl u = u := by
  ext k <;> rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : PeriodicNegSobolev d L s₁) :
    toLower h₂ (toLower h₁ u) = toLower (h₁.trans h₂) u := by ext k <;> rfl

end HilbertInstances

end PeriodicNegSobolev

end NegSobolevSpace

/-! ### 2. General-Dimension Hilbert–Schmidt Lattice Summability -/

section LatticeSummability

/-- **General-dimension Hilbert–Schmidt lattice summability**: for every dimension `d : ℕ`,
period `L > 0`, and real exponent `s > (d : ℝ) / 2`,
`∑_{k ∈ ℤ^d} (1 + |2π k / L|²)^{-s} < ∞`. -/
theorem summable_inv_one_add_periodicFreqSq_rpow {d : ℕ} {L s : ℝ}
    (hL : 0 < L) (hs : (d : ℝ) / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ (-s) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  let box : ℕ → Finset (Fin d → ℤ) := fun j ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)
  let shell : ℕ → Finset (Fin d → ℤ) := fun j ↦
    if j = 0 then box 0 else (box j).filter fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|
  let c : ℝ := (2 * Real.pi / L) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos (by positivity) hL)
  let r : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2 * s)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let B : ℕ → ℝ := fun j ↦ if j = 0 then (box 0).card else (5 : ℝ) ^ d * c ^ (-s) * r ^ j
  have hB_sum : Summable B := by
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity) _) hr_lt_one).mul_left
      ((5 : ℝ) ^ d * c ^ (-s))).congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset fun j hj ↦ ?_
    by_contra hj0
    exact hj (by simp [B, r, show j ≠ 0 from by simpa only [Set.mem_singleton_iff] using hj0])
  have hshell_le (j : ℕ) : ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) ≤ B j := by
    by_cases hj : j = 0
    · subst hj; simp only [shell, B, ↓reduceIte]
      calc ∑ k ∈ box 0, (1 + periodicFreqSq L k) ^ (-s)
          ≤ ∑ _k ∈ box 0, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_periodicFreqSq L k) (by linarith)
        _ = ((box 0).card : ℝ) := by simp
    · simp only [shell, B, hj, ↓reduceIte]
      have hcard_box : ((box j).card : ℝ) ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by
        have hIcc : (Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)).card =
            2 * 2 ^ (j + 1) + 1 := by
          rw [Int.card_Icc, show (2 ^ (j + 1) : ℤ) + 1 - -(2 ^ (j + 1) : ℤ) =
              ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have hbox_card : (box j).card = (2 * 2 ^ (j + 1) + 1) ^ d := by
          simp only [box, Fintype.card_piFinset, hIcc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hbox_card, Nat.cast_pow]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hstep : ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ j := by
          push_cast; rw [pow_succ]; linarith
        calc ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ d
            ≤ (5 * (2 : ℝ) ^ j) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep d
          _ = (5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by rw [mul_pow, ← pow_mul, mul_comm j d, pow_mul]
      have hterm : ∀ k ∈ (box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|),
          (1 + periodicFreqSq L k) ^ (-s) ≤ c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j := fun k hk ↦ by
        obtain ⟨-, ⟨i, hi⟩⟩ := Finset.mem_filter.1 hk
        have hki : (2 : ℝ) ^ j ≤ |(k i : ℝ)| := by exact_mod_cast hi
        have hfreq : c * (4 : ℝ) ^ j ≤ periodicFreqSq L k := by
          have hsq : (4 : ℝ) ^ j ≤ (k i : ℝ) ^ 2 := by
            rw [← sq_abs, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
              rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
            exact pow_le_pow_left₀ (by positivity) hki 2
          rw [periodicFreqSq_def]
          exact (show c * (4 : ℝ) ^ j ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 by
            rw [show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = c * (k i : ℝ) ^ 2 by dsimp [c]; ring]
            exact mul_le_mul_of_nonneg_left hsq hc_pos.le).trans
            (Finset.single_le_sum (f := fun r : Fin d ↦ (2 * Real.pi * (k r : ℝ) / L) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith :
          c * (4 : ℝ) ^ j ≤ 1 + periodicFreqSq L k) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow hc_pos.le (by positivity)]
        have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) := by
          rw [← Real.rpow_natCast (4 : ℝ) j]; norm_num
        rw [h4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * s)) j, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hr_eq : ((2 : ℝ) ^ d) ^ j * ((2 : ℝ) ^ (-2 * s)) ^ j = r ^ j := by
        rw [← mul_pow]; congr 1; dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by positivity)]; congr 1; ring
      calc ∑ k ∈ (box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|),
            (1 + periodicFreqSq L k) ^ (-s)
          ≤ (((box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|)).card : ℝ) *
              (c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j) := by simpa using Finset.sum_le_sum hterm
        _ ≤ ((5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j) * (c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j) :=
          mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hcard_box) (by positivity)
        _ = (5 : ℝ) ^ d * c ^ (-s) * r ^ j := by rw [← hr_eq]; ring
  have hcover (k : Fin d → ℤ) : ∃ j : ℕ, k ∈ shell j := by
    by_cases h0 : k ∈ box 0
    · exact ⟨0, by simp [shell, h0]⟩
    · let M : ℕ := Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
      have hM_gt2 : 2 < M := by
        by_contra hle; push Not at hle; apply h0
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
        exact abs_le.1 (by rw [← Int.natCast_natAbs]; exact_mod_cast
          (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs) (Finset.mem_univ i)).trans hle)
      let j : ℕ := Nat.log 2 M
      have hj_pos : 0 < j := Nat.log_pos (by norm_num) (by omega)
      refine ⟨j, ?_⟩
      simp only [shell, hj_pos.ne', ↓reduceIte, Finset.mem_filter, box, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨fun i ↦ abs_le.1 (by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs)
          (Finset.mem_univ i)).trans (Nat.lt_pow_succ_log_self (by norm_num) M).le), ?_⟩
      rcases isEmpty_or_nonempty (Fin d) with hempty | _
      · exfalso; exact h0 (by simp only [box, Fintype.mem_piFinset]; exact fun i ↦ hempty.elim i)
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun i : Fin d ↦ (k i).natAbs
        refine ⟨i, ?_⟩; rw [← Int.natCast_natAbs]
        exact_mod_cast (hi ▸ Nat.pow_log_le_self 2 (by omega : M ≠ 0) : 2 ^ j ≤ (k i).natAbs)
  refine summable_of_sum_le (c := ∑' j : ℕ, B j)
    (fun k ↦ (one_add_periodicFreqSq_rpow_pos L (-s) k).le) fun S ↦ ?_
  choose idx hidx using hcover
  let N := S.sup idx + 1
  have hS_sub : S ⊆ (Finset.range N).biUnion shell := fun k hk ↦
    Finset.mem_biUnion.2 ⟨idx k, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hk)), hidx k⟩
  have hbiUnion_le : ∀ n : ℕ,
      ∑ k ∈ (Finset.range n).biUnion shell, (1 + periodicFreqSq L k) ^ (-s) ≤
        ∑ j ∈ Finset.range n, ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) := by
    intro n; induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hident := Finset.sum_union_inter (s₁ := shell m)
        (s₂ := (Finset.range m).biUnion shell) (f := fun k ↦ (1 + periodicFreqSq L k) ^ (-s))
      have hge : 0 ≤ ∑ k ∈ shell m ∩ (Finset.range m).biUnion shell,
          (1 + periodicFreqSq L k) ^ (-s) :=
        Finset.sum_nonneg fun k _ ↦ (one_add_periodicFreqSq_rpow_pos L (-s) k).le
      linarith
  calc ∑ k ∈ S, (1 + periodicFreqSq L k) ^ (-s)
      ≤ ∑ k ∈ (Finset.range N).biUnion shell, (1 + periodicFreqSq L k) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
          (one_add_periodicFreqSq_rpow_pos L (-s) k).le
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) := hbiUnion_le N
    _ ≤ ∑ j ∈ Finset.range N, B j := Finset.sum_le_sum fun j _ ↦ hshell_le j
    _ ≤ ∑' j : ℕ, B j := hB_sum.sum_le_tsum (Finset.range N) fun j _ ↦ by
        dsimp only [B]; split_ifs <;> positivity

/-- **Gradient-weighted lattice summability**: for every dimension `d : ℕ`, period `L > 0`, and
real exponent `s > (d : ℝ) / 2 + 1`,
`∑_{k ∈ ℤ^d} |2π k / L|² (1 + |2π k / L|²)^{-s} < ∞`. -/
theorem summable_periodicFreqSq_mul_inv_one_add_periodicFreqSq_rpow {d : ℕ} {L s : ℝ}
    (hL : 0 < L) (hs : (d : ℝ) / 2 + 1 < s) :
    Summable fun k : Fin d → ℤ ↦ periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (periodicFreqSq_nonneg L k) (one_add_periodicFreqSq_rpow_pos L (-s) k).le)
    (fun k ↦ ?_) (summable_inv_one_add_periodicFreqSq_rpow hL (by linarith : (d : ℝ) / 2 < s - 1))
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  calc periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)
      ≤ (1 + periodicFreqSq L k) * (1 + periodicFreqSq L k) ^ (-s) :=
        mul_le_mul_of_nonneg_right (by linarith) (one_add_periodicFreqSq_rpow_pos L (-s) k).le
    _ = (1 + periodicFreqSq L k) ^ (1 : ℝ) * (1 + periodicFreqSq L k) ^ (-s) := by
        rw [Real.rpow_one]
    _ = (1 + periodicFreqSq L k) ^ (-(s - 1)) := by rw [← Real.rpow_add hpos]; ring_nf

end LatticeSummability

/-! ### 3. Duality Pairing, Riesz Isomorphism, and Hilbert-Basis Parseval Identity -/

section DualityPairing

namespace PeriodicNegSobolev

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem rpow_mul_sq_rpow_neg {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s)) ^ 2 =
      (1 + periodicFreqSq L k) ^ (-s) := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [sq, ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem rpow_neg_mul_rpow_self {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ (-s) * (1 + periodicFreqSq L k) ^ s = 1 := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]

private def scaleRpowMap (t s₁ s₂ : ℝ)
    (h : ∀ k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ (-s₂) * ((1 + periodicFreqSq L k) ^ t) ^ 2 =
        (1 + periodicFreqSq L k) ^ (-s₁)) :
    PeriodicNegSobolev d L s₁ →ₗ[ℝ] PeriodicNegSobolev d L s₂ where
  toFun u :=
    ⟨fun k ↦ (1 + periodicFreqSq L k) ^ t * u.cosCoeff k,
     fun k ↦ (1 + periodicFreqSq L k) ^ t * u.sinCoeff k,
     ⟨fun k ↦ by dsimp only; rw [periodicFreqSq_neg, u.cosCoeff_neg],
      fun k ↦ by dsimp only; rw [periodicFreqSq_neg, u.sinCoeff_neg, mul_neg],
      by simp,
      u.summable_weighted_sq.congr fun k ↦ by
        have hw : (1 + periodicFreqSq L k) ^ (-s₂) *
            (((1 + periodicFreqSq L k) ^ t * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ t * u.sinCoeff k) ^ 2) =
            ((1 + periodicFreqSq L k) ^ (-s₂) * ((1 + periodicFreqSq L k) ^ t) ^ 2) *
              (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
        rw [hw, h k]⟩⟩
  map_add' u v := PeriodicNegSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).cosCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.cosCoeff k + (1 + periodicFreqSq L k) ^ t * v.cosCoeff k
      rw [add_cosCoeff, mul_add])
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).sinCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.sinCoeff k + (1 + periodicFreqSq L k) ^ t * v.sinCoeff k
      rw [add_sinCoeff, mul_add])
  map_smul' r u := PeriodicNegSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).cosCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.cosCoeff k)
      rw [smul_cosCoeff]; ring)
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).sinCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.sinCoeff k)
      rw [smul_sinCoeff]; ring)

/-- **Riesz isomorphism** identifying `PeriodicNegSobolev d L s` ($\dot{H}^{-s}_{\mathrm{per}}$)
with `PeriodicNegSobolev d L (-s)` ($\dot{H}^{s}_{\mathrm{per}}$) by multiplying Fourier
coefficients by `(1 + periodicFreqSq L k) ^ (-s)`. -/
def rieszNegToPos : PeriodicNegSobolev d L s ≃ₗᵢ[ℝ] PeriodicNegSobolev d L (-s) :=
  let fwd := scaleRpowMap (-s) s (-s) fun k ↦ by
    simpa only [neg_neg] using rpow_mul_sq_rpow_neg L s k
  let inv := scaleRpowMap s (-s) s fun k ↦ by
    simpa only [neg_neg] using rpow_mul_sq_rpow_neg L (-s) k
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ PeriodicNegSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s * v.cosCoeff k) =
            v.cosCoeff k
          rw [← mul_assoc, rpow_neg_mul_rpow_self, one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s * v.sinCoeff k) =
            v.sinCoeff k
          rw [← mul_assoc, rpow_neg_mul_rpow_self, one_mul]))
      (LinearMap.ext fun u ↦ PeriodicNegSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s) * u.cosCoeff k) =
            u.cosCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ s), rpow_neg_mul_rpow_self,
            one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s) * u.sinCoeff k) =
            u.sinCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ s), rpow_neg_mul_rpow_self,
            one_mul]))
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (hasSum_norm_sq (fwd u)).unique ((hasSum_norm_sq u).congr_fun fun k ↦ ?_)
        change L ^ d * (1 + periodicFreqSq L k) ^ (-(-s)) *
            (((1 + periodicFreqSq L k) ^ (-s) * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ (-s) * u.sinCoeff k) ^ 2) = _
        rw [neg_neg]
        calc L ^ d * (1 + periodicFreqSq L k) ^ s *
              (((1 + periodicFreqSq L k) ^ (-s) * u.cosCoeff k) ^ 2 +
                ((1 + periodicFreqSq L k) ^ (-s) * u.sinCoeff k) ^ 2)
            = L ^ d * ((1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s)) ^ 2) *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
          _ = L ^ d * (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
              rw [rpow_mul_sq_rpow_neg]
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

/-- Cosine coefficients of `rieszNegToPos u`. -/
@[simp] theorem rieszNegToPos_cosCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (rieszNegToPos u).cosCoeff k = (1 + periodicFreqSq L k) ^ (-s) * u.cosCoeff k := by rfl

/-- Sine coefficients of `rieszNegToPos u`. -/
@[simp] theorem rieszNegToPos_sinCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (rieszNegToPos u).sinCoeff k = (1 + periodicFreqSq L k) ^ (-s) * u.sinCoeff k := by rfl

/-- Cosine coefficients of `rieszNegToPos.symm v`. -/
@[simp] theorem rieszNegToPos_symm_cosCoeff (v : PeriodicNegSobolev d L (-s)) (k : Fin d → ℤ) :
    (rieszNegToPos.symm v).cosCoeff k = (1 + periodicFreqSq L k) ^ s * v.cosCoeff k := by rfl

/-- Sine coefficients of `rieszNegToPos.symm v`. -/
@[simp] theorem rieszNegToPos_symm_sinCoeff (v : PeriodicNegSobolev d L (-s)) (k : Fin d → ℤ) :
    (rieszNegToPos.symm v).sinCoeff k = (1 + periodicFreqSq L k) ^ s * v.sinCoeff k := by rfl

/-- **Duality pairing** between `u : PeriodicNegSobolev d L s` ($\dot{H}^{-s}$) and
`v : PeriodicNegSobolev d L (-s)` ($\dot{H}^{s}$), defined via `⟪u, rieszNegToPos.symm v⟫_ℝ`. -/
def dualPairing (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) : ℝ :=
  ⟪u, rieszNegToPos.symm v⟫_ℝ

/-- Definitional unfolding of `dualPairing`. -/
theorem dualPairing_def (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) :
    dualPairing u v = ⟪u, rieszNegToPos.symm v⟫_ℝ := by rfl

/-- Unconditional Fourier series expansion of `dualPairing u v`. -/
theorem hasSum_dualPairing (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) :
    HasSum (fun k : Fin d → ℤ ↦ L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      (dualPairing u v) := by
  refine (hasSum_inner u (rieszNegToPos.symm v)).congr_fun fun k ↦ ?_
  rw [rieszNegToPos_symm_cosCoeff, rieszNegToPos_symm_sinCoeff]; symm
  calc L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
        (u.cosCoeff k * ((1 + periodicFreqSq L k) ^ s * v.cosCoeff k) +
          u.sinCoeff k * ((1 + periodicFreqSq L k) ^ s * v.sinCoeff k))
      = L ^ d * ((1 + periodicFreqSq L k) ^ (-s) * (1 + periodicFreqSq L k) ^ s) *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by
        rw [rpow_neg_mul_rpow_self, mul_one]

/-- Infinite series formula for `dualPairing u v`. -/
theorem dualPairing_eq_tsum (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) :
    dualPairing u v =
      ∑' k : Fin d → ℤ, L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_dualPairing u v).tsum_eq.symm

/-- Cauchy–Schwarz inequality for `dualPairing`: `|dualPairing u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_dualPairing_le (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) :
    |dualPairing u v| ≤ ‖u‖ * ‖v‖ := by
  rw [dualPairing_def, ← Real.norm_eq_abs]
  exact (abs_real_inner_le_norm u (rieszNegToPos.symm v)).trans_eq
    (by rw [rieszNegToPos.symm.norm_map])

/-- **Hilbert-basis Parseval identity** for `dualPairing`: for any Hilbert basis `b` of
`PeriodicNegSobolev d L (-s)` ($\dot{H}^s_0$), `‖u‖² = ∑ i, dualPairing u (b i) ^ 2`. -/
theorem hasSum_sq_dualPairing_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι ℝ (PeriodicNegSobolev d L (-s))) (u : PeriodicNegSobolev d L s) :
    HasSum (fun i : ι ↦ dualPairing u (b i) ^ 2) (‖u‖ ^ 2) := by
  have hrep : ∀ i : ι, b.repr (rieszNegToPos u) i = dualPairing u (b i) := fun i ↦ by
    rw [b.repr_apply_apply, dualPairing_def]
    calc ⟪b i, rieszNegToPos u⟫_ℝ
        = ⟪rieszNegToPos (rieszNegToPos.symm (b i)), rieszNegToPos u⟫_ℝ := by
          rw [rieszNegToPos.apply_symm_apply]
      _ = ⟪rieszNegToPos.symm (b i), u⟫_ℝ := rieszNegToPos.inner_map_map _ _
      _ = ⟪u, rieszNegToPos.symm (b i)⟫_ℝ := real_inner_comm _ _
  have hsum := lp.hasSum_inner (𝕜 := ℝ) (b.repr (rieszNegToPos u)) (b.repr (rieszNegToPos u))
  rw [real_inner_self_eq_norm_sq, b.repr.norm_map, rieszNegToPos.norm_map] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, hrep i, sq]

/-- Series form of the Hilbert-basis Parseval identity `‖u‖² = ∑' i, dualPairing u (b i) ^ 2`. -/
theorem norm_sq_eq_tsum_sq_dualPairing_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι ℝ (PeriodicNegSobolev d L (-s))) (u : PeriodicNegSobolev d L s) :
    ‖u‖ ^ 2 = ∑' i : ι, dualPairing u (b i) ^ 2 :=
  (hasSum_sq_dualPairing_hilbertBasis b u).tsum_eq.symm

/-- Isometric isomorphism identifying `periodicZeroMeanSubspace d L m` ($\dot{H}^m_{\mathrm{per}}$)
with `PeriodicNegSobolev d L (-(m : ℝ))`. -/
def periodicZeroMeanSubspaceEquiv (m : ℕ) :
    periodicZeroMeanSubspace d L m ≃ₗᵢ[ℝ] PeriodicNegSobolev d L (-(m : ℝ)) :=
  let fwd : periodicZeroMeanSubspace d L m →ₗ[ℝ] PeriodicNegSobolev d L (-(m : ℝ)) :=
    { toFun := fun u ↦
        ⟨fun k ↦ torusCosCoeff u.val.val k, fun k ↦ torusSinCoeff u.val.val k,
          ⟨fun k ↦ torusCosCoeff_neg _ k, fun k ↦ torusSinCoeff_neg _ k, by
             simpa only [PeriodicSobolev.toL2_apply] using (isPeriodicZeroMean_iff
               (PeriodicSobolev.toL2 u.val)).1
                   ((mem_periodicZeroMeanSubspace_iff u.val).1 u.property),
           ((memPeriodicSobolev_iff L m u.val.val).1 u.val.mem).congr fun k ↦ by
             simp only [neg_neg, Real.rpow_natCast]⟩⟩
      map_add' := fun u v ↦ PeriodicNegSobolev.ext
        (funext fun k ↦ by
          change torusCosCoeff (u + v).val.val k =
              torusCosCoeff u.val.val k + torusCosCoeff v.val.val k
          rw [Submodule.coe_add, PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out])
        (funext fun k ↦ by
          change torusSinCoeff (u + v).val.val k =
              torusSinCoeff u.val.val k + torusSinCoeff v.val.val k
          rw [Submodule.coe_add, PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out])
      map_smul' := fun c u ↦ PeriodicNegSobolev.ext
        (funext fun k ↦ by
          change torusCosCoeff (c • u).val.val k = c * torusCosCoeff u.val.val k
          rw [Submodule.coe_smul, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out])
        (funext fun k ↦ by
          change torusSinCoeff (c • u).val.val k = c * torusSinCoeff u.val.val k
          rw [Submodule.coe_smul, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]) }
  let invFun : PeriodicNegSobolev d L (-(m : ℝ)) → periodicZeroMeanSubspace d L m := fun v ↦
    ⟨PeriodicSobolev.ofRealFourierCoeffs v.cosCoeff v.sinCoeff v.cosCoeff_neg v.sinCoeff_neg
      (v.summable_weighted_sq.congr fun k ↦ by simp only [neg_neg, Real.rpow_natCast]),
     (mem_periodicZeroMeanSubspace_iff _).2 (by
       rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
         PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, v.cosCoeff_zero])⟩
  let inv : PeriodicNegSobolev d L (-(m : ℝ)) →ₗ[ℝ] periodicZeroMeanSubspace d L m :=
    { toFun := invFun
      map_add' := fun v₁ v₂ ↦ Subtype.ext (PeriodicSobolev.ext
        (eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            change torusCosCoeff (invFun (v₁ + v₂)).val.val k =
              torusCosCoeff ((invFun v₁).val + (invFun v₂).val).val k
            rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out]; simp [invFun])
          (fun k ↦ by
            change torusSinCoeff (invFun (v₁ + v₂)).val.val k =
              torusSinCoeff ((invFun v₁).val + (invFun v₂).val).val k
            rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out]; simp [invFun])))
      map_smul' := fun c v ↦ Subtype.ext (PeriodicSobolev.ext
        (eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            change torusCosCoeff (invFun (c • v)).val.val k =
                torusCosCoeff (c • (invFun v).val).val k
            rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]; simp [invFun])
          (fun k ↦ by
            change torusSinCoeff (invFun (c • v)).val.val k =
                torusSinCoeff (c • (invFun v).val).val k
            rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]; simp [invFun]))) }
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ PeriodicNegSobolev.ext
        (funext fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
        (funext fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k))
      (LinearMap.ext fun u ↦ Subtype.ext (PeriodicSobolev.ext
        (eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
          (fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k))))
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (hasSum_norm_sq (fwd u)).unique ((PeriodicSobolev.hasSum_norm_sq u.val).congr_fun
          fun k ↦ ?_)
        simp only [neg_neg, Real.rpow_natCast]; rfl
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

/-- Cosine coefficients of `periodicZeroMeanSubspaceEquiv m u`. -/
@[simp] theorem periodicZeroMeanSubspaceEquiv_cosCoeff (m : ℕ) (u : periodicZeroMeanSubspace d L m)
    (k : Fin d → ℤ) :
    (periodicZeroMeanSubspaceEquiv m u).cosCoeff k = torusCosCoeff u.val.val k := by rfl

/-- Sine coefficients of `periodicZeroMeanSubspaceEquiv m u`. -/
@[simp] theorem periodicZeroMeanSubspaceEquiv_sinCoeff (m : ℕ) (u : periodicZeroMeanSubspace d L m)
    (k : Fin d → ℤ) :
    (periodicZeroMeanSubspaceEquiv m u).sinCoeff k = torusSinCoeff u.val.val k := by rfl

/-- Duality pairing of `u : PeriodicNegSobolev d L s` against `φ : PeriodicSobolev d L m` (`s ≤ m`),
projecting `φ` onto its zero-mean fluctuation `periodicFluctProj d L m φ`. -/
def dualPairingSobolev {m : ℕ} (hm : s ≤ (m : ℝ)) (u : PeriodicNegSobolev d L s)
    (φ : PeriodicSobolev d L m) : ℝ :=
  dualPairing (toLower hm u) (periodicZeroMeanSubspaceEquiv m
    ⟨periodicFluctProj d L m φ,
      (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj φ)⟩)

/-- Definitional unfolding of `dualPairingSobolev`. -/
theorem dualPairingSobolev_def {m : ℕ} (hm : s ≤ (m : ℝ)) (u : PeriodicNegSobolev d L s)
    (φ : PeriodicSobolev d L m) :
    dualPairingSobolev hm u φ = dualPairing (toLower hm u) (periodicZeroMeanSubspaceEquiv m
      ⟨periodicFluctProj d L m φ,
        (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj φ)⟩) := by rfl

/-- Fourier series expansion of `dualPairingSobolev hm u φ`. -/
theorem hasSum_dualPairingSobolev {m : ℕ} (hm : s ≤ (m : ℝ)) (u : PeriodicNegSobolev d L s)
    (φ : PeriodicSobolev d L m) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (u.cosCoeff k * torusCosCoeff φ.val k + u.sinCoeff k * torusSinCoeff φ.val k))
      (dualPairingSobolev hm u φ) := by
  refine (hasSum_dualPairing (toLower hm u) (periodicZeroMeanSubspaceEquiv m
    ⟨periodicFluctProj d L m φ,
      (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj φ)⟩)).congr_fun
    fun k ↦ ?_
  rw [toLower_cosCoeff, toLower_sinCoeff, periodicZeroMeanSubspaceEquiv_cosCoeff,
    periodicZeroMeanSubspaceEquiv_sinCoeff, torusCosCoeff_periodicFluctProj,
    torusSinCoeff_periodicFluctProj]
  by_cases hk : k = 0
  · subst hk; simp [u.cosCoeff_zero, u.sinCoeff_zero]
  · simp [hk]

/-- Cauchy–Schwarz bound `|dualPairingSobolev hm u φ| ≤ ‖u‖ * ‖φ‖`. -/
theorem abs_dualPairingSobolev_le {m : ℕ} (hm : s ≤ (m : ℝ)) (u : PeriodicNegSobolev d L s)
    (φ : PeriodicSobolev d L m) : |dualPairingSobolev hm u φ| ≤ ‖u‖ * ‖φ‖ := by
  refine (abs_dualPairing_le _ _).trans
    (mul_le_mul (norm_toLower_le hm u) ?_ (norm_nonneg _) (norm_nonneg u))
  have hnorm : ‖periodicZeroMeanSubspaceEquiv (d := d) (L := L) m
      ⟨periodicFluctProj d L m φ,
        (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj φ)⟩‖ =
      ‖periodicFluctProj d L m φ‖ :=
    (periodicZeroMeanSubspaceEquiv (d := d) (L := L) m).norm_map _
  rw [hnorm]; exact norm_periodicFluctProj_le φ

end PeriodicNegSobolev
end DualityPairing

/-! ### 4. Measure Fourier Coefficients and Measure-Difference Embedding -/

section MeasureEmbedding

variable {d : ℕ}

/-- Real cosine Fourier coefficient `∫ x, (mFourier (-k) x).re ∂μ` of `μ` on `UnitAddTorus`. -/
def measureCosCoeff (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), (mFourier (-k) x).re ∂μ

/-- Real sine Fourier coefficient `∫ x, (mFourier (-k) x).im ∂μ` of `μ` on `UnitAddTorus`. -/
def measureSinCoeff (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), (mFourier (-k) x).im ∂μ

/-- Definitional unfolding of `measureCosCoeff`. -/
theorem measureCosCoeff_def (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    measureCosCoeff μ k = ∫ x : UnitAddTorus (Fin d), (mFourier (-k) x).re ∂μ := by rfl

/-- Definitional unfolding of `measureSinCoeff`. -/
theorem measureSinCoeff_def (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    measureSinCoeff μ k = ∫ x : UnitAddTorus (Fin d), (mFourier (-k) x).im ∂μ := by rfl

/-- Cosine Fourier coefficients of any measure are even in `k`. -/
theorem measureCosCoeff_neg (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    measureCosCoeff μ (-k) = measureCosCoeff μ k := by
  simp only [measureCosCoeff_def, neg_neg]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mFourier_neg]; simp)

/-- Sine Fourier coefficients of any measure are odd in `k`. -/
theorem measureSinCoeff_neg (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    measureSinCoeff μ (-k) = -measureSinCoeff μ k := by
  simp only [measureSinCoeff_def, neg_neg, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mFourier_neg]; simp)

/-- Zeroth cosine Fourier coefficient of `μ` is its total mass `μ.real Set.univ`. -/
@[simp] theorem measureCosCoeff_zero (μ : Measure (UnitAddTorus (Fin d))) :
    measureCosCoeff μ 0 = μ.real Set.univ := by simp [measureCosCoeff_def, mFourier_zero]

/-- Zeroth sine Fourier coefficient of `μ` vanishes. -/
@[simp] theorem measureSinCoeff_zero (μ : Measure (UnitAddTorus (Fin d))) :
    measureSinCoeff μ 0 = 0 := by simp [measureSinCoeff_def, mFourier_zero]

private theorem abs_integral_trig_le (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ]
    (g : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂μ| ≤ μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hg x)
    _ = μ.real Set.univ := by simp

/-- Uniform bound `|measureCosCoeff μ k| ≤ μ.real Set.univ` for finite measures. -/
theorem abs_measureCosCoeff_le (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ]
    (k : Fin d → ℤ) : |measureCosCoeff μ k| ≤ μ.real Set.univ :=
  abs_integral_trig_le μ _ fun x ↦ (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply (-k) x)

/-- Uniform bound `|measureSinCoeff μ k| ≤ μ.real Set.univ` for finite measures. -/
theorem abs_measureSinCoeff_le (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ]
    (k : Fin d → ℤ) : |measureSinCoeff μ k| ≤ μ.real Set.univ :=
  abs_integral_trig_le μ _ fun x ↦ (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply (-k) x)

/-- Embedding of the zero-mean measure difference `μ - ν` into `PeriodicNegSobolev d L s`
($\dot{H}^{-s}_{\mathrm{per}}([0, L]^d)$) for `s > d / 2`. At `k = 0` the cosine mode is set to
`0` (matching `measureCosCoeff μ 0 - measureCosCoeff ν 0` whenever `μ Set.univ = ν Set.univ`). -/
def measureDiffNegSobolev (L s : ℝ) (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    PeriodicNegSobolev d L s where
  cosCoeff k := if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k
  sinCoeff k := measureSinCoeff μ k - measureSinCoeff ν k
  mem := by
    refine ⟨fun k ↦ ?_, fun k ↦ by simp only [measureSinCoeff_neg]; ring, by simp, ?_⟩
    · by_cases hk : k = 0 <;> simp [hk, measureCosCoeff_neg]
    · refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L (-s) k).le (by positivity))
        (fun k ↦ ?_) ((summable_inv_one_add_periodicFreqSq_rpow hL hs).mul_left
          (2 * (μ.real Set.univ + ν.real Set.univ) ^ 2))
      have hc : |(if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k)| ≤
          μ.real Set.univ + ν.real Set.univ := by
        split_ifs
        · rw [abs_zero]; positivity
        · exact (abs_sub _ _).trans (add_le_add (abs_measureCosCoeff_le μ k)
            (abs_measureCosCoeff_le ν k))
      have hs_bd : |measureSinCoeff μ k - measureSinCoeff ν k| ≤
          μ.real Set.univ + ν.real Set.univ :=
        (abs_sub _ _).trans (add_le_add (abs_measureSinCoeff_le μ k) (abs_measureSinCoeff_le ν k))
      have hsq : (if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k) ^ 2 +
          (measureSinCoeff μ k - measureSinCoeff ν k) ^ 2 ≤
          2 * (μ.real Set.univ + ν.real Set.univ) ^ 2 := by
        have h1 : (if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k) ^ 2 ≤
            (μ.real Set.univ + ν.real Set.univ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        have h2 : (measureSinCoeff μ k - measureSinCoeff ν k) ^ 2 ≤
            (μ.real Set.univ + ν.real Set.univ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_bd 2
        linarith
      calc (1 + periodicFreqSq L k) ^ (-s) *
            ((if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k) ^ 2 +
              (measureSinCoeff μ k - measureSinCoeff ν k) ^ 2)
          ≤ (1 + periodicFreqSq L k) ^ (-s) * (2 * (μ.real Set.univ + ν.real Set.univ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (one_add_periodicFreqSq_rpow_pos L (-s) k).le
        _ = 2 * (μ.real Set.univ + ν.real Set.univ) ^ 2 * (1 + periodicFreqSq L k) ^ (-s) := by
            ring

/-- Cosine Fourier coefficients of `measureDiffNegSobolev`. -/
@[simp] theorem measureDiffNegSobolev_cosCoeff (L s : ℝ) (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : Fin d → ℤ) :
    (measureDiffNegSobolev L s hL hs μ ν).cosCoeff k =
      if k = 0 then 0 else measureCosCoeff μ k - measureCosCoeff ν k := by rfl

/-- Sine Fourier coefficients of `measureDiffNegSobolev`. -/
@[simp] theorem measureDiffNegSobolev_sinCoeff (L s : ℝ) (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : Fin d → ℤ) :
    (measureDiffNegSobolev L s hL hs μ ν).sinCoeff k =
      measureSinCoeff μ k - measureSinCoeff ν k := by rfl

/-- When `μ Set.univ = ν Set.univ`, `measureDiffNegSobolev` cosine coefficients equal
`measureCosCoeff μ k - measureCosCoeff ν k` at every mode, including `k = 0`. -/
theorem measureDiffNegSobolev_cosCoeff_of_univ_eq {L s : ℝ} (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    {μ ν : Measure (UnitAddTorus (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMass : μ Set.univ = ν Set.univ) (k : Fin d → ℤ) :
    (measureDiffNegSobolev L s hL hs μ ν).cosCoeff k =
      measureCosCoeff μ k - measureCosCoeff ν k := by
  by_cases hk : k = 0
  · subst hk
    simp only [measureDiffNegSobolev_cosCoeff, ↓reduceIte, measureCosCoeff_zero, Measure.real,
      hMass, sub_self]
  · simp [hk]

/-- `measureDiffNegSobolev` vanishes on identical measures. -/
@[simp] theorem measureDiffNegSobolev_self (L s : ℝ) (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] :
    measureDiffNegSobolev L s hL hs μ μ = 0 := by ext k <;> simp

/-- Swapping the two measures negates `measureDiffNegSobolev`. -/
theorem measureDiffNegSobolev_swap (L s : ℝ) (hL : 0 < L) (hs : (d : ℝ) / 2 < s)
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureDiffNegSobolev L s hL hs ν μ = -measureDiffNegSobolev L s hL hs μ ν := by
  ext k; · by_cases hk : k = 0 <;> simp [hk]
  · simp

/-- For equal-mass finite measures `μ, ν` and any Sobolev test function `φ : PeriodicSobolev d L m`
(`s ≤ m`) with absolutely summable Fourier coefficients and continuous representative `φCont`
represented by its Fourier series,
`dualPairingSobolev hm (measureDiffNegSobolev L s hL.out hs μ ν) φ` equals
`L ^ d * (∫ x, φCont x ∂μ - ∫ x, φCont x ∂ν)`. -/
theorem dualPairingSobolev_measureDiffNegSobolev_eq_integral_sub
    {L s : ℝ} [hL : Fact (0 < L)] (hs : (d : ℝ) / 2 < s)
    {μ ν : Measure (UnitAddTorus (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMass : μ Set.univ = ν Set.univ) {m : ℕ} (hm : s ≤ (m : ℝ))
    (φ : PeriodicSobolev d L m)
    (habs : Summable fun k : Fin d → ℤ ↦ |torusCosCoeff φ.val k| + |torusSinCoeff φ.val k|)
    (φCont : C(UnitAddTorus (Fin d), ℝ))
    (hφCont : ∀ x : UnitAddTorus (Fin d), φCont x =
      ∑' k : Fin d → ℤ, (torusCosCoeff φ.val k * (mFourier k x).re -
        torusSinCoeff φ.val k * (mFourier k x).im)) :
    PeriodicNegSobolev.dualPairingSobolev hm (measureDiffNegSobolev L s hL.out hs μ ν) φ =
      L ^ d * (∫ x, φCont x ∂μ - ∫ x, φCont x ∂ν) := by
  let term : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff φ.val k * (mFourier k x).re -
      torusSinCoeff φ.val k * (mFourier k x).im, by fun_prop⟩
  have hterm_norm (k : Fin d → ℤ) :
      ‖term k‖ ≤ |torusCosCoeff φ.val k| + |torusSinCoeff φ.val k| := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    have hre : |(mFourier k x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k x)
    have him : |(mFourier k x).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply k x)
    calc |torusCosCoeff φ.val k * (mFourier k x).re - torusSinCoeff φ.val k * (mFourier k x).im|
        ≤ |torusCosCoeff φ.val k| * |(mFourier k x).re| +
            |torusSinCoeff φ.val k| * |(mFourier k x).im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |torusCosCoeff φ.val k| * 1 + |torusSinCoeff φ.val k| * 1 := by gcongr
      _ = _ := by ring
  have hterm_sum : Summable term := Summable.of_norm_bounded habs hterm_norm
  have hψ_eq : (∑' k : Fin d → ℤ, term k) = φCont := by
    ext x; rw [hφCont x]
    exact (hterm_sum.hasSum.map (ContinuousMap.evalCLM ℝ x)
      (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq.symm
  have hint_measure (σ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure σ] :
      HasSum (fun k : Fin d → ℤ ↦
          torusCosCoeff φ.val k * measureCosCoeff σ k +
            torusSinCoeff φ.val k * measureSinCoeff σ k)
        (∫ x, φCont x ∂σ) := by
    let I : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        ⟨⟨fun f ↦ ∫ x, f x ∂σ, fun f g ↦ integral_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩,
          fun c f ↦ integral_smul c (f : UnitAddTorus (Fin d) → ℝ)⟩
        (σ.real Set.univ) fun f ↦ by
          calc ‖∫ x, f x ∂σ‖ ≤ ∫ x, ‖f x‖ ∂σ := norm_integral_le_integral_norm _
            _ ≤ ∫ _x, ‖f‖ ∂σ := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (.of_forall fun x ↦ f.norm_coe_le_norm x)
            _ = σ.real Set.univ * ‖f‖ := by simp [Measure.real]
    have hhs := hterm_sum.hasSum.map I I.continuous
    rw [show I (∑' k : Fin d → ℤ, term k) = ∫ x, φCont x ∂σ by rw [hψ_eq]; rfl] at hhs
    refine hhs.congr_fun fun k ↦ ?_; symm
    change ∫ x, (torusCosCoeff φ.val k * (mFourier k x).re -
        torusSinCoeff φ.val k * (mFourier k x).im) ∂σ = _
    have hc_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        torusCosCoeff φ.val k * (mFourier k x).re) σ :=
      (continuous_const.mul (Complex.continuous_re.comp (mFourier k).continuous))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        torusSinCoeff φ.val k * (mFourier k x).im) σ :=
      (continuous_const.mul (Complex.continuous_im.comp (mFourier k).continuous))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub hc_int hs_int, integral_const_mul, integral_const_mul]
    have hre : ∫ x, (mFourier k x).re ∂σ = measureCosCoeff σ k :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mFourier_neg]; simp)
    have him : ∫ x, (mFourier k x).im ∂σ = -measureSinCoeff σ k := by
      rw [measureSinCoeff_def, ← integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mFourier_neg]; simp)
    rw [hre, him]; ring
  have hdiff := ((hint_measure μ).sub (hint_measure ν)).mul_left (L ^ d)
  refine (PeriodicNegSobolev.hasSum_dualPairingSobolev hm
    (measureDiffNegSobolev L s hL.out hs μ ν) φ).unique (hdiff.congr_fun fun k ↦ ?_)
  rw [measureDiffNegSobolev_cosCoeff_of_univ_eq hL.out hs hMass k, measureDiffNegSobolev_sinCoeff]
  ring

end MeasureEmbedding

/-! ### 5. Wasserstein-$W_2$ to $\dot{H}^{-s}_{\mathrm{per}}$ Comparison Bound -/

section WassersteinComparison

variable {d : ℕ}

private theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i - 1‖ ≤ ∑ i ∈ s, ‖f i - 1‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      show f a * ∏ i ∈ s, f i - 1 = (f a - 1) * ∏ i ∈ s, f i + (∏ i ∈ s, f i - 1) by ring]
    have hprod : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc ‖(f a - 1) * ∏ i ∈ s, f i + (∏ i ∈ s, f i - 1)‖
        ≤ ‖(f a - 1) * ∏ i ∈ s, f i‖ + ‖∏ i ∈ s, f i - 1‖ := norm_add_le _ _
      _ ≤ ‖f a - 1‖ * ‖∏ i ∈ s, f i‖ + ∑ i ∈ s, ‖f i - 1‖ := by
          rw [norm_mul]; exact add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _
      _ ≤ ‖f a - 1‖ * 1 + ∑ i ∈ s, ‖f i - 1‖ := by gcongr
      _ = _ := by rw [mul_one]

/-- Multivariate Fourier characters `mFourier k` are Lipschitz on `UnitAddTorus (Fin d)` with
explicit constant `L * Real.sqrt (d * periodicFreqSq L k)`. -/
theorem norm_mFourier_sub_le {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ)
    (x y : UnitAddTorus (Fin d)) :
    ‖mFourier k x - mFourier k y‖ ≤ L * Real.sqrt (d * periodicFreqSq L k) * dist x y := by
  have hmul : mFourier k x - mFourier k y = mFourier k y * (mFourier k (x - y) - 1) := by
    have hx : x = y + (x - y) := (add_sub_cancel y x).symm
    conv_lhs => rw [hx, mFourier_apply_add]
    ring
  rw [hmul, norm_mul, norm_mFourier_apply, one_mul]
  have hprod : ‖mFourier k (x - y) - 1‖ ≤ ∑ i : Fin d, ‖AddCircle.fourier (k i) ((x - y) i) - 1‖ :=
    norm_prod_sub_one_le Finset.univ (fun i ↦ AddCircle.fourier (k i) ((x - y) i)) fun i _ ↦ by
      rw [AddCircle.fourier_apply, Circle.norm_coe]
  have hterm : ∑ i : Fin d, ‖AddCircle.fourier (k i) ((x - y) i) - 1‖ ≤
      (2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)|) * dist x y := by
    calc ∑ i : Fin d, ‖AddCircle.fourier (k i) ((x - y) i) - 1‖
        ≤ ∑ i : Fin d, (2 * Real.pi * |(k i : ℝ)|) * dist x y := Finset.sum_le_sum fun i _ ↦ by
          have h1 := TauCeti.norm_fourier_sub_one_le (T := (1 : ℝ)) (k i) ((x - y) i)
          rw [TauCeti.norm_two_pi_I_mul_intCast_div one_pos (k i), div_one] at h1
          have hdist : ‖(x - y) i‖ ≤ dist x y := by
            rw [Pi.sub_apply, ← dist_eq_norm_sub]; exact dist_le_pi_dist x y i
          exact h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      _ = (2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)|) * dist x y := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcs : 2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)| ≤ L * Real.sqrt (d * periodicFreqSq L k) := by
    have hsq : (2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)|) ^ 2 ≤
        (L * Real.sqrt (d * periodicFreqSq L k)) ^ 2 := by
      have hcard := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ |(k i : ℝ)|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcard
      have hrhs : (L * Real.sqrt (d * periodicFreqSq L k)) ^ 2 =
          L ^ 2 * ((d : ℝ) * periodicFreqSq L k) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (periodicFreqSq_nonneg L k))]
      rw [hrhs, periodicFreqSq_def]
      calc (2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)|) ^ 2
          = (2 * Real.pi) ^ 2 * (∑ i : Fin d, |(k i : ℝ)|) ^ 2 := by ring
        _ ≤ (2 * Real.pi) ^ 2 * ((d : ℝ) * ∑ i : Fin d, (k i : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
        _ = L ^ 2 * ((d : ℝ) * ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / L) ^ 2) := by
            simp_rw [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]; field_simp [hL.ne']
    nlinarith [show 0 ≤ 2 * Real.pi * ∑ i : Fin d, |(k i : ℝ)| by positivity,
      show 0 ≤ L * Real.sqrt (d * periodicFreqSq L k) by positivity]
  exact hprod.trans (hterm.trans (mul_le_mul_of_nonneg_right hcs dist_nonneg))

/-- `x ↦ (mFourier (-k) x).re` is `L * Real.sqrt (d * periodicFreqSq L k)`-Lipschitz. -/
theorem lipschitzWith_mFourier_neg_re {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    LipschitzWith ⟨L * Real.sqrt (d * periodicFreqSq L k), by positivity⟩
      (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).re) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hbd := (show dist (mFourier (-k) x).re (mFourier (-k) y).re ≤ _ by
      rw [Real.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _).trans
      (norm_mFourier_sub_le hL (-k) x y)
    rwa [periodicFreqSq_neg] at hbd

/-- `x ↦ (mFourier (-k) x).im` is `L * Real.sqrt (d * periodicFreqSq L k)`-Lipschitz. -/
theorem lipschitzWith_mFourier_neg_im {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    LipschitzWith ⟨L * Real.sqrt (d * periodicFreqSq L k), by positivity⟩
      (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).im) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hbd := (show dist (mFourier (-k) x).im (mFourier (-k) y).im ≤ _ by
      rw [Real.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _).trans
      (norm_mFourier_sub_le hL (-k) x y)
    rwa [periodicFreqSq_neg] at hbd

private theorem abs_integral_sub_le_mul_wassersteinEDist_one
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : UnitAddTorus (Fin d) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hf_int_μ : Integrable f μ) (hf_int_ν : Integrable f ν)
    (hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hone (g : UnitAddTorus (Fin d) → ℝ) (hg : LipschitzWith K g)
      (hgμ : Integrable g μ) (hgν : Integrable g ν) :
      ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    by_cases hK : K = 0
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty (UnitAddTorus (Fin d)))
      have hconst : g = fun _ ↦ g x₀ := funext fun x ↦ dist_le_zero.1 <| by
        simpa only [hK, NNReal.coe_zero, zero_mul] using hg.dist_le_mul x x₀
      rw [hconst, integral_const, integral_const, probReal_univ, probReal_univ, sub_self, hK,
        NNReal.coe_zero, zero_mul]
    · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
      let g1 : UnitAddTorus (Fin d) → ℝ := fun x ↦ (K : ℝ)⁻¹ * g x
      have hg1 : LipschitzWith 1 g1 := LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.2 hKpos.le), ← Real.dist_eq]
        exact (mul_le_mul_of_nonneg_left (hg.dist_le_mul x y) (inv_nonneg.2 hKpos.le)).trans_eq
          (by field_simp [hKpos.ne'])
      have hle := (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).1
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg1
          (hgμ.const_mul _) (hgν.const_mul _))
      have hscaled : ∫ x, g1 x ∂μ - ∫ x, g1 x ∂ν = (K : ℝ)⁻¹ * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
        simp only [g1, integral_const_mul]; ring
      rw [hscaled] at hle; exact (inv_mul_le_iff₀ hKpos).1 hle
  rw [abs_le]; refine ⟨?_, hone f hf hf_int_μ hf_int_ν⟩
  have hneg := hone (-f) hf.neg hf_int_μ.neg hf_int_ν.neg
  simp only [Pi.neg_apply, integral_neg] at hneg; linarith

/-- **Explicit Wasserstein-$W_2$ to $\dot{H}^{-s}_{\mathrm{per}}$ comparison bound** for `0 < L`,
`s > d / 2 + 1`, and probability measures `μ, ν` on `UnitAddTorus (Fin d)`. -/
theorem norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq
    {L s : ℝ} [hL : Fact (0 < L)] (hs : (d : ℝ) / 2 + 1 < s)
    (μ ν : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ‖measureDiffNegSobolev L s hL.out (by linarith) μ ν‖ ^ 2 ≤
      (2 * L ^ (d + 2) * (d : ℝ) *
          ∑' k : Fin d → ℤ, periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hW2_ne_top : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      (p := 2) continuous_edist.measurable (TauCeti.hasFiniteMoment_of_boundedSpace μ)).1
      (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  have hW1_le_W2 := TauCeti.wassersteinEDist_mono_exponent one_le_two μ ν
  have hW1_ne_top := ne_top_of_le_ne_top hW2_ne_top hW1_le_W2
  have hW12 := ENNReal.toReal_mono hW2_ne_top hW1_le_W2
  have hsum_grad := summable_periodicFreqSq_mul_inv_one_add_periodicFreqSq_rpow hL.out hs
  let u := measureDiffNegSobolev L s hL.out (by linarith) μ ν
  have hmass : μ Set.univ = ν Set.univ := by simp
  have hterm (k : Fin d → ℤ) :
      L ^ d * (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) ≤
        (2 * L ^ (d + 2) * (d : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) *
          (periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)) := by
    let K : ℝ≥0 := ⟨L * Real.sqrt (d * periodicFreqSq L k),
      mul_nonneg hL.out.le (Real.sqrt_nonneg _)⟩
    have hcos_le : |u.cosCoeff k| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
      rw [measureDiffNegSobolev_cosCoeff_of_univ_eq hL.out (by linarith) hmass k,
        measureCosCoeff_def, measureCosCoeff_def]
      exact (abs_integral_sub_le_mul_wassersteinEDist_one μ ν
        (lipschitzWith_mFourier_neg_re hL.out k)
        ((Complex.continuous_re.comp (mFourier (-k)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((Complex.continuous_re.comp (mFourier (-k)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)) hW1_ne_top).trans (mul_le_mul_of_nonneg_left hW12 K.val_nonneg)
    have hsin_le : |u.sinCoeff k| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
      rw [measureDiffNegSobolev_sinCoeff, measureSinCoeff_def, measureSinCoeff_def]
      exact (abs_integral_sub_le_mul_wassersteinEDist_one μ ν
        (lipschitzWith_mFourier_neg_im hL.out k)
        ((Complex.continuous_im.comp (mFourier (-k)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((Complex.continuous_im.comp (mFourier (-k)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)) hW1_ne_top).trans (mul_le_mul_of_nonneg_left hW12 K.val_nonneg)
    have hK2 : (K : ℝ) ^ 2 = L ^ 2 * (d : ℝ) * periodicFreqSq L k := by
      have hKval : (K : ℝ) = L * Real.sqrt (d * periodicFreqSq L k) := rfl
      rw [hKval, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (periodicFreqSq_nonneg L k))]
      ring
    have hcs2 : u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 ≤
        2 * (L ^ 2 * (d : ℝ) * periodicFreqSq L k) *
          (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
      have h1 : u.cosCoeff k ^ 2 ≤ ((K : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
      have h2 : u.sinCoeff k ^ 2 ≤ ((K : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      calc u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2
          ≤ 2 * ((K : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal) ^ 2 := by linarith
        _ = 2 * (L ^ 2 * (d : ℝ) * periodicFreqSq L k) *
              (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by rw [mul_pow, hK2]; ring
    have hw := mul_nonneg (pow_nonneg hL.out.le d) (one_add_periodicFreqSq_rpow_pos L (-s) k).le
    calc L ^ d * (1 + periodicFreqSq L k) ^ (-s) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)
        ≤ L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
            (2 * (L ^ 2 * (d : ℝ) * periodicFreqSq L k) *
              (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) := mul_le_mul_of_nonneg_left hcs2 hw
      _ = (2 * L ^ (d + 2) * (d : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) *
            (periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)) := by rw [pow_add]; ring
  exact (hasSum_le hterm (PeriodicNegSobolev.hasSum_norm_sq u) (hsum_grad.hasSum.mul_left
    (2 * L ^ (d + 2) * (d : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2))).trans_eq (by ring)

/-- Existential Wasserstein-$W_2$ comparison bound with strictly positive constant `C > 0`
(valid for every `d : ℕ`, including `d = 0`). -/
theorem exists_norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq
    (d : ℕ) {L s : ℝ} [hL : Fact (0 < L)] (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ C > 0, ∀ (μ ν : Measure (UnitAddTorus (Fin d)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ‖measureDiffNegSobolev L s hL.out (by linarith) μ ν‖ ^ 2 ≤
        C * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  let C₀ := 2 * L ^ (d + 2) * (d : ℝ) *
    ∑' k : Fin d → ℤ, periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)
  exact ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ ν _ _ ↦
    (norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq hs μ ν).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

/-- Pushforward Wasserstein-$W_2$ comparison bound for probability measures `μ₂, ν₂` on
`PiLp 2 (fun _ : Fin d ↦ UnitAddCircle)`. -/
theorem norm_measureDiffNegSobolev_map_ofLp_sq_le_mul_wassersteinEDist_sq
    {L s : ℝ} [hL : Fact (0 < L)] (hs : (d : ℝ) / 2 + 1 < s)
    (μ₂ ν₂ : Measure (PiLp 2 (fun _ : Fin d ↦ UnitAddCircle)))
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    have : IsProbabilityMeasure (μ₂.map WithLp.ofLp) :=
      ⟨by rw [Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable .univ,
        Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (ν₂.map WithLp.ofLp) :=
      ⟨by rw [Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable .univ,
        Set.preimage_univ, measure_univ]⟩
    ‖measureDiffNegSobolev L s hL.out (by linarith)
        (μ₂.map WithLp.ofLp) (ν₂.map WithLp.ofLp)‖ ^ 2 ≤
      (2 * L ^ (d + 2) * (d : ℝ) *
          ∑' k : Fin d → ℤ, periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s)) *
        (TauCeti.wassersteinEDist 2 μ₂ ν₂).toReal ^ 2 := by
  have hmeas : Measurable (WithLp.ofLp : PiLp 2 (fun _ : Fin d ↦ UnitAddCircle) →
      UnitAddTorus (Fin d)) := (PiLp.continuous_ofLp 2 _).measurable
  have hμ_prob : IsProbabilityMeasure (μ₂.map WithLp.ofLp) :=
    ⟨by rw [Measure.map_apply hmeas .univ, Set.preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure (ν₂.map WithLp.ofLp) :=
    ⟨by rw [Measure.map_apply hmeas .univ, Set.preimage_univ, measure_univ]⟩
  have hbase := norm_measureDiffNegSobolev_sq_le_mul_wassersteinEDist_sq (L := L) hs
    (μ₂.map WithLp.ofLp) (ν₂.map WithLp.ofLp)
  have hmap : TauCeti.wassersteinEDist 2 (μ₂.map WithLp.ofLp) (ν₂.map WithLp.ofLp) ≤
      TauCeti.wassersteinEDist 2 μ₂ ν₂ := by
    simpa using TauCeti.wassersteinEDist_map_le_mul (p := (2 : ℝ≥0∞))
      continuous_edist.measurable hmeas
      (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ UnitAddCircle)) μ₂ ν₂
  have hcompact : IsCompact (Set.univ : Set (PiLp 2 (fun _ : Fin d ↦ UnitAddCircle))) := by
    simpa only [Set.image_univ_of_surjective (WithLp.toLp_surjective 2)] using
      isCompact_univ.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ UnitAddCircle))
  have hsc : SecondCountableTopology (PiLp 2 (fun _ : Fin d ↦ UnitAddCircle)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ UnitAddCircle)).isInducing.secondCountableTopology
  have hW2_ne_top : TauCeti.wassersteinEDist 2 μ₂ ν₂ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      (p := 2) measurable_edist
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hcompact.isBounded
        (.of_forall fun _ ↦ Set.mem_univ _))).1
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hcompact.isBounded
        (.of_forall fun _ ↦ Set.mem_univ _))
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hW2_ne_top hmap) 2
  have hCnonneg : 0 ≤ 2 * L ^ (d + 2) * (d : ℝ) *
      ∑' k : Fin d → ℤ, periodicFreqSq L k * (1 + periodicFreqSq L k) ^ (-s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL.out.le _))
      (Nat.cast_nonneg d)) (tsum_nonneg fun k ↦ mul_nonneg (periodicFreqSq_nonneg L k)
        (one_add_periodicFreqSq_rpow_pos L (-s) k).le)
  exact hbase.trans (mul_le_mul_of_nonneg_left hsq hCnonneg)

end WassersteinComparison

/-! ### 6. Nontrivial Witness -/

section Witness

/-- Concrete nontriviality witness on `UnitAddTorus (Fin 1)` with `L = 1` and `s = 2`:
`measureDiffNegSobolev 1 2 _ _ (Measure.dirac 0) volume` has strictly positive norm. -/
theorem pos_norm_measureDiffNegSobolev_dirac_volume :
    0 < ‖measureDiffNegSobolev (d := 1) 1 2 zero_lt_one (by norm_num)
      (Measure.dirac 0) volume‖ := by
  let u := measureDiffNegSobolev (d := 1) 1 2 zero_lt_one (by norm_num) (Measure.dirac 0) volume
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simpa [k₁] using congrFun h 0
  have hcos_dirac : measureCosCoeff (Measure.dirac (0 : UnitAddTorus (Fin 1))) k₁ = 1 := by
    rw [measureCosCoeff_def, integral_dirac _ 0]; simp [mFourier]
  have hcos_vol : measureCosCoeff (volume : Measure (UnitAddTorus (Fin 1))) k₁ = 0 := by
    rw [measureCosCoeff_def]
    have hre : ∫ x : UnitAddTorus (Fin 1), (mFourier (-k₁) x).re ∂volume =
        (∫ x : UnitAddTorus (Fin 1), mFourier (-k₁) x ∂volume).re :=
      Complex.reCLM.integral_comp_comm ((mFourier (-k₁)).continuous
        |>.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))
    rw [hre, TauCeti.UnitAddTorus.integral_mFourier]; simp [neg_ne_zero.2 hk₁]
  have hu_cos : u.cosCoeff k₁ = 1 := by simp [u, hk₁, hcos_dirac, hcos_vol]
  exact norm_pos_iff.2 fun h ↦ by
    have hc := congrArg (fun v ↦ v.cosCoeff k₁) h
    simp only [PeriodicNegSobolev.zero_cosCoeff] at hc; linarith [hu_cos]

end Witness
end UnitAddTorus
