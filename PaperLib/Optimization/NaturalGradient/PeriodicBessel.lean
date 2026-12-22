/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Full Real-Order Periodic Sobolev Hilbert Spaces, Bessel Potentials, and Duality

This module constructs the full real-order periodic Sobolev Hilbert spaces
`UnitAddTorus.PeriodicRealSobolev d L s` ($H^s_{\mathrm{per}}([0, L]^d)$ for arbitrary real order
`s : ℝ`, dimension `d : ℕ`, and period `L > 0`, without zero-mean restriction), extending
`UnitAddTorus.PeriodicSobolev` (`m : ℕ`).

## Main declarations

- `UnitAddTorus.MemPeriodicRealSobolev`, `UnitAddTorus.PeriodicRealSobolev`: real-order periodic
  Sobolev Hilbert spaces $H^s_{\mathrm{per}}([0, L]^d)$ with squared norm
  `‖u‖² = L^d ∑_k (1 + |2π k / L|²)^s (c_k(u)² + s_k(u)²)`.
- `UnitAddTorus.PeriodicRealSobolev.complexCoeff`: complex Fourier coefficient
  `c_k(u) - i s_k(u)` and Parseval norm identity `norm_sq_eq_tsum_complexCoeff`.
- `UnitAddTorus.PeriodicRealSobolev.toLower`, `UnitAddTorus.PeriodicRealSobolev.ofNatSobolevCLE`:
  continuous inclusions `H^{s₂} →L[ℝ] H^{s₁}` (`s₁ ≤ s₂`) and isometric equivalence with
  `UnitAddTorus.PeriodicSobolev d L m` when `s = (m : ℝ)`.
- `UnitAddTorus.periodicBesselEquiv`: spectral Bessel potential isomorphism `(I - Δ)^r :
  H^s_{\mathrm{per}}([0, L]^d) ≃ₗᵢ[ℝ] H^{s - 2r}_{\mathrm{per}}([0, L]^d)` with inverse
  `periodicBesselEquiv d L (s - 2 * r) (-r)`, and `periodicBesselEquiv_one_eq_id_sub_laplacian`
  identifying `(I - Δ)^1` with `id - periodicLaplacianL`.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-- Strict positivity `(1 + |2π k / L|²) ^ s > 0` for every wavevector `k : Fin d → ℤ`
and real Sobolev order `s : ℝ`. -/
theorem one_add_periodicFreqSq_rpow_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

private theorem rpow_neg_mul_rpow_self' (x s : ℝ) (hx : 0 < x) : x ^ (-s) * x ^ s = 1 := by
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private theorem rpow_mul_sq_rpow' (x s r : ℝ) (hx : 0 < x) :
    x ^ (s - 2 * r) * (x ^ r) ^ 2 = x ^ s := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  ring

section RealSobolevSpace

/-- Membership predicate characterizing real cosine/sine Fourier coefficient sequences in
$H^s_{\mathrm{per}}([0, L]^d)$: even cosine coefficients, odd sine coefficients, and
`Summable (fun k ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2))`. -/
def MemPeriodicRealSobolev {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
    Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)

/-- Definitional unfolding of `MemPeriodicRealSobolev`. -/
theorem memPeriodicRealSobolev_def {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicRealSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
        Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  Iff.rfl

/-- Characterization of `MemPeriodicRealSobolev`. -/
@[simp]
theorem memPeriodicRealSobolev_iff {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicRealSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
        Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  Iff.rfl

/-- Zero Fourier sequences satisfy `MemPeriodicRealSobolev`. -/
theorem memPeriodicRealSobolev_zero (d : ℕ) (L s : ℝ) :
    MemPeriodicRealSobolev (d := d) L s 0 0 :=
  ⟨fun _ ↦ rfl, fun _ ↦ neg_zero.symm, by simp⟩

/-- Closure of `MemPeriodicRealSobolev` under pointwise addition. -/
theorem MemPeriodicRealSobolev.add {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicRealSobolev L s c₁ s₁) (h₂ : MemPeriodicRealSobolev L s c₂ s₂) :
    MemPeriodicRealSobolev L s (c₁ + c₂) (s₁ + s₂) := by
  rcases h₁ with ⟨hc₁, hs₁, hsum₁⟩
  rcases h₂ with ⟨hc₂, hs₂, hsum₂⟩
  refine ⟨fun k ↦ by simp [hc₁ k, hc₂ k], fun k ↦ by simp [hs₁ k, hs₂ k]; ring,
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s k).le (by positivity))
      (fun k ↦ ?_) ((hsum₁.add hsum₂).mul_left 2)⟩
  have hw := (one_add_periodicFreqSq_rpow_pos L s k).le
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (c₁ k - c₂ k), sq_nonneg (s₁ k - s₂ k)]

/-- Closure of `MemPeriodicRealSobolev` under real scalar multiplication. -/
theorem MemPeriodicRealSobolev.smul {d : ℕ} {L s : ℝ} (r : ℝ) {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicRealSobolev L s c sCoeff) :
    MemPeriodicRealSobolev L s (r • c) (r • sCoeff) := by
  rcases h with ⟨hc, hs, hsum⟩
  exact ⟨fun k ↦ by simp [hc k], fun k ↦ by simp [hs k],
    (hsum.mul_left (r ^ 2)).congr fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- Closure of `MemPeriodicRealSobolev` under negation. -/
theorem MemPeriodicRealSobolev.neg {d : ℕ} {L s : ℝ} {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicRealSobolev L s c sCoeff) :
    MemPeriodicRealSobolev L s (-c) (-sCoeff) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Closure of `MemPeriodicRealSobolev` under subtraction. -/
theorem MemPeriodicRealSobolev.sub {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicRealSobolev L s c₁ s₁) (h₂ : MemPeriodicRealSobolev L s c₂ s₂) :
    MemPeriodicRealSobolev L s (c₁ - c₂) (s₁ - s₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Monotonicity of `MemPeriodicRealSobolev` in the regularity exponent `s₁ ≤ s₂`. -/
theorem MemPeriodicRealSobolev.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c sCoeff : (Fin d → ℤ) → ℝ} (hu : MemPeriodicRealSobolev L s₂ c sCoeff) :
    MemPeriodicRealSobolev L s₁ c sCoeff :=
  ⟨hu.1, hu.2.1, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s₁ k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h) (by positivity))
    hu.2.2⟩

/-- **Full real-order periodic Sobolev Hilbert space** $H^s_{\mathrm{per}}([0, L]^d)$ (`s : ℝ`,
`d : ℕ`, `L : ℝ`), represented by even cosine and odd sine Fourier coefficients with finite
`(1 + |2π k / L|²)^s`-weighted `ℓ²` energy. -/
@[ext]
structure PeriodicRealSobolev (d : ℕ) (L s : ℝ) where
  /-- Real cosine Fourier coefficients. -/
  cosCoeff : (Fin d → ℤ) → ℝ
  /-- Real sine Fourier coefficients. -/
  sinCoeff : (Fin d → ℤ) → ℝ
  /-- Parity and weighted `ℓ²` summability. -/
  mem : MemPeriodicRealSobolev L s cosCoeff sinCoeff

namespace PeriodicRealSobolev

section BasicAccess

variable {d : ℕ} {L s : ℝ}

/-- Cosine Fourier coefficients of `u : PeriodicRealSobolev d L s` are even. -/
theorem cosCoeff_neg (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    u.cosCoeff (-k) = u.cosCoeff k :=
  u.mem.1 k

/-- Sine Fourier coefficients of `u : PeriodicRealSobolev d L s` are odd. -/
theorem sinCoeff_neg (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    u.sinCoeff (-k) = -u.sinCoeff k :=
  u.mem.2.1 k

/-- Zero-frequency sine coefficient vanishes in `PeriodicRealSobolev d L s`. -/
@[simp]
theorem sinCoeff_zero (u : PeriodicRealSobolev d L s) : u.sinCoeff 0 = 0 := by
  have h := u.sinCoeff_neg 0
  rw [neg_zero] at h
  linarith

/-- Weighted `ℓ²` summability of Fourier coefficients in `PeriodicRealSobolev d L s`. -/
theorem summable_weighted_sq (u : PeriodicRealSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) :=
  u.mem.2.2

/-- Complex Fourier coefficient `û(k) = c_k(u) - i s_k(u)` associated to `u`. -/
def complexCoeff (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) : ℂ :=
  (u.cosCoeff k : ℂ) - Complex.I * (u.sinCoeff k : ℂ)

/-- Definitional unfolding of `complexCoeff`. -/
theorem complexCoeff_def (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    u.complexCoeff k = (u.cosCoeff k : ℂ) - Complex.I * (u.sinCoeff k : ℂ) :=
  rfl

/-- Hermitian conjugate symmetry `û(-k) = star (û(k))` for real periodic fields. -/
theorem complexCoeff_neg (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    u.complexCoeff (-k) = star (u.complexCoeff k) := by
  rw [complexCoeff_def, complexCoeff_def, u.cosCoeff_neg, u.sinCoeff_neg, Complex.star_def,
    map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Squared modulus `‖û(k)‖² = c_k(u)² + s_k(u)²`. -/
theorem norm_sq_complexCoeff (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    ‖u.complexCoeff k‖ ^ 2 = u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 := by
  rw [complexCoeff_def, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

/-- Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ s) ^ (1 / 2)`. -/
def modeScale (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)

/-- Definitional unfolding of `modeScale`. -/
theorem modeScale_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s) :=
  rfl

/-- Nonnegativity of `modeScale`. -/
theorem modeScale_nonneg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : 0 ≤ modeScale d L s k :=
  Real.sqrt_nonneg _

/-- Strict positivity of `modeScale` for `0 < L`. -/
theorem modeScale_pos {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) :
    0 < modeScale d L s k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_rpow_pos L s k))

/-- Squared value of `modeScale` for `0 ≤ L`. -/
theorem modeScale_sq {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ s :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_rpow_pos L s k).le)

/-- Zero element of `PeriodicRealSobolev d L s`. -/
instance instZero : Zero (PeriodicRealSobolev d L s) :=
  ⟨⟨0, 0, memPeriodicRealSobolev_zero d L s⟩⟩

/-- Addition on `PeriodicRealSobolev d L s`. -/
instance instAdd : Add (PeriodicRealSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff + v.cosCoeff, u.sinCoeff + v.sinCoeff, u.mem.add v.mem⟩⟩

/-- Negation on `PeriodicRealSobolev d L s`. -/
instance instNeg : Neg (PeriodicRealSobolev d L s) :=
  ⟨fun u ↦ ⟨-u.cosCoeff, -u.sinCoeff, u.mem.neg⟩⟩

/-- Subtraction on `PeriodicRealSobolev d L s`. -/
instance instSub : Sub (PeriodicRealSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff - v.cosCoeff, u.sinCoeff - v.sinCoeff, u.mem.sub v.mem⟩⟩

/-- Real scalar multiplication on `PeriodicRealSobolev d L s`. -/
instance instSMulReal : SMul ℝ (PeriodicRealSobolev d L s) :=
  ⟨fun c u ↦ ⟨c • u.cosCoeff, c • u.sinCoeff, u.mem.smul c⟩⟩

/-- Natural-number scalar multiplication on `PeriodicRealSobolev d L s`. -/
instance instSMulNat : SMul ℕ (PeriodicRealSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Integer scalar multiplication on `PeriodicRealSobolev d L s`. -/
instance instSMulInt : SMul ℤ (PeriodicRealSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem zero_cosCoeff (k : Fin d → ℤ) :
    (0 : PeriodicRealSobolev d L s).cosCoeff k = 0 := rfl

@[simp] theorem zero_sinCoeff (k : Fin d → ℤ) :
    (0 : PeriodicRealSobolev d L s).sinCoeff k = 0 := rfl

@[simp] theorem add_cosCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u + v).cosCoeff k = u.cosCoeff k + v.cosCoeff k := rfl

@[simp] theorem add_sinCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u + v).sinCoeff k = u.sinCoeff k + v.sinCoeff k := rfl

@[simp] theorem neg_cosCoeff (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (-u).cosCoeff k = -u.cosCoeff k := rfl

@[simp] theorem neg_sinCoeff (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (-u).sinCoeff k = -u.sinCoeff k := rfl

@[simp] theorem sub_cosCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u - v).cosCoeff k = u.cosCoeff k - v.cosCoeff k := rfl

@[simp] theorem sub_sinCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u - v).sinCoeff k = u.sinCoeff k - v.sinCoeff k := rfl

@[simp] theorem smul_cosCoeff (c : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (c • u).cosCoeff k = c * u.cosCoeff k := rfl

@[simp] theorem smul_sinCoeff (c : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (c • u).sinCoeff k = c * u.sinCoeff k := rfl

@[simp] theorem add_complexCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u + v).complexCoeff k = u.complexCoeff k + v.complexCoeff k := by
  simp only [complexCoeff_def, add_cosCoeff, add_sinCoeff, Complex.ofReal_add]
  ring

@[simp] theorem sub_complexCoeff (u v : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (u - v).complexCoeff k = u.complexCoeff k - v.complexCoeff k := by
  simp only [complexCoeff_def, sub_cosCoeff, sub_sinCoeff, Complex.ofReal_sub]
  ring

@[simp] theorem smul_complexCoeff (c : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (c • u).complexCoeff k = (c : ℂ) * u.complexCoeff k := by
  simp only [complexCoeff_def, smul_cosCoeff, smul_sinCoeff, Complex.ofReal_mul]
  ring

/-- Additive commutative group structure on `PeriodicRealSobolev d L s`. -/
instance instAddCommGroup : AddCommGroup (PeriodicRealSobolev d L s) :=
  Function.Injective.addCommGroup
    (fun u : PeriodicRealSobolev d L s ↦ (u.cosCoeff, u.sinCoeff))
    (fun _ _ h ↦ PeriodicRealSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ Prod.ext (funext fun k ↦ (nsmul_eq_mul n (u.cosCoeff k)).symm)
      (funext fun k ↦ (nsmul_eq_mul n (u.sinCoeff k)).symm))
    (fun u n ↦ Prod.ext (funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (u.cosCoeff k))
      (funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (u.sinCoeff k)))

/-- Real vector space structure on `PeriodicRealSobolev d L s`. -/
instance instModuleReal : Module ℝ (PeriodicRealSobolev d L s) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : PeriodicRealSobolev d L s ↦ (u.cosCoeff, u.sinCoeff), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ PeriodicRealSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    fun _ _ ↦ rfl

end BasicAccess

section HilbertInstances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Square-summability of `modeScale`-weighted cosine/sine Fourier coefficients. -/
theorem memℓp_weightedCoeffs (u : PeriodicRealSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
        modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.summable_weighted_sq.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
      modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicRealSobolev d L s` into the real `ℓ²` sequence space of
weighted cosine/sine Fourier coefficient pairs. -/
def toSeq : PeriodicRealSobolev d L s →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScale d L s k * u.cosCoeff k, modeScale d L s k * u.sinCoeff k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * (u + v).cosCoeff k =
        modeScale d L s k * u.cosCoeff k + modeScale d L s k * v.cosCoeff k
      rw [add_cosCoeff, mul_add]
    · change modeScale d L s k * (u + v).sinCoeff k =
        modeScale d L s k * u.sinCoeff k + modeScale d L s k * v.sinCoeff k
      rw [add_sinCoeff, mul_add]
  map_smul' c u := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * (c • u).cosCoeff k = c * (modeScale d L s k * u.cosCoeff k)
      rw [smul_cosCoeff]
      ring
    · change modeScale d L s k * (c • u).sinCoeff k = c * (modeScale d L s k * u.sinCoeff k)
      rw [smul_sinCoeff]
      ring

/-- Injectivity of the weighted sequence embedding `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (s := s)) := fun u v huv ↦ by
  apply PeriodicRealSobolev.ext <;> funext k <;>
    refine mul_left_cancel₀ (modeScale_pos hL.out s k).ne' ?_
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).1) huv
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).2) huv

/-- Normed commutative group structure on `PeriodicRealSobolev d L s`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicRealSobolev d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

/-- Real normed space structure on `PeriodicRealSobolev d L s`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicRealSobolev d L s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

/-- Real inner product space structure on `PeriodicRealSobolev d L s`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicRealSobolev d L s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (s := s))

/-- Real Fourier Parseval formula for the inner product on `PeriodicRealSobolev d L s`. -/
theorem hasSum_inner (u v : PeriodicRealSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  change ⟪(WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
      modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScale d L s k * v.cosCoeff k,
      modeScale d L s k * v.sinCoeff k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    modeScale d L s k * v.cosCoeff k * (modeScale d L s k * u.cosCoeff k) +
        modeScale d L s k * v.sinCoeff k * (modeScale d L s k * u.sinCoeff k)
        = modeScale d L s k ^ 2 *
            (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by
        rw [modeScale_sq hL.out.le s k]

/-- Inner product on `PeriodicRealSobolev d L s` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicRealSobolev d L s) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      L ^ d * (1 + periodicFreqSq L k) ^ s *
        (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicRealSobolev d L s`. -/
theorem hasSum_norm_sq (u : PeriodicRealSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicRealSobolev d L s`. -/
theorem norm_sq_eq_tsum (u : PeriodicRealSobolev d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]
  exact tsum_congr fun k ↦ by ring

/-- Complex Fourier coefficient squared-norm series formula on `PeriodicRealSobolev d L s`. -/
theorem norm_sq_eq_tsum_complexCoeff (u : PeriodicRealSobolev d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s * ‖u.complexCoeff k‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [norm_sq_complexCoeff]

private theorem isClosed_range_toSeq :
    IsClosed (Set.range (toSeq (d := d) (L := L) (s := s))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have heval (k : Fin d → ℤ) :
      Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ z k) := by
    rw [Metric.continuous_iff]
    exact fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ by
      rw [dist_eq_norm] at hw ⊢
      exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
  have hcoord (k : Fin d → ℤ) : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
    simpa only [Function.comp_def, hu] using ((heval k).tendsto y).comp hfy
  let c : (Fin d → ℤ) → ℝ := fun k ↦ (modeScale d L s k)⁻¹ * (WithLp.ofLp (y k)).1
  let sCoeff : (Fin d → ℤ) → ℝ := fun k ↦ (modeScale d L s k)⁻¹ * (WithLp.ofLp (y k)).2
  have hL2 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hcos_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).cosCoeff k) atTop (𝓝 (c k)) := by
    refine (((continuous_fst.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScale d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScale d L s k)⁻¹ * (modeScale d L s k * (u n).cosCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  have hsin_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).sinCoeff k) atTop (𝓝 (sCoeff k)) := by
    refine (((continuous_snd.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScale d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScale d L s k)⁻¹ * (modeScale d L s k * (u n).sinCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  have hmem : MemPeriodicRealSobolev L s c sCoeff := by
    refine ⟨fun k ↦ tendsto_nhds_unique ((hcos_tend (-k)).congr fun n ↦ (u n).cosCoeff_neg k)
      (hcos_tend k), fun k ↦ tendsto_nhds_unique ((hsin_tend (-k)).congr fun n ↦
      (u n).sinCoeff_neg k) (hsin_tend k).neg, ?_⟩
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.memℓp
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    have hms_ne (k : Fin d → ℤ) : modeScale d L s k ≠ 0 := (modeScale_pos hL.out s k).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [c, sCoeff]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hms2 := modeScale_sq hL.out.le s k
    have hw : (1 + periodicFreqSq L k) ^ s ≠ 0 := (one_add_periodicFreqSq_rpow_pos L s k).ne'
    calc
      (L ^ d)⁻¹ * ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)
          = (1 + periodicFreqSq L k) ^ s * ((L ^ d * (1 + periodicFreqSq L k) ^ s)⁻¹ *
              ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)) := by
            field_simp [hpos, hw]
      _ = (1 + periodicFreqSq L k) ^ s *
            (((modeScale d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).1 ^ 2 +
              ((modeScale d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).2 ^ 2) := by
          rw [← hms2]
          field_simp [hms_ne k]
  refine ⟨⟨c, sCoeff, hmem⟩, ?_⟩
  ext k
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change modeScale d L s k * c k = (WithLp.ofLp (y k)).1
    dsimp only [c]
    rw [← mul_assoc, mul_inv_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  · change modeScale d L s k * sCoeff k = (WithLp.ofLp (y k)).2
    dsimp only [sCoeff]
    rw [← mul_assoc, mul_inv_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]

/-- Hilbert space completeness of `PeriodicRealSobolev d L s`. -/
instance instCompleteSpace : CompleteSpace (PeriodicRealSobolev d L s) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm (toSeq (d := d) (L := L) (s := s))
      fun _ ↦ rfl).isUniformInducing).2 isClosed_range_toSeq.isComplete

/-- Continuous inclusion `PeriodicRealSobolev d L s₂ →L[ℝ] PeriodicRealSobolev d L s₁` for
`s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicRealSobolev d L s₂ →L[ℝ] PeriodicRealSobolev d L s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      let u₁ : PeriodicRealSobolev d L s₁ := ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩
      have hsq : ‖u₁‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq u₁) (hasSum_norm_sq u)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
            (pow_nonneg hL.out.le d))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      change ‖u₁‖ ≤ ‖u‖
      nlinarith [norm_nonneg u₁, norm_nonneg u]

@[simp]
theorem toLower_cosCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicRealSobolev d L s₂)
    (k : Fin d → ℤ) :
    (toLower h u).cosCoeff k = u.cosCoeff k := by rfl

@[simp]
theorem toLower_sinCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicRealSobolev d L s₂)
    (k : Fin d → ℤ) :
    (toLower h u).sinCoeff k = u.sinCoeff k := by rfl

/-- Isometric isomorphism identifying `PeriodicSobolev d L m` (`m : ℕ`) with
`PeriodicRealSobolev d L (m : ℝ)`. -/
def ofNatSobolevCLE (m : ℕ) :
    PeriodicSobolev d L m ≃ₗᵢ[ℝ] PeriodicRealSobolev d L (m : ℝ) :=
  let fwd : PeriodicSobolev d L m →ₗ[ℝ] PeriodicRealSobolev d L (m : ℝ) :=
    { toFun := fun u ↦ ⟨fun k ↦ torusCosCoeff u.val k, fun k ↦ torusSinCoeff u.val k,
        ⟨fun k ↦ torusCosCoeff_neg _ k, fun k ↦ torusSinCoeff_neg _ k,
          ((memPeriodicSobolev_iff L m u.val).1 u.mem).congr fun k ↦ by
            simp only [Real.rpow_natCast]⟩⟩
      map_add' := fun u v ↦ PeriodicRealSobolev.ext
        (funext fun k ↦ by
          change torusCosCoeff (u + v).val k = torusCosCoeff u.val k + torusCosCoeff v.val k
          rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out])
        (funext fun k ↦ by
          change torusSinCoeff (u + v).val k = torusSinCoeff u.val k + torusSinCoeff v.val k
          rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out])
      map_smul' := fun c u ↦ PeriodicRealSobolev.ext
        (funext fun k ↦ by
          change torusCosCoeff (c • u).val k = c * torusCosCoeff u.val k
          rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out])
        (funext fun k ↦ by
          change torusSinCoeff (c • u).val k = c * torusSinCoeff u.val k
          rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]) }
  let invFun : PeriodicRealSobolev d L (m : ℝ) → PeriodicSobolev d L m := fun v ↦
    PeriodicSobolev.ofRealFourierCoeffs v.cosCoeff v.sinCoeff v.cosCoeff_neg v.sinCoeff_neg
      (v.summable_weighted_sq.congr fun k ↦ by simp only [Real.rpow_natCast])
  let inv : PeriodicRealSobolev d L (m : ℝ) →ₗ[ℝ] PeriodicSobolev d L m :=
    { toFun := invFun
      map_add' := fun v₁ v₂ ↦ PeriodicSobolev.ext
        (eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            change torusCosCoeff (invFun (v₁ + v₂)).val k =
              torusCosCoeff (invFun v₁ + invFun v₂).val k
            rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out]
            simp [invFun])
          (fun k ↦ by
            change torusSinCoeff (invFun (v₁ + v₂)).val k =
              torusSinCoeff (invFun v₁ + invFun v₂).val k
            rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out]
            simp [invFun]))
      map_smul' := fun c v ↦ PeriodicSobolev.ext
        (eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            change torusCosCoeff (invFun (c • v)).val k =
              torusCosCoeff (c • invFun v).val k
            rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]
            simp [invFun])
          (fun k ↦ by
            change torusSinCoeff (invFun (c • v)).val k =
              torusSinCoeff (c • invFun v).val k
            rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]
            simp [invFun])) }
  { __ := fwd
    invFun := inv
    left_inv := fun u ↦ PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out
      (fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
      (fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k))
    right_inv := fun v ↦ PeriodicRealSobolev.ext
      (funext fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
      (funext fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (hasSum_norm_sq (fwd u)).unique
          ((PeriodicSobolev.hasSum_norm_sq u).congr_fun fun k ↦ ?_)
        change L ^ d * (1 + periodicFreqSq L k) ^ (m : ℝ) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) = _
        rw [Real.rpow_natCast]
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

@[simp]
theorem ofNatSobolevCLE_cosCoeff (m : ℕ) (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    (ofNatSobolevCLE (d := d) (L := L) m u).cosCoeff k = torusCosCoeff u.val k :=
  rfl

@[simp]
theorem ofNatSobolevCLE_sinCoeff (m : ℕ) (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    (ofNatSobolevCLE (d := d) (L := L) m u).sinCoeff k = torusSinCoeff u.val k :=
  rfl

/-- Transport `PeriodicRealSobolev d L s₁` along an equality of Sobolev orders `s₁ = s₂`. -/
def copy {s₁ s₂ : ℝ} (u : PeriodicRealSobolev d L s₁) (h : s₁ = s₂) :
    PeriodicRealSobolev d L s₂ where
  cosCoeff := u.cosCoeff
  sinCoeff := u.sinCoeff
  mem := h ▸ u.mem

omit hL in
@[simp]
theorem copy_cosCoeff {s₁ s₂ : ℝ} (u : PeriodicRealSobolev d L s₁) (h : s₁ = s₂)
    (k : Fin d → ℤ) :
    (u.copy h).cosCoeff k = u.cosCoeff k :=
  rfl

omit hL in
@[simp]
theorem copy_sinCoeff {s₁ s₂ : ℝ} (u : PeriodicRealSobolev d L s₁) (h : s₁ = s₂)
    (k : Fin d → ℤ) :
    (u.copy h).sinCoeff k = u.sinCoeff k :=
  rfl

omit hL in
@[simp]
theorem copy_complexCoeff {s₁ s₂ : ℝ} (u : PeriodicRealSobolev d L s₁) (h : s₁ = s₂)
    (k : Fin d → ℤ) :
    (u.copy h).complexCoeff k = u.complexCoeff k :=
  rfl

@[simp]
theorem norm_copy {s₁ s₂ : ℝ} (u : PeriodicRealSobolev d L s₁) (h : s₁ = s₂) :
    ‖u.copy h‖ = ‖u‖ := by
  subst h
  rfl

variable (d L) in
/-- Isometric equivalence transporting `PeriodicRealSobolev d L s₁` along `s₁ = s₂`. -/
def copyCLE {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    PeriodicRealSobolev d L s₁ ≃ₗᵢ[ℝ] PeriodicRealSobolev d L s₂ where
  toFun u := u.copy h
  invFun v := v.copy h.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by subst h; rfl
  right_inv v := by subst h; rfl
  norm_map' u := norm_copy u h

@[simp]
theorem copyCLE_cosCoeff {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : PeriodicRealSobolev d L s₁)
    (k : Fin d → ℤ) :
    (copyCLE d L h u).cosCoeff k = u.cosCoeff k :=
  rfl

@[simp]
theorem copyCLE_sinCoeff {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : PeriodicRealSobolev d L s₁)
    (k : Fin d → ℤ) :
    (copyCLE d L h u).sinCoeff k = u.sinCoeff k :=
  rfl

@[simp]
theorem copyCLE_symm_cosCoeff {s₁ s₂ : ℝ} (h : s₁ = s₂) (v : PeriodicRealSobolev d L s₂)
    (k : Fin d → ℤ) :
    ((copyCLE d L h).symm v).cosCoeff k = v.cosCoeff k :=
  rfl

@[simp]
theorem copyCLE_symm_sinCoeff {s₁ s₂ : ℝ} (h : s₁ = s₂) (v : PeriodicRealSobolev d L s₂)
    (k : Fin d → ℤ) :
    ((copyCLE d L h).symm v).sinCoeff k = v.sinCoeff k :=
  rfl

variable (d L) in
/-- Isometric isomorphism identifying `PeriodicRealSobolev d L 0` with
`Lp ℝ 2 (periodicBoxMeasure d L)`. -/
def toL2CLE : PeriodicRealSobolev d L 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  let e0 : PeriodicSobolev d L 0 ≃ₗᵢ[ℝ] PeriodicRealSobolev d L 0 :=
    (ofNatSobolevCLE (d := d) (L := L) 0).trans (copyCLE d L Nat.cast_zero)
  let fwd : PeriodicRealSobolev d L 0 →ₗ[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
    { toFun := fun u ↦ (e0.symm u).val
      map_add' := fun u v ↦ by rw [map_add, PeriodicSobolev.val_add]
      map_smul' := fun c u ↦ by rw [map_smul, PeriodicSobolev.val_smul, RingHom.id_apply] }
  let inv : Lp ℝ 2 (periodicBoxMeasure d L) →ₗ[ℝ] PeriodicRealSobolev d L 0 :=
    { toFun := fun f ↦ e0 ⟨f, memPeriodicSobolev_zero_order hL.out f⟩
      map_add' := fun f g ↦ by
        have hfg : (⟨f + g, memPeriodicSobolev_zero_order hL.out (f + g)⟩ :
            PeriodicSobolev d L 0) =
            ⟨f, memPeriodicSobolev_zero_order hL.out f⟩ +
              ⟨g, memPeriodicSobolev_zero_order hL.out g⟩ :=
          PeriodicSobolev.ext rfl
        rw [hfg, map_add]
      map_smul' := fun c f ↦ by
        have hcf : (⟨c • f, memPeriodicSobolev_zero_order hL.out (c • f)⟩ :
            PeriodicSobolev d L 0) =
            c • ⟨f, memPeriodicSobolev_zero_order hL.out f⟩ :=
          PeriodicSobolev.ext rfl
        rw [hcf, map_smul, RingHom.id_apply] }
  { __ := fwd
    invFun := inv
    left_inv := fun u ↦ by
      change e0 ⟨(e0.symm u).val, _⟩ = u
      have heq : (⟨(e0.symm u).val,
          memPeriodicSobolev_zero_order hL.out (e0.symm u).val⟩ :
          PeriodicSobolev d L 0) = e0.symm u :=
        PeriodicSobolev.ext rfl
      rw [heq, e0.apply_symm_apply]
    right_inv := fun f ↦ by
      change (e0.symm (e0 ⟨f, _⟩)).val = f
      rw [e0.symm_apply_apply]
    norm_map' := fun u ↦ by
      change ‖(e0.symm u).val‖ = ‖u‖
      rw [← PeriodicSobolev.toL2_apply, ← PeriodicSobolev.norm_zero_order, e0.symm.norm_map] }

@[simp]
theorem toL2CLE_cosCoeff (u : PeriodicRealSobolev d L 0) (k : Fin d → ℤ) :
    torusCosCoeff (toL2CLE d L u) k = u.cosCoeff k := by
  let e0 : PeriodicSobolev d L 0 ≃ₗᵢ[ℝ] PeriodicRealSobolev d L 0 :=
    (ofNatSobolevCLE (d := d) (L := L) 0).trans (copyCLE d L Nat.cast_zero)
  have h1 : torusCosCoeff (e0.symm u).val k = (e0 (e0.symm u)).cosCoeff k := rfl
  change torusCosCoeff (e0.symm u).val k = u.cosCoeff k
  rw [h1, e0.apply_symm_apply]

@[simp]
theorem toL2CLE_sinCoeff (u : PeriodicRealSobolev d L 0) (k : Fin d → ℤ) :
    torusSinCoeff (toL2CLE d L u) k = u.sinCoeff k := by
  let e0 : PeriodicSobolev d L 0 ≃ₗᵢ[ℝ] PeriodicRealSobolev d L 0 :=
    (ofNatSobolevCLE (d := d) (L := L) 0).trans (copyCLE d L Nat.cast_zero)
  have h1 : torusSinCoeff (e0.symm u).val k = (e0 (e0.symm u)).sinCoeff k := rfl
  change torusSinCoeff (e0.symm u).val k = u.sinCoeff k
  rw [h1, e0.apply_symm_apply]

end HilbertInstances

end PeriodicRealSobolev

end RealSobolevSpace

section BesselOperators

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

omit hL in
/-- Closure of `MemPeriodicRealSobolev` under even bounded Fourier multipliers. -/
theorem memPeriodicRealSobolev_mul {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : PeriodicRealSobolev d L s₁) :
    MemPeriodicRealSobolev L s₂ (fun k ↦ σ k * u.cosCoeff k) (fun k ↦ σ k * u.sinCoeff k) := by
  refine ⟨fun k ↦ by simp [hEven k, u.cosCoeff_neg k],
    fun k ↦ by simp [hEven k, u.sinCoeff_neg k], ?_⟩
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s₂ k).le (by positivity))
    (fun k ↦ ?_) (u.summable_weighted_sq.mul_left (B ^ 2))
  have hcs : 0 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 := by positivity
  calc
    (1 + periodicFreqSq L k) ^ s₂ * ((σ k * u.cosCoeff k) ^ 2 + (σ k * u.sinCoeff k) ^ 2)
        = ((1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
          ring
    _ ≤ (B ^ 2 * (1 + periodicFreqSq L k) ^ s₁) * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) :=
        mul_le_mul_of_nonneg_right (hBound k) hcs
    _ = B ^ 2 * ((1 + periodicFreqSq L k) ^ s₁ * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
        ring

omit hL in
/-- Underlying linear map of `mkRealMultiplierCLM`. -/
def mkRealMultiplierLM (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    PeriodicRealSobolev d L s₁ →ₗ[ℝ] PeriodicRealSobolev d L s₂ where
  toFun u := ⟨_, _, memPeriodicRealSobolev_mul σ hEven B hBound u⟩
  map_add' u v := PeriodicRealSobolev.ext
    (funext fun k ↦ by simp [mul_add]) (funext fun k ↦ by simp [mul_add])
  map_smul' r u := PeriodicRealSobolev.ext
    (funext fun k ↦ by simp; ring) (funext fun k ↦ by simp; ring)

/-- Norm bound on `mkRealMultiplierLM`. -/
theorem mkRealMultiplierLM_norm_le (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : PeriodicRealSobolev d L s₁) :
    ‖mkRealMultiplierLM (d := d) (L := L) s₁ s₂ σ hEven B hBound u‖ ≤ B * ‖u‖ := by
  have hsq : ‖mkRealMultiplierLM (d := d) (L := L) s₁ s₂ σ hEven B hBound u‖ ^ 2 ≤
      (B * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (PeriodicRealSobolev.hasSum_norm_sq _)
      ((PeriodicRealSobolev.hasSum_norm_sq u).mul_left (B ^ 2))
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hcs : 0 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 := by positivity
    change L ^ d * (1 + periodicFreqSq L k) ^ s₂ *
        ((σ k * u.cosCoeff k) ^ 2 + (σ k * u.sinCoeff k) ^ 2) ≤ _
    calc
      L ^ d * (1 + periodicFreqSq L k) ^ s₂ *
          ((σ k * u.cosCoeff k) ^ 2 + (σ k * u.sinCoeff k) ^ 2)
          = L ^ d * ((1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2) *
              (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
      _ ≤ L ^ d * (B ^ 2 * (1 + periodicFreqSq L k) ^ s₁) *
            (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBound k) hLd) hcs
      _ = B ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ s₁ *
            (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by ring
  nlinarith [norm_nonneg (mkRealMultiplierLM (d := d) (L := L) s₁ s₂ σ hEven B hBound u),
    mul_nonneg hB0 (norm_nonneg u)]

variable (d L) in
/-- Continuous linear Fourier multiplier operator `H^{s₁}_per →L[ℝ] H^{s₂}_per` defined by an even
real symbol `σ : (Fin d → ℤ) → ℝ` satisfying `(1 + |ω_k|²)^s₂ * σ(k)² ≤ B² * (1 + |ω_k|²)^s₁`. -/
def mkRealMultiplierCLM (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    PeriodicRealSobolev d L s₁ →L[ℝ] PeriodicRealSobolev d L s₂ :=
  LinearMap.mkContinuous (mkRealMultiplierLM s₁ s₂ σ hEven B hBound) B
    (mkRealMultiplierLM_norm_le s₁ s₂ σ hEven B hB0 hBound)

@[simp]
theorem mkRealMultiplierCLM_cosCoeff (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : PeriodicRealSobolev d L s₁) (k : Fin d → ℤ) :
    (mkRealMultiplierCLM d L s₁ s₂ σ hEven B hB0 hBound u).cosCoeff k = σ k * u.cosCoeff k :=
  rfl

@[simp]
theorem mkRealMultiplierCLM_sinCoeff (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : PeriodicRealSobolev d L s₁) (k : Fin d → ℤ) :
    (mkRealMultiplierCLM d L s₁ s₂ σ hEven B hB0 hBound u).sinCoeff k = σ k * u.sinCoeff k :=
  rfl

/-- Operator norm bound `‖mkRealMultiplierCLM ... u‖ ≤ B * ‖u‖`. -/
theorem norm_mkRealMultiplierCLM_le (s₁ s₂ : ℝ) (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ s₂ * σ k ^ 2 ≤
      B ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : PeriodicRealSobolev d L s₁) :
    ‖mkRealMultiplierCLM d L s₁ s₂ σ hEven B hB0 hBound u‖ ≤ B * ‖u‖ :=
  ((mkRealMultiplierCLM d L s₁ s₂ σ hEven B hB0 hBound).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le (mkRealMultiplierLM s₁ s₂ σ hEven B hBound) hB0
        (mkRealMultiplierLM_norm_le s₁ s₂ σ hEven B hB0 hBound))
      (norm_nonneg u))

variable (d L) in
/-- **Spectral Bessel potential operator** `(I - Δ)^r : H^s_per([0, L]^d) ≃ₗᵢ[ℝ] H^{s - 2r}_per`,
multiplying mode `k` by `(1 + |2π k / L|²)^r`. -/
def periodicBesselEquiv (s r : ℝ) :
    PeriodicRealSobolev d L s ≃ₗᵢ[ℝ] PeriodicRealSobolev d L (s - 2 * r) :=
  let fwd : PeriodicRealSobolev d L s →ₗ[ℝ] PeriodicRealSobolev d L (s - 2 * r) :=
    (mkRealMultiplierCLM d L s (s - 2 * r) (fun k ↦ (1 + periodicFreqSq L k) ^ r)
      (fun k ↦ by simp [periodicFreqSq_neg]) 1 zero_le_one fun k ↦ by
      have hpos : 0 < 1 + periodicFreqSq L k :=
        lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
      rw [one_pow, one_mul, rpow_mul_sq_rpow' (1 + periodicFreqSq L k) s r hpos]).toLinearMap
  let invFun : PeriodicRealSobolev d L (s - 2 * r) → PeriodicRealSobolev d L s := fun v ↦
    ⟨fun k ↦ (1 + periodicFreqSq L k) ^ (-r) * v.cosCoeff k,
      fun k ↦ (1 + periodicFreqSq L k) ^ (-r) * v.sinCoeff k, by
      refine ⟨fun k ↦ by simp [periodicFreqSq_neg, v.cosCoeff_neg k],
        fun k ↦ by simp [periodicFreqSq_neg, v.sinCoeff_neg k], ?_⟩
      refine v.summable_weighted_sq.congr fun k ↦ ?_
      have hpos : 0 < 1 + periodicFreqSq L k :=
        lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
      have hpow : (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-r)) ^ 2 =
          (1 + periodicFreqSq L k) ^ (s - 2 * r) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
        congr 1
        ring
      calc
        (1 + periodicFreqSq L k) ^ (s - 2 * r) * (v.cosCoeff k ^ 2 + v.sinCoeff k ^ 2)
            = ((1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-r)) ^ 2) *
                (v.cosCoeff k ^ 2 + v.sinCoeff k ^ 2) := by rw [hpow]
        _ = (1 + periodicFreqSq L k) ^ s *
              (((1 + periodicFreqSq L k) ^ (-r) * v.cosCoeff k) ^ 2 +
                ((1 + periodicFreqSq L k) ^ (-r) * v.sinCoeff k) ^ 2) := by ring⟩
  { __ := fwd
    invFun := invFun
    left_inv := fun u ↦ PeriodicRealSobolev.ext
      (funext fun k ↦ by
        change (1 + periodicFreqSq L k) ^ (-r) *
          ((1 + periodicFreqSq L k) ^ r * u.cosCoeff k) = u.cosCoeff k
        rw [← mul_assoc, rpow_neg_mul_rpow_self' _ _
          (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)), one_mul])
      (funext fun k ↦ by
        change (1 + periodicFreqSq L k) ^ (-r) *
          ((1 + periodicFreqSq L k) ^ r * u.sinCoeff k) = u.sinCoeff k
        rw [← mul_assoc, rpow_neg_mul_rpow_self' _ _
          (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)), one_mul])
    right_inv := fun v ↦ PeriodicRealSobolev.ext
      (funext fun k ↦ by
        change (1 + periodicFreqSq L k) ^ r *
          ((1 + periodicFreqSq L k) ^ (-r) * v.cosCoeff k) = v.cosCoeff k
        rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ r),
          rpow_neg_mul_rpow_self' _ _
            (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)), one_mul])
      (funext fun k ↦ by
        change (1 + periodicFreqSq L k) ^ r *
          ((1 + periodicFreqSq L k) ^ (-r) * v.sinCoeff k) = v.sinCoeff k
        rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ r),
          rpow_neg_mul_rpow_self' _ _
            (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)), one_mul])
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (PeriodicRealSobolev.hasSum_norm_sq (fwd u)).unique
          ((PeriodicRealSobolev.hasSum_norm_sq u).congr_fun fun k ↦ ?_)
        have hpos : 0 < 1 + periodicFreqSq L k :=
          lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
        change L ^ d * (1 + periodicFreqSq L k) ^ (s - 2 * r) *
            (((1 + periodicFreqSq L k) ^ r * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ r * u.sinCoeff k) ^ 2) = _
        calc
          L ^ d * (1 + periodicFreqSq L k) ^ (s - 2 * r) *
              (((1 + periodicFreqSq L k) ^ r * u.cosCoeff k) ^ 2 +
                ((1 + periodicFreqSq L k) ^ r * u.sinCoeff k) ^ 2)
              = L ^ d * ((1 + periodicFreqSq L k) ^ (s - 2 * r) *
                  ((1 + periodicFreqSq L k) ^ r) ^ 2) *
                  (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
          _ = L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
              rw [rpow_mul_sq_rpow' _ s r hpos]
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

@[simp]
theorem periodicBesselEquiv_cosCoeff (s r : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicBesselEquiv d L s r u).cosCoeff k =
      (1 + periodicFreqSq L k) ^ r * u.cosCoeff k :=
  rfl

@[simp]
theorem periodicBesselEquiv_sinCoeff (s r : ℝ) (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicBesselEquiv d L s r u).sinCoeff k =
      (1 + periodicFreqSq L k) ^ r * u.sinCoeff k :=
  rfl

@[simp]
theorem periodicBesselEquiv_symm_cosCoeff (s r : ℝ)
    (v : PeriodicRealSobolev d L (s - 2 * r)) (k : Fin d → ℤ) :
    ((periodicBesselEquiv d L s r).symm v).cosCoeff k =
      (1 + periodicFreqSq L k) ^ (-r) * v.cosCoeff k :=
  rfl

@[simp]
theorem periodicBesselEquiv_symm_sinCoeff (s r : ℝ)
    (v : PeriodicRealSobolev d L (s - 2 * r)) (k : Fin d → ℤ) :
    ((periodicBesselEquiv d L s r).symm v).sinCoeff k =
      (1 + periodicFreqSq L k) ^ (-r) * v.sinCoeff k :=
  rfl

@[simp]
theorem periodicBesselEquiv_complexCoeff (s r : ℝ)
    (u : PeriodicRealSobolev d L s) (k : Fin d → ℤ) :
    (periodicBesselEquiv d L s r u).complexCoeff k =
      (((1 + periodicFreqSq L k) ^ r : ℝ) : ℂ) * u.complexCoeff k := by
  simp only [PeriodicRealSobolev.complexCoeff_def, periodicBesselEquiv_cosCoeff,
    periodicBesselEquiv_sinCoeff, Complex.ofReal_mul]
  ring

@[simp]
theorem periodicBesselEquiv_symm_complexCoeff (s r : ℝ)
    (v : PeriodicRealSobolev d L (s - 2 * r)) (k : Fin d → ℤ) :
    ((periodicBesselEquiv d L s r).symm v).complexCoeff k =
      (((1 + periodicFreqSq L k) ^ (-r) : ℝ) : ℂ) * v.complexCoeff k := by
  simp only [PeriodicRealSobolev.complexCoeff_def, periodicBesselEquiv_symm_cosCoeff,
    periodicBesselEquiv_symm_sinCoeff, Complex.ofReal_mul]
  ring

variable (d L) in
/-- Spectral Laplacian operator
`Δ : PeriodicRealSobolev d L (s + 2) →L[ℝ] PeriodicRealSobolev d L s`
for arbitrary real order `s : ℝ`, acting modewise by `-periodicFreqSq L k = -|2π k / L|²`. -/
def periodicLaplacianRealCLM (s : ℝ) :
    PeriodicRealSobolev d L (s + 2) →L[ℝ] PeriodicRealSobolev d L s :=
  mkRealMultiplierCLM d L (s + 2) s (fun k ↦ -periodicFreqSq L k)
    (fun k ↦ by simp [periodicFreqSq_neg]) 1 zero_le_one fun k ↦ by
    have hpos : 0 < 1 + periodicFreqSq L k :=
      lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    have hpow : (1 + periodicFreqSq L k) ^ (s + 2) =
        (1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ 2 := by
      rw [← Real.rpow_natCast (1 + periodicFreqSq L k) 2, ← Real.rpow_add hpos]
      norm_num
    have hsq : (-periodicFreqSq L k) ^ 2 ≤ (1 + periodicFreqSq L k) ^ 2 := by
      rw [neg_sq]
      exact pow_le_pow_left₀ (periodicFreqSq_nonneg L k) (by linarith) 2
    rw [one_pow, one_mul, hpow]
    exact mul_le_mul_of_nonneg_left hsq (one_add_periodicFreqSq_rpow_pos L s k).le

@[simp]
theorem periodicLaplacianRealCLM_cosCoeff (s : ℝ) (u : PeriodicRealSobolev d L (s + 2))
    (k : Fin d → ℤ) :
    (periodicLaplacianRealCLM d L s u).cosCoeff k = -periodicFreqSq L k * u.cosCoeff k :=
  rfl

@[simp]
theorem periodicLaplacianRealCLM_sinCoeff (s : ℝ) (u : PeriodicRealSobolev d L (s + 2))
    (k : Fin d → ℤ) :
    (periodicLaplacianRealCLM d L s u).sinCoeff k = -periodicFreqSq L k * u.sinCoeff k :=
  rfl

@[simp]
theorem periodicLaplacianRealCLM_complexCoeff (s : ℝ) (u : PeriodicRealSobolev d L (s + 2))
    (k : Fin d → ℤ) :
    (periodicLaplacianRealCLM d L s u).complexCoeff k =
      -(((periodicFreqSq L k : ℝ) : ℂ)) * u.complexCoeff k := by
  simp only [PeriodicRealSobolev.complexCoeff_def, periodicLaplacianRealCLM_cosCoeff,
    periodicLaplacianRealCLM_sinCoeff, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Operator identity `(I - Δ)^1 u = u - Δ u` for any real Sobolev order `s : ℝ`. -/
theorem periodicBesselEquiv_one_eq_sub_laplacianReal (s : ℝ) (u : PeriodicRealSobolev d L (s + 2)) :
    (periodicBesselEquiv d L (s + 2) 1 u).copy (by ring) =
      PeriodicRealSobolev.toLower (by linarith : s ≤ s + 2) u -
        periodicLaplacianRealCLM d L s u := by
  ext k
  · rw [PeriodicRealSobolev.copy_cosCoeff, periodicBesselEquiv_cosCoeff,
      PeriodicRealSobolev.sub_cosCoeff, PeriodicRealSobolev.toLower_cosCoeff,
      periodicLaplacianRealCLM_cosCoeff, Real.rpow_one]
    ring
  · rw [PeriodicRealSobolev.copy_sinCoeff, periodicBesselEquiv_sinCoeff,
      PeriodicRealSobolev.sub_sinCoeff, PeriodicRealSobolev.toLower_sinCoeff,
      periodicLaplacianRealCLM_sinCoeff, Real.rpow_one]
    ring

/-- Identification of `(I - Δ)^1` (`periodicBesselEquiv d L (m + 2 : ℕ) 1`) with the classical
differential operator `u ↦ u - Δu` (`PeriodicSobolev.toLower _ u - periodicLaplacianL d L m u`)
on `PeriodicSobolev d L (m + 2)`. -/
theorem periodicBesselEquiv_one_eq_id_sub_laplacian (m : ℕ) (u : PeriodicSobolev d L (m + 2)) :
    periodicBesselEquiv d L ((m + 2 : ℕ) : ℝ) 1
        (PeriodicRealSobolev.ofNatSobolevCLE (m + 2) u) =
      (PeriodicRealSobolev.ofNatSobolevCLE m
        (PeriodicSobolev.toLower (by omega : m ≤ m + 2) u - periodicLaplacianL d L m u)).copy
        (by push_cast; ring) := by
  have hval : (PeriodicSobolev.toLower (by omega : m ≤ m + 2) u).val = u.val :=
    PeriodicSobolev.val_toLower _ u
  apply PeriodicRealSobolev.ext <;> funext k
  · simp only [periodicBesselEquiv_cosCoeff, PeriodicRealSobolev.ofNatSobolevCLE_cosCoeff,
      PeriodicRealSobolev.copy_cosCoeff, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic hL.out, hval, torusCosCoeff_periodicLaplacianL, Real.rpow_one]
    ring
  · simp only [periodicBesselEquiv_sinCoeff, PeriodicRealSobolev.ofNatSobolevCLE_sinCoeff,
      PeriodicRealSobolev.copy_sinCoeff, PeriodicSobolev.val_sub,
      torusSinCoeff_sub_periodic hL.out, hval, torusSinCoeff_periodicLaplacianL, Real.rpow_one]
    ring

end BesselOperators

end UnitAddTorus
