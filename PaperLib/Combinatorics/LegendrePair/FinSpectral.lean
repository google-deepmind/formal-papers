module

public import PaperLib.Combinatorics.LegendrePair.FinSeq
public import PaperLib.Combinatorics.Design.ComplementarySequence.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Transform, Power Spectral Density, and Wiener--Khinchin

This module develops the discrete Fourier transform (`PeriodicSeq.complexDft`,
`PeriodicSeq.dft`) and power spectral density (`PeriodicSeq.complexPsd`, `PeriodicSeq.psd`) of
finite periodic sequences relative to the canonical primitive root of unity
`PeriodicSeq.primitiveRoot ℓ`, together with the Wiener--Khinchin, Parseval, multiplier
constancy, Fletcher--Gysin--Seberry spectral characterization, and upstream `ZMod` bridge
theorems:

1. Basic spectral properties (nonnegativity, periodicity modulo `ℓ`, zero-frequency evaluation,
   conjugate reflection symmetry `s ↔ ℓ - s`, and invariance under shifts, reversals, and
   negation).
2. The Wiener--Khinchin theorem identifying `psd a s` with `dft (fun r ↦ paf a r.val) s` and
   with its real cosine expansion.
3. Parseval's identity and Fourier inversion recovering `paf a r` from `psd a s`.
4. Spectral constancy of `psd` on `ZMod ℓ` multiplier orbits.
5. The Fletcher--Gysin--Seberry characterization of Legendre pairs via
   `psd a s + psd b s = 2 * ℓ + 2` for `1 ≤ s ≤ (ℓ - 1) / 2` and the resulting PSD filtering
   exclusion bound.
6. Upstream bridges `PeriodicSeq.psd_eq_zmod_psd` and `PeriodicSeq.isLegendrePair_iff_zmod_psd`
   transporting `PeriodicSeq.psd` and `PeriodicSeq.IsLegendrePair` to `PaperLib.ZMod.psd` along
   `ZMod.finEquiv ℓ`.

## Main declarations

- `PeriodicSeq.primitiveRoot`, `PeriodicSeq.primitiveRoot_def`,
  `PeriodicSeq.primitiveRoot_zero`, `PeriodicSeq.primitiveRoot_ne_zero`,
  `PeriodicSeq.primitiveRoot_eq_cos_add_sin_mul_I`, `PeriodicSeq.norm_primitiveRoot`,
  `PeriodicSeq.normSq_primitiveRoot`, `PeriodicSeq.star_primitiveRoot`,
  `PeriodicSeq.star_primitiveRoot_pow`, `PeriodicSeq.isPrimitiveRoot_primitiveRoot`,
  `PeriodicSeq.primitiveRoot_pow_self`, `PeriodicSeq.primitiveRoot_pow_eq_one_iff`,
  `PeriodicSeq.primitiveRoot_pow_mod`, `PeriodicSeq.primitiveRoot_pow_add_length`,
  `PeriodicSeq.primitiveRoot_pow_eq_of_modeq`, `PeriodicSeq.primitiveRoot_pow_inv_eq_sub`,
  `PeriodicSeq.sum_primitiveRoot_pow`, `PeriodicSeq.sum_filter_ne_zero_primitiveRoot_pow`.
- `PeriodicSeq.complexDft`, `PeriodicSeq.complexDft_def`, `PeriodicSeq.complexPsd`,
  `PeriodicSeq.complexPsd_def`, `PeriodicSeq.dft`, `PeriodicSeq.dft_def`, `PeriodicSeq.psd`,
  `PeriodicSeq.psd_def`, `PeriodicSeq.dft_eq_complexDft`, `PeriodicSeq.psd_eq_complexPsd`,
  `PeriodicSeq.complexPsd_eq_norm_sq`, `PeriodicSeq.psd_eq_norm_sq`,
  `PeriodicSeq.complexPsd_eq_re_sq_add_im_sq`, `PeriodicSeq.psd_eq_re_sq_add_im_sq`,
  `PeriodicSeq.dft_int_eq`, `PeriodicSeq.dft_real_eq`, `PeriodicSeq.dft_eq_dft_real`,
  `PeriodicSeq.psd_eq_psd_real`.
- `PeriodicSeq.complexPsd_nonneg`, `PeriodicSeq.psd_nonneg`, `PeriodicSeq.complexDft_mod`,
  `PeriodicSeq.complexPsd_mod`, `PeriodicSeq.complexDft_add_length`,
  `PeriodicSeq.complexPsd_add_length`, `PeriodicSeq.dft_mod`, `PeriodicSeq.psd_mod`,
  `PeriodicSeq.dft_add_length`, `PeriodicSeq.psd_add_length`, `PeriodicSeq.dft_eq_of_modeq`,
  `PeriodicSeq.psd_eq_of_modeq`, `PeriodicSeq.dft_zero`, `PeriodicSeq.psd_zero`,
  `PeriodicSeq.star_dft_sub_self`, `PeriodicSeq.psd_sub_self`, `PeriodicSeq.dft_shift`,
  `PeriodicSeq.psd_shift`, `PeriodicSeq.psd_shiftInt`, `PeriodicSeq.psd_reverse`,
  `PeriodicSeq.dft_neg`, `PeriodicSeq.psd_neg`.
- `PeriodicSeq.dft_paf_eq_psd`, `PeriodicSeq.psd_eq_sum_paf_mul_primitiveRoot`,
  `PeriodicSeq.psd_eq_sum_paf_mul_cos`.
- `PeriodicSeq.sum_psd_eq`, `PeriodicSeq.paf_eq_inv_length_mul_sum_psd`.
- `PeriodicSeq.IsSeqMultiplier.psd_val_mul`, `PeriodicSeq.IsSeqMultiplier.psd_inv_val_mul`.
- `PeriodicSeq.IsLegendrePair.psd_add_psd_eq_of_not_dvd`,
  `PeriodicSeq.IsLegendrePair.psd_add_psd_eq`, `PeriodicSeq.IsLegendrePair.psd_le_left`,
  `PeriodicSeq.IsLegendrePair.psd_le_right`, `PeriodicSeq.not_exists_isLegendrePair_of_lt_psd`,
  `PeriodicSeq.isLegendrePair_iff_psd_add_psd_eq`.
- `PeriodicSeq.psd_eq_zmod_psd`, `PeriodicSeq.isLegendrePair_iff_zmod_psd`.

## References

* Ilias Kotsireas, Christoph Koutschan, *Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)*,
  arXiv:2101.03116 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PeriodicSeq

section PrimitiveRoot

/-- Canonical complex `ℓ`-th root of unity `exp (2 * π * I / ℓ)`, taking `1` at `ℓ = 0`. -/
noncomputable def primitiveRoot (ℓ : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)

/-- Definitional formula for `PeriodicSeq.primitiveRoot`. -/
theorem primitiveRoot_def (ℓ : ℕ) :
    primitiveRoot ℓ = Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
  unfold primitiveRoot; rfl

@[simp] theorem primitiveRoot_zero : primitiveRoot 0 = 1 := by
  simp [primitiveRoot_def]

/-- `primitiveRoot ℓ` is always nonzero. -/
theorem primitiveRoot_ne_zero (ℓ : ℕ) : primitiveRoot ℓ ≠ 0 := by
  rw [primitiveRoot_def]
  exact Complex.exp_ne_zero _

/-- Trigonometric form `cos (2π / ℓ) + sin (2π / ℓ) * I` of `primitiveRoot ℓ`. -/
theorem primitiveRoot_eq_cos_add_sin_mul_I (ℓ : ℕ) :
    primitiveRoot ℓ =
      (Real.cos (2 * Real.pi / ℓ) : ℂ) +
        (Real.sin (2 * Real.pi / ℓ) : ℂ) * Complex.I := by
  rw [primitiveRoot_def, show (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
      ((2 * Real.pi / ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]

@[simp] theorem norm_primitiveRoot (ℓ : ℕ) : ‖primitiveRoot ℓ‖ = 1 := by
  rw [primitiveRoot_def, show (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
      ((2 * Real.pi / ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Unit-modulus norm-squared identity `Complex.normSq (primitiveRoot ℓ) = 1`. -/
theorem normSq_primitiveRoot (ℓ : ℕ) : Complex.normSq (primitiveRoot ℓ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_primitiveRoot, one_pow]

@[simp] theorem star_primitiveRoot (ℓ : ℕ) : star (primitiveRoot ℓ) = (primitiveRoot ℓ)⁻¹ := by
  have hmul : primitiveRoot ℓ * star (primitiveRoot ℓ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, normSq_primitiveRoot, Complex.ofReal_one]
  exact mul_left_cancel₀ (primitiveRoot_ne_zero ℓ)
    (hmul.trans (mul_inv_cancel₀ (primitiveRoot_ne_zero ℓ)).symm)

/-- Complex conjugation inverts powers of `primitiveRoot ℓ`. -/
theorem star_primitiveRoot_pow (ℓ k : ℕ) :
    star (primitiveRoot ℓ ^ k) = (primitiveRoot ℓ ^ k)⁻¹ := by
  rw [star_pow, star_primitiveRoot, inv_pow]

/-- For `ℓ ≠ 0`, `primitiveRoot ℓ` is a primitive `ℓ`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_primitiveRoot {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsPrimitiveRoot (primitiveRoot ℓ) ℓ := by
  rw [primitiveRoot_def]
  exact Complex.isPrimitiveRoot_exp ℓ hℓ

/-- For `ℓ ≠ 0`, `primitiveRoot ℓ ^ ℓ = 1`. -/
theorem primitiveRoot_pow_self {ℓ : ℕ} (hℓ : ℓ ≠ 0) : primitiveRoot ℓ ^ ℓ = 1 :=
  (isPrimitiveRoot_primitiveRoot hℓ).pow_eq_one

/-- For `0 < ℓ`, `primitiveRoot ℓ ^ d = 1 ↔ ℓ ∣ d`. -/
theorem primitiveRoot_pow_eq_one_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (d : ℕ) :
    primitiveRoot ℓ ^ d = 1 ↔ ℓ ∣ d :=
  (isPrimitiveRoot_primitiveRoot hℓ.ne').pow_eq_one_iff_dvd d

@[simp] theorem primitiveRoot_pow_mod (ℓ d : ℕ) :
    primitiveRoot ℓ ^ (d % ℓ) = primitiveRoot ℓ ^ d := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · conv_rhs =>
      rw [← Nat.div_add_mod d ℓ, pow_add, pow_mul, primitiveRoot_pow_self hℓ, one_pow, one_mul]

@[simp] theorem primitiveRoot_pow_add_length (ℓ d : ℕ) :
    primitiveRoot ℓ ^ (d + ℓ) = primitiveRoot ℓ ^ d := by
  rw [← primitiveRoot_pow_mod, Nat.add_mod_right, primitiveRoot_pow_mod]

/-- Congruent exponents modulo `ℓ` yield equal powers of `primitiveRoot ℓ`. -/
theorem primitiveRoot_pow_eq_of_modeq {ℓ d₁ d₂ : ℕ} (h : d₁ ≡ d₂ [MOD ℓ]) :
    primitiveRoot ℓ ^ d₁ = primitiveRoot ℓ ^ d₂ := by
  rw [← primitiveRoot_pow_mod, ← primitiveRoot_pow_mod ℓ d₂, h]

/-- Inverse power identity `(primitiveRoot ℓ ^ k)⁻¹ = primitiveRoot ℓ ^ (ℓ - k)` for `k ≤ ℓ`. -/
theorem primitiveRoot_pow_inv_eq_sub {ℓ k : ℕ} (hk : k ≤ ℓ) :
    (primitiveRoot ℓ ^ k)⁻¹ = primitiveRoot ℓ ^ (ℓ - k) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · obtain rfl : k = 0 := by omega
    simp
  · apply mul_left_cancel₀ (pow_ne_zero k (primitiveRoot_ne_zero ℓ))
    rw [mul_inv_cancel₀ (pow_ne_zero k (primitiveRoot_ne_zero ℓ)), ← pow_add,
      Nat.add_sub_of_le hk, primitiveRoot_pow_self hℓ]

/-- Character orthogonality for `primitiveRoot ℓ` over `Fin ℓ`. -/
theorem sum_primitiveRoot_pow {ℓ : ℕ} (hℓ : 0 < ℓ) (d : ℕ) :
    ∑ k : Fin ℓ, primitiveRoot ℓ ^ (d * k.val) = if ℓ ∣ d then (ℓ : ℂ) else 0 := by
  split_ifs with hd
  · have hterm : ∀ k : Fin ℓ, primitiveRoot ℓ ^ (d * k.val) = 1 := fun k ↦
      (primitiveRoot_pow_eq_one_iff hℓ (d * k.val)).mpr (dvd_mul_of_dvd_left hd k.val)
    simp [hterm]
  · set ζ : ℂ := primitiveRoot ℓ ^ d
    have hζ_ne : ζ ≠ 1 := by
      simpa [ζ, primitiveRoot_pow_eq_one_iff hℓ d] using hd
    have hζ_pow : ζ ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primitiveRoot_pow_self hℓ.ne', one_pow]
    have hsum : ∑ k : Fin ℓ, primitiveRoot ℓ ^ (d * k.val) = ∑ k ∈ Finset.range ℓ, ζ ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ζ]
      rw [pow_mul]
    rw [hsum]
    have hgeom : (ζ - 1) * ∑ k ∈ Finset.range ℓ, ζ ^ k = 0 := by
      rw [mul_geom_sum, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Off-zero character sum: when `0 < ℓ` and `¬ ℓ ∣ d`, the non-zero terms sum to `-1`. -/
theorem sum_filter_ne_zero_primitiveRoot_pow {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℕ} (hd : ¬ ℓ ∣ d) :
    ∑ k ∈ (Finset.univ : Finset (Fin ℓ)).filter (fun k ↦ k.val ≠ 0),
      primitiveRoot ℓ ^ (d * k.val) = -1 := by
  let z0 : Fin ℓ := ⟨0, hℓ⟩
  have hfilt : (Finset.univ : Finset (Fin ℓ)).filter (fun k ↦ k.val ≠ 0) =
      (Finset.univ : Finset (Fin ℓ)).erase z0 := by
    ext k; simp [z0, Fin.ext_iff]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (fun k ↦ primitiveRoot ℓ ^ (d * k.val)) (Finset.mem_univ z0)
  have htotal : ∑ k : Fin ℓ, primitiveRoot ℓ ^ (d * k.val) = 0 := by
    simp [sum_primitiveRoot_pow hℓ d, hd]
  have hz0 : primitiveRoot ℓ ^ (d * z0.val) = 1 := by simp [z0]
  rw [htotal, hz0] at hsplit
  rw [hfilt]
  exact eq_neg_of_add_eq_zero_right hsplit

end PrimitiveRoot

section Definitions

variable {ℓ : ℕ}

/-- Discrete Fourier transform of a complex sequence `a : Fin ℓ → ℂ` at frequency `s`. -/
noncomputable def complexDft (a : Fin ℓ → ℂ) (s : ℕ) : ℂ :=
  ∑ j : Fin ℓ, a j * primitiveRoot ℓ ^ (s * j.val)

/-- Definitional formula for `PeriodicSeq.complexDft`. -/
theorem complexDft_def (a : Fin ℓ → ℂ) (s : ℕ) :
    complexDft a s = ∑ j : Fin ℓ, a j * primitiveRoot ℓ ^ (s * j.val) := by
  unfold complexDft; rfl

/-- Power spectral density `|complexDft a s|^2` of a complex sequence `a : Fin ℓ → ℂ`. -/
noncomputable def complexPsd (a : Fin ℓ → ℂ) (s : ℕ) : ℝ :=
  Complex.normSq (complexDft a s)

/-- Definitional formula for `PeriodicSeq.complexPsd`. -/
theorem complexPsd_def (a : Fin ℓ → ℂ) (s : ℕ) :
    complexPsd a s = Complex.normSq (complexDft a s) := by
  unfold complexPsd; rfl

/-- Discrete Fourier transform of a sequence `a : Fin ℓ → R` over an `ℝ`-algebra `R` (covering
both `ℤ` and `ℝ`). -/
noncomputable def dft {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) : ℂ :=
  ∑ j : Fin ℓ, ((algebraMap R ℝ (a j) : ℝ) : ℂ) * primitiveRoot ℓ ^ (s * j.val)

/-- Definitional formula for `PeriodicSeq.dft`. -/
theorem dft_def {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft a s =
      ∑ j : Fin ℓ, ((algebraMap R ℝ (a j) : ℝ) : ℂ) * primitiveRoot ℓ ^ (s * j.val) := by
  unfold dft; rfl

/-- Power spectral density `|dft a s|^2` of a sequence `a : Fin ℓ → R` over an `ℝ`-algebra `R`.
-/
noncomputable def psd {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) : ℝ :=
  Complex.normSq (dft a s)

/-- Definitional formula for `PeriodicSeq.psd`. -/
theorem psd_def {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a s = Complex.normSq (dft a s) := by
  unfold psd; rfl

/-- Express `dft a s` via `complexDft` after embedding entries into `ℂ`. -/
theorem dft_eq_complexDft {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft a s = complexDft (fun j ↦ ((algebraMap R ℝ (a j) : ℝ) : ℂ)) s := by
  unfold dft complexDft; rfl

/-- Express `psd a s` via `complexPsd` after embedding entries into `ℂ`. -/
theorem psd_eq_complexPsd {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a s = complexPsd (fun j ↦ ((algebraMap R ℝ (a j) : ℝ) : ℂ)) s := by
  unfold psd complexPsd dft complexDft; rfl

/-- Norm-squared formula `complexPsd a s = ‖complexDft a s‖ ^ 2`. -/
theorem complexPsd_eq_norm_sq (a : Fin ℓ → ℂ) (s : ℕ) :
    complexPsd a s = ‖complexDft a s‖ ^ 2 := by
  rw [complexPsd_def, Complex.normSq_eq_norm_sq]

/-- Norm-squared formula `psd a s = ‖dft a s‖ ^ 2`. -/
theorem psd_eq_norm_sq {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a s = ‖dft a s‖ ^ 2 := by
  rw [psd_def, Complex.normSq_eq_norm_sq]

/-- Coordinate sum-of-squares formula for `complexPsd a s`. -/
theorem complexPsd_eq_re_sq_add_im_sq (a : Fin ℓ → ℂ) (s : ℕ) :
    complexPsd a s = (complexDft a s).re ^ 2 + (complexDft a s).im ^ 2 := by
  rw [complexPsd_def, Complex.normSq_apply, sq, sq]

/-- Coordinate sum-of-squares formula `psd a s = (dft a s).re ^ 2 + (dft a s).im ^ 2`. -/
theorem psd_eq_re_sq_add_im_sq {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) :
    psd a s = (dft a s).re ^ 2 + (dft a s).im ^ 2 := by
  rw [psd_def, Complex.normSq_apply, sq, sq]

/-- Specialization of `PeriodicSeq.dft` to integer sequences `Fin ℓ → ℤ`. -/
theorem dft_int_eq (a : Fin ℓ → ℤ) (s : ℕ) :
    dft a s = ∑ j : Fin ℓ, (a j : ℂ) * primitiveRoot ℓ ^ (s * j.val) := by
  simp [dft_def]

/-- Specialization of `PeriodicSeq.dft` to real sequences `Fin ℓ → ℝ`. -/
theorem dft_real_eq (a : Fin ℓ → ℝ) (s : ℕ) :
    dft a s = ∑ j : Fin ℓ, (a j : ℂ) * primitiveRoot ℓ ^ (s * j.val) := by
  simp [dft_def]

/-- Reduction of `dft` over an `ℝ`-algebra `R` to `dft` over `ℝ`. -/
theorem dft_eq_dft_real {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft a s = dft (fun j ↦ algebraMap R ℝ (a j)) s := by
  simp [dft_def]

/-- Reduction of `psd` over an `ℝ`-algebra `R` to `psd` over `ℝ`. -/
theorem psd_eq_psd_real {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a s = psd (fun j ↦ algebraMap R ℝ (a j)) s := by
  rw [psd_def, psd_def, dft_eq_dft_real]

end Definitions

section BasicSpectralProperties

variable {ℓ : ℕ}

/-- Power spectral density of any complex sequence is nonnegative. -/
theorem complexPsd_nonneg (a : Fin ℓ → ℂ) (s : ℕ) : 0 ≤ complexPsd a s := by
  rw [complexPsd_def]
  exact Complex.normSq_nonneg _

/-- Power spectral density of any `R`-valued sequence (`R` an `ℝ`-algebra) is nonnegative. -/
theorem psd_nonneg {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    0 ≤ psd a s := by
  rw [psd_def]
  exact Complex.normSq_nonneg _

@[simp] theorem complexDft_mod (a : Fin ℓ → ℂ) (s : ℕ) :
    complexDft a (s % ℓ) = complexDft a s := by
  simp only [complexDft_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (s % ℓ) j.val, mul_comm s j.val]
  have hmod : j.val * (s % ℓ) ≡ j.val * s [MOD ℓ] :=
    (Nat.ModEq.refl j.val).mul (Nat.mod_modEq s ℓ)
  rw [primitiveRoot_pow_eq_of_modeq hmod]

@[simp] theorem complexPsd_mod (a : Fin ℓ → ℂ) (s : ℕ) :
    complexPsd a (s % ℓ) = complexPsd a s := by
  rw [complexPsd_def, complexPsd_def, complexDft_mod]

@[simp] theorem complexDft_add_length (a : Fin ℓ → ℂ) (s : ℕ) :
    complexDft a (s + ℓ) = complexDft a s := by
  rw [← complexDft_mod a (s + ℓ), Nat.add_mod_right, complexDft_mod]

@[simp] theorem complexPsd_add_length (a : Fin ℓ → ℂ) (s : ℕ) :
    complexPsd a (s + ℓ) = complexPsd a s := by
  rw [complexPsd_def, complexPsd_def, complexDft_add_length]

@[simp] theorem dft_mod {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft a (s % ℓ) = dft a s := by
  rw [dft_eq_complexDft, dft_eq_complexDft, complexDft_mod]

@[simp] theorem psd_mod {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a (s % ℓ) = psd a s := by
  rw [psd_def, psd_def, dft_mod]

@[simp] theorem dft_add_length {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) : dft a (s + ℓ) = dft a s := by
  rw [dft_eq_complexDft, dft_eq_complexDft, complexDft_add_length]

@[simp] theorem psd_add_length {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) : psd a (s + ℓ) = psd a s := by
  rw [psd_def, psd_def, dft_add_length]

/-- Congruent frequencies modulo `ℓ` have equal `dft` values. -/
theorem dft_eq_of_modeq {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R)
    {s₁ s₂ : ℕ} (h : s₁ ≡ s₂ [MOD ℓ]) : dft a s₁ = dft a s₂ := by
  rw [← dft_mod a s₁, ← dft_mod a s₂, h]

/-- Congruent frequencies modulo `ℓ` have equal `psd` values. -/
theorem psd_eq_of_modeq {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R)
    {s₁ s₂ : ℕ} (h : s₁ ≡ s₂ [MOD ℓ]) : psd a s₁ = psd a s₂ := by
  rw [psd_def, psd_def, dft_eq_of_modeq a h]

/-- Zero-frequency discrete Fourier transform equals `powerSumOne a` embedded in `ℂ`. -/
@[simp] theorem dft_zero {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) :
    dft a 0 = ((algebraMap R ℝ (powerSumOne a) : ℝ) : ℂ) := by
  simp [dft_def, powerSumOne_def]

/-- Zero-frequency power spectral density equals `powerSumOne a ^ 2` embedded in `ℝ`. -/
@[simp] theorem psd_zero {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) :
    psd a 0 = algebraMap R ℝ (powerSumOne a) ^ 2 := by
  rw [psd_def, dft_zero, Complex.normSq_ofReal, ← sq]

/-- Conjugate reflection symmetry `star (dft a (ℓ - s)) = dft a s` for `s ≤ ℓ`. -/
theorem star_dft_sub_self {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R)
    {s : ℕ} (hs : s ≤ ℓ) : star (dft a (ℓ - s)) = dft a s := by
  simp only [dft_def, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hℓ : ℓ ≠ 0 := (Nat.zero_lt_of_lt j.isLt).ne'
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_primitiveRoot_pow]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero ((ℓ - s) * j.val) (primitiveRoot_ne_zero ℓ))
  rw [mul_inv_cancel₀ (pow_ne_zero ((ℓ - s) * j.val) (primitiveRoot_ne_zero ℓ)), ← pow_add,
    ← add_mul, Nat.sub_add_cancel hs, pow_mul, primitiveRoot_pow_self hℓ, one_pow]

/-- Reflection symmetry `psd a (ℓ - s) = psd a s` for `s ≤ ℓ`. -/
theorem psd_sub_self {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R)
    {s : ℕ} (hs : s ≤ ℓ) : psd a (ℓ - s) = psd a s := by
  rw [psd_def, psd_def, ← Complex.normSq_conj, ← Complex.star_def, star_dft_sub_self a hs]

/-- Negation multiplies `dft` by `-1`. -/
theorem dft_neg {R : Type*} [CommRing R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft (-a) s = -dft a s := by
  simp [dft_def, Finset.sum_neg_distrib]

/-- Cyclic shift multiplies `dft` by a unit-modulus phase factor `primitiveRoot ℓ ^ (s * k)`. -/
theorem dft_shift {R : Type*} [CommSemiring R] [Algebra R ℝ] (k : ℕ) (a : Fin ℓ → R) (s : ℕ) :
    dft (shift k a) s = primitiveRoot ℓ ^ (s * k) * dft a s := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [dft_def]
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  rw [dft_def, dft_def, Finset.mul_sum, ← (cyclicAddEquiv k).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (⟨((cyclicAddEquiv k j).val + ℓ - k % ℓ) % ℓ,
      Nat.mod_lt _ hℓ⟩ : Fin ℓ) = j := by
    ext
    exact congrArg Fin.val ((cyclicAddEquiv k).symm_apply_apply j)
  rw [shift_apply, hidx, cyclicAddEquiv_apply, cyclicAdd_val]
  have hmod : s * ((j.val + k) % ℓ) ≡ s * k + s * j.val [MOD ℓ] := by
    have h1 : (j.val + k) % ℓ ≡ j.val + k [MOD ℓ] := Nat.mod_modEq _ _
    have h2 : s * ((j.val + k) % ℓ) ≡ s * (j.val + k) [MOD ℓ] := (Nat.ModEq.refl s).mul h1
    simpa [mul_add, add_comm] using h2
  rw [primitiveRoot_pow_eq_of_modeq hmod, pow_add]
  ring

end BasicSpectralProperties

section WienerKhinchinAndParseval

variable {ℓ : ℕ}

/-- Wiener--Khinchin theorem: the discrete Fourier transform of `r ↦ paf a r.val` equals the
power spectral density `psd a s`. -/
theorem dft_paf_eq_psd {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft (fun r : Fin ℓ ↦ paf a r.val) s = (psd a s : ℂ) := by
  let c : Fin ℓ → ℂ := fun j ↦ ((algebraMap R ℝ (a j) : ℝ) : ℂ)
  have hc_conj : ∀ k : Fin ℓ, star (c k) = c k := fun k ↦ by
    simp [c]
  have hnorm : ((psd a s : ℝ) : ℂ) = dft a s * star (dft a s) := by
    rw [psd_def, Complex.star_def, Complex.mul_conj]
  have hexpand : ∀ j : Fin ℓ,
      c j * primitiveRoot ℓ ^ (s * j.val) *
        (∑ k : Fin ℓ, star (c k * primitiveRoot ℓ ^ (s * k.val))) =
      ∑ k : Fin ℓ, c k * c j * (primitiveRoot ℓ ^ (s * j.val) *
        (primitiveRoot ℓ ^ (s * k.val))⁻¹) := fun j ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul, hc_conj, star_primitiveRoot_pow]
    ring
  have hcalc : dft a s * star (dft a s) = dft (fun r : Fin ℓ ↦ paf a r.val) s := by
    conv_lhs => rw [dft_def, star_sum, Finset.sum_mul]
    calc
      ∑ j : Fin ℓ, c j * primitiveRoot ℓ ^ (s * j.val) *
          ∑ k : Fin ℓ, star (c k * primitiveRoot ℓ ^ (s * k.val))
      = ∑ j : Fin ℓ, ∑ k : Fin ℓ,
          c k * c j * (primitiveRoot ℓ ^ (s * j.val) * (primitiveRoot ℓ ^ (s * k.val))⁻¹) :=
        Finset.sum_congr rfl fun j _ ↦ hexpand j
    _ = ∑ k : Fin ℓ, ∑ j : Fin ℓ,
          c k * c j * (primitiveRoot ℓ ^ (s * j.val) * (primitiveRoot ℓ ^ (s * k.val))⁻¹) :=
        Finset.sum_comm
    _ = ∑ k : Fin ℓ, ∑ r : Fin ℓ,
          c k * c (cyclicAdd k r.val) * primitiveRoot ℓ ^ (s * r.val) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (cyclicAddEquiv k.val).sum_comp]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcyc : cyclicAddEquiv k.val r = cyclicAdd k r.val := by
          ext; simp [add_comm]
        rw [hcyc]
        congr 1
        have hpow : primitiveRoot ℓ ^ (s * (cyclicAdd k r.val).val) =
            primitiveRoot ℓ ^ (s * k.val) * primitiveRoot ℓ ^ (s * r.val) := by
          have hmod : s * (cyclicAdd k r.val).val ≡ s * k.val + s * r.val [MOD ℓ] := by
            have h1 : (k.val + r.val) % ℓ ≡ k.val + r.val [MOD ℓ] := Nat.mod_modEq _ _
            rw [cyclicAdd_val]
            simpa [mul_add] using (Nat.ModEq.refl s).mul h1
          rw [primitiveRoot_pow_eq_of_modeq hmod, pow_add]
        rw [hpow]
        have hne : primitiveRoot ℓ ^ (s * k.val) ≠ 0 :=
          pow_ne_zero _ (primitiveRoot_ne_zero ℓ)
        calc
          primitiveRoot ℓ ^ (s * k.val) * primitiveRoot ℓ ^ (s * r.val) *
              (primitiveRoot ℓ ^ (s * k.val))⁻¹
            = (primitiveRoot ℓ ^ (s * k.val) * (primitiveRoot ℓ ^ (s * k.val))⁻¹) *
                primitiveRoot ℓ ^ (s * r.val) := by ring
          _ = primitiveRoot ℓ ^ (s * r.val) := by rw [mul_inv_cancel₀ hne, one_mul]
    _ = ∑ r : Fin ℓ, (∑ k : Fin ℓ, c k * c (cyclicAdd k r.val)) *
          primitiveRoot ℓ ^ (s * r.val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
    _ = dft (fun r : Fin ℓ ↦ paf a r.val) s := by
        rw [dft_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        rw [map_paf, paf_eq_sum_cyclicAdd]
        simp [c]
  exact hcalc.symm.trans hnorm.symm

/-- Complex exponential expansion of `psd a s` in terms of `paf a`. -/
theorem psd_eq_sum_paf_mul_primitiveRoot {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) :
    (psd a s : ℂ) =
      ∑ r : Fin ℓ, ((algebraMap R ℝ (paf a r.val) : ℝ) : ℂ) *
        primitiveRoot ℓ ^ (s * r.val) :=
  (dft_paf_eq_psd a s).symm.trans (dft_def _ s)

/-- Real cosine expansion of `psd a s` in terms of `paf a`. -/
theorem psd_eq_sum_paf_mul_cos {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) :
    psd a s =
      ∑ r : Fin ℓ, algebraMap R ℝ (paf a r.val) *
        Real.cos (2 * Real.pi * s * r.val / ℓ) := by
  have h := congrArg Complex.re (psd_eq_sum_paf_mul_primitiveRoot a s)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  refine h.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  have harg :
      (primitiveRoot ℓ ^ (s * r.val)).re = Real.cos (2 * Real.pi * s * r.val / ℓ) := by
    rw [primitiveRoot_def, ← Complex.exp_natCast_mul]
    have hmul : ((s * r.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
        ((2 * Real.pi * s * r.val / ℓ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I_re]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, harg]

@[simp] theorem psd_shift {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (k : ℕ) (a : Fin ℓ → R) (s : ℕ) : psd (shift k a) s = psd a s := by
  apply Complex.ofReal_injective
  simp only [psd_eq_sum_paf_mul_primitiveRoot, paf_shift]

@[simp] theorem psd_shiftInt {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (k : ℤ) (a : Fin ℓ → R) (s : ℕ) : psd (shiftInt k a) s = psd a s := by
  apply Complex.ofReal_injective
  simp only [psd_eq_sum_paf_mul_primitiveRoot, paf_shiftInt]

@[simp] theorem psd_reverse {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) : psd (reverse a) s = psd a s := by
  apply Complex.ofReal_injective
  simp only [psd_eq_sum_paf_mul_primitiveRoot, paf_reverse]

@[simp] theorem psd_neg {R : Type*} [CommRing R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : ℕ) : psd (-a) s = psd a s := by
  rw [psd_def, psd_def, dft_neg, Complex.normSq_neg]

/-- Parseval's identity: the sum of `psd a s` over all `s : Fin ℓ` equals
`ℓ * powerSumTwo a`. -/
theorem sum_psd_eq {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) :
    ∑ s : Fin ℓ, psd a s.val = ℓ * algebraMap R ℝ (powerSumTwo a) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  apply Complex.ofReal_injective
  push_cast
  simp_rw [psd_eq_sum_paf_mul_primitiveRoot]
  rw [Finset.sum_comm]
  have hswap :
      (∑ r : Fin ℓ, ∑ s : Fin ℓ,
        ((algebraMap R ℝ (paf a r.val) : ℝ) : ℂ) * primitiveRoot ℓ ^ (s.val * r.val)) =
      ∑ r : Fin ℓ, ((algebraMap R ℝ (paf a r.val) : ℝ) : ℂ) *
        (if ℓ ∣ r.val then (ℓ : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simpa [mul_comm] using sum_primitiveRoot_pow hℓ r.val
  rw [hswap]
  let z0 : Fin ℓ := ⟨0, hℓ⟩
  have honly : ∀ r : Fin ℓ, r ≠ z0 →
      ((algebraMap R ℝ (paf a r.val) : ℝ) : ℂ) *
        (if ℓ ∣ r.val then (ℓ : ℂ) else 0) = 0 := by
    intro r hr
    have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hndvd : ¬ ℓ ∣ r.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) r.isLt
    simp [hndvd]
  rw [Finset.sum_eq_single z0 (fun r _ hr ↦ honly r hr)
    (fun h ↦ absurd (Finset.mem_univ z0) h)]
  simp [z0, paf_zero, mul_comm]

/-- Fourier inversion of autocorrelation: for `0 < ℓ`, `paf a r` is recovered from `psd a s`. -/
theorem paf_eq_inv_length_mul_sum_psd (hℓ : 0 < ℓ) {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (r : ℕ) :
    ((algebraMap R ℝ (paf a r) : ℝ) : ℂ) =
      (ℓ : ℂ)⁻¹ * ∑ s : Fin ℓ, (psd a s.val : ℂ) * (primitiveRoot ℓ ^ (s.val * r))⁻¹ := by
  let r0 : ℕ := r % ℓ
  have hr0_lt : r0 < ℓ := Nat.mod_lt r hℓ
  let rFin : Fin ℓ := ⟨r0, hr0_lt⟩
  have hr_eq : paf a r = paf a r0 := (paf_mod a r).symm
  have hpow_eq : ∀ s : Fin ℓ,
      primitiveRoot ℓ ^ (s.val * r) = primitiveRoot ℓ ^ (s.val * r0) :=
    fun s ↦
      (primitiveRoot_pow_eq_of_modeq ((Nat.ModEq.refl s.val).mul (Nat.mod_modEq r ℓ))).symm
  rw [hr_eq]
  simp_rw [hpow_eq, psd_eq_sum_paf_mul_primitiveRoot, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ u : Fin ℓ,
      (∑ s : Fin ℓ, ((algebraMap R ℝ (paf a u.val) : ℝ) : ℂ) *
        primitiveRoot ℓ ^ (s.val * u.val) * (primitiveRoot ℓ ^ (s.val * r0))⁻¹) =
      ((algebraMap R ℝ (paf a u.val) : ℝ) : ℂ) * (if u = rFin then (ℓ : ℂ) else 0) := by
    intro u
    have hmul : ∀ s : Fin ℓ,
        ((algebraMap R ℝ (paf a u.val) : ℝ) : ℂ) * primitiveRoot ℓ ^ (s.val * u.val) *
          (primitiveRoot ℓ ^ (s.val * r0))⁻¹ =
        ((algebraMap R ℝ (paf a u.val) : ℝ) : ℂ) *
          primitiveRoot ℓ ^ ((u.val + (ℓ - r0)) * s.val) := fun s ↦ by
      rw [mul_assoc]
      congr 1
      have hsub : primitiveRoot ℓ ^ (s.val * r0) =
          (primitiveRoot ℓ ^ (s.val * (ℓ - r0)))⁻¹ := by
        apply mul_left_cancel₀ (pow_ne_zero (s.val * (ℓ - r0)) (primitiveRoot_ne_zero ℓ))
        rw [mul_inv_cancel₀ (pow_ne_zero (s.val * (ℓ - r0)) (primitiveRoot_ne_zero ℓ)),
          mul_comm (primitiveRoot ℓ ^ (s.val * (ℓ - r0))), ← pow_add, ← mul_add,
          Nat.add_sub_of_le (le_of_lt hr0_lt), mul_comm s.val ℓ, pow_mul,
          primitiveRoot_pow_self hℓ.ne', one_pow]
      rw [hsub, inv_inv, ← pow_add, ← mul_add, add_comm u.val (ℓ - r0), mul_comm s.val]
    simp_rw [hmul, ← Finset.mul_sum, sum_primitiveRoot_pow hℓ (u.val + (ℓ - r0))]
    congr 2
    have hdvd_iff : ℓ ∣ u.val + (ℓ - r0) ↔ u = rFin := by
      constructor
      · intro ⟨k, hk⟩
        have hpos : 0 < u.val + (ℓ - r0) := by omega
        have hu_lt : u.val < ℓ := u.isLt
        have hlt2 : u.val + (ℓ - r0) < 2 * ℓ := by omega
        have hk1 : k = 1 := by nlinarith
        subst hk1
        ext; change u.val = r0; omega
      · intro hu
        rw [hu]
        change ℓ ∣ r0 + (ℓ - r0)
        rw [Nat.add_sub_of_le (le_of_lt hr0_lt)]
    simp [hdvd_iff]
  simp_rw [hterm]
  rw [Finset.sum_eq_single rFin (fun u _ hu ↦ by simp [hu])
    (fun h ↦ absurd (Finset.mem_univ rFin) h)]
  simp only [↓reduceIte, rFin]
  have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [mul_comm _ (ℓ : ℂ), ← mul_assoc, inv_mul_cancel₀ hℓc, one_mul]

end WienerKhinchinAndParseval

section MultiplierSpectralConstancy

variable {ℓ : ℕ}

private def zmodUnitFinEquiv (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) : Fin ℓ ≃ Fin ℓ where
  toFun r := ⟨((u : ZMod ℓ) * (r.val : ZMod ℓ)).val, ZMod.val_lt _⟩
  invFun q := ⟨(((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (q.val : ZMod ℓ)).val, ZMod.val_lt _⟩
  left_inv r := by
    ext
    dsimp only
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt r.isLt]
  right_inv q := by
    ext
    dsimp only
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt q.isLt]

/-- Spectral constancy on multiplier orbits: if `t ∈ (ZMod ℓ)ˣ` is a sequence multiplier of a
sign sequence `a`, then `psd a ((t : ZMod ℓ).val * s) = psd a s`. -/
theorem IsSeqMultiplier.psd_val_mul [NeZero ℓ] {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (ht : IsSeqMultiplier a t) (ha : IsSignSeq a) (s : ℕ) :
    psd a ((t : ZMod ℓ).val * s) = psd a s := by
  apply Complex.ofReal_injective
  rw [psd_eq_sum_paf_mul_primitiveRoot, psd_eq_sum_paf_mul_primitiveRoot]
  rw [← (zmodUnitFinEquiv ℓ t⁻¹).sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hr_val : (zmodUnitFinEquiv ℓ t⁻¹ q).val =
      (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (q.val : ZMod ℓ)).val := rfl
  have hpaf : paf a (zmodUnitFinEquiv ℓ t⁻¹ q).val = paf a q.val := by
    have hmod : (zmodUnitFinEquiv ℓ t⁻¹ q).val ≡
        (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)).val * q.val [MOD ℓ] := by
      rw [← ZMod.natCast_eq_natCast_iff, hr_val, ZMod.natCast_zmod_val, Nat.cast_mul,
        ZMod.natCast_zmod_val]
    rw [paf_eq_of_modeq a hmod, ht.paf_inv_val_mul ha q.val]
  have hpow :
      primitiveRoot ℓ ^ (((t : ZMod ℓ).val * s) * (zmodUnitFinEquiv ℓ t⁻¹ q).val) =
        primitiveRoot ℓ ^ (s * q.val) := by
    apply primitiveRoot_pow_eq_of_modeq
    rw [← ZMod.natCast_eq_natCast_iff, hr_val]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    calc
      (t : ZMod ℓ) * (s : ZMod ℓ) * (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (q.val : ZMod ℓ))
        = ((t : ZMod ℓ) * ((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) *
            ((s : ZMod ℓ) * (q.val : ZMod ℓ)) := by ring
      _ = (s : ZMod ℓ) * (q.val : ZMod ℓ) := by rw [Units.mul_inv, one_mul]
  rw [hpaf, hpow]

/-- Inverse-multiplier spectral constancy:
`psd a (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val * s) = psd a s`. -/
theorem IsSeqMultiplier.psd_inv_val_mul [NeZero ℓ] {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (ht : IsSeqMultiplier a t) (ha : IsSignSeq a) (s : ℕ) :
    psd a (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val * s) = psd a s :=
  ht.inv.psd_val_mul ha s

end MultiplierSpectralConstancy

section LegendrePairSpectral

variable {ℓ : ℕ}

/-- Fletcher--Gysin--Seberry spectral identity at any frequency `s` with `¬ ℓ ∣ s`:
`psd a s + psd b s = 2 * ℓ + 2`. -/
theorem IsLegendrePair.psd_add_psd_eq_of_not_dvd {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    {s : ℕ} (hs : ¬ ℓ ∣ s) : psd a s + psd b s = 2 * (ℓ : ℝ) + 2 := by
  have hℓ : 0 < ℓ := h.pos_length
  apply Complex.ofReal_injective
  push_cast
  rw [psd_eq_sum_paf_mul_primitiveRoot, psd_eq_sum_paf_mul_primitiveRoot,
    ← Finset.sum_add_distrib]
  simp only [eq_intCast, Complex.ofReal_intCast]
  let z0 : Fin ℓ := ⟨0, hℓ⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (fun r : Fin ℓ ↦ ((paf a r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val) +
      ((paf b r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val))
    (Finset.mem_univ z0)
  rw [← hsplit]
  have hz0 : ((paf a z0.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * z0.val) +
      ((paf b z0.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * z0.val) = 2 * (ℓ : ℂ) := by
    simp only [z0, h.sign_left.paf_zero_eq, h.sign_right.paf_zero_eq, mul_zero, pow_zero,
      mul_one]
    push_cast; ring
  have hrest : (∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase z0,
      (((paf a r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val) +
        ((paf b r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val))) = 2 := by
    have hfilt : (Finset.univ : Finset (Fin ℓ)).erase z0 =
        (Finset.univ : Finset (Fin ℓ)).filter (fun r ↦ r.val ≠ 0) := by
      ext r; simp [z0, Fin.ext_iff]
    rw [hfilt]
    have hterm : ∀ r ∈ (Finset.univ : Finset (Fin ℓ)).filter (fun r ↦ r.val ≠ 0),
        ((paf a r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val) +
          ((paf b r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val) =
        (-2 : ℂ) * primitiveRoot ℓ ^ (s * r.val) := by
      intro r hr
      have hr0 : r.val ≠ 0 := (Finset.mem_filter.mp hr).2
      have hndvd : ¬ ℓ ∣ r.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) r.isLt
      have hpaf : paf a r.val + paf b r.val = -2 := h.paf_add_eq_of_not_dvd r.val hndvd
      have hpaf_c : ((paf a r.val : ℤ) : ℂ) + ((paf b r.val : ℤ) : ℂ) = (-2 : ℂ) := by
        exact_mod_cast hpaf
      calc
        ((paf a r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val) +
            ((paf b r.val : ℤ) : ℂ) * primitiveRoot ℓ ^ (s * r.val)
          = (((paf a r.val : ℤ) : ℂ) + ((paf b r.val : ℤ) : ℂ)) *
              primitiveRoot ℓ ^ (s * r.val) := by ring
        _ = (-2 : ℂ) * primitiveRoot ℓ ^ (s * r.val) := by rw [hpaf_c]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_filter_ne_zero_primitiveRoot_pow hℓ hs]
    ring
  rw [hz0, hrest]

/-- Fletcher--Gysin--Seberry spectral identity on `1 ≤ s ≤ (ℓ - 1) / 2`. -/
theorem IsLegendrePair.psd_add_psd_eq {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ (ℓ - 1) / 2) :
    psd a s + psd b s = 2 * (ℓ : ℝ) + 2 := by
  have hℓ : 0 < ℓ := h.pos_length
  exact h.psd_add_psd_eq_of_not_dvd (Nat.not_dvd_of_pos_of_lt hs₁ (by omega))

/-- PSD filtering upper bound on the left component of a Legendre pair. -/
theorem IsLegendrePair.psd_le_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    {s : ℕ} (hs : ¬ ℓ ∣ s) : psd a s ≤ 2 * (ℓ : ℝ) + 2 := by
  linarith [h.psd_add_psd_eq_of_not_dvd hs, psd_nonneg b s]

/-- PSD filtering upper bound on the right component of a Legendre pair. -/
theorem IsLegendrePair.psd_le_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    {s : ℕ} (hs : ¬ ℓ ∣ s) : psd b s ≤ 2 * (ℓ : ℝ) + 2 :=
  h.symm.psd_le_left hs

/-- PSD filtering criterion: if `2 * ℓ + 2 < psd a s` at some `1 ≤ s ≤ (ℓ - 1) / 2`, then `a`
cannot belong to any Legendre pair. -/
theorem not_exists_isLegendrePair_of_lt_psd {a : Fin ℓ → ℤ} {s : ℕ}
    (hlt : 2 * (ℓ : ℝ) + 2 < psd a s) (hs₁ : 1 ≤ s) (hs₂ : s ≤ (ℓ - 1) / 2) :
    ¬ ∃ b : Fin ℓ → ℤ, IsLegendrePair a b := by
  rintro ⟨b, hab⟩
  have hℓ_pos := hab.pos_length
  have hle := hab.psd_le_left (Nat.not_dvd_of_pos_of_lt hs₁ (by omega))
  linarith

/-- Full spectral characterization of Legendre pairs: for odd `ℓ` and sign sequences `a, b`,
`(a, b)` is a Legendre pair iff `psd a s + psd b s = 2 * ℓ + 2` for all
`1 ≤ s ≤ (ℓ - 1) / 2`. -/
theorem isLegendrePair_iff_psd_add_psd_eq {a b : Fin ℓ → ℤ} (hℓ : Odd ℓ)
    (ha : IsSignSeq a) (hb : IsSignSeq b) :
    IsLegendrePair a b ↔
      ∀ s, 1 ≤ s → s ≤ (ℓ - 1) / 2 → psd a s + psd b s = 2 * (ℓ : ℝ) + 2 := by
  refine ⟨fun h _ hs₁ hs₂ ↦ h.psd_add_psd_eq hs₁ hs₂, fun hspec ↦ ?_⟩
  rcases hℓ with ⟨m, hm⟩
  have hℓ_pos : 0 < ℓ := by omega
  have hfull : ∀ s, 1 ≤ s → s < ℓ → psd a s + psd b s = 2 * (ℓ : ℝ) + 2 := by
    intro s hs₁ hs₂
    by_cases hle : s ≤ (ℓ - 1) / 2
    · exact hspec s hs₁ hle
    · rw [← psd_sub_self a (le_of_lt hs₂), ← psd_sub_self b (le_of_lt hs₂)]
      exact hspec (ℓ - s) (by omega) (by omega)
  have hparseval : ∑ s : Fin ℓ, (psd a s.val + psd b s.val) = 2 * (ℓ : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, sum_psd_eq, sum_psd_eq]
    simp only [ha.powerSumTwo_eq, hb.powerSumTwo_eq, eq_intCast, Int.cast_natCast]
    ring
  let z0 : Fin ℓ := ⟨0, hℓ_pos⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (fun s : Fin ℓ ↦ psd a s.val + psd b s.val) (Finset.mem_univ z0)
  have hrest_sum : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase z0, (psd a s.val + psd b s.val) =
      ((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 2) := by
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin ℓ)).erase z0,
        psd a s.val + psd b s.val = 2 * (ℓ : ℝ) + 2 := fun s hs ↦ by
      have hs0 : s.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h0)
      exact hfull s.val (Nat.pos_of_ne_zero hs0) s.isLt
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hℓ_pos, Nat.cast_one]
  have hzero_psd : psd a 0 + psd b 0 = 2 := by
    have hz0 : psd a z0.val + psd b z0.val = psd a 0 + psd b 0 := rfl
    rw [hrest_sum, hz0] at hsplit
    linarith
  refine ⟨⟨m, hm⟩, ha, hb, fun r hr₁ hr₂ ↦ ?_⟩
  have hr_ndvd : ¬ ℓ ∣ r := Nat.not_dvd_of_pos_of_lt hr₁ (by omega)
  have hinv_a := paf_eq_inv_length_mul_sum_psd hℓ_pos a r
  have hinv_b := paf_eq_inv_length_mul_sum_psd hℓ_pos b r
  have hsum_inv : ((paf a r + paf b r : ℤ) : ℂ) =
      (ℓ : ℂ)⁻¹ * ∑ s : Fin ℓ, ((psd a s.val + psd b s.val : ℝ) : ℂ) *
        (primitiveRoot ℓ ^ (s.val * r))⁻¹ := by
    have hadd := congrArg₂ (· + ·) hinv_a hinv_b
    simp only [eq_intCast] at hadd
    push_cast at hadd ⊢
    rw [hadd, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hinv_sum_filter :
      (∑ s ∈ (Finset.univ : Finset (Fin ℓ)).filter (fun s ↦ s.val ≠ 0),
        (primitiveRoot ℓ ^ (s.val * r))⁻¹) = -1 := by
    have hstar := congrArg star (sum_filter_ne_zero_primitiveRoot_pow hℓ_pos hr_ndvd)
    rw [star_sum, Complex.star_def, map_neg, map_one] at hstar
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hstar
    rw [← Complex.star_def, star_primitiveRoot_pow, mul_comm s.val r]
  have hsplit_c := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (fun s : Fin ℓ ↦ ((psd a s.val + psd b s.val : ℝ) : ℂ) *
      (primitiveRoot ℓ ^ (s.val * r))⁻¹)
    (Finset.mem_univ z0)
  have hz0_c : ((psd a z0.val + psd b z0.val : ℝ) : ℂ) *
      (primitiveRoot ℓ ^ (z0.val * r))⁻¹ = 2 := by
    have hz : psd a z0.val + psd b z0.val = 2 := hzero_psd
    simp only [z0, zero_mul, pow_zero, inv_one, mul_one, hz, Complex.ofReal_ofNat]
  have hrest_c : (∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase z0,
      ((psd a s.val + psd b s.val : ℝ) : ℂ) * (primitiveRoot ℓ ^ (s.val * r))⁻¹) =
      -(2 * (ℓ : ℂ) + 2) := by
    have hfilt : (Finset.univ : Finset (Fin ℓ)).erase z0 =
        (Finset.univ : Finset (Fin ℓ)).filter (fun s ↦ s.val ≠ 0) := by
      ext s; simp [z0, Fin.ext_iff]
    rw [hfilt]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin ℓ)).filter (fun s ↦ s.val ≠ 0),
        ((psd a s.val + psd b s.val : ℝ) : ℂ) * (primitiveRoot ℓ ^ (s.val * r))⁻¹ =
        (2 * (ℓ : ℂ) + 2) * (primitiveRoot ℓ ^ (s.val * r))⁻¹ := fun s hs ↦ by
      have hs0 : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
      have hreal : psd a s.val + psd b s.val = 2 * (ℓ : ℝ) + 2 :=
        hfull s.val (Nat.pos_of_ne_zero hs0) s.isLt
      rw [hreal]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hinv_sum_filter]
    ring
  rw [← hsplit_c, hz0_c, hrest_c] at hsum_inv
  have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
  have hfin_c : ((paf a r + paf b r : ℤ) : ℂ) = ((-2 : ℤ) : ℂ) := by
    rw [hsum_inv]
    field_simp [hℓc]
    ring
  exact Int.cast_injective hfin_c

end LegendrePairSpectral

section UpstreamSpectralBridges

variable {ℓ : ℕ}

/-- Transport of `PeriodicSeq.psd` to `PaperLib.ZMod.psd` along `ZMod.finEquiv ℓ`. -/
theorem psd_eq_zmod_psd [NeZero ℓ] {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (a : Fin ℓ → R) (s : Fin ℓ) :
    psd a s.val =
      PaperLib.ZMod.psd (fun x ↦ ((algebraMap R ℝ (a ((ZMod.finEquiv ℓ).symm x)) : ℝ) : ℂ))
        (ZMod.finEquiv ℓ s) := by
  rw [psd_eq_sum_paf_mul_cos,
    PaperLib.ZMod.psd_eq_sum_paf_cos (fun x ↦ algebraMap R ℝ (a ((ZMod.finEquiv ℓ).symm x)))
      (ZMod.finEquiv ℓ s),
    ← (ZMod.finEquiv ℓ).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hval : ∀ u : Fin ℓ, (ZMod.finEquiv ℓ u).val = u.val := fun u ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ℓ)
    rfl
  have hpaf :
      PaperLib.ZMod.paf (fun x ↦ algebraMap R ℝ (a ((ZMod.finEquiv ℓ).symm x)))
        ((ZMod.finEquiv ℓ).toEquiv r) = algebraMap R ℝ (paf a r.val) := by
    change PaperLib.ZMod.paf ((fun i ↦ algebraMap R ℝ (a i)) ∘ (ZMod.finEquiv ℓ).symm)
        (ZMod.finEquiv ℓ r) = algebraMap R ℝ (paf a r.val)
    rw [← paf_eq_zmod_paf (fun i ↦ algebraMap R ℝ (a i)) r, ← map_paf]
  rw [hpaf]
  congr 1
  rw [RingEquiv.toEquiv_eq_coe]
  change Real.cos (2 * Real.pi * s.val * r.val / ℓ) =
    Real.cos (2 * Real.pi * (ZMod.finEquiv ℓ r).val * (ZMod.finEquiv ℓ s).val / ℓ)
  rw [hval r, hval s]
  congr 1
  ring

/-- Spectral characterization of finite-index Legendre pairs via `PaperLib.ZMod.psd`. -/
theorem isLegendrePair_iff_zmod_psd [NeZero ℓ] {a b : Fin ℓ → ℤ}
    (ha : IsSignSeq a) (hb : IsSignSeq b)
    (hsum : powerSumOne a ^ 2 + powerSumOne b ^ 2 = 2) :
    IsLegendrePair a b ↔
      ∀ k : ZMod ℓ, k ≠ 0 →
        PaperLib.ZMod.psd (fun x ↦ ((a ((ZMod.finEquiv ℓ).symm x) : ℤ) : ℂ)) k +
          PaperLib.ZMod.psd (fun x ↦ ((b ((ZMod.finEquiv ℓ).symm x) : ℤ) : ℂ)) k =
            2 * (ℓ : ℝ) + 2 := by
  have hsum_zmod :
      (∑ x : ZMod ℓ, (a ∘ (ZMod.finEquiv ℓ).symm) x) ^ 2 +
        (∑ x : ZMod ℓ, (b ∘ (ZMod.finEquiv ℓ).symm) x) ^ 2 = 2 := by
    have hsum_eq : ∀ c : Fin ℓ → ℤ,
        ∑ x : ZMod ℓ, (c ∘ (ZMod.finEquiv ℓ).symm) x = powerSumOne c := fun c ↦ by
      rw [← (ZMod.finEquiv ℓ).toEquiv.sum_comp, powerSumOne_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      exact congrArg c ((ZMod.finEquiv ℓ).symm_apply_apply i)
    rw [hsum_eq a, hsum_eq b]
    exact hsum
  exact isLegendrePair_iff_zmod.trans
    (PaperLib.ZMod.isLegendrePair_iff_psd (fun x ↦ isSignSeq_iff.mp ha _)
      (fun x ↦ isSignSeq_iff.mp hb _) hsum_zmod)

end UpstreamSpectralBridges

end PeriodicSeq
