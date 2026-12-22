module

public import Mathlib.Analysis.Fourier.ZMod
import PaperLib.Combinatorics.Design.ComplementarySequence.Basic
import PaperLib.Combinatorics.LegendrePair.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases

/-!
# Binary and Quaternary Legendre Pairs, Periodic Autocorrelation, and Power Spectral Density

Algebraic and spectral theory of binary and quaternary Legendre pairs of finite complex sequences
under standard Lean axioms. For `A : Fin ℓ → ℂ`, we define the periodic left shift
`LegendrePair.periodicShift`, periodic autocorrelation `LegendrePair.paf` (backed by
`PaperLib.ZMod.starPaf`), discrete Fourier transform `LegendrePair.dftWith` / `LegendrePair.dft`
(backed by `ZMod.dft`), and power spectral density `LegendrePair.psdWith` / `LegendrePair.psd`
(backed by `PaperLib.ZMod.psd`), and prove the Wiener–Khinchin identity, the odd-length theorem for
binary Legendre pairs, the constant PSD-sum characterization, the Kotsireas–Winterhof balance
normalization theorem for even lengths, the canonical open existence conjectures, and concrete
witnesses at lengths `ℓ = 3` and `ℓ = 2`.

## Main declarations

- `LegendrePair.periodicShift`, `LegendrePair.paf`: periodic left shift and periodic
  autocorrelation function with lag-`0`, shift, conjugation, unimodular scaling, and `ℓ - s`
  symmetries.
- `LegendrePair.primRoot`, `LegendrePair.dftWith`, `LegendrePair.dft`, `LegendrePair.psdWith`,
  `LegendrePair.psd`: canonical `ℓ`-th root of unity, discrete Fourier transform (with
  `LegendrePair.dft_eq_zmodDft`), power spectral density, and Wiener–Khinchin identities
  `LegendrePair.psdWith_eq_sum_star_paf`, `LegendrePair.psdWith_eq_sum_paf_inv`,
  `LegendrePair.psd_eq_sum_star_paf`, and `LegendrePair.psd_eq_sum_paf_inv`.
- `LegendrePair.IsLegendrePair`, `LegendrePair.binaryAlphabet`,
  `LegendrePair.IsBinaryLegendrePair`, `LegendrePair.IsBinaryLegendrePair.odd_length`: general and
  binary Legendre pairs and the odd-length theorem.
- `LegendrePair.quaternaryAlphabet`, `LegendrePair.IsQuaternaryLegendrePair`,
  `LegendrePair.IsQuaternaryLegendrePair.psdWith_add_eq`,
  `LegendrePair.IsQuaternaryLegendrePair.psd_add_eq`,
  `LegendrePair.IsQuaternaryLegendrePair.psd_zero_add_eq_two`,
  `LegendrePair.isQuaternaryLegendrePair_iff_psd_add_eq`: decidability-free quaternary alphabet
  `{1, -1, I, -I}` and constant PSD-sum characterization.
- `LegendrePair.exists_int_sum_of_mem_quaternaryAlphabet`,
  `LegendrePair.IsQuaternaryLegendrePair.sum_zero_or_norm_sq_two`,
  `LegendrePair.IsQuaternaryLegendrePair.exists_balanced`: Gaussian-integer row-sum parity and
  even-length balance normalization (`∑ A' = 0`, `∑ B' = 1 + I`).
- `LegendrePair.BinaryLegendrePairConjecture`,
  `LegendrePair.EvenQuaternaryLegendrePairConjecture`,
  `LegendrePair.exists_quaternaryLegendrePair_of_conjectures`,
  `LegendrePair.isBinaryLegendrePair_fin_three`, `LegendrePair.isQuaternaryLegendrePair_fin_two`,
  `LegendrePair.not_exists_isBinaryLegendrePair_fin_two`: open existence conjectures and concrete
  benchmark witnesses.

## References

* Ilias S. Kotsireas, Christoph Koutschan, Arne Winterhof, *Quaternary Legendre pairs II*,
  arXiv:2408.16318 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace LegendrePair

/-! ### Periodic shift and periodic autocorrelation function -/

/-- Periodic left shift of a length-`ℓ` sequence `A : Fin ℓ → α` by `s : ℕ` positions, mapping
index `j` to `(j + s) mod ℓ`. -/
def periodicShift {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) (s : ℕ) : Fin ℓ → α :=
  fun j ↦ A ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩

theorem periodicShift_def {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) (s : ℕ) :
    periodicShift A s = fun j ↦ A ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩ := by rfl

@[simp, grind =]
theorem periodicShift_apply {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) (s : ℕ) (j : Fin ℓ) :
    periodicShift A s j = A ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩ := by rfl

/-- Shifting a sequence by `0` positions is the identity. -/
@[simp]
theorem periodicShift_zero {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) :
    periodicShift A 0 = A := by
  ext j; simp [Nat.mod_eq_of_lt j.isLt]

/-- Periodic shift depends on the shift `s` only modulo `ℓ`. -/
theorem periodicShift_mod {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) (s : ℕ) :
    periodicShift A (s % ℓ) = periodicShift A s := by
  ext j; simp [Nat.add_mod]

@[simp]
theorem periodicShift_self {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) :
    periodicShift A ℓ = A := by
  rw [← periodicShift_mod, Nat.mod_self, periodicShift_zero]

/-- Iterated periodic left shifts add their shift amounts. -/
theorem periodicShift_add {α : Type*} {ℓ : ℕ} (A : Fin ℓ → α) (s t : ℕ) :
    periodicShift (periodicShift A s) t = periodicShift A (s + t) := by
  ext j
  simp only [periodicShift_apply]
  congr 1
  ext; dsimp only
  rw [Nat.mod_add_mod, add_assoc, add_comm t s]

/-- Periodic autocorrelation function of a complex sequence `A : Fin ℓ → ℂ` at lag `s : ℕ`,
defined by `∑ j : Fin ℓ, A j * star (A ((j + s) mod ℓ))`. -/
noncomputable def paf {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) : ℂ :=
  match ℓ with
  | 0 => 0
  | m + 1 =>
    PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
      (s : ZMod (m + 1))

theorem paf_def {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    paf A s = ∑ j : Fin ℓ, A j * star (A ⟨(j.val + s) % ℓ, Nat.mod_lt _ j.pos⟩) := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    let s' : Fin (m + 1) := ⟨s % (m + 1), Nat.mod_lt s (Nat.succ_pos m)⟩
    have hs' : ZMod.finEquiv (m + 1) s' = (s : ZMod (m + 1)) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) s')]
      change ((s'.val : ℕ) : ZMod (m + 1)) = (s : ZMod (m + 1))
      exact ZMod.natCast_mod s (m + 1)
    change PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
      (s : ZMod (m + 1)) = _
    rw [← hs', PaperLib.ZMod.starPaf_comp_finEquiv_symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 3
    ext
    exact Nat.add_mod_mod j.val s (m + 1)

theorem paf_eq_sum_periodicShift {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    paf A s = ∑ j : Fin ℓ, A j * star (periodicShift A s j) := by
  simpa only [periodicShift_apply] using paf_def A s

/-- Periodic autocorrelation depends on the lag `s` only modulo `ℓ`. -/
theorem paf_mod {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    paf A (s % ℓ) = paf A s := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        ((s % (m + 1) : ℕ) : ZMod (m + 1)) =
      PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1))
    rw [ZMod.natCast_mod]

/-- At lag `0`, the periodic autocorrelation equals the sum of squared norms of the entries. -/
theorem paf_zero {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    paf A 0 = ∑ j : Fin ℓ, (‖A j‖ : ℂ) ^ 2 := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) 0 = _
    rw [PaperLib.ZMod.starPaf_zero_complex]
    exact Fintype.sum_equiv (ZMod.finEquiv (m + 1)).symm.toEquiv _ _ fun _ ↦ rfl

/-- For a sequence of unit-norm complex numbers, `paf A 0 = ℓ`. -/
theorem paf_zero_of_norm_eq_one {ℓ : ℕ} {A : Fin ℓ → ℂ} (hA : ∀ j, ‖A j‖ = 1) :
    paf A 0 = ℓ := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) 0 =
      ((m + 1 : ℕ) : ℂ)
    exact PaperLib.ZMod.starPaf_zero_of_norm_eq_one fun x ↦ hA _

/-- Complementary-lag conjugate symmetry `paf A (ℓ - s) = star (paf A s)` for `s ≤ ℓ`. -/
theorem paf_sub {ℓ : ℕ} (A : Fin ℓ → ℂ) {s : ℕ} (hs : s ≤ ℓ) :
    paf A (ℓ - s) = star (paf A s) := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        ((m + 1 - s : ℕ) : ZMod (m + 1)) =
      star (PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1)))
    have hcast : ((m + 1 - s : ℕ) : ZMod (m + 1)) = -(s : ZMod (m + 1)) := by
      rw [Nat.cast_sub hs, ZMod.natCast_self, zero_sub]
    rw [hcast, PaperLib.ZMod.starPaf_neg]

/-- Scaling a sequence by a unit-norm scalar leaves its periodic autocorrelation unchanged. -/
theorem paf_smul_of_norm_eq_one {ℓ : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (A : Fin ℓ → ℂ) (s : ℕ) :
    paf (u • A) s = paf A s := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf
        (u • fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) (s : ZMod (m + 1)) =
      PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1))
    exact PaperLib.ZMod.starPaf_smul_of_norm_eq_one hu _ _

/-- Conjugating a sequence conjugates its periodic autocorrelation at every lag. -/
theorem paf_conj {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    paf (star A) s = star (paf A s) := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf
        (star fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) (s : ZMod (m + 1)) =
      star (PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1)))
    exact PaperLib.ZMod.starPaf_conj _ _

/-- Periodic autocorrelation is invariant under periodic left shifts. -/
theorem paf_periodicShift {ℓ : ℕ} (A : Fin ℓ → ℂ) (t s : ℕ) :
    paf (periodicShift A t) s = paf A s := by
  cases ℓ with
  | zero => simp [paf]
  | succ m =>
    change PaperLib.ZMod.starPaf
        (fun x : ZMod (m + 1) ↦ periodicShift A t ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1)) =
      PaperLib.ZMod.starPaf (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (s : ZMod (m + 1))
    have hfn :
        (fun x : ZMod (m + 1) ↦ periodicShift A t ((ZMod.finEquiv (m + 1)).symm x)) =
          ZMod.cyclicTranslate (-(t : ZMod (m + 1)))
            (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) := by
      ext x
      rw [periodicShift_apply, ZMod.cyclicTranslate_apply, sub_neg_eq_add]
      congr 1
      ext
      change (((ZMod.finEquiv (m + 1)).symm x).val + t) % (m + 1) =
        ((ZMod.finEquiv (m + 1)).symm (x + (t : ZMod (m + 1)))).val
      change (x.val + t) % (m + 1) = (x + (t : ZMod (m + 1))).val
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [hfn, PaperLib.ZMod.starPaf_cyclicTranslate]

/-! ### Discrete Fourier transform, power spectral density, and Wiener–Khinchin identity -/

/-- Canonical complex `ℓ`-th root of unity `exp (2 * π * I / ℓ)`. -/
noncomputable def primRoot (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

theorem primRoot_def (ℓ : ℕ) :
    primRoot ℓ = Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)) := by rfl

/-- For `0 < ℓ`, `primRoot ℓ` is a primitive `ℓ`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_primRoot {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsPrimitiveRoot (primRoot ℓ) ℓ :=
  Complex.isPrimitiveRoot_exp ℓ hℓ.ne'

@[simp]
theorem primRoot_pow_eq_one (ℓ : ℕ) : primRoot ℓ ^ ℓ = 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rfl
  · exact (isPrimitiveRoot_primRoot hℓ).pow_eq_one

@[simp]
theorem norm_primRoot (ℓ : ℕ) : ‖primRoot ℓ‖ = 1 := by
  rw [primRoot_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ) =
      ((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Raising `primRoot (d * k)` to the `k`-th power (`0 < k`) yields `primRoot d`. -/
theorem primRoot_mul_pow (d : ℕ) {k : ℕ} (hk : 0 < k) :
    primRoot (d * k) ^ k = primRoot d := by
  rw [primRoot_def, primRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast; field_simp [hkC]

/-- For positive even length `ℓ`, `primRoot ℓ ^ (ℓ / 2) = -1`. -/
theorem primRoot_pow_half_of_even {ℓ : ℕ} (hℓ : 0 < ℓ) (hEven : Even ℓ) :
    primRoot ℓ ^ (ℓ / 2) = -1 := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  rw [(by omega : (m + m) / 2 = m), ← two_mul, primRoot_mul_pow 2 hm, primRoot_def]
  push_cast
  rw [(by ring : 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I), Complex.exp_pi_mul_I]

/-- Discrete Fourier transform of `A : Fin ℓ → ℂ` with respect to `ζ : ℂ`, defined by
`∑ j : Fin ℓ, A j * ζ ^ (j * s)`. -/
noncomputable def dftWith {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) : ℂ :=
  ∑ j : Fin ℓ, A j * ζ ^ (j.val * s)

theorem dftWith_def {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) :
    dftWith ζ A s = ∑ j : Fin ℓ, A j * ζ ^ (j.val * s) := by rfl

/-- Discrete Fourier transform of `A : Fin ℓ → ℂ` with respect to `primRoot ℓ`. -/
noncomputable def dft {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) : ℂ :=
  match ℓ with
  | 0 => 0
  | m + 1 =>
    ZMod.dft (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) (-(s : ZMod (m + 1)))

theorem dft_def {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    dft A s = dftWith (primRoot ℓ) A s := by
  cases ℓ with
  | zero => simp [dft, dftWith]
  | succ m =>
    rw [dftWith_def, primRoot_def]
    exact PaperLib.ZMod.dft_comp_finEquiv_symm_neg_nat A s

@[simp]
theorem dftWith_zero {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) :
    dftWith ζ A 0 = ∑ j : Fin ℓ, A j := by simp [dftWith_def]

@[simp]
theorem dft_zero {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    dft A 0 = ∑ j : Fin ℓ, A j := by simp [dft_def]

private lemma pow_mul_mod_eq {ℓ : ℕ} {ζ : ℂ} (hζ : ζ ^ ℓ = 1) (a b : ℕ) :
    ζ ^ ((a % ℓ) * b) = ζ ^ (a * b) := by
  conv_rhs =>
    rw [← Nat.div_add_mod a ℓ, right_distrib, pow_add, mul_assoc, pow_mul, hζ, one_pow, one_mul]

/-- When `ζ ^ ℓ = 1`, `dftWith ζ A` is periodic modulo `ℓ` in `s`. -/
theorem dftWith_mod {ℓ : ℕ} {ζ : ℂ} (hζ : ζ ^ ℓ = 1) (A : Fin ℓ → ℂ) (s : ℕ) :
    dftWith ζ A (s % ℓ) = dftWith ζ A s := by
  simp only [dftWith_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm j.val (s % ℓ), pow_mul_mod_eq hζ, mul_comm s j.val]

theorem dft_mod {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    dft A (s % ℓ) = dft A s := by
  cases ℓ with
  | zero => simp [dft]
  | succ m =>
    change ZMod.dft (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (-((s % (m + 1) : ℕ) : ZMod (m + 1))) =
      ZMod.dft (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) (-(s : ZMod (m + 1)))
    rw [ZMod.natCast_mod]

theorem dftWith_smul {ℓ : ℕ} (ζ u : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) :
    dftWith ζ (u • A) s = u * dftWith ζ A s := by
  simp only [dftWith_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem dft_smul {ℓ : ℕ} (u : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) :
    dft (u • A) s = u * dft A s := by
  rw [dft_def, dft_def, dftWith_smul]

/-- At frequency `ℓ / 2` for positive even `ℓ`, `dft A (ℓ / 2)` is the alternating sum of `A`. -/
theorem dft_half_of_even {ℓ : ℕ} (hℓ : 0 < ℓ) (hEven : Even ℓ) (A : Fin ℓ → ℂ) :
    dft A (ℓ / 2) = ∑ j : Fin ℓ, A j * (-1) ^ j.val := by
  rw [dft_def, dftWith_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm j.val, pow_mul, primRoot_pow_half_of_even hℓ hEven]

/-- Bridge from `LegendrePair.dft` on `Fin ℓ → ℂ` to `ZMod.dft` on `ZMod ℓ → ℂ` at frequency
`-(s : ZMod ℓ)`. -/
theorem dft_eq_zmodDft {ℓ : ℕ} [NeZero ℓ] (A : Fin ℓ → ℂ) (s : ℕ) :
    dft A s = ZMod.dft (fun x : ZMod ℓ ↦ A ⟨x.val, x.val_lt⟩) (-(s : ZMod ℓ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ℓ)
  rfl

/-- Power spectral density of `A : Fin ℓ → ℂ` with respect to `ζ : ℂ` at frequency `s : ℕ`,
defined as `‖dftWith ζ A s‖ ^ 2`. -/
noncomputable def psdWith {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) : ℝ :=
  ‖dftWith ζ A s‖ ^ 2

theorem psdWith_def {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) :
    psdWith ζ A s = ‖dftWith ζ A s‖ ^ 2 := by rfl

/-- Power spectral density of `A : Fin ℓ → ℂ` at frequency `s : ℕ`, defined as `‖dft A s‖ ^ 2`. -/
noncomputable def psd {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) : ℝ :=
  match ℓ with
  | 0 => 0
  | m + 1 =>
    PaperLib.ZMod.psd (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
      (-(s : ZMod (m + 1)))

theorem psd_def {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    psd A s = psdWith (primRoot ℓ) A s := by
  cases ℓ with
  | zero => simp [psd, psdWith, dftWith]
  | succ m =>
    rw [psdWith_def, ← dft_def]
    exact PaperLib.ZMod.psd_apply _ _

theorem psd_eq_norm_dft_sq {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    psd A s = ‖dft A s‖ ^ 2 := by
  cases ℓ with
  | zero => simp [psd, dft]
  | succ m => exact PaperLib.ZMod.psd_apply _ _

theorem psdWith_nonneg {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) (s : ℕ) : 0 ≤ psdWith ζ A s := sq_nonneg _

theorem psd_nonneg {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) : 0 ≤ psd A s := by
  cases ℓ with
  | zero => simp [psd]
  | succ m => exact PaperLib.ZMod.psd_nonneg _ _

@[simp]
theorem psdWith_zero {ℓ : ℕ} (ζ : ℂ) (A : Fin ℓ → ℂ) :
    psdWith ζ A 0 = ‖∑ j : Fin ℓ, A j‖ ^ 2 := by simp [psdWith_def]

@[simp]
theorem psd_zero {ℓ : ℕ} (A : Fin ℓ → ℂ) :
    psd A 0 = ‖∑ j : Fin ℓ, A j‖ ^ 2 := by simp [psd_def]

theorem psdWith_mod {ℓ : ℕ} {ζ : ℂ} (hζ : ζ ^ ℓ = 1) (A : Fin ℓ → ℂ) (s : ℕ) :
    psdWith ζ A (s % ℓ) = psdWith ζ A s := by
  rw [psdWith_def, dftWith_mod hζ, ← psdWith_def]

theorem psd_mod {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) : psd A (s % ℓ) = psd A s := by
  rw [psd_def, psd_def, psdWith_mod (primRoot_pow_eq_one ℓ)]

theorem psdWith_smul_of_norm_eq_one {ℓ : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (ζ : ℂ) (A : Fin ℓ → ℂ)
    (s : ℕ) : psdWith ζ (u • A) s = psdWith ζ A s := by
  rw [psdWith_def, dftWith_smul, norm_mul, hu, one_mul, ← psdWith_def]

theorem psd_smul_of_norm_eq_one {ℓ : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (A : Fin ℓ → ℂ) (s : ℕ) :
    psd (u • A) s = psd A s := by
  cases ℓ with
  | zero => simp [psd]
  | succ m =>
    change PaperLib.ZMod.psd
        (u • fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x)) (-(s : ZMod (m + 1))) =
      PaperLib.ZMod.psd (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (-(s : ZMod (m + 1)))
    exact PaperLib.ZMod.psd_smul_of_norm_eq_one hu _ _

/-- At complementary frequency `ℓ - s` (`s ≤ ℓ`), `psd A (ℓ - s)` equals `psd (star A) s`. -/
theorem psd_sub_eq_psd_conj {ℓ : ℕ} (A : Fin ℓ → ℂ) {s : ℕ} (hs : s ≤ ℓ) :
    psd A (ℓ - s) = psd (star A) s := by
  cases ℓ with
  | zero => simp [psd]
  | succ m =>
    change PaperLib.ZMod.psd (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (-((m + 1 - s : ℕ) : ZMod (m + 1))) =
      PaperLib.ZMod.psd (star fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
        (-(s : ZMod (m + 1)))
    have hcast : -((m + 1 - s : ℕ) : ZMod (m + 1)) = -(-(s : ZMod (m + 1))) := by
      rw [Nat.cast_sub hs, ZMod.natCast_self, zero_sub, neg_neg]
    rw [hcast, PaperLib.ZMod.psd_neg_eq_psd_star]

/-- Wiener–Khinchin identity in `star ζ` form: for `ζ ^ ℓ = 1` and `‖ζ‖ = 1`,
`psdWith ζ A s = ∑ j : Fin ℓ, paf A j * (star ζ) ^ (j * s)`. -/
theorem psdWith_eq_sum_paf_inv {ℓ : ℕ} {ζ : ℂ} (hζ1 : ζ ^ ℓ = 1) (hζnorm : ‖ζ‖ = 1)
    (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psdWith ζ A s : ℝ) : ℂ) = ∑ j : Fin ℓ, paf A j.val * (star ζ) ^ (j.val * s) := by
  have hmul : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζnorm, one_pow,
      Complex.ofReal_one]
  have hstar1 : (star ζ) ^ ℓ = 1 := by rw [← star_pow, hζ1, star_one]
  rw [psdWith_def, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, dftWith_def,
    star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hreindex : ∀ k : Fin ℓ,
      (∑ m : Fin ℓ, A k * ζ ^ (k.val * s) * star (A m * ζ ^ (m.val * s))) =
      ∑ j : Fin ℓ, A k * star (A ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩) *
        (star ζ) ^ (j.val * s) := fun k ↦ by
    have : NeZero ℓ := ⟨k.pos.ne'⟩
    symm
    refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j ↦ ?_
    dsimp only [Equiv.coe_addLeft]
    have hidx : k + j = ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩ := rfl
    rw [hidx, star_mul', star_pow]
    have hexp : (star ζ) ^ ((⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩ : Fin ℓ).val * s) =
        (star ζ) ^ (k.val * s) * (star ζ) ^ (j.val * s) := by
      dsimp only
      rw [pow_mul_mod_eq hstar1 (k.val + j.val) s, right_distrib, pow_add]
    rw [hexp]
    symm
    calc A k * ζ ^ (k.val * s) *
          (star (A ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩) *
            ((star ζ) ^ (k.val * s) * (star ζ) ^ (j.val * s)))
        = A k * star (A ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩) *
            ((ζ * star ζ) ^ (k.val * s) * (star ζ) ^ (j.val * s)) := by rw [mul_pow]; ring
      _ = A k * star (A ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ k.pos⟩) *
            (star ζ) ^ (j.val * s) := by rw [hmul, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hreindex k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← paf_def]

/-- Wiener–Khinchin identity in `star (paf A j)` form: for `ζ ^ ℓ = 1` and `‖ζ‖ = 1`,
`psdWith ζ A s = ∑ j : Fin ℓ, star (paf A j) * ζ ^ (j * s)`. -/
theorem psdWith_eq_sum_star_paf {ℓ : ℕ} {ζ : ℂ} (hζ1 : ζ ^ ℓ = 1) (hζnorm : ‖ζ‖ = 1)
    (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psdWith ζ A s : ℝ) : ℂ) = ∑ j : Fin ℓ, star (paf A j.val) * ζ ^ (j.val * s) := by
  calc ((psdWith ζ A s : ℝ) : ℂ)
      = star ((psdWith ζ A s : ℝ) : ℂ) := by simp
    _ = star (∑ j : Fin ℓ, paf A j.val * (star ζ) ^ (j.val * s)) := by
          rw [psdWith_eq_sum_paf_inv hζ1 hζnorm]
    _ = ∑ j : Fin ℓ, star (paf A j.val) * ζ ^ (j.val * s) := by simp [star_sum]

/-- Wiener–Khinchin identity for `psd A s` in `star (paf A j)` form. -/
theorem psd_eq_sum_star_paf {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psd A s : ℝ) : ℂ) = ∑ j : Fin ℓ, star (paf A j.val) * primRoot ℓ ^ (j.val * s) := by
  rw [psd_def]
  exact psdWith_eq_sum_star_paf (primRoot_pow_eq_one ℓ) (norm_primRoot ℓ) A s

/-- Wiener–Khinchin identity for `psd A s` in `star (primRoot ℓ)` form. -/
theorem psd_eq_sum_paf_inv {ℓ : ℕ} (A : Fin ℓ → ℂ) (s : ℕ) :
    ((psd A s : ℝ) : ℂ) = ∑ j : Fin ℓ, paf A j.val * (star (primRoot ℓ)) ^ (j.val * s) := by
  rw [psd_def]
  exact psdWith_eq_sum_paf_inv (primRoot_pow_eq_one ℓ) (norm_primRoot ℓ) A s

/-! ### Legendre pairs, binary Legendre pairs, and the odd-length theorem -/

/-- Two sequences `A, B : Fin ℓ → ℂ` form a Legendre pair of length `ℓ` if
`paf A s + paf B s = -2` for all lags `1 ≤ s ≤ ℓ / 2`. -/
def IsLegendrePair {ℓ : ℕ} (A B : Fin ℓ → ℂ) : Prop :=
  match ℓ with
  | 0 => True
  | m + 1 =>
    PaperLib.ZMod.IsComplementaryStarPAF
      (fun x : ZMod (m + 1) ↦ A ((ZMod.finEquiv (m + 1)).symm x))
      (fun x : ZMod (m + 1) ↦ B ((ZMod.finEquiv (m + 1)).symm x)) (-2)

@[grind =]
theorem isLegendrePair_iff {ℓ : ℕ} {A B : Fin ℓ → ℂ} :
    IsLegendrePair A B ↔ ∀ s : ℕ, 1 ≤ s → s ≤ ℓ / 2 → paf A s + paf B s = -2 := by
  cases ℓ with
  | zero =>
    constructor
    · intro _ s hs1 hs2
      omega
    · intro _
      trivial
  | succ m =>
    let A' : ZMod (m + 1) → ℂ := fun x ↦ A ((ZMod.finEquiv (m + 1)).symm x)
    let B' : ZMod (m + 1) → ℂ := fun x ↦ B ((ZMod.finEquiv (m + 1)).symm x)
    change PaperLib.ZMod.IsComplementaryStarPAF A' B' (-2) ↔
      ∀ s : ℕ, 1 ≤ s → s ≤ (m + 1) / 2 → paf A s + paf B s = -2
    constructor
    · intro h s hs1 hs2
      have hne : (s : ZMod (m + 1)) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff s (m + 1)).mp h0
        exact absurd (Nat.le_of_dvd hs1 hdvd) (by omega)
      exact h (s : ZMod (m + 1)) hne
    · intro h t ht
      have hpos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        apply ht
        rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero]
      have hpafA : PaperLib.ZMod.starPaf A' t = paf A t.val := by
        change PaperLib.ZMod.starPaf A' t = PaperLib.ZMod.starPaf A' (t.val : ZMod (m + 1))
        rw [ZMod.natCast_zmod_val]
      have hpafB : PaperLib.ZMod.starPaf B' t = paf B t.val := by
        change PaperLib.ZMod.starPaf B' t = PaperLib.ZMod.starPaf B' (t.val : ZMod (m + 1))
        rw [ZMod.natCast_zmod_val]
      rw [hpafA, hpafB]
      by_cases hle : t.val ≤ (m + 1) / 2
      · exact h t.val hpos hle
      · have hlt : t.val < m + 1 := t.val_lt
        have hsub : m + 1 - (m + 1 - t.val) = t.val := by omega
        calc paf A t.val + paf B t.val
            = paf A (m + 1 - (m + 1 - t.val)) + paf B (m + 1 - (m + 1 - t.val)) := by rw [hsub]
          _ = star (paf A (m + 1 - t.val) + paf B (m + 1 - t.val)) := by
              rw [paf_sub A (by omega), paf_sub B (by omega), star_add]
          _ = -2 := by rw [h (m + 1 - t.val) (by omega) (by omega)]; simp

theorem isLegendrePair_def {ℓ : ℕ} (A B : Fin ℓ → ℂ) :
    IsLegendrePair A B = ∀ s : ℕ, 1 ≤ s → s ≤ ℓ / 2 → paf A s + paf B s = -2 :=
  propext isLegendrePair_iff

theorem IsLegendrePair.symm {ℓ : ℕ} {A B : Fin ℓ → ℂ} (h : IsLegendrePair A B) :
    IsLegendrePair B A := by
  cases ℓ with
  | zero => trivial
  | succ m => exact PaperLib.ZMod.IsComplementaryStarPAF.symm h

/-- A Legendre pair satisfies `paf A s + paf B s = -2` across the full range `1 ≤ s < ℓ`. -/
theorem IsLegendrePair.paf_add_eq_neg_two_of_lt {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsLegendrePair A B) {s : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    paf A s + paf B s = -2 := by
  have hℓ0 : ℓ ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ0
  have hne : (s : ZMod (m + 1)) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff s (m + 1)).mp h0
    exact absurd (Nat.le_of_dvd hs1 hdvd) (by omega)
  exact h (s : ZMod (m + 1)) hne

/-- Equivalence between the half-range (`1 ≤ s ≤ ℓ / 2`) and full-range (`1 ≤ s < ℓ`)
definitions of `LegendrePair.IsLegendrePair`. -/
theorem isLegendrePair_iff_forall_lt {ℓ : ℕ} {A B : Fin ℓ → ℂ} :
    IsLegendrePair A B ↔ ∀ s : ℕ, 1 ≤ s → s < ℓ → paf A s + paf B s = -2 :=
  ⟨fun h _ hs1 hsℓ ↦ h.paf_add_eq_neg_two_of_lt hs1 hsℓ,
   fun h ↦ isLegendrePair_iff.mpr fun s hs1 _ ↦ h s hs1 (by omega)⟩

theorem IsLegendrePair.smul_left {ℓ : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {A B : Fin ℓ → ℂ}
    (h : IsLegendrePair A B) : IsLegendrePair (u • A) B := by
  cases ℓ with
  | zero => trivial
  | succ m => exact PaperLib.ZMod.IsComplementaryStarPAF.smul_left hu h

theorem IsLegendrePair.smul_right {ℓ : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {A B : Fin ℓ → ℂ}
    (h : IsLegendrePair A B) : IsLegendrePair A (u • B) := by
  cases ℓ with
  | zero => trivial
  | succ m => exact PaperLib.ZMod.IsComplementaryStarPAF.smul_right hu h

private lemma one_le_val_of_mem_erase_zero {ℓ : ℕ} {hℓ : 0 < ℓ} {j : Fin ℓ}
    (hj : j ∈ Finset.univ.erase (⟨0, hℓ⟩ : Fin ℓ)) : 1 ≤ j.val :=
  Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)

private lemma sum_fin_pow_of_pow_eq_one {ℓ : ℕ} {r : ℂ} (hr : r ^ ℓ = 1) :
    ∑ s : Fin ℓ, r ^ s.val = if r = 1 then (ℓ : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [Fin.sum_univ_eq_sum_range, geom_sum_eq h, hr, sub_self, zero_div]

private lemma sum_erase_zero_pow_eq_neg_one {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℂ} (hr : r ^ ℓ = 1)
    (hr1 : r ≠ 1) : ∑ j ∈ Finset.univ.erase (⟨0, hℓ⟩ : Fin ℓ), r ^ j.val = -1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin ℓ ↦ r ^ j.val)
    (Finset.mem_univ (⟨0, hℓ⟩ : Fin ℓ))
  have h0 : r ^ (⟨0, hℓ⟩ : Fin ℓ).val = 1 := rfl
  rw [h0, sum_fin_pow_of_pow_eq_one hr, ite_eq_right_iff.mpr fun h ↦ absurd h hr1] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

private lemma psdWith_add_eq_of_norm_eq_one {ℓ : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ℓ)
    {A B : Fin ℓ → ℂ} (hA : ∀ j, ‖A j‖ = 1) (hB : ∀ j, ‖B j‖ = 1)
    (hLP : IsLegendrePair A B) {s : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    psdWith ζ A s + psdWith ζ B s = 2 * (ℓ : ℝ) + 2 := by
  have hℓ : 0 < ℓ := by omega
  have hζ1 : ζ ^ ℓ = 1 := hζ.pow_eq_one
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ1 hℓ.ne'
  apply Complex.ofReal_injective
  push_cast
  rw [psdWith_eq_sum_star_paf hζ1 hζnorm A s, psdWith_eq_sum_star_paf hζ1 hζnorm B s,
    ← Finset.sum_add_distrib]
  let z0 : Fin ℓ := ⟨0, hℓ⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have hz0 : star (paf A z0.val) * ζ ^ (z0.val * s) + star (paf B z0.val) * ζ ^ (z0.val * s) =
      2 * (ℓ : ℂ) := by
    simp [z0, paf_zero_of_norm_eq_one hA, paf_zero_of_norm_eq_one hB, two_mul]
  have herase : ∀ j ∈ Finset.univ.erase z0,
      star (paf A j.val) * ζ ^ (j.val * s) + star (paf B j.val) * ζ ^ (j.val * s) =
      (-2 : ℂ) * (ζ ^ s) ^ j.val := fun j hj ↦ by
    rw [← add_mul, ← star_add,
      hLP.paf_add_eq_neg_two_of_lt (one_le_val_of_mem_erase_zero hj) j.isLt]
    simp [mul_comm j.val s, pow_mul]
  have hzs_ne : ζ ^ s ≠ 1 := fun h1 ↦
    not_le.mpr hsℓ (Nat.le_of_dvd hs1 (hζ.dvd_of_pow_eq_one s h1))
  have hzs_pow : (ζ ^ s) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ1, one_pow]
  rw [hz0, Finset.sum_congr rfl herase, ← Finset.mul_sum,
    sum_erase_zero_pow_eq_neg_one hℓ hzs_pow hzs_ne]
  ring

/-- The binary alphabet `{-1, 1} ⊆ ℂ`, constructed without `DecidableEq ℂ`. -/
noncomputable def binaryAlphabet : Finset ℂ :=
  ({-1, 1} : Finset ℤ).map ⟨Int.cast, Int.cast_injective⟩

theorem binaryAlphabet_def :
    binaryAlphabet = ({-1, 1} : Finset ℤ).map ⟨Int.cast, Int.cast_injective⟩ := by rfl

@[simp, grind =]
theorem mem_binaryAlphabet_iff {z : ℂ} : z ∈ binaryAlphabet ↔ z = -1 ∨ z = 1 := by
  simp only [binaryAlphabet_def, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨a, rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl) <;> [exact ⟨-1, Or.inl rfl, by simp⟩; exact ⟨1, Or.inr rfl, by simp⟩]⟩

@[simp]
theorem card_binaryAlphabet : binaryAlphabet.card = 2 := by
  rw [binaryAlphabet_def, Finset.card_map]; decide

theorem norm_eq_one_of_mem_binaryAlphabet {z : ℂ} (hz : z ∈ binaryAlphabet) : ‖z‖ = 1 := by
  rcases mem_binaryAlphabet_iff.mp hz with rfl | rfl <;> simp

/-- Two sequences `A, B : Fin ℓ → ℂ` form a binary Legendre pair of length `ℓ` if all entries
take values in `{-1, 1}` and `(A, B)` is a Legendre pair. -/
def IsBinaryLegendrePair {ℓ : ℕ} (A B : Fin ℓ → ℂ) : Prop :=
  (∀ j, A j ∈ binaryAlphabet) ∧ (∀ j, B j ∈ binaryAlphabet) ∧ IsLegendrePair A B

theorem isBinaryLegendrePair_def {ℓ : ℕ} (A B : Fin ℓ → ℂ) :
    IsBinaryLegendrePair A B =
      ((∀ j, A j ∈ binaryAlphabet) ∧ (∀ j, B j ∈ binaryAlphabet) ∧ IsLegendrePair A B) := by rfl

@[grind =]
theorem isBinaryLegendrePair_iff {ℓ : ℕ} {A B : Fin ℓ → ℂ} :
    IsBinaryLegendrePair A B ↔
      (∀ j, A j ∈ binaryAlphabet) ∧ (∀ j, B j ∈ binaryAlphabet) ∧ IsLegendrePair A B := Iff.rfl

theorem IsBinaryLegendrePair.symm {ℓ : ℕ} {A B : Fin ℓ → ℂ} (h : IsBinaryLegendrePair A B) :
    IsBinaryLegendrePair B A := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Every binary Legendre pair of positive length `ℓ` necessarily has odd length. -/
theorem IsBinaryLegendrePair.odd_length {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (h : IsBinaryLegendrePair A B) : Odd ℓ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  let A' : ZMod (m + 1) → ℤ := fun x ↦ if A ((ZMod.finEquiv (m + 1)).symm x) = 1 then 1 else -1
  let B' : ZMod (m + 1) → ℤ := fun x ↦ if B ((ZMod.finEquiv (m + 1)).symm x) = 1 then 1 else -1
  have hA'_pm : ∀ x, A' x = 1 ∨ A' x = -1 := fun x ↦ by
    by_cases hx : A ((ZMod.finEquiv (m + 1)).symm x) = 1 <;> simp [A', hx]
  have hB'_pm : ∀ x, B' x = 1 ∨ B' x = -1 := fun x ↦ by
    by_cases hx : B ((ZMod.finEquiv (m + 1)).symm x) = 1 <;> simp [B', hx]
  have hA'_cast : (fun x ↦ (A' x : ℂ)) = fun x ↦ A ((ZMod.finEquiv (m + 1)).symm x) := by
    ext x
    rcases mem_binaryAlphabet_iff.mp (h.1 ((ZMod.finEquiv (m + 1)).symm x)) with hx | hx <;>
      norm_num [A', hx]
  have hB'_cast : (fun x ↦ (B' x : ℂ)) = fun x ↦ B ((ZMod.finEquiv (m + 1)).symm x) := by
    ext x
    rcases mem_binaryAlphabet_iff.mp (h.2.1 ((ZMod.finEquiv (m + 1)).symm x)) with hx | hx <;>
      norm_num [B', hx]
  have hZ : PaperLib.ZMod.IsLegendrePair A' B' := by
    refine ⟨hA'_pm, hB'_pm, fun s hs ↦ ?_⟩
    have hC := h.2.2 s hs
    rw [← hA'_cast, ← hB'_cast] at hC
    have hpafC (X : ZMod (m + 1) → ℤ) :
        PaperLib.ZMod.starPaf (fun x ↦ (X x : ℂ)) s = ((PaperLib.ZMod.paf X s : ℤ) : ℂ) := by
      simp only [PaperLib.ZMod.starPaf_apply, PaperLib.ZMod.paf_apply, star_intCast, Int.cast_sum,
        Int.cast_mul]
    rw [hpafC A', hpafC B'] at hC
    exact Int.cast_injective (α := ℂ) (by simpa using hC)
  exact hZ.odd_length

/-! ### Quaternary Legendre pairs, PSD-test characterization, and balance normalization -/

/-- The quaternary alphabet `{1, -1, I, -I} ⊆ ℂ`, constructed via `Fin 4 ↪ ℂ` without
`DecidableEq ℂ`. -/
noncomputable def quaternaryAlphabet : Finset ℂ :=
  (Finset.univ : Finset (Fin 4)).map
    ⟨![1, -1, Complex.I, -Complex.I], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Complex.ext_iff] at hij⟩

theorem quaternaryAlphabet_def :
    quaternaryAlphabet.card = 4 ∧
      ∀ z : ℂ, z ∈ quaternaryAlphabet ↔ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  refine ⟨by simp [quaternaryAlphabet], fun z ↦ ?_⟩
  simp only [quaternaryAlphabet, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

@[simp, grind =]
theorem mem_quaternaryAlphabet_iff {z : ℂ} :
    z ∈ quaternaryAlphabet ↔ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I :=
  quaternaryAlphabet_def.2 z

@[simp]
theorem card_quaternaryAlphabet : quaternaryAlphabet.card = 4 := quaternaryAlphabet_def.1

theorem norm_eq_one_of_mem_quaternaryAlphabet {z : ℂ} (hz : z ∈ quaternaryAlphabet) :
    ‖z‖ = 1 := by rcases mem_quaternaryAlphabet_iff.mp hz with rfl | rfl | rfl | rfl <;> simp

theorem star_mem_quaternaryAlphabet {z : ℂ} (hz : z ∈ quaternaryAlphabet) :
    star z ∈ quaternaryAlphabet := by
  rcases mem_quaternaryAlphabet_iff.mp hz with rfl | rfl | rfl | rfl <;> simp

theorem mul_mem_quaternaryAlphabet {z w : ℂ} (hz : z ∈ quaternaryAlphabet)
    (hw : w ∈ quaternaryAlphabet) : z * w ∈ quaternaryAlphabet := by
  rcases mem_quaternaryAlphabet_iff.mp hz with rfl | rfl | rfl | rfl <;>
    rcases mem_quaternaryAlphabet_iff.mp hw with rfl | rfl | rfl | rfl <;> simp

theorem binaryAlphabet_subset_quaternaryAlphabet :
    binaryAlphabet ⊆ quaternaryAlphabet := fun z hz ↦ by
  rcases mem_binaryAlphabet_iff.mp hz with rfl | rfl <;> simp

/-- Two sequences `A, B : Fin ℓ → ℂ` form a quaternary Legendre pair of length `ℓ` if all entries
lie in `{1, -1, I, -I}` and `(A, B)` is a Legendre pair. -/
def IsQuaternaryLegendrePair {ℓ : ℕ} (A B : Fin ℓ → ℂ) : Prop :=
  (∀ j, A j ∈ quaternaryAlphabet) ∧ (∀ j, B j ∈ quaternaryAlphabet) ∧ IsLegendrePair A B

theorem isQuaternaryLegendrePair_def {ℓ : ℕ} (A B : Fin ℓ → ℂ) :
    IsQuaternaryLegendrePair A B =
      ((∀ j, A j ∈ quaternaryAlphabet) ∧ (∀ j, B j ∈ quaternaryAlphabet) ∧
        IsLegendrePair A B) := by rfl

@[grind =]
theorem isQuaternaryLegendrePair_iff {ℓ : ℕ} {A B : Fin ℓ → ℂ} :
    IsQuaternaryLegendrePair A B ↔
      (∀ j, A j ∈ quaternaryAlphabet) ∧ (∀ j, B j ∈ quaternaryAlphabet) ∧
        IsLegendrePair A B := Iff.rfl

theorem IsBinaryLegendrePair.isQuaternaryLegendrePair {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsBinaryLegendrePair A B) : IsQuaternaryLegendrePair A B :=
  ⟨fun j ↦ binaryAlphabet_subset_quaternaryAlphabet (h.1 j),
    fun j ↦ binaryAlphabet_subset_quaternaryAlphabet (h.2.1 j), h.2.2⟩

theorem IsQuaternaryLegendrePair.symm {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsQuaternaryLegendrePair A B) : IsQuaternaryLegendrePair B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem IsQuaternaryLegendrePair.smul_left {ℓ : ℕ} {u : ℂ} (hu : u ∈ quaternaryAlphabet)
    {A B : Fin ℓ → ℂ} (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (u • A) B :=
  ⟨fun j ↦ mul_mem_quaternaryAlphabet hu (h.1 j), h.2.1,
    h.2.2.smul_left (norm_eq_one_of_mem_quaternaryAlphabet hu)⟩

theorem IsQuaternaryLegendrePair.smul_right {ℓ : ℕ} {u : ℂ} (hu : u ∈ quaternaryAlphabet)
    {A B : Fin ℓ → ℂ} (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair A (u • B) :=
  ⟨h.1, fun j ↦ mul_mem_quaternaryAlphabet hu (h.2.1 j),
    h.2.2.smul_right (norm_eq_one_of_mem_quaternaryAlphabet hu)⟩

/-- Constant PSD-sum theorem for an arbitrary primitive `ℓ`-th root of unity `ζ`:
`psdWith ζ A s + psdWith ζ B s = 2 * ℓ + 2` for every `1 ≤ s < ℓ`. -/
theorem IsQuaternaryLegendrePair.psdWith_add_eq {ℓ : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ℓ)
    {A B : Fin ℓ → ℂ} (h : IsQuaternaryLegendrePair A B) {s : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    psdWith ζ A s + psdWith ζ B s = 2 * (ℓ : ℝ) + 2 :=
  psdWith_add_eq_of_norm_eq_one hζ
    (fun j ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.1 j))
    (fun j ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.2.1 j)) h.2.2 hs1 hsℓ

/-- Constant PSD-sum theorem: `psd A s + psd B s = 2 * ℓ + 2` for every `1 ≤ s < ℓ`. -/
theorem IsQuaternaryLegendrePair.psd_add_eq {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsQuaternaryLegendrePair A B) {s : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    psd A s + psd B s = 2 * (ℓ : ℝ) + 2 := by
  have hℓ0 : ℓ ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ0
  have hne : -(s : ZMod (m + 1)) ≠ 0 := neg_ne_zero.mpr fun h0 ↦
    absurd (Nat.le_of_dvd hs1 ((ZMod.natCast_eq_zero_iff s (m + 1)).mp h0)) (by omega)
  exact PaperLib.ZMod.IsComplementaryStarPAF.psd_add_psd_of_norm_eq_one
    (fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.1 _))
    (fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.2.1 _)) h.2.2 hne

/-- PSD-test upper bound: `psd A s ≤ 2 * ℓ + 2` and `psd B s ≤ 2 * ℓ + 2` for `1 ≤ s < ℓ`. -/
theorem IsQuaternaryLegendrePair.psd_le {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsQuaternaryLegendrePair A B) {s : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    psd A s ≤ 2 * (ℓ : ℝ) + 2 ∧ psd B s ≤ 2 * (ℓ : ℝ) + 2 := by
  have hsum := h.psd_add_eq hs1 hsℓ
  exact ⟨by linarith [psd_nonneg B s], by linarith [psd_nonneg A s]⟩

/-- Zero-frequency PSD identity: `psd A 0 + psd B 0 = 2` for positive length `ℓ`. -/
theorem IsQuaternaryLegendrePair.psd_zero_add_eq_two {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (h : IsQuaternaryLegendrePair A B) :
    psd A 0 + psd B 0 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  simp only [psd, Nat.cast_zero, neg_zero]
  exact PaperLib.ZMod.IsComplementaryStarPAF.psd_zero_add_psd_zero_of_norm_eq_one
    (fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.1 _))
    (fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (h.2.1 _)) h.2.2

/-- Spectral characterization of quaternary Legendre pairs via `psd A s + psd B s = 2 * ℓ + 2`
for all `1 ≤ s < ℓ`. -/
theorem isQuaternaryLegendrePair_iff_psd_add_eq {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) (hB : ∀ j, B j ∈ quaternaryAlphabet) :
    IsQuaternaryLegendrePair A B ↔
      ∀ s : ℕ, 1 ≤ s → s < ℓ → psd A s + psd B s = 2 * (ℓ : ℝ) + 2 := by
  cases ℓ with
  | zero =>
    constructor
    · intro _ s hs1 hsℓ
      omega
    · intro _
      exact ⟨hA, hB, trivial⟩
  | succ m =>
    have hnormA : ∀ x : ZMod (m + 1), ‖A ((ZMod.finEquiv (m + 1)).symm x)‖ = 1 :=
      fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (hA _)
    have hnormB : ∀ x : ZMod (m + 1), ‖B ((ZMod.finEquiv (m + 1)).symm x)‖ = 1 :=
      fun x ↦ norm_eq_one_of_mem_quaternaryAlphabet (hB _)
    refine ⟨fun h _ hs1 hsℓ ↦ h.psd_add_eq hs1 hsℓ, fun hpsd ↦ ⟨hA, hB, ?_⟩⟩
    refine (PaperLib.ZMod.isComplementaryStarPAF_neg_two_iff_psd hnormA hnormB).mpr fun k hk ↦ ?_
    have hk_neg : (-k).val ≠ 0 := fun h0 ↦
      hk (neg_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (-k), h0, Nat.cast_zero]))
    have hs1 : 1 ≤ (-k).val := Nat.one_le_iff_ne_zero.mpr hk_neg
    have hval := hpsd (-k).val hs1 (-k).val_lt
    simpa [psd, ZMod.natCast_zmod_val] using hval

/-- Every quaternary sequence sum decomposes as `(u : ℂ) + (v : ℂ) * I` for integers `u, v : ℤ`
satisfying `u + v ≡ ℓ (mod 2)`. -/
theorem exists_int_sum_of_mem_quaternaryAlphabet {ℓ : ℕ} {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    ∃ u v : ℤ, ∑ j, A j = (u : ℂ) + (v : ℂ) * Complex.I ∧ Int.ModEq 2 (u + v) ℓ := by
  classical
  let fu : Fin ℓ → ℤ := fun j ↦ if A j = 1 then 1 else if A j = -1 then -1 else 0
  let fv : Fin ℓ → ℤ := fun j ↦ if A j = Complex.I then 1 else if A j = -Complex.I then -1 else 0
  have h1ne : (1 : ℂ) ≠ -1 ∧ (1 : ℂ) ≠ Complex.I ∧ (1 : ℂ) ≠ -Complex.I ∧
      (-1 : ℂ) ≠ Complex.I ∧ (-1 : ℂ) ≠ -Complex.I ∧ (Complex.I : ℂ) ≠ -Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> norm_num [Complex.ext_iff] at h
  have hspec : ∀ j : Fin ℓ, A j = (fu j : ℂ) + (fv j : ℂ) * Complex.I ∧
      (fu j + fv j) % 2 = 1 := fun j ↦ by
    rcases mem_quaternaryAlphabet_iff.mp (hA j) with hj | hj | hj | hj
    · simp [fu, fv, hj, h1ne.2.1, h1ne.2.2.1]
    · simp [fu, fv, hj, h1ne.1.symm, h1ne.2.2.2.1, h1ne.2.2.2.2.1]
    · simp [fu, fv, hj, h1ne.2.1.symm, h1ne.2.2.2.1.symm]
    · simp [fu, fv, hj, h1ne.2.2.1.symm, h1ne.2.2.2.2.1.symm, h1ne.2.2.2.2.2.symm]
  refine ⟨∑ j, fu j, ∑ j, fv j, ?_, ?_⟩
  · push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (hspec j).1
  · rw [← Finset.sum_add_distrib, Int.ModEq, Finset.sum_int_mod,
      Finset.sum_congr rfl fun j _ ↦ (hspec j).2]
    simp

private lemma isQuaternarySeq_of_mem_quaternaryAlphabet {ℓ : ℕ} {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) : Combinatorics.IsQuaternarySeq A := fun j ↦ by
  rcases mem_quaternaryAlphabet_iff.mp (hA j) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

private lemma isQuaternaryLegendrePair_to_combinatorics {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (h : IsQuaternaryLegendrePair A B) : Combinatorics.IsLegendrePair A B := by
  refine ⟨isQuaternarySeq_of_mem_quaternaryAlphabet h.1,
    isQuaternarySeq_of_mem_quaternaryAlphabet h.2.1, fun u hu ↦ ?_⟩
  have h1 : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr hu
  have hpaf : ∀ C : Fin ℓ → ℂ, Combinatorics.periodicAutocorr C u = paf C u.val := fun C ↦ by
    rw [Combinatorics.periodicAutocorr_eq_sum, paf_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  rw [hpaf A, hpaf B]
  exact h.2.2.paf_add_eq_neg_two_of_lt h1 u.isLt

/-- Balance normalization theorem (Kotsireas–Winterhof): up to swapping `A` and `B` and scaling
the second sequence by `u ∈ {1, -1, I, -I}`, every positive even-length quaternary Legendre pair
normalizes to `∑ j, A' j = 0` and `∑ j, B' j = 1 + I`. -/
theorem IsQuaternaryLegendrePair.exists_balanced {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (h : IsQuaternaryLegendrePair A B) :
    ∃ (A' B' : Fin ℓ → ℂ) (u : ℂ), u ∈ quaternaryAlphabet ∧
      ((A' = A ∧ B' = u • B) ∨ (A' = B ∧ B' = u • A)) ∧
      IsQuaternaryLegendrePair A' B' ∧
      ∑ j, A' j = 0 ∧ ∑ j, B' j = 1 + Complex.I := by
  obtain ⟨u, hu, hcases⟩ := Combinatorics.exists_phase_sum_eq_of_isLegendrePair_even hℓ hEven
    (isQuaternaryLegendrePair_to_combinatorics h)
  have huq : u ∈ quaternaryAlphabet := by
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  rcases hcases with ⟨hA', hB0⟩ | ⟨hB', hA0⟩
  · exact ⟨B, u • A, u, huq, Or.inr ⟨rfl, rfl⟩, h.symm.smul_right huq, hB0, hA'⟩
  · exact ⟨A, u • B, u, huq, Or.inl ⟨rfl, rfl⟩, h.smul_right huq, hA0, hB'⟩

/-- For a positive even-length quaternary Legendre pair `(A, B)`, one sequence has sum `0` and
the other has sum of squared norm `2`. -/
theorem IsQuaternaryLegendrePair.sum_zero_or_norm_sq_two {ℓ : ℕ} {A B : Fin ℓ → ℂ}
    (hℓ : 0 < ℓ) (hEven : Even ℓ) (h : IsQuaternaryLegendrePair A B) :
    (∑ j, A j = 0 ∧ ‖∑ j, B j‖ ^ 2 = 2) ∨ (‖∑ j, A j‖ ^ 2 = 2 ∧ ∑ j, B j = 0) := by
  obtain ⟨A', B', u, hu, hAB, _, hA'0, hB'1⟩ := h.exists_balanced hℓ hEven
  have hunorm : ‖u‖ = 1 := norm_eq_one_of_mem_quaternaryAlphabet hu
  have hnorm1I : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨hA'0, ?_⟩
    have hsum : ∑ j, (u • B) j = u * ∑ j, B j := by simp [Pi.smul_apply, Finset.mul_sum]
    rw [← hB'1, hsum, norm_mul, hunorm, one_mul] at hnorm1I
    exact hnorm1I
  · right
    refine ⟨?_, hA'0⟩
    have hsum : ∑ j, (u • A) j = u * ∑ j, A j := by simp [Pi.smul_apply, Finset.mul_sum]
    rw [← hB'1, hsum, norm_mul, hunorm, one_mul] at hnorm1I
    exact hnorm1I

/-! ### Open existence conjectures and concrete benchmark witnesses -/

/-- The open binary Legendre pair conjecture (Szekeres; Fletcher–Gysin–Seberry): a binary
Legendre pair of length `ℓ` exists for every odd natural number `ℓ`. -/
def BinaryLegendrePairConjecture : Prop :=
  ∀ ℓ : ℕ, Odd ℓ → ∃ A B : Fin ℓ → ℂ, IsBinaryLegendrePair A B

theorem binaryLegendrePairConjecture_def :
    BinaryLegendrePairConjecture =
      ∀ ℓ : ℕ, Odd ℓ → ∃ A B : Fin ℓ → ℂ, IsBinaryLegendrePair A B := by rfl

@[grind =]
theorem binaryLegendrePairConjecture_iff :
    BinaryLegendrePairConjecture ↔
      ∀ ℓ : ℕ, Odd ℓ → ∃ A B : Fin ℓ → ℂ, IsBinaryLegendrePair A B := Iff.rfl

/-- The open even-length quaternary Legendre pair conjecture (Kotsireas–Winterhof): a quaternary
Legendre pair of length `ℓ` exists for every positive even natural number `ℓ`. -/
def EvenQuaternaryLegendrePairConjecture : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Even ℓ → ∃ A B : Fin ℓ → ℂ, IsQuaternaryLegendrePair A B

theorem evenQuaternaryLegendrePairConjecture_def :
    EvenQuaternaryLegendrePairConjecture =
      ∀ ℓ : ℕ, 0 < ℓ → Even ℓ → ∃ A B : Fin ℓ → ℂ, IsQuaternaryLegendrePair A B := by rfl

@[grind =]
theorem evenQuaternaryLegendrePairConjecture_iff :
    EvenQuaternaryLegendrePairConjecture ↔
      ∀ ℓ : ℕ, 0 < ℓ → Even ℓ → ∃ A B : Fin ℓ → ℂ, IsQuaternaryLegendrePair A B := Iff.rfl

/-- Conditional on `BinaryLegendrePairConjecture` and `EvenQuaternaryLegendrePairConjecture`, a
quaternary Legendre pair of length `ℓ` exists for every positive natural number `ℓ`. -/
theorem exists_quaternaryLegendrePair_of_conjectures
    (hBin : BinaryLegendrePairConjecture) (hEven : EvenQuaternaryLegendrePairConjecture)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ A B : Fin ℓ → ℂ, IsQuaternaryLegendrePair A B := by
  rcases Nat.even_or_odd ℓ with hE | hO
  · exact hEven ℓ hℓ hE
  · obtain ⟨A, B, hAB⟩ := hBin ℓ hO
    exact ⟨A, B, hAB.isQuaternaryLegendrePair⟩

/-- Concrete binary Legendre pair `![1, 1, -1]` and `![1, -1, 1]` of odd length `ℓ = 3`. -/
theorem isBinaryLegendrePair_fin_three :
    IsBinaryLegendrePair (![1, 1, -1] : Fin 3 → ℂ) (![1, -1, 1] : Fin 3 → ℂ) := by
  refine ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp,
    isLegendrePair_iff.mpr fun s hs1 hs2 ↦ ?_⟩
  obtain rfl : s = 1 := by omega
  simp [paf_def, Fin.sum_univ_three]; norm_num

/-- Concrete balanced quaternary Legendre pair `A = ![1, -1]` and `B = ![1, I]` of even length
`ℓ = 2`, satisfying `∑ j, A j = 0` and `∑ j, B j = 1 + I`. -/
theorem isQuaternaryLegendrePair_fin_two :
    IsQuaternaryLegendrePair (![1, -1] : Fin 2 → ℂ) (![1, Complex.I] : Fin 2 → ℂ) ∧
      ∑ j, (![1, -1] : Fin 2 → ℂ) j = 0 ∧
      ∑ j, (![1, Complex.I] : Fin 2 → ℂ) j = 1 + Complex.I := by
  refine ⟨⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp,
    isLegendrePair_iff.mpr fun s hs1 hs2 ↦ ?_⟩,
    by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩
  obtain rfl : s = 1 := by omega
  simp [paf_def, Fin.sum_univ_two]; norm_num

/-- No binary Legendre pair exists at even length `ℓ = 2`. -/
theorem not_exists_isBinaryLegendrePair_fin_two :
    ¬ ∃ A B : Fin 2 → ℂ, IsBinaryLegendrePair A B := by
  rintro ⟨A, B, hAB⟩
  exact absurd (hAB.odd_length (by decide)) (by decide)

end LegendrePair
