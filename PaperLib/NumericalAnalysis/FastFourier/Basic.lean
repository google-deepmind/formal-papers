module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Fourier Transform and Radix-2 Cooley–Tukey FFT

This module develops the unnormalized 1D and $d$-dimensional discrete Fourier transforms (DFT) and
the radix-2 decimation-in-time Cooley–Tukey fast Fourier transform (FFT) on power-of-two grids of
size $2^L$, together with a butterfly cost model and concrete finite witnesses:

1. **1D DFT and radix-2 Cooley–Tukey FFT** (`dft1D`, `cooleyTukeyFFT1D`,
   `cooleyTukeyFFT1D_eq_dft1D`, `cooleyTukeyFFT1DOps`):
   definition of the length-$M$ complex DFT, recursive decimation-in-time butterfly decomposition
   on length $2^L$, proof that `cooleyTukeyFFT1D L x = dft1D (2 ^ L) x` for all `L` and `x`, and
   exact count for the shared butterfly schedule `2 * cooleyTukeyFFT1DOps L = 3 * L * 2 ^ L` (hence
   `cooleyTukeyFFT1DOps L ≤ 3 * 2 ^ L * L`).
2. **Multidimensional $d$-D DFT and radix-2 FFT** (`dftND`, `cooleyTukeyFFTND`,
   `cooleyTukeyFFTND_eq_dftND`, `cooleyTukeyFFTNDOps`):
   definition of the $d$-dimensional DFT on `(Fin d → Fin M) → ℂ`, recursive dimension reduction
   `dftND_zero` / `dftND_succ`, tensor-product radix-2 FFT slicing along axis `0`, proof that
   `cooleyTukeyFFTND d L x = dftND d (2 ^ L) x`, and exact count for the corresponding
   axis-by-axis schedule
   `cooleyTukeyFFTNDOps (d + 1) L = (d + 1) * (2 ^ L) ^ d * cooleyTukeyFFT1DOps L` (hence
   `cooleyTukeyFFTNDOps d L ≤ 3 * d * (2 ^ L) ^ d * L`).
3. **Concrete finite witnesses**:
   explicit verification on length-$4$ 1D input `![1, 2, 3, 4]` and on a $2 \times 2$ 2D grid
   (`d = 2, L = 1`).

## What the operation counts measure

The cost model charges one multiplication and two additions/subtractions per butterfly: a single
twiddle product serves both outputs. Twiddle factors are provided, and multiplication by `1` still
counts. The multidimensional model likewise counts each slice transform once. These are counts for
a shared schedule, not evaluation costs proved for the noncomputable, pointwise Lean definitions.
For example, at length two the schedule costs three operations; expanding the two output formulas
separately applies the same twiddle multiplication twice.

## Main declarations

- **1D DFT and Cooley–Tukey FFT**:
  `Fourier.dft1D`, `Fourier.dft1D_def`, `Fourier.dft1D_apply`, `Fourier.dft1D_add`,
  `Fourier.dft1D_smul`, `Fourier.cooleyTukeyFFT1D`, `Fourier.cooleyTukeyFFT1D_zero`,
  `Fourier.cooleyTukeyFFT1D_succ`, `Fourier.cooleyTukeyFFT1D_eq_dft1D`,
  `Fourier.cooleyTukeyFFT1DOps`, `Fourier.cooleyTukeyFFT1DOps_def`,
  `Fourier.cooleyTukeyFFT1DOps_zero`, `Fourier.cooleyTukeyFFT1DOps_succ`,
  `Fourier.cooleyTukeyFFT1DOps_eq`, `Fourier.cooleyTukeyFFT1DOps_succ_eq`,
  `Fourier.cooleyTukeyFFT1DOps_le`.
- **Multidimensional $d$-D DFT and FFT**:
  `Fourier.dftND`, `Fourier.dftND_def`, `Fourier.dftND_apply`, `Fourier.dftND_zero`,
  `Fourier.dftND_succ`, `Fourier.dftND_add`, `Fourier.dftND_smul`,
  `Fourier.cooleyTukeyFFTND`, `Fourier.cooleyTukeyFFTND_zero`, `Fourier.cooleyTukeyFFTND_succ`,
  `Fourier.cooleyTukeyFFTND_eq_dftND`, `Fourier.cooleyTukeyFFTNDOps`,
  `Fourier.cooleyTukeyFFTNDOps_def`, `Fourier.cooleyTukeyFFTNDOps_zero`,
  `Fourier.cooleyTukeyFFTNDOps_succ`, `Fourier.cooleyTukeyFFTNDOps_succ_eq`,
  `Fourier.cooleyTukeyFFTNDOps_le`.
- **Concrete witnesses**:
  `Fourier.exists_cooleyTukeyFFT1D_fin4_witness`,
  `Fourier.exists_cooleyTukeyFFTND_fin2x2_witness`.

## References

* James W. Cooley and John W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*, Math. Comp. 19 (1965), 297–301, [DOI](https://doi.org/10.1090/S0025-5718-1965-0178586-1).
  Their operation unit on p. 297 groups a multiplication with an addition; it differs from the
  separate arithmetic operations counted here.
* Tizian Sommerfeld, *Acceleration of the BSS Algorithm*, arXiv:2610.35474 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Fourier

/-! ### 1D Discrete Fourier Transform and Radix-2 Cooley–Tukey FFT -/

section OneDim

/-- The unnormalized 1D discrete Fourier transform of length `M` evaluated at frequency `k`:
`∑ j : Fin M, x j * Complex.exp (2 * π * i * (j * k / M))`. -/
noncomputable def dft1D (M : ℕ) (x : Fin M → ℂ) (k : Fin M) : ℂ :=
  ∑ j : Fin M, x j * Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (M : ℝ)))

/-- Definitional expansion of `Fourier.dft1D`. -/
theorem dft1D_def (M : ℕ) (x : Fin M → ℂ) :
    dft1D M x = fun k ↦
      ∑ j : Fin M,
        x j * Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (M : ℝ))) :=
  rfl

/-- Pointwise evaluation of `Fourier.dft1D`. -/
@[simp, grind =]
theorem dft1D_apply (M : ℕ) (x : Fin M → ℂ) (k : Fin M) :
    dft1D M x k =
      ∑ j : Fin M,
        x j * Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) * (k.val : ℝ) / (M : ℝ))) :=
  rfl

/-- Additivity of `Fourier.dft1D`. -/
theorem dft1D_add (M : ℕ) (x y : Fin M → ℂ) :
    dft1D M (x + y) = dft1D M x + dft1D M y := by
  ext k
  simp only [dft1D_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `Fourier.dft1D`. -/
theorem dft1D_smul (M : ℕ) (c : ℂ) (x : Fin M → ℂ) :
    dft1D M (c • x) = c • dft1D M x := by
  ext k
  simp only [dft1D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Radix-2 decimation-in-time Cooley–Tukey fast Fourier transform of length `2 ^ L`. -/
noncomputable def cooleyTukeyFFT1D : (L : ℕ) → (Fin (2 ^ L) → ℂ) → (Fin (2 ^ L) → ℂ)
  | 0, x => fun _ ↦ x 0
  | L + 1, x =>
    let xEven : Fin (2 ^ L) → ℂ := fun j ↦
      x ⟨2 * j.val, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left j.isLt (by norm_num)⟩
    let xOdd : Fin (2 ^ L) → ℂ := fun j ↦
      x ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩
    let E := cooleyTukeyFFT1D L xEven
    let O := cooleyTukeyFFT1D L xOdd
    fun k ↦
      let q := k.val % 2 ^ L
      have hq : q < 2 ^ L := Nat.mod_lt _ (pow_pos (by norm_num) L)
      let ω := Complex.exp (2 * Real.pi * Complex.I * ((q : ℝ) / (2 ^ (L + 1) : ℝ)))
      if k.val < 2 ^ L then E ⟨q, hq⟩ + ω * O ⟨q, hq⟩ else E ⟨q, hq⟩ - ω * O ⟨q, hq⟩

/-- Base case of `Fourier.cooleyTukeyFFT1D` at `L = 0` (`2 ^ 0 = 1`). -/
@[simp, grind =]
theorem cooleyTukeyFFT1D_zero (x : Fin (2 ^ 0) → ℂ) (k : Fin (2 ^ 0)) :
    cooleyTukeyFFT1D 0 x k = x 0 :=
  rfl

/-- Recursive butterfly step of `Fourier.cooleyTukeyFFT1D` at `L + 1`. -/
theorem cooleyTukeyFFT1D_succ (L : ℕ) (x : Fin (2 ^ (L + 1)) → ℂ) (k : Fin (2 ^ (L + 1))) :
    cooleyTukeyFFT1D (L + 1) x k =
      if k.val < 2 ^ L then
        cooleyTukeyFFT1D L
            (fun j : Fin (2 ^ L) ↦ x ⟨2 * j.val, by rw [pow_succ']; omega⟩)
            ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩ +
          Complex.exp
              (2 * Real.pi * Complex.I * (((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ))) *
            cooleyTukeyFFT1D L
              (fun j : Fin (2 ^ L) ↦ x ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
              ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩
      else
        cooleyTukeyFFT1D L
            (fun j : Fin (2 ^ L) ↦ x ⟨2 * j.val, by rw [pow_succ']; omega⟩)
            ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩ -
          Complex.exp
              (2 * Real.pi * Complex.I * (((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ))) *
            cooleyTukeyFFT1D L
              (fun j : Fin (2 ^ L) ↦ x ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
              ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩ :=
  rfl

private lemma sum_fin_two_pow_succ (L : ℕ) (f : Fin (2 ^ (L + 1)) → ℂ) :
    ∑ j : Fin (2 ^ (L + 1)), f j =
      (∑ j : Fin (2 ^ L), f ⟨2 * j.val, by rw [pow_succ']; omega⟩) +
        (∑ j : Fin (2 ^ L), f ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩) := by
  let e : Fin (2 ^ L) × Fin 2 ≃ Fin (2 ^ (L + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ 2 L).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · congr 1
    ext
    simp [e, Nat.mul_comm]
  · congr 1
    ext
    simp [e, Nat.mul_comm, Nat.add_comm]

private lemma cexp_even_twiddle (L : ℕ) (j : Fin (2 ^ L)) (k : Fin (2 ^ (L + 1))) :
    Complex.exp
        (2 * Real.pi * Complex.I *
          (((2 * j.val : ℕ) : ℝ) * (k.val : ℝ) / (2 ^ (L + 1) : ℝ))) =
      Complex.exp
        (2 * Real.pi * Complex.I * ((j.val : ℝ) * ((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ L : ℝ))) := by
  have h2L : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hpowC : (2 : ℂ) ^ (L + 1) = 2 * (2 : ℂ) ^ L := pow_succ' 2 L
  by_cases hk : k.val < 2 ^ L
  · rw [Nat.mod_eq_of_lt hk]
    congr 1
    push_cast
    rw [hpowC]
    field_simp
  · have hlt : k.val < 2 * 2 ^ L := by rw [← pow_succ']; exact k.isLt
    have hge : 2 ^ L ≤ k.val := Nat.le_of_not_lt hk
    have hmod : k.val % 2 ^ L = k.val - 2 ^ L := by
      have hk_eq : k.val = (k.val - 2 ^ L) + 2 ^ L := (Nat.sub_add_cancel hge).symm
      conv_lhs => rw [hk_eq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hk_cast : (k.val : ℂ) = ((k.val % 2 ^ L : ℕ) : ℂ) + (2 : ℂ) ^ L := by
      rw [hmod]
      exact_mod_cast (Nat.sub_add_cancel hge).symm
    have hexp :
        2 * Real.pi * Complex.I *
            (((2 * j.val : ℕ) : ℝ) * (k.val : ℝ) / (2 ^ (L + 1) : ℝ)) =
          2 * Real.pi * Complex.I * ((j.val : ℝ) * ((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ L : ℝ)) +
            (j.val : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hk_cast, hpowC]
      field_simp
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma cexp_odd_twiddle (L : ℕ) (j : Fin (2 ^ L)) (k : Fin (2 ^ (L + 1))) :
    Complex.exp
        (2 * Real.pi * Complex.I *
          (((2 * j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 ^ (L + 1) : ℝ))) =
      (if k.val < 2 ^ L then (1 : ℂ) else -1) *
        Complex.exp (2 * Real.pi * Complex.I * (((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ))) *
        Complex.exp
          (2 * Real.pi * Complex.I * ((j.val : ℝ) * ((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ L : ℝ))) := by
  have h2L : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hpowC : (2 : ℂ) ^ (L + 1) = 2 * (2 : ℂ) ^ L := pow_succ' 2 L
  by_cases hk : k.val < 2 ^ L
  · simp only [hk, ↓reduceIte, one_mul]
    rw [Nat.mod_eq_of_lt hk, ← Complex.exp_add]
    congr 1
    push_cast
    rw [hpowC]
    field_simp
    ring
  · have hlt : k.val < 2 * 2 ^ L := by rw [← pow_succ']; exact k.isLt
    have hge : 2 ^ L ≤ k.val := Nat.le_of_not_lt hk
    have hmod : k.val % 2 ^ L = k.val - 2 ^ L := by
      have hk_eq : k.val = (k.val - 2 ^ L) + 2 ^ L := (Nat.sub_add_cancel hge).symm
      conv_lhs => rw [hk_eq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hk_cast : (k.val : ℂ) = ((k.val % 2 ^ L : ℕ) : ℂ) + (2 : ℂ) ^ L := by
      rw [hmod]
      exact_mod_cast (Nat.sub_add_cancel hge).symm
    have hexp :
        2 * Real.pi * Complex.I *
            (((2 * j.val + 1 : ℕ) : ℝ) * (k.val : ℝ) / (2 ^ (L + 1) : ℝ)) =
          (2 * Real.pi * Complex.I * (((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ)) +
            2 * Real.pi * Complex.I * ((j.val : ℝ) * ((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ L : ℝ)) +
            (j.val : ℕ) * (2 * Real.pi * Complex.I)) + Real.pi * Complex.I := by
      push_cast
      rw [hk_cast, hpowC]
      field_simp
      ring
    simp only [hk, ↓reduceIte]
    rw [hexp, Complex.exp_add_pi_mul_I, Complex.exp_add,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    ring

private lemma dft1D_two_pow_succ (L : ℕ) (x : Fin (2 ^ (L + 1)) → ℂ) (k : Fin (2 ^ (L + 1))) :
    dft1D (2 ^ (L + 1)) x k =
      dft1D (2 ^ L) (fun j ↦ x ⟨2 * j.val, by rw [pow_succ']; omega⟩)
          ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩ +
        (if k.val < 2 ^ L then (1 : ℂ) else -1) *
          Complex.exp
            (2 * Real.pi * Complex.I * (((k.val % 2 ^ L : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ))) *
          dft1D (2 ^ L) (fun j ↦ x ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
            ⟨k.val % 2 ^ L, Nat.mod_lt _ (pow_pos (by norm_num) L)⟩ := by
  rw [dft1D_apply, sum_fin_two_pow_succ L, dft1D_apply, dft1D_apply, Finset.mul_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [cexp_even_twiddle]
  · rw [cexp_odd_twiddle]
    ring

/-- Correctness of the radix-2 Cooley–Tukey FFT: for every level `L : ℕ` and input vector
`x : Fin (2 ^ L) → ℂ`, `cooleyTukeyFFT1D L x` agrees identically with `dft1D (2 ^ L) x`. -/
theorem cooleyTukeyFFT1D_eq_dft1D (L : ℕ) (x : Fin (2 ^ L) → ℂ) :
    cooleyTukeyFFT1D L x = dft1D (2 ^ L) x := by
  induction L with
  | zero =>
    ext k
    rw [cooleyTukeyFFT1D_zero, dft1D_apply]
    rw [Fintype.sum_eq_single (0 : Fin (2 ^ 0)) (fun j hj ↦ absurd (Fin.eq_zero j) hj)]
    simp
  | succ L ih =>
    ext k
    rw [cooleyTukeyFFT1D_succ, ih, ih, dft1D_two_pow_succ]
    split_ifs <;> ring

/-- Arithmetic cost of the shared radix-2 butterfly schedule: two half-size transforms and
`2 ^ L` butterflies at level `L + 1`, each using one twiddle multiplication, one addition, and one
subtraction. This counter is defined separately from `Fourier.cooleyTukeyFFT1D`. -/
def cooleyTukeyFFT1DOps : ℕ → ℕ
  | 0 => 0
  | L + 1 => 2 * cooleyTukeyFFT1DOps L + 3 * 2 ^ L

/-- Definitional expansion of `Fourier.cooleyTukeyFFT1DOps`. -/
theorem cooleyTukeyFFT1DOps_def (L : ℕ) :
    cooleyTukeyFFT1DOps L =
      match L with
      | 0 => 0
      | L + 1 => 2 * cooleyTukeyFFT1DOps L + 3 * 2 ^ L := by
  cases L <;> rfl

/-- Base cost of the one-dimensional butterfly schedule at `L = 0`. -/
@[simp, grind =]
theorem cooleyTukeyFFT1DOps_zero : cooleyTukeyFFT1DOps 0 = 0 :=
  rfl

/-- Recursive cost of the one-dimensional butterfly schedule at `L + 1`. -/
@[simp, grind =]
theorem cooleyTukeyFFT1DOps_succ (L : ℕ) :
    cooleyTukeyFFT1DOps (L + 1) = 2 * cooleyTukeyFFT1DOps L + 3 * 2 ^ L :=
  rfl

/-- Exact closed-form recurrence identity for the 1D radix-2 FFT operation count:
`2 * cooleyTukeyFFT1DOps L = 3 * L * 2 ^ L` for all `L : ℕ`. -/
theorem cooleyTukeyFFT1DOps_eq (L : ℕ) : 2 * cooleyTukeyFFT1DOps L = 3 * L * 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [cooleyTukeyFFT1DOps_succ, mul_add, ih, pow_succ']
    ring

/-- Exact closed-form operation count at positive power-of-two level `L + 1`:
`cooleyTukeyFFT1DOps (L + 1) = 3 * (L + 1) * 2 ^ L`. -/
theorem cooleyTukeyFFT1DOps_succ_eq (L : ℕ) :
    cooleyTukeyFFT1DOps (L + 1) = 3 * (L + 1) * 2 ^ L := by
  have h := cooleyTukeyFFT1DOps_eq (L + 1)
  rw [pow_succ', show 3 * (L + 1) * (2 * 2 ^ L) = 2 * (3 * (L + 1) * 2 ^ L) by ring] at h
  exact Nat.mul_left_cancel (by norm_num) h

/-- $O(N \log_2 N)$ upper bound on the 1D radix-2 FFT operation count:
`cooleyTukeyFFT1DOps L ≤ 3 * 2 ^ L * L`. -/
theorem cooleyTukeyFFT1DOps_le (L : ℕ) : cooleyTukeyFFT1DOps L ≤ 3 * 2 ^ L * L := by
  have h1 : cooleyTukeyFFT1DOps L ≤ 2 * cooleyTukeyFFT1DOps L := by omega
  have h2 : 2 * cooleyTukeyFFT1DOps L = 3 * 2 ^ L * L := by
    rw [cooleyTukeyFFT1DOps_eq]
    ring
  exact h1.trans_eq h2

end OneDim

/-! ### Multidimensional $d$-D DFT and Radix-2 FFT -/

section MultiDim

/-- The unnormalized $d$-dimensional discrete Fourier transform on `(Fin d → Fin M) → ℂ`,
evaluated at multi-index frequency `l : Fin d → Fin M`. -/
noncomputable def dftND (d M : ℕ) (x : (Fin d → Fin M) → ℂ) (l : Fin d → Fin M) : ℂ :=
  ∑ k : Fin d → Fin M,
    x k *
      Complex.exp
        (2 * Real.pi * Complex.I * (∑ r : Fin d, ((k r).val : ℝ) * ((l r).val : ℝ) / (M : ℝ)))

/-- Definitional expansion of `Fourier.dftND`. -/
theorem dftND_def (d M : ℕ) (x : (Fin d → Fin M) → ℂ) :
    dftND d M x = fun l ↦
      ∑ k : Fin d → Fin M,
        x k *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (∑ r : Fin d, ((k r).val : ℝ) * ((l r).val : ℝ) / (M : ℝ))) :=
  rfl

/-- Pointwise evaluation of `Fourier.dftND`. -/
@[simp, grind =]
theorem dftND_apply (d M : ℕ) (x : (Fin d → Fin M) → ℂ) (l : Fin d → Fin M) :
    dftND d M x l =
      ∑ k : Fin d → Fin M,
        x k *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (∑ r : Fin d, ((k r).val : ℝ) * ((l r).val : ℝ) / (M : ℝ))) :=
  rfl

/-- Zero-dimensional DFT collapses to evaluating at the empty multi-index `Fin.elim0`. -/
theorem dftND_zero (M : ℕ) (x : (Fin 0 → Fin M) → ℂ) (l : Fin 0 → Fin M) :
    dftND 0 M x l = x Fin.elim0 := by
  rw [dftND_apply]
  rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Fin M)
    (fun k hk ↦ absurd (Subsingleton.elim k Fin.elim0) hk)]
  simp

/-- Dimension-splitting identity for the $d$-dimensional DFT: `dftND (d + 1) M x l` equals the
1D DFT along axis `0` of the $d$-dimensional slice DFTs evaluated at `Fin.tail l`. -/
theorem dftND_succ (d M : ℕ) (x : (Fin (d + 1) → Fin M) → ℂ) (l : Fin (d + 1) → Fin M) :
    dftND (d + 1) M x l =
      dft1D M (fun k0 ↦ dftND d M (fun kRest ↦ x (Fin.cons k0 kRest)) (Fin.tail l)) (l 0) := by
  rw [dftND_apply, ← Equiv.sum_comp (Fin.consEquiv fun _ ↦ Fin M), Fintype.sum_prod_type]
  rw [dft1D_apply]
  refine Finset.sum_congr rfl fun k0 _ ↦ ?_
  rw [dftND_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kRest _ ↦ ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  ring

/-- Additivity of `Fourier.dftND`. -/
theorem dftND_add (d M : ℕ) (x y : (Fin d → Fin M) → ℂ) :
    dftND d M (x + y) = dftND d M x + dftND d M y := by
  ext l
  simp only [dftND_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `Fourier.dftND`. -/
theorem dftND_smul (d M : ℕ) (c : ℂ) (x : (Fin d → Fin M) → ℂ) :
    dftND d M (c • x) = c • dftND d M x := by
  ext l
  simp only [dftND_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Multidimensional radix-2 fast Fourier transform on `(Fin d → Fin (2 ^ L)) → ℂ`, recursively
computing $d$-dimensional FFTs on axis-`0` slices followed by 1D radix-2 FFTs along axis `0`. -/
noncomputable def cooleyTukeyFFTND :
    (d L : ℕ) → ((Fin d → Fin (2 ^ L)) → ℂ) → ((Fin d → Fin (2 ^ L)) → ℂ)
  | 0, _, x => fun _ ↦ x Fin.elim0
  | d + 1, L, x =>
    let sliceFFT : Fin (2 ^ L) → (Fin d → Fin (2 ^ L)) → ℂ :=
      fun k0 ↦ cooleyTukeyFFTND d L (fun kRest ↦ x (Fin.cons k0 kRest))
    fun l ↦ cooleyTukeyFFT1D L (fun k0 ↦ sliceFFT k0 (Fin.tail l)) (l 0)

/-- Base case of `Fourier.cooleyTukeyFFTND` at dimension `d = 0`. -/
@[simp, grind =]
theorem cooleyTukeyFFTND_zero (L : ℕ) (x : (Fin 0 → Fin (2 ^ L)) → ℂ)
    (l : Fin 0 → Fin (2 ^ L)) :
    cooleyTukeyFFTND 0 L x l = x Fin.elim0 :=
  rfl

/-- Recursive dimension step of `Fourier.cooleyTukeyFFTND` at `d + 1`. -/
theorem cooleyTukeyFFTND_succ (d L : ℕ) (x : (Fin (d + 1) → Fin (2 ^ L)) → ℂ)
    (l : Fin (d + 1) → Fin (2 ^ L)) :
    cooleyTukeyFFTND (d + 1) L x l =
      cooleyTukeyFFT1D L
        (fun k0 ↦ cooleyTukeyFFTND d L (fun kRest ↦ x (Fin.cons k0 kRest)) (Fin.tail l))
        (l 0) :=
  rfl

/-- Correctness of the multidimensional radix-2 FFT: for every `d L : ℕ` and array
`x : (Fin d → Fin (2 ^ L)) → ℂ`, `cooleyTukeyFFTND d L x` agrees identically with
`dftND d (2 ^ L) x`. -/
theorem cooleyTukeyFFTND_eq_dftND (d L : ℕ) (x : (Fin d → Fin (2 ^ L)) → ℂ) :
    cooleyTukeyFFTND d L x = dftND d (2 ^ L) x := by
  induction d with
  | zero =>
    ext l
    rw [cooleyTukeyFFTND_zero, dftND_zero]
  | succ d ih =>
    ext l
    rw [cooleyTukeyFFTND_succ, cooleyTukeyFFT1D_eq_dft1D, dftND_succ]
    congr 1
    ext k0
    exact congrFun (ih fun kRest ↦ x (Fin.cons k0 kRest)) (Fin.tail l)

/-- Arithmetic cost of the shared multidimensional schedule: `0` at `d = 0`, and `2 ^ L` recursive
$d$-dimensional slice transforms plus `(2 ^ L) ^ d` one-dimensional transforms at `d + 1`. -/
def cooleyTukeyFFTNDOps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, L => 2 ^ L * cooleyTukeyFFTNDOps d L + (2 ^ L) ^ d * cooleyTukeyFFT1DOps L

/-- Definitional expansion of `Fourier.cooleyTukeyFFTNDOps`. -/
theorem cooleyTukeyFFTNDOps_def (d L : ℕ) :
    cooleyTukeyFFTNDOps d L =
      match d with
      | 0 => 0
      | d + 1 => 2 ^ L * cooleyTukeyFFTNDOps d L + (2 ^ L) ^ d * cooleyTukeyFFT1DOps L := by
  cases d <;> rfl

/-- Base cost of the multidimensional butterfly schedule at dimension `d = 0`. -/
@[simp, grind =]
theorem cooleyTukeyFFTNDOps_zero (L : ℕ) : cooleyTukeyFFTNDOps 0 L = 0 :=
  rfl

/-- Recursive cost of the multidimensional butterfly schedule at dimension `d + 1`. -/
@[simp, grind =]
theorem cooleyTukeyFFTNDOps_succ (d L : ℕ) :
    cooleyTukeyFFTNDOps (d + 1) L =
      2 ^ L * cooleyTukeyFFTNDOps d L + (2 ^ L) ^ d * cooleyTukeyFFT1DOps L :=
  rfl

/-- Exact closed form for the multidimensional radix-2 FFT operation count at dimension `d + 1`:
`cooleyTukeyFFTNDOps (d + 1) L = (d + 1) * (2 ^ L) ^ d * cooleyTukeyFFT1DOps L`. -/
theorem cooleyTukeyFFTNDOps_succ_eq (d L : ℕ) :
    cooleyTukeyFFTNDOps (d + 1) L = (d + 1) * (2 ^ L) ^ d * cooleyTukeyFFT1DOps L := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [cooleyTukeyFFTNDOps_succ, ih, pow_succ']
    ring

/-- $O(d M^d \log_2 M)$ upper bound on the $d$-dimensional radix-2 FFT operation count:
`cooleyTukeyFFTNDOps d L ≤ 3 * d * (2 ^ L) ^ d * L` (with `M = 2 ^ L`). -/
theorem cooleyTukeyFFTNDOps_le (d L : ℕ) :
    cooleyTukeyFFTNDOps d L ≤ 3 * d * (2 ^ L) ^ d * L := by
  cases d with
  | zero => simp
  | succ d =>
    rw [cooleyTukeyFFTNDOps_succ_eq]
    have h1d : cooleyTukeyFFT1DOps L ≤ 3 * 2 ^ L * L := cooleyTukeyFFT1DOps_le L
    have hmul :
        (d + 1) * (2 ^ L) ^ d * cooleyTukeyFFT1DOps L ≤
          (d + 1) * (2 ^ L) ^ d * (3 * 2 ^ L * L) :=
      Nat.mul_le_mul_left _ h1d
    have hrhs : (d + 1) * (2 ^ L) ^ d * (3 * 2 ^ L * L) = 3 * (d + 1) * (2 ^ L) ^ (d + 1) * L := by
      rw [pow_succ']
      ring
    exact hmul.trans_eq hrhs

end MultiDim

/-! ### Concrete Finite Witnesses -/

section Witnesses

/-- Concrete length-4 1D Cooley–Tukey FFT witness on `![1, 2, 3, 4]`: verifies equality with
`dft1D 4 ![1, 2, 3, 4]`, explicit output `![10, -2 - 2 * I, -2, -2 + 2 * I]`, and operation count
`cooleyTukeyFFT1DOps 2 = 12`. -/
theorem exists_cooleyTukeyFFT1D_fin4_witness :
    cooleyTukeyFFT1D 2 ![1, 2, 3, 4] = dft1D 4 ![1, 2, 3, 4] ∧
      cooleyTukeyFFT1D 2 ![1, 2, 3, 4] =
        ![10, -2 - 2 * Complex.I, -2, -2 + 2 * Complex.I] ∧
      cooleyTukeyFFT1DOps 2 = 12 := by
  refine ⟨cooleyTukeyFFT1D_eq_dft1D 2 ![1, 2, 3, 4], ?_, by simp⟩
  have hpi2 : Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℂ)) = Complex.I := by
    convert Complex.exp_pi_div_two_mul_I using 2
    ring
  ext k
  fin_cases k
  · simp only [cooleyTukeyFFT1D_succ, cooleyTukeyFFT1D_zero]
    norm_num
  · simp only [cooleyTukeyFFT1D_succ, cooleyTukeyFFT1D_zero]
    norm_num
    rw [hpi2]
    ring
  · simp only [cooleyTukeyFFT1D_succ, cooleyTukeyFFT1D_zero]
    norm_num
  · simp only [cooleyTukeyFFT1D_succ, cooleyTukeyFFT1D_zero]
    norm_num
    rw [hpi2]
    ring

/-- Concrete $2 \times 2$ 2D radix-2 FFT witness (`d = 2, L = 1`): verifies equality between
`cooleyTukeyFFTND 2 1` and `dftND 2 2` on the non-constant array `[[1, 2], [3, 4]]`, explicit
Fourier coefficients `(10, -2, -4, 0)`, and operation count `cooleyTukeyFFTNDOps 2 1 = 12`. -/
theorem exists_cooleyTukeyFFTND_fin2x2_witness :
    let x : (Fin 2 → Fin (2 ^ 1)) → ℂ := fun i ↦ ((2 * (i 0).val + (i 1).val + 1 : ℕ) : ℂ)
    cooleyTukeyFFTND 2 1 x = dftND 2 2 x ∧
      (cooleyTukeyFFTND 2 1 x ![0, 0] = 10 ∧
        cooleyTukeyFFTND 2 1 x ![0, 1] = -2 ∧
        cooleyTukeyFFTND 2 1 x ![1, 0] = -4 ∧
        cooleyTukeyFFTND 2 1 x ![1, 1] = 0) ∧
      cooleyTukeyFFTNDOps 2 1 = 12 := by
  intro x
  refine ⟨cooleyTukeyFFTND_eq_dftND 2 1 x, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [cooleyTukeyFFTND_succ, cooleyTukeyFFTND_zero, cooleyTukeyFFT1D_succ,
      cooleyTukeyFFT1D_zero, Fin.tail, x]
    norm_num
  · simp only [cooleyTukeyFFTND_succ, cooleyTukeyFFTND_zero, cooleyTukeyFFT1D_succ,
      cooleyTukeyFFT1D_zero, Fin.tail, x]
    norm_num
  · simp only [cooleyTukeyFFTND_succ, cooleyTukeyFFTND_zero, cooleyTukeyFFT1D_succ,
      cooleyTukeyFFT1D_zero, Fin.tail, x]
    norm_num
  · simp only [cooleyTukeyFFTND_succ, cooleyTukeyFFTND_zero, cooleyTukeyFFT1D_succ,
      cooleyTukeyFFT1D_zero, Fin.tail, x]
    norm_num
  · simp

end Witnesses

end Fourier
