module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoPoincare

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Salié–Selberg Identity and Dedekind $\eta$ Transformation Law

This module establishes the two analytic–arithmetic bridges for the Bruinier–Ono trace formula:

1. **Character $\chi_{12}$, Salié sums, and $\eta$-Gauss sums**:
   defines `chi12`, `salieSum`, and `etaGaussSum`, proves vanishing of `etaGaussSum h k`
   whenever `¬ IsCoprime h k`, proves periodicity modulo $k$ of the twisted Gauss sum, and proves
   the finite Salié–Selberg identity `salie_selberg_sum`.
2. **Euler pentagonal identity, 1D Poisson summation, and $\eta$ multiplier**:
   expresses `ModularForm.eta` as
   $\frac{1}{2}\sum_{m \in \mathbb{Z}} \chi_{12}(m) e^{\pi i m^2 \tau / 12}$,
   applies 1D Poisson summation on vertical rays `(h + i z) / k`, and proves the exact
   Dedekind $\eta$-transformation law on `Re z > 0` with explicit multiplier `etaMultiplier`.
-/

public section

open Complex Filter Finset Real Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups UpperHalfPlane

namespace TauCeti

/-! ### 1. Character $\chi_{12}$, Salié Sums, and $\eta$-Gauss Sums -/

/-- The primitive even quadratic character $\chi_{12} = (12 / \cdot)$ modulo $12$. -/
@[expose] def chi12 (r : ℤ) : ℤ :=
  if r % 12 = 1 ∨ r % 12 = 11 then 1
  else if r % 12 = 5 ∨ r % 12 = 7 then -1
  else 0

@[simp] theorem chi12_def (r : ℤ) :
    chi12 r = if r % 12 = 1 ∨ r % 12 = 11 then 1
      else if r % 12 = 5 ∨ r % 12 = 7 then -1
      else 0 := rfl

theorem chi12_add_twelve_mul (r q : ℤ) : chi12 (r + 12 * q) = chi12 r := by
  simp only [chi12_def, Int.add_mul_emod_self_left]

theorem chi12_neg (r : ℤ) : chi12 (-r) = chi12 r := by
  have h1 : (-r) % 12 = (12 - r % 12) % 12 := by omega
  have hr0 := Int.emod_nonneg r (by decide : (12 : ℤ) ≠ 0)
  have hr12 := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 12)
  simp only [chi12_def, h1]; omega

theorem chi12_add_six (r : ℤ) : chi12 (r + 6) = -chi12 r := by
  have h1 : (r + 6) % 12 = (r % 12 + 6) % 12 := by omega
  have hr0 := Int.emod_nonneg r (by decide : (12 : ℤ) ≠ 0)
  have hr12 := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 12)
  simp only [chi12_def, h1]; omega

theorem chi12_ne_zero_iff (r : ℤ) :
    chi12 r ≠ 0 ↔ r % 12 = 1 ∨ r % 12 = 5 ∨ r % 12 = 7 ∨ r % 12 = 11 := by
  simp only [chi12_def]; split_ifs <;> omega

theorem sq_emod_24_of_chi12_ne_zero {r : ℤ} (hr : chi12 r ≠ 0) :
    r ^ 2 % 24 = 1 := by
  have h12 := (chi12_ne_zero_iff r).mp hr
  have hrm : r = 12 * (r / 12) + r % 12 := (Int.mul_ediv_add_emod r 12).symm
  have hsq : r ^ 2 = (r % 12) ^ 2 + 24 * (6 * (r / 12) ^ 2 + (r / 12) * (r % 12)) := by
    conv_lhs => rw [hrm]
    ring
  rw [hsq, Int.add_mul_emod_self_left]
  rcases h12 with h | h | h | h <;> rw [h] <;> decide

theorem odd_of_chi12_ne_zero {r : ℤ} (hr : chi12 r ≠ 0) : r % 2 = 1 := by
  have h12 := (chi12_ne_zero_iff r).mp hr; omega

theorem abs_chi12_le_one (r : ℤ) : |(chi12 r : ℝ)| ≤ 1 := by
  simp only [chi12_def]; split_ifs <;> norm_num

/-- The Salié-type exponential sum
$B(k, n) = \sum_{\substack{0 \le b < 12k \\ 24k \mid (b^2 + 24n - 1)}} \chi_{12}(b)
  e^{2\pi i b / (12k)}$. -/
@[expose] noncomputable def salieSum (k n : ℕ) : ℂ :=
  ∑ b ∈ Finset.range (12 * k),
    if (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
      (chi12 (b : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k : ℕ) : ℂ))
    else 0

@[simp] theorem salieSum_def (k n : ℕ) :
    salieSum k n = ∑ b ∈ Finset.range (12 * k),
      if (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
        (chi12 (b : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k : ℕ) : ℂ))
      else 0 := rfl

/-- The normalized finite $\eta$-Gauss sum
$G(h, k) = \frac{1}{\sqrt{12k}} \sum_{r = 0}^{12k - 1} \chi_{12}(r)
  e^{\pi i (r^2 h + 2r)/(12k)}$. -/
@[expose] noncomputable def etaGaussSum (h : ℤ) (k : ℕ) : ℂ :=
  (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
    ∑ r ∈ Finset.range (12 * k),
      (chi12 (r : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
          ((12 * k : ℕ) : ℂ))

@[simp] theorem etaGaussSum_def (h : ℤ) (k : ℕ) :
    etaGaussSum h k = (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
      ∑ r ∈ Finset.range (12 * k),
        (chi12 (r : ℤ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
            ((12 * k : ℕ) : ℂ)) := rfl

private lemma sum_range_add_mod {N : ℕ} (hN : 0 < N) (s : ℕ) (hs : s < N) (f : ℕ → ℂ) :
    ∑ r ∈ Finset.range N, f ((r + s) % N) = ∑ r ∈ Finset.range N, f r := by
  refine Finset.sum_nbij (fun r ↦ (r + s) % N)
    (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN))
    (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · dsimp only at heq
    have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂
    have hm : ∀ r < N, (r + s) % N = if r + s < N then r + s else r + s - N := fun r hr ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm r₁ h1, hm r₂ h2] at heq; split_ifs at heq <;> omega
  · have hy' := Finset.mem_range.mp hy
    refine ⟨(y + N - s) % N, Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
    dsimp only
    rw [Nat.mod_add_mod, show y + N - s + s = y + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy']

private lemma sum_range_neg_mod {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    ∑ r ∈ Finset.range N, f ((N - r) % N) = ∑ r ∈ Finset.range N, f r := by
  refine Finset.sum_nbij (fun r ↦ (N - r) % N)
    (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN))
    (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · dsimp only at heq
    have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂
    rcases eq_or_ne r₁ 0 with rfl | h10 <;> rcases eq_or_ne r₂ 0 with rfl | h20
    · rfl
    · simp only [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - r₂ < N)] at heq; omega
    · simp only [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - r₁ < N)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · have hy' := Finset.mem_range.mp hy
    refine ⟨(N - y) % N, Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
    dsimp only
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : N - y < N), show N - (N - y) = y by omega,
        Nat.mod_eq_of_lt hy']

private lemma exp_add_two_pi_I_mul_int (z : ℂ) (m : ℤ) :
    Complex.exp (z + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Vanishing of `etaGaussSum h k` whenever $\gcd(h, k) > 1$. -/
theorem etaGaussSum_eq_zero_of_not_coprime {h : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hnc : ¬ IsCoprime h (k : ℤ)) : etaGaussSum h k = 0 := by
  have hgcd_ne : Nat.gcd h.natAbs k ≠ 1 := fun h1 ↦
    hnc (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using h1))
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
  obtain ⟨k₁, hk₁⟩ := hp_dvd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨h₁, hh₁⟩ := Int.natCast_dvd.mpr (hp_dvd.trans (Nat.gcd_dvd_left _ _))
  have hk₁_pos : 1 ≤ k₁ := by rcases k₁ with _ | k₁ <;> [simp at hk₁; omega]; omega
  set s : ℕ := 12 * k₁
  have hs_lt : s < 12 * k := by
    have h2k : 2 * k₁ ≤ k := by rw [hk₁]; exact Nat.mul_le_mul_right k₁ hp_prime.two_le
    omega
  set f : ℤ → ℂ := fun r ↦
    (chi12 r : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
        ((12 * k : ℕ) : ℂ))
  have hf_per : ∀ r : ℤ, f (r + 12 * (k : ℤ)) = f r := fun r ↦ by
    dsimp only [f]; rw [chi12_add_twelve_mul]; congr 1
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (Real.pi : ℂ) * Complex.I *
        (((r + 12 * (k : ℤ) : ℤ) : ℂ) ^ 2 * (h : ℂ) + 2 * ((r + 12 * (k : ℤ) : ℤ) : ℂ)) /
        ((12 * k : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ) +
      (((r * h + 6 * (k : ℤ) * h + 1 : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [hkC]; ring, exp_add_two_pi_I_mul_int]
  have hf_shift : ∀ r : ℤ,
      f (r + (s : ℤ)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) * f r := fun r ↦ by
    dsimp only [f]
    have hchi : chi12 (r + (s : ℤ)) = chi12 r := by
      have h1 := chi12_add_twelve_mul r (k₁ : ℤ)
      simp only [s, Nat.cast_mul, Nat.cast_ofNat]
      exact h1
    rw [hchi, mul_left_comm]
    congr 1; rw [← Complex.exp_add]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h12k : ((12 * k : ℕ) : ℂ) = 12 * (p : ℂ) * (k₁ : ℂ) := by rw [hk₁]; push_cast; ring
    rw [show (Real.pi : ℂ) * Complex.I *
        (((r + (s : ℤ) : ℤ) : ℂ) ^ 2 * (h : ℂ) + 2 * ((r + (s : ℤ) : ℤ) : ℂ)) /
        ((12 * k : ℕ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ) +
        (Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ)) +
      (((r + 6 * (k₁ : ℤ)) * h₁ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        rw [h12k, hh₁]; simp only [s]; push_cast; field_simp [hpC, hk₁C]; ring,
      exp_add_two_pi_I_mul_int]
  set S : ℂ := ∑ r ∈ Finset.range (12 * k), f (r : ℤ)
  have hS_shift : S = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) * S := by
    calc S = ∑ r ∈ Finset.range (12 * k), f (((r + s) % (12 * k) : ℕ) : ℤ) :=
            (sum_range_add_mod (by omega) s hs_lt (fun r ↦ f (r : ℤ))).symm
      _ = ∑ r ∈ Finset.range (12 * k),
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) * f (r : ℤ) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' := Finset.mem_range.mp hr
          by_cases hlt : r + s < 12 * k
          · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, hf_shift]
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ← hf_per,
              show (((r + s - 12 * k : ℕ) : ℤ)) + 12 * (k : ℤ) = (r : ℤ) + (s : ℤ) by omega,
              hf_shift]
      _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) * S := (Finset.mul_sum _ _ _).symm
  have hζ_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ≠ 1 := by
    rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have h1 : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
      have h2 := congrArg (fun w : ℂ ↦ w * (p : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) hn
      field_simp [hpC, h2piI] at h2; linear_combination h2
    have hZ : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast h1
    have hdvdZ : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
    exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hdvdZ)
  have hS0 : S = 0 := (mul_eq_zero.mp (show (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I /
      (p : ℂ))) * S = 0 by linear_combination hS_shift)).resolve_left (sub_ne_zero.mpr hζ_ne.symm)
  rw [etaGaussSum_def]; change (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) * S = 0; rw [hS0, mul_zero]

/-- Shift of `etaGaussSum h k` by `h ↦ h + k`. -/
theorem etaGaussSum_add_k (h : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    etaGaussSum (h + (k : ℤ)) k =
      Complex.exp ((Real.pi : ℂ) * Complex.I / 12) * etaGaussSum h k := by
  rw [etaGaussSum_def, etaGaussSum_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hchi : chi12 (r : ℤ) = 0
  · rw [hchi]; simp
  · have hsq := sq_emod_24_of_chi12_ne_zero hchi
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (r : ℤ) ^ 2 = 1 + 24 * m :=
      ⟨(r : ℤ) ^ 2 / 24, by have := Int.mul_ediv_add_emod ((r : ℤ) ^ 2) 24; omega⟩
    rw [mul_left_comm]; congr 1; rw [← Complex.exp_add]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmC : (r : ℂ) ^ 2 = 1 + 24 * (m : ℂ) := by exact_mod_cast hm
    rw [show (Real.pi : ℂ) * Complex.I *
        ((r : ℂ) ^ 2 * ((h + (k : ℤ) : ℤ) : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ) =
      ((Real.pi : ℂ) * Complex.I / 12 +
        (Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ)) +
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [hkC]; linear_combination (k : ℂ) * hmC,
      exp_add_two_pi_I_mul_int]

/-- Exact periodicity modulo $k$ of $\overline{G(h, k)} e^{-\pi i (24n - 1) h / (12 k)}$. -/
theorem conj_etaGaussSum_mul_exp_add_k (h : ℤ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    starRingEnd ℂ (etaGaussSum (h + (k : ℤ)) k) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) *
          ((h + (k : ℤ) : ℤ) : ℂ) / ((12 * k : ℕ) : ℂ)) =
      starRingEnd ℂ (etaGaussSum h k) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
          ((12 * k : ℕ) : ℂ)) := by
  rw [etaGaussSum_add_k h hk, map_mul]
  have hconj : starRingEnd ℂ (Complex.exp ((Real.pi : ℂ) * Complex.I / 12)) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 12) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  rw [hconj, mul_comm (Complex.exp (-(Real.pi : ℂ) * Complex.I / 12)), mul_assoc]
  congr 1; rw [← Complex.exp_add]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD : ((24 * n - 1 : ℕ) : ℂ) = 24 * (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 24 * n)]; push_cast; ring
  rw [show -(Real.pi : ℂ) * Complex.I / 12 +
      -(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * ((h + (k : ℤ) : ℤ) : ℂ) /
        ((12 * k : ℕ) : ℂ) =
    -(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) / ((12 * k : ℕ) : ℂ) +
    ((-(n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      rw [hD]; push_cast; field_simp [hkC]; ring, exp_add_two_pi_I_mul_int]

/-- **Salié–Selberg finite sum identity**: for all $k \ge 1$ and $n \ge 1$,
$$
  \sum_{\substack{0 \le h < k \\ \gcd(h, k) = 1}} \overline{G(h, k)}
    \exp\!\left(-\frac{\pi i (24n - 1) h}{12 k}\right)
  = \sqrt{\frac{k}{12}}\, B(k, n).
$$ -/
theorem salie_selberg_sum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ h ∈ (Finset.range k).filter (fun h ↦ Nat.Coprime h k),
      starRingEnd ℂ (etaGaussSum (h : ℤ) k) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
          ((12 * k : ℕ) : ℂ))) =
      ((Real.sqrt ((k : ℝ) / 12) : ℝ) : ℂ) * salieSum k n := by
  have hext :
      (∑ h ∈ (Finset.range k).filter (fun h ↦ Nat.Coprime h k),
        starRingEnd ℂ (etaGaussSum (h : ℤ) k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ))) =
      ∑ h ∈ Finset.range k,
        starRingEnd ℂ (etaGaussSum (h : ℤ) k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs with hcop
    · rfl
    · have hnc : ¬ IsCoprime (h : ℤ) (k : ℤ) := fun hc ↦
        hcop (by simpa using Int.isCoprime_iff_nat_coprime.mp hc)
      rw [etaGaussSum_eq_zero_of_not_coprime hk hnc, map_zero, zero_mul]
  rw [hext]
  have hconjG : ∀ h : ℕ,
      starRingEnd ℂ (etaGaussSum (h : ℤ) k) =
        (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
          ∑ r ∈ Finset.range (12 * k),
            (chi12 (r : ℤ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I *
                ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ)) := fun h ↦ by
    rw [etaGaussSum_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_intCast, ← Complex.exp_conj]; congr 2
    simp only [map_div₀, map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, map_ofNat, Int.cast_natCast]; ring
  have hswap :
      (∑ h ∈ Finset.range k,
        starRingEnd ℂ (etaGaussSum (h : ℤ) k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ))) =
      (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
        ∑ r ∈ Finset.range (12 * k), ∑ h ∈ Finset.range k,
          (chi12 (r : ℤ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
              ((12 * k : ℕ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
              ((12 * k : ℕ) : ℂ)) := by
    have h1 : ∀ h : ℕ,
        starRingEnd ℂ (etaGaussSum (h : ℤ) k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ)) =
        (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
          ∑ r ∈ Finset.range (12 * k),
            (chi12 (r : ℤ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
                ((12 * k : ℕ) : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
                ((12 * k : ℕ) : ℂ)) := fun h ↦ by
      rw [hconjG h, mul_assoc, Finset.sum_mul]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ r ∈ Finset.range (12 * k),
      (∑ h ∈ Finset.range k,
        (chi12 (r : ℤ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
            ((12 * k : ℕ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ))) =
        if (24 * k : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
          (k : ℂ) * ((chi12 (r : ℤ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((12 * k : ℕ) : ℂ)))
        else 0 := by
    intro r _
    by_cases hchi : chi12 (r : ℤ) = 0
    · rw [hchi]; simp
    · have hsq := sq_emod_24_of_chi12_ne_zero hchi
      obtain ⟨M, hM⟩ : (24 : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) := by omega
      have hfactor : ∀ h : ℕ,
          (chi12 (r : ℤ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) /
              ((12 * k : ℕ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
              ((12 * k : ℕ) : ℂ)) =
          ((chi12 (r : ℤ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((12 * k : ℕ) : ℂ))) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (k : ℂ))) ^ h := fun h ↦ by
        rw [mul_assoc (chi12 (r : ℤ) : ℂ), mul_assoc (chi12 (r : ℤ) : ℂ)]
        congr 1
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hMC : (r : ℂ) ^ 2 + ((24 * n - 1 : ℕ) : ℂ) = 24 * (M : ℂ) := by exact_mod_cast hM
        push_cast; field_simp [hkC]
        linear_combination -(h : ℂ) * hMC
      simp_rw [hfactor, ← Finset.mul_sum]
      set ζ : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (k : ℂ))
      have hdvd_iff : (24 * k : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ↔ (k : ℤ) ∣ M := by
        rw [hM]; constructor <;> rintro ⟨q, hq⟩ <;> exact ⟨q, by linarith⟩
      split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd_iff.mp hdvd
        have hζ1 : ζ = 1 := by
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : -2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (k : ℂ) =
              ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [hq]; push_cast; field_simp [hkC]
          simp only [ζ, harg, Complex.exp_int_mul_two_pi_mul_I]
        simp [hζ1, mul_comm]
      · have hnkM : ¬ (k : ℤ) ∣ M := fun h ↦ hdvd (hdvd_iff.mpr h)
        have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
          obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
          have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hMC : -(M : ℂ) = (q : ℂ) * (k : ℂ) := by
            have h2 := congrArg (fun w : ℂ ↦ w * (k : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) hq
            field_simp [hkC, h2piI] at h2; linear_combination h2
          have hMZ : -M = q * (k : ℤ) := by exact_mod_cast hMC
          exact hnkM ⟨-q, by linarith⟩
        have hζk : ζ ^ k = 1 := by
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [ζ, ← Complex.exp_natCast_mul]
          have harg : (k : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (k : ℂ)) =
              ((-M : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; field_simp [hkC]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [geom_sum_eq hζ_ne, hζk, sub_self, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hflip :
      (∑ r ∈ Finset.range (12 * k),
        if (24 * k : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
          (k : ℂ) * ((chi12 (r : ℤ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((12 * k : ℕ) : ℂ)))
        else 0) =
      (k : ℂ) * salieSum k n := by
    rw [salieSum_def, Finset.mul_sum, ← sum_range_neg_mod (by omega : 0 < 12 * k)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [chi12_def]
    · set b := 12 * k - r
      rw [Nat.mod_eq_of_lt (by omega : b < 12 * k)]
      have hbr : (b : ℤ) = 12 * (k : ℤ) - (r : ℤ) := by omega
      have hchi_eq : chi12 (b : ℤ) = chi12 (r : ℤ) := by
        rw [hbr, show (12 * (k : ℤ) - (r : ℤ)) = (-r : ℤ) + 12 * (k : ℤ) by ring,
          chi12_add_twelve_mul, chi12_neg]
      have hdvd_eq : ((24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))) ↔
          ((24 * k : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))) := by
        have hsub : ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) -
            ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) = (24 * k : ℤ) * (6 * (k : ℤ) - (r : ℤ)) := by
          rw [hbr]; ring
        constructor <;> intro hd
        · rw [show ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) =
            ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) - (24 * k : ℤ) * (6 * (k : ℤ) - (r : ℤ))
            by linarith]; exact dvd_sub hd (dvd_mul_right _ _)
        · rw [show ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) =
            ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) + (24 * k : ℤ) * (6 * (k : ℤ) - (r : ℤ))
            by linarith]; exact dvd_add hd (dvd_mul_right _ _)
      by_cases h1 : (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))
      · have h2 := hdvd_eq.mp h1
        simp only [h1, h2, ↓reduceIte, hchi_eq]
        congr 2
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hbrC : (b : ℂ) = 12 * (k : ℂ) - (r : ℂ) := by exact_mod_cast hbr
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k : ℕ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((12 * k : ℕ) : ℂ) +
          ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            rw [hbrC]; push_cast; field_simp [hkC]; ring, exp_add_two_pi_I_mul_int]
      · have h2 : ¬ ((24 * k : ℤ) ∣ ((r : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))) :=
          fun h ↦ h1 (hdvd_eq.mpr h)
        simp [h1, h2]
  rw [hflip, ← mul_assoc]
  congr 1
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (Real.sqrt (12 * (k : ℝ)))⁻¹ * (k : ℝ) = Real.sqrt ((k : ℝ) / 12) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hk0.le, mul_inv]
    have hsq := Real.mul_self_sqrt hk0.le
    have hsk := (Real.sqrt_pos.mpr hk0).ne'
    have hs12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsk, hs12]; linarith [hsq]
  exact_mod_cast hreal

/-! ### 2. Euler Pentagonal $\eta$-Series, 1D Poisson Summation, and $\eta$ Multiplier -/

private lemma summable_int_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa [neg_sq] using hnat⟩

/-- Euler's pentagonal series identity for the Dedekind $\eta$-function. -/
theorem eta_eq_half_tsum_chi12 {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ =
      (1 / 2 : ℂ) * ∑' m : ℤ,
        (chi12 m : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * τ / 12) := by
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)
  have hq_norm : ‖q‖ < 1 := by
    have h1 : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
      simp only [q, Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [h1, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have heta : ModularForm.eta τ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 12) * eulerFunction q := by
    rw [ModularForm.eta, eulerFunction_eq_tprod hq_norm]
    congr 1
    · simp only [Function.Periodic.qParam, Complex.ofReal_ofNat]; congr 1; ring
    · exact tprod_congr fun n ↦ by rw [ModularForm.eta_q_eq_pow]
  have hpent := hasSum_eulerFunction_pentagonal hq_norm
  have hterm : ∀ j : ℤ,
      (chi12 (6 * j - 1) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((6 * j - 1 : ℤ) : ℂ) ^ 2 * τ / 12) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ / 12) *
          ((j.negOnePow : ℂ) * q ^ pentagonal j) := fun j ↦ by
    have hsign : (chi12 (6 * j - 1) : ℂ) = (j.negOnePow : ℂ) := by
      rcases Int.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hmod : (6 * (t + t) - 1) % 12 = 11 := by omega
        have hpow : (t + t).negOnePow = 1 := by
          rw [show t + t = 2 * t by ring, Int.negOnePow_two_mul]
        simp [chi12_def, hmod, hpow]
      · have hmod : (6 * (2 * t + 1) - 1) % 12 = 5 := by omega
        have hpow : (2 * t + 1).negOnePow = -1 := by
          rw [Int.negOnePow_add, Int.negOnePow_two_mul]; decide
        simp [chi12_def, hmod, hpow]
    rw [hsign, mul_left_comm]; congr 1
    simp only [q, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1
    have hp2 : (2 : ℂ) * (pentagonal j : ℂ) = (j : ℂ) * (3 * (j : ℂ) - 1) := by
      exact_mod_cast two_mul_natCast_pentagonal j
    push_cast; linear_combination -(Real.pi : ℂ) * Complex.I * τ * hp2
  have hhas1 : HasSum
      (fun j : ℤ ↦ (chi12 (6 * j - 1) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((6 * j - 1 : ℤ) : ℂ) ^ 2 * τ / 12))
      (ModularForm.eta τ) := by
    rw [heta]; exact (hpent.mul_left _).congr_fun hterm
  have hhas2 : HasSum
      (fun j : ℤ ↦ (chi12 (1 - 6 * j) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 - 6 * j : ℤ) : ℂ) ^ 2 * τ / 12))
      (ModularForm.eta τ) :=
    hhas1.congr_fun fun j ↦ by
      rw [show (1 - 6 * j : ℤ) = -(6 * j - 1) by ring, chi12_neg]; push_cast; ring_nf
  set g : ℤ → ℂ := fun m ↦
    (chi12 m : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * τ / 12)
  set g1 : ℤ → ℂ := fun m ↦ if m % 6 = 5 then g m else 0
  set g2 : ℤ → ℂ := fun m ↦ if m % 6 = 1 then g m else 0
  have hg1 : HasSum g1 (ModularForm.eta τ) := by
    let e1 : ℤ ≃ {m : ℤ // m % 6 = 5} :=
      { toFun := fun j ↦ ⟨6 * j - 1, by omega⟩
        invFun := fun m ↦ (m.val + 1) / 6
        left_inv := fun j ↦ by dsimp only; omega
        right_inv := fun m ↦ Subtype.ext (by dsimp only; have := m.property; omega) }
    have hsub : HasSum (fun m : {m : ℤ // m % 6 = 5} ↦ g1 m.val) (ModularForm.eta τ) := by
      rw [← e1.hasSum_iff]
      exact hhas1.congr_fun fun j ↦ by
        have hval : (e1 j : ℤ) = 6 * j - 1 := rfl
        have hmod : (6 * j - 1) % 6 = 5 := by omega
        simp only [Function.comp_apply, g1, g, hval, hmod, ↓reduceIte]
    exact (hasSum_subtype_iff_of_support_subset (s := {m : ℤ | m % 6 = 5}) (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq, g1] at hm
      by_contra hne; exact hm (ite_eq_right_iff.mpr fun h ↦ absurd h hne))).mp hsub
  have hg2 : HasSum g2 (ModularForm.eta τ) := by
    let e2 : ℤ ≃ {m : ℤ // m % 6 = 1} :=
      { toFun := fun j ↦ ⟨1 - 6 * j, by omega⟩
        invFun := fun m ↦ (1 - m.val) / 6
        left_inv := fun j ↦ by dsimp only; omega
        right_inv := fun m ↦ Subtype.ext (by dsimp only; have := m.property; omega) }
    have hsub : HasSum (fun m : {m : ℤ // m % 6 = 1} ↦ g2 m.val) (ModularForm.eta τ) := by
      rw [← e2.hasSum_iff]
      exact hhas2.congr_fun fun j ↦ by
        have hval : (e2 j : ℤ) = 1 - 6 * j := rfl
        have hmod : (1 - 6 * j) % 6 = 1 := by omega
        simp only [Function.comp_apply, g2, g, hval, hmod, ↓reduceIte]
    exact (hasSum_subtype_iff_of_support_subset (s := {m : ℤ | m % 6 = 1}) (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq, g2] at hm
      by_contra hne; exact hm (ite_eq_right_iff.mpr fun h ↦ absurd h hne))).mp hsub
  have hsum_all : HasSum g (ModularForm.eta τ + ModularForm.eta τ) := by
    refine (hg1.add hg2).congr_fun fun m ↦ ?_
    dsimp only [g1, g2]
    by_cases hchi : chi12 m = 0
    · have h0 : g m = 0 := by simp only [g, hchi, Int.cast_zero, zero_mul]
      simp [h0]
    · rcases (chi12_ne_zero_iff m).mp hchi with h | h | h | h
      · have h6 : m % 6 = 1 := by omega
        simp [h6]
      · have h6 : m % 6 = 5 := by omega
        simp [h6]
      · have h6 : m % 6 = 1 := by omega
        simp [h6]
      · have h6 : m % 6 = 5 := by omega
        simp [h6]
  rw [hsum_all.tsum_eq]; ring

private lemma eta_poisson_formula (h : ℤ) {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z) :
    ModularForm.eta (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) =
      (1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ))) *
        ∑' l : ℤ,
          Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / (12 * (k : ℂ) * (z : ℂ)))) *
            ∑ r ∈ Finset.range (12 * k),
              (chi12 (r : ℤ) : ℂ) *
                Complex.exp ((Real.pi : ℂ) * Complex.I *
                  ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (l : ℂ) * (r : ℂ)) / ((12 * k : ℕ) : ℂ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ_im : 0 < (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)).im := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.add_im,
      Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simpa using div_pos hz hk0
  rw [eta_eq_half_tsum_chi12 hτ_im]
  set N : ℕ := 12 * k
  have hNpos : 0 < N := by omega
  have hNz_pos : 0 < (N : ℝ) * z := mul_pos (Nat.cast_pos.mpr hNpos) hz
  set g : ℤ → ℂ := fun m ↦
    (chi12 m : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 *
      (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) / 12)
  have hg_summable : Summable g := by
    refine Summable.of_norm_bounded
      (summable_int_exp_neg_mul_sq (by positivity [Real.pi_pos] : 0 < Real.pi * z / (12 * (k : ℝ))))
      fun m ↦ ?_
    rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
    have hre : ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 *
        (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) / 12).re =
        -(Real.pi * z / (12 * (k : ℝ))) * (m : ℝ) ^ 2 := by
      have h1 : (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 *
          (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) / 12 =
          ((-(Real.pi * z / (12 * (k : ℝ))) * (m : ℝ) ^ 2 : ℝ) : ℂ) +
            ((Real.pi * (m : ℝ) ^ 2 * (h : ℝ) / (12 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]
    simpa using mul_le_mul_of_nonneg_right (abs_chi12_le_one m) (Real.exp_pos _).le
  let eDiv : Fin N × ℤ ≃ ℤ :=
    { toFun := fun p ↦ (N : ℤ) * p.2 + (p.1.val : ℤ)
      invFun := fun m ↦ (⟨(m % (N : ℤ)).toNat, by
        have := Int.emod_nonneg m (by omega : (N : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (N : ℤ)); omega⟩, m / (N : ℤ))
      left_inv := fun ⟨r, q⟩ ↦ by
        ext
        · dsimp only
          rw [Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg r.val)
                (by exact_mod_cast r.isLt), Int.toNat_natCast]
        · dsimp only
          rw [Int.mul_add_ediv_left _ _ (by omega : (N : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.val) (by exact_mod_cast r.isLt), add_zero]
      right_inv := fun m ↦ by
        dsimp only
        rw [Int.toNat_of_nonneg (Int.emod_nonneg m (by omega : (N : ℤ) ≠ 0)),
          Int.mul_ediv_add_emod] }
  have hsplit : ∑' m : ℤ, g m = ∑ r : Fin N, ∑' q : ℤ, g ((N : ℤ) * q + (r.val : ℤ)) := by
    have hps : Summable (fun p : Fin N × ℤ ↦ g (eDiv p)) := (eDiv.summable_iff).mpr hg_summable
    rw [← eDiv.tsum_eq, hps.tsum_prod, tsum_fintype]
    rfl
  have hterm_split : ∀ (r : Fin N) (q : ℤ),
      g ((N : ℤ) * q + (r.val : ℤ)) =
        (chi12 (r.val : ℤ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((N : ℂ) * (z : ℂ)) *
            ((q : ℂ) + (r.val : ℂ) / (N : ℂ)) ^ 2) := fun r q ↦ by
    dsimp only [g]
    have hchi : chi12 ((N : ℤ) * q + (r.val : ℤ)) = chi12 (r.val : ℤ) := by
      rw [show (N : ℤ) * q + (r.val : ℤ) = (r.val : ℤ) + 12 * ((k : ℤ) * q) by simp [N]; ring,
        chi12_add_twelve_mul]
    rw [hchi, mul_assoc (chi12 (r.val : ℤ) : ℂ)]
    congr 1; rw [← Complex.exp_add]
    have hN12 : (N : ℂ) = 12 * (k : ℂ) := by simp [N]
    have hdiff :
        (Real.pi : ℂ) * Complex.I * (((N : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2 *
            (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) / 12 =
          ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ) +
            -(Real.pi : ℂ) * ((N : ℂ) * (z : ℂ)) * ((q : ℂ) + (r.val : ℂ) / (N : ℂ)) ^ 2) +
          (((6 * (k : ℤ) * q ^ 2 + (r.val : ℤ) * q) * h : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; rw [hN12]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
    exact (congrArg Complex.exp hdiff).trans (exp_add_two_pi_I_mul_int _ _)
  have hpois : ∀ r : Fin N,
      (∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) * ((N : ℂ) * (z : ℂ)) *
          ((q : ℂ) + (r.val : ℂ) / (N : ℂ)) ^ 2)) =
        (((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ)⁻¹) *
          ∑' l : ℤ,
            Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ)))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ)) := by
    intro r
    set a : ℂ := ((((N : ℝ) * z)⁻¹ : ℝ) : ℂ)
    have ha : 0 < a.re := by simp only [a, Complex.ofReal_re, inv_pos]; exact hNz_pos
    set b : ℂ := Complex.I * ((r.val : ℂ) / (N : ℂ))
    have hq := Complex.tsum_exp_neg_quadratic ha b
    have ha_cpow : (1 : ℂ) / a ^ (1 / 2 : ℂ) = ((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ) := by
      have h1 : a ^ (1 / 2 : ℂ) = (((Real.sqrt ((N : ℝ) * z))⁻¹ : ℝ) : ℂ) := by
        simp only [a, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (inv_nonneg.mpr hNz_pos.le),
          ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      rw [h1, one_div, ← Complex.ofReal_inv, inv_inv]
    have hinv_a : (Real.pi : ℂ) / a = (Real.pi : ℂ) * ((N : ℂ) * (z : ℂ)) := by
      simp only [a, div_eq_mul_inv, ← Complex.ofReal_inv, inv_inv, Complex.ofReal_mul,
        Complex.ofReal_natCast]
    have hlhs :
        (∑' l : ℤ, Complex.exp
            (-(Real.pi : ℂ) * a * (l : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (l : ℂ))) =
          ∑' l : ℤ,
            Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ)))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ)) :=
      tsum_congr fun l ↦ by
        rw [← Complex.exp_add]; congr 1
        simp only [a, b, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    have hrhs :
        (∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((q : ℂ) + Complex.I * b) ^ 2)) =
          ∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) * ((N : ℂ) * (z : ℂ)) *
            ((q : ℂ) + (r.val : ℂ) / (N : ℂ)) ^ 2) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun q ↦ ?_; congr 1
      rw [neg_div, hinv_a]; simp only [Equiv.neg_apply, Int.cast_neg, b]
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
      ring_nf; rw [Complex.I_sq, hI4]; ring
    rw [hlhs, ha_cpow, hrhs] at hq
    have hsqrt_ne : ((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNz_pos).ne'
    exact (eq_inv_mul_iff_mul_eq₀ hsqrt_ne).mpr hq.symm
  have hsum_l : ∀ r : Fin N, Summable (fun l : ℤ ↦
      (chi12 (r.val : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
        (Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ)))) *
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ)))) := by
    intro r
    refine Summable.of_norm_bounded
      (summable_int_exp_neg_mul_sq (div_pos Real.pi_pos hNz_pos)) fun l ↦ ?_
    have he1 :
        ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ))‖ = 1 := by
      rw [show (Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ) =
        ((Real.pi * (r.val : ℝ) ^ 2 * (h : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 :
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (l : ℝ) * (r.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he3 : ‖Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ))))‖ =
        Real.exp (-(Real.pi / ((N : ℝ) * z)) * (l : ℝ) ^ 2) := by
      rw [show -((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ))) =
        ((-(Real.pi / ((N : ℝ) * z)) * (l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [norm_mul, norm_mul, norm_mul, he1, he2, he3, mul_one, mul_one, Complex.norm_intCast]
    simpa using mul_le_mul_of_nonneg_right (abs_chi12_le_one (r.val : ℤ)) (Real.exp_pos _).le
  rw [hsplit]
  have hstep1 :
      (∑ r : Fin N, ∑' q : ℤ, g ((N : ℤ) * q + (r.val : ℤ))) =
        (((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ)⁻¹) *
          ∑' l : ℤ, ∑ r : Fin N,
            (chi12 (r.val : ℤ) : ℂ) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
              (Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ)))) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ))) := by
    have h1 : ∀ r : Fin N,
        (∑' q : ℤ, g ((N : ℤ) * q + (r.val : ℤ))) =
          (((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ)⁻¹) *
            ∑' l : ℤ,
              (chi12 (r.val : ℤ) : ℂ) *
                Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
                (Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / ((N : ℂ) * (z : ℂ)))) *
                  Complex.exp
                    (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ))) := by
      intro r
      simp_rw [hterm_split r, tsum_mul_left, hpois r, ← mul_assoc,
        mul_comm _ (((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ)⁻¹), mul_assoc]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1; exact (Summable.tsum_finsetSum (fun r _ ↦ hsum_l r)).symm
  rw [hstep1, ← mul_assoc,
    show (1 / 2 : ℂ) * (((Real.sqrt ((N : ℝ) * z) : ℝ) : ℂ)⁻¹) =
      1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ)) by
        simp only [N, Nat.cast_mul, Nat.cast_ofNat]; ring]
  congr 1; refine tsum_congr fun l ↦ ?_
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hN12 : (N : ℂ) = 12 * (k : ℂ) := by simp [N]
  have hex : Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((r.val : ℂ) ^ 2 * (h : ℂ) + 2 * (l : ℂ) * (r.val : ℂ)) / ((12 * k : ℕ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [N, Nat.cast_mul, Nat.cast_ofNat]; ring
  calc _ = Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / (12 * (k : ℂ) * (z : ℂ)))) *
          ((chi12 (r.val : ℤ) : ℂ) *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * (h : ℂ) / (N : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (r.val : ℂ) / (N : ℂ)))) := by
        rw [hN12]; ring
    _ = _ := by rw [hex]

private lemma eta_poisson_zero_coeff_eq_zero {h : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hcop : IsCoprime h (k : ℤ)) :
    (∑ r ∈ Finset.range (12 * k),
      (chi12 (r : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ)) / ((12 * k : ℕ) : ℂ))) =
      0 := by
  set f : ℤ → ℂ := fun r ↦
    (chi12 r : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ)) / ((12 * k : ℕ) : ℂ))
  have hf_per : ∀ r : ℤ, f (r + 12 * (k : ℤ)) = f r := fun r ↦ by
    dsimp only [f]; rw [chi12_add_twelve_mul]; congr 1
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (Real.pi : ℂ) * Complex.I * (((r + 12 * (k : ℤ) : ℤ) : ℂ) ^ 2 * (h : ℂ)) /
        ((12 * k : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ)) / ((12 * k : ℕ) : ℂ) +
      (((r + 6 * (k : ℤ)) * h : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [hkC]; ring, exp_add_two_pi_I_mul_int]
  have hf_half : ∀ r : ℤ, f (r + 6 * (k : ℤ)) = -f r := fun r ↦ by
    dsimp only [f]
    by_cases hchi : chi12 r = 0
    · have hchi' : chi12 (r + 6 * (k : ℤ)) = 0 := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show r + 6 * ((m + m : ℕ) : ℤ) = r + 12 * (m : ℤ) by push_cast; ring,
            chi12_add_twelve_mul, hchi]
        · rw [show r + 6 * ((2 * m + 1 : ℕ) : ℤ) = (r + 6) + 12 * (m : ℤ) by push_cast; ring,
            chi12_add_twelve_mul, chi12_add_six, hchi, neg_zero]
      rw [hchi, hchi']; simp
    · have hrodd := odd_of_chi12_ne_zero hchi
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_shift :
          Complex.exp ((Real.pi : ℂ) * Complex.I * (((r + 6 * (k : ℤ) : ℤ) : ℂ) ^ 2 * (h : ℂ)) /
              ((12 * k : ℕ) : ℂ)) =
            Complex.exp ((((r + 3 * (k : ℤ)) * h : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ)) /
                ((12 * k : ℕ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hkC]; ring
      rw [hexp_shift]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hchi' : chi12 (r + 6 * ((m + m : ℕ) : ℤ)) = chi12 r := by
          rw [show r + 6 * ((m + m : ℕ) : ℤ) = r + 12 * (m : ℤ) by push_cast; ring,
            chi12_add_twelve_mul]
        have hhodd : h % 2 = 1 := by
          by_contra hev
          obtain ⟨u, v, huv⟩ := hcop
          have h21 : (2 : ℤ) ∣ 1 := by
            rw [← huv]
            exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) u)
              (dvd_mul_of_dvd_right ⟨(m : ℤ), by push_cast; ring⟩ v)
          omega
        have hodd_prod : ((r + 3 * ((m + m : ℕ) : ℤ)) * h) % 2 = 1 := by
          rw [Int.mul_emod, show (r + 3 * ((m + m : ℕ) : ℤ)) % 2 = 1 by omega, hhodd]; decide
        obtain ⟨q, hq⟩ : ∃ q : ℤ, (r + 3 * ((m + m : ℕ) : ℤ)) * h = 2 * q + 1 :=
          ⟨((r + 3 * ((m + m : ℕ) : ℤ)) * h) / 2, by omega⟩
        rw [hchi', hq]; push_cast
        rw [show (2 * (q : ℂ) + 1) * ((Real.pi : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I + (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
          exp_add_two_pi_I_mul_int, Complex.exp_pi_mul_I]; ring
      · have hchi' : chi12 (r + 6 * ((2 * m + 1 : ℕ) : ℤ)) = -chi12 r := by
          rw [show r + 6 * ((2 * m + 1 : ℕ) : ℤ) = (r + 6) + 12 * (m : ℤ) by push_cast; ring,
            chi12_add_twelve_mul, chi12_add_six]
        obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((r + 3 * ((2 * m + 1 : ℕ) : ℤ)) * h) :=
          dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (by omega)) h
        rw [hchi', hq]; push_cast
        rw [show 2 * (q : ℂ) * ((Real.pi : ℂ) * Complex.I) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I]; ring
  set S : ℂ := ∑ r ∈ Finset.range (12 * k), f (r : ℤ)
  have hS_neg : S = -S := by
    calc S = ∑ r ∈ Finset.range (12 * k), f (((r + 6 * k) % (12 * k) : ℕ) : ℤ) :=
            (sum_range_add_mod (by omega) (6 * k) (by omega) (fun r ↦ f (r : ℤ))).symm
      _ = ∑ r ∈ Finset.range (12 * k), -f (r : ℤ) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' := Finset.mem_range.mp hr
          by_cases hlt : r + 6 * k < 12 * k
          · rw [Nat.mod_eq_of_lt hlt]
            simpa [Nat.cast_add, Nat.cast_mul] using hf_half (r : ℤ)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ← hf_per,
              show (((r + 6 * k - 12 * k : ℕ) : ℤ)) + 12 * (k : ℤ) = (r : ℤ) + 6 * (k : ℤ) by omega,
              hf_half]
      _ = -S := Finset.sum_neg_distrib (f := fun r : ℕ ↦ f (r : ℤ))
  exact (mul_eq_zero.mp (show (2 : ℂ) * S = 0 by linear_combination hS_neg)).resolve_left
    two_ne_zero

private lemma eta_poisson_neg_one_coeff_eq (h : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (12 * k),
      (chi12 (r : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (-1 : ℂ) * (r : ℂ)) / ((12 * k : ℕ) : ℂ))) =
    (∑ r ∈ Finset.range (12 * k),
      (chi12 (r : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ))) := by
  rw [← sum_range_neg_mod (by omega : 0 < 12 * k)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' := Finset.mem_range.mp hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [chi12_def]
  · set b := 12 * k - r
    rw [Nat.mod_eq_of_lt (by omega : b < 12 * k)]
    have hbr : (b : ℤ) = 12 * (k : ℤ) - (r : ℤ) := by omega
    rw [show chi12 (b : ℤ) = chi12 (r : ℤ) by
      rw [hbr, show (12 * (k : ℤ) - (r : ℤ)) = (-r : ℤ) + 12 * (k : ℤ) by ring,
        chi12_add_twelve_mul, chi12_neg]]
    congr 1
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbrC : (b : ℂ) = 12 * (k : ℂ) - (r : ℂ) := by exact_mod_cast hbr
    rw [show (Real.pi : ℂ) * Complex.I * ((b : ℂ) ^ 2 * (h : ℂ) + 2 * (-1 : ℂ) * (b : ℂ)) /
        ((12 * k : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (r : ℂ)) / ((12 * k : ℕ) : ℂ) +
      (((6 * (k : ℤ) - (r : ℤ)) * h - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        rw [hbrC]; push_cast; field_simp [hkC]; ring, exp_add_two_pi_I_mul_int]

private lemma tendsto_eta_mul_sqrt_exp_atZero {h : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hcop : IsCoprime h (k : ℤ)) :
    Tendsto (fun z : ℝ ↦
      ((Real.sqrt z : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
        ModularForm.eta (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)))
      (𝓝[>] 0) (𝓝 (etaGaussSum h k)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set S : ℤ → ℂ := fun l ↦
    ∑ r ∈ Finset.range (12 * k),
      (chi12 (r : ℤ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (l : ℂ) * (r : ℂ)) / ((12 * k : ℕ) : ℂ))
  have hS_bd : ∀ l : ℤ, ‖S l‖ ≤ (12 * k : ℝ) := fun l ↦ by
    calc ‖S l‖ ≤ ∑ r ∈ Finset.range (12 * k),
            ‖(chi12 (r : ℤ) : ℂ) *
              Complex.exp ((Real.pi : ℂ) * Complex.I *
                ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (l : ℂ) * (r : ℂ)) / ((12 * k : ℕ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range (12 * k), (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul, Complex.norm_intCast,
            show (Real.pi : ℂ) * Complex.I *
              ((r : ℂ) ^ 2 * (h : ℂ) + 2 * (l : ℂ) * (r : ℂ)) / ((12 * k : ℕ) : ℂ) =
              ((Real.pi * ((r : ℝ) ^ 2 * (h : ℝ) + 2 * (l : ℝ) * (r : ℝ)) /
                ((12 * k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact abs_chi12_le_one (r : ℤ)
      _ = (12 * k : ℝ) := by simp
  have hS0 : S 0 = 0 := by simpa [S] using eta_poisson_zero_coeff_eq_zero hk hcop
  have hSneg1 : S (-1) = S 1 := by simpa [S] using eta_poisson_neg_one_coeff_eq h hk
  have htail : Tendsto (fun z : ℝ ↦
      ((Real.sqrt z : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
        ModularForm.eta (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) - etaGaussSum h k)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_tend : Tendsto (fun z : ℝ ↦
        (Real.sqrt (12 * (k : ℝ)))⁻¹ * (12 * (k : ℝ)) *
          (2 * Real.exp (-(Real.pi / (4 * (k : ℝ) * z))))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ ↦ (Real.pi / (4 * (k : ℝ))) * z⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity [Real.pi_pos]) tendsto_inv_nhdsGT_zero
      have hexp := Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp h1).congr fun z ↦ by ring)
      have h2 := (hexp.const_mul 2).const_mul ((Real.sqrt (12 * (k : ℝ)))⁻¹ * (12 * (k : ℝ)))
      rw [mul_zero, mul_zero] at h2
      exact h2.congr fun z ↦ by
        simp only [Function.comp_apply]
        congr 2; congr 1; ring
    refine squeeze_zero_norm' ?_ hbound_tend
    filter_upwards
      [Ioo_mem_nhdsGT (by positivity [Real.pi_pos] : 0 < Real.pi / (12 * (k : ℝ)))] with z hz
    have hz0 := hz.1; have hz1 := hz.2
    rw [Real.norm_of_nonneg (norm_nonneg _), eta_poisson_formula h hk hz0]
    set c : ℝ := Real.pi / (12 * (k : ℝ) * z)
    have hc1 : 1 < c := (one_lt_div (by positivity)).mpr
      (by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * (k : ℝ))).mp hz1])
    have hpref :
        ((Real.sqrt z : ℝ) : ℂ) * (1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ))) =
          (1 / 2 : ℂ) * (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) := by
      have hsz := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz0).ne'
      have hsk := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 12 * (k : ℝ))).ne'
      rw [Real.sqrt_mul (by positivity) z, Complex.ofReal_mul]; field_simp [hsz, hsk]
    set F : ℤ → ℂ := fun l ↦ Complex.exp (-(c : ℂ) * ((l : ℂ) ^ 2 - 1)) * S l
    have hF_sum : Summable F := by
      refine Summable.of_norm_bounded
        (((summable_int_exp_neg_mul_sq (by linarith : 0 < c)).mul_left (Real.exp c)).mul_left
          (12 * (k : ℝ)))
        fun l ↦ ?_
      rw [norm_mul, show -(c : ℂ) * ((l : ℂ) ^ 2 - 1) =
        ((-c * ((l : ℝ) ^ 2 - 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal,
        show Real.exp (-c * ((l : ℝ) ^ 2 - 1)) = Real.exp c * Real.exp (-c * (l : ℝ) ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]
      calc Real.exp c * Real.exp (-c * (l : ℝ) ^ 2) * ‖S l‖
          ≤ Real.exp c * Real.exp (-c * (l : ℝ) ^ 2) * (12 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hS_bd l) (by positivity)
        _ = (12 * (k : ℝ)) * (Real.exp c * Real.exp (-c * (l : ℝ) ^ 2)) := by ring
    have hfactor :
        ((Real.sqrt z : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
            (1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ)) *
              ∑' l : ℤ,
                Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / (12 * (k : ℂ) * (z : ℂ)))) * S l) -
          etaGaussSum h k =
        (1 / 2 : ℂ) * (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) *
          ∑' l : ℤ, if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l := by
      have h1 : ((Real.sqrt z : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
            (1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ)) *
              ∑' l : ℤ,
                Complex.exp (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / (12 * (k : ℂ) * (z : ℂ)))) * S l) =
          (1 / 2 : ℂ) * (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) * ∑' l : ℤ, F l := by
        calc _ = (((Real.sqrt z : ℝ) : ℂ) * (1 / (2 * ((Real.sqrt (12 * (k : ℝ) * z) : ℝ) : ℂ)))) *
              (Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
                ∑' l : ℤ, Complex.exp
                  (-((Real.pi : ℂ) * (l : ℂ) ^ 2 / (12 * (k : ℂ) * (z : ℂ)))) * S l) := by
                ring
          _ = _ := by
              rw [hpref, ← tsum_mul_left]; congr 1
              refine tsum_congr fun l ↦ ?_
              rw [← mul_assoc, ← Complex.exp_add]; congr 2; simp only [c]; push_cast; ring
      rw [h1]
      set A : Finset ℤ := {0, 1, -1}
      have hsumA : ∑ l ∈ A, F l = 2 * S 1 := by
        have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
        have h1m1 : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
        simp only [A, Finset.sum_insert h01, Finset.sum_insert h1m1, Finset.sum_singleton, F,
          hS0, hSneg1, mul_zero, zero_add]
        norm_num; ring
      have hcompl : (∑' l : ↥((A : Set ℤ)ᶜ), F l.val) =
          ∑' l : ℤ, if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l := by
        rw [← tsum_subtype_eq_of_support_subset (s := (A : Set ℤ)ᶜ)
          (f := fun l ↦ if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l)
          (fun l hl ↦ by
            intro hmem; apply hl
            simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton] at hmem
            simp [hmem])]
        refine tsum_congr fun l ↦ ?_
        have hne : ¬ (l.val = 0 ∨ l.val = 1 ∨ l.val = -1) := by simpa [A] using l.property
        simp [hne]
      have hF_split := hF_sum.sum_add_tsum_compl (s := A)
      rw [hsumA, hcompl] at hF_split
      rw [← hF_split, show etaGaussSum h k = (((Real.sqrt (12 * (k : ℝ)) : ℝ) : ℂ)⁻¹) * S 1 by
        simp [etaGaussSum_def, S]]
      ring
    rw [hfactor, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hgeom : Summable (fun m : ℕ ↦ Real.exp (-3 * c) * (Real.exp (-c)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (by rw [Real.exp_lt_one_iff]; linarith)).mul_left _
    have hbn : ∀ m : ℕ, Real.exp (-c * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-3 * c) * (Real.exp (-c)) ^ m := fun m ↦ by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      push_cast; nlinarith [sq_nonneg (m : ℝ)]
    have hsn : Summable (fun m : ℕ ↦ Real.exp (-c * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hbn hgeom
    set B : ℤ → ℝ := fun l ↦
      if l = 0 ∨ l = 1 ∨ l = -1 then 0 else (12 * (k : ℝ)) * Real.exp (-c * ((l : ℝ) ^ 2 - 1))
    have hB_sum : Summable B := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · rw [← summable_nat_add_iff 2]
        exact (hsn.mul_left (12 * (k : ℝ))).congr fun m ↦ by
          have hne : ¬ ((m + 2 : ℕ) : ℤ) = 0 ∧ ¬ ((m + 2 : ℕ) : ℤ) = 1 ∧
            ¬ ((m + 2 : ℕ) : ℤ) = -1 := by omega
          simp only [B, hne, or_self, ↓reduceIte, Int.cast_natCast]
      · rw [← summable_nat_add_iff 2]
        exact (hsn.mul_left (12 * (k : ℝ))).congr fun m ↦ by
          have hne : ¬ -((m + 2 : ℕ) : ℤ) = 0 ∧ ¬ -((m + 2 : ℕ) : ℤ) = 1 ∧
            ¬ -((m + 2 : ℕ) : ℤ) = -1 := by omega
          simp only [B, hne, or_self, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_sq]
    have hB_even : Function.Even B := fun l ↦ by
      simp only [B, Int.cast_neg, neg_sq]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hB_tsum : ∑' l : ℤ, B l =
        2 * ((12 * (k : ℝ)) * ∑' m : ℕ, Real.exp (-c * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hB_even hB_sum]
      have hB0 : B 0 = 0 := by simp [B]
      rw [hB0, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
      congr 1
      let eP : ℕ ≃ ℕ+ :=
        { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
          invFun := fun n ↦ n.val - 1
          left_inv := fun _ ↦ rfl
          right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.property) }
      rw [← eP.tsum_eq]
      have hp_sum : Summable (fun n : ℕ ↦ B ((n + 1 : ℕ) : ℤ)) :=
        (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hB_sum).1
      change ∑' n : ℕ, B ((n + 1 : ℕ) : ℤ) = _
      rw [hp_sum.tsum_eq_zero_add]
      have hB1 : B ((0 + 1 : ℕ) : ℤ) = 0 := by simp [B]
      rw [hB1, zero_add, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hne : ¬ ((m + 1 + 1 : ℕ) : ℤ) = 0 ∧ ¬ ((m + 1 + 1 : ℕ) : ℤ) = 1 ∧
        ¬ ((m + 1 + 1 : ℕ) : ℤ) = -1 := by omega
      simp only [B, hne, or_self, ↓reduceIte, Int.cast_natCast]
    have hle_B : ∀ l : ℤ, ‖if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l‖ ≤ B l := fun l ↦ by
      dsimp only [B, F]; split_ifs
      · simp
      · rw [norm_mul, show -(c : ℂ) * ((l : ℂ) ^ 2 - 1) =
          ((-c * ((l : ℝ) ^ 2 - 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
        calc Real.exp (-c * ((l : ℝ) ^ 2 - 1)) * ‖S l‖
            ≤ Real.exp (-c * ((l : ℝ) ^ 2 - 1)) * (12 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (hS_bd l) (Real.exp_pos _).le
          _ = (12 * (k : ℝ)) * Real.exp (-c * ((l : ℝ) ^ 2 - 1)) := mul_comm _ _
    have htail_le : ‖∑' l : ℤ, if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l‖ ≤
        (12 * (k : ℝ)) * (4 * Real.exp (-(Real.pi / (4 * (k : ℝ) * z)))) := by
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_B hB_sum
      have hexp_half : (1 - Real.exp (-c))⁻¹ ≤ 2 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : Real.exp (-c) ≤ Real.exp (-(1 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
          rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
        have h3 : Real.exp (-c) ≤ 1 / 2 := h1.trans h2
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      calc _ ≤ ∑' l : ℤ, ‖if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' l : ℤ, B l := Summable.tsum_le_tsum hle_B hnorm_sum hB_sum
        _ = 2 * ((12 * (k : ℝ)) * ∑' m : ℕ, Real.exp (-c * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))) := hB_tsum
        _ ≤ 2 * ((12 * (k : ℝ)) * (Real.exp (-3 * c) * (1 - Real.exp (-c))⁻¹)) := by
            have hle := Summable.tsum_le_tsum hbn hsn hgeom
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
              (by rw [Real.exp_lt_one_iff]; linarith)] at hle
            gcongr
        _ ≤ (12 * (k : ℝ)) * (4 * Real.exp (-(Real.pi / (4 * (k : ℝ) * z)))) := by
            rw [show -(Real.pi / (4 * (k : ℝ) * z)) = -3 * c by simp only [c]; ring]
            nlinarith [mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos (-3 * c)).le]
    calc (1 / 2 : ℝ) * (Real.sqrt (12 * (k : ℝ)))⁻¹ *
            ‖∑' l : ℤ, if l = 0 ∨ l = 1 ∨ l = -1 then (0 : ℂ) else F l‖
        ≤ (1 / 2 : ℝ) * (Real.sqrt (12 * (k : ℝ)))⁻¹ *
            ((12 * (k : ℝ)) * (4 * Real.exp (-(Real.pi / (4 * (k : ℝ) * z))))) := by gcongr
      _ = (Real.sqrt (12 * (k : ℝ)))⁻¹ * (12 * (k : ℝ)) *
            (2 * Real.exp (-(Real.pi / (4 * (k : ℝ) * z)))) := by ring
  simpa using htail.add_const (etaGaussSum h k)

/-- The explicit Dedekind $\eta$-multiplier
$\varepsilon(h, h', k) = G(h, k) e^{-\pi i h' / (12 k)}$. -/
@[expose] noncomputable def etaMultiplier (h h' : ℤ) (k : ℕ) : ℂ :=
  etaGaussSum h k * Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ))

@[simp] theorem etaMultiplier_def (h h' : ℤ) (k : ℕ) :
    etaMultiplier h h' k =
      etaGaussSum h k *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) := rfl

/-- **Exact Dedekind $\eta$-transformation law on $\mathrm{Re}\,z > 0$**:
for $h, h', b' \in \mathbb{Z}$ and $k \ge 1$ with $k b' - h h' = 1$,
$\|\varepsilon(h, h', k)\| = 1$ and
$\eta((h + i z) / k) = \varepsilon(h, h', k) z^{-1/2} \eta((h' + i / z) / k)$. -/
theorem eta_transform_and_norm {h h' b' : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hdet : (k : ℤ) * b' - h * h' = 1) :
    ‖etaMultiplier h h' k‖ = 1 ∧
    ∀ z : ℂ, 0 < z.re →
      ModularForm.eta (((h : ℂ) + Complex.I * z) / (k : ℂ)) =
        etaMultiplier h h' k * z ^ (-(1 / 2 : ℂ)) *
          ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcop : IsCoprime h (k : ℤ) := ⟨-h', b', by linarith⟩
  let γ : SL(2, ℤ) := ⟨!![h', -b'; (k : ℤ), -h], by rw [Matrix.det_fin_two_of]; linarith⟩
  set H : Set ℂ := {z : ℂ | 0 < z.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have him1 : ∀ z ∈ H, 0 < (((h : ℂ) + Complex.I * z) / (k : ℂ)).im := fun z hz ↦ by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.add_im,
      Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    simpa [H] using div_pos hz hk0
  have him2 : ∀ z ∈ H, 0 < (((h' : ℂ) + Complex.I / z) / (k : ℂ)).im := fun z hz ↦ by
    have hz_pos : 0 < z.re := hz
    have hinv_re : 0 < z⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos hz_pos (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hz_pos)
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.add_im,
      Complex.intCast_im, show Complex.I / z = Complex.I * z⁻¹ from div_eq_mul_inv _ _,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    simpa using div_pos hinv_re hk0
  set ρ : ℂ → ℂ := fun z ↦
    ModularForm.eta (((h : ℂ) + Complex.I * z) / (k : ℂ)) /
      (z ^ (-(1 / 2 : ℂ)) * ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)))
  have hρ_pow24 : ∀ z ∈ H, ρ z ^ 24 = 1 := fun z hz ↦ by
    have hz_pos : 0 < z.re := hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
    set τ : ℍ := ⟨((h : ℂ) + Complex.I * z) / (k : ℂ), him1 z hz⟩
    have hγτ : (γ • τ : ℍ) = ⟨((h' : ℂ) + Complex.I / z) / (k : ℂ), him2 z hz⟩ := by
      ext
      rw [UpperHalfPlane.specialLinearGroup_apply]
      have hden : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) = Complex.I * z := by
        simp only [γ, τ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_neg, Int.cast_natCast]; field_simp [hkC]; ring
      have hnum : ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) =
          ((h' : ℂ) * Complex.I * z - 1) / (k : ℂ) := by
        simp only [γ, τ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
        have hdetC : (k : ℂ) * (b' : ℂ) - (h : ℂ) * (h' : ℂ) = 1 := by exact_mod_cast hdet
        field_simp [hkC]; linear_combination -hdetC
      change (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) = ((h' : ℂ) + Complex.I / z) / (k : ℂ)
      rw [hnum, hden]; field_simp [hkC, hz0, Complex.I_ne_zero]
      linear_combination -Complex.I_sq
    have hDelta := congrFun (CuspForm.discriminant.slash_action_eq'
      (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩) τ
    have hD_slash : ModularForm.discriminant ((Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ) *
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ 12)⁻¹ =
        ModularForm.discriminant τ := by
      rw [ModularForm.slash_apply] at hDelta
      have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 := by
        simp [Matrix.SpecialLinearGroup.mapGL]
      have hσ : ∀ w : ℂ, UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ) w = w := fun w ↦ by
        simp [UpperHalfPlane.σ]
      simpa [CuspForm.coe_discriminant, hdet1, hσ] using hDelta
    have hγτ' : (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ =
        ⟨((h' : ℂ) + Complex.I / z) / (k : ℂ), him2 z hz⟩ := hγτ
    rw [hγτ'] at hD_slash
    have hden_eq :
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = Complex.I * z := by
      have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (k : ℝ) := by
        change ((γ 1 0 : ℤ) : ℝ) = (k : ℝ); simp [γ]
      have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(h : ℝ) := by
        change ((γ 1 1 : ℤ) : ℝ) = -(h : ℝ); simp [γ]
      rw [UpperHalfPlane.denom, h10, h11]
      simp only [τ, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_intCast]
      field_simp [hkC]; ring
    rw [hden_eq] at hD_slash
    have hI12 : (Complex.I * z) ^ 12 = z ^ 12 := by
      rw [mul_pow, show Complex.I ^ 12 = (Complex.I ^ 2) ^ 6 by ring, Complex.I_sq]; norm_num
    have hD_eq : ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) ^ 24 =
        z ^ 12 * ModularForm.eta (((h : ℂ) + Complex.I * z) / (k : ℂ)) ^ 24 := by
      rw [hI12] at hD_slash
      have h1 : ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) ^ 24 * (z ^ 12)⁻¹ =
          ModularForm.eta (((h : ℂ) + Complex.I * z) / (k : ℂ)) ^ 24 := by
        simpa [ModularForm.discriminant, τ] using hD_slash
      have hz12 : z ^ 12 ≠ 0 := pow_ne_zero 12 hz0
      calc _ = ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) ^ 24 *
              (z ^ 12)⁻¹ * z ^ 12 := by field_simp [hz12]
        _ = _ := by rw [h1, mul_comm]
    have hcpow24 : (z ^ (-(1 / 2 : ℂ))) ^ 24 = (z ^ 12)⁻¹ := by
      rw [← Complex.cpow_nat_mul,
        show (24 : ℕ) * (-(1 / 2 : ℂ)) = ((-12 : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, zpow_neg]
      norm_cast
    have hη1 := ModularForm.eta_ne_zero (him1 z hz)
    simp only [ρ, div_pow, mul_pow, hcpow24, hD_eq]
    field_simp [pow_ne_zero 12 hz0, pow_ne_zero 24 hη1]
  have hρ_diff : DifferentiableOn ℂ ρ H := fun z hz ↦ by
    have hz_pos : 0 < z.re := hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
    have hf1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ ModularForm.eta (((h : ℂ) + Complex.I * w) / (k : ℂ))) z :=
      DifferentiableAt.comp z
        (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (him1 z hz))
        (((differentiableAt_const _).add
          ((differentiableAt_const _).mul differentiableAt_id)).div_const _)
    have hf2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ ModularForm.eta (((h' : ℂ) + Complex.I / w) / (k : ℂ))) z :=
      DifferentiableAt.comp z
        (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (him2 z hz))
        (((differentiableAt_const _).add
          ((differentiableAt_const _).div differentiableAt_id hz0)).div_const _)
    have hden_ne : z ^ (-(1 / 2 : ℂ)) *
        ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) ≠ 0 :=
      mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _)
        (ModularForm.eta_ne_zero (him2 z hz))
    exact (hf1.div ((differentiableAt_id.cpow_const (Or.inl hz_pos)).mul hf2)
      hden_ne).differentiableWithinAt
  have hρ_const : ∀ z ∈ H, ρ z = ρ 1 := fun z hz ↦
    (convex_halfSpace_re_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hρ_diff (fun w hw ↦ by
      have hd : HasDerivAt ρ (deriv ρ w) w :=
        (hρ_diff.differentiableAt (hH_open.mem_nhds hw)).hasDerivAt
      have heq : (fun u ↦ (1 : ℂ)) =ᶠ[𝓝 w] (fun u ↦ ρ u ^ 24) :=
        Filter.eventually_of_mem (hH_open.mem_nhds hw) fun u hu ↦ (hρ_pow24 u hu).symm
      have h0 : (24 : ℂ) * ρ w ^ 23 * deriv ρ w = 0 := by
        have h1 := ((hd.pow 24).congr_of_eventuallyEq heq).unique (hasDerivAt_const w (1 : ℂ))
        simpa using h1
      have hρne : ρ w ≠ 0 := fun h0' ↦ by have := hρ_pow24 w hw; simp [h0'] at this
      have hd0 : deriv ρ w = 0 :=
        (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 23 hρne))
      rw [fderivWithin_of_isOpen hH_open hw,
        show fderiv ℂ ρ w = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv ρ w) from by
          ext; simp, hd0]
      ext; simp) hz (by simp)
  have hρ1_norm : ‖ρ 1‖ = 1 := by
    have h24 : ‖ρ 1‖ ^ 24 = 1 := by rw [← norm_pow, hρ_pow24 1 (by simp [H]), norm_one]
    have h0 := norm_nonneg (ρ 1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖ρ 1‖ ^ 24 < 1 ^ 24 := pow_lt_pow_left₀ hlt h0 (by decide)
      linarith
    · have : 1 ^ 24 < ‖ρ 1‖ ^ 24 := pow_lt_pow_left₀ hgt zero_le_one (by decide)
      linarith
  have hρ1_eq : ρ 1 = etaMultiplier h h' k := by
    have hlim_rhs : Tendsto (fun z : ℝ ↦
        ((Real.sqrt z : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
          ModularForm.eta (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)))
        (𝓝[>] 0)
        (𝓝 (ρ 1 * Complex.exp ((Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)))) := by
      have hprod_tend : Tendsto (fun z : ℝ ↦
          ∏' n : ℕ, (1 - ModularForm.eta_q n (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))))
          (𝓝[>] 0) (𝓝 1) := by
        have htprod : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
          have h1 := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 (0 : ℂ))
            (g := fun _ : ℕ ↦ (0 : ℂ)) (f := fun (q : ℂ) (n : ℕ) ↦ -q ^ (n + 1))
            (bound := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
            (by
              simpa [pow_succ'] using
                (summable_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_left _)
            (fun n ↦ by simpa using ((continuous_pow (M := ℂ) (n + 1)).tendsto 0).neg)
            (by
              filter_upwards
                [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq n
              rw [norm_neg, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _)
          simpa [sub_eq_add_neg] using h1
        have hq0 : Tendsto (fun z : ℝ ↦
            Complex.exp
              (2 * (Real.pi : ℂ) * Complex.I * (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))))
            (𝓝[>] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have h1 : Tendsto (fun z : ℝ ↦ (2 * Real.pi / (k : ℝ)) * z⁻¹) (𝓝[>] 0) atTop :=
            Tendsto.const_mul_atTop (by positivity [Real.pi_pos]) tendsto_inv_nhdsGT_zero
          refine (Real.tendsto_exp_atBot.comp
            ((tendsto_neg_atTop_atBot.comp h1).congr fun z ↦ by ring)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz)
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ)) =
              ((-(2 * Real.pi / ((k : ℝ) * z)) : ℝ) : ℂ) +
                ((2 * Real.pi * (h' : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; field_simp [hkC, hz0]; ring_nf; rw [Complex.I_sq]; ring
          have hre :
              (2 * (Real.pi : ℂ) * Complex.I *
                (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))).re =
              -(2 * Real.pi / ((k : ℝ) * z)) := by
            rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
          simp only [Function.comp_apply, Complex.norm_exp, hre]
          congr 1; ring
        exact (htprod.comp hq0).congr fun z ↦ by simp [ModularForm.eta_q_eq_pow]
      have hmul_tend := hprod_tend.const_mul
        (ρ 1 * Complex.exp ((Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)))
      rw [mul_one] at hmul_tend
      refine hmul_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzH : (z : ℂ) ∈ H := by simpa [H] using hz
      have hzC0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz)
      have hden_ne : (z : ℂ) ^ (-(1 / 2 : ℂ)) *
          ModularForm.eta (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ)) ≠ 0 :=
        mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hzC0]; exact Complex.exp_ne_zero _)
          (ModularForm.eta_ne_zero (him2 (z : ℂ) hzH))
      have hρz : ModularForm.eta (((h : ℂ) + Complex.I * (z : ℂ)) / (k : ℂ)) =
          ρ 1 * ((z : ℂ) ^ (-(1 / 2 : ℂ)) *
            ModularForm.eta (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))) :=
        (div_eq_iff hden_ne).mp (hρ_const (z : ℂ) hzH)
      have hsqrt_cancel : ((Real.sqrt z : ℝ) : ℂ) * (z : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
        rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (le_of_lt hz), Real.rpow_neg (le_of_lt hz),
          ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hz).ne', Complex.ofReal_one]
      have hq24 : Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
          Function.Periodic.qParam 24 (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) := by
        simp only [Function.Periodic.qParam, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hkC, hzC0]; ring_nf; rw [Complex.I_sq]; ring
      rw [hρz, ModularForm.eta]
      calc _ = (((Real.sqrt z : ℝ) : ℂ) * (z : ℂ) ^ (-(1 / 2 : ℂ))) * ρ 1 *
              (Complex.exp ((Real.pi : ℂ) / (12 * (k : ℂ) * (z : ℂ))) *
                Function.Periodic.qParam 24 (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))) *
              ∏' n : ℕ, (1 - ModularForm.eta_q n (((h' : ℂ) + Complex.I / (z : ℂ)) / (k : ℂ))) := by
            rw [hsqrt_cancel, one_mul, hq24]
        _ = _ := by ring
    have heq := tendsto_nhds_unique hlim_rhs (tendsto_eta_mul_sqrt_exp_atZero hk hcop)
    rw [etaMultiplier_def, ← heq, mul_assoc, ← Complex.exp_add,
      show (Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ) +
        -(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  refine ⟨by rw [← hρ1_eq]; exact hρ1_norm, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.re := hz
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
  have hden_ne : z ^ (-(1 / 2 : ℂ)) *
      ModularForm.eta (((h' : ℂ) + Complex.I / z) / (k : ℂ)) ≠ 0 :=
    mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _)
      (ModularForm.eta_ne_zero (him2 z hz))
  rw [← hρ1_eq, ← hρ_const z hz, mul_assoc]
  exact (div_mul_cancel₀ _ hden_ne).symm

/-- Inverse multiplier relation:
$\varepsilon(h, h', k)^{-1} e^{-\pi i h' / (12 k)} = \overline{G(h, k)}$. -/
theorem inv_etaMultiplier_mul_exp {h h' b' : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hdet : (k : ℤ) * b' - h * h' = 1) :
    (etaMultiplier h h' k)⁻¹ *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) =
      starRingEnd ℂ (etaGaussSum h k) := by
  have hnorm := (eta_transform_and_norm hk hdet).1
  have hinv : (etaMultiplier h h' k)⁻¹ = starRingEnd ℂ (etaMultiplier h h' k) :=
    inv_eq_of_mul_eq_one_left (by rw [Complex.conj_mul', hnorm]; norm_num)
  rw [hinv, etaMultiplier_def, map_mul, mul_assoc]
  have hconj_exp :
      starRingEnd ℂ (Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ))) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : (starRingEnd ℂ) (-(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ)) +
        -(Real.pi : ℂ) * Complex.I * (h' : ℂ) / ((12 * k : ℕ) : ℂ) = 0 := by
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]; ring
    rw [h0, Complex.exp_zero]
  rw [hconj_exp, mul_one]

end TauCeti
