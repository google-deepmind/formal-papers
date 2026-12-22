module

public import PaperLib.Combinatorics.Enumerative.BesselNumber.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Signed Bessel Numbers of the First Kind and Differential Operational Identity

This module develops the signed Bessel numbers of the first kind `PaperLib.Nat.signedBesselFirst`
(OEIS A122850) as the alternating-sign counterpart to the unsigned Bessel numbers of the first
kind `PaperLib.Nat.besselFirst` (OEIS A001497), together with their classical differential
operational identity.

1. **Signed Bessel numbers of the first kind** (`PaperLib.Nat.signedBesselFirst`): Defined for
   `n k : ℕ` by `signedBesselFirst n k := (-1 : ℤ) ^ (n - k) * (besselFirst n k : ℤ)`. We establish
   boundary, diagonal, and column-`1` evaluations, support characterization, absolute-value
   recovery, explicit rows for `0 ≤ n ≤ 4`, the exact division-free factorial identity and
   characteristic-zero field quotient formula
   `b(n, k) = (-1)^(n - k) * (2n - k - 1)! / (2^(n - k) * (k - 1)! * (n - k)!)` for `1 ≤ k ≤ n`,
   and the unconditional signed triangular recurrence
   `b(n + 1, k + 1) = b(n, k) + (k + 1 - 2n) * b(n, k + 1)`.
2. **Differential operational identity** (`PaperLib.BesselNumber.invMulDeriv`,
   `PaperLib.BesselNumber.iter_invMulDeriv_eq_sum_signedBesselFirst`): Over any nontrivially normed
   field `𝕜` and normed `𝕜`-vector space `F`, the operator `(x⁻¹ D) g x := x⁻¹ • deriv g x`
   satisfies
   `(x⁻¹ D)^n f x = ∑ k ∈ Finset.range (n + 1), b(n, k) • (x ^ (k - 2n) • iteratedDeriv k f x)`
   whenever `x ≠ 0` and `f` is `C^n` at `x`, together with its scalar specialization for
   `f : 𝕜 → 𝕜`.

## Main definitions

- `PaperLib.Nat.signedBesselFirst`: signed Bessel numbers of the first kind (OEIS A122850).
- `PaperLib.BesselNumber.invMulDeriv`: differential operator `(x⁻¹ D) g x := x⁻¹ • deriv g x`.

## Main results

- `PaperLib.Nat.signedBesselFirst_zero_zero`, `PaperLib.Nat.signedBesselFirst_zero_succ`,
  `PaperLib.Nat.signedBesselFirst_succ_zero`, `PaperLib.Nat.signedBesselFirst_eq_zero_of_lt`,
  `PaperLib.Nat.signedBesselFirst_self`, `PaperLib.Nat.signedBesselFirst_succ_one`,
  `PaperLib.Nat.signedBesselFirst_ne_zero_iff`, `PaperLib.Nat.abs_signedBesselFirst`,
  `PaperLib.Nat.signedBesselFirst_row_zero` through `PaperLib.Nat.signedBesselFirst_row_four`:
  boundary values, support, magnitude recovery, and initial rows.
- `PaperLib.Nat.two_pow_mul_factorial_mul_factorial_mul_signedBesselFirst`,
  `PaperLib.Nat.signedBesselFirst_eq_factorial_div`: factorial identity and explicit field quotient
  formula.
- `PaperLib.Nat.signedBesselFirst_succ_succ`, `PaperLib.Nat.signedBesselFirst_succ_left`: signed
  triangular recurrences.
- `PaperLib.BesselNumber.iter_invMulDeriv_eq_sum_signedBesselFirst`,
  `PaperLib.BesselNumber.iter_invMulDeriv_eq_sum_signedBesselFirst_scalar`: differential
  operational identity `(x⁻¹ D)^n = ∑_{k=0}^n b(n, k) x^{k - 2n} D^k`.

## References

- H. Han and S. Seo, *Combinatorial proofs of inverse relations and log-concavity for Bessel
  numbers*, European J. Combin. **29** (2008), 1544–1554, DOI `10.1016/j.ejc.2007.12.002`.
- H. L. Krall and O. Frink, *A New Class of Orthogonal Polynomials: The Bessel Polynomials*,
  Trans. Amer. Math. Soc. **65** (1949), 100–115, DOI `10.1090/s0002-9947-1949-0028473-1`.
- J. Y. Choi and J. D. H. Smith, *On the unimodality and combinatorics of Bessel numbers*,
  Discrete Math. **264** (2003), 45–53, DOI `10.1016/s0012-365x(02)00549-6`.
- E. Grosswald, *Bessel Polynomials*, Lecture Notes in Math. **698**, Springer, 1978,
  ISBN `9783540091042`, DOI `10.1007/bfb0063135`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, 1974,
  ISBN `9789401021982`, DOI `10.1007/978-94-010-2196-8`.
* Abdelhay Benmoussa, *A New Identity Linking Bernoulli Numbers, Stirling Numbers of the First
  Kind, and Bessel Numbers of the First Kind*, arXiv:2505.22819 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib.Nat

open _root_.Nat

/-! ### Signed Bessel numbers of the first kind (OEIS A122850) -/

/-- The signed Bessel number of the first kind `b(n, k) = (-1)^(n - k) * B(n, k)` (OEIS A122850),
built from the unsigned Bessel number of the first kind `PaperLib.Nat.besselFirst`. It satisfies
`b(0, 0) = 1`, `b(n, 0) = 0` for `n ≥ 1`, `b(n, k) = 0` for `n < k`, and
`b(n, k) = (-1)^(n - k) * (2n - k - 1)! / (2^(n - k) * (k - 1)! * (n - k)!)` for `1 ≤ k ≤ n`. -/
@[expose] def signedBesselFirst (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (besselFirst n k : ℤ)

/-- Definitional unfolding lemma for `PaperLib.Nat.signedBesselFirst`. -/
theorem signedBesselFirst_def (n k : ℕ) :
    signedBesselFirst n k = (-1 : ℤ) ^ (n - k) * (besselFirst n k : ℤ) :=
  rfl

/-- Origin value `b(0, 0) = 1`. -/
@[simp, grind =]
theorem signedBesselFirst_zero_zero : signedBesselFirst 0 0 = 1 :=
  rfl

/-- Top-row vanishing `b(0, k + 1) = 0` for every `k : ℕ`. -/
@[simp, grind =]
theorem signedBesselFirst_zero_succ (k : ℕ) : signedBesselFirst 0 (k + 1) = 0 := by
  simp [signedBesselFirst_def]

/-- Left-column vanishing `b(n + 1, 0) = 0` for every `n : ℕ`. -/
@[simp, grind =]
theorem signedBesselFirst_succ_zero (n : ℕ) : signedBesselFirst (n + 1) 0 = 0 := by
  simp [signedBesselFirst_def]

/-- Above-diagonal vanishing `b(n, k) = 0` whenever `n < k`. -/
theorem signedBesselFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) : signedBesselFirst n k = 0 := by
  simp [signedBesselFirst_def, besselFirst_eq_zero_of_lt h]

/-- Main-diagonal evaluation `b(n, n) = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem signedBesselFirst_self (n : ℕ) : signedBesselFirst n n = 1 := by
  simp [signedBesselFirst_def]

/-- Column-`1` evaluation `b(n + 1, 1) = (-1)^n * (2n - 1)‼` for every `n : ℕ`. -/
theorem signedBesselFirst_succ_one (n : ℕ) :
    signedBesselFirst (n + 1) 1 = (-1 : ℤ) ^ n * ((2 * n - 1)‼ : ℤ) := by
  rw [signedBesselFirst_def, Nat.add_sub_cancel, besselFirst_succ_one]

/-- Nonvanishing characterization for `PaperLib.Nat.signedBesselFirst`:
`b(n, k) ≠ 0 ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n)`. -/
theorem signedBesselFirst_ne_zero_iff {n k : ℕ} :
    signedBesselFirst n k ≠ 0 ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  rw [signedBesselFirst_def, mul_ne_zero_iff]
  have hpow : (-1 : ℤ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by decide)
  rw [and_iff_right hpow, Int.natCast_ne_zero, ← Nat.pos_iff_ne_zero, besselFirst_pos_iff]

/-- Magnitude recovery: `(signedBesselFirst n k).natAbs = besselFirst n k`. -/
@[simp, grind =]
theorem abs_signedBesselFirst (n k : ℕ) : (signedBesselFirst n k).natAbs = besselFirst n k := by
  rw [signedBesselFirst_def, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]

/-- Exact division-free integer factorial identity for signed Bessel numbers of the first kind:
for `1 ≤ k ≤ n`,
`2^(n - k) * (k - 1)! * (n - k)! * b(n, k) = (-1)^(n - k) * (2n - k - 1)!`. -/
theorem two_pow_mul_factorial_mul_factorial_mul_signedBesselFirst {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (2 : ℤ) ^ (n - k) * ((k - 1).factorial : ℤ) * ((n - k).factorial : ℤ) *
        signedBesselFirst n k =
      (-1 : ℤ) ^ (n - k) * ((2 * n - k - 1).factorial : ℤ) := by
  have hnat :
      ((2 ^ (n - k) * (n - k).factorial * (k - 1).factorial * besselFirst n k : ℕ) : ℤ) =
        ((2 * n - k - 1).factorial : ℤ) :=
    congrArg Nat.cast (two_pow_mul_factorial_mul_factorial_mul_besselFirst hk1 hkn)
  push_cast at hnat
  rw [signedBesselFirst_def]
  calc
    (2 : ℤ) ^ (n - k) * ((k - 1)! : ℤ) * ((n - k)! : ℤ) *
        ((-1 : ℤ) ^ (n - k) * (besselFirst n k : ℤ))
      = (-1 : ℤ) ^ (n - k) *
          ((2 : ℤ) ^ (n - k) * ((n - k)! : ℤ) * ((k - 1)! : ℤ) * (besselFirst n k : ℤ)) := by
            ring
    _ = (-1 : ℤ) ^ (n - k) * ((2 * n - k - 1)! : ℤ) := by rw [hnat]

/-- Explicit factorial quotient formula for `PaperLib.Nat.signedBesselFirst` over any field `K` of
characteristic zero: whenever `1 ≤ k ≤ n`,
`b(n, k) = (-1)^(n - k) * (2n - k - 1)! / (2^(n - k) * (k - 1)! * (n - k)!)`. -/
theorem signedBesselFirst_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (signedBesselFirst n k : K) =
      (-1 : K) ^ (n - k) * ((2 * n - k - 1).factorial : K) /
        ((2 : K) ^ (n - k) * ((k - 1).factorial : K) * ((n - k).factorial : K)) := by
  have hden :
      (2 : K) ^ (n - k) * ((k - 1).factorial : K) * ((n - k).factorial : K) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_) ?_ <;>
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hint := congrArg (Int.cast (R := K))
    (two_pow_mul_factorial_mul_factorial_mul_signedBesselFirst hk1 hkn)
  push_cast at hint
  rw [eq_div_iff hden, mul_comm]
  exact hint

/-- Unconditional signed triangular recurrence for `PaperLib.Nat.signedBesselFirst`, valid for all
`n k : ℕ`: `b(n + 1, k + 1) = b(n, k) + (k + 1 - 2n) * b(n, k + 1)`. -/
theorem signedBesselFirst_succ_succ (n k : ℕ) :
    signedBesselFirst (n + 1) (k + 1) =
      signedBesselFirst n k + ((k + 1 : ℤ) - 2 * (n : ℤ)) * signedBesselFirst n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [signedBesselFirst_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      signedBesselFirst_eq_zero_of_lt hlt,
      signedBesselFirst_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
    ring
  · rw [signedBesselFirst_self, signedBesselFirst_self,
      signedBesselFirst_eq_zero_of_lt n.lt_succ_self]
    ring
  · have hstep := cast_besselFirst_succ_succ n k
    have hpow : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    simp only [signedBesselFirst_def, Nat.succ_sub_succ_eq_sub, hstep]
    rw [mul_add, ← mul_assoc, mul_comm ((-1 : ℤ) ^ (n - k)) (2 * (n : ℤ) - 1 - k), mul_assoc,
      hpow]
    ring

/-- One-indexed signed triangular recurrence valid for all `n : ℕ` and `1 ≤ k`:
`b(n + 1, k) = b(n, k - 1) + (k - 2n) * b(n, k)`. -/
theorem signedBesselFirst_succ_left {n k : ℕ} (hk1 : 1 ≤ k) :
    signedBesselFirst (n + 1) k =
      signedBesselFirst n (k - 1) + ((k : ℤ) - 2 * (n : ℤ)) * signedBesselFirst n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simpa [Nat.add_sub_cancel] using signedBesselFirst_succ_succ n j

/-- Row `0` of the signed Bessel triangle of the first kind (OEIS A122850): `[1]`. -/
theorem signedBesselFirst_row_zero : (List.range 1).map (signedBesselFirst 0) = [1] := by
  decide

/-- Row `1` of the signed Bessel triangle of the first kind (OEIS A122850): `[0, 1]`. -/
theorem signedBesselFirst_row_one : (List.range 2).map (signedBesselFirst 1) = [0, 1] := by
  decide

/-- Row `2` of the signed Bessel triangle of the first kind (OEIS A122850): `[0, -1, 1]`. -/
theorem signedBesselFirst_row_two : (List.range 3).map (signedBesselFirst 2) = [0, -1, 1] := by
  decide

/-- Row `3` of the signed Bessel triangle of the first kind (OEIS A122850): `[0, 3, -3, 1]`. -/
theorem signedBesselFirst_row_three :
    (List.range 4).map (signedBesselFirst 3) = [0, 3, -3, 1] := by
  decide

/-- Row `4` of the signed Bessel triangle of the first kind (OEIS A122850):
`[0, -15, 15, -6, 1]`. -/
theorem signedBesselFirst_row_four :
    (List.range 5).map (signedBesselFirst 4) = [0, -15, 15, -6, 1] := by
  decide

end PaperLib.Nat

/-! ### Differential operational identity `(x⁻¹ D)^n = ∑ b(n, k) x^{k - 2n} D^k` -/

namespace PaperLib.BesselNumber

/-- The differential operator `(x⁻¹ D)` acting on functions `g : 𝕜 → F` over a nontrivially
normed field `𝕜` and a normed `𝕜`-vector space `F`, sending `g` to `fun x ↦ x⁻¹ • deriv g x`. -/
noncomputable def invMulDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (g : 𝕜 → F) (x : 𝕜) : F :=
  x⁻¹ • deriv g x

/-- Definitional unfolding lemma for `PaperLib.BesselNumber.invMulDeriv`. -/
theorem invMulDeriv_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (g : 𝕜 → F) :
    invMulDeriv g = fun x ↦ x⁻¹ • deriv g x := by
  rfl

/-- Pointwise evaluation of `PaperLib.BesselNumber.invMulDeriv`. -/
@[simp, grind =]
theorem invMulDeriv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (g : 𝕜 → F) (x : 𝕜) :
    invMulDeriv g x = x⁻¹ • deriv g x := by
  rfl

private lemma zpow_inv_mul_sub_one {𝕜 : Type*} [Field 𝕜] {x : 𝕜} (hx : x ≠ 0) (m : ℤ) :
    x⁻¹ * x ^ (m - 1) = x ^ (m - 2) := by
  rw [← zpow_neg_one, ← zpow_add₀ hx]
  congr 1
  ring

private lemma zpow_inv_mul {𝕜 : Type*} [Field 𝕜] {x : 𝕜} (hx : x ≠ 0) (m : ℤ) :
    x⁻¹ * x ^ m = x ^ (m - 1) := by
  rw [← zpow_neg_one, ← zpow_add₀ hx]
  congr 1
  ring

/-- Classical differential operational identity for signed Bessel numbers of the first kind:
for every `n : ℕ`, every `x ≠ 0` in a nontrivially normed field `𝕜`, and every function `f : 𝕜 → F`
that is `C^n` at `x`,
`(x⁻¹ D)^n f(x) = ∑_{k=0}^n b(n, k) x^{k - 2n} D^k f(x)`. -/
theorem iter_invMulDeriv_eq_sum_signedBesselFirst {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} :
    ∀ (n : ℕ) {x : 𝕜}, x ≠ 0 → ContDiffAt 𝕜 n f x →
      invMulDeriv^[n] f x =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.signedBesselFirst n k : 𝕜) •
            (x ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv k f x)
  | 0, x, _, _ => by
      simp
  | n + 1, x, hx, hf => by
      have hne_nhds : ∀ᶠ y in nhds x, y ≠ 0 := isOpen_ne.mem_nhds hx
      have hcd_nhds : ∀ᶠ y in nhds x, ContDiffAt 𝕜 (n : ℕ) f y := by
        have hf_n : ContDiffAt 𝕜 (n : ℕ) f x :=
          hf.of_le (by exact_mod_cast Nat.le_succ n)
        exact hf_n.eventually (by simp)
      have hev : invMulDeriv^[n] f =ᶠ[nhds x]
          fun y ↦ ∑ k ∈ Finset.range (n + 1),
            (Nat.signedBesselFirst n k : 𝕜) •
              (y ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv k f y) := by
        filter_upwards [hne_nhds, hcd_nhds] with y hy hfy
        exact iter_invMulDeriv_eq_sum_signedBesselFirst n hy hfy
      have hterm_deriv : ∀ k ∈ Finset.range (n + 1),
          HasDerivAt
            (fun y : 𝕜 ↦ (Nat.signedBesselFirst n k : 𝕜) •
              (y ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv k f y))
            ((Nat.signedBesselFirst n k : 𝕜) •
              ((((k : ℤ) - 2 * (n : ℤ) : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1)) •
                iteratedDeriv k f x +
                x ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv (k + 1) f x)) x := by
        intro k hk
        have hkn : k < n + 1 := Finset.mem_range.mp hk
        have hpow : HasDerivAt (fun y : 𝕜 ↦ y ^ ((k : ℤ) - 2 * (n : ℤ)))
            (((k : ℤ) - 2 * (n : ℤ) : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1)) x := by
          simpa using hasDerivAt_zpow ((k : ℤ) - 2 * (n : ℤ)) x (Or.inl hx)
        have hdiff : DifferentiableAt 𝕜 (iteratedDeriv k f) x := by
          rw [iteratedDeriv_eq_equiv_comp]
          exact ((ContinuousMultilinearMap.piFieldEquiv 𝕜 (Fin k) F).symm.differentiableAt).comp x
            (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast hkn))
        have hiter : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
          rw [iteratedDeriv_succ]
          exact hdiff.hasDerivAt
        have hprod := (hpow.smul hiter).const_smul (Nat.signedBesselFirst n k : 𝕜)
        simpa [Pi.smul_def, add_comm] using hprod
      have hsum_deriv :
          deriv (invMulDeriv^[n] f) x =
            ∑ k ∈ Finset.range (n + 1),
              (Nat.signedBesselFirst n k : 𝕜) •
                ((((k : ℤ) - 2 * (n : ℤ) : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1)) •
                  iteratedDeriv k f x +
                  x ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv (k + 1) f x) := by
        rw [hev.deriv_eq]
        exact (HasDerivAt.fun_sum hterm_deriv).deriv
      rw [Function.iterate_succ_apply', invMulDeriv_apply, hsum_deriv, Finset.smul_sum]
      have hsplit :
          ∑ k ∈ Finset.range (n + 1),
              x⁻¹ • ((Nat.signedBesselFirst n k : 𝕜) •
                ((((k : ℤ) - 2 * (n : ℤ) : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1)) •
                  iteratedDeriv k f x +
                  x ^ ((k : ℤ) - 2 * (n : ℤ)) • iteratedDeriv (k + 1) f x)) =
            (∑ k ∈ Finset.range (n + 1),
              (((k : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n k : 𝕜) •
                (x ^ ((k : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) • iteratedDeriv k f x)) +
            (∑ k ∈ Finset.range (n + 1),
              (Nat.signedBesselFirst n k : 𝕜) •
                (x ^ (((k + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) •
                  iteratedDeriv (k + 1) f x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_add, smul_add]
        congr 1
        · rw [smul_smul, smul_smul, smul_smul]
          congr 1
          have hexp : ((k : ℤ) - 2 * (n : ℤ)) - 2 = (k : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) := by
            push_cast
            ring
          calc
            x⁻¹ * (Nat.signedBesselFirst n k : 𝕜) *
                ((((k : ℤ) - 2 * (n : ℤ) : 𝕜)) * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1))
              = ((Nat.signedBesselFirst n k : 𝕜) * (((k : ℤ) - 2 * (n : ℤ) : 𝕜))) *
                  (x⁻¹ * x ^ ((k : ℤ) - 2 * (n : ℤ) - 1)) := by ring
            _ = (((k : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n k : 𝕜) *
                  x ^ ((k : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) := by
                rw [zpow_inv_mul_sub_one hx, hexp]
                push_cast
                ring
        · rw [smul_smul, smul_smul, smul_smul]
          congr 1
          have hexp : ((k : ℤ) - 2 * (n : ℤ)) - 1 =
              ((k + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) := by
            push_cast
            ring
          calc
            x⁻¹ * (Nat.signedBesselFirst n k : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ))
              = (Nat.signedBesselFirst n k : 𝕜) * (x⁻¹ * x ^ ((k : ℤ) - 2 * (n : ℤ))) := by ring
            _ = (Nat.signedBesselFirst n k : 𝕜) *
                  x ^ (((k + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) := by
                rw [zpow_inv_mul hx, hexp]
      rw [hsplit]
      have hshift :
          (∑ k ∈ Finset.range (n + 1),
              (((k : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n k : 𝕜) •
                (x ^ ((k : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) • iteratedDeriv k f x)) =
            ∑ k ∈ Finset.range (n + 1),
              ((((k + 1 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n (k + 1) : 𝕜) •
                (x ^ (((k + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) •
                  iteratedDeriv (k + 1) f x) := by
        have hbot : (((0 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n 0 = 0 := by
          cases n <;> simp
        have htop :
            ((((n + 1 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n (n + 1) : ℤ) = 0 := by
          rw [Nat.signedBesselFirst_eq_zero_of_lt n.lt_succ_self, mul_zero]
        have hbotK :
            ((((0 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n 0 : 𝕜) = 0 := by
          simpa using congrArg (Int.cast (R := 𝕜)) hbot
        have htopK :
            ((((n + 1 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n (n + 1) : 𝕜) = 0 := by
          simpa using congrArg (Int.cast (R := 𝕜)) htop
        rw [← add_zero (∑ k ∈ Finset.range (n + 1), _),
          ← show ((((n + 1 : ℕ) : ℤ) - 2 * (n : ℤ)) * Nat.signedBesselFirst n (n + 1) : 𝕜) •
              (x ^ (((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) •
                iteratedDeriv (n + 1) f x) = 0 by rw [htopK, zero_smul],
          ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
        rw [hbotK, zero_smul, add_zero]
      rw [hshift, add_comm, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.signedBesselFirst_succ_zero, Int.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, Nat.signedBesselFirst_succ_succ n k]
      push_cast
      rfl

/-- Scalar specialization of the differential operational identity for functions `f : 𝕜 → 𝕜`
over any nontrivially normed field `𝕜`: for `x ≠ 0` and `ContDiffAt 𝕜 n f x`,
`(fun g y ↦ y⁻¹ * deriv g y)^[n] f x =
  ∑ k ∈ Finset.range (n + 1), b(n, k) * x ^ (k - 2n) * iteratedDeriv k f x`. -/
theorem iter_invMulDeriv_eq_sum_signedBesselFirst_scalar {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) (n : ℕ) (hf : ContDiffAt 𝕜 n f x) :
    (fun g y ↦ y⁻¹ * deriv g y)^[n] f x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n k : 𝕜) * x ^ ((k : ℤ) - 2 * (n : ℤ)) * iteratedDeriv k f x := by
  have hop : (fun g : 𝕜 → 𝕜 ↦ fun y ↦ y⁻¹ * deriv g y) = invMulDeriv := by
    funext g y
    simp [invMulDeriv_apply]
  rw [hop, iter_invMulDeriv_eq_sum_signedBesselFirst n hx hf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [smul_eq_mul, mul_assoc]

end PaperLib.BesselNumber

end
