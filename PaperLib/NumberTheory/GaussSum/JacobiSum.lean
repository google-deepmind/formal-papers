module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.GaussSum.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Multiplicative-Character Jacobi Sums, Weil Norms, and Binomial Residue Congruences

This module extends Mathlib's `jacobiSum` (`Mathlib.NumberTheory.JacobiSum.Basic`),
`FiniteField.sum_pow_of_ne_zero` (`Mathlib.FieldTheory.Finite.Basic`), and Layer 2's
`TauCeti.NumberTheory.JacobiSum.Basic` and `TauCeti.NumberTheory.GaussSum.Basic` with Galois and
ring-equivalence equivariance, punctured and `ZMod` interval summation reductions, symmetric
degenerate evaluations, unconditional $S_3$ anharmonic Möbius reflection/twist identities over
finite fields, complex conjugation and Weil archimedean norm bounds, general two-term binomial
power-sum evaluations over finite fields, and rising Pochhammer (`ascPochhammer`) residue-reduction
congruences modulo split primes.

## Main declarations

- `MulChar.ringEquiv_map_jacobiSum`, `MulChar.algEquiv_map_jacobiSum`: compatibility of `jacobiSum`
  with ring equivalences and algebra equivalences (Galois automorphisms).
- `MulChar.jacobiSum_eq_sum_erase_zero`, `MulChar.jacobiSum_zmod_eq_sum_Ico`,
  `MulChar.jacobiSum_zmod_prime_eq_sum_Ico`, `MulChar.jacobiSum_zmod_eq_sum_Ico_two`:
  punctured-domain and $\{1, \dots, n - 1\}$ / $\{2, \dots, n - 1\}$ summation formulas over
  nontrivial finite commutative rings and `ZMod n`.
- `MulChar.jacobiSum_nontrivial_one`, `MulChar.jacobiSum_inv_nontrivial`,
  `MulChar.jacobiSum_of_mul_eq_one`, `MulChar.jacobiSum_eq_mul_inv_right`,
  `MulChar.jacobiSum_eq_mul_inv_left`, `MulChar.jacobiSum_eq_mul_swap_inv_right`,
  `MulChar.jacobiSum_eq_mul_swap_inv_left`: symmetric degenerate evaluations and unconditional
  $S_3$ anharmonic Möbius reflection/twist identities over finite fields.
- `MulChar.jacobiSum_eq_gaussSum_mul_div`, `MulChar.jacobiSum_complex_eq_gaussSum_mul_div`,
  `MulChar.star_jacobiSum`, `MulChar.jacobiSum_mul_star`, `MulChar.normSq_jacobiSum`,
  `MulChar.norm_jacobiSum`, `MulChar.jacobiSum_ne_zero`, `MulChar.norm_jacobiSum_of_mul_eq_one`,
  `MulChar.norm_jacobiSum_le_sqrt_card`: Gauss-sum ratio formulas, complex conjugation, Weil
  archimedean norm $|J(\chi_1, \chi_2)| = \sqrt{|F|}$, and the uniform degenerate norm bound
  $|J(\chi_1, \chi_2)| \le \sqrt{|F|}$.
- `FiniteField.sum_pow_mul_one_sub_pow_eq_zero`,
  `FiniteField.sum_pow_mul_one_sub_pow_of_lt`,
  `FiniteField.sum_pow_mul_one_sub_pow_of_add_eq`: general two-term binomial power-sum evaluations
  $\sum_{x \in F} x^A (1 - x)^B$ over finite fields in the vanishing, unified single-hit binomial,
  and complementary-exponent regimes.
- `ZMod.factorial_ne_zero_of_lt`, `ZMod.neg_one_pow_mul_choose_eq_ascPochhammer_div_factorial`,
  `ZMod.neg_one_pow_mul_choose_of_sub_one`, `ZMod.natCast_ne_zero_of_dvd_sub_one`,
  `ZMod.natCast_sub_one_div_mul`, `ZMod.neg_one_pow_mul_choose_sub_one_div_mul`,
  `MulChar.map_jacobiSum_eq_sum_pow_mul_one_sub_pow`,
  `MulChar.map_jacobiSum_eq_zero_of_add_lt`, `MulChar.map_jacobiSum_eq_neg_choose`,
  `MulChar.map_jacobiSum_zmod_eq_neg_ascPochhammer_div_factorial`: rising Pochhammer congruences in
  `ZMod p` and residue-reduction bridges for `jacobiSum`.
-/

@[expose] public section

open Finset

/-!
### Functoriality and punctured-domain reductions for Jacobi sums
-/

section FunctorialityAndPuncturedSums

namespace MulChar

variable {R S T : Type*} [CommRing R] [Fintype R] [CommRing S] [CommRing T]

/-- Ring equivalences commute with `jacobiSum` by post-composing both multiplicative characters
along `e.toRingHom`. -/
@[simp, grind =]
theorem ringEquiv_map_jacobiSum (e : S ≃+* T) (χ₁ χ₂ : MulChar R S) :
    e (jacobiSum χ₁ χ₂) =
      jacobiSum (χ₁.ringHomComp e.toRingHom) (χ₂.ringHomComp e.toRingHom) :=
  (jacobiSum_ringHomComp χ₁ χ₂ e.toRingHom).symm

/-- Algebra equivalences (in particular Galois automorphisms of cyclotomic extensions) act on
`jacobiSum` by post-composing both multiplicative characters along `σ.toRingHom`. -/
@[simp, grind =]
theorem algEquiv_map_jacobiSum {A : Type*} [CommSemiring A] [Algebra A S] [Algebra A T]
    (σ : S ≃ₐ[A] T) (χ₁ χ₂ : MulChar R S) :
    σ (jacobiSum χ₁ χ₂) =
      jacobiSum (χ₁.ringHomComp σ.toRingHom) (χ₂.ringHomComp σ.toRingHom) :=
  (jacobiSum_ringHomComp χ₁ χ₂ σ.toRingHom).symm

/-- Over a nontrivial finite commutative ring `R`, the `x = 0` term vanishes in `jacobiSum`, so
`jacobiSum χ₁ χ₂` equals the sum over `Finset.univ.erase 0`. -/
theorem jacobiSum_eq_sum_erase_zero [Nontrivial R] [DecidableEq R] (χ₁ χ₂ : MulChar R S) :
    jacobiSum χ₁ χ₂ = ∑ x ∈ univ.erase 0, χ₁ x * χ₂ (1 - x) := by
  rw [jacobiSum, ← sum_erase_add _ _ (mem_univ (0 : R)), χ₁.map_zero, zero_mul, add_zero]

/-- Over `ZMod n` for `n ≥ 2`, `jacobiSum χ₁ χ₂` equals the sum over `k ∈ Finset.Ico 1 n`. -/
theorem jacobiSum_zmod_eq_sum_Ico {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (χ₁ χ₂ : MulChar (ZMod n) S) :
    jacobiSum χ₁ χ₂ = ∑ k ∈ Ico 1 n, χ₁ (k : ZMod n) * χ₂ (1 - (k : ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hbij : ∑ k ∈ range n, χ₁ (k : ZMod n) * χ₂ (1 - (k : ZMod n)) = jacobiSum χ₁ χ₂ := by
    rw [jacobiSum]
    refine sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun z _ ↦ ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
      (fun _ _ ↦ rfl)
    rw [mem_range] at hk₁ hk₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
  have hrange : range n = insert 0 (Ico 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [← hbij, hrange, sum_insert (by simp), Nat.cast_zero, χ₁.map_zero, zero_mul, zero_add]

/-- Over `ZMod p` for a prime `p`, `jacobiSum χ₁ χ₂` equals
`∑ k ∈ Finset.Ico 1 p, χ₁ (k : ZMod p) * χ₂ (1 - (k : ZMod p))`. -/
theorem jacobiSum_zmod_prime_eq_sum_Ico {p : ℕ} [hp : Fact p.Prime]
    (χ₁ χ₂ : MulChar (ZMod p) S) :
    jacobiSum χ₁ χ₂ = ∑ k ∈ Ico 1 p, χ₁ (k : ZMod p) * χ₂ (1 - (k : ZMod p)) :=
  jacobiSum_zmod_eq_sum_Ico hp.out.two_le χ₁ χ₂

/-- Over `ZMod n` for `n ≥ 2`, both the `k = 0` and `k = 1` terms vanish in `jacobiSum`, so
`jacobiSum χ₁ χ₂` equals the sum over `k ∈ Finset.Ico 2 n`. -/
theorem jacobiSum_zmod_eq_sum_Ico_two {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (χ₁ χ₂ : MulChar (ZMod n) S) :
    jacobiSum χ₁ χ₂ = ∑ k ∈ Ico 2 n, χ₁ (k : ZMod n) * χ₂ (1 - (k : ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hIco : Ico 1 n = insert 1 (Ico 2 n) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  rw [jacobiSum_zmod_eq_sum_Ico hn χ₁ χ₂, hIco, sum_insert (by simp), Nat.cast_one, sub_self,
    χ₂.map_zero, mul_zero, zero_add]

end MulChar

end FunctorialityAndPuncturedSums

/-!
### Symmetric degenerate evaluations and $S_3$ Möbius reflection identities
-/

section FiniteFieldSymmetries

namespace MulChar

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- If `χ` is a nontrivial multiplicative character on a finite field `F` with values in an
integral domain `R`, then `J(χ, 1) = -1`. -/
@[simp, grind =]
theorem jacobiSum_nontrivial_one [IsDomain R] {χ : MulChar F R} (hχ : χ ≠ 1) :
    jacobiSum χ 1 = -1 := by
  rw [jacobiSum_comm, jacobiSum_one_nontrivial hχ]

/-- If `χ` is a nontrivial multiplicative character on a finite field `F` with values in an
integral domain `R`, then `J(χ⁻¹, χ) = -χ(-1)`. -/
@[simp, grind =]
theorem jacobiSum_inv_nontrivial [IsDomain R] {χ : MulChar F R} (hχ : χ ≠ 1) :
    jacobiSum χ⁻¹ χ = -χ (-1) := by
  rw [jacobiSum_comm, jacobiSum_nontrivial_inv hχ]

/-- If `χ₁` and `χ₂` are multiplicative characters on a finite field `F` with values in an
integral domain `R` such that `χ₁ * χ₂ = 1` and `χ₁ ≠ 1`, then `J(χ₁, χ₂) = -χ₁(-1)`. -/
theorem jacobiSum_of_mul_eq_one [IsDomain R] {χ₁ χ₂ : MulChar F R} (hmul : χ₁ * χ₂ = 1)
    (hχ₁ : χ₁ ≠ 1) :
    jacobiSum χ₁ χ₂ = -χ₁ (-1) := by
  rw [eq_inv_of_mul_eq_one_right hmul, jacobiSum_nontrivial_inv hχ₁]

private lemma mobiusInv_mem_sdiff [DecidableEq F] {x : F}
    (hx : x ∈ univ \ ({0, 1} : Finset F)) :
    x / (x - 1) ∈ univ \ ({0, 1} : Finset F) := by
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hx ⊢
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2
  refine ⟨div_ne_zero hx.1 hx1, ?_⟩
  rw [div_eq_one_iff_eq hx1]
  intro h
  exact zero_ne_one (by linear_combination -h : (0 : F) = 1)

private lemma mobiusInv_involutive [DecidableEq F] {x : F}
    (hx : x ∈ univ \ ({0, 1} : Finset F)) :
    (x / (x - 1)) / (x / (x - 1) - 1) = x := by
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2
  field_simp
  ring

/-- First unconditional Möbius reflection/twist identity over a finite field `F`: for arbitrary
multiplicative characters `χ₁, χ₂ : MulChar F R` into a commutative ring `R`,
`J(χ₁, χ₂) = χ₁(-1) * J(χ₁, (χ₁ * χ₂)⁻¹)`. -/
theorem jacobiSum_eq_mul_inv_right (χ₁ χ₂ : MulChar F R) :
    jacobiSum χ₁ χ₂ = χ₁ (-1) * jacobiSum χ₁ (χ₁ * χ₂)⁻¹ := by
  classical
  rw [jacobiSum_eq_sum_sdiff, jacobiSum_eq_sum_sdiff, mul_sum]
  refine sum_bij' (fun x _ ↦ x / (x - 1)) (fun y _ ↦ y / (y - 1))
    (fun x hx ↦ mobiusInv_mem_sdiff hx) (fun y hy ↦ mobiusInv_mem_sdiff hy)
    (fun x hx ↦ mobiusInv_involutive hx) (fun y hy ↦ mobiusInv_involutive hy) (fun x hx ↦ ?_)
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.2)
  have hsub : (1 - x / (x - 1))⁻¹ = 1 - x := by
    have h1 : 1 - x / (x - 1) = (-1 : F) / (x - 1) := by
      field_simp
      ring
    rw [h1, inv_div]
    field_simp
    ring
  have hx_decomp : x / (x - 1) = x * (-1 : F) * (1 - x)⁻¹ := by
    field_simp
    ring
  rw [MulChar.inv_apply', hsub, hx_decomp, map_mul, map_mul, ← MulChar.inv_apply',
    MulChar.mul_apply]
  have hsq : χ₁ (-1) * χ₁ (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, MulChar.map_one]
  have hinv : χ₁⁻¹ (1 - x) * χ₁ (1 - x) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply h1x_ne.isUnit]
  calc χ₁ x * χ₂ (1 - x)
    _ = (χ₁ (-1) * χ₁ (-1)) * (χ₁⁻¹ (1 - x) * χ₁ (1 - x)) * (χ₁ x * χ₂ (1 - x)) := by
          rw [hsq, hinv, one_mul, one_mul]
    _ = χ₁ (-1) * (χ₁ x * χ₁ (-1) * χ₁⁻¹ (1 - x) * (χ₁ (1 - x) * χ₂ (1 - x))) := by ring

/-- Second unconditional Möbius reflection/twist identity over a finite field `F`: for arbitrary
multiplicative characters `χ₁, χ₂ : MulChar F R` into a commutative ring `R`,
`J(χ₁, χ₂) = χ₂(-1) * J((χ₁ * χ₂)⁻¹, χ₂)`. -/
theorem jacobiSum_eq_mul_inv_left (χ₁ χ₂ : MulChar F R) :
    jacobiSum χ₁ χ₂ = χ₂ (-1) * jacobiSum (χ₁ * χ₂)⁻¹ χ₂ := by
  rw [jacobiSum_comm χ₁ χ₂, jacobiSum_eq_mul_inv_right χ₂ χ₁, mul_comm χ₂ χ₁,
    jacobiSum_comm χ₂ (χ₁ * χ₂)⁻¹]

/-- Swapped first unconditional Möbius reflection/twist identity over a finite field `F`: for
arbitrary multiplicative characters `χ₁, χ₂ : MulChar F R` into a commutative ring `R`,
`J(χ₁, χ₂) = χ₁(-1) * J((χ₁ * χ₂)⁻¹, χ₁)`. -/
theorem jacobiSum_eq_mul_swap_inv_right (χ₁ χ₂ : MulChar F R) :
    jacobiSum χ₁ χ₂ = χ₁ (-1) * jacobiSum (χ₁ * χ₂)⁻¹ χ₁ := by
  rw [jacobiSum_eq_mul_inv_right, jacobiSum_comm]

/-- Swapped second unconditional Möbius reflection/twist identity over a finite field `F`: for
arbitrary multiplicative characters `χ₁, χ₂ : MulChar F R` into a commutative ring `R`,
`J(χ₁, χ₂) = χ₂(-1) * J(χ₂, (χ₁ * χ₂)⁻¹)`. -/
theorem jacobiSum_eq_mul_swap_inv_left (χ₁ χ₂ : MulChar F R) :
    jacobiSum χ₁ χ₂ = χ₂ (-1) * jacobiSum χ₂ (χ₁ * χ₂)⁻¹ := by
  rw [jacobiSum_eq_mul_inv_left, jacobiSum_comm]

end MulChar

end FiniteFieldSymmetries

/-!
### Complex conjugation, Gauss-sum ratio, and Weil archimedean norm
-/

section GaussRatioAndWeilNorm

namespace MulChar

/-- Complex conjugation on `jacobiSum` over any finite commutative ring `R` inverts both
multiplicative characters: `star (jacobiSum χ₁ χ₂) = jacobiSum χ₁⁻¹ χ₂⁻¹`. -/
@[simp, grind =]
theorem star_jacobiSum {R : Type*} [CommRing R] [Fintype R] (χ₁ χ₂ : MulChar R ℂ) :
    star (jacobiSum χ₁ χ₂) = jacobiSum χ₁⁻¹ χ₂⁻¹ := by
  rw [← starRingEnd_apply, ← jacobiSum_ringHomComp]
  congr 1 <;> exact star_eq_inv _

variable {F K : Type*} [Field F] [Fintype F] [Field K]

/-- Ratio Gauss-sum formula over a finite field `F` for characters with values in a field `K` in
which `(Fintype.card F : K) ≠ 0`: if `χ₁ * χ₂ ≠ 1` and `ψ : AddChar F K` is nontrivial (`ψ ≠ 1`),
then `J(χ₁, χ₂) = g(χ₁, ψ) * g(χ₂, ψ) / g(χ₁ * χ₂, ψ)`. -/
theorem jacobiSum_eq_gaussSum_mul_div (hcard : (Fintype.card F : K) ≠ 0)
    {χ₁ χ₂ : MulChar F K} (hχ : χ₁ * χ₂ ≠ 1) {ψ : AddChar F K} (hψ : ψ ≠ 1) :
    jacobiSum χ₁ χ₂ = gaussSum χ₁ ψ * gaussSum χ₂ ψ / gaussSum (χ₁ * χ₂) ψ :=
  jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard hχ (AddChar.IsPrimitive.of_ne_one hψ)

/-- Complex Gauss-sum ratio formula for `jacobiSum` over a finite field `F`: whenever `χ₁ * χ₂ ≠ 1`
and the additive character `ψ : AddChar F ℂ` is nontrivial (`ψ ≠ 1`),
`J(χ₁, χ₂) = g(χ₁, ψ) * g(χ₂, ψ) / g(χ₁ * χ₂, ψ)`. -/
theorem jacobiSum_complex_eq_gaussSum_mul_div {χ₁ χ₂ : MulChar F ℂ} (hχ : χ₁ * χ₂ ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    jacobiSum χ₁ χ₂ = gaussSum χ₁ ψ * gaussSum χ₂ ψ / gaussSum (χ₁ * χ₂) ψ :=
  jacobiSum_eq_gaussSum_mul_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hχ hψ

/-- Weil's archimedean norm-square identity for complex Jacobi sums over a finite field `F`: if
`χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, then
`jacobiSum χ₁ χ₂ * star (jacobiSum χ₁ χ₂) = Fintype.card F`. -/
theorem jacobiSum_mul_star {χ₁ χ₂ : MulChar F ℂ} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (h₁₂ : χ₁ * χ₂ ≠ 1) :
    jacobiSum χ₁ χ₂ * star (jacobiSum χ₁ χ₂) = Fintype.card F := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  rw [star_jacobiSum]
  exact jacobiSum_mul_jacobiSum_inv hchar h₁ h₂ h₁₂

/-- If `χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, then `Complex.normSq (jacobiSum χ₁ χ₂) = #F`. -/
theorem normSq_jacobiSum {χ₁ χ₂ : MulChar F ℂ} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (h₁₂ : χ₁ * χ₂ ≠ 1) :
    Complex.normSq (jacobiSum χ₁ χ₂) = Fintype.card F := by
  have hprod := jacobiSum_mul_star h₁ h₂ h₁₂
  rw [RCLike.star_def, Complex.mul_conj] at hprod
  exact_mod_cast hprod

/-- Weil's archimedean norm identity for complex Jacobi sums over a finite field `F`: if `χ₁ ≠ 1`,
`χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, then `‖jacobiSum χ₁ χ₂‖ = Real.sqrt (Fintype.card F)`. -/
theorem norm_jacobiSum {χ₁ χ₂ : MulChar F ℂ} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (h₁₂ : χ₁ * χ₂ ≠ 1) :
    ‖jacobiSum χ₁ χ₂‖ = Real.sqrt (Fintype.card F) := by
  have hsq : ‖jacobiSum χ₁ χ₂‖ ^ 2 = (Fintype.card F : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, normSq_jacobiSum h₁ h₂ h₁₂]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- If `χ₁ ≠ 1`, `χ₂ ≠ 1`, and `χ₁ * χ₂ ≠ 1`, then the complex Jacobi sum `jacobiSum χ₁ χ₂` is
nonzero. -/
theorem jacobiSum_ne_zero {χ₁ χ₂ : MulChar F ℂ} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (h₁₂ : χ₁ * χ₂ ≠ 1) :
    jacobiSum χ₁ χ₂ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_jacobiSum h₁ h₂ h₁₂]
  exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- If `χ₁ * χ₂ = 1` and `χ₁ ≠ 1`, then the complex Jacobi sum `jacobiSum χ₁ χ₂` has norm `1`. -/
theorem norm_jacobiSum_of_mul_eq_one {χ₁ χ₂ : MulChar F ℂ} (hmul : χ₁ * χ₂ = 1)
    (h₁ : χ₁ ≠ 1) :
    ‖jacobiSum χ₁ χ₂‖ = 1 := by
  classical
  rw [jacobiSum_of_mul_eq_one hmul h₁, norm_neg]
  have hpow : χ₁ (-1 : F) ^ Fintype.card Fˣ = 1 := by
    have h1 : (χ₁ ^ Fintype.card Fˣ) (-1 : Fˣ) = 1 := by
      rw [χ₁.pow_card_eq_one, one_apply_coe]
    rw [pow_apply_coe, Units.val_neg, Units.val_one] at h1
    exact h1
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- Uniform archimedean norm bound for complex Jacobi sums over a finite field `F`: whenever at
least one of `χ₁, χ₂` is nontrivial (`χ₁ ≠ 1 ∨ χ₂ ≠ 1`),
`‖jacobiSum χ₁ χ₂‖ ≤ Real.sqrt (Fintype.card F)`. -/
theorem norm_jacobiSum_le_sqrt_card {χ₁ χ₂ : MulChar F ℂ} (h : χ₁ ≠ 1 ∨ χ₂ ≠ 1) :
    ‖jacobiSum χ₁ χ₂‖ ≤ Real.sqrt (Fintype.card F) := by
  have hone_le : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact_mod_cast (Nat.one_le_of_lt Fintype.one_lt_card)
  by_cases h₁ : χ₁ = 1
  · have h₂ : χ₂ ≠ 1 := h.resolve_left (not_not.mpr h₁)
    rw [h₁, jacobiSum_one_nontrivial h₂, norm_neg, norm_one]
    exact hone_le
  · by_cases h₂ : χ₂ = 1
    · rw [h₂, jacobiSum_nontrivial_one h₁, norm_neg, norm_one]
      exact hone_le
    · by_cases h₁₂ : χ₁ * χ₂ = 1
      · rw [norm_jacobiSum_of_mul_eq_one h₁₂ h₁]
        exact hone_le
      · exact (norm_jacobiSum h₁ h₂ h₁₂).le

end MulChar

end GaussRatioAndWeilNorm

/-!
### Two-term binomial power sums over finite fields
-/

section FiniteFieldPowerSum

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F]

private lemma sum_pow_mul_one_sub_pow_expand {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∑ x : F, x ^ A * (1 - x) ^ B =
      ∑ j ∈ range (B + 1),
        (-1 : F) ^ j * (B.choose j : F) *
          (if Fintype.card F - 1 ∣ A + j then -1 else 0) := by
  have hexp : ∀ x : F, x ^ A * (1 - x) ^ B =
      ∑ j ∈ range (B + 1), (-1 : F) ^ j * (B.choose j : F) * x ^ (A + j) := by
    intro x
    rw [sub_eq_add_neg, add_comm (1 : F) (-x), add_pow, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul x, mul_pow, pow_add]
    ring
  simp_rw [hexp]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sum, FiniteField.sum_pow_of_ne_zero F (A + j) (by omega)]

/-- Vanishing regime for two-term polynomial power sums over a finite field `F`: if `1 ≤ A` and
`A + B < Fintype.card F - 1`, then `∑ x : F, x ^ A * (1 - x) ^ B = 0`. -/
theorem sum_pow_mul_one_sub_pow_eq_zero {A B : ℕ} (hA : 1 ≤ A)
    (hAB : A + B < Fintype.card F - 1) :
    ∑ x : F, x ^ A * (1 - x) ^ B = 0 := by
  rw [sum_pow_mul_one_sub_pow_expand hA B]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [mem_range] at hj
  have hlt : A + j < Fintype.card F - 1 := by omega
  have hndvd : ¬(Fintype.card F - 1 ∣ A + j) :=
    Nat.not_dvd_of_pos_of_lt (by omega) hlt
  rw [ite_eq_right hndvd, mul_zero]

/-- Unified two-term binomial power-sum formula over a finite field `F`: for
`1 ≤ A < Fintype.card F - 1` and `B < Fintype.card F - 1`,
`∑ x : F, x ^ A * (1 - x) ^ B =`
`-((-1) ^ (Fintype.card F - 1 - A) * B.choose (Fintype.card F - 1 - A))`
in `F`. -/
theorem sum_pow_mul_one_sub_pow_of_lt {A B : ℕ} (hA₁ : 1 ≤ A) (hA₂ : A < Fintype.card F - 1)
    (hB : B < Fintype.card F - 1) :
    ∑ x : F, x ^ A * (1 - x) ^ B =
      -((-1 : F) ^ (Fintype.card F - 1 - A) * (B.choose (Fintype.card F - 1 - A) : F)) := by
  set q1 := Fintype.card F - 1
  set k := q1 - A
  by_cases hAB : A + B < q1
  · have hBk : B < k := by omega
    rw [sum_pow_mul_one_sub_pow_eq_zero hA₁ hAB, Nat.choose_eq_zero_of_lt hBk, Nat.cast_zero,
      mul_zero, neg_zero]
  · rw [sum_pow_mul_one_sub_pow_expand hA₁ B]
    have hk_mem : k ∈ range (B + 1) := by
      rw [mem_range]
      omega
    rw [← add_sum_erase _ _ hk_mem]
    have hk_dvd : q1 ∣ A + k := ⟨1, by omega⟩
    have hrest : ∑ j ∈ (range (B + 1)).erase k,
        (-1 : F) ^ j * (B.choose j : F) * (if q1 ∣ A + j then -1 else 0) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_erase, mem_range] at hj
      have hndvd : ¬(q1 ∣ A + j) := by
        rintro ⟨m, hm⟩
        rcases m with _ | _ | m
        · omega
        · omega
        · have hlt2 : A + j < 2 * q1 := by omega
          have hge : 2 * q1 ≤ q1 * (m + 1 + 1) := by nlinarith
          omega
      rw [ite_eq_right hndvd, mul_zero]
    rw [hrest, add_zero, ite_eq_left hk_dvd]
    ring

/-- Complementary-exponent power-sum evaluation over a finite field `F`: if `1 ≤ A` and
`A + B = Fintype.card F - 1`, then `∑ x : F, x ^ A * (1 - x) ^ B = -((-1 : F) ^ B)`. -/
theorem sum_pow_mul_one_sub_pow_of_add_eq {A B : ℕ} (hA : 1 ≤ A)
    (hAB : A + B = Fintype.card F - 1) :
    ∑ x : F, x ^ A * (1 - x) ^ B = -((-1 : F) ^ B) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [add_zero] at hAB
    simp only [pow_zero, mul_one]
    rw [FiniteField.sum_pow_of_ne_zero F A (by omega), ite_eq_left (hAB ▸ dvd_rfl)]
  · have hA₂ : A < Fintype.card F - 1 := by omega
    have hB₂ : B < Fintype.card F - 1 := by omega
    have hsub : Fintype.card F - 1 - A = B := by omega
    rw [sum_pow_mul_one_sub_pow_of_lt hA hA₂ hB₂, hsub, Nat.choose_self, Nat.cast_one, mul_one]

end FiniteField

end FiniteFieldPowerSum

/-!
### Rising Pochhammer congruences modulo `p` and residue reduction of Jacobi sums
-/

section PochhammerAndResidueBridge

open Polynomial

namespace ZMod

variable {p : ℕ} [hp : Fact p.Prime]

/-- For `k < p` at a prime `p`, `k.factorial` is nonzero in `ZMod p`. -/
theorem factorial_ne_zero_of_lt {k : ℕ} (hk : k < p) : (k.factorial : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (Nat.lt_of_succ_lt hk))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk

/-- Signed binomial congruence in `ZMod p` via the rising Pochhammer polynomial `ascPochhammer`:
if `(B : ZMod p) = -α` and `k < p`, then
`(-1) ^ k * B.choose k = (ascPochhammer (ZMod p) k).eval α / k.factorial` in `ZMod p`. -/
theorem neg_one_pow_mul_choose_eq_ascPochhammer_div_factorial {B k : ℕ} (hk : k < p)
    {α : ZMod p} (hB : (B : ZMod p) = -α) :
    (-1 : ZMod p) ^ k * (B.choose k : ZMod p) =
      (ascPochhammer (ZMod p) k).eval α / (k.factorial : ZMod p) := by
  have hfac : (k.factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt hk
  rw [eq_div_iff hfac]
  have hdesc : (k.factorial : ZMod p) * (B.choose k : ZMod p) =
      (descPochhammer (ZMod p) k).eval (B : ZMod p) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hα : -(-α) = α := neg_neg α
  calc (-1 : ZMod p) ^ k * (B.choose k : ZMod p) * (k.factorial : ZMod p)
    _ = (-1 : ZMod p) ^ k * ((k.factorial : ZMod p) * (B.choose k : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ k * (descPochhammer (ZMod p) k).eval (-α) := by rw [hdesc, hB]
    _ = (ascPochhammer (ZMod p) k).eval α := by
          rw [← ascPochhammer_eval_neg_eq_descPochhammer, hα]

/-- Signed binomial congruence in `ZMod p` when `(B : ZMod p) = t - 1`: for `k < p`,
`(-1) ^ k * B.choose k = (ascPochhammer (ZMod p) k).eval (1 - t) / k.factorial` in `ZMod p`. -/
theorem neg_one_pow_mul_choose_of_sub_one {B k : ℕ} (hk : k < p) {t : ZMod p}
    (hB : (B : ZMod p) = t - 1) :
    (-1 : ZMod p) ^ k * (B.choose k : ZMod p) =
      (ascPochhammer (ZMod p) k).eval (1 - t) / (k.factorial : ZMod p) :=
  neg_one_pow_mul_choose_eq_ascPochhammer_div_factorial hk (by rw [hB]; ring)

/-- If `M` divides `p - 1` at a prime `p`, then `(M : ZMod p) ≠ 0`. -/
theorem natCast_ne_zero_of_dvd_sub_one {M : ℕ} (hM : M ∣ p - 1) : (M : ZMod p) ≠ 0 := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hMq : (M : ZMod p) * (((p - 1) / M : ℕ) : ZMod p) = -1 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hM, Nat.cast_sub hp1, ZMod.natCast_self, zero_sub,
      Nat.cast_one]
  intro h0
  rw [h0, zero_mul] at hMq
  exact one_ne_zero (neg_eq_zero.mp hMq.symm)

/-- At a split prime `p ≡ 1 (mod M)` (`M ∣ p - 1`), for every `u : ℕ`,
`(((p - 1) / M * u : ℕ) : ZMod p) = -((u : ZMod p) * (M : ZMod p)⁻¹)`. -/
theorem natCast_sub_one_div_mul {M : ℕ} (hM : M ∣ p - 1) (u : ℕ) :
    (((p - 1) / M * u : ℕ) : ZMod p) = -((u : ZMod p) * (M : ZMod p)⁻¹) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hM_ne : (M : ZMod p) ≠ 0 := natCast_ne_zero_of_dvd_sub_one hM
  have hMq : (M : ZMod p) * (((p - 1) / M : ℕ) : ZMod p) = -1 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hM, Nat.cast_sub hp1, ZMod.natCast_self, zero_sub,
      Nat.cast_one]
  have hq : (((p - 1) / M : ℕ) : ZMod p) = -(M : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ hM_ne
    rw [hMq, mul_neg, mul_inv_cancel₀ hM_ne]
  rw [Nat.cast_mul, hq]
  ring

/-- At a split prime `p ≡ 1 (mod M)` (`M ∣ p - 1`), for `B = (p - 1) / M * u` and `k < p`,
`(-1) ^ k * ((p - 1) / M * u).choose k = (ascPochhammer (ZMod p) k).eval (u * M⁻¹) / k.factorial`
in `ZMod p`. -/
theorem neg_one_pow_mul_choose_sub_one_div_mul {M u k : ℕ} (hM : M ∣ p - 1) (hk : k < p) :
    (-1 : ZMod p) ^ k * (((p - 1) / M * u).choose k : ZMod p) =
      (ascPochhammer (ZMod p) k).eval ((u : ZMod p) * (M : ZMod p)⁻¹) /
        (k.factorial : ZMod p) :=
  neg_one_pow_mul_choose_eq_ascPochhammer_div_factorial hk (natCast_sub_one_div_mul hM u)

end ZMod

namespace MulChar

/-- Residue-reduction bridge for `jacobiSum`: if `φ : R →+* F` maps `χ₁ x ↦ x ^ A` and
`χ₂ x ↦ x ^ B` for all `x : F`, then `φ (jacobiSum χ₁ χ₂) = ∑ x : F, x ^ A * (1 - x) ^ B`. -/
theorem map_jacobiSum_eq_sum_pow_mul_one_sub_pow {F R : Type*} [Field F] [Fintype F]
    [CommRing R] (φ : R →+* F) (χ₁ χ₂ : MulChar F R) {A B : ℕ}
    (h₁ : ∀ x : F, φ (χ₁ x) = x ^ A) (h₂ : ∀ x : F, φ (χ₂ x) = x ^ B) :
    φ (jacobiSum χ₁ χ₂) = ∑ x : F, x ^ A * (1 - x) ^ B := by
  rw [jacobiSum, map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, h₁ x, h₂ (1 - x)]

/-- Vanishing residue-reduction congruence for `jacobiSum` when `1 ≤ A` and
`A + B < Fintype.card F - 1`. -/
theorem map_jacobiSum_eq_zero_of_add_lt {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (φ : R →+* F) (χ₁ χ₂ : MulChar F R) {A B : ℕ} (hA : 1 ≤ A)
    (hAB : A + B < Fintype.card F - 1)
    (h₁ : ∀ x : F, φ (χ₁ x) = x ^ A) (h₂ : ∀ x : F, φ (χ₂ x) = x ^ B) :
    φ (jacobiSum χ₁ χ₂) = 0 := by
  rw [map_jacobiSum_eq_sum_pow_mul_one_sub_pow φ χ₁ χ₂ h₁ h₂,
    FiniteField.sum_pow_mul_one_sub_pow_eq_zero hA hAB]

/-- Binomial residue-reduction congruence for `jacobiSum` when `1 ≤ A < Fintype.card F - 1` and
`B < Fintype.card F - 1`. -/
theorem map_jacobiSum_eq_neg_choose {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (φ : R →+* F) (χ₁ χ₂ : MulChar F R) {A B : ℕ} (hA₁ : 1 ≤ A)
    (hA₂ : A < Fintype.card F - 1) (hB : B < Fintype.card F - 1)
    (h₁ : ∀ x : F, φ (χ₁ x) = x ^ A) (h₂ : ∀ x : F, φ (χ₂ x) = x ^ B) :
    φ (jacobiSum χ₁ χ₂) =
      -((-1 : F) ^ (Fintype.card F - 1 - A) * (B.choose (Fintype.card F - 1 - A) : F)) := by
  rw [map_jacobiSum_eq_sum_pow_mul_one_sub_pow φ χ₁ χ₂ h₁ h₂,
    FiniteField.sum_pow_mul_one_sub_pow_of_lt hA₁ hA₂ hB]

/-- Rising-Pochhammer residue-reduction congruence for `jacobiSum` over `ZMod p` at a split prime
`p ≡ 1 (mod M)` (`M ∣ p - 1`): when `1 ≤ A < p - 1` and `B = (p - 1) / M * u < p - 1`,
`φ (jacobiSum χ₁ χ₂) = -((ascPochhammer (ZMod p) (p - 1 - A)).eval (u * M⁻¹) / (p - 1 - A)!)`
in `ZMod p`. -/
theorem map_jacobiSum_zmod_eq_neg_ascPochhammer_div_factorial {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (φ : R →+* ZMod p) (χ₁ χ₂ : MulChar (ZMod p) R)
    {M A u : ℕ} (hM : M ∣ p - 1) (hA₁ : 1 ≤ A) (hA₂ : A < p - 1)
    (hBu : (p - 1) / M * u < p - 1)
    (h₁ : ∀ x : ZMod p, φ (χ₁ x) = x ^ A)
    (h₂ : ∀ x : ZMod p, φ (χ₂ x) = x ^ ((p - 1) / M * u)) :
    φ (jacobiSum χ₁ χ₂) =
      -((ascPochhammer (ZMod p) (p - 1 - A)).eval ((u : ZMod p) * (M : ZMod p)⁻¹) /
        ((p - 1 - A).factorial : ZMod p)) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hA₂' : A < Fintype.card (ZMod p) - 1 := by rw [hcard]; exact hA₂
  have hBu' : (p - 1) / M * u < Fintype.card (ZMod p) - 1 := by rw [hcard]; exact hBu
  have hk_lt : p - 1 - A < p := by omega
  rw [map_jacobiSum_eq_neg_choose φ χ₁ χ₂ hA₁ hA₂' hBu' h₁ h₂, hcard,
    ZMod.neg_one_pow_mul_choose_sub_one_div_mul hM hk_lt]

end MulChar

end PochhammerAndResidueBridge

/-!
### Concrete non-vacuity witnesses over `ZMod 5`
-/

section Examples

open Polynomial

private def zmodFivePowChar (m : ℕ) : MulChar (ZMod 5) (ZMod 5) where
  toFun x := x ^ (m + 1)
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ha0 : a = 0 := not_not.mp (mt Ne.isUnit ha)
    rw [ha0, zero_pow (Nat.succ_ne_zero m)]

example : ∃ χ : MulChar (ZMod 5) ℂ,
    χ ≠ 1 ∧ χ * χ ≠ 1 ∧ ‖jacobiSum χ χ‖ = Real.sqrt 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod 5) (by rw [ZMod.card 5]) Complex.isPrimitiveRoot_I
  have h1 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have h2 : χ * χ ≠ 1 := by
    rw [← sq]
    exact pow_ne_one_of_lt_orderOf two_ne_zero (by omega)
  refine ⟨χ, h1, h2, ?_⟩
  simpa [ZMod.card 5] using MulChar.norm_jacobiSum h1 h1 h2

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    jacobiSum (zmodFivePowChar 1) (zmodFivePowChar 1) =
      -((ascPochhammer (ZMod 5) 2).eval ((2 : ZMod 5) * (4 : ZMod 5)⁻¹) /
        ((2 : ℕ).factorial : ZMod 5)) := by
  intro _
  exact MulChar.map_jacobiSum_zmod_eq_neg_ascPochhammer_div_factorial
    (RingHom.id (ZMod 5)) (zmodFivePowChar 1) (zmodFivePowChar 1)
    (M := 4) (A := 2) (u := 2) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end Examples
