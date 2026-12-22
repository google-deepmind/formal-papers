module

public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.Polynomial.BigOperators
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Reed–Muller Weight Distributions, Coset Weight Enumerators, Nonlinearity, and Covering Radii

This module defines and proves the fundamental properties of weight multiplicities, one-variable
weight enumerators, coset weight multiplicities, coset weight enumerators, $r$-th order
nonlinearity $d_r(f)$, covering radii $\rho_r(n)$, and relative covering radii
$\rho_{r_1, r_2}(n)$ for generalized $q$-ary Reed–Muller codes $\mathcal{R}_q(r, n)$ and their
homogeneous quotients $H_q(r, n) = \mathcal{R}_q(r, n) / \mathcal{R}_q(r - 1, n)$ over a finite
field $F$, bridging them to `TauCeti.Set.weightDistribution`, `TauCeti.Set.weightPolynomial`,
`TauCeti.hammingDistInf`, `TauCeti.LinearCode.cosetWeight`, and `TauCeti.coveringRadius`.

## Main declarations

* `ReedMuller.reedMullerWeightMultiplicity`, `ReedMuller.reedMullerWeightMultiplicity_def`,
  `ReedMuller.reedMullerWeightMultiplicity_eq_weightDistribution`,
  `ReedMuller.reedMullerWeightMultiplicity_zero`,
  `ReedMuller.reedMullerWeightMultiplicity_eq_zero_of_gt`,
  `ReedMuller.sum_reedMullerWeightMultiplicity`,
  `ReedMuller.reedMullerWeightMultiplicity_zmod_two_sub`.
* `ReedMuller.reedMullerWeightEnumerator`, `ReedMuller.reedMullerWeightEnumerator_def`,
  `ReedMuller.coeff_reedMullerWeightEnumerator`,
  `ReedMuller.reedMullerWeightEnumerator_eq_weightPolynomial`,
  `ReedMuller.eval_one_reedMullerWeightEnumerator`.
* `ReedMuller.hammingNorm_aglFuncRep`, `ReedMuller.hammingNorm_glFuncRep`,
  `ReedMuller.reedMullerCosetWeightMultiplicity`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_def`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_zero_func`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_add_mem`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_aglFuncRep`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_glFuncRep`.
* `ReedMuller.reedMullerCosetWeightEnumerator`,
  `ReedMuller.reedMullerCosetWeightEnumerator_def`,
  `ReedMuller.coeff_reedMullerCosetWeightEnumerator`,
  `ReedMuller.reedMullerCosetWeightEnumerator_zero_func`,
  `ReedMuller.reedMullerCosetWeightEnumerator_add_mem`,
  `ReedMuller.reedMullerCosetWeightEnumerator_aglFuncRep`,
  `ReedMuller.reedMullerCosetWeightEnumerator_glFuncRep`.
* `ReedMuller.reedMullerQuotientCosetWeightMultiplicity`,
  `ReedMuller.reedMullerQuotientCosetWeightMultiplicity_mk`,
  `ReedMuller.reedMullerQuotientCosetWeightMultiplicity_zero`,
  `ReedMuller.reedMullerQuotientCosetWeightMultiplicity_glReedMullerQuotientRep`,
  `ReedMuller.reedMullerQuotientCosetWeightEnumerator`,
  `ReedMuller.reedMullerQuotientCosetWeightEnumerator_mk`,
  `ReedMuller.coeff_reedMullerQuotientCosetWeightEnumerator`,
  `ReedMuller.reedMullerQuotientCosetWeightEnumerator_zero`,
  `ReedMuller.reedMullerQuotientCosetWeightEnumerator_glReedMullerQuotientRep`.
* `ReedMuller.reedMullerNonlinearity`, `ReedMuller.reedMullerNonlinearity_def`,
  `ReedMuller.reedMullerNonlinearity_eq_hammingDistInf`,
  `ReedMuller.reedMullerNonlinearity_eq_cosetWeight`,
  `ReedMuller.reedMullerNonlinearity_le_of_mem`, `ReedMuller.reedMullerNonlinearity_le_hammingNorm`,
  `ReedMuller.exists_mem_reedMullerCode_hammingNorm_eq`,
  `ReedMuller.reedMullerNonlinearity_eq_zero_iff`, `ReedMuller.reedMullerNonlinearity_zero`,
  `ReedMuller.reedMullerNonlinearity_add_mem`, `ReedMuller.reedMullerNonlinearity_aglFuncRep`,
  `ReedMuller.reedMullerNonlinearity_glFuncRep`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_reedMullerNonlinearity_pos`,
  `ReedMuller.reedMullerCosetWeightMultiplicity_eq_zero_of_lt`,
  `ReedMuller.reedMullerNonlinearity_anti`.
* `ReedMuller.reedMullerQuotientNonlinearity`, `ReedMuller.reedMullerQuotientNonlinearity_mk`,
  `ReedMuller.reedMullerQuotientNonlinearity_zero`,
  `ReedMuller.reedMullerQuotientNonlinearity_eq_zero_iff`,
  `ReedMuller.reedMullerQuotientNonlinearity_glReedMullerQuotientRep`.
* `ReedMuller.reedMullerCoveringRadius`, `ReedMuller.reedMullerCoveringRadius_def`,
  `ReedMuller.reedMullerCoveringRadius_eq_coveringRadius`,
  `ReedMuller.reedMullerNonlinearity_le_reedMullerCoveringRadius`,
  `ReedMuller.exists_reedMullerNonlinearity_eq_reedMullerCoveringRadius`,
  `ReedMuller.reedMullerCoveringRadius_le_pow_sub_finrank`,
  `ReedMuller.reedMullerCoveringRadius_eq_zero_of_ge`.
* `ReedMuller.reedMullerRelativeCoveringRadius`,
  `ReedMuller.reedMullerRelativeCoveringRadius_def`,
  `ReedMuller.reedMullerNonlinearity_le_reedMullerRelativeCoveringRadius`,
  `ReedMuller.exists_mem_reedMullerNonlinearity_eq_reedMullerRelativeCoveringRadius`,
  `ReedMuller.reedMullerRelativeCoveringRadius_le_reedMullerCoveringRadius`,
  `ReedMuller.reedMullerRelativeCoveringRadius_eq_zero_of_le`,
  `ReedMuller.reedMullerRelativeCoveringRadius_succ_eq_max_quotient`,
  `ReedMuller.reedMullerRelativeCoveringRadius_zmod_two_zero_one_one`.
* `ReedMuller.instReedMullerWeightEnumeratorFintypeQuotient` (scoped instance).

## References

* Kirill Khoruzhii, Patrick Gelß, Sebastian Pokutta, *The Weight Distribution of the Third-Order
  Reed-Muller Code of Length 2048*, arXiv:2607.02365 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix Polynomial Submodule TauCeti
open scoped BigOperators

namespace ReedMuller

/-! ### 1. Code weight multiplicities and weight enumerators -/

section CodeWeightEnumerator

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The **weight multiplicity** $A_w(\mathcal{R}_q(r, n))$ of the generalized Reed–Muller code
`TauCeti.reedMullerCode F r n`, counting the codewords of Hamming weight `w`. -/
def reedMullerWeightMultiplicity (r : ℤ) (n w : ℕ) : ℕ :=
  ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.filter
    fun f ↦ hammingNorm f = w).card

/-- Definitional formula for `ReedMuller.reedMullerWeightMultiplicity`. -/
theorem reedMullerWeightMultiplicity_def (r : ℤ) (n w : ℕ) :
    reedMullerWeightMultiplicity F r n w =
      ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.filter
        fun f ↦ hammingNorm f = w).card :=
  (rfl)

/-- `reedMullerWeightMultiplicity F r n w` coincides with the general set weight distribution
`(reedMullerCode F r n : Set ((Fin n → F) → F)).weightDistribution w`. -/
theorem reedMullerWeightMultiplicity_eq_weightDistribution (r : ℤ) (n w : ℕ) :
    reedMullerWeightMultiplicity F r n w =
      (reedMullerCode F r n : Set ((Fin n → F) → F)).weightDistribution w :=
  (Set.weightDistribution_eq_card_filter
    (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite w).symm

/-- Every generalized Reed–Muller code has exactly one codeword of Hamming weight $0$. -/
@[simp]
theorem reedMullerWeightMultiplicity_zero (r : ℤ) (n : ℕ) :
    reedMullerWeightMultiplicity F r n 0 = 1 := by
  rw [reedMullerWeightMultiplicity_eq_weightDistribution]
  exact Set.weightDistribution_zero (reedMullerCode F r n).zero_mem

/-- No codeword of `reedMullerCode F r n` has Hamming weight exceeding the block length
$|F|^n$. -/
theorem reedMullerWeightMultiplicity_eq_zero_of_gt (r : ℤ) {n w : ℕ}
    (hw : Fintype.card F ^ n < w) :
    reedMullerWeightMultiplicity F r n w = 0 := by
  rw [reedMullerWeightMultiplicity_eq_weightDistribution]
  refine Set.weightDistribution_eq_zero_of_card_lt ?_
  simpa using hw

/-- The weight multiplicities of `reedMullerCode F r n` for $0 \le w \le |F|^n$ sum to the code
cardinality `Nat.card (reedMullerCode F r n)`. -/
theorem sum_reedMullerWeightMultiplicity (r : ℤ) (n : ℕ) :
    ∑ w ∈ Finset.range (Fintype.card F ^ n + 1), reedMullerWeightMultiplicity F r n w =
      Nat.card (reedMullerCode F r n) := by
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
  rw [← hcard]
  simp_rw [reedMullerWeightMultiplicity_eq_weightDistribution]
  exact Set.sum_weightDistribution (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite

/-- The one-variable **weight enumerator**
$W_{\mathcal{R}_q(r, n)}(z) = \sum_{f \in \mathcal{R}_q(r, n)} z^{\mathrm{wt}(f)} \in \mathbb{Z}[z]$
of the generalized Reed–Muller code `TauCeti.reedMullerCode F r n`. -/
def reedMullerWeightEnumerator (r : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ f ∈ (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset,
    Polynomial.monomial (hammingNorm f) 1

/-- Definitional formula for `ReedMuller.reedMullerWeightEnumerator`. -/
theorem reedMullerWeightEnumerator_def (r : ℤ) (n : ℕ) :
    reedMullerWeightEnumerator F r n =
      ∑ f ∈ (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset,
        Polynomial.monomial (hammingNorm f) 1 :=
  (rfl)

/-- The $w$-th coefficient of `reedMullerWeightEnumerator F r n` is the weight multiplicity
`(reedMullerWeightMultiplicity F r n w : ℤ)`. -/
@[simp, grind =]
theorem coeff_reedMullerWeightEnumerator (r : ℤ) (n w : ℕ) :
    (reedMullerWeightEnumerator F r n).coeff w = (reedMullerWeightMultiplicity F r n w : ℤ) := by
  rw [reedMullerWeightEnumerator_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply, eq_comm (a := w)]
  rw [Finset.sum_boole, reedMullerWeightMultiplicity_def]

/-- `reedMullerWeightEnumerator F r n` agrees with the one-variable weight polynomial
`(reedMullerCode F r n : Set ((Fin n → F) → F)).weightPolynomial`. -/
theorem reedMullerWeightEnumerator_eq_weightPolynomial (r : ℤ) (n : ℕ) :
    reedMullerWeightEnumerator F r n =
      (reedMullerCode F r n : Set ((Fin n → F) → F)).weightPolynomial := by
  ext w
  rw [coeff_reedMullerWeightEnumerator, Set.coeff_weightPolynomial,
    reedMullerWeightMultiplicity_eq_weightDistribution]

/-- Evaluating `reedMullerWeightEnumerator F r n` at $z = 1$ yields the code cardinality
`(Nat.card (reedMullerCode F r n) : ℤ)`. -/
@[simp]
theorem eval_one_reedMullerWeightEnumerator (r : ℤ) (n : ℕ) :
    (reedMullerWeightEnumerator F r n).eval 1 = (Nat.card (reedMullerCode F r n) : ℤ) := by
  rw [reedMullerWeightEnumerator_eq_weightPolynomial,
    Set.eval_one_weightPolynomial (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite]
  rfl

end CodeWeightEnumerator

section BinaryComplementSymmetry

private lemma zmod_two_add_one_ne_zero_iff (a : ZMod 2) : a + 1 ≠ 0 ↔ ¬(a ≠ 0) := by
  revert a; decide

private lemma zmod_two_add_one_add_one {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    f + (1 : (Fin n → ZMod 2) → ZMod 2) + 1 = f := by
  ext x
  change (f x + 1) + 1 = f x
  generalize f x = a
  revert a; decide

private lemma hammingNorm_add_one_zmod_two {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    hammingNorm (f + 1) = 2 ^ n - hammingNorm f := by
  have hsum : hammingNorm (f + 1) + hammingNorm f = 2 ^ n := by
    simp only [hammingNorm, Pi.add_apply, Pi.one_apply]
    have hfilt : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x + 1 ≠ 0) =
        Finset.univ.filter fun x : Fin n → ZMod 2 ↦ ¬(f x ≠ 0) := by
      ext x
      simp [zmod_two_add_one_ne_zero_iff]
    rw [hfilt, add_comm, Finset.card_filter_add_card_filter_not]
    simp [ZMod.card]
  omega

private lemma one_mem_reedMullerCode_zmod_two {r : ℤ} {n : ℕ} (hr : 0 ≤ r) :
    (1 : (Fin n → ZMod 2) → ZMod 2) ∈ reedMullerCode (ZMod 2) r n := by
  rw [← monomialFun_zero (ZMod 2)]
  refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
  · rw [mem_reducedExponents_iff, ZMod.card]
    intro _
    simp
  · simpa using hr

/-- **Binary complement symmetry of Reed–Muller weight multiplicities**: for $0 \le r$ and
$w \le 2^n$, adding the all-ones codeword $1 \in \mathcal{R}_2(0, n) \le \mathcal{R}_2(r, n)$
gives $A_{2^n - w}(\mathcal{R}_2(r, n)) = A_w(\mathcal{R}_2(r, n))$. -/
theorem reedMullerWeightMultiplicity_zmod_two_sub {r : ℤ} {n : ℕ} (hr : 0 ≤ r) (w : ℕ)
    (hw : w ≤ 2 ^ n) :
    reedMullerWeightMultiplicity (ZMod 2) r n (2 ^ n - w) =
      reedMullerWeightMultiplicity (ZMod 2) r n w := by
  rw [reedMullerWeightMultiplicity_def, reedMullerWeightMultiplicity_def]
  have h1 : (1 : (Fin n → ZMod 2) → ZMod 2) ∈ reedMullerCode (ZMod 2) r n :=
    one_mem_reedMullerCode_zmod_two hr
  refine Finset.card_bij (fun f _ ↦ f + 1) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_) (fun f hf ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hf ⊢
    refine ⟨(reedMullerCode (ZMod 2) r n).add_mem hf.1 h1, ?_⟩
    rw [hammingNorm_add_one_zmod_two, hf.2]
    omega
  · have h' := congrArg (· + (1 : (Fin n → ZMod 2) → ZMod 2)) h
    simpa [zmod_two_add_one_add_one] using h'
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hf
    refine ⟨f + 1, ?_, zmod_two_add_one_add_one f⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
    refine ⟨(reedMullerCode (ZMod 2) r n).add_mem hf.1 h1, ?_⟩
    rw [hammingNorm_add_one_zmod_two, hf.2]

end BinaryComplementSymmetry

/-! ### 2. Coset weight multiplicities and coset weight enumerators -/

section HammingNormAffine

variable (F : Type*) [Ring F] [Fintype F] [DecidableEq F] (n : ℕ)

/-- Precomposing by an affine automorphism $\sigma \in \mathrm{AGL}(n, F)$ preserves Hamming
weight. -/
@[simp]
theorem hammingNorm_aglFuncRep (σ : affineGeneralLinearGroup n F) (f : (Fin n → F) → F) :
    hammingNorm (aglFuncRep F n σ f) = hammingNorm f := by
  let e : (Fin n → F) ≃ (Fin n → F) :=
    ⟨aglActVec σ, aglActVec σ⁻¹, aglActVec_inv_apply σ, aglActVec_apply_inv σ⟩
  have heq : aglFuncRep F n σ f = LinearMap.funLeft F F e f := by ext x; simp [e]
  rw [heq]
  exact Equiv.hammingNorm_funLeft (R := F) e f

/-- Precomposing by a linear automorphism $A \in \mathrm{GL}(n, F)$ preserves Hamming weight. -/
@[simp]
theorem hammingNorm_glFuncRep (A : GL (Fin n) F) (f : (Fin n → F) → F) :
    hammingNorm (glFuncRep F n A f) = hammingNorm f := by
  rw [← aglFuncRep_glToAGLHom, hammingNorm_aglFuncRep]

end HammingNormAffine

section CosetWeightEnumerator

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The **coset weight multiplicity** $A_w(f + \mathcal{R}_q(r, n))$ of a function
`f : (Fin n → F) → F` with respect to `TauCeti.reedMullerCode F r n`, counting the codewords
`q ∈ reedMullerCode F r n` such that `hammingNorm (f + q) = w`. -/
def reedMullerCosetWeightMultiplicity (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) (w : ℕ) : ℕ :=
  ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.filter
    fun q ↦ hammingNorm (f + q) = w).card

/-- Definitional formula for `ReedMuller.reedMullerCosetWeightMultiplicity`. -/
theorem reedMullerCosetWeightMultiplicity_def (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) (w : ℕ) :
    reedMullerCosetWeightMultiplicity F r f w =
      ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.filter
        fun q ↦ hammingNorm (f + q) = w).card :=
  (rfl)

/-- At the zero function `f = 0`, the coset weight multiplicity reduces to the code weight
multiplicity `reedMullerWeightMultiplicity F r n w`. -/
@[simp]
theorem reedMullerCosetWeightMultiplicity_zero_func (r : ℤ) (n w : ℕ) :
    reedMullerCosetWeightMultiplicity F r (0 : (Fin n → F) → F) w =
      reedMullerWeightMultiplicity F r n w := by
  simp [reedMullerCosetWeightMultiplicity_def, reedMullerWeightMultiplicity_def]

/-- Translating `f` by a codeword `q ∈ reedMullerCode F r n` leaves the coset weight multiplicity
unchanged. -/
theorem reedMullerCosetWeightMultiplicity_add_mem (r : ℤ) {n : ℕ} (f : (Fin n → F) → F)
    {q : (Fin n → F) → F} (hq : q ∈ reedMullerCode F r n) (w : ℕ) :
    reedMullerCosetWeightMultiplicity F r (f + q) w =
      reedMullerCosetWeightMultiplicity F r f w := by
  rw [reedMullerCosetWeightMultiplicity_def, reedMullerCosetWeightMultiplicity_def]
  refine Finset.card_bij (fun q' _ ↦ q + q') (fun q' hq' ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
    (fun q' hq' ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hq' ⊢
    exact ⟨(reedMullerCode F r n).add_mem hq hq'.1, by rw [← add_assoc, hq'.2]⟩
  · exact add_left_cancel h
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hq'
    refine ⟨-q + q', ?_, by abel⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
    refine ⟨(reedMullerCode F r n).add_mem ((reedMullerCode F r n).neg_mem hq) hq'.1, ?_⟩
    have heq : f + q + (-q + q') = f + q' := by abel
    rw [heq, hq'.2]

/-- The coset weight multiplicity is invariant under the affine action `aglFuncRep F n σ`. -/
@[simp]
theorem reedMullerCosetWeightMultiplicity_aglFuncRep (r : ℤ) {n : ℕ}
    (σ : affineGeneralLinearGroup n F) (f : (Fin n → F) → F) (w : ℕ) :
    reedMullerCosetWeightMultiplicity F r (aglFuncRep F n σ f) w =
      reedMullerCosetWeightMultiplicity F r f w := by
  rw [reedMullerCosetWeightMultiplicity_def, reedMullerCosetWeightMultiplicity_def]
  refine Finset.card_bij (fun q _ ↦ aglFuncRep F n σ⁻¹ q) (fun q hq ↦ ?_)
    (fun q₁ _ q₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hq ⊢
    refine ⟨aglFuncRep_mem_reedMullerCode F σ⁻¹ hq.1, ?_⟩
    have hact : aglFuncRep F n σ (f + aglFuncRep F n σ⁻¹ q) = aglFuncRep F n σ f + q := by
      rw [map_add, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [← hammingNorm_aglFuncRep F n σ, hact, hq.2]
  · have h' := congrArg (aglFuncRep F n σ) h
    simpa [← mul_apply_eq_comp, ← map_mul] using h'
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hq
    refine ⟨aglFuncRep F n σ q, ?_, by simp [← mul_apply_eq_comp, ← map_mul]⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
    refine ⟨aglFuncRep_mem_reedMullerCode F σ hq.1, ?_⟩
    rw [← map_add, hammingNorm_aglFuncRep, hq.2]

/-- The coset weight multiplicity is invariant under the linear action `glFuncRep F n A`. -/
@[simp]
theorem reedMullerCosetWeightMultiplicity_glFuncRep (r : ℤ) {n : ℕ}
    (A : GL (Fin n) F) (f : (Fin n → F) → F) (w : ℕ) :
    reedMullerCosetWeightMultiplicity F r (glFuncRep F n A f) w =
      reedMullerCosetWeightMultiplicity F r f w := by
  rw [← aglFuncRep_glToAGLHom, reedMullerCosetWeightMultiplicity_aglFuncRep]

/-- The one-variable **coset weight enumerator**
$W_{f + \mathcal{R}_q(r, n)}(z) = \sum_{q \in \mathcal{R}_q(r, n)} z^{\mathrm{wt}(f + q)} \in
\mathbb{Z}[z]$ of a function `f : (Fin n → F) → F` with respect to
`TauCeti.reedMullerCode F r n`. -/
def reedMullerCosetWeightEnumerator (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) : Polynomial ℤ :=
  ∑ q ∈ (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset,
    Polynomial.monomial (hammingNorm (f + q)) 1

/-- Definitional formula for `ReedMuller.reedMullerCosetWeightEnumerator`. -/
theorem reedMullerCosetWeightEnumerator_def (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerCosetWeightEnumerator F r f =
      ∑ q ∈ (reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset,
        Polynomial.monomial (hammingNorm (f + q)) 1 :=
  (rfl)

/-- The $w$-th coefficient of `reedMullerCosetWeightEnumerator F r f` is the coset weight
multiplicity `(reedMullerCosetWeightMultiplicity F r f w : ℤ)`. -/
@[simp, grind =]
theorem coeff_reedMullerCosetWeightEnumerator (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) (w : ℕ) :
    (reedMullerCosetWeightEnumerator F r f).coeff w =
      (reedMullerCosetWeightMultiplicity F r f w : ℤ) := by
  rw [reedMullerCosetWeightEnumerator_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply, eq_comm (a := w)]
  rw [Finset.sum_boole, reedMullerCosetWeightMultiplicity_def]

/-- At the zero function `f = 0`, the coset weight enumerator equals the code weight enumerator
`reedMullerWeightEnumerator F r n`. -/
@[simp]
theorem reedMullerCosetWeightEnumerator_zero_func (r : ℤ) (n : ℕ) :
    reedMullerCosetWeightEnumerator F r (0 : (Fin n → F) → F) = reedMullerWeightEnumerator F r n :=
  by ext; simp

/-- Translating `f` by `q ∈ reedMullerCode F r n` leaves `reedMullerCosetWeightEnumerator F r f`
unchanged. -/
theorem reedMullerCosetWeightEnumerator_add_mem (r : ℤ) {n : ℕ} (f : (Fin n → F) → F)
    {q : (Fin n → F) → F} (hq : q ∈ reedMullerCode F r n) :
    reedMullerCosetWeightEnumerator F r (f + q) = reedMullerCosetWeightEnumerator F r f := by
  ext w
  simp [reedMullerCosetWeightMultiplicity_add_mem F r f hq w]

/-- `reedMullerCosetWeightEnumerator F r` is invariant under the affine action
`aglFuncRep F n σ`. -/
@[simp]
theorem reedMullerCosetWeightEnumerator_aglFuncRep (r : ℤ) {n : ℕ}
    (σ : affineGeneralLinearGroup n F) (f : (Fin n → F) → F) :
    reedMullerCosetWeightEnumerator F r (aglFuncRep F n σ f) =
      reedMullerCosetWeightEnumerator F r f :=
  by ext; simp

/-- `reedMullerCosetWeightEnumerator F r` is invariant under the linear action
`glFuncRep F n A`. -/
@[simp]
theorem reedMullerCosetWeightEnumerator_glFuncRep (r : ℤ) {n : ℕ}
    (A : GL (Fin n) F) (f : (Fin n → F) → F) :
    reedMullerCosetWeightEnumerator F r (glFuncRep F n A f) =
      reedMullerCosetWeightEnumerator F r f :=
  by ext; simp

/-- Coset weight multiplicity with respect to `reedMullerCode F ((r : ℤ) - 1) n` descended to the
homogeneous quotient `reedMullerQuotient F r n`. -/
def reedMullerQuotientCosetWeightMultiplicity {r n : ℕ}
    (u : reedMullerQuotient F r n) (w : ℕ) : ℕ :=
  Quotient.liftOn' u (fun f ↦ reedMullerCosetWeightMultiplicity F ((r : ℤ) - 1) f.val w)
    fun a b hab ↦ by
      have hmem : a.val - b.val ∈ reedMullerCode F ((r : ℤ) - 1) n :=
        Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp (Quotient.sound hab))
      have heq : a.val = b.val + (a.val - b.val) := by abel
      rw [heq, reedMullerCosetWeightMultiplicity_add_mem F ((r : ℤ) - 1) b.val hmem w]

@[simp, grind =]
theorem reedMullerQuotientCosetWeightMultiplicity_mk {r n : ℕ}
    (f : reedMullerCode F (r : ℤ) n) (w : ℕ) :
    reedMullerQuotientCosetWeightMultiplicity F
        (Submodule.Quotient.mk f : reedMullerQuotient F r n) w =
      reedMullerCosetWeightMultiplicity F ((r : ℤ) - 1) f.val w :=
  (rfl)

/-- At `0 : reedMullerQuotient F r n`, the quotient coset weight multiplicity equals the lower-order
code weight multiplicity `reedMullerWeightMultiplicity F ((r : ℤ) - 1) n w`. -/
@[simp]
theorem reedMullerQuotientCosetWeightMultiplicity_zero (r n w : ℕ) :
    reedMullerQuotientCosetWeightMultiplicity F (0 : reedMullerQuotient F r n) w =
      reedMullerWeightMultiplicity F ((r : ℤ) - 1) n w :=
  reedMullerCosetWeightMultiplicity_zero_func F ((r : ℤ) - 1) n w

/-- `reedMullerQuotientCosetWeightMultiplicity` is invariant under the $\mathrm{GL}(n, F)$-action
`glReedMullerQuotientRep` on `reedMullerQuotient F r n`. -/
@[simp]
theorem reedMullerQuotientCosetWeightMultiplicity_glReedMullerQuotientRep {r n : ℕ}
    (A : GL (Fin n) F) (u : reedMullerQuotient F r n) (w : ℕ) :
    reedMullerQuotientCosetWeightMultiplicity F (glReedMullerQuotientRep F r n A u) w =
      reedMullerQuotientCosetWeightMultiplicity F u w := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp

/-- Coset weight enumerator with respect to `reedMullerCode F ((r : ℤ) - 1) n` descended to the
homogeneous quotient `reedMullerQuotient F r n`. -/
def reedMullerQuotientCosetWeightEnumerator {r n : ℕ}
    (u : reedMullerQuotient F r n) : Polynomial ℤ :=
  Quotient.liftOn' u (fun f ↦ reedMullerCosetWeightEnumerator F ((r : ℤ) - 1) f.val)
    fun a b hab ↦ by
      have hmem : a.val - b.val ∈ reedMullerCode F ((r : ℤ) - 1) n :=
        Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp (Quotient.sound hab))
      have heq : a.val = b.val + (a.val - b.val) := by abel
      rw [heq, reedMullerCosetWeightEnumerator_add_mem F ((r : ℤ) - 1) b.val hmem]

@[simp, grind =]
theorem reedMullerQuotientCosetWeightEnumerator_mk {r n : ℕ}
    (f : reedMullerCode F (r : ℤ) n) :
    reedMullerQuotientCosetWeightEnumerator F
        (Submodule.Quotient.mk f : reedMullerQuotient F r n) =
      reedMullerCosetWeightEnumerator F ((r : ℤ) - 1) f.val :=
  (rfl)

/-- The $w$-th coefficient of `reedMullerQuotientCosetWeightEnumerator F u` is
`(reedMullerQuotientCosetWeightMultiplicity F u w : ℤ)`. -/
@[simp, grind =]
theorem coeff_reedMullerQuotientCosetWeightEnumerator {r n : ℕ}
    (u : reedMullerQuotient F r n) (w : ℕ) :
    (reedMullerQuotientCosetWeightEnumerator F u).coeff w =
      (reedMullerQuotientCosetWeightMultiplicity F u w : ℤ) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp

/-- At `0 : reedMullerQuotient F r n`, the quotient coset weight enumerator equals
`reedMullerWeightEnumerator F ((r : ℤ) - 1) n`. -/
@[simp]
theorem reedMullerQuotientCosetWeightEnumerator_zero (r n : ℕ) :
    reedMullerQuotientCosetWeightEnumerator F (0 : reedMullerQuotient F r n) =
      reedMullerWeightEnumerator F ((r : ℤ) - 1) n :=
  reedMullerCosetWeightEnumerator_zero_func F ((r : ℤ) - 1) n

/-- `reedMullerQuotientCosetWeightEnumerator` is invariant under the $\mathrm{GL}(n, F)$-action
`glReedMullerQuotientRep` on `reedMullerQuotient F r n`. -/
@[simp]
theorem reedMullerQuotientCosetWeightEnumerator_glReedMullerQuotientRep {r n : ℕ}
    (A : GL (Fin n) F) (u : reedMullerQuotient F r n) :
    reedMullerQuotientCosetWeightEnumerator F (glReedMullerQuotientRep F r n A u) =
      reedMullerQuotientCosetWeightEnumerator F u := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp

end CosetWeightEnumerator

/-! ### 3. Nonlinearity $d_r(f)$, covering radius $\rho_r(n)$, and relative covering radius
$\rho_{r_1, r_2}(n)$ -/

section NonlinearityAndCoveringRadius

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The **$r$-th order Reed–Muller nonlinearity**
$d_r(f) = \min_{q \in \mathcal{R}_q(r, n)} \mathrm{wt}(f + q)$ of a function
`f : (Fin n → F) → F`. -/
def reedMullerNonlinearity (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) : ℕ :=
  ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.image
    fun q ↦ hammingNorm (f + q)).min'
    (Finset.Nonempty.image
      ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r n).zero_mem⟩ _)

/-- Definitional formula for `ReedMuller.reedMullerNonlinearity`. -/
theorem reedMullerNonlinearity_def (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f =
      ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.image
        fun q ↦ hammingNorm (f + q)).min'
        (Finset.Nonempty.image
          ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r n).zero_mem⟩ _) :=
  (rfl)

/-- For every codeword `q ∈ reedMullerCode F r n`,
`reedMullerNonlinearity F r f ≤ hammingNorm (f + q)`. -/
theorem reedMullerNonlinearity_le_of_mem (r : ℤ) {n : ℕ} (f : (Fin n → F) → F)
    {q : (Fin n → F) → F} (hq : q ∈ reedMullerCode F r n) :
    reedMullerNonlinearity F r f ≤ hammingNorm (f + q) :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr hq, rfl⟩)

/-- The $r$-th order nonlinearity of `f` is at most the Hamming weight of `f`. -/
theorem reedMullerNonlinearity_le_hammingNorm (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f ≤ hammingNorm f := by
  simpa using reedMullerNonlinearity_le_of_mem F r f (reedMullerCode F r n).zero_mem

/-- There exists a codeword `q ∈ reedMullerCode F r n` attaining
`hammingNorm (f + q) = reedMullerNonlinearity F r f`. -/
theorem exists_mem_reedMullerCode_hammingNorm_eq (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    ∃ q ∈ reedMullerCode F r n, hammingNorm (f + q) = reedMullerNonlinearity F r f := by
  have hmem := Finset.min'_mem
    ((reedMullerCode F r n : Set ((Fin n → F) → F)).toFinite.toFinset.image
      fun q ↦ hammingNorm (f + q))
    (Finset.Nonempty.image
      ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r n).zero_mem⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hnorm⟩
  exact ⟨q, (Set.Finite.mem_toFinset _).mp hq, hnorm⟩

/-- `reedMullerNonlinearity F r f` agrees with the point-to-code distance
`TauCeti.hammingDistInf f (reedMullerCode F r n : Set ((Fin n → F) → F))`. -/
theorem reedMullerNonlinearity_eq_hammingDistInf (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f =
      hammingDistInf f (reedMullerCode F r n : Set ((Fin n → F) → F)) := by
  have hne : (reedMullerCode F r n : Set ((Fin n → F) → F)).Nonempty :=
    ⟨0, (reedMullerCode F r n).zero_mem⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf f hne
    rw [← hdist, hammingDist_eq_hammingNorm_sub, sub_eq_add_neg]
    exact reedMullerNonlinearity_le_of_mem F r f ((reedMullerCode F r n).neg_mem hc)
  · obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r f
    have hle := hammingDistInf_le (y := f) (C := (reedMullerCode F r n : Set ((Fin n → F) → F)))
      ((reedMullerCode F r n).neg_mem hq)
    rwa [hammingDist_eq_hammingNorm_sub, sub_neg_eq_add, hnorm] at hle

/-- `reedMullerNonlinearity F r f` agrees with the coset weight
`TauCeti.LinearCode.cosetWeight (reedMullerCode F r n) (Submodule.Quotient.mk f)`. -/
theorem reedMullerNonlinearity_eq_cosetWeight (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f =
      LinearCode.cosetWeight (reedMullerCode F r n) (Submodule.Quotient.mk f) :=
  (reedMullerNonlinearity_eq_hammingDistInf F r f).trans
    (LinearCode.cosetWeight_mk_eq_hammingDistInf (reedMullerCode F r n) f).symm

/-- `reedMullerNonlinearity F r f = 0` if and only if `f ∈ reedMullerCode F r n`. -/
@[simp, grind =]
theorem reedMullerNonlinearity_eq_zero_iff (r : ℤ) {n : ℕ} (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f = 0 ↔ f ∈ reedMullerCode F r n := by
  constructor
  · intro h0
    obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r f
    rw [h0, hammingNorm_eq_zero] at hnorm
    have hf : f = -q := eq_neg_of_add_eq_zero_left hnorm
    rw [hf]
    exact (reedMullerCode F r n).neg_mem hq
  · intro hf
    have hle := reedMullerNonlinearity_le_of_mem F r f ((reedMullerCode F r n).neg_mem hf)
    simpa using hle

/-- The $r$-th order nonlinearity of the zero function is $0$. -/
@[simp]
theorem reedMullerNonlinearity_zero (r : ℤ) (n : ℕ) :
    reedMullerNonlinearity F r (0 : (Fin n → F) → F) = 0 :=
  (reedMullerNonlinearity_eq_zero_iff F r 0).mpr (reedMullerCode F r n).zero_mem

/-- Translating `f` by a codeword `q ∈ reedMullerCode F r n` leaves
`reedMullerNonlinearity F r f` unchanged. -/
theorem reedMullerNonlinearity_add_mem (r : ℤ) {n : ℕ} (f : (Fin n → F) → F)
    {q : (Fin n → F) → F} (hq : q ∈ reedMullerCode F r n) :
    reedMullerNonlinearity F r (f + q) = reedMullerNonlinearity F r f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨q', hq', hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r f
    have hmem : -q + q' ∈ reedMullerCode F r n :=
      (reedMullerCode F r n).add_mem ((reedMullerCode F r n).neg_mem hq) hq'
    have heq : f + q + (-q + q') = f + q' := by abel
    calc
      reedMullerNonlinearity F r (f + q) ≤ hammingNorm (f + q + (-q + q')) :=
        reedMullerNonlinearity_le_of_mem F r (f + q) hmem
      _ = reedMullerNonlinearity F r f := by rw [heq, hnorm]
  · obtain ⟨q', hq', hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r (f + q)
    have hmem : q + q' ∈ reedMullerCode F r n := (reedMullerCode F r n).add_mem hq hq'
    calc
      reedMullerNonlinearity F r f ≤ hammingNorm (f + (q + q')) :=
        reedMullerNonlinearity_le_of_mem F r f hmem
      _ = reedMullerNonlinearity F r (f + q) := by rw [← add_assoc, hnorm]

/-- `reedMullerNonlinearity F r` is invariant under the affine action `aglFuncRep F n σ`. -/
@[simp]
theorem reedMullerNonlinearity_aglFuncRep (r : ℤ) {n : ℕ}
    (σ : affineGeneralLinearGroup n F) (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r (aglFuncRep F n σ f) = reedMullerNonlinearity F r f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r f
    calc
      reedMullerNonlinearity F r (aglFuncRep F n σ f)
        ≤ hammingNorm (aglFuncRep F n σ f + aglFuncRep F n σ q) :=
          reedMullerNonlinearity_le_of_mem F r _ (aglFuncRep_mem_reedMullerCode F σ hq)
      _ = reedMullerNonlinearity F r f := by
          rw [← map_add, hammingNorm_aglFuncRep, hnorm]
  · obtain ⟨q, hq, hnorm⟩ :=
      exists_mem_reedMullerCode_hammingNorm_eq F r (aglFuncRep F n σ f)
    have hact : aglFuncRep F n σ (f + aglFuncRep F n σ⁻¹ q) = aglFuncRep F n σ f + q := by
      rw [map_add, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    calc
      reedMullerNonlinearity F r f
        ≤ hammingNorm (f + aglFuncRep F n σ⁻¹ q) :=
          reedMullerNonlinearity_le_of_mem F r f (aglFuncRep_mem_reedMullerCode F σ⁻¹ hq)
      _ = reedMullerNonlinearity F r (aglFuncRep F n σ f) := by
          rw [← hammingNorm_aglFuncRep F n σ, hact, hnorm]

/-- `reedMullerNonlinearity F r` is invariant under the linear action `glFuncRep F n A`. -/
@[simp]
theorem reedMullerNonlinearity_glFuncRep (r : ℤ) {n : ℕ}
    (A : GL (Fin n) F) (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r (glFuncRep F n A f) = reedMullerNonlinearity F r f := by
  rw [← aglFuncRep_glToAGLHom, reedMullerNonlinearity_aglFuncRep]

/-- The coset weight multiplicity at weight $w = d_r(f)$ is strictly positive. -/
theorem reedMullerCosetWeightMultiplicity_reedMullerNonlinearity_pos (r : ℤ) {n : ℕ}
    (f : (Fin n → F) → F) :
    0 < reedMullerCosetWeightMultiplicity F r f (reedMullerNonlinearity F r f) := by
  rw [reedMullerCosetWeightMultiplicity_def, Finset.card_pos]
  obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r f
  exact ⟨q, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq, hnorm⟩⟩

/-- Every weight $w < d_r(f)$ has coset weight multiplicity $0$ in $f + \mathcal{R}_q(r, n)$. -/
theorem reedMullerCosetWeightMultiplicity_eq_zero_of_lt (r : ℤ) {n : ℕ}
    (f : (Fin n → F) → F) {w : ℕ} (hw : w < reedMullerNonlinearity F r f) :
    reedMullerCosetWeightMultiplicity F r f w = 0 := by
  rw [reedMullerCosetWeightMultiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq hnorm
  have hle := reedMullerNonlinearity_le_of_mem F r f ((Set.Finite.mem_toFinset _).mp hq)
  omega

/-- Because the Reed–Muller filtration is increasing in `r`, `reedMullerNonlinearity F r f` is
antitone in `r`. -/
@[gcongr]
theorem reedMullerNonlinearity_anti {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) {n : ℕ}
    (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r₂ f ≤ reedMullerNonlinearity F r₁ f := by
  obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r₁ f
  exact (reedMullerNonlinearity_le_of_mem F r₂ f (reedMullerCode_mono F hr n hq)).trans hnorm.le

/-- The $(r - 1)$-st order nonlinearity $d_{r - 1}$ descended to the homogeneous quotient
`reedMullerQuotient F r n`. -/
def reedMullerQuotientNonlinearity {r n : ℕ} (u : reedMullerQuotient F r n) : ℕ :=
  Quotient.liftOn' u (fun f ↦ reedMullerNonlinearity F ((r : ℤ) - 1) f.val)
    fun a b hab ↦ by
      have hmem : a.val - b.val ∈ reedMullerCode F ((r : ℤ) - 1) n :=
        Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp (Quotient.sound hab))
      have heq : a.val = b.val + (a.val - b.val) := by abel
      rw [heq, reedMullerNonlinearity_add_mem F ((r : ℤ) - 1) b.val hmem]

@[simp, grind =]
theorem reedMullerQuotientNonlinearity_mk {r n : ℕ} (f : reedMullerCode F (r : ℤ) n) :
    reedMullerQuotientNonlinearity F (Submodule.Quotient.mk f : reedMullerQuotient F r n) =
      reedMullerNonlinearity F ((r : ℤ) - 1) f.val :=
  (rfl)

/-- The quotient nonlinearity of `0 : reedMullerQuotient F r n` is $0$. -/
@[simp]
theorem reedMullerQuotientNonlinearity_zero (r n : ℕ) :
    reedMullerQuotientNonlinearity F (0 : reedMullerQuotient F r n) = 0 :=
  reedMullerNonlinearity_zero F ((r : ℤ) - 1) n

/-- `reedMullerQuotientNonlinearity F u = 0` if and only if `u = 0` in
`reedMullerQuotient F r n`. -/
@[simp, grind =]
theorem reedMullerQuotientNonlinearity_eq_zero_iff {r n : ℕ} (u : reedMullerQuotient F r n) :
    reedMullerQuotientNonlinearity F u = 0 ↔ u = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [reedMullerQuotientNonlinearity_mk, reedMullerNonlinearity_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

/-- `reedMullerQuotientNonlinearity` is invariant under the $\mathrm{GL}(n, F)$-action
`glReedMullerQuotientRep` on `reedMullerQuotient F r n`. -/
@[simp]
theorem reedMullerQuotientNonlinearity_glReedMullerQuotientRep {r n : ℕ}
    (A : GL (Fin n) F) (u : reedMullerQuotient F r n) :
    reedMullerQuotientNonlinearity F (glReedMullerQuotientRep F r n A u) =
      reedMullerQuotientNonlinearity F u := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp

/-- The **covering radius** $\rho_r(n) = \max_{f \in F^{F^n}} d_r(f)$ of the generalized
Reed–Muller code `TauCeti.reedMullerCode F r n`. -/
def reedMullerCoveringRadius (r : ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.image fun f : (Fin n → F) → F ↦ reedMullerNonlinearity F r f).max'
    (Finset.univ_nonempty.image _)

/-- Definitional formula for `ReedMuller.reedMullerCoveringRadius`. -/
theorem reedMullerCoveringRadius_def (r : ℤ) (n : ℕ) :
    reedMullerCoveringRadius F r n =
      (Finset.univ.image fun f : (Fin n → F) → F ↦ reedMullerNonlinearity F r f).max'
        (Finset.univ_nonempty.image _) :=
  (rfl)

/-- Every function `f : (Fin n → F) → F` has $r$-th order nonlinearity at most
`reedMullerCoveringRadius F r n`. -/
theorem reedMullerNonlinearity_le_reedMullerCoveringRadius (r : ℤ) {n : ℕ}
    (f : (Fin n → F) → F) :
    reedMullerNonlinearity F r f ≤ reedMullerCoveringRadius F r n :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩)

/-- There exists a function `f : (Fin n → F) → F` attaining
`reedMullerNonlinearity F r f = reedMullerCoveringRadius F r n`. -/
theorem exists_reedMullerNonlinearity_eq_reedMullerCoveringRadius (r : ℤ) (n : ℕ) :
    ∃ f : (Fin n → F) → F, reedMullerNonlinearity F r f = reedMullerCoveringRadius F r n := by
  have hmem := Finset.max'_mem
    (Finset.univ.image fun f : (Fin n → F) → F ↦ reedMullerNonlinearity F r f)
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨f, _, hf⟩
  exact ⟨f, hf⟩

/-- `reedMullerCoveringRadius F r n` coincides with the general covering radius
`TauCeti.coveringRadius (reedMullerCode F r n : Set ((Fin n → F) → F))`. -/
theorem reedMullerCoveringRadius_eq_coveringRadius (r : ℤ) (n : ℕ) :
    reedMullerCoveringRadius F r n =
      coveringRadius (reedMullerCode F r n : Set ((Fin n → F) → F)) := by
  have hne : (reedMullerCode F r n : Set ((Fin n → F) → F)).Nonempty :=
    ⟨0, (reedMullerCode F r n).zero_mem⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ := exists_reedMullerNonlinearity_eq_reedMullerCoveringRadius F r n
    rw [← hf, reedMullerNonlinearity_eq_hammingDistInf]
    exact hammingDistInf_le_coveringRadius hne f
  · rw [coveringRadius_le_iff hne]
    intro y
    obtain ⟨q, hq, hnorm⟩ := exists_mem_reedMullerCode_hammingNorm_eq F r y
    refine ⟨-q, (reedMullerCode F r n).neg_mem hq, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_comm (-q) y, hammingDist_eq_hammingNorm_sub, sub_neg_eq_add, hnorm]
    exact reedMullerNonlinearity_le_reedMullerCoveringRadius F r y

/-- Redundancy upper bound: `reedMullerCoveringRadius F r n` is at most
`|F|^n - Module.finrank F (reedMullerCode F r n)`. -/
theorem reedMullerCoveringRadius_le_pow_sub_finrank (r : ℤ) (n : ℕ) :
    reedMullerCoveringRadius F r n ≤
      Fintype.card F ^ n - Module.finrank F (reedMullerCode F r n) := by
  rw [reedMullerCoveringRadius_eq_coveringRadius]
  simpa using LinearCode.coveringRadius_le_card_sub_finrank (reedMullerCode F r n)

/-- When `n * (Fintype.card F - 1) ≤ r`, `reedMullerCode F r n = ⊤` and therefore its covering
radius is $0$. -/
theorem reedMullerCoveringRadius_eq_zero_of_ge {r : ℤ} {n : ℕ}
    (hr : (n * (Fintype.card F - 1) : ℤ) ≤ r) :
    reedMullerCoveringRadius F r n = 0 := by
  obtain ⟨f, hf⟩ := exists_reedMullerNonlinearity_eq_reedMullerCoveringRadius F r n
  rw [← hf, reedMullerNonlinearity_eq_zero_iff, reedMullerCode_eq_top_of_le F hr]
  trivial

/-- The **relative covering radius**
$\rho_{r_1, r_2}(n) = \max_{f \in \mathcal{R}_q(r_2, n)} d_{r_1}(f)$ of `reedMullerCode F r₁ n`
inside `reedMullerCode F r₂ n`. -/
def reedMullerRelativeCoveringRadius (r₁ r₂ : ℤ) (n : ℕ) : ℕ :=
  ((reedMullerCode F r₂ n : Set ((Fin n → F) → F)).toFinite.toFinset.image
    fun f ↦ reedMullerNonlinearity F r₁ f).max'
    (Finset.Nonempty.image
      ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r₂ n).zero_mem⟩ _)

/-- Definitional formula for `ReedMuller.reedMullerRelativeCoveringRadius`. -/
theorem reedMullerRelativeCoveringRadius_def (r₁ r₂ : ℤ) (n : ℕ) :
    reedMullerRelativeCoveringRadius F r₁ r₂ n =
      ((reedMullerCode F r₂ n : Set ((Fin n → F) → F)).toFinite.toFinset.image
        fun f ↦ reedMullerNonlinearity F r₁ f).max'
        (Finset.Nonempty.image
          ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r₂ n).zero_mem⟩ _) :=
  (rfl)

/-- Every codeword `f ∈ reedMullerCode F r₂ n` has $r_1$-st order nonlinearity at most
`reedMullerRelativeCoveringRadius F r₁ r₂ n`. -/
theorem reedMullerNonlinearity_le_reedMullerRelativeCoveringRadius (r₁ r₂ : ℤ) {n : ℕ}
    {f : (Fin n → F) → F} (hf : f ∈ reedMullerCode F r₂ n) :
    reedMullerNonlinearity F r₁ f ≤ reedMullerRelativeCoveringRadius F r₁ r₂ n :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨f, (Set.Finite.mem_toFinset _).mpr hf, rfl⟩)

/-- There exists a codeword `f ∈ reedMullerCode F r₂ n` attaining
`reedMullerNonlinearity F r₁ f = reedMullerRelativeCoveringRadius F r₁ r₂ n`. -/
theorem exists_mem_reedMullerNonlinearity_eq_reedMullerRelativeCoveringRadius
    (r₁ r₂ : ℤ) (n : ℕ) :
    ∃ f ∈ reedMullerCode F r₂ n,
      reedMullerNonlinearity F r₁ f = reedMullerRelativeCoveringRadius F r₁ r₂ n := by
  have hmem := Finset.max'_mem
    ((reedMullerCode F r₂ n : Set ((Fin n → F) → F)).toFinite.toFinset.image
      fun f ↦ reedMullerNonlinearity F r₁ f)
    (Finset.Nonempty.image
      ⟨0, (Set.Finite.mem_toFinset _).mpr (reedMullerCode F r₂ n).zero_mem⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨f, hf, hnorm⟩
  exact ⟨f, (Set.Finite.mem_toFinset _).mp hf, hnorm⟩

/-- The relative covering radius $\rho_{r_1, r_2}(n)$ is bounded above by the covering radius
$\rho_{r_1}(n)$. -/
theorem reedMullerRelativeCoveringRadius_le_reedMullerCoveringRadius (r₁ r₂ : ℤ) (n : ℕ) :
    reedMullerRelativeCoveringRadius F r₁ r₂ n ≤ reedMullerCoveringRadius F r₁ n := by
  obtain ⟨f, _, hf⟩ :=
    exists_mem_reedMullerNonlinearity_eq_reedMullerRelativeCoveringRadius F r₁ r₂ n
  rw [← hf]
  exact reedMullerNonlinearity_le_reedMullerCoveringRadius F r₁ f

/-- Whenever `r₂ ≤ r₁`, `reedMullerCode F r₂ n ≤ reedMullerCode F r₁ n`, so the relative covering
radius $\rho_{r_1, r_2}(n)$ vanishes. -/
theorem reedMullerRelativeCoveringRadius_eq_zero_of_le {r₁ r₂ : ℤ} (hr : r₂ ≤ r₁) (n : ℕ) :
    reedMullerRelativeCoveringRadius F r₁ r₂ n = 0 := by
  obtain ⟨f, hf_mem, hf_eq⟩ :=
    exists_mem_reedMullerNonlinearity_eq_reedMullerRelativeCoveringRadius F r₁ r₂ n
  rw [← hf_eq, reedMullerNonlinearity_eq_zero_iff]
  exact reedMullerCode_mono F hr n hf_mem

/-- For $r \in \mathbb{N}$, the adjacent relative covering radius $\rho_{r, r + 1}(n)$ equals the
maximum of `reedMullerQuotientNonlinearity F` across the homogeneous quotient
`reedMullerQuotient F (r + 1) n`. -/
theorem reedMullerRelativeCoveringRadius_succ_eq_max_quotient (r n : ℕ)
    [Fintype (reedMullerQuotient F (r + 1) n)] :
    reedMullerRelativeCoveringRadius F (r : ℤ) ((r : ℤ) + 1) n =
      (Finset.univ.image fun u : reedMullerQuotient F (r + 1) n ↦
        reedMullerQuotientNonlinearity F u).max' (Finset.univ_nonempty.image _) := by
  have himg :
      ((reedMullerCode F ((r : ℤ) + 1) n : Set ((Fin n → F) → F)).toFinite.toFinset.image
        fun f ↦ reedMullerNonlinearity F (r : ℤ) f) =
      (Finset.univ.image fun u : reedMullerQuotient F (r + 1) n ↦
        reedMullerQuotientNonlinearity F u) := by
    ext d
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_univ,
      true_and]
    have hidx : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hf' : f ∈ reedMullerCode F ((r + 1 : ℕ) : ℤ) n := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      refine ⟨Submodule.Quotient.mk ⟨f, hf'⟩, ?_⟩
      rw [reedMullerQuotientNonlinearity_mk, hidx]
    · rintro ⟨u, rfl⟩
      obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      refine ⟨f, ?_, ?_⟩
      · simpa [Nat.cast_add, Nat.cast_one] using hf
      · rw [reedMullerQuotientNonlinearity_mk, hidx]
  simp_rw [reedMullerRelativeCoveringRadius_def, himg]

end NonlinearityAndCoveringRadius

section SharpnessWitness

/-- Sharpness witness for `reedMullerRelativeCoveringRadius_eq_zero_of_le`: when $r_1 = 0 < 1 = r_2$
over $\mathbb{F}_2$ in $n = 1$ variable, $\rho_{0, 1}(1) = 1 > 0$. -/
theorem reedMullerRelativeCoveringRadius_zmod_two_zero_one_one :
    reedMullerRelativeCoveringRadius (ZMod 2) 0 1 1 = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, _, hfeq⟩ :=
      exists_mem_reedMullerNonlinearity_eq_reedMullerRelativeCoveringRadius (ZMod 2) 0 1 1
    rw [← hfeq]
    let q : (Fin 1 → ZMod 2) → ZMod 2 := (-f 0) • monomialFun (ZMod 2) (0 : Fin 1 → ℕ)
    have hq_mem : q ∈ reedMullerCode (ZMod 2) 0 1 := by
      refine Submodule.smul_mem _ _ (monomialFun_mem_reedMullerCode (ZMod 2) ?_ (by simp))
      rw [mem_reducedExponents_iff, ZMod.card]
      intro _
      simp
    refine (reedMullerNonlinearity_le_of_mem (ZMod 2) 0 f hq_mem).trans ?_
    have h0 : (f + q) 0 = 0 := by
      change f 0 + -f 0 * monomialFun (ZMod 2) (0 : Fin 1 → ℕ) 0 = 0
      rw [monomialFun_zero, Pi.one_apply, mul_one, add_neg_cancel]
    have hsub : (Finset.univ.filter fun x : Fin 1 → ZMod 2 ↦ (f + q) x ≠ 0) ⊆
        Finset.univ.erase 0 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      exact ⟨fun h ↦ hx (h ▸ h0), trivial⟩
    calc
      hammingNorm (f + q) ≤ #(Finset.univ.erase (0 : Fin 1 → ZMod 2)) :=
        Finset.card_le_card hsub
      _ = 1 := by simp [ZMod.card]
  · have hi : (fun _ : Fin 1 ↦ 1) ∈ reducedExponentsOfSum (Fintype.card (ZMod 2)) 1 1 := by
      rw [mem_reducedExponentsOfSum_iff, ZMod.card]
      decide
    let f : (Fin 1 → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (fun _ : Fin 1 ↦ 1)
    have hf_mem1 : f ∈ reedMullerCode (ZMod 2) 1 1 :=
      monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by decide)
    have hf_not_mem0 : f ∉ reedMullerCode (ZMod 2) 0 1 := by
      intro hf0
      have hzero : reedMullerQuotientBasis (ZMod 2) 1 1 ⟨fun _ ↦ 1, hi⟩ = 0 := by
        rw [reedMullerQuotientBasis_apply, reedMullerQuotientMonomial_def,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        simpa using hf0
      exact (reedMullerQuotientBasis (ZMod 2) 1 1).ne_zero ⟨fun _ ↦ 1, hi⟩ hzero
    have hne : reedMullerNonlinearity (ZMod 2) 0 f ≠ 0 := by
      rw [Ne, reedMullerNonlinearity_eq_zero_iff]
      exact hf_not_mem0
    have hle := reedMullerNonlinearity_le_reedMullerRelativeCoveringRadius (ZMod 2) 0 1 hf_mem1
    omega

end SharpnessWitness

section ScopedInstances

/-- `TauCeti.reedMullerQuotient F r n` is a `Fintype` via its basis equivalence with functions on
`TauCeti.reducedExponentsOfSum (Fintype.card F) n r`. -/
scoped instance instReedMullerWeightEnumeratorFintypeQuotient
    (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    Fintype (reedMullerQuotient F r n) :=
  Fintype.ofEquiv _ (reedMullerQuotientBasis F r n).equivFun.symm.toEquiv

end ScopedInstances

end ReedMuller
