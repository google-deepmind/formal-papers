module

public import PaperLib.InformationTheory.Coding.ShiftRegister.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Periodic LFSRs, Minimal Polynomials, Blahut's Theorem, and Periodic $2$-Adic Complexity

Algebraic theory of strictly periodic sequences over fields and binary alphabets:
1. **Periodic extension & generating polynomials (`PaperLib.InformationTheory.periodicExtend`,
   `PaperLib.InformationTheory.seqPoly`, `PaperLib.InformationTheory.revSeqPoly`)**: periodic
   extension of finite words `Fin N → α`, forward and reversed generating polynomials in `F[X]`,
   degree bounds, evaluation identities, and relation to `PaperLib.InformationTheory.dyadicEval`.
2. **Periodic LFSRs & minimal polynomials (`PaperLib.InformationTheory.IsPeriodicLFSR`,
   `PaperLib.InformationTheory.periodicMinPoly`,
   `PaperLib.InformationTheory.periodicGenQuotPoly`,
   `PaperLib.InformationTheory.periodicLinearComplexity`)**: monic feedback polynomials,
   divisibility $(X^N - 1) \mid f(X)\,\mathrm{revSeqPoly}(s)$ and
   $(X^N - 1) \mid f^{\mathrm{rev}}(X)\,\mathrm{seqPoly}(s)$, uniqueness and divisibility minimality
   of `periodicMinPoly`, degree formula $N - \deg \gcd(X^N - 1, \mathrm{seqPoly}(s))$, and
   field-extension invariance.
3. **Blahut's root-counting theorem (`PaperLib.InformationTheory.X_pow_sub_one_eq_prod_roots`,
   `PaperLib.InformationTheory.periodicGenQuotPoly_eq_prod_nonroots`,
   `PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_card_roots`,
   `PaperLib.InformationTheory.periodicMinPoly_eq_periodicGenQuotPoly_of_root_neg_symm`)**:
   factorization over primitive $N$th roots of unity, Blahut's root-counting formula, and
   coincidence of `periodicMinPoly` and `periodicGenQuotPoly` under inverse-root symmetry.
4. **Periodic $2$-adic complexity (`PaperLib.InformationTheory.periodicRationalDenom`,
   `PaperLib.InformationTheory.periodicRationalNum`,
   `PaperLib.InformationTheory.periodicTwoAdicComplexity`,
   `PaperLib.InformationTheory.periodicTwoAdicComplexityFloor`)**: Klapper--Goresky reduced
   rational representation $-p / q = -S_N / (2^N - 1)$, oddness and coprimality, `Nat.log 2`
   floor relation, upper bounds, prefix rational representations, eventual stabilization for
   $M \ge 2 N + 1$, and concrete witnesses.

## Main definitions

* `PaperLib.InformationTheory.periodicExtend`, `PaperLib.InformationTheory.seqPoly`,
  `PaperLib.InformationTheory.revSeqPoly`: periodic extension and generating polynomials.
* `PaperLib.InformationTheory.IsPeriodicLFSR`, `PaperLib.InformationTheory.periodicMinPoly`,
  `PaperLib.InformationTheory.periodicGenQuotPoly`,
  `PaperLib.InformationTheory.periodicLinearComplexity`: periodic LFSR feedback polynomials,
  minimal and quotient polynomials, and periodic linear complexity.
* `PaperLib.InformationTheory.periodicRationalDenom`,
  `PaperLib.InformationTheory.periodicRationalNum`,
  `PaperLib.InformationTheory.periodicTwoAdicComplexity`,
  `PaperLib.InformationTheory.periodicTwoAdicComplexityFloor`: reduced rational representation and
  periodic $2$-adic complexity with its integer floor.

## Main results

* `PaperLib.InformationTheory.seqPoly_intCast_eval_two`: dyadic evaluation recovery at `X = 2`.
* `PaperLib.InformationTheory.isPeriodicLFSR_iff_dvd_reverse_mul`,
  `PaperLib.InformationTheory.periodicMinPoly_dvd_of_isPeriodicLFSR`,
  `PaperLib.InformationTheory.eq_periodicMinPoly_of_isPeriodicLFSR`,
  `PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_natDegree_gcd`,
  `PaperLib.InformationTheory.periodicLinearComplexity_map`: characterization, minimality, degree
  formula, and field-extension invariance of periodic linear complexity.
* `PaperLib.InformationTheory.X_pow_sub_one_eq_prod_roots`,
  `PaperLib.InformationTheory.periodicGenQuotPoly_eq_prod_nonroots`,
  `PaperLib.InformationTheory.periodicLinearComplexity_eq_sub_card_roots`,
  `PaperLib.InformationTheory.periodicMinPoly_eq_periodicGenQuotPoly_of_root_neg_symm`: Blahut's
  root-counting theorem and symmetry coincidence of `periodicMinPoly` and `periodicGenQuotPoly`.
* `PaperLib.InformationTheory.dyadicEval_div_two_pow_sub_one_eq`,
  `PaperLib.InformationTheory.isRationalRep_prefixSeq_periodicExtend_mul`,
  `PaperLib.InformationTheory.rationalComplexity_prefixSeq_periodicExtend_eq`,
  `PaperLib.InformationTheory.twoAdicComplexity_prefixSeq_periodicExtend_eq`: reduced rational
  identities and eventual stabilization of prefix complexity for $M \ge 2 N + 1$.

## References

* S. W. Golomb, *Shift Register Sequences*, World Scientific, 2014, doi:10.1142/9361.
* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  doi:10.1017/CBO9780511525926.
* H. Xiong, L. Qu, and C. Li, *A new method to compute the 2-adic complexity of binary sequences*,
  IEEE Trans. Inform. Theory **60** (2014), 2399–2406, doi:10.1109/TIT.2014.2304451.
* H. Hu, *Comments on “A New Method to Compute the 2-Adic Complexity of Binary Sequences”*,
  IEEE Trans. Inform. Theory (2014), doi:10.1109/TIT.2014.2336843.
* Yan Wang, Xilin Han, Weiqiong Wang, Ziling Heng, *Linear complexity over ${\mathbb{F}_{{q}}}$
  and 2-adic complexity of a class of binary generalized cyclotomic sequences with low-value
  autocorrelation*, arXiv:2109.02095 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset

namespace PaperLib.InformationTheory

/-! ### Periodic Extension and Generating Polynomials -/

section PeriodicExtension

/-- Periodic extension of `s : Fin N → α` (`N ≠ 0`) to `ℕ → α` via `t ↦ s (t % N)`. -/
def periodicExtend {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) (t : ℕ) : α :=
  s ⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩

/-- Defining equation for `periodicExtend`. -/
theorem periodicExtend_def {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) (t : ℕ) :
    periodicExtend s t = s ⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩ := by rfl

@[simp, grind =]
theorem periodicExtend_apply_lt {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) {t : ℕ}
    (ht : t < N) : periodicExtend s t = s ⟨t, ht⟩ := by
  simp [periodicExtend_def, Nat.mod_eq_of_lt ht]

@[simp, grind =]
theorem periodicExtend_add_period {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) (t : ℕ) :
    periodicExtend s (t + N) = periodicExtend s t := by simp [periodicExtend_def, Nat.add_mod_right]

/-- `periodicExtend s` is periodic with period `N`. -/
theorem periodicExtend_periodic {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) :
    Function.Periodic (periodicExtend s) N := periodicExtend_add_period s

/-- Adding any multiple `k * N` leaves `periodicExtend s` unchanged. -/
theorem periodicExtend_add_mul_period {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) (t k : ℕ) :
    periodicExtend s (t + k * N) = periodicExtend s t := by
  simp [periodicExtend_def, Nat.add_mul_mod_self_right]

/-- Reducing the index modulo `N` leaves `periodicExtend s` unchanged. -/
theorem periodicExtend_mod {α : Type*} {N : ℕ} [NeZero N] (s : Fin N → α) (t : ℕ) :
    periodicExtend s (t % N) = periodicExtend s t := by simp [periodicExtend_def]

@[simp]
theorem periodicExtend_zero {α : Type*} [Zero α] {N : ℕ} [NeZero N] :
    periodicExtend (0 : Fin N → α) = 0 := by rfl

/-- Extracting the length-`N` prefix of `periodicExtend s` recovers `s`. -/
theorem prefixSeq_periodicExtend_eq {N : ℕ} [NeZero N] (s : Fin N → Fin 2) :
    prefixSeq (periodicExtend s) N = s := by
  funext i; rw [prefixSeq_apply]; exact periodicExtend_apply_lt s i.isLt

end PeriodicExtension

section GeneratingPolynomials

/-- Generating polynomial $\sum_{t = 0}^{N - 1} s_t X^t \in F[X]$ of `s : Fin N → F`. -/
noncomputable def seqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) : F[X] :=
  ∑ t : Fin N, C (s t) * X ^ (t : ℕ)

/-- Reversed generating polynomial $\sum_{t = 0}^{N - 1} s_t X^{N - 1 - t} \in F[X]$ of
`s : Fin N → F`. -/
noncomputable def revSeqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) : F[X] :=
  ∑ t : Fin N, C (s t) * X ^ (N - 1 - (t : ℕ))

/-- Defining equation for `seqPoly`. -/
theorem seqPoly_def {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) :
    seqPoly s = ∑ t : Fin N, C (s t) * X ^ (t : ℕ) := by rfl

/-- Defining equation for `revSeqPoly`. -/
theorem revSeqPoly_def {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) :
    revSeqPoly s = ∑ t : Fin N, C (s t) * X ^ (N - 1 - (t : ℕ)) := by rfl

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply]

@[simp, grind =]
theorem coeff_seqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) (n : ℕ) :
    (seqPoly s).coeff n = if h : n < N then s ⟨n, h⟩ else 0 := by
  classical
  rw [seqPoly_def, coeff_finset_sum]; split_ifs with hn
  · exact (Finset.sum_eq_single ⟨n, hn⟩
      (fun b _ hb ↦ by simp [coeff_C_mul, coeff_X_pow, Ne.symm (Fin.val_ne_of_ne hb)])
      fun hmem ↦ (hmem (Finset.mem_univ _)).elim).trans (by simp)
  · exact Finset.sum_eq_zero fun b _ ↦ by
      simp [coeff_C_mul, coeff_X_pow, show n ≠ (b : ℕ) by omega]

@[simp, grind =]
theorem coeff_revSeqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) (n : ℕ) :
    (revSeqPoly s).coeff n = if h : n < N then s ⟨N - 1 - n, by omega⟩ else 0 := by
  classical
  rw [revSeqPoly_def, coeff_finset_sum]; split_ifs with hn
  · refine (Finset.sum_eq_single ⟨N - 1 - n, by omega⟩ (fun b _ hb ↦ ?_)
      fun hmem ↦ (hmem (Finset.mem_univ _)).elim).trans
      (by simp [show N - 1 - (N - 1 - n) = n by omega])
    have hne : N - 1 - (b : ℕ) ≠ n := fun h ↦ hb (Fin.ext (by have := b.isLt; dsimp only; omega))
    simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
  · exact Finset.sum_eq_zero fun b _ ↦ by
      simp [coeff_C_mul, coeff_X_pow, show n ≠ N - 1 - (b : ℕ) by omega]

@[simp]
theorem seqPoly_zero {F : Type*} [Semiring F] {N : ℕ} :
    seqPoly (0 : Fin N → F) = 0 := by ext; simp

@[simp]
theorem revSeqPoly_zero {F : Type*} [Semiring F] {N : ℕ} :
    revSeqPoly (0 : Fin N → F) = 0 := by ext; simp

/-- `seqPoly s = 0` if and only if `s = 0`. -/
theorem seqPoly_eq_zero_iff {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) :
    seqPoly s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, seqPoly_zero]⟩
  simpa [i.isLt] using congrArg (fun p : F[X] ↦ p.coeff (i : ℕ)) h

/-- `revSeqPoly s = 0` if and only if `s = 0`. -/
theorem revSeqPoly_eq_zero_iff {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) :
    revSeqPoly s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, revSeqPoly_zero]⟩
  have hc := congrArg (fun p : F[X] ↦ p.coeff (N - 1 - (i : ℕ))) h
  simp only [coeff_revSeqPoly, show N - 1 - (i : ℕ) < N by omega, ↓reduceDIte, coeff_zero] at hc
  convert hc using 2; exact Fin.ext (by have := i.isLt; dsimp only; omega)

/-- Mapping coefficients along a ring homomorphism `ι` commutes with `seqPoly`. -/
theorem seqPoly_map {F K : Type*} [Semiring F] [Semiring K] (ι : F →+* K) {N : ℕ}
    (s : Fin N → F) : (seqPoly s).map ι = seqPoly (fun i ↦ ι (s i)) := by
  ext n; rw [coeff_map, coeff_seqPoly, coeff_seqPoly]; split_ifs <;> simp

/-- Mapping coefficients along a ring homomorphism `ι` commutes with `revSeqPoly`. -/
theorem revSeqPoly_map {F K : Type*} [Semiring F] [Semiring K] (ι : F →+* K) {N : ℕ}
    (s : Fin N → F) : (revSeqPoly s).map ι = revSeqPoly (fun i ↦ ι (s i)) := by
  ext n; rw [coeff_map, coeff_revSeqPoly, coeff_revSeqPoly]; split_ifs <;> simp

/-- For `0 < N`, the generating polynomial `seqPoly s` has `natDegree < N`. -/
theorem natDegree_seqPoly_lt {F : Type*} [Semiring F] {N : ℕ} (hN : 0 < N) (s : Fin N → F) :
    (seqPoly s).natDegree < N :=
  lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero (n := N - 1)).mpr
    fun n hn ↦ by rw [coeff_seqPoly, dite_eq_right (by omega)]) (by omega)

/-- For `0 < N`, the reversed generating polynomial `revSeqPoly s` has `natDegree < N`. -/
theorem natDegree_revSeqPoly_lt {F : Type*} [Semiring F] {N : ℕ} (hN : 0 < N) (s : Fin N → F) :
    (revSeqPoly s).natDegree < N :=
  lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero (n := N - 1)).mpr
    fun n hn ↦ by rw [coeff_revSeqPoly, dite_eq_right (by omega)]) (by omega)

/-- Evaluation of `seqPoly s` at `x : F`. -/
theorem eval_seqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) (x : F) :
    (seqPoly s).eval x = ∑ t : Fin N, s t * x ^ (t : ℕ) := by
  simp [seqPoly_def, eval_finsetSum]

/-- Evaluation of `revSeqPoly s` at `x : F`. -/
theorem eval_revSeqPoly {F : Type*} [Semiring F] {N : ℕ} (s : Fin N → F) (x : F) :
    (revSeqPoly s).eval x = ∑ t : Fin N, s t * x ^ (N - 1 - (t : ℕ)) := by
  simp [revSeqPoly_def, eval_finsetSum]

/-- Over a semifield, `(revSeqPoly s).eval x = x ^ (N - 1) * (seqPoly s).eval x⁻¹`
for `x ≠ 0`. -/
theorem eval_revSeqPoly_eq_pow_mul_eval_inv {F : Type*} [Semifield F] {N : ℕ}
    (s : Fin N → F) {x : F} (hx : x ≠ 0) :
    (revSeqPoly s).eval x = x ^ (N - 1) * (seqPoly s).eval x⁻¹ := by
  rw [eval_revSeqPoly, eval_seqPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpow : x ^ (N - 1) = x ^ (N - 1 - (t : ℕ)) * x ^ (t : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt t.isLt)]
  rw [mul_left_comm, hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

/-- Evaluating the integer generating polynomial of a binary word `s : Fin N → Fin 2` at `2`
recovers `dyadicEval s`. -/
theorem seqPoly_intCast_eval_two {N : ℕ} (s : Fin N → Fin 2) :
    (seqPoly (fun i ↦ (s i : ℤ))).eval 2 = dyadicEval s := by rw [eval_seqPoly, dyadicEval_def]

/-- For `N ≠ 0`, `revSeqPoly s` equals `Polynomial.reflect (N - 1) (seqPoly s)`. -/
theorem revSeqPoly_eq_reflect {F : Type*} [Semiring F] {N : ℕ} [NeZero N] (s : Fin N → F) :
    revSeqPoly s = Polynomial.reflect (N - 1) (seqPoly s) := by
  have hN : 0 < N := NeZero.pos N
  ext n; rw [coeff_revSeqPoly, coeff_reflect, coeff_seqPoly]; by_cases hn : n < N
  · rw [dite_eq_left hn, revAt_le (by omega), dite_eq_left (by omega)]
  · rw [dite_eq_right hn, revAt_eq_self_of_lt (by omega), dite_eq_right hn]

end GeneratingPolynomials

/-! ### Periodic LFSRs, Minimal Polynomials, and Linear Complexity -/

section PeriodicLFSR

private lemma monic_X_pow_sub_one {F : Type*} [Ring F] (N : ℕ) [NeZero N] :
    (X ^ N - 1 : F[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne N)

private lemma natDegree_X_pow_sub_one {F : Type*} [Ring F] [Nontrivial F] (N : ℕ) :
    (X ^ N - 1 : F[X]).natDegree = N := by rw [← C_1, natDegree_X_pow_sub_C]

private lemma gcd_X_pow_sub_one_ne_zero {F : Type*} [Field F] [DecidableEq F]
    (N : ℕ) [NeZero N] (P : F[X]) : EuclideanDomain.gcd (X ^ N - 1) P ≠ 0 :=
  fun h ↦ (monic_X_pow_sub_one N).ne_zero (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))

/-- A monic polynomial `f ∈ F[X]` is a periodic LFSR feedback polynomial for `s : Fin N → F` if
`periodicExtend s` satisfies the linear recurrence with characteristic polynomial `f`. -/
def IsPeriodicLFSR {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) (f : F[X]) : Prop :=
  f.Monic ∧
    ∀ t : ℕ,
      periodicExtend s (t + f.natDegree) =
        ∑ j ∈ Finset.range f.natDegree, (-f.coeff j) * periodicExtend s (t + j)

/-- Defining equation for `IsPeriodicLFSR`. -/
theorem isPeriodicLFSR_def {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) (f : F[X]) :
    IsPeriodicLFSR s f =
      (f.Monic ∧
        ∀ t : ℕ,
          periodicExtend s (t + f.natDegree) =
            ∑ j ∈ Finset.range f.natDegree, (-f.coeff j) * periodicExtend s (t + j)) := by rfl

@[grind =]
theorem isPeriodicLFSR_iff {F : Type*} [Field F] {N : ℕ} [NeZero N] {s : Fin N → F} {f : F[X]} :
    IsPeriodicLFSR s f ↔
      f.Monic ∧
        ∀ t : ℕ,
          periodicExtend s (t + f.natDegree) =
            ∑ j ∈ Finset.range f.natDegree, (-f.coeff j) * periodicExtend s (t + j) := Iff.rfl

private lemma isPeriodicLFSR_iff_sum_succ {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} :
    IsPeriodicLFSR s f ↔
      f.Monic ∧
        ∀ t : ℕ,
          ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * periodicExtend s (t + j) = 0 := by
  rw [isPeriodicLFSR_iff]; refine and_congr_right fun hf ↦ forall_congr' fun t ↦ ?_
  rw [Finset.sum_range_succ, hf.coeff_natDegree, one_mul]
  simp only [neg_mul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero, add_comm]

/-- Every periodic sequence of period `N` (`N ≠ 0`) is generated by `X ^ N - 1`. -/
theorem isPeriodicLFSR_X_pow_sub_one {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) :
    IsPeriodicLFSR s (X ^ N - 1 : F[X]) := by
  have hN : 0 < N := NeZero.pos N
  have hmon : (X ^ N - 1 : F[X]).Monic := monic_X_pow_sub_one N
  have hdeg : (X ^ N - 1 : F[X]).natDegree = N := natDegree_X_pow_sub_one N
  rw [isPeriodicLFSR_iff_sum_succ]; refine ⟨hmon, fun t ↦ ?_⟩
  have hlc : (X ^ N - 1 : F[X]).coeff N = 1 := by
    have h1 := hmon.coeff_natDegree; rwa [hdeg] at h1
  rw [show Finset.range ((X ^ N - 1 : F[X]).natDegree + 1) = Finset.range (N + 1) by rw [hdeg],
    Finset.sum_range_succ, hlc, one_mul]
  have hsum : ∑ j ∈ Finset.range N, (X ^ N - 1 : F[X]).coeff j * periodicExtend s (t + j) =
      -periodicExtend s t := by
    rw [Finset.sum_eq_single 0]
    · simp [coeff_X_pow, hN.ne]
    · intro j hj hj0
      simp [coeff_X_pow, (Finset.mem_range.mp hj).ne, coeff_one, hj0]
    · intro h0; exact (h0 (Finset.mem_range.mpr hN)).elim
  rw [hsum, periodicExtend_add_period]; ring

private noncomputable def foldModXN {F : Type*} [Semiring F] (N : ℕ) (P : F[X]) : F[X] :=
  ∑ n ∈ Finset.range (P.natDegree + 1), C (P.coeff n) * X ^ (n % N)

private lemma foldModXN_eq_sum_of_lt {F : Type*} [Semiring F] (N : ℕ) (P : F[X])
    {B : ℕ} (hB : P.natDegree < B) :
    foldModXN N P = ∑ n ∈ Finset.range B, C (P.coeff n) * X ^ (n % N) := by
  rw [foldModXN]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
  have hgt : P.natDegree < n := by simp only [Finset.mem_range] at hn; omega
  simp [coeff_eq_zero_of_natDegree_lt hgt]

private lemma foldModXN_add {F : Type*} [Semiring F] (N : ℕ) (P Q : F[X]) :
    foldModXN N (P + Q) = foldModXN N P + foldModXN N Q := by
  let B := max (P + Q).natDegree (max P.natDegree Q.natDegree) + 1
  rw [foldModXN_eq_sum_of_lt N (P + Q) (B := B) (by omega),
    foldModXN_eq_sum_of_lt N P (B := B) (by omega),
    foldModXN_eq_sum_of_lt N Q (B := B) (by omega), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_add, map_add, add_mul]

private lemma foldModXN_sum {F ι : Type*} [Semiring F] (N : ℕ) (s : Finset ι)
    (f : ι → F[X]) : foldModXN N (∑ i ∈ s, f i) = ∑ i ∈ s, foldModXN N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [foldModXN]
  | insert a s ha ih => rw [Finset.sum_insert ha, foldModXN_add, ih, Finset.sum_insert ha]

private lemma foldModXN_C_mul_X_pow {F : Type*} [Semiring F] (N : ℕ) (c : F) (k : ℕ) :
    foldModXN N (C c * X ^ k) = C c * X ^ (k % N) := by
  let B := max (C c * X ^ k).natDegree k + 1
  rw [foldModXN_eq_sum_of_lt N (C c * X ^ k) (B := B) (by omega), Finset.sum_eq_single k]
  · simp
  · intro n _ hnk; simp [coeff_C_mul, coeff_X_pow, hnk]
  · intro hk; exact (hk (Finset.mem_range.mpr (by omega))).elim

private lemma as_sum_C_mul_X_pow {F : Type*} [Semiring F] (P : F[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C (P.coeff n) * X ^ n := by
  conv_lhs => rw [as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [C_mul_X_pow_eq_monomial]

private lemma dvd_sub_foldModXN {F : Type*} [CommRing F] (N : ℕ) (P : F[X]) :
    (X ^ N - 1 : F[X]) ∣ P - foldModXN N P := by
  conv_rhs => arg 1; rw [as_sum_C_mul_X_pow P]
  rw [foldModXN, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun n _ ↦ ?_
  have hsplit : (X ^ n - X ^ (n % N) : F[X]) =
      X ^ (n % N) * ((X ^ N) ^ (n / N) - 1 ^ (n / N)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← mul_sub, hsplit]
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ N : F[X]) (1 : F[X]) (n / N)) (X ^ (n % N)))
    (C (P.coeff n))

private lemma coeff_foldModXN_of_ge {F : Type*} [Semiring F] (N : ℕ) [NeZero N] (P : F[X])
    {k : ℕ} (hk : N ≤ k) : (foldModXN N P).coeff k = 0 := by
  rw [foldModXN, coeff_finset_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hlt : n % N < k := lt_of_lt_of_le (Nat.mod_lt n (NeZero.pos N)) hk
  simp [coeff_C_mul, coeff_X_pow, hlt.ne']

private lemma dvd_X_pow_sub_one_iff_foldModXN_eq_zero {F : Type*} [Field F] (N : ℕ) [NeZero N]
    (P : F[X]) : (X ^ N - 1 : F[X]) ∣ P ↔ foldModXN N P = 0 := by
  have hsub := dvd_sub_foldModXN N P
  refine ⟨fun hdvd ↦ ?_, fun h0 ↦ ?_⟩
  · have hdvd' : (X ^ N - 1 : F[X]) ∣ foldModXN N P := by
      rw [show foldModXN N P = P - (P - foldModXN N P) by ring]; exact dvd_sub hdvd hsub
    by_contra hne
    have hdeg_le := natDegree_le_of_dvd hdvd' hne
    have hdeg_XN : (X ^ N - 1 : F[X]).natDegree = N := natDegree_X_pow_sub_one N
    have hdeg_lt : (foldModXN N P).natDegree < N := by
      rw [natDegree_lt_iff_degree_lt hne, degree_lt_iff_coeff_zero]
      exact fun k hk ↦ coeff_foldModXN_of_ge N P hk
    omega
  · rw [h0, sub_zero] at hsub; exact hsub

private lemma foldModXN_eq_zero_iff {F : Type*} [Semiring F] (N : ℕ) [NeZero N] (P : F[X]) :
    foldModXN N P = 0 ↔ ∀ r : Fin N, (foldModXN N P).coeff (r : ℕ) = 0 := by
  refine ⟨fun h r ↦ by rw [h, coeff_zero], fun h ↦ ?_⟩
  ext k; rw [coeff_zero]; by_cases hk : k < N
  · exact h ⟨k, hk⟩
  · exact coeff_foldModXN_of_ge N P (not_lt.mp hk)

private lemma coeff_foldModXN_mul_revSeqPoly {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) (f : F[X]) (r : Fin N) :
    (foldModXN N (f * revSeqPoly s)).coeff (r : ℕ) =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        f.coeff j * periodicExtend s ((N - 1 - (r : ℕ)) + j) := by
  have hprod :
      f * revSeqPoly s =
        ∑ j ∈ Finset.range (f.natDegree + 1), ∑ i : Fin N,
          C (f.coeff j * s i) * X ^ (j + (N - 1 - (i : ℕ))) := by
    conv_lhs => rw [as_sum_C_mul_X_pow f, revSeqPoly_def]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; ring
  rw [hprod, foldModXN_sum]; simp_rw [foldModXN_sum, foldModXN_C_mul_X_pow]
  rw [coeff_finset_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [coeff_finset_sum]
  let idx : ℕ := (N - 1 - (r : ℕ) + j) % N
  have hidx_lt : idx < N := Nat.mod_lt _ (NeZero.pos N)
  have hsum_eq : j + (N - 1 - idx) + idx = (r : ℕ) + (N - 1 - (r : ℕ) + j) := by omega
  have hmod_idx : (j + (N - 1 - idx)) % N = (r : ℕ) := by
    have h1 : (j + (N - 1 - idx) + idx) % N = ((r : ℕ) + idx) % N := by
      rw [hsum_eq, ← Nat.add_mod_mod]
    have h2 : (j + (N - 1 - idx)) % N = (r : ℕ) % N := Nat.ModEq.add_right_cancel' idx h1
    exact h2.trans (Nat.mod_eq_of_lt r.isLt)
  rw [Finset.sum_eq_single ⟨idx, hidx_lt⟩]
  · simp only [coeff_C_mul_X_pow, hmod_idx, ↓reduceIte, periodicExtend_def, idx]
  · intro i _ hi
    have hne : (r : ℕ) ≠ (j + (N - 1 - (i : ℕ))) % N := by
      intro heq; apply hi; ext
      have hsum_i : j + (N - 1 - (i : ℕ)) + (i : ℕ) = (r : ℕ) + (N - 1 - (r : ℕ) + j) := by
        have := i.isLt; omega
      have h1 : ((r : ℕ) + (i : ℕ)) % N = ((r : ℕ) + idx) % N := by
        conv_lhs => rw [heq, Nat.mod_add_mod, hsum_i]
        rw [← Nat.add_mod_mod]
      have h2 : (i : ℕ) % N = idx % N := Nat.ModEq.add_left_cancel' (r : ℕ) h1
      exact (Nat.mod_eq_of_lt i.isLt).symm.trans (h2.trans (Nat.mod_eq_of_lt hidx_lt))
    simp only [coeff_C_mul_X_pow, hne, ↓reduceIte]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- A monic polynomial `f` generates `periodicExtend s` if and only if
`(X ^ N - 1) ∣ f * revSeqPoly s`. -/
theorem isPeriodicLFSR_iff_dvd_mul_revSeqPoly {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} (hf : f.Monic) :
    IsPeriodicLFSR s f ↔ (X ^ N - 1 : F[X]) ∣ f * revSeqPoly s := by
  rw [isPeriodicLFSR_iff_sum_succ, dvd_X_pow_sub_one_iff_foldModXN_eq_zero,
    foldModXN_eq_zero_iff, and_iff_right hf]
  simp_rw [coeff_foldModXN_mul_revSeqPoly]
  refine ⟨fun h r ↦ h _, fun h t ↦ ?_⟩
  let q := t % N
  have hq : q < N := Nat.mod_lt t (NeZero.pos N)
  let r : Fin N := ⟨N - 1 - q, by omega⟩
  have hr : N - 1 - (r : ℕ) = q := by dsimp only [r]; omega
  have hper : ∀ j : ℕ, periodicExtend s (t + j) = periodicExtend s (q + j) := by
    intro j
    rw [← periodicExtend_mod s (t + j), ← periodicExtend_mod s (q + j),
      Nat.add_mod t j N, Nat.add_mod q j N]
    dsimp only [q]; rw [Nat.mod_mod]
  simp_rw [hper]; simpa only [hr] using h r

private lemma coeff_foldModXN_reverse_mul_seqPoly {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) (f : F[X]) (r : Fin N) :
    (foldModXN N (f.reverse * seqPoly s)).coeff (r : ℕ) =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        f.coeff j * periodicExtend s ((f.natDegree + 1) * N + (r : ℕ) - f.natDegree + j) := by
  let L := f.natDegree
  have hrev_sum : f.reverse = ∑ k ∈ Finset.range (L + 1), C (f.coeff (L - k)) * X ^ k := by
    rw [as_sum_range' f.reverse (L + 1) (Nat.lt_succ_of_le (reverse_natDegree_le f))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_reverse, revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      C_mul_X_pow_eq_monomial]
  have hprod :
      f.reverse * seqPoly s =
        ∑ k ∈ Finset.range (L + 1), ∑ i : Fin N,
          C (f.coeff (L - k) * s i) * X ^ (k + (i : ℕ)) := by
    conv_lhs => rw [hrev_sum, seqPoly_def]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; ring
  rw [hprod, foldModXN_sum]; simp_rw [foldModXN_sum, foldModXN_C_mul_X_pow]
  rw [coeff_finset_sum]
  have hstep :
      ∑ k ∈ Finset.range (L + 1),
        (∑ i : Fin N, C (f.coeff (L - k) * s i) * X ^ ((k + (i : ℕ)) % N)).coeff (r : ℕ) =
      ∑ k ∈ Finset.range (L + 1),
        f.coeff (L - k) * periodicExtend s ((L + 1) * N + (r : ℕ) - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hge : k ≤ (L + 1) * N + (r : ℕ) := by
      have := Nat.le_mul_of_pos_right (L + 1) (NeZero.pos N); omega
    rw [coeff_finset_sum]
    let idx : ℕ := ((L + 1) * N + (r : ℕ) - k) % N
    have hidx_lt : idx < N := Nat.mod_lt _ (NeZero.pos N)
    have hmod_idx : (k + idx) % N = (r : ℕ) := by
      dsimp only [idx]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hge,
        add_comm ((L + 1) * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    rw [Finset.sum_eq_single ⟨idx, hidx_lt⟩]
    · simp only [coeff_C_mul_X_pow, hmod_idx, ↓reduceIte, periodicExtend_def, idx]
    · intro i _ hi
      have hne : (r : ℕ) ≠ (k + (i : ℕ)) % N := by
        intro heq
        have hmod_eq : (k + (i : ℕ)) % N = (k + ((L + 1) * N + (r : ℕ) - k)) % N := by
          rw [← heq, Nat.add_sub_of_le hge, add_comm ((L + 1) * N),
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hcancel : (i : ℕ) % N = ((L + 1) * N + (r : ℕ) - k) % N :=
          Nat.ModEq.add_left_cancel' k hmod_eq
        rw [Nat.mod_eq_of_lt i.isLt] at hcancel; exact hi (Fin.ext hcancel)
      simp only [coeff_C_mul_X_pow, hne, ↓reduceIte]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hstep, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hgeL : L ≤ (L + 1) * N + (r : ℕ) := by
    have := Nat.le_mul_of_pos_right (L + 1) (NeZero.pos N); omega
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hjL,
    show (L + 1) * N + (r : ℕ) - (L - j) = (L + 1) * N + (r : ℕ) - L + j by omega]

/-- For a monic polynomial `f`, `IsPeriodicLFSR s f` holds if and only if
`(X ^ N - 1) ∣ f.reverse * seqPoly s`. -/
theorem isPeriodicLFSR_iff_dvd_reverse_mul {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} (hf : f.Monic) :
    IsPeriodicLFSR s f ↔ (X ^ N - 1 : F[X]) ∣ f.reverse * seqPoly s := by
  rw [isPeriodicLFSR_iff_sum_succ, dvd_X_pow_sub_one_iff_foldModXN_eq_zero,
    foldModXN_eq_zero_iff, and_iff_right hf]
  simp_rw [coeff_foldModXN_reverse_mul_seqPoly]
  let L := f.natDegree
  have hgeL : L ≤ (L + 1) * N := by
    have := Nat.le_mul_of_pos_right (L + 1) (NeZero.pos N); omega
  refine ⟨fun h r ↦ h _, fun h t ↦ ?_⟩
  let q := t % N
  let r : Fin N := ⟨(q + L % N) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  have hbase : ((L + 1) * N + (r : ℕ) - L) % N = q := by
    have h1 : (((L + 1) * N + (r : ℕ) - L : ℕ) : ZMod N) = (q : ZMod N) := by
      dsimp only [r]
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        zero_add, ZMod.natCast_mod, Nat.cast_add, ← ZMod.natCast_mod L N]; ring
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt t (NeZero.pos N))] at h2
  have hper : ∀ j : ℕ,
      periodicExtend s ((L + 1) * N + (r : ℕ) - L + j) = periodicExtend s (t + j) := by
    intro j
    rw [← periodicExtend_mod s ((L + 1) * N + (r : ℕ) - L + j),
      ← periodicExtend_mod s (t + j), Nat.add_mod, hbase, Nat.add_mod t j N]
  have hr_eq : ∑ j ∈ Finset.range (L + 1),
      f.coeff j * periodicExtend s ((L + 1) * N + (r : ℕ) - L + j) = 0 := h r
  simp_rw [hper] at hr_eq; exact hr_eq

/-- Minimal periodic feedback polynomial of `s : Fin N → F`, defined as the monic normalization
of $(X^N - 1) / \gcd(X^N - 1, \mathrm{revSeqPoly}(s))$. -/
noncomputable def periodicMinPoly {F : Type*} [Field F] {N : ℕ}
    (s : Fin N → F) : F[X] := by
  classical
  exact C (EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)).leadingCoeff *
    ((X ^ N - 1) / EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s))

/-- Generating quotient polynomial of `s : Fin N → F`, defined as the monic normalization of
$(X^N - 1) / \gcd(X^N - 1, \mathrm{seqPoly}(s))$. -/
noncomputable def periodicGenQuotPoly {F : Type*} [Field F] {N : ℕ}
    (s : Fin N → F) : F[X] := by
  classical
  exact C (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).leadingCoeff *
    ((X ^ N - 1) / EuclideanDomain.gcd (X ^ N - 1) (seqPoly s))

/-- Periodic linear complexity of `s : Fin N → F`, defined as the smallest degree of a monic
periodic LFSR feedback polynomial for `s`. -/
noncomputable def periodicLinearComplexity {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) : ℕ :=
  sInf {L : ℕ | ∃ f : F[X], f.natDegree = L ∧ IsPeriodicLFSR s f}

/-- Defining equation for `periodicMinPoly`. -/
theorem periodicMinPoly_def {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (s : Fin N → F) :
    periodicMinPoly s =
      C (EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)).leadingCoeff *
        ((X ^ N - 1) / EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)) := by
  unfold periodicMinPoly; congr!

/-- Defining equation for `periodicGenQuotPoly`. -/
theorem periodicGenQuotPoly_def {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (s : Fin N → F) :
    periodicGenQuotPoly s =
      C (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).leadingCoeff *
        ((X ^ N - 1) / EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)) := by
  unfold periodicGenQuotPoly; congr!

/-- Defining equation for `periodicLinearComplexity`. -/
theorem periodicLinearComplexity_def {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) :
    periodicLinearComplexity s =
      sInf {L : ℕ | ∃ f : F[X], f.natDegree = L ∧ IsPeriodicLFSR s f} := by rfl

private lemma monic_quot_gcd_aux {F : Type*} [Field F] [DecidableEq F] (N : ℕ) [NeZero N]
    (P : F[X]) :
    let g := EuclideanDomain.gcd (X ^ N - 1) P
    (C g.leadingCoeff * ((X ^ N - 1) / g)).Monic ∧
      g * (C g.leadingCoeff * ((X ^ N - 1) / g)) = C g.leadingCoeff * (X ^ N - 1) ∧
      (C g.leadingCoeff * ((X ^ N - 1) / g)) ∣ (X ^ N - 1 : F[X]) ∧
      (C g.leadingCoeff * ((X ^ N - 1) / g)).natDegree = N - g.natDegree := by
  have hmon : (X ^ N - 1 : F[X]).Monic := monic_X_pow_sub_one N
  set g := EuclideanDomain.gcd (X ^ N - 1) P
  have hg_dvd : g ∣ X ^ N - 1 := EuclideanDomain.gcd_dvd_left _ _
  have hg0 : g ≠ 0 := gcd_X_pow_sub_one_ne_zero N P
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hdeg : g.degree ≤ (X ^ N - 1 : F[X]).degree := degree_le_of_dvd hg_dvd hmon.ne_zero
  have hq_mon : (C g.leadingCoeff * ((X ^ N - 1) / g)).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_div hdeg,
      hmon.leadingCoeff, one_div, mul_inv_cancel₀ hlc]
  have hmul : g * (C g.leadingCoeff * ((X ^ N - 1) / g)) = C g.leadingCoeff * (X ^ N - 1) := by
    rw [mul_left_comm, EuclideanDomain.mul_div_cancel' hg0 hg_dvd]
  have hdvd : (C g.leadingCoeff * ((X ^ N - 1) / g)) ∣ (X ^ N - 1 : F[X]) := by
    refine ⟨C g.leadingCoeff⁻¹ * g, ?_⟩; symm
    calc (C g.leadingCoeff * ((X ^ N - 1) / g)) * (C g.leadingCoeff⁻¹ * g)
        = C g.leadingCoeff⁻¹ * (g * (C g.leadingCoeff * ((X ^ N - 1) / g))) := by ring
      _ = C g.leadingCoeff⁻¹ * (C g.leadingCoeff * (X ^ N - 1)) := by rw [hmul]
      _ = C (g.leadingCoeff⁻¹ * g.leadingCoeff) * (X ^ N - 1) := by rw [← mul_assoc, ← C.map_mul]
      _ = X ^ N - 1 := by rw [inv_mul_cancel₀ hlc, map_one, one_mul]
  have hdeg_eq : (C g.leadingCoeff * ((X ^ N - 1) / g)).natDegree = N - g.natDegree := by
    have h1 := congrArg Polynomial.natDegree hmul
    rw [natDegree_mul hg0 hq_mon.ne_zero] at h1
    conv_rhs at h1 => rw [natDegree_C_mul hlc, natDegree_X_pow_sub_one N]
    omega
  exact ⟨hq_mon, hmul, hdvd, hdeg_eq⟩

/-- `periodicMinPoly s` is monic. -/
theorem monic_periodicMinPoly {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) :
    (periodicMinPoly s).Monic := by
  classical
  rw [periodicMinPoly_def]; exact (monic_quot_gcd_aux N (revSeqPoly s)).1

/-- `periodicGenQuotPoly s` is monic. -/
theorem monic_periodicGenQuotPoly {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) :
    (periodicGenQuotPoly s).Monic := by
  classical
  rw [periodicGenQuotPoly_def]; exact (monic_quot_gcd_aux N (seqPoly s)).1

/-- `periodicMinPoly s` divides `X ^ N - 1`. -/
theorem periodicMinPoly_dvd_X_pow_sub_one {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) : periodicMinPoly s ∣ (X ^ N - 1 : F[X]) := by
  classical
  rw [periodicMinPoly_def]; exact (monic_quot_gcd_aux N (revSeqPoly s)).2.2.1

/-- `periodicGenQuotPoly s` divides `X ^ N - 1`. -/
theorem periodicGenQuotPoly_dvd_X_pow_sub_one {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) : periodicGenQuotPoly s ∣ (X ^ N - 1 : F[X]) := by
  classical
  rw [periodicGenQuotPoly_def]; exact (monic_quot_gcd_aux N (seqPoly s)).2.2.1

/-- Degree formula for `periodicMinPoly s`. -/
theorem natDegree_periodicMinPoly {F : Type*} [Field F] [DecidableEq F] {N : ℕ} [NeZero N]
    (s : Fin N → F) :
    (periodicMinPoly s).natDegree =
      N - (EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)).natDegree := by
  rw [periodicMinPoly_def]; exact (monic_quot_gcd_aux N (revSeqPoly s)).2.2.2

/-- Degree formula for `periodicGenQuotPoly s`. -/
theorem natDegree_periodicGenQuotPoly {F : Type*} [Field F] [DecidableEq F] {N : ℕ} [NeZero N]
    (s : Fin N → F) :
    (periodicGenQuotPoly s).natDegree =
      N - (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree := by
  rw [periodicGenQuotPoly_def]; exact (monic_quot_gcd_aux N (seqPoly s)).2.2.2

/-- `periodicMinPoly s` generates `periodicExtend s`. -/
theorem isPeriodicLFSR_periodicMinPoly {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (s : Fin N → F) : IsPeriodicLFSR s (periodicMinPoly s) := by
  classical
  rw [isPeriodicLFSR_iff_dvd_mul_revSeqPoly (monic_periodicMinPoly s), periodicMinPoly_def]
  set g := EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)
  have hg0 : g ≠ 0 := gcd_X_pow_sub_one_ne_zero N (revSeqPoly s)
  have hmul := (monic_quot_gcd_aux N (revSeqPoly s)).2.1
  obtain ⟨q, hq⟩ : g ∣ revSeqPoly s := EuclideanDomain.gcd_dvd_right _ _
  refine ⟨C g.leadingCoeff * q, mul_left_cancel₀ hg0 ?_⟩
  calc g * (C g.leadingCoeff * ((X ^ N - 1) / g) * revSeqPoly s)
      = (g * (C g.leadingCoeff * ((X ^ N - 1) / g))) * revSeqPoly s := by ring
    _ = (C g.leadingCoeff * (X ^ N - 1)) * (g * q) := by rw [hmul]; congr 1
    _ = g * ((X ^ N - 1) * (C g.leadingCoeff * q)) := by ring

/-- `periodicMinPoly s` divides every periodic LFSR feedback polynomial of `s`. -/
theorem periodicMinPoly_dvd_of_isPeriodicLFSR {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} (hf : IsPeriodicLFSR s f) : periodicMinPoly s ∣ f := by
  classical
  have hdvd_mul := (isPeriodicLFSR_iff_dvd_mul_revSeqPoly hf.1).mp hf
  rw [periodicMinPoly_def]
  set g := EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)
  have hg0 : g ≠ 0 := gcd_X_pow_sub_one_ne_zero N (revSeqPoly s)
  have hmul := (monic_quot_gcd_aux N (revSeqPoly s)).2.1
  have hbez : g = (X ^ N - 1) * EuclideanDomain.gcdA (X ^ N - 1) (revSeqPoly s) +
      revSeqPoly s * EuclideanDomain.gcdB (X ^ N - 1) (revSeqPoly s) :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hdvd_fg : (X ^ N - 1 : F[X]) ∣ f * g := by
    have hfg : f * g = (X ^ N - 1) * (f * EuclideanDomain.gcdA (X ^ N - 1) (revSeqPoly s)) +
        (f * revSeqPoly s) * EuclideanDomain.gcdB (X ^ N - 1) (revSeqPoly s) := by
      conv_lhs => rw [hbez]
      ring
    rw [hfg]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_mul _)
  refine (dvd_C_mul (leadingCoeff_ne_zero.mpr hg0)).mp ?_
  rw [← mul_dvd_mul_iff_left hg0, hmul]
  calc C g.leadingCoeff * (X ^ N - 1) ∣ C g.leadingCoeff * (f * g) := mul_dvd_mul_left _ hdvd_fg
    _ = g * (C g.leadingCoeff * f) := by ring

/-- Any periodic LFSR feedback polynomial of `s` has degree at least `periodicLinearComplexity s`.
-/
theorem periodicLinearComplexity_le_of_isPeriodicLFSR {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} (hf : IsPeriodicLFSR s f) :
    periodicLinearComplexity s ≤ f.natDegree := Nat.sInf_le ⟨f, rfl, hf⟩

/-- The periodic linear complexity of `s` equals `(periodicMinPoly s).natDegree`. -/
theorem periodicLinearComplexity_eq_natDegree_periodicMinPoly {F : Type*} [Field F]
    {N : ℕ} [NeZero N] (s : Fin N → F) :
    periodicLinearComplexity s = (periodicMinPoly s).natDegree := by
  apply le_antisymm
    (periodicLinearComplexity_le_of_isPeriodicLFSR (isPeriodicLFSR_periodicMinPoly s))
  refine le_csInf ⟨(periodicMinPoly s).natDegree, periodicMinPoly s, rfl,
    isPeriodicLFSR_periodicMinPoly s⟩ ?_
  rintro L ⟨f, rfl, hf⟩
  exact natDegree_le_of_dvd (periodicMinPoly_dvd_of_isPeriodicLFSR hf) hf.1.ne_zero

private lemma eq_of_monic_of_dvd_of_natDegree_le {F : Type*} [Field F] {p q : F[X]}
    (hp : p.Monic) (hq : q.Monic) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree) : p = q := by
  obtain ⟨u, hu⟩ := hdvd
  have hsum : p.natDegree + u.natDegree = q.natDegree := by
    rw [hu, natDegree_mul hp.ne_zero (right_ne_zero_of_mul (hu ▸ hq.ne_zero))]
  have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hlc : u.coeff 0 = 1 := by
    have h1 := hq.leadingCoeff
    rwa [hu, huC, leadingCoeff_mul, hp.leadingCoeff, leadingCoeff_C, one_mul] at h1
  rw [hu, huC, hlc, C_1, mul_one]

/-- Uniqueness of the minimal periodic LFSR feedback polynomial: any monic periodic LFSR
feedback polynomial `f` for `s` with `f.natDegree ≤ periodicLinearComplexity s` equals
`periodicMinPoly s`. -/
theorem eq_periodicMinPoly_of_isPeriodicLFSR {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {s : Fin N → F} {f : F[X]} (hf : IsPeriodicLFSR s f)
    (hdeg : f.natDegree ≤ periodicLinearComplexity s) : f = periodicMinPoly s := by
  rw [periodicLinearComplexity_eq_natDegree_periodicMinPoly] at hdeg
  exact (eq_of_monic_of_dvd_of_natDegree_le (monic_periodicMinPoly s) hf.1
    (periodicMinPoly_dvd_of_isPeriodicLFSR hf) hdeg).symm

private lemma isCoprime_X_pow_sub_one_X_pow {F : Type*} [Field F] {N : ℕ} [NeZero N] (m : ℕ) :
    IsCoprime (X ^ N - 1 : F[X]) (X ^ m) := by
  have h1 : IsCoprime (X ^ N - 1 : F[X]) X := by
    refine ⟨(-1 : F[X]), (X ^ (N - 1) : F[X]), ?_⟩
    have hpow : X ^ (N - 1) * X = (X ^ N : F[X]) := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N)]
    linear_combination hpow
  exact h1.pow_right

private lemma natDegree_gcd_eq_of_dvd_iff {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) (hba : b ∣ a) : a.natDegree = b.natDegree :=
  le_antisymm (natDegree_le_of_dvd hab hb) (natDegree_le_of_dvd hba ha)

private lemma natDegree_gcd_mul_X_pow_right {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] (A : F[X]) (m : ℕ) :
    (EuclideanDomain.gcd (X ^ N - 1) (A * X ^ m)).natDegree =
      (EuclideanDomain.gcd (X ^ N - 1) A).natDegree := by
  let g₁ := EuclideanDomain.gcd (X ^ N - 1) (A * X ^ m)
  let g₂ := EuclideanDomain.gcd (X ^ N - 1) A
  have hg₁0 : g₁ ≠ 0 := gcd_X_pow_sub_one_ne_zero N (A * X ^ m)
  have hg₂0 : g₂ ≠ 0 := gcd_X_pow_sub_one_ne_zero N A
  have hcop : IsCoprime g₁ (X ^ m) := by
    obtain ⟨u, v, huv⟩ := isCoprime_X_pow_sub_one_X_pow (F := F) (N := N) m
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (X ^ N - 1) (A * X ^ m)
    exact ⟨u * q, v, by calc (u * q) * g₁ + v * X ^ m = u * (g₁ * q) + v * X ^ m := by ring
      _ = u * (X ^ N - 1) + v * X ^ m := by rw [← hq]
      _ = 1 := huv⟩
  exact natDegree_gcd_eq_of_dvd_iff hg₁0 hg₂0
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
      (hcop.dvd_of_dvd_mul_right (EuclideanDomain.gcd_dvd_right _ _)))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _))

private lemma natDegree_gcd_reverse_of_coeff_zero_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] {A : F[X]} (hA0 : A.coeff 0 ≠ 0) :
    (EuclideanDomain.gcd (X ^ N - 1) A.reverse).natDegree =
      (EuclideanDomain.gcd (X ^ N - 1) A).natDegree := by
  have hrev_XN : (X ^ N - 1 : F[X]).reverse = -(X ^ N - 1) := by
    have hrev_pow : (X ^ N : F[X]).reverse = 1 := by
      rw [← one_mul (X ^ N : F[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
    rw [show (X ^ N - 1 : F[X]) = X ^ N + C (-1 : F) by rw [map_neg, C_1, sub_eq_add_neg],
      reverse_add_C, hrev_pow, natDegree_X_pow, map_neg, C_1]; ring
  have hrev_deg_dvd : ∀ {d : F[X]}, d ∣ X ^ N - 1 → d.reverse.natDegree = d.natDegree := by
    rintro d ⟨q, hq⟩
    have hdc0 : d.coeff 0 ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : F[X] ↦ p.coeff 0) hq
      simp only [coeff_sub, coeff_X_pow, ite_eq_right (NeZero.pos N).ne,
        AddMonoidAlgebra.coeff_one_zero, zero_sub, mul_coeff_zero, h0, zero_mul] at hc
      exact one_ne_zero (neg_eq_zero.mp hc)
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hdc0),
      Nat.sub_zero]
  have hA_rev_rev : A.reverse.reverse = A := by
    have hdeg : A.reverse.natDegree = A.natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hA0),
        Nat.sub_zero]
    ext k; rw [coeff_reverse, coeff_reverse, hdeg, revAt_invol]
  have hrev_dvd_XN : ∀ {d : F[X]}, d ∣ X ^ N - 1 → d.reverse ∣ X ^ N - 1 := by
    rintro d ⟨q, hq⟩
    exact ⟨-q.reverse, by rw [mul_neg, ← reverse_mul_of_domain, ← hq, hrev_XN, neg_neg]⟩
  have hrev_dvd_of_dvd : ∀ {d B : F[X]}, d ∣ B → d.reverse ∣ B.reverse := by
    rintro d B ⟨q, hq⟩; exact ⟨q.reverse, by rw [← reverse_mul_of_domain, hq]⟩
  have h1 : (EuclideanDomain.gcd (X ^ N - 1) A.reverse).reverse ∣ A.reverse.reverse :=
    hrev_dvd_of_dvd (EuclideanDomain.gcd_dvd_right (X ^ N - 1) A.reverse)
  rw [hA_rev_rev] at h1
  apply le_antisymm
  · rw [← hrev_deg_dvd (EuclideanDomain.gcd_dvd_left _ _)]
    exact natDegree_le_of_dvd
      (EuclideanDomain.dvd_gcd (hrev_dvd_XN (EuclideanDomain.gcd_dvd_left _ _)) h1)
      (gcd_X_pow_sub_one_ne_zero N A)
  · rw [← hrev_deg_dvd (EuclideanDomain.gcd_dvd_left _ _)]
    exact natDegree_le_of_dvd (EuclideanDomain.dvd_gcd
      (hrev_dvd_XN (EuclideanDomain.gcd_dvd_left _ _))
      (hrev_dvd_of_dvd (EuclideanDomain.gcd_dvd_right (X ^ N - 1) A)))
      (gcd_X_pow_sub_one_ne_zero N A.reverse)

private lemma exists_X_pow_mul_coeff_zero_ne_zero {F : Type*} [Field F] {A : F[X]} (hA : A ≠ 0) :
    ∃ (k : ℕ) (A₀ : F[X]), A₀.coeff 0 ≠ 0 ∧ A = X ^ k * A₀ := by
  let k := A.natTrailingDegree
  have hk_le : k ≤ A.natDegree := natTrailingDegree_le_natDegree A
  let A₀ : F[X] := ∑ i ∈ Finset.range (A.natDegree + 1 - k), C (A.coeff (i + k)) * X ^ i
  refine ⟨k, A₀, ?_, ?_⟩
  · have hc0 : A₀.coeff 0 = A.coeff k := by
      dsimp only [A₀]; rw [coeff_finset_sum, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; simp [coeff_X_pow, Ne.symm hi0]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    rw [hc0]; exact trailingCoeff_ne_zero.mpr hA
  · ext n; rw [coeff_X_pow_mul']; split_ifs with hn
    · dsimp only [A₀]; rw [coeff_finset_sum]
      by_cases hlt : n - k < A.natDegree + 1 - k
      · rw [Finset.sum_eq_single (n - k)]
        · simp [Nat.sub_add_cancel hn]
        · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_range.mpr hlt)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        simp [coeff_C_mul, coeff_X_pow, show n - k ≠ i by omega]
    · exact coeff_eq_zero_of_lt_natTrailingDegree (show n < A.natTrailingDegree from not_le.mp hn)

private lemma reflect_eq_reverse_mul_X_pow_aux {F : Type*} [Semiring F] {M : ℕ} {p : F[X]}
    (hp : p.natDegree ≤ M) : Polynomial.reflect M p = p.reverse * X ^ (M - p.natDegree) := by
  ext m; rw [coeff_reflect, coeff_mul_X_pow']; split_ifs with hm
  · rw [coeff_reverse]; by_cases hmM : m ≤ M
    · rw [revAt_le hmM, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmM), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [revAt_le (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The GCDs `EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)` and
`EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)` have the same degree. -/
theorem natDegree_gcd_revSeqPoly_eq_natDegree_gcd_seqPoly {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] (s : Fin N → F) :
    (EuclideanDomain.gcd (X ^ N - 1) (revSeqPoly s)).natDegree =
      (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree := by
  by_cases hs : s = 0
  · subst hs; simp
  have hA : seqPoly s ≠ 0 := mt (seqPoly_eq_zero_iff s).mp hs
  obtain ⟨k, A₀, hA₀_c0, hA_eq⟩ := exists_X_pow_mul_coeff_zero_ne_zero hA
  have hA_deg : (seqPoly s).natDegree ≤ N - 1 :=
    Nat.le_sub_one_of_lt (natDegree_seqPoly_lt (NeZero.pos N) s)
  have hrev_eq : revSeqPoly s = A₀.reverse * X ^ (N - 1 - (seqPoly s).natDegree) := by
    rw [revSeqPoly_eq_reflect, reflect_eq_reverse_mul_X_pow_aux hA_deg, hA_eq, reverse_X_pow_mul]
  rw [hrev_eq, natDegree_gcd_mul_X_pow_right,
    natDegree_gcd_reverse_of_coeff_zero_ne_zero hA₀_c0, hA_eq, mul_comm (X ^ k) A₀,
    natDegree_gcd_mul_X_pow_right]

/-- Periodic linear complexity equals `N - (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree`.
-/
theorem periodicLinearComplexity_eq_sub_natDegree_gcd {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] (s : Fin N → F) :
    periodicLinearComplexity s =
      N - (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree := by
  rw [periodicLinearComplexity_eq_natDegree_periodicMinPoly, natDegree_periodicMinPoly,
    natDegree_gcd_revSeqPoly_eq_natDegree_gcd_seqPoly]

/-- The periodic linear complexity of `s : Fin N → F` never exceeds `N`. -/
theorem periodicLinearComplexity_le {F : Type*} [Field F] {N : ℕ} [NeZero N] (s : Fin N → F) :
    periodicLinearComplexity s ≤ N := by
  classical
  rw [periodicLinearComplexity_eq_sub_natDegree_gcd]; exact Nat.sub_le _ _

/-- Invariance of `(EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree` under any ring
homomorphism `ι : F →+* K` between fields. -/
theorem natDegree_gcd_seqPoly_map {F K : Type*} [Field F] [DecidableEq F]
    [Field K] [DecidableEq K] (ι : F →+* K) {N : ℕ} (s : Fin N → F) :
    (EuclideanDomain.gcd (X ^ N - 1) (seqPoly (fun i ↦ ι (s i)))).natDegree =
      (EuclideanDomain.gcd (X ^ N - 1) (seqPoly s)).natDegree := by
  have hmap_XN : (X ^ N - 1 : K[X]) = (X ^ N - 1 : F[X]).map ι := by simp
  rw [hmap_XN, ← seqPoly_map ι, Polynomial.gcd_map, Polynomial.natDegree_map]

/-- Invariance of `periodicLinearComplexity` under any ring homomorphism `ι : F →+* K` between
fields. -/
theorem periodicLinearComplexity_map {F K : Type*} [Field F] [Field K] (ι : F →+* K)
    {N : ℕ} [NeZero N] (s : Fin N → F) :
    periodicLinearComplexity (fun i ↦ ι (s i)) = periodicLinearComplexity s := by
  classical
  rw [periodicLinearComplexity_eq_sub_natDegree_gcd,
    periodicLinearComplexity_eq_sub_natDegree_gcd, natDegree_gcd_seqPoly_map]

end PeriodicLFSR

/-! ### Blahut's Root-Counting Theorem -/

section Blahut

private lemma isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a : F[X]) (X - C b) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨C (-(a - b)⁻¹), C (a - b)⁻¹, ?_⟩; rw [map_neg]
  calc -C (a - b)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b) = C (a - b)⁻¹ * (C a - C b) := by ring
    _ = C ((a - b)⁻¹ * (a - b)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

/-- When `β : F` is a primitive `N`th root of unity (`N ≠ 0`), `X ^ N - 1` splits into the product
of `X - C (β ^ k)` for `k : Fin N`. -/
theorem X_pow_sub_one_eq_prod_roots {F : Type*} [Field F] {N : ℕ} [NeZero N] {β : F}
    (hβ : IsPrimitiveRoot β N) :
    (X ^ N - 1 : F[X]) = ∏ k : Fin N, (X - C (β ^ (k : ℕ))) := by
  classical
  have hP_mon : (∏ k : Fin N, (X - C (β ^ (k : ℕ)))).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _
  have hP_deg : (∏ k : Fin N, (X - C (β ^ (k : ℕ)))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdvd : (∏ k : Fin N, (X - C (β ^ (k : ℕ)))) ∣ (X ^ N - 1 : F[X]) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
      isCoprime_X_sub_C_of_ne fun heq ↦ hij (Fin.ext (hβ.pow_inj i.isLt j.isLt heq))) fun k _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm,
      pow_mul, hβ.pow_eq_one, one_pow, sub_self]
  symm; exact eq_of_monic_of_dvd_of_natDegree_le hP_mon (monic_X_pow_sub_one N) hdvd
    (by rw [natDegree_X_pow_sub_one N, hP_deg])

private lemma quot_gcd_eq_prod_nonroots_aux {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] {β : F} (hβ : IsPrimitiveRoot β N) (A : F[X]) :
    let g := EuclideanDomain.gcd (X ^ N - 1) A
    C g.leadingCoeff * ((X ^ N - 1) / g) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ A.eval (β ^ (k : ℕ)) ≠ 0),
        (X - C (β ^ (k : ℕ))) := by
  let G₀ : F[X] := ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ A.eval (β ^ (k : ℕ)) = 0),
    (X - C (β ^ (k : ℕ)))
  let G₁ : F[X] := ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ A.eval (β ^ (k : ℕ)) ≠ 0),
    (X - C (β ^ (k : ℕ)))
  have hsplit : G₀ * G₁ = X ^ N - 1 := by
    rw [X_pow_sub_one_eq_prod_roots hβ]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k : Fin N ↦ A.eval (β ^ (k : ℕ)) = 0) (fun k : Fin N ↦ X - C (β ^ (k : ℕ)))
  have hG₀_mon : G₀.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _
  have hG₀_dvd_A : G₀ ∣ A := Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
    isCoprime_X_sub_C_of_ne fun heq ↦ hij (Fin.ext (hβ.pow_inj i.isLt j.isLt heq)))
    fun k hk ↦ by rw [dvd_iff_isRoot, IsRoot]; exact (Finset.mem_filter.mp hk).2
  have hG₁_cop : IsCoprime G₁ A := IsCoprime.prod_left fun k hk ↦
    (EuclideanDomain.dvd_or_coprime _ A
      (irreducible_of_degree_eq_one (degree_X_sub_C _))).resolve_left fun hdvd ↦
      (Finset.mem_filter.mp hk).2 (dvd_iff_isRoot.mp hdvd)
  set g := EuclideanDomain.gcd (X ^ N - 1) A
  have hg0 : g ≠ 0 := gcd_X_pow_sub_one_ne_zero N A
  have hG₀_dvd_g : G₀ ∣ g := EuclideanDomain.dvd_gcd ⟨G₁, hsplit.symm⟩ hG₀_dvd_A
  have hg_cop_G₁ : IsCoprime g G₁ := by
    obtain ⟨u, v, huv⟩ := hG₁_cop; obtain ⟨w, hw⟩ : g ∣ A := EuclideanDomain.gcd_dvd_right _ _
    exact ⟨v * w, u, by calc (v * w) * g + u * G₁ = u * G₁ + v * (g * w) := by ring
      _ = u * G₁ + v * A := by rw [← hw]
      _ = 1 := huv⟩
  have hdeg_eq := natDegree_gcd_eq_of_dvd_iff hG₀_mon.ne_zero hg0 hG₀_dvd_g
    (hg_cop_G₁.dvd_of_dvd_mul_right (hsplit ▸ EuclideanDomain.gcd_dvd_left _ _))
  obtain ⟨u, hu⟩ := hG₀_dvd_g
  have hsum : G₀.natDegree + u.natDegree = g.natDegree := by
    rw [hu, natDegree_mul hG₀_mon.ne_zero (right_ne_zero_of_mul (hu ▸ hg0))]
  have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hlc : u.coeff 0 = g.leadingCoeff := by
    have h1 : g.leadingCoeff = (G₀ * u).leadingCoeff := congrArg Polynomial.leadingCoeff hu
    rw [huC, leadingCoeff_mul, hG₀_mon.leadingCoeff, leadingCoeff_C, one_mul] at h1; exact h1.symm
  have hg_eq : g = C g.leadingCoeff * G₀ := by
    calc g = G₀ * u := hu
      _ = G₀ * C (u.coeff 0) := congrArg (G₀ * ·) huC
      _ = C g.leadingCoeff * G₀ := by rw [hlc, mul_comm]
  apply mul_left_cancel₀ hg0
  calc g * (C g.leadingCoeff * ((X ^ N - 1) / g)) = C g.leadingCoeff * (X ^ N - 1) :=
      (monic_quot_gcd_aux N A).2.1
    _ = (C g.leadingCoeff * G₀) * G₁ := by rw [← hsplit]; ring
    _ = g * G₁ := by rw [← hg_eq]

/-- **Blahut's generating quotient factorization**: when `β` is a primitive `N`th root of unity,
`periodicGenQuotPoly s` is the product of `X - C (β ^ k)` over `k : Fin N` with
`(seqPoly s).eval (β ^ k) ≠ 0`. -/
theorem periodicGenQuotPoly_eq_prod_nonroots {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] {β : F} (hβ : IsPrimitiveRoot β N) (s : Fin N → F) :
    periodicGenQuotPoly s =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ (seqPoly s).eval (β ^ (k : ℕ)) ≠ 0),
        (X - C (β ^ (k : ℕ))) := by
  rw [periodicGenQuotPoly_def]; exact quot_gcd_eq_prod_nonroots_aux hβ (seqPoly s)

/-- Factorization of `periodicMinPoly s` over a primitive `N`th root of unity `β` via the
non-roots of `revSeqPoly s`. -/
theorem periodicMinPoly_eq_prod_nonroots {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] {β : F} (hβ : IsPrimitiveRoot β N) (s : Fin N → F) :
    periodicMinPoly s =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ (revSeqPoly s).eval (β ^ (k : ℕ)) ≠ 0),
        (X - C (β ^ (k : ℕ))) := by
  rw [periodicMinPoly_def]; exact quot_gcd_eq_prod_nonroots_aux hβ (revSeqPoly s)

/-- **Blahut's root-counting theorem**: when `β` is a primitive `N`th root of unity, the periodic
linear complexity of `s` equals `N` minus the number of `k : Fin N` such that
`(seqPoly s).eval (β ^ k) = 0`. -/
theorem periodicLinearComplexity_eq_sub_card_roots {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} [NeZero N] {β : F} (hβ : IsPrimitiveRoot β N) (s : Fin N → F) :
    periodicLinearComplexity s =
      N - #(Finset.univ.filter (fun k : Fin N ↦ (seqPoly s).eval (β ^ (k : ℕ)) = 0)) := by
  have hdeg_gen : (periodicGenQuotPoly s).natDegree =
      #(Finset.univ.filter (fun k : Fin N ↦ ¬(seqPoly s).eval (β ^ (k : ℕ)) = 0)) := by
    rw [periodicGenQuotPoly_eq_prod_nonroots hβ s,
      natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ (seqPoly s).eval (β ^ (k : ℕ)) = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  rw [periodicLinearComplexity_eq_sub_natDegree_gcd, ← natDegree_periodicGenQuotPoly, hdeg_gen]
  omega

/-- If the root set of `seqPoly s` among powers `β ^ k` (`k : Fin N`) is symmetric under
`k ↦ (N - k) % N`, then `periodicMinPoly s = periodicGenQuotPoly s`. -/
theorem periodicMinPoly_eq_periodicGenQuotPoly_of_root_neg_symm {F : Type*} [Field F]
    {N : ℕ} [NeZero N] {β : F} (hβ : IsPrimitiveRoot β N) (s : Fin N → F)
    (hsymm : ∀ k : Fin N, (seqPoly s).eval (β ^ (k : ℕ)) = 0 ↔
      (seqPoly s).eval (β ^ ((N - (k : ℕ)) % N)) = 0) :
    periodicMinPoly s = periodicGenQuotPoly s := by
  classical
  rw [periodicMinPoly_eq_prod_nonroots hβ s, periodicGenQuotPoly_eq_prod_nonroots hβ s]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ?_
  have hβk_ne : β ^ (k : ℕ) ≠ 0 := (hβ.isUnit (NeZero.ne N)).pow (k : ℕ) |>.ne_zero
  have hinv : (β ^ (k : ℕ))⁻¹ = β ^ ((N - (k : ℕ)) % N) := by
    apply inv_eq_of_mul_eq_one_right
    have hexp : (k : ℕ) + (N - (k : ℕ)) % N = (if (k : ℕ) = 0 then 0 else N) := by
      split_ifs with hk0
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [← pow_add, hexp]; split_ifs
    · exact pow_zero β
    · exact hβ.pow_eq_one
  rw [eval_revSeqPoly_eq_pow_mul_eval_inv s hβk_ne, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hβk_ne), hinv, ← hsymm k]

end Blahut

/-! ### Periodic $2$-Adic Complexity (Klapper--Goresky) -/

section PeriodicTwoAdic

/-- Reduced denominator $q = (2^N - 1) / \gcd(|S_N|, 2^N - 1)$ in the Klapper--Goresky
periodic $2$-adic rational representation $-S_N / (2^N - 1) = -p / q$. -/
def periodicRationalDenom {N : ℕ} (s : Fin N → Fin 2) : ℕ :=
  (2 ^ N - 1) / Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)

/-- Reduced numerator $p = |S_N| / \gcd(|S_N|, 2^N - 1)$ in the Klapper--Goresky
periodic $2$-adic rational representation $-S_N / (2^N - 1) = -p / q$. -/
def periodicRationalNum {N : ℕ} (s : Fin N → Fin 2) : ℕ :=
  (dyadicEval s).natAbs / Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)

/-- Periodic $2$-adic complexity $\lambda_{\mathrm{per}}(s) = \log_2 q$ of `s : Fin N → Fin 2`. -/
noncomputable def periodicTwoAdicComplexity {N : ℕ} (s : Fin N → Fin 2) : ℝ :=
  Real.logb 2 (periodicRationalDenom s)

/-- Integer floor $\lfloor \log_2 q \rfloor = \mathrm{Nat.log}\ 2\ q$ of the periodic $2$-adic
complexity of `s : Fin N → Fin 2`. -/
def periodicTwoAdicComplexityFloor {N : ℕ} (s : Fin N → Fin 2) : ℕ :=
  Nat.log 2 (periodicRationalDenom s)

/-- Defining equation for `periodicRationalDenom`. -/
theorem periodicRationalDenom_def {N : ℕ} (s : Fin N → Fin 2) :
    periodicRationalDenom s = (2 ^ N - 1) / Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1) := by rfl

/-- Defining equation for `periodicRationalNum`. -/
theorem periodicRationalNum_def {N : ℕ} (s : Fin N → Fin 2) :
    periodicRationalNum s =
      (dyadicEval s).natAbs / Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1) := by rfl

/-- Defining equation for `periodicTwoAdicComplexity`. -/
theorem periodicTwoAdicComplexity_def {N : ℕ} (s : Fin N → Fin 2) :
    periodicTwoAdicComplexity s = Real.logb 2 (periodicRationalDenom s) := by rfl

/-- Defining equation for `periodicTwoAdicComplexityFloor`. -/
theorem periodicTwoAdicComplexityFloor_def {N : ℕ} (s : Fin N → Fin 2) :
    periodicTwoAdicComplexityFloor s = Nat.log 2 (periodicRationalDenom s) := by rfl

private lemma one_lt_two_pow_of_pos {N : ℕ} (hN : 0 < N) : 1 < 2 ^ N :=
  (pow_zero 2).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hN)

private lemma two_pow_sub_one_pos {N : ℕ} (hN : 0 < N) : 0 < 2 ^ N - 1 :=
  Nat.sub_pos_of_lt (one_lt_two_pow_of_pos hN)

private lemma odd_two_pow_sub_one {N : ℕ} (hN : 0 < N) : Odd (2 ^ N - 1) := by
  have h1 : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
  exact ⟨2 ^ (N - 1) - 1, by omega⟩

/-- For `0 < N`, `periodicRationalDenom s` is strictly positive. -/
theorem periodicRationalDenom_pos {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    0 < periodicRationalDenom s :=
  Nat.div_pos (Nat.le_of_dvd (two_pow_sub_one_pos hN) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (two_pow_sub_one_pos hN))

/-- For `0 < N`, `periodicRationalDenom s` is odd. -/
theorem odd_periodicRationalDenom {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    Odd (periodicRationalDenom s) := by
  rcases Nat.even_or_odd (periodicRationalDenom s) with ⟨k, hk⟩ | ho
  · rcases Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (dyadicEval s).natAbs (2 ^ N - 1)) with ⟨m, hm⟩
    rcases odd_two_pow_sub_one hN with ⟨r, hr⟩
    set km : ℕ := k * m
    have hmul : 2 ^ N - 1 = 2 * km := by
      dsimp only [km]; rw [hm, ← periodicRationalDenom_def, hk]; ring
    omega
  · exact ho

/-- For `0 < N`, `periodicRationalNum s` and `periodicRationalDenom s` are coprime. -/
theorem coprime_periodicRationalNum_periodicRationalDenom {N : ℕ} (hN : 0 < N)
    (s : Fin N → Fin 2) : Nat.Coprime (periodicRationalNum s) (periodicRationalDenom s) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (two_pow_sub_one_pos hN))

/-- `periodicRationalNum s` never exceeds `periodicRationalDenom s`. -/
theorem periodicRationalNum_le_periodicRationalDenom {N : ℕ} (s : Fin N → Fin 2) :
    periodicRationalNum s ≤ periodicRationalDenom s := by
  have h0 := dyadicEval_nonneg s; have h1 := dyadicEval_lt_two_pow s
  exact Nat.div_le_div_right
    (by zify; rw [abs_of_nonneg h0, Int.ofNat_sub Nat.one_le_two_pow]; push_cast; omega)

/-- `periodicRationalDenom s ≤ 2 ^ N - 1`. -/
theorem periodicRationalDenom_le_two_pow_sub_one {N : ℕ} (s : Fin N → Fin 2) :
    periodicRationalDenom s ≤ 2 ^ N - 1 := Nat.div_le_self _ _

/-- `periodicRationalDenom s < 2 ^ N`. -/
theorem periodicRationalDenom_lt_two_pow {N : ℕ} (s : Fin N → Fin 2) :
    periodicRationalDenom s < 2 ^ N :=
  lt_of_le_of_lt (periodicRationalDenom_le_two_pow_sub_one s)
    (Nat.sub_lt Nat.one_le_two_pow zero_lt_one)

/-- Rational identity `(dyadicEval s : ℚ) / (2 ^ N - 1) = periodicRationalNum s /
periodicRationalDenom s` for `0 < N`. -/
theorem dyadicEval_div_two_pow_sub_one_eq {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    (dyadicEval s : ℚ) / ((2 : ℚ) ^ N - 1) =
      (periodicRationalNum s : ℚ) / (periodicRationalDenom s : ℚ) := by
  have hden_ne : ((2 : ℚ) ^ N - 1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast one_lt_two_pow_of_pos hN))
  have hS_nat : (dyadicEval s : ℚ) = ((dyadicEval s).natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (dyadicEval_nonneg s)]
  have h2N_nat : ((2 : ℚ) ^ N - 1) = ((2 ^ N - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hS_nat, h2N_nat, div_eq_div_iff (h2N_nat ▸ hden_ne)
    (Nat.cast_ne_zero.mpr (periodicRationalDenom_pos hN s).ne')]
  have hnat : (dyadicEval s).natAbs * periodicRationalDenom s =
      periodicRationalNum s * (2 ^ N - 1) := by
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left (dyadicEval s).natAbs (2 ^ N - 1))
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right (dyadicEval s).natAbs (2 ^ N - 1))
    change periodicRationalNum s * _ = _ at h1; change periodicRationalDenom s * _ = _ at h2
    calc (dyadicEval s).natAbs * periodicRationalDenom s
        = (periodicRationalNum s * Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)) *
            periodicRationalDenom s := by rw [h1]
      _ = periodicRationalNum s *
            (periodicRationalDenom s * Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)) := by ring
      _ = periodicRationalNum s * (2 ^ N - 1) := by rw [h2]
  exact_mod_cast hnat

/-- `periodicTwoAdicComplexityFloor s` equals `⌊periodicTwoAdicComplexity s⌋₊`. -/
theorem periodicTwoAdicComplexityFloor_eq_natFloor {N : ℕ} (s : Fin N → Fin 2) :
    periodicTwoAdicComplexityFloor s = ⌊periodicTwoAdicComplexity s⌋₊ := by
  rw [periodicTwoAdicComplexityFloor_def, periodicTwoAdicComplexity_def]
  exact (Real.natFloor_logb_natCast 2 (periodicRationalDenom s)).symm

/-- For `0 < N`, `periodicTwoAdicComplexity s` is nonnegative. -/
theorem periodicTwoAdicComplexity_nonneg {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    0 ≤ periodicTwoAdicComplexity s :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast periodicRationalDenom_pos hN s)

/-- For `0 < N`, `periodicTwoAdicComplexity s ≤ Real.logb 2 (2 ^ N - 1)`. -/
theorem periodicTwoAdicComplexity_le_logb {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    periodicTwoAdicComplexity s ≤ Real.logb 2 ((2 : ℝ) ^ N - 1) := by
  rw [periodicTwoAdicComplexity_def]
  have hle : (periodicRationalDenom s : ℝ) ≤ (2 : ℝ) ^ N - 1 := by
    have hnat : (periodicRationalDenom s : ℝ) ≤ ((2 ^ N - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (periodicRationalDenom_le_two_pow_sub_one s)
    rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hnat
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (periodicRationalDenom_pos hN s)) hle

/-- For `0 < N`, `periodicTwoAdicComplexity s < N`. -/
theorem periodicTwoAdicComplexity_lt_natCast {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    periodicTwoAdicComplexity s < (N : ℝ) := by
  rw [periodicTwoAdicComplexity_def]
  have hlt : (periodicRationalDenom s : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast periodicRationalDenom_lt_two_pow s
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (periodicRationalDenom_pos hN s)) hlt
  have hrhs : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  linarith

/-- For `0 < N`, `periodicTwoAdicComplexityFloor s ≤ N - 1`. -/
theorem periodicTwoAdicComplexityFloor_le {N : ℕ} (hN : 0 < N) (s : Fin N → Fin 2) :
    periodicTwoAdicComplexityFloor s ≤ N - 1 := by
  rw [periodicTwoAdicComplexityFloor_def]
  have hlt := Nat.log_lt_of_lt_pow' hN.ne' (periodicRationalDenom_lt_two_pow s); omega

/-- When `0 < dyadicEval s`, `periodicRationalNum s` is strictly positive. -/
theorem periodicRationalNum_pos {N : ℕ} {s : Fin N → Fin 2} (h0 : 0 < dyadicEval s) :
    0 < periodicRationalNum s :=
  Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr h0.ne') (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0.ne'))

/-- When `0 < N` and `dyadicEval s < 2 ^ N - 1`, `periodicRationalNum s < periodicRationalDenom s`.
-/
theorem periodicRationalNum_lt_periodicRationalDenom {N : ℕ} (hN : 0 < N) {s : Fin N → Fin 2}
    (h1 : dyadicEval s < (2 : ℤ) ^ N - 1) :
    periodicRationalNum s < periodicRationalDenom s := by
  let g := Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)
  have _hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (two_pow_sub_one_pos hN)
  have hlt : (dyadicEval s).natAbs < 2 ^ N - 1 := by
    zify; rw [abs_of_nonneg (dyadicEval_nonneg s), Int.ofNat_sub Nat.one_le_two_pow]
    push_cast; exact h1
  have hnum_mul := Nat.div_mul_cancel (Nat.gcd_dvd_left (dyadicEval s).natAbs (2 ^ N - 1))
  have hden_mul := Nat.div_mul_cancel (Nat.gcd_dvd_right (dyadicEval s).natAbs (2 ^ N - 1))
  change periodicRationalNum s * g = _ at hnum_mul
  change periodicRationalDenom s * g = _ at hden_mul
  nlinarith

/-- For a non-constant periodic binary word (`0 < dyadicEval s < 2 ^ N - 1`),
`1 < periodicRationalDenom s`. -/
theorem one_lt_periodicRationalDenom {N : ℕ} (hN : 0 < N) {s : Fin N → Fin 2}
    (h0 : 0 < dyadicEval s) (h1 : dyadicEval s < (2 : ℤ) ^ N - 1) :
    1 < periodicRationalDenom s := by
  have hp := periodicRationalNum_pos h0
  have hlt := periodicRationalNum_lt_periodicRationalDenom hN h1; omega

/-- For a non-constant periodic binary word (`0 < dyadicEval s < 2 ^ N - 1`),
`0 < periodicTwoAdicComplexity s`. -/
theorem periodicTwoAdicComplexity_pos {N : ℕ} (hN : 0 < N) {s : Fin N → Fin 2}
    (h0 : 0 < dyadicEval s) (h1 : dyadicEval s < (2 : ℤ) ^ N - 1) :
    0 < periodicTwoAdicComplexity s :=
  Real.logb_pos (by norm_num) (by exact_mod_cast one_lt_periodicRationalDenom hN h0 h1)

private lemma dyadicEval_prefixSeq_add (S : ℕ → Fin 2) (M N : ℕ) :
    dyadicEval (prefixSeq S (M + N)) =
      dyadicEval (prefixSeq S M) + (2 : ℤ) ^ M * dyadicEval (prefixSeq (fun i ↦ S (M + i)) N) := by
  induction N with
  | zero => rw [Nat.add_zero, dyadicEval_prefixSeq_zero, mul_zero, add_zero]
  | succ N ih =>
    rw [← Nat.add_assoc, dyadicEval_prefixSeq_succ, dyadicEval_prefixSeq_succ, ih, pow_add]; ring

private lemma dyadicEval_prefixSeq_periodicExtend_mul_aux {N : ℕ} [NeZero N]
    (s : Fin N → Fin 2) (k : ℕ) :
    ((2 : ℤ) ^ N - 1) * dyadicEval (prefixSeq (periodicExtend s) (k * N)) =
      ((2 : ℤ) ^ (k * N) - 1) * dyadicEval s := by
  induction k with
  | zero => rw [Nat.zero_mul, dyadicEval_prefixSeq_zero, pow_zero, sub_self, mul_zero, zero_mul]
  | succ k ih =>
    have hshift : prefixSeq (fun i ↦ periodicExtend s (k * N + i)) N = s := by
      funext i; rw [prefixSeq_apply, add_comm, periodicExtend_add_mul_period,
        periodicExtend_apply_lt s i.isLt]
    rw [Nat.succ_mul, dyadicEval_prefixSeq_add, hshift, mul_add, ih, pow_add]; ring

/-- The reduced periodic pair `(periodicRationalDenom s, -(periodicRationalNum s : ℤ))` is a
$2$-adic rational representation of `prefixSeq (periodicExtend s) (k * N)` for every `k : ℕ`. -/
theorem isRationalRep_prefixSeq_periodicExtend_mul {N : ℕ} (hN : 0 < N)
    (s : Fin N → Fin 2) (k : ℕ) :
    IsRationalRep (prefixSeq (@periodicExtend _ N ⟨hN.ne'⟩ s) (k * N))
      (periodicRationalDenom s) (-(periodicRationalNum s : ℤ)) := by
  have hne : NeZero N := ⟨hN.ne'⟩
  have hodd_q : Odd (periodicRationalDenom s : ℤ) := by
    obtain ⟨m, hm⟩ := odd_periodicRationalDenom hN s; exact ⟨m, by exact_mod_cast hm⟩
  rw [isRationalRep_iff]
  refine ⟨Nat.cast_pos.mpr (periodicRationalDenom_pos hN s), hodd_q, ?_⟩
  let g := Nat.gcd (dyadicEval s).natAbs (2 ^ N - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (two_pow_sub_one_pos hN)
  have hnum_mul : (periodicRationalNum s : ℤ) * (g : ℤ) = dyadicEval s := by
    rw [(Int.natAbs_of_nonneg (dyadicEval_nonneg s)).symm]
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (dyadicEval s).natAbs (2 ^ N - 1))
  have hden_mul : (periodicRationalDenom s : ℤ) * (g : ℤ) = (2 : ℤ) ^ N - 1 := by
    have hZ : (2 : ℤ) ^ N - 1 = ((2 ^ N - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hZ]; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (dyadicEval s).natAbs (2 ^ N - 1))
  have hid := dyadicEval_prefixSeq_periodicExtend_mul_aux s k
  rw [← hden_mul, ← hnum_mul] at hid
  have hexact : (periodicRationalDenom s : ℤ) * dyadicEval (prefixSeq (periodicExtend s) (k * N)) -
      (-(periodicRationalNum s : ℤ)) = (periodicRationalNum s : ℤ) * (2 : ℤ) ^ (k * N) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne')
    calc (g : ℤ) * ((periodicRationalDenom s : ℤ) *
            dyadicEval (prefixSeq (periodicExtend s) (k * N)) - (-(periodicRationalNum s : ℤ)))
        = ((periodicRationalDenom s : ℤ) * (g : ℤ)) *
            dyadicEval (prefixSeq (periodicExtend s) (k * N)) +
            (periodicRationalNum s : ℤ) * (g : ℤ) := by ring
      _ = ((2 : ℤ) ^ (k * N) - 1) * ((periodicRationalNum s : ℤ) * (g : ℤ)) +
            (periodicRationalNum s : ℤ) * (g : ℤ) := by rw [hid]
      _ = (g : ℤ) * ((periodicRationalNum s : ℤ) * (2 : ℤ) ^ (k * N)) := by ring
  rw [Int.modEq_iff_dvd]; exact ⟨-(periodicRationalNum s : ℤ), by linarith⟩

/-- For every `M : ℕ`, `rationalComplexity (prefixSeq (periodicExtend s) M) ≤
periodicRationalDenom s`. -/
theorem rationalComplexity_prefixSeq_periodicExtend_le {N : ℕ} (hN : 0 < N)
    (s : Fin N → Fin 2) (M : ℕ) :
    rationalComplexity (prefixSeq (@periodicExtend _ N ⟨hN.ne'⟩ s) M) ≤
      periodicRationalDenom s := by
  have hrep := (isRationalRep_prefixSeq_periodicExtend_mul hN s M).prefixSeq_of_le
    (Nat.le_mul_of_pos_right M hN)
  refine (rationalComplexity_le_of_isRationalRep hrep).trans_eq ?_
  rw [rationalRepCost_apply, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  exact max_eq_left (periodicRationalNum_le_periodicRationalDenom s)

/-- Eventual stabilization of rational complexity: for `0 < N` and `2 * N + 1 ≤ M`,
`rationalComplexity (prefixSeq (periodicExtend s) M) = periodicRationalDenom s`. -/
theorem rationalComplexity_prefixSeq_periodicExtend_eq {N : ℕ} (hN : 0 < N)
    (s : Fin N → Fin 2) {M : ℕ} (hM : 2 * N + 1 ≤ M) :
    rationalComplexity (prefixSeq (@periodicExtend _ N ⟨hN.ne'⟩ s) M) =
      periodicRationalDenom s := by
  have hne : NeZero N := ⟨hN.ne'⟩
  apply le_antisymm (rationalComplexity_prefixSeq_periodicExtend_le hN s M)
  let sM := prefixSeq (periodicExtend s) M
  let q : ℤ := periodicRationalDenom s
  let f : ℤ := -(periodicRationalNum s : ℤ)
  have hrep : IsRationalRep sM q f :=
    (isRationalRep_prefixSeq_periodicExtend_mul hN s M).prefixSeq_of_le
      (Nat.le_mul_of_pos_right M hN)
  have hgcd : Int.gcd q f = 1 := by
    dsimp only [q, f]; rw [Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm]
    exact coprime_periodicRationalNum_periodicRationalDenom hN s
  have hcost : rationalRepCost q f = periodicRationalDenom s := by
    rw [rationalRepCost_apply]; dsimp only [q, f]
    rw [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact max_eq_left (periodicRationalNum_le_periodicRationalDenom s)
  obtain ⟨q', f', hmin⟩ := exists_isMinRationalRep sM
  obtain ⟨hrep', hcost'⟩ := isMinRationalRep_iff.mp hmin
  have hle_cost := hcost'.trans_le (rationalComplexity_prefixSeq_periodicExtend_le hN s M)
  obtain ⟨hq'_pos, _, hmod'⟩ := isRationalRep_iff.mp hrep'
  obtain ⟨hq_pos, _, hmod⟩ := isRationalRep_iff.mp hrep
  have hq'_le : q' ≤ q := by
    have h1 := (le_max_left q'.natAbs f'.natAbs).trans (rationalRepCost_apply q' f' ▸ hle_cost)
    dsimp only [q]; zify at h1; rwa [abs_of_pos hq'_pos] at h1
  have hf'_le : |f'| ≤ q := by
    have h1 := (le_max_right q'.natAbs f'.natAbs).trans (rationalRepCost_apply q' f' ▸ hle_cost)
    dsimp only [q]; zify at h1; exact h1
  have hf_le : |f| ≤ q := by
    dsimp only [q, f]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast periodicRationalNum_le_periodicRationalDenom s
  have h2q2_lt : 2 * q ^ 2 < (2 : ℤ) ^ M := by
    have hq_lt_2N : q < (2 : ℤ) ^ N := by
      dsimp only [q]; exact_mod_cast periodicRationalDenom_lt_two_pow s
    have h1 := pow_lt_pow_left₀ hq_lt_2N hq_pos.le (by omega : 2 ≠ 0)
    have h3 : (2 : ℤ) ^ (2 * N + 1) ≤ (2 : ℤ) ^ M := pow_le_pow_right₀ (by norm_num) hM
    rw [pow_succ', mul_comm 2 N, pow_mul] at h3; linarith
  have hdvd : (2 : ℤ) ^ M ∣ q * f' - q' * f :=
    Int.modEq_iff_dvd.mp ((hmod.mul_left q').symm.trans
      ((by ring : q' * (q * dyadicEval sM) = q * (q' * dyadicEval sM)) ▸ hmod'.mul_left q))
  have htri : |q * f' - q' * f| < (2 : ℤ) ^ M := by
    have h1 : |q * f' - q' * f| ≤ q * |f'| + q' * |f| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_pos hq'_pos])
    have h2 := mul_le_mul_of_nonneg_left hf'_le hq_pos.le
    have h3 := mul_le_mul hq'_le hf_le (abs_nonneg _) hq_pos.le
    nlinarith
  have hzero : q * f' - q' * f = 0 := by
    by_contra hne0; rcases hdvd with ⟨c, hc⟩
    have hc1 : 1 ≤ |c| := Int.one_le_abs fun hc0 ↦ hne0 (by simp [hc, hc0])
    rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ M)] at htri; nlinarith
  have hcross : q * f' = q' * f := sub_eq_zero.mp hzero
  have hq_eq : q = q' := le_antisymm (Int.le_of_dvd hq'_pos
    ((Int.isCoprime_iff_gcd_eq_one.mpr hgcd).dvd_of_dvd_mul_right ⟨f', hcross.symm⟩)) hq'_le
  have hf_eq : f = f' := mul_left_cancel₀ hq_pos.ne' (hq_eq ▸ hcross.symm)
  rw [← hcost', ← hq_eq, ← hf_eq, hcost]

/-- Eventual stabilization of $2$-adic complexity: for `0 < N` and `2 * N + 1 ≤ M`,
`twoAdicComplexity (prefixSeq (periodicExtend s) M) = periodicTwoAdicComplexity s`. -/
theorem twoAdicComplexity_prefixSeq_periodicExtend_eq {N : ℕ} (hN : 0 < N)
    (s : Fin N → Fin 2) {M : ℕ} (hM : 2 * N + 1 ≤ M) :
    twoAdicComplexity (prefixSeq (@periodicExtend _ N ⟨hN.ne'⟩ s) M) =
      periodicTwoAdicComplexity s := by
  rw [twoAdicComplexity_def, periodicTwoAdicComplexity_def,
    rationalComplexity_prefixSeq_periodicExtend_eq hN s hM]

end PeriodicTwoAdic

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The all-zero word `0 : Fin N → F` (`N ≠ 0`) has periodic linear complexity `0`. -/
@[simp]
theorem periodicLinearComplexity_zero_word {F : Type*} [Field F] {N : ℕ} [NeZero N] :
    periodicLinearComplexity (0 : Fin N → F) = 0 := by
  have hle : periodicLinearComplexity (0 : Fin N → F) ≤ (1 : F[X]).natDegree :=
    periodicLinearComplexity_le_of_isPeriodicLFSR (f := (1 : F[X]))
      ⟨monic_one, fun t ↦ by simp⟩
  rw [natDegree_one] at hle; exact Nat.eq_zero_of_le_zero hle

/-- The all-zero binary word `0 : Fin N → Fin 2` (`0 < N`) has periodic $2$-adic complexity `0`. -/
@[simp]
theorem periodicTwoAdicComplexity_zero_word {N : ℕ} (hN : 0 < N) :
    periodicTwoAdicComplexity (0 : Fin N → Fin 2) = 0 := by
  rw [periodicTwoAdicComplexity_def, periodicRationalDenom_def]
  simp [Nat.div_self (two_pow_sub_one_pos hN)]

/-- The all-ones binary word of length `N` (`0 < N`) has periodic $2$-adic complexity `0`. -/
@[simp]
theorem periodicTwoAdicComplexity_all_ones {N : ℕ} (hN : 0 < N) :
    periodicTwoAdicComplexity (fun _ : Fin N ↦ (1 : Fin 2)) = 0 := by
  have habs2 : ((2 : ℤ) ^ N - 1).natAbs = 2 ^ N - 1 := by
    zify; rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))),
      Int.ofNat_sub Nat.one_le_two_pow]; push_cast; rfl
  rw [periodicTwoAdicComplexity_def, periodicRationalDenom_def, dyadicEval_all_ones, habs2,
    Nat.gcd_self, Nat.div_self (two_pow_sub_one_pos hN)]; simp

/-- Non-degenerate binary witness `![1, 0, 1]` of period `3`: its periodic $2$-adic complexity is
`Real.logb 2 7`. -/
private theorem periodicTwoAdicComplexity_witness_101 :
    periodicTwoAdicComplexity (![(1 : Fin 2), 0, 1]) = Real.logb 2 7 := by
  have hev : dyadicEval (![(1 : Fin 2), 0, 1]) = 5 := by simp [dyadicEval_def, Fin.sum_univ_three]
  rw [periodicTwoAdicComplexity_def, show periodicRationalDenom (![(1 : Fin 2), 0, 1]) = 7 by
    rw [periodicRationalDenom_def, hev]; decide]; simp

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-degenerate witness `![(1 : ZMod 5), 0, 1]` of period `3` over `ZMod 5`: its periodic
linear complexity is `3`. -/
private theorem periodicLinearComplexity_witness_101_zmod5 :
    periodicLinearComplexity (![(1 : ZMod 5), 0, 1]) = 3 := by
  let s : Fin 3 → ZMod 5 := ![(1 : ZMod 5), 0, 1]
  have hrev : revSeqPoly s = X ^ 2 + 1 := by
    ext n; rw [coeff_revSeqPoly]; rcases n with _ | _ | _ | n <;> simp [s, coeff_one, coeff_X_pow]
  have hcop : IsCoprime (X ^ 3 - 1 : (ZMod 5)[X]) (revSeqPoly s) := by
    rw [hrev]; refine ⟨(3 : (ZMod 5)[X]) * (X - 1), 2 * X ^ 2 + 3 * X + 3, ?_⟩
    have h5 : (5 : (ZMod 5)[X]) = 0 := by rw [← C_ofNat, show (5 : ZMod 5) = 0 by decide, map_zero]
    have h6 : (6 : (ZMod 5)[X]) = 1 := by rw [← C_ofNat, show (6 : ZMod 5) = 1 by decide, map_one]
    linear_combination h5 * X ^ 4 + h5 * X ^ 2 + h6
  rw [periodicLinearComplexity_eq_natDegree_periodicMinPoly, natDegree_periodicMinPoly,
    natDegree_eq_zero_of_isUnit (EuclideanDomain.gcd_isUnit_iff.mpr hcop), Nat.sub_zero]

/-- Sharpness witness over `ZMod 7`: for `s = ![(1 : ZMod 7), 2, 0, 0, 0, 0]` of period `6`,
`periodicMinPoly s ≠ periodicGenQuotPoly s`, demonstrating that `revSeqPoly` cannot be replaced by
`seqPoly` in the definition of `periodicMinPoly` for asymmetric periodic sequences. -/
private theorem periodicMinPoly_ne_periodicGenQuotPoly_witness :
    periodicMinPoly (![(1 : ZMod 7), 2, 0, 0, 0, 0]) ≠
      periodicGenQuotPoly (![(1 : ZMod 7), 2, 0, 0, 0, 0]) := by
  let s : Fin 6 → ZMod 7 := ![(1 : ZMod 7), 2, 0, 0, 0, 0]
  have hβ : IsPrimitiveRoot (3 : ZMod 7) 6 := IsPrimitiveRoot.mk_of_lt 3 (by omega)
    (by decide) fun l hl0 hl6 ↦ by interval_cases l <;> decide
  have hseq : seqPoly s = 1 + C 2 * X := by
    ext n; rw [coeff_seqPoly]
    rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [s, coeff_one, coeff_X]
  have hrev : revSeqPoly s = X ^ 5 + C 2 * X ^ 4 := by
    ext n; rw [coeff_revSeqPoly]; rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [s, coeff_X_pow]
  have hmin_eval : (periodicMinPoly s).eval 3 = 0 := by
    rw [periodicMinPoly_eq_prod_nonroots hβ s, eval_prod]
    refine Finset.prod_eq_zero (i := (1 : Fin 6)) ?_ (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrev, Fin.val_one, pow_one,
      eval_add, eval_pow, eval_X, eval_mul, eval_C]; decide
  have hgen_eval : (periodicGenQuotPoly s).eval 3 ≠ 0 := by
    rw [periodicGenQuotPoly_eq_prod_nonroots hβ s, eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    have hk1 : k ≠ 1 := by
      rintro rfl; apply (Finset.mem_filter.mp hk).2
      simp only [hseq, Fin.val_one, pow_one, eval_add, eval_one, eval_mul, eval_C, eval_X]; decide
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun heq ↦ hk1 (Fin.ext (hβ.pow_inj (by decide : 1 < 6) k.isLt heq).symm)
  exact fun heq ↦ hgen_eval (heq ▸ hmin_eval)

end Witnesses

end PaperLib.InformationTheory
