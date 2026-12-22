module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Periodic Integer Tilings: Mask Polynomials, Cyclic Tilings, and Coven–Meyerowitz Conditions

This module develops the algebraic and cyclotomic foundations of periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$. Finite subsets and integer-weighted multisets on $\mathbb{Z}/M\mathbb{Z}$
are encoded via their mask polynomials in $\mathbb{Z}[X]$, cyclic tilings
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ are modeled canonically via `AddSubgroup.IsComplement` and
characterized by cyclotomic divisibility, and the Coven–Meyerowitz conditions `(T1)` and `(T2)`
together with `CovenMeyerowitzConjecture`, the necessity of `(T1)`, and the prime-power base case
of `(T2)` are established.

## Main declarations

* `ZMod.maskPoly`, `ZMod.setWeight`, `ZMod.setMaskPoly`: mask polynomials in $\mathbb{Z}[X]$ of
  weighted multisets $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$ and finite subsets
  $A \subseteq \mathbb{Z}/M\mathbb{Z}$.
* `ZMod.inducedWeight`, `ZMod.natCast_val_eq_castHom`, `ZMod.weightConv`, `ZMod.translateWeight`:
  pushforward weights modulo $N$, canonical cast congruence, cyclic convolution, and translation,
  together with congruence identities modulo $X^N - 1$ and $X^M - 1$
  (`ZMod.cyclotomic_dvd_maskPoly_inducedWeight_iff`,
  `ZMod.X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv`).
* `ZMod.IsTiling`, `ZMod.isTiling_iff_card_and_cyclotomic_dvd`, `ZMod.IsTiling.cyclotomic_dvd_or`:
  cyclic tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and their cyclotomic characterization.
* `ZMod.primePowCyclotomicDivisors`, `ZMod.SatisfiesT1`, `ZMod.SatisfiesT2`,
  `ZMod.prod_dvd_of_pairwise_coprime`: prime-power cyclotomic divisor sets, the Coven–Meyerowitz
  conditions `(T1)` and `(T2)`, and pairwise-coprime product divisibility.
* `ZMod.IsTiling.satisfiesT1_left`, `ZMod.IsTiling.disjoint_primePowCyclotomicDivisors`:
  necessity of `(T1)` and exclusive prime-power cyclotomic partition for cyclic tilings.
* `ZMod.CovenMeyerowitzConjecture`, `ZMod.satisfiesT2_of_card_primeFactors_le_one`,
  `ZMod.isTiling_pair_zmod_six`, `ZMod.exists_not_satisfiesT1_and_not_isTiling_zmod_six`,
  `ZMod.exists_satisfiesT1_and_not_satisfiesT2_zmod_twelve`: the Coven–Meyerowitz `(T2)` conjecture,
  the unconditional prime-power base case, and explicit positive and negative witnesses.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

section MaskPoly

variable {M : ℕ}

/-- The mask polynomial $W(X) = \sum_{x \in \mathbb{Z}/M\mathbb{Z}} w(x) X^{\mathrm{val}(x)}
\in \mathbb{Z}[X]$ of an integer-weighted multiset $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$
(for $M \ne 0$). -/
noncomputable def maskPoly [NeZero M] (w : ZMod M → ℤ) : Polynomial ℤ :=
  ∑ x : ZMod M, Polynomial.monomial (ZMod.val x) (w x)

theorem maskPoly_def [NeZero M] (w : ZMod M → ℤ) :
    maskPoly w = ∑ x : ZMod M, Polynomial.monomial (ZMod.val x) (w x) :=
  rfl

@[simp, grind =]
theorem coeff_maskPoly [NeZero M] (w : ZMod M → ℤ) (k : ℕ) :
    (maskPoly w).coeff k = if k < M then w (k : ZMod M) else 0 := by
  rw [maskPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k : ZMod M)]
    · rw [val_natCast_of_lt hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro x _ hxk
      exact ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ natCast_zmod_val x).symm hxk
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ val_lt x) hk

/-- For $k < M$, the $k$-th coefficient of `maskPoly w` is $w(k \bmod M)$. -/
theorem coeff_maskPoly_of_lt [NeZero M] (w : ZMod M → ℤ) {k : ℕ} (hk : k < M) :
    (maskPoly w).coeff k = w (k : ZMod M) := by
  rw [coeff_maskPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- For $k \ge M$, the $k$-th coefficient of `maskPoly w` is $0$. -/
theorem coeff_maskPoly_of_le [NeZero M] (w : ZMod M → ℤ) {k : ℕ} (hk : M ≤ k) :
    (maskPoly w).coeff k = 0 := by
  rw [coeff_maskPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]

/-- The `x.val`-th coefficient of `maskPoly w` equals `w x`. -/
@[grind =]
theorem coeff_maskPoly_val [NeZero M] (w : ZMod M → ℤ) (x : ZMod M) :
    (maskPoly w).coeff x.val = w x := by
  rw [coeff_maskPoly_of_lt w (val_lt x), natCast_zmod_val]

/-- `maskPoly` is injective on weighted multisets $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$. -/
theorem maskPoly_injective [NeZero M] : Function.Injective (maskPoly (M := M)) := fun w₁ w₂ h ↦ by
  ext x
  rw [← coeff_maskPoly_val w₁ x, ← coeff_maskPoly_val w₂ x, h]

@[simp, grind =]
theorem maskPoly_eq_iff [NeZero M] {w₁ w₂ : ZMod M → ℤ} :
    maskPoly w₁ = maskPoly w₂ ↔ w₁ = w₂ :=
  maskPoly_injective.eq_iff

@[simp, grind =]
theorem maskPoly_zero [NeZero M] : maskPoly (0 : ZMod M → ℤ) = 0 := by
  ext k; simp [coeff_maskPoly]

@[simp, grind =]
theorem maskPoly_eq_zero_iff [NeZero M] {w : ZMod M → ℤ} :
    maskPoly w = 0 ↔ w = 0 := by
  rw [← maskPoly_zero (M := M), maskPoly_eq_iff]

/-- `maskPoly` preserves addition of weights. -/
theorem maskPoly_add [NeZero M] (w₁ w₂ : ZMod M → ℤ) :
    maskPoly (w₁ + w₂) = maskPoly w₁ + maskPoly w₂ := by
  ext k; simp only [coeff_add, coeff_maskPoly, Pi.add_apply]; split_ifs <;> simp

/-- `maskPoly` preserves negation of weights. -/
theorem maskPoly_neg [NeZero M] (w : ZMod M → ℤ) :
    maskPoly (-w) = -maskPoly w := by
  ext k; simp only [coeff_neg, coeff_maskPoly, Pi.neg_apply]; split_ifs <;> simp

/-- `maskPoly` preserves subtraction of weights. -/
theorem maskPoly_sub [NeZero M] (w₁ w₂ : ZMod M → ℤ) :
    maskPoly (w₁ - w₂) = maskPoly w₁ - maskPoly w₂ := by
  rw [sub_eq_add_neg, maskPoly_add, maskPoly_neg, sub_eq_add_neg]

/-- `maskPoly` preserves integer scalar multiplication of weights. -/
theorem maskPoly_smul [NeZero M] (c : ℤ) (w : ZMod M → ℤ) :
    maskPoly (c • w) = c • maskPoly w := by
  ext k; simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_maskPoly, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
theorem eval_one_maskPoly [NeZero M] (w : ZMod M → ℤ) :
    (maskPoly w).eval 1 = ∑ x : ZMod M, w x := by
  simp [maskPoly_def, eval_finsetSum]

/-- When the mask polynomial `maskPoly w` is nonzero, its degree is strictly less than $M$. -/
theorem natDegree_maskPoly_lt [NeZero M] {w : ZMod M → ℤ} (hw : maskPoly w ≠ 0) :
    (maskPoly w).natDegree < M := by
  by_contra hle
  exact leadingCoeff_ne_zero.mpr hw (coeff_maskPoly_of_le w (not_lt.mp hle))

/-- The $0$-$1$ indicator weight function $\mathbf{1}_A : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$
of a finite set $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def setWeight (A : Finset (ZMod M)) (x : ZMod M) : ℤ :=
  if x ∈ A then 1 else 0

theorem setWeight_def (A : Finset (ZMod M)) :
    setWeight A = fun x ↦ if x ∈ A then 1 else 0 :=
  rfl

@[simp, grind =]
theorem setWeight_apply (A : Finset (ZMod M)) (x : ZMod M) :
    setWeight A x = if x ∈ A then 1 else 0 :=
  rfl

@[simp, grind =]
theorem setWeight_empty : setWeight (∅ : Finset (ZMod M)) = 0 := by
  ext x; simp [setWeight_apply]

/-- The mask polynomial $A(X) = \sum_{a \in A} X^{\mathrm{val}(a)} \in \mathbb{Z}[X]$ of a finite
subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
noncomputable def setMaskPoly (A : Finset (ZMod M)) : Polynomial ℤ :=
  ∑ a ∈ A, Polynomial.X ^ ZMod.val a

theorem setMaskPoly_def (A : Finset (ZMod M)) :
    setMaskPoly A = ∑ a ∈ A, Polynomial.X ^ ZMod.val a :=
  rfl

/-- The set mask polynomial `setMaskPoly A` coincides with `maskPoly (setWeight A)`. -/
theorem setMaskPoly_eq_maskPoly [NeZero M] (A : Finset (ZMod M)) :
    setMaskPoly A = maskPoly (setWeight A) := by
  rw [maskPoly_def, setMaskPoly_def]
  simp_rw [setWeight_apply, ← C_mul_X_pow_eq_monomial, apply_ite C, map_one, map_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

@[simp, grind =]
theorem setMaskPoly_empty : setMaskPoly (∅ : Finset (ZMod M)) = 0 := by
  simp [setMaskPoly_def]

@[simp, grind =]
theorem setMaskPoly_singleton (a : ZMod M) :
    setMaskPoly ({a} : Finset (ZMod M)) = Polynomial.X ^ ZMod.val a := by
  simp [setMaskPoly_def]

/-- `setMaskPoly` is additive on disjoint unions. -/
theorem setMaskPoly_disjoint_union {A B : Finset (ZMod M)} (h : Disjoint A B) :
    setMaskPoly (A ∪ B) = setMaskPoly A + setMaskPoly B := by
  rw [setMaskPoly_def, Finset.sum_union h, ← setMaskPoly_def, ← setMaskPoly_def]

@[simp, grind =]
theorem coeff_setMaskPoly [NeZero M] (A : Finset (ZMod M)) (k : ℕ) :
    (setMaskPoly A).coeff k = if k < M ∧ (k : ZMod M) ∈ A then 1 else 0 := by
  rw [setMaskPoly_eq_maskPoly, coeff_maskPoly, setWeight_apply]
  split_ifs <;> tauto

@[simp, grind =]
theorem eval_one_setMaskPoly (A : Finset (ZMod M)) :
    (setMaskPoly A).eval 1 = (A.card : ℤ) := by
  simp [setMaskPoly_def, eval_finsetSum]

@[simp, grind =]
theorem setMaskPoly_univ [NeZero M] :
    setMaskPoly (Finset.univ : Finset (ZMod M)) = ∑ j ∈ Finset.range M, Polynomial.X ^ j := by
  ext k
  rw [coeff_setMaskPoly, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.mem_univ, and_true, Finset.sum_ite_eq, Finset.mem_range]

@[simp, grind =]
theorem setMaskPoly_eq_zero_iff {A : Finset (ZMod M)} :
    setMaskPoly A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ setMaskPoly_empty⟩
  have hcard : (A.card : ℤ) = 0 := by rw [← eval_one_setMaskPoly, h, eval_zero]
  exact Finset.card_eq_zero.mp (Int.ofNat_eq_zero.mp hcard)

/-- The induced weight function $w^N : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ obtained by pushing
forward $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$ along reduction modulo $N$. -/
def inducedWeight [NeZero M] (N : ℕ) (w : ZMod M → ℤ) (y : ZMod N) : ℤ :=
  ∑ x : ZMod M with (x.val : ZMod N) = y, w x

theorem inducedWeight_def [NeZero M] (N : ℕ) (w : ZMod M → ℤ) :
    inducedWeight N w = fun y ↦ ∑ x : ZMod M with (x.val : ZMod N) = y, w x :=
  rfl

@[simp, grind =]
theorem inducedWeight_apply [NeZero M] (N : ℕ) (w : ZMod M → ℤ) (y : ZMod N) :
    inducedWeight N w y = ∑ x : ZMod M with (x.val : ZMod N) = y, w x :=
  rfl

/-- When $N \mid M$, reducing `x.val` modulo $N$ agrees with the canonical ring homomorphism
`ZMod.castHom h (ZMod N) x`. -/
theorem natCast_val_eq_castHom [NeZero M] {N : ℕ} (h : N ∣ M) (x : ZMod M) :
    (x.val : ZMod N) = ZMod.castHom h (ZMod N) x := by
  conv_rhs => rw [← natCast_zmod_val x, map_natCast]

/-- When $N \mid M$, `inducedWeight N w y` sums $w(x)$ over the `ZMod.castHom` fiber above $y$. -/
theorem inducedWeight_eq_sum_castHom [NeZero M] {N : ℕ} (h : N ∣ M) (w : ZMod M → ℤ)
    (y : ZMod N) :
    inducedWeight N w y = ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y, w x := by
  simp_rw [inducedWeight_apply, natCast_val_eq_castHom h]

/-- Pushing forward a weight modulo $N$ preserves the total weight sum. -/
@[grind =]
theorem sum_inducedWeight [NeZero M] (N : ℕ) [Fintype (ZMod N)] (w : ZMod M → ℤ) :
    ∑ y : ZMod N, inducedWeight N w y = ∑ x : ZMod M, w x := by
  simp_rw [inducedWeight_apply]
  exact Finset.sum_fiberwise Finset.univ (fun x : ZMod M ↦ (x.val : ZMod N)) w

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod {N : ℕ} (a : ℕ) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ (a % N) := by
  have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  conv_rhs => arg 1; rw [hdiv, pow_add, pow_mul]
  have hsub : ((X : Polynomial ℤ) ^ N) ^ (a / N) * X ^ (a % N) - X ^ (a % N) =
      (((X : Polynomial ℤ) ^ N) ^ (a / N) - 1 ^ (a / N)) * X ^ (a % N) := by rw [one_pow]; ring
  rw [hsub]
  exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 (a / N)) _

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq {N : ℕ} {a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ b := by
  have hmod : a % N = b % N := by simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
  have h1 := X_pow_sub_one_dvd_X_pow_sub_X_pow_mod (N := N) a
  have h2 := X_pow_sub_one_dvd_X_pow_sub_X_pow_mod (N := N) b
  rw [hmod] at h1
  simpa using dvd_sub h1 h2

/-- Reducing weights modulo $N \mid M$ changes the mask polynomial by a multiple of $X^N - 1$. -/
theorem X_pow_sub_one_dvd_maskPoly_sub_inducedWeight [NeZero M] {N : ℕ} [NeZero N] (h : N ∣ M)
    (w : ZMod M → ℤ) :
    (X ^ N - 1 : Polynomial ℤ) ∣ maskPoly w - maskPoly (inducedWeight N w) := by
  rw [maskPoly_def, maskPoly_def]
  simp_rw [inducedWeight_eq_sum_castHom h, ← C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
  have hfiber : (∑ y : ZMod N, ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y,
        C (w x) * X ^ y.val) =
      ∑ x : ZMod M, C (w x) * X ^ (ZMod.castHom h (ZMod N) x).val := by
    have hcongr : ∀ y : ZMod N,
        (∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y, C (w x) * X ^ y.val) =
          ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y,
            C (w x) * X ^ (ZMod.castHom h (ZMod N) x).val := fun y ↦
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise Finset.univ (fun x : ZMod M ↦ ZMod.castHom h (ZMod N) x) _
  rw [hfiber, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have hsub : C (w x) * X ^ x.val - C (w x) * X ^ (ZMod.castHom h (ZMod N) x).val =
      C (w x) * (X ^ x.val - X ^ (ZMod.castHom h (ZMod N) x).val) := by ring
  rw [hsub]
  refine dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq ?_) _
  rw [natCast_zmod_val, natCast_val_eq_castHom h]

/-- For $N \mid M$ and $d \mid N$, $\Phi_d(X)$ divides the induced mask polynomial modulo $N$ if and
only if $\Phi_d(X)$ divides `maskPoly w`. -/
theorem cyclotomic_dvd_maskPoly_inducedWeight_iff [NeZero M] {N d : ℕ} [NeZero N] (hNM : N ∣ M)
    (hdN : d ∣ N) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic d ℤ ∣ maskPoly (inducedWeight N w) ↔
      Polynomial.cyclotomic d ℤ ∣ maskPoly w := by
  have hdvd_XN : Polynomial.cyclotomic d ℤ ∣ X ^ N - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdN, NeZero.ne N⟩)
  have hdiff : Polynomial.cyclotomic d ℤ ∣ maskPoly w - maskPoly (inducedWeight N w) :=
    hdvd_XN.trans (X_pow_sub_one_dvd_maskPoly_sub_inducedWeight hNM w)
  exact ⟨fun h ↦ by simpa using dvd_add hdiff h, fun h ↦ by simpa using dvd_sub h hdiff⟩

/-- Convolution $(w_1 * w_2)(x) = \sum_{y \in \mathbb{Z}/M\mathbb{Z}} w_1(x - y) w_2(y)$ of two
integer-weighted multisets on $\mathbb{Z}/M\mathbb{Z}$. -/
def weightConv [NeZero M] (w₁ w₂ : ZMod M → ℤ) (x : ZMod M) : ℤ :=
  ∑ y : ZMod M, w₁ (x - y) * w₂ y

theorem weightConv_def [NeZero M] (w₁ w₂ : ZMod M → ℤ) :
    weightConv w₁ w₂ = fun x ↦ ∑ y : ZMod M, w₁ (x - y) * w₂ y :=
  rfl

@[simp, grind =]
theorem weightConv_apply [NeZero M] (w₁ w₂ : ZMod M → ℤ) (x : ZMod M) :
    weightConv w₁ w₂ x = ∑ y : ZMod M, w₁ (x - y) * w₂ y :=
  rfl

/-- Convolution of integer weights on $\mathbb{Z}/M\mathbb{Z}$ is commutative. -/
theorem weightConv_comm [NeZero M] (w₁ w₂ : ZMod M → ℤ) :
    weightConv w₁ w₂ = weightConv w₂ w₁ := by
  ext x
  simp_rw [weightConv_apply]
  exact Finset.sum_equiv (Equiv.subLeft x) (by simp) fun y _ ↦ by simp [mul_comm]

/-- Convolution of integer weights on $\mathbb{Z}/M\mathbb{Z}$ is associative. -/
theorem weightConv_assoc [NeZero M] (w₁ w₂ w₃ : ZMod M → ℤ) :
    weightConv (weightConv w₁ w₂) w₃ = weightConv w₁ (weightConv w₂ w₃) := by
  ext x
  simp_rw [weightConv_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h1 : (∑ y : ZMod M, ∑ z : ZMod M, w₁ (x - y - z) * (w₂ z * w₃ y)) =
      ∑ y : ZMod M, ∑ u : ZMod M, w₁ (x - u) * (w₂ (u - y) * w₃ y) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_equiv (Equiv.addLeft y) (by simp) fun z _ ↦ by
      simp [sub_sub]
  rw [h1, Finset.sum_comm]

/-- Multiplication of mask polynomials agrees modulo $X^M - 1$ with the mask polynomial of
`weightConv`. -/
theorem X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv [NeZero M] (w₁ w₂ : ZMod M → ℤ) :
    (X ^ M - 1 : Polynomial ℤ) ∣ maskPoly w₁ * maskPoly w₂ - maskPoly (weightConv w₁ w₂) := by
  rw [maskPoly_def, maskPoly_def, maskPoly_def]
  simp_rw [weightConv_apply, ← C_mul_X_pow_eq_monomial, Finset.sum_mul, Finset.mul_sum, map_sum]
  have hconv : (∑ x : ZMod M, ∑ y : ZMod M, C (w₁ (x - y) * w₂ y) * X ^ x.val) =
      ∑ a : ZMod M, ∑ b : ZMod M, C (w₁ a * w₂ b) * X ^ (a + b).val := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_equiv (Equiv.subRight b) (by simp) fun x _ ↦ by
      simp
  simp_rw [Finset.sum_mul]
  rw [hconv, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ ↦ ?_
  have hterm : C (w₁ a) * X ^ a.val * (C (w₂ b) * X ^ b.val) -
      C (w₁ a * w₂ b) * X ^ (a + b).val =
      C (w₁ a * w₂ b) * (X ^ (a.val + b.val) - X ^ (a + b).val) := by rw [map_mul, pow_add]; ring
  rw [hterm]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq (by simp)) _

/-- Translation of a weighted multiset $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$ by
$t \in \mathbb{Z}/M\mathbb{Z}$, defined by $(\tau_t w)(x) = w(x - t)$. -/
def translateWeight (t : ZMod M) (w : ZMod M → ℤ) (x : ZMod M) : ℤ :=
  w (x - t)

theorem translateWeight_def (t : ZMod M) (w : ZMod M → ℤ) :
    translateWeight t w = fun x ↦ w (x - t) :=
  rfl

@[simp, grind =]
theorem translateWeight_apply (t : ZMod M) (w : ZMod M → ℤ) (x : ZMod M) :
    translateWeight t w x = w (x - t) :=
  rfl

@[simp, grind =]
theorem translateWeight_zero (w : ZMod M → ℤ) :
    translateWeight 0 w = w := by
  ext x; simp [translateWeight_apply]

/-- Weight translation is additive in the shift parameter. -/
theorem translateWeight_add (s t : ZMod M) (w : ZMod M → ℤ) :
    translateWeight (s + t) w = translateWeight s (translateWeight t w) := by
  ext x; exact congrArg w (by ring)

/-- Translating a subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ translates its indicator weight. -/
theorem setWeight_vadd (t : ZMod M) (A : Finset (ZMod M)) :
    setWeight (t +ᵥ A) = translateWeight t (setWeight A) := by
  ext x
  simp only [setWeight_apply, translateWeight_apply, Finset.mem_vadd_finset]
  have heq : (∃ a ∈ A, t + a = x) ↔ x - t ∈ A :=
    ⟨fun ⟨a, ha, hta⟩ ↦ by rwa [← hta, add_sub_cancel_left],
      fun h ↦ ⟨x - t, h, add_sub_cancel _ _⟩⟩
  simp [heq]

/-- Translating a weighted multiset by $t \in \mathbb{Z}/M\mathbb{Z}$ multiplies its mask
polynomial by $X^{\mathrm{val}(t)}$ modulo $X^M - 1$. -/
theorem X_pow_sub_one_dvd_X_pow_mul_maskPoly_sub_translateWeight [NeZero M] (t : ZMod M)
    (w : ZMod M → ℤ) :
    (X ^ M - 1 : Polynomial ℤ) ∣ X ^ t.val * maskPoly w - maskPoly (translateWeight t w) := by
  rw [maskPoly_def, maskPoly_def, Finset.mul_sum]
  simp_rw [translateWeight_apply, ← C_mul_X_pow_eq_monomial]
  have hshift : ∑ x : ZMod M, C (w (x - t)) * X ^ x.val =
      ∑ y : ZMod M, C (w y) * X ^ (t + y).val :=
    Finset.sum_equiv (Equiv.subRight t) (by simp) fun x _ ↦ by simp [add_sub_cancel]
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun y _ ↦ ?_
  have hterm : X ^ t.val * (C (w y) * X ^ y.val) - C (w y) * X ^ (t + y).val =
      C (w y) * (X ^ (t.val + y.val) - X ^ (t + y).val) := by rw [pow_add]; ring
  rw [hterm]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq (by simp)) _

/-- Translating a subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ by $t$ multiplies its mask
polynomial by $X^{\mathrm{val}(t)}$ modulo $X^M - 1$. -/
theorem X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd [NeZero M] (t : ZMod M)
    (A : Finset (ZMod M)) :
    (X ^ M - 1 : Polynomial ℤ) ∣ X ^ t.val * setMaskPoly A - setMaskPoly (t +ᵥ A) := by
  rw [setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly, setWeight_vadd]
  exact X_pow_sub_one_dvd_X_pow_mul_maskPoly_sub_translateWeight t (setWeight A)

end MaskPoly

section CyclicTiling

variable {M : ℕ}

/-- Two finite subsets $A, B \subseteq \mathbb{Z}/M\mathbb{Z}$ form a cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ if addition $(a, b) \mapsto a + b$ is a bijection from
$A \times B$ onto $\mathbb{Z}/M\mathbb{Z}$, modeled canonically via `AddSubgroup.IsComplement`. -/
def IsTiling (A B : Finset (ZMod M)) : Prop :=
  AddSubgroup.IsComplement (A : Set (ZMod M)) (B : Set (ZMod M))

theorem isTiling_def (A B : Finset (ZMod M)) :
    IsTiling A B = AddSubgroup.IsComplement (A : Set (ZMod M)) (B : Set (ZMod M)) :=
  rfl

@[grind =]
theorem isTiling_iff_isComplement (A B : Finset (ZMod M)) :
    IsTiling A B ↔ AddSubgroup.IsComplement (A : Set (ZMod M)) (B : Set (ZMod M)) :=
  Iff.rfl

/-- `IsTiling A B` holds if and only if every $x \in \mathbb{Z}/M\mathbb{Z}$ has a unique
representation $x = a + b$ with $(a, b) \in A \times B$. -/
theorem isTiling_iff_existsUnique {A B : Finset (ZMod M)} :
    IsTiling A B ↔ ∀ x : ZMod M, ∃! p, p ∈ A ×ˢ B ∧ p.1 + p.2 = x := by
  rw [isTiling_iff_isComplement, AddSubgroup.isComplement_iff_existsUnique]
  refine forall_congr' fun x ↦
    ⟨fun ⟨⟨a, b⟩, hsum, huniq⟩ ↦ ?_, fun ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨(a.val, b.val), ⟨Finset.mem_product.mpr ⟨a.property, b.property⟩, hsum⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
    rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
    have heq := huniq (⟨a', ha'⟩, ⟨b', hb'⟩) hsum'
    exact Prod.ext (congrArg Subtype.val (Prod.ext_iff.mp heq).1)
      (congrArg Subtype.val (Prod.ext_iff.mp heq).2)
  · rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hsum, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hsum'
    have heq := huniq (a', b') ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hsum'⟩
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp heq).1)
      (Subtype.ext (Prod.ext_iff.mp heq).2)

/-- Cyclic tiling is symmetric in the two tile factors $A$ and $B$. -/
theorem IsTiling.symm {A B : Finset (ZMod M)} (h : IsTiling A B) : IsTiling B A := by
  rw [isTiling_iff_existsUnique] at h ⊢
  intro x
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := h x
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  refine ⟨(b, a), ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by rw [add_comm, hsum]⟩, ?_⟩
  rintro ⟨b', a'⟩ ⟨hba', hsum'⟩
  rcases Finset.mem_product.mp hba' with ⟨hb', ha'⟩
  have heq := huniq (a', b') ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, by rw [add_comm, hsum']⟩
  exact Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1

/-- Symmetry equivalence `IsTiling A B ↔ IsTiling B A`. -/
theorem isTiling_comm {A B : Finset (ZMod M)} : IsTiling A B ↔ IsTiling B A :=
  ⟨IsTiling.symm, IsTiling.symm⟩

@[simp]
theorem not_isTiling_empty_left (B : Finset (ZMod M)) : ¬ IsTiling ∅ B := by
  simp [isTiling_iff_isComplement]

@[simp]
theorem not_isTiling_empty_right (A : Finset (ZMod M)) : ¬ IsTiling A ∅ := by
  simp [isTiling_iff_isComplement]

/-- The left factor of a cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is nonempty. -/
theorem IsTiling.nonempty_left {A B : Finset (ZMod M)} (h : IsTiling A B) : A.Nonempty := by
  rw [← Finset.coe_nonempty]
  exact AddSubgroup.IsComplement.nonempty_left h

/-- The right factor of a cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is nonempty. -/
theorem IsTiling.nonempty_right {A B : Finset (ZMod M)} (h : IsTiling A B) : B.Nonempty :=
  h.symm.nonempty_left

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), then $|A| \cdot |B| = M$. -/
theorem IsTiling.card_mul_card [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    A.card * B.card = M := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using AddSubgroup.IsComplement.card_mul_card h

/-- Translating the left tile factor preserves cyclic tilings. -/
theorem IsTiling.vadd_left {A B : Finset (ZMod M)} (h : IsTiling A B) (t : ZMod M) :
    IsTiling (t +ᵥ A) B := by
  rw [isTiling_iff_existsUnique] at h ⊢
  intro x
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := h (x - t)
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  refine ⟨(t + a, b), ⟨Finset.mem_product.mpr ⟨Finset.vadd_mem_vadd_finset ha, hb⟩, ?_⟩, ?_⟩
  · rw [add_assoc, hsum, add_sub_cancel]
  · rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
    rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
    rcases Finset.mem_vadd_finset.mp ha' with ⟨a₀, ha₀, rfl⟩
    have hsum₀ : a₀ + b' = x - t := by
      rw [eq_sub_iff_add_eq]; calc a₀ + b' + t = t + a₀ + b' := by ring
        _ = x := hsum'
    rcases Prod.ext_iff.mp (huniq (a₀, b') ⟨Finset.mem_product.mpr ⟨ha₀, hb'⟩, hsum₀⟩) with
      ⟨rfl, rfl⟩
    rfl

/-- Translating the right tile factor preserves cyclic tilings. -/
theorem IsTiling.vadd_right {A B : Finset (ZMod M)} (h : IsTiling A B) (t : ZMod M) :
    IsTiling A (t +ᵥ B) :=
  (h.symm.vadd_left t).symm

@[simp, grind =]
theorem isTiling_vadd_left_iff {A B : Finset (ZMod M)} (t : ZMod M) :
    IsTiling (t +ᵥ A) B ↔ IsTiling A B :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-t), fun h ↦ h.vadd_left t⟩

@[simp, grind =]
theorem isTiling_vadd_right_iff {A B : Finset (ZMod M)} (t : ZMod M) :
    IsTiling A (t +ᵥ B) ↔ IsTiling A B :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-t), fun h ↦ h.vadd_right t⟩

/-- `IsTiling A B` holds if and only if the indicator convolution `weightConv (setWeight A)
(setWeight B)` equals the constant function `1` on $\mathbb{Z}/M\mathbb{Z}$. -/
theorem isTiling_iff_weightConv_setWeight [NeZero M] {A B : Finset (ZMod M)} :
    IsTiling A B ↔ weightConv (setWeight A) (setWeight B) = fun _ ↦ 1 := by
  have hconv_card : ∀ x : ZMod M, weightConv (setWeight A) (setWeight B) x =
      (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = x).card : ℤ) := fun x ↦ by
    rw [weightConv_apply]
    simp_rw [setWeight_apply]
    have hbij : (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = x).card : ℤ) =
        ((Finset.univ.filter fun y : ZMod M ↦ x - y ∈ A ∧ y ∈ B).card : ℤ) := by
      congr 1
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        simp [ha, hb]
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hbeq
        simp only at hbeq; subst hbeq
        exact Prod.ext (add_right_cancel ((Finset.mem_filter.mp hp₁).2.trans
          (Finset.mem_filter.mp hp₂).2.symm)) rfl
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(x - y, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hy, sub_add_cancel x y⟩,
          rfl⟩
    rw [hbij, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases ha : x - y ∈ A <;> by_cases hb : y ∈ B <;> simp [ha, hb]
  rw [isTiling_iff_existsUnique, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [hconv_card x, ← Nat.cast_one, Nat.cast_inj, Finset.card_eq_one]
  refine ⟨fun ⟨p, hp, huniq⟩ ↦ ⟨p, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr hp, fun q hq ↦ huniq q (Finset.mem_filter.mp hq)⟩⟩,
    fun ⟨p, hp⟩ ↦ ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem] at hp
  exact ⟨p, Finset.mem_filter.mp hp.1, fun q hq ↦ hp.2 q (Finset.mem_filter.mpr hq)⟩

/-- Polynomial characterization of cyclic tilings: $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ if and
only if $A(X) B(X) \equiv \sum_{j = 0}^{M - 1} X^j \pmod{X^M - 1}$ in $\mathbb{Z}[X]$. -/
theorem isTiling_iff_setMaskPoly_mul_mod [NeZero M] {A B : Finset (ZMod M)} :
    IsTiling A B ↔
      (X ^ M - 1 : Polynomial ℤ) ∣
        setMaskPoly A * setMaskPoly B - ∑ j ∈ Finset.range M, Polynomial.X ^ j := by
  have hones : maskPoly (fun _ : ZMod M ↦ (1 : ℤ)) = ∑ j ∈ Finset.range M, Polynomial.X ^ j := by
    rw [← setMaskPoly_univ, setMaskPoly_eq_maskPoly]; congr 1; ext x; simp [setWeight_apply]
  have hmod := X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv (setWeight A) (setWeight B)
  rw [← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly] at hmod
  rw [isTiling_iff_weightConv_setWeight]
  refine ⟨fun h ↦ by rwa [h, hones] at hmod, fun h ↦ ?_⟩
  rw [← hones] at h
  have hdvd : (X ^ M - 1 : Polynomial ℤ) ∣
      maskPoly (weightConv (setWeight A) (setWeight B) - fun _ ↦ 1) := by
    rw [maskPoly_sub]; simpa using dvd_sub h hmod
  by_contra hne
  have hpoly_ne : maskPoly (weightConv (setWeight A) (setWeight B) - fun _ ↦ 1) ≠ 0 := by
    rwa [Ne, maskPoly_eq_zero_iff, sub_eq_zero]
  have hdeg_lt := natDegree_maskPoly_lt hpoly_ne
  have hdeg_XM : (X ^ M - 1 : Polynomial ℤ).natDegree = M := by
    simpa using natDegree_X_pow_sub_C (n := M) (a := (1 : ℤ))
  have hdeg_le := natDegree_le_of_dvd hdvd hpoly_ne
  lia

/-- For $s > 0$, $\Phi_s(X)$ is prime in $\mathbb{Z}[X]$, so $\Phi_s(X) \mid P(X) Q(X)$ if and only
if $\Phi_s(X) \mid P(X)$ or $\Phi_s(X) \mid Q(X)$. -/
theorem cyclotomic_dvd_mul_iff {s : ℕ} (hs : 0 < s) (P Q : Polynomial ℤ) :
    Polynomial.cyclotomic s ℤ ∣ P * Q ↔
      Polynomial.cyclotomic s ℤ ∣ P ∨ Polynomial.cyclotomic s ℤ ∣ Q :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Polynomial.cyclotomic.irreducible hs)).dvd_mul

private lemma prod_cyclotomic_dvd_of_forall_dvd {S : Finset ℕ} {P : Polynomial ℤ}
    (hdvd : ∀ s ∈ S, Polynomial.cyclotomic s ℤ ∣ P) :
    (∏ s ∈ S, Polynomial.cyclotomic s ℤ) ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : Polynomial.cyclotomic a ℤ ∣ P := hdvd a (Finset.mem_insert_self a S)
    have hS_dvd : (∏ s ∈ S, Polynomial.cyclotomic s ℤ) ∣ P :=
      ih fun s hs ↦ hdvd s (Finset.mem_insert_of_mem hs)
    have hprim : ((Polynomial.cyclotomic a ℤ) * ∏ s ∈ S, Polynomial.cyclotomic s ℤ).IsPrimitive :=
      (Polynomial.cyclotomic.monic a ℤ |>.mul
        (monic_prod_of_monic _ _ fun s _ ↦ Polynomial.cyclotomic.monic s ℤ)).isPrimitive
    refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
    rw [Polynomial.map_mul]
    refine IsCoprime.mul_dvd ?_ (map_dvd (Int.castRingHom ℚ) ha_dvd)
      (map_dvd (Int.castRingHom ℚ) hS_dvd)
    rw [Polynomial.map_prod]
    refine IsCoprime.prod_right fun s hs ↦ ?_
    have hne : a ≠ s := fun h ↦ ha (h ▸ hs)
    simpa [Polynomial.map_cyclotomic] using Polynomial.cyclotomic.isCoprime_rat hne

/-- Cyclotomic characterization of cyclic tilings: $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$)
if and only if $|A| \cdot |B| = M$ and $\Phi_s(X) \mid A(X) B(X)$ in $\mathbb{Z}[X]$ for every
divisor $s \mid M$ with $s \ne 1$. -/
theorem isTiling_iff_card_and_cyclotomic_dvd [NeZero M] {A B : Finset (ZMod M)} :
    IsTiling A B ↔
      A.card * B.card = M ∧
        ∀ s ∈ M.divisors, s ≠ 1 → Polynomial.cyclotomic s ℤ ∣ setMaskPoly A * setMaskPoly B := by
  have hMpos : 0 < M := NeZero.pos M
  rw [isTiling_iff_setMaskPoly_mul_mod]
  refine ⟨fun hdvd ↦ ?_, fun ⟨hcard, hcyc⟩ ↦ ?_⟩
  · have hcard : A.card * B.card = M := by
      obtain ⟨Q, hQ⟩ := hdvd
      have heval := congrArg (eval 1) hQ
      simp only [eval_sub, eval_mul, eval_one_setMaskPoly, eval_finsetSum, eval_pow, eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, eval_one, sub_self,
        zero_mul, sub_eq_zero] at heval
      exact_mod_cast heval
    refine ⟨hcard, fun s hs hs1 ↦ ?_⟩
    have hs_dvd_XM : Polynomial.cyclotomic s ℤ ∣ X ^ M - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hMpos ℤ]
      exact Finset.dvd_prod_of_mem _ hs
    have hs_dvd_geom : Polynomial.cyclotomic s ℤ ∣ ∑ j ∈ Finset.range M, (X : Polynomial ℤ) ^ j :=
      cyclotomic_dvd_geom_sum_of_dvd ℤ (Nat.dvd_of_mem_divisors hs) hs1
    simpa using dvd_add (hs_dvd_XM.trans hdvd) hs_dvd_geom
  · have hgeom_dvd : (∑ j ∈ Finset.range M, (X : Polynomial ℤ) ^ j) ∣
        setMaskPoly A * setMaskPoly B - ∑ j ∈ Finset.range M, (X : Polynomial ℤ) ^ j := by
      refine dvd_sub ?_ dvd_rfl
      rw [← prod_cyclotomic_eq_geom_sum hMpos ℤ]
      exact prod_cyclotomic_dvd_of_forall_dvd fun s hs ↦
        hcyc s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1
    obtain ⟨Q, hQ⟩ := hgeom_dvd
    have heval_Q : Q.eval 1 = 0 := by
      have heval := congrArg (eval 1) hQ
      simp only [eval_sub, eval_mul, eval_one_setMaskPoly, eval_finsetSum, eval_pow, eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heval
      have hcardZ : (A.card : ℤ) * (B.card : ℤ) = (M : ℤ) := by exact_mod_cast hcard
      rw [hcardZ, sub_self] at heval
      exact (mul_eq_zero.mp heval.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr heval_Q
    exact ⟨R, by rw [hQ, hR, map_one, ← mul_assoc, geom_sum_mul]⟩

/-- In any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, each nontrivial divisor $s \mid M$
($s \ne 1$) satisfies $\Phi_s(X) \mid A(X)$ or $\Phi_s(X) \mid B(X)$. -/
theorem IsTiling.cyclotomic_dvd_or [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {s : ℕ} (hs : s ∣ M) (hs1 : s ≠ 1) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly A ∨ Polynomial.cyclotomic s ℤ ∣ setMaskPoly B := by
  have hs_mem : s ∈ M.divisors := Nat.mem_divisors.mpr ⟨hs, NeZero.ne M⟩
  exact (cyclotomic_dvd_mul_iff (Nat.pos_of_mem_divisors hs_mem) _ _).mp
    ((isTiling_iff_card_and_cyclotomic_dvd.mp h).2 s hs_mem hs1)

end CyclicTiling

section CovenMeyerowitz

variable {M : ℕ}

/-- The set $S_A$ of prime-power divisors $s \mid M$ whose cyclotomic polynomial $\Phi_s(X)$
divides `setMaskPoly A`. -/
noncomputable def primePowCyclotomicDivisors (A : Finset (ZMod M)) : Finset ℕ :=
  @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ setMaskPoly A)
    (Classical.decPred _) M.divisors

theorem primePowCyclotomicDivisors_def (A : Finset (ZMod M)) :
    primePowCyclotomicDivisors A =
      @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ setMaskPoly A)
        (Classical.decPred _) M.divisors :=
  rfl

@[simp, grind =]
theorem mem_primePowCyclotomicDivisors_iff [NeZero M] {A : Finset (ZMod M)} {s : ℕ} :
    s ∈ primePowCyclotomicDivisors A ↔
      s ∣ M ∧ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ setMaskPoly A := by
  rw [primePowCyclotomicDivisors_def, @Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨hsM, _⟩, hsP, hdvd⟩ ↦ ⟨hsM, hsP, hdvd⟩,
    fun ⟨hsM, hsP, hdvd⟩ ↦ ⟨⟨hsM, NeZero.ne M⟩, hsP, hdvd⟩⟩

/-- The Coven–Meyerowitz counting condition `(T1)`: $|A| = \prod_{s \in S_A} \Phi_s(1)$. -/
def SatisfiesT1 (A : Finset (ZMod M)) : Prop :=
  (A.card : ℤ) = ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1

theorem satisfiesT1_def (A : Finset (ZMod M)) :
    SatisfiesT1 A =
      ((A.card : ℤ) = ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1) :=
  rfl

@[grind =]
theorem satisfiesT1_iff {A : Finset (ZMod M)} :
    SatisfiesT1 A ↔
      (A.card : ℤ) = ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1 :=
  Iff.rfl

private lemma eval_one_cyclotomic_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    (Polynomial.cyclotomic s ℤ).eval 1 = (s.minFac : ℤ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_one_cyclotomic_prime_pow, hp.pow_minFac hk.ne']

/-- Natural-number formulation of `(T1)`: $|A| = \prod_{s \in S_A} \mathrm{minFac}(s)$. -/
theorem satisfiesT1_iff_nat [NeZero M] {A : Finset (ZMod M)} :
    SatisfiesT1 A ↔ A.card = ∏ s ∈ primePowCyclotomicDivisors A, s.minFac := by
  rw [satisfiesT1_iff]
  have hprod : (∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1) =
      ↑(∏ s ∈ primePowCyclotomicDivisors A, s.minFac) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun s hs ↦
      eval_one_cyclotomic_of_isPrimePow (mem_primePowCyclotomicDivisors_iff.mp hs).2.1
  rw [hprod, Nat.cast_inj]

/-- The Coven–Meyerowitz prime-power combination condition `(T2)`: for every nonempty pairwise
coprime subset $S \subseteq S_A$, $\Phi_{\prod_{s \in S} s}(X) \mid A(X)$ in $\mathbb{Z}[X]$. -/
def SatisfiesT2 (A : Finset (ZMod M)) : Prop :=
  ∀ S ⊆ primePowCyclotomicDivisors A,
    (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
      Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly A

theorem satisfiesT2_def (A : Finset (ZMod M)) :
    SatisfiesT2 A =
      (∀ S ⊆ primePowCyclotomicDivisors A,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly A) :=
  rfl

@[grind =]
theorem satisfiesT2_iff {A : Finset (ZMod M)} :
    SatisfiesT2 A ↔
      ∀ S ⊆ primePowCyclotomicDivisors A,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly A :=
  Iff.rfl

/-- For any divisor $s \mid M$ with $s > 1$, cyclotomic divisibility $\Phi_s(X) \mid A(X)$ is
invariant under translation $t +ᵥ A$. -/
theorem cyclotomic_dvd_setMaskPoly_vadd_iff [NeZero M] (t : ZMod M) (A : Finset (ZMod M))
    {s : ℕ} (hsM : s ∣ M) (hs1 : 1 < s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (t +ᵥ A) ↔
      Polynomial.cyclotomic s ℤ ∣ setMaskPoly A := by
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hdvd_XM : Polynomial.cyclotomic s ℤ ∣ X ^ M - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hsM, NeZero.ne M⟩)
  have hdiff : Polynomial.cyclotomic s ℤ ∣
      X ^ t.val * setMaskPoly A - setMaskPoly (t +ᵥ A) :=
    hdvd_XM.trans (X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd t A)
  have hnot_dvd_Xpow : ¬ Polynomial.cyclotomic s ℤ ∣ X ^ t.val := by
    have hrec : ∀ n : ℕ, ¬ Polynomial.cyclotomic s ℤ ∣ (X : Polynomial ℤ) ^ n := by
      intro n
      induction n with
      | zero =>
        rintro ⟨R, hR⟩
        have hdeg := congrArg natDegree hR
        rw [pow_zero, natDegree_one, natDegree_mul (cyclotomic_ne_zero s ℤ)
          (fun h0 ↦ by simp [h0] at hR), natDegree_cyclotomic] at hdeg
        have htot : 0 < s.totient := Nat.totient_pos.mpr hs_pos
        lia
      | succ m ihm =>
        rintro ⟨R, hR⟩
        have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) hR
        rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Nat.succ_ne_zero m)),
          mul_coeff_zero, cyclotomic_coeff_zero ℤ hs1, one_mul] at hc
        obtain ⟨R', rfl⟩ := X_dvd_iff.mpr hc.symm
        refine ihm ⟨R', mul_right_cancel₀ (X_ne_zero : (X : Polynomial ℤ) ≠ 0) ?_⟩
        calc X ^ m * X = X ^ (m + 1) := (pow_succ X m).symm
          _ = Polynomial.cyclotomic s ℤ * (X * R') := hR
          _ = Polynomial.cyclotomic s ℤ * R' * X := by ring
    exact hrec t.val
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have hmul : Polynomial.cyclotomic s ℤ ∣ X ^ t.val * setMaskPoly A := dvd_mul_of_dvd_right h _
    simpa using dvd_sub hmul hdiff⟩
  have hmul : Polynomial.cyclotomic s ℤ ∣ X ^ t.val * setMaskPoly A := by
    simpa using dvd_add hdiff h
  exact ((cyclotomic_dvd_mul_iff hs_pos _ _).mp hmul).resolve_left hnot_dvd_Xpow

@[simp, grind =]
theorem primePowCyclotomicDivisors_vadd [NeZero M] (t : ZMod M) (A : Finset (ZMod M)) :
    primePowCyclotomicDivisors (t +ᵥ A) = primePowCyclotomicDivisors A := by
  ext s
  simp only [mem_primePowCyclotomicDivisors_iff]
  exact and_congr_right fun hsM ↦ and_congr_right fun hsP ↦
    cyclotomic_dvd_setMaskPoly_vadd_iff t A hsM hsP.one_lt

@[simp, grind =]
theorem satisfiesT1_vadd_iff [NeZero M] (t : ZMod M) (A : Finset (ZMod M)) :
    SatisfiesT1 (t +ᵥ A) ↔ SatisfiesT1 A := by
  simp [satisfiesT1_iff, Finset.card_vadd_finset, primePowCyclotomicDivisors_vadd]

/-- If $S$ is a finite set of pairwise coprime natural numbers each dividing $n$, then
$\prod_{s \in S} s \mid n$. -/
theorem prod_dvd_of_pairwise_coprime {S : Finset ℕ} {n : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ s ∈ S, s ∣ n) :
    (∏ s ∈ S, s) ∣ n := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.prod_right fun s hs ↦
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hs) (fun h ↦ ha (h ▸ hs)))
      (hdvd a (Finset.mem_insert_self a S))
      (ih (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
        fun s hs ↦ hdvd s (Finset.mem_insert_of_mem hs))

@[simp, grind =]
theorem satisfiesT2_vadd_iff [NeZero M] (t : ZMod M) (A : Finset (ZMod M)) :
    SatisfiesT2 (t +ᵥ A) ↔ SatisfiesT2 A := by
  simp only [satisfiesT2_iff, primePowCyclotomicDivisors_vadd]
  refine forall_congr' fun S ↦ imp_congr_right fun hS ↦ imp_congr_right fun hcop ↦
    imp_congr_right fun hne ↦ ?_
  have hprod_dvd : (∏ s ∈ S, s) ∣ M :=
    prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hS hs)).1
  have hprod_gt : 1 < ∏ s ∈ S, s := by
    obtain ⟨s₀, hs₀⟩ := hne
    calc 1 < s₀ := (mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).2.1.one_lt
      _ = s₀ * 1 := (mul_one s₀).symm
      _ ≤ s₀ * ∏ s ∈ S.erase s₀, s := Nat.mul_le_mul_left s₀ (Nat.one_le_iff_ne_zero.mpr
          (Finset.prod_ne_zero_iff.mpr fun s hs ↦
            (mem_primePowCyclotomicDivisors_iff.mp (hS (Finset.mem_of_mem_erase hs))).2.1.ne_zero))
      _ = ∏ s ∈ S, s := Finset.mul_prod_erase S id hs₀
  exact cyclotomic_dvd_setMaskPoly_vadd_iff t A hprod_dvd hprod_gt

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), then no prime power $s$ that does not
divide $M$ can satisfy $\Phi_s(X) \mid A(X)$. -/
theorem IsTiling.dvd_of_isPrimePow_of_cyclotomic_dvd_left [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {s : ℕ} (hs : IsPrimePow s)
    (hdvd : Polynomial.cyclotomic s ℤ ∣ setMaskPoly A) : s ∣ M := by
  by_contra hnot_dvd
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  set n := M.factorization p
  have hle_k : n + 1 ≤ k := by
    by_contra hlt
    exact hnot_dvd ((pow_dvd_pow p (Nat.lt_succ_iff.mp (not_le.mp hlt))).trans
      (Nat.ordProj_dvd M p))
  let T : Finset ℕ := (Finset.Icc 1 n).image (p ^ ·)
  have h_not_in_T : p ^ k ∉ T := by
    simp only [T, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro j hj heq
    have hjk := Nat.pow_right_injective hp.one_lt heq
    lia
  have hprod_dvd : (∏ t ∈ insert (p ^ k) T, Polynomial.cyclotomic t ℤ) ∣
      setMaskPoly A * setMaskPoly B := by
    refine prod_cyclotomic_dvd_of_forall_dvd fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | htT
    · exact dvd_mul_of_dvd_left hdvd _
    · rcases Finset.mem_image.mp htT with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have htdvd : p ^ j ∣ M := (pow_dvd_pow p hjn).trans (Nat.ordProj_dvd M p)
      have ht1 : p ^ j ≠ 1 := (one_lt_pow₀ hp.one_lt (Nat.pos_of_ne_zero (by lia)).ne').ne'
      exact (isTiling_iff_card_and_cyclotomic_dvd.mp h).2 (p ^ j)
        (Nat.mem_divisors.mpr ⟨htdvd, NeZero.ne M⟩) ht1
  have heval_dvd : (∏ t ∈ insert (p ^ k) T, (Polynomial.cyclotomic t ℤ).eval 1) ∣
      (setMaskPoly A * setMaskPoly B).eval 1 := by
    obtain ⟨Q, hQ⟩ := hprod_dvd; rw [hQ, eval_mul, eval_prod]; exact dvd_mul_right _ _
  have heval_lhs : (∏ t ∈ insert (p ^ k) T, (Polynomial.cyclotomic t ℤ).eval 1) =
      (p : ℤ) ^ (n + 1) := by
    rw [Finset.prod_insert h_not_in_T,
      eval_one_cyclotomic_of_isPrimePow (hp.isPrimePow.pow hk.ne'), hp.pow_minFac hk.ne']
    have hT : (∏ t ∈ T, (Polynomial.cyclotomic t ℤ).eval 1) = (p : ℤ) ^ n := by
      rw [Finset.prod_image (fun j₁ _ j₂ _ heq ↦ Nat.pow_right_injective hp.one_lt heq)]
      trans (∏ _j ∈ Finset.Icc 1 n, (p : ℤ))
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; lia
        rw [eval_one_cyclotomic_of_isPrimePow (hp.isPrimePow.pow hj_ne), hp.pow_minFac hj_ne]
      · simp [Nat.card_Icc]
    rw [hT, pow_succ']
  rw [heval_lhs, eval_mul, eval_one_setMaskPoly, eval_one_setMaskPoly, ← Nat.cast_mul,
    h.card_mul_card, ← Nat.cast_pow, Int.ofNat_dvd] at heval_dvd
  have hbad : n + 1 ≤ n := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp heval_dvd
  lia

/-- If $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), then no prime power $s$ that does not
divide $M$ can satisfy $\Phi_s(X) \mid B(X)$. -/
theorem IsTiling.dvd_of_isPrimePow_of_cyclotomic_dvd_right [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {s : ℕ} (hs : IsPrimePow s)
    (hdvd : Polynomial.cyclotomic s ℤ ∣ setMaskPoly B) : s ∣ M :=
  h.symm.dvd_of_isPrimePow_of_cyclotomic_dvd_left hs hdvd

private lemma prod_eval_one_primePowDivisors [NeZero M] :
    (∏ s ∈ M.divisors.filter IsPrimePow, (Polynomial.cyclotomic s ℤ).eval 1) = (M : ℤ) := by
  have hgeom := congrArg (eval 1) (prod_cyclotomic_eq_geom_sum (NeZero.pos M) ℤ)
  simp only [eval_prod, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hgeom
  rw [← hgeom]
  refine Finset.prod_subset (fun s hs ↦ Finset.mem_erase.mpr
    ⟨(Finset.mem_filter.mp hs).2.ne_one, (Finset.mem_filter.mp hs).1⟩) fun s hs hnot ↦ ?_
  rcases Finset.mem_erase.mp hs with ⟨hs1, hsM⟩
  have hnotP : ¬ IsPrimePow s := fun hP ↦ hnot (Finset.mem_filter.mpr ⟨hsM, hP⟩)
  exact eval_one_cyclotomic_of_not_isPrimePow hs1 hnotP

private lemma prod_eval_one_primePowCyclotomicDivisors_dvd [NeZero M] (A : Finset (ZMod M)) :
    (∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1) ∣ (A.card : ℤ) := by
  obtain ⟨Q, hQ⟩ := prod_cyclotomic_dvd_of_forall_dvd (P := setMaskPoly A) fun s hs ↦
    (mem_primePowCyclotomicDivisors_iff.mp hs).2.2
  have heval := congrArg (eval 1) hQ
  rw [eval_one_setMaskPoly, eval_mul, eval_prod] at heval
  exact ⟨Q.eval 1, heval⟩

private lemma prod_eval_one_primePowCyclotomicDivisors_pos [NeZero M] (A : Finset (ZMod M)) :
    0 < ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1 :=
  Finset.prod_pos fun s hs ↦ by
    rw [eval_one_cyclotomic_of_isPrimePow (mem_primePowCyclotomicDivisors_iff.mp hs).2.1]
    exact Nat.cast_pos.mpr (Nat.minFac_pos s)

/-- In any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, every prime-power divisor of $M$
lies in $S_A \cup S_B$. -/
theorem IsTiling.union_primePowCyclotomicDivisors [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) :
    primePowCyclotomicDivisors A ∪ primePowCyclotomicDivisors B =
      M.divisors.filter IsPrimePow := by
  ext s
  simp only [Finset.mem_union, mem_primePowCyclotomicDivisors_iff, Finset.mem_filter,
    Nat.mem_divisors]
  refine ⟨?_, fun ⟨⟨hsM, _⟩, hsP⟩ ↦ ?_⟩
  · rintro (⟨hsM, hsP, _⟩ | ⟨hsM, hsP, _⟩) <;> exact ⟨⟨hsM, NeZero.ne M⟩, hsP⟩
  · exact (h.cyclotomic_dvd_or hsM hsP.ne_one).imp (fun hA ↦ ⟨hsM, hsP, hA⟩)
      (fun hB ↦ ⟨hsM, hsP, hB⟩)

/-- Exclusive prime-power partition: in any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$,
no prime-power cyclotomic polynomial divides both `setMaskPoly A` and `setMaskPoly B`. -/
theorem IsTiling.disjoint_primePowCyclotomicDivisors [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) :
    Disjoint (primePowCyclotomicDivisors A) (primePowCyclotomicDivisors B) := by
  set PA := ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1
  set PB := ∏ s ∈ primePowCyclotomicDivisors B, (Polynomial.cyclotomic s ℤ).eval 1
  set PI := ∏ s ∈ primePowCyclotomicDivisors A ∩ primePowCyclotomicDivisors B,
    (Polynomial.cyclotomic s ℤ).eval 1
  have hunion_inter : PA * PB = (M : ℤ) * PI := by
    have hmul := Finset.prod_union_inter (s₁ := primePowCyclotomicDivisors A)
      (s₂ := primePowCyclotomicDivisors B) (f := fun s ↦ (Polynomial.cyclotomic s ℤ).eval 1)
    rw [h.union_primePowCyclotomicDivisors, prod_eval_one_primePowDivisors] at hmul
    exact hmul.symm
  have hM_mul : (A.card : ℤ) * (B.card : ℤ) = (M : ℤ) := by exact_mod_cast h.card_mul_card
  have hPI_le_one : PI ≤ 1 := by
    have hdvd_M : (M : ℤ) * PI ∣ (M : ℤ) := by
      rw [← hunion_inter, ← hM_mul]
      exact mul_dvd_mul (prod_eval_one_primePowCyclotomicDivisors_dvd A)
        (prod_eval_one_primePowCyclotomicDivisors_dvd B)
    have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hle := Int.le_of_dvd hMpos hdvd_M
    nlinarith
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hs₀P : IsPrimePow s₀ :=
    (mem_primePowCyclotomicDivisors_iff.mp (Finset.mem_of_mem_inter_left hs₀)).2.1
  have hs₀_ge : (2 : ℤ) ≤ (Polynomial.cyclotomic s₀ ℤ).eval 1 := by
    rw [eval_one_cyclotomic_of_isPrimePow hs₀P]
    exact_mod_cast (Nat.minFac_prime hs₀P.ne_one).two_le
  have hrest_pos : (0 : ℤ) <
      ∏ s ∈ (primePowCyclotomicDivisors A ∩ primePowCyclotomicDivisors B).erase s₀,
        (Polynomial.cyclotomic s ℤ).eval 1 :=
    Finset.prod_pos fun s hs ↦ by
      rw [eval_one_cyclotomic_of_isPrimePow (mem_primePowCyclotomicDivisors_iff.mp
        (Finset.mem_of_mem_inter_left (Finset.mem_of_mem_erase hs))).2.1]
      exact_mod_cast Nat.minFac_pos s
  have hPI_ge : 2 ≤ PI := by
    have hsplit := (Finset.mul_prod_erase
      (primePowCyclotomicDivisors A ∩ primePowCyclotomicDivisors B)
      (fun s ↦ (Polynomial.cyclotomic s ℤ).eval 1) hs₀).symm
    change 2 ≤ ∏ s ∈ primePowCyclotomicDivisors A ∩ primePowCyclotomicDivisors B,
      (Polynomial.cyclotomic s ℤ).eval 1
    rw [hsplit]
    nlinarith
  lia

/-- Coven–Meyerowitz necessity of `(T1)` (left factor): every cyclic tile $A$ satisfies `(T1)`. -/
theorem IsTiling.satisfiesT1_left [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    SatisfiesT1 A := by
  rw [satisfiesT1_iff]
  set PA := ∏ s ∈ primePowCyclotomicDivisors A, (Polynomial.cyclotomic s ℤ).eval 1
  set PB := ∏ s ∈ primePowCyclotomicDivisors B, (Polynomial.cyclotomic s ℤ).eval 1
  have hprod_M : PA * PB = (M : ℤ) := by
    rw [← Finset.prod_union h.disjoint_primePowCyclotomicDivisors,
      h.union_primePowCyclotomicDivisors, prod_eval_one_primePowDivisors]
  have hPA_pos : 0 < PA := prod_eval_one_primePowCyclotomicDivisors_pos A
  have hPB_pos : 0 < PB := prod_eval_one_primePowCyclotomicDivisors_pos B
  have hA_pos : 0 < (A.card : ℤ) := Nat.cast_pos.mpr h.nonempty_left.card_pos
  have hB_pos : 0 < (B.card : ℤ) := Nat.cast_pos.mpr h.nonempty_right.card_pos
  have hPA_le := Int.le_of_dvd hA_pos (prod_eval_one_primePowCyclotomicDivisors_dvd A)
  have hPB_le := Int.le_of_dvd hB_pos (prod_eval_one_primePowCyclotomicDivisors_dvd B)
  have hM_mul : (A.card : ℤ) * (B.card : ℤ) = (M : ℤ) := by exact_mod_cast h.card_mul_card
  nlinarith

/-- Coven–Meyerowitz necessity of `(T1)` (right factor): every cyclic tiling complement $B$
satisfies `(T1)`. -/
theorem IsTiling.satisfiesT1_right [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    SatisfiesT1 B :=
  h.symm.satisfiesT1_left

end CovenMeyerowitz

section ConjectureAndWitnesses

/-- The **Coven–Meyerowitz `(T2)` Conjecture**: for every positive period $M$ (`[NeZero M]`) and
every cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, the tile $A$ satisfies the
Coven–Meyerowitz prime-power combination condition `SatisfiesT2 A`. -/
def CovenMeyerowitzConjecture : Prop :=
  ∀ (M : ℕ) [NeZero M] (A B : Finset (ZMod M)), IsTiling A B → SatisfiesT2 A

theorem covenMeyerowitzConjecture_def :
    CovenMeyerowitzConjecture =
      ∀ (M : ℕ) [NeZero M] (A B : Finset (ZMod M)), IsTiling A B → SatisfiesT2 A :=
  rfl

@[simp, grind =]
theorem covenMeyerowitzConjecture_iff :
    CovenMeyerowitzConjecture ↔
      ∀ (M : ℕ) [NeZero M] (A B : Finset (ZMod M)), IsTiling A B → SatisfiesT2 A :=
  Iff.rfl

/-- Under `CovenMeyerowitzConjecture`, the right factor $B$ of any cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ also satisfies `(T2)`. -/
theorem satisfiesT2_right_of_covenMeyerowitzConjecture (hCM : CovenMeyerowitzConjecture)
    {M : ℕ} [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B) :
    SatisfiesT2 B :=
  hCM M B A h.symm

/-- Unconditional prime-power base case of Coven–Meyerowitz: if $|A|$ has at most one prime factor
(covering both $|A| = 1$ and prime-power cardinalities $|A| = p^\beta$), then every cyclic tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies `SatisfiesT2 A`. -/
theorem satisfiesT2_of_card_primeFactors_le_one {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (hcard : A.card.primeFactors.card ≤ 1) (h : IsTiling A B) :
    SatisfiesT2 A := by
  rw [satisfiesT2_iff]
  intro S hS hcop hne
  have hT1 := satisfiesT1_iff_nat.mp h.satisfiesT1_left
  have hminFac_mem : ∀ s ∈ S, s.minFac ∈ A.card.primeFactors := fun s hs ↦ by
    have hsP := (mem_primePowCyclotomicDivisors_iff.mp (hS hs)).2.1
    refine Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hsP.ne_one, ?_, h.nonempty_left.card_pos.ne'⟩
    rw [hT1]
    exact Finset.dvd_prod_of_mem _ (hS hs)
  have hsub : (S : Set ℕ).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    by_contra hne_s
    have hp_eq : s₁.minFac = s₂.minFac :=
      Finset.card_le_one_iff.mp hcard (hminFac_mem s₁ hs₁) (hminFac_mem s₂ hs₂)
    have hdvd_gcd : s₁.minFac ∣ Nat.gcd s₁ s₂ :=
      Nat.dvd_gcd (Nat.minFac_dvd s₁) (hp_eq ▸ Nat.minFac_dvd s₂)
    rw [hcop hs₁ hs₂ hne_s] at hdvd_gcd
    exact (Nat.minFac_prime
      (mem_primePowCyclotomicDivisors_iff.mp (hS hs₁)).2.1.ne_one).not_dvd_one hdvd_gcd
  obtain ⟨s₀, hs₀⟩ := hne
  have hS_eq : S = {s₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ hsub hs hs₀⟩
  rw [hS_eq, Finset.prod_singleton]
  exact (mem_primePowCyclotomicDivisors_iff.mp (hS hs₀)).2.2

/-- Corollary for prime-power tile size: if `IsPrimePow A.card` and `IsTiling A B`, then
`SatisfiesT2 A`. -/
theorem IsTiling.satisfiesT2_of_isPrimePow_card {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hp : IsPrimePow A.card) :
    SatisfiesT2 A := by
  obtain ⟨p, k, hp_prime, hk, hpow⟩ := (isPrimePow_nat_iff A.card).mp hp
  refine satisfiesT2_of_card_primeFactors_le_one ?_ h
  have hsub : A.card.primeFactors ⊆ {p} := fun q hq ↦
    Finset.mem_singleton.mpr ((hp_prime.dvd_iff_eq (Nat.prime_of_mem_primeFactors hq).ne_one).mp
      (Nat.Prime.dvd_of_dvd_pow (Nat.prime_of_mem_primeFactors hq)
        (hpow ▸ Nat.dvd_of_mem_primeFactors hq))).symm
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Explicit `[Nontrivial]` positive witness on `ZMod 6`: $A = \{0, 3\}$ and $B = \{0, 1, 2\}$
tile `ZMod 6` and satisfy `(T1)` and `(T2)`. -/
theorem isTiling_pair_zmod_six :
    ∃ A B : Finset (ZMod 6), A.card = 2 ∧ B.card = 3 ∧
      IsTiling A B ∧ SatisfiesT1 A ∧ SatisfiesT2 A := by
  let A : Finset (ZMod 6) := {0, 3}
  let B : Finset (ZMod 6) := {0, 1, 2}
  have hcardA : A.card = 2 := by decide
  have hcardB : B.card = 3 := by decide
  have htiling : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide
  exact ⟨A, B, hcardA, hcardB, htiling, htiling.satisfiesT1_left,
    htiling.satisfiesT2_of_isPrimePow_card (by rw [hcardA]; exact Nat.prime_two.isPrimePow)⟩

private lemma not_isPrimePow_six : ¬ IsPrimePow 6 := by
  rintro ⟨p, k, hp, hk, hpk⟩
  rw [← Nat.prime_iff] at hp
  have hp_dvd : p ∣ 6 := by rw [← hpk]; exact dvd_pow_self p hk.ne'
  have hp_mem : p ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hp_dvd, by decide⟩
  have hall : ∀ q ∈ (6 : ℕ).divisors, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6 := by decide
  rcases hall p hp_mem with rfl | rfl | rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · have hk2 : k ≤ 2 := by
      by_contra h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia : 3 ≤ k); lia
    interval_cases k <;> lia
  · have hk1 : k ≤ 1 := by
      by_contra h; have := Nat.pow_le_pow_right (by decide : 0 < 3) (by lia : 2 ≤ k); lia
    interval_cases k; lia
  · exact absurd hp (by decide)

private lemma not_isPrimePow_twelve : ¬ IsPrimePow 12 := by
  rintro ⟨p, k, hp, hk, hpk⟩
  rw [← Nat.prime_iff] at hp
  have hp_dvd : p ∣ 12 := by rw [← hpk]; exact dvd_pow_self p hk.ne'
  have hp_mem : p ∈ (12 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hp_dvd, by decide⟩
  have hall : ∀ q ∈ (12 : ℕ).divisors,
      q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 12 := by decide
  rcases hall p hp_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · have hk3 : k ≤ 3 := by
      by_contra h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia : 4 ≤ k); lia
    interval_cases k <;> lia
  · have hk2 : k ≤ 2 := by
      by_contra h; have := Nat.pow_le_pow_right (by decide : 0 < 3) (by lia : 3 ≤ k); lia
    interval_cases k <;> lia
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

/-- Explicit `[Nontrivial]` negative witness on `ZMod 6`: the `2`-element subset $\{0, 2\}
\subseteq \mathbb{Z}/6\mathbb{Z}$ fails `(T1)` and cannot tile `ZMod 6` with any complement. -/
theorem exists_not_satisfiesT1_and_not_isTiling_zmod_six :
    ∃ A : Finset (ZMod 6), A.card = 2 ∧ ¬ SatisfiesT1 A ∧ ∀ B, ¬ IsTiling A B := by
  let A : Finset (ZMod 6) := {0, 2}
  have hcard : A.card = 2 := by decide
  have hpolyA : setMaskPoly A = 1 + X ^ 2 := by
    have hdisj : Disjoint ({0} : Finset (ZMod 6)) {2} := by decide
    have hunion : A = {0} ∪ {2} := by decide
    rw [hunion, setMaskPoly_disjoint_union hdisj, setMaskPoly_singleton, setMaskPoly_singleton]
    have hv0 : (0 : ZMod 6).val = 0 := by decide
    have hv2 : (2 : ZMod 6).val = 2 := by decide
    rw [hv0, hv2, pow_zero]
  have hnot2 : ¬ Polynomial.cyclotomic 2 ℤ ∣ setMaskPoly A := by
    rintro ⟨Q, hQ⟩
    have heval := congrArg (eval (-1)) hQ
    rw [hpolyA, cyclotomic_two] at heval
    norm_num at heval
  have hnot3 : ¬ Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly A := by
    rintro ⟨Q, hQ⟩
    have heval := congrArg (eval 1) hQ
    rw [eval_one_setMaskPoly, hcard, eval_mul, cyclotomic_three] at heval
    norm_num at heval
    lia
  have hempty : primePowCyclotomicDivisors A = ∅ := by
    ext s
    simp only [mem_primePowCyclotomicDivisors_iff, Finset.notMem_empty, iff_false, not_and]
    intro hs6 hsP hdvd
    have hmem : s ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hs6, by decide⟩
    have hall : ∀ t ∈ (6 : ℕ).divisors, t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 := by decide
    rcases hall s hmem with rfl | rfl | rfl | rfl
    · exact hsP.ne_one rfl
    · exact hnot2 hdvd
    · exact hnot3 hdvd
    · exact not_isPrimePow_six hsP
  have hnotT1 : ¬ SatisfiesT1 A := by rw [satisfiesT1_iff, hempty, hcard]; simp
  exact ⟨A, hcard, hnotT1, fun B htil ↦ hnotT1 htil.satisfiesT1_left⟩

/-- Explicit `[Nontrivial]` non-tautology witness on `ZMod 12`: the `6`-element subset
$\{0, 1, 2, 3, 7, 8\} \subseteq \mathbb{Z}/12\mathbb{Z}$ satisfies `(T1)` with $S_C = \{2, 3\}$
yet fails `(T2)` (hence cannot tile `ZMod 12`). -/
theorem exists_satisfiesT1_and_not_satisfiesT2_zmod_twelve :
    ∃ C : Finset (ZMod 12), C.card = 6 ∧ SatisfiesT1 C ∧ ¬ SatisfiesT2 C := by
  let C : Finset (ZMod 12) := {0, 1, 2, 3, 7, 8}
  have hcard : C.card = 6 := by decide
  have hpolyC : setMaskPoly C = 1 + X + X ^ 2 + X ^ 3 + X ^ 7 + X ^ 8 := by
    rw [setMaskPoly_def]
    change (∑ a ∈ insert 0 (insert 1 (insert 2 (insert 3 (insert 7 ({8} : Finset (ZMod 12)))))),
      (X : Polynomial ℤ) ^ a.val) = _
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hv : (0 : ZMod 12).val = 0 ∧ (1 : ZMod 12).val = 1 ∧ (2 : ZMod 12).val = 2 ∧
        (3 : ZMod 12).val = 3 ∧ (7 : ZMod 12).val = 7 ∧ (8 : ZMod 12).val = 8 := by decide
    rcases hv with ⟨h0v, h1v, h2v, h3v, h7v, h8v⟩
    rw [h0v, h1v, h2v, h3v, h7v, h8v]
    ring
  have hmod6 : setMaskPoly C =
      Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ + (X ^ 6 - 1) * (X + X ^ 2) := by
    rw [hpolyC, cyclotomic_two, cyclotomic_three]; ring
  have hcyc6_X6 : Polynomial.cyclotomic 6 ℤ ∣ X ^ 6 - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℤ]
    exact Finset.dvd_prod_of_mem _ (by decide)
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ setMaskPoly C := by
    refine ⟨1 + X ^ 2 + X ^ 7, ?_⟩
    rw [hpolyC, cyclotomic_two]; ring
  have hdvd3 : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly C := by
    refine ⟨1 + X ^ 3 - X ^ 4 + X ^ 6, ?_⟩
    rw [hpolyC, cyclotomic_three]; ring
  have hnot4 : ¬ Polynomial.cyclotomic 4 ℤ ∣ setMaskPoly C := by
    have hrem4 : setMaskPoly C =
        (X ^ 2 + 1) * (X ^ 6 + X ^ 5 - X ^ 4 - X ^ 3 + X ^ 2 + 2 * X) + (1 - X) := by
      rw [hpolyC]; ring
    rintro hdvd4
    have h4eq : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
      have h4 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h4
      rw [h4]; ring
    rw [h4eq] at hdvd4
    have hdvd_lin : (X ^ 2 + 1 : Polynomial ℤ) ∣ 1 - X := by
      have hmul : (X ^ 2 + 1 : Polynomial ℤ) ∣
          (X ^ 2 + 1) * (X ^ 6 + X ^ 5 - X ^ 4 - X ^ 3 + X ^ 2 + 2 * X) := dvd_mul_right _ _
      have hsub := dvd_sub hdvd4 hmul
      rwa [hrem4, add_sub_cancel_left] at hsub
    have hne : (1 - X : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) h0
      norm_num at hc
    have hle := natDegree_le_of_dvd hdvd_lin hne
    have hd1 : (X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by compute_degree!
    have hd2 : (1 - X : Polynomial ℤ).natDegree = 1 := by compute_degree!
    lia
  have hSC : primePowCyclotomicDivisors C = {2, 3} := by
    ext s
    simp only [mem_primePowCyclotomicDivisors_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hs12, hsP, hdvd⟩ ↦ ?_, ?_⟩
    · have hmem : s ∈ (12 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hs12, by decide⟩
      have hall : ∀ t ∈ (12 : ℕ).divisors,
          t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 12 := by decide
      rcases hall s hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hsP.ne_one
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hdvd hnot4
      · exact absurd hsP not_isPrimePow_six
      · exact absurd hsP not_isPrimePow_twelve
    · rintro (rfl | rfl)
      · exact ⟨⟨6, rfl⟩, Nat.prime_two.isPrimePow, hdvd2⟩
      · exact ⟨⟨4, rfl⟩, Nat.prime_three.isPrimePow, hdvd3⟩
  have hT1 : SatisfiesT1 C := by
    rw [satisfiesT1_iff, hSC, Finset.prod_pair (by decide), cyclotomic_two, cyclotomic_three, hcard]
    norm_num
  have hnotT2 : ¬ SatisfiesT2 C := by
    rw [satisfiesT2_iff]
    intro hT2
    have hcop : (({2, 3} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · decide
      · decide
      · exact absurd rfl hab
    have hdvd6 : Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly C := by
      have h6 := hT2 {2, 3} (by rw [hSC]) hcop ⟨2, by simp⟩
      rwa [Finset.prod_pair (by decide)] at h6
    have hdvd_rem : Polynomial.cyclotomic 6 ℤ ∣
        Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ := by
      have hmul : Polynomial.cyclotomic 6 ℤ ∣ (X ^ 6 - 1) * (X + X ^ 2) :=
        dvd_mul_of_dvd_left hcyc6_X6 _
      have hsub := dvd_sub hdvd6 hmul
      rwa [hmod6, add_sub_cancel_right] at hsub
    have hprod6 : ∏ s ∈ (6 : ℕ).divisors, Polynomial.cyclotomic s ℤ = X ^ 6 - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℤ
    have h6_formula : Polynomial.cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
      have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
      rw [hdiv6] at hprod6
      change (∏ s ∈ insert 1 (insert 2 (insert 3 ({6} : Finset ℕ))),
        Polynomial.cyclotomic s ℤ) = X ^ 6 - 1 at hprod6
      repeat rw [Finset.prod_insert (by decide)] at hprod6
      rw [Finset.prod_singleton, cyclotomic_one, cyclotomic_two, cyclotomic_three] at hprod6
      have hfactor : (X ^ 6 - 1 : Polynomial ℤ) =
          (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * (X ^ 2 - X + 1))) := by ring
      rw [hfactor] at hprod6
      have hne1 : (X - 1 : Polynomial ℤ) ≠ 0 := X_sub_C_ne_zero 1
      have hne2 : (X + 1 : Polynomial ℤ) ≠ 0 := by
        simpa [sub_neg_eq_add] using X_sub_C_ne_zero (-1 : ℤ)
      have hne3 : (X ^ 2 + X + 1 : Polynomial ℤ) ≠ 0 := by
        rw [← cyclotomic_three]; exact cyclotomic_ne_zero 3 ℤ
      exact mul_left_cancel₀ hne3 (mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 hprod6))
    rw [cyclotomic_dvd_mul_iff (by decide)] at hdvd_rem
    rcases hdvd_rem with hd2 | hd3
    · have hle := natDegree_le_of_dvd hd2 (cyclotomic_ne_zero 2 ℤ)
      rw [natDegree_cyclotomic, natDegree_cyclotomic] at hle
      have ht2 : Nat.totient 2 = 1 := by decide
      have ht6 : Nat.totient 6 = 2 := by decide
      lia
    · obtain ⟨Q, hQ⟩ := hd3
      have heval := congrArg (eval (-1)) hQ
      rw [cyclotomic_three, h6_formula] at heval
      norm_num at heval
      lia
  exact ⟨C, hcard, hT1, hnotT2⟩

end ConjectureAndWitnesses

end ZMod
