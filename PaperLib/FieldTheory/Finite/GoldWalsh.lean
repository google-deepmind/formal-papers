module

public import PaperLib.FieldTheory.Finite.QuadraticWalsh
public import Mathlib.Data.Nat.PadicValNat

import PaperLib.FieldTheory.Finite.PermutationPolynomial
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Walsh Transforms of Binary Gold Binomial Trace Forms

This module develops elementary algebraic vanishing criteria and multiplier reductions for the
complex Walsh transform of binary Gold binomial trace forms
$$f_u(x) = \mathrm{Tr}_{K / \mathbb{F}_2}\!\left(u \left(x^{2^a + 1} + x^{2^b + 1}\right)\right)$$
over finite fields $K$ of cardinality $2^k$ ($k > 0$), following A.~Coşgun (*Explicit evaluation of
Walsh transforms of a class of Gold type functions*, Finite Fields Appl. 50 (2018), 66–83):

1. **Trace form and $\mathbb{F}_{2^{d_1}}$-periodicity (`FiniteField.goldBinomTraceForm`,
   `FiniteField.goldBinomTraceForm_add_of_pow_eq`)**:
   when $a \le b$, $d_1 = \gcd(b - a, k)$, and $u^{2^{d_1}} = u$, shifting $x$ by any
   $z \in \mathbb{F}_{2^{d_1}}$ preserves $f_u(x)$, forcing $\mathcal{W}_{f_u}(\alpha) = 0$
   whenever $\mathrm{Tr}_{d_1}^k(\alpha) \neq 0$ (or $\mathrm{Tr}_{d_1}^k(\alpha / u^r) \neq 0$
   for $u \neq 0$).
2. **General $S_{d_1} \cap S_{d_2}$ criterion**:
   for $u = 1$, $a \le b$, $d_1 = \gcd(b - a, k)$, and $d_2 = \gcd(b + a, k)$, the kernel of the
   associated linearized map contains both $\mathbb{F}_{2^{d_1}}$ and $\mathbb{F}_{2^{d_2}}$, on
   both of which $f_1$ vanishes identically, so $\mathcal{W}_{f_1}(\alpha) = 0$ whenever
   $\mathrm{Tr}_{d_1}^k(\alpha) \neq 0$ or $\mathrm{Tr}_{d_2}^k(\alpha) \neq 0$
   (`FiniteField.walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero`).
3. **Even-degree Walsh vanishing (`FiniteField.walshTransform_goldBinom_case1_two`,
   `FiniteField.walshTransform_goldBinom_case2`)**:
   when $v_2(b - a) < v_2(k)$ and $v_2(b + a) < v_2(k)$ ($k = 2 m$), explicit adjoint trace maps
   $L_d^*(w) = (\mathrm{Tr}_d^m(w))^{2^{m + d}}$ construct elements $x = L_{d_2}^*(L_{d_1}^*(y))$
   in the linearized kernel on which $f_1(x)$ vanishes outside the equal-valuation boundary
   $v_2(b - a) + 1 = v_2(b + a) + 1 = v_2(k)$ and coincides with $\mathrm{Tr}_1^k(x)$ on that
   boundary, yielding $\mathcal{W}_{f_1}(\alpha) = 0$ whenever
   $\mathrm{Tr}_{d_1}^m(\mathrm{Tr}_{d_2}^m(\alpha)) \neq 0$ (respectively,
   $\mathrm{Tr}_{d_1}^m(\mathrm{Tr}_{d_2}^m(\alpha + 1)) \neq 0$).
4. **Multiplier reduction (`FiniteField.exists_pow_two_pow_add_one_eq_and_walshTransform_eq`)**:
   whenever $u \in \mathbb{F}_{2^{d_1}}^\times$ and it is not the case that $a \neq 0$ with
   $v_2(a) = v_2(b) < v_2(k)$, order-of-$2$ coprimality shows $\gcd(2^a + 1, 2^{d_1} - 1) = 1$,
   so $u = \beta^{2^a + 1}$ for some $\beta \in \mathbb{F}_{2^{d_1}}^\times$ and
   $\mathcal{W}_{f_u}(\alpha) = \mathcal{W}_{f_1}(\alpha / \beta)$.

## Main declarations

* `FiniteField.goldBinomTraceForm`, `FiniteField.goldBinomTraceForm_def`,
  `FiniteField.goldBinomTraceForm_apply`, `FiniteField.goldBinomTraceForm_add_of_pow_eq`
* `FiniteField.walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero`,
  `FiniteField.walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_div_ne_zero`,
  `FiniteField.walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero`
* `FiniteField.walshTransform_goldBinom_case1_two`, `FiniteField.walshTransform_goldBinom_case2`
* `FiniteField.exists_pow_two_pow_add_one_eq_and_walshTransform_eq`
* `FiniteField.walshTransform_goldBinom_zero_one_galoisField_two_two`,
  `FiniteField.walshTransform_goldBinom_one_three_one_galoisField_two_four`,
  `FiniteField.exists_walshTransform_goldBinom_case1_two_galoisField_two_four`,
  `FiniteField.exists_pow_two_pow_add_one_eq_galoisField_two_four`

## References

* Kirpa Garg, Sartaj Ul Hasan, Pantelimon Stanica, *The differential properties of certain
  permutation polynomials over finite fields*, arXiv:2310.20205 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators
open Finset

namespace FiniteField

/-! ### 1. Binary Gold Binomial Trace Form and Periodicity -/

section GoldBinomForm

/-- The binary Gold binomial trace form
$f_u(x) = \mathrm{Tr}_{K / \mathbb{F}_2}\!\left(u \left(x^{2^a + 1} + x^{2^b + 1}\right)\right)$
over a field $K$ equipped with an algebra structure over $\mathrm{ZMod}\,2$. -/
noncomputable def goldBinomTraceForm {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (a b : ℕ) (u x : K) : ZMod 2 :=
  Algebra.trace (ZMod 2) K (u * (x ^ (2 ^ a + 1) + x ^ (2 ^ b + 1)))

/-- Definitional equation for `FiniteField.goldBinomTraceForm`. -/
theorem goldBinomTraceForm_def {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (a b : ℕ) (u x : K) :
    goldBinomTraceForm a b u x =
      Algebra.trace (ZMod 2) K (u * (x ^ (2 ^ a + 1) + x ^ (2 ^ b + 1))) := by
  rfl

/-- Evaluation rule for `FiniteField.goldBinomTraceForm`. -/
@[simp, grind =]
theorem goldBinomTraceForm_apply {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (a b : ℕ) (u x : K) :
    goldBinomTraceForm a b u x =
      Algebra.trace (ZMod 2) K (u * (x ^ (2 ^ a + 1) + x ^ (2 ^ b + 1))) := by
  rfl

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] :
    CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma finrank_eq_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k : ℕ} (hcard : Nat.card K = 2 ^ k) :
    Module.finrank (ZMod 2) K = k := by
  have hpow : 2 ^ Module.finrank (ZMod 2) K = 2 ^ k := by
    calc 2 ^ Module.finrank (ZMod 2) K
        = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K := by rw [Nat.card_zmod]
      _ = Nat.card K := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm
      _ = 2 ^ k := hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow

private lemma pow_two_pow_card {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (y : K) :
    y ^ (2 ^ k) = y := by
  let _ := Fintype.ofFinite K
  rw [← hcard, Nat.card_eq_fintype_card]
  exact pow_card y

private lemma pow_two_pow_mul_eq_self {R : Type*} [Monoid R] {x : R} {d : ℕ}
    (hx : x ^ (2 ^ d) = x) (t : ℕ) :
    x ^ (2 ^ (d * t)) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

private lemma pow_two_pow_eq_of_dvd_sub {R : Type*} [Monoid R] {a b d : ℕ} (hab : a ≤ b)
    (hd : d ∣ b - a) {x : R} (hx : x ^ (2 ^ d) = x) :
    x ^ (2 ^ b) = x ^ (2 ^ a) := by
  rcases hd with ⟨t, ht⟩
  rw [show b = a + d * t by omega, pow_add, mul_comm (2 ^ a) (2 ^ (d * t)), pow_mul,
    pow_two_pow_mul_eq_self hx t]

private lemma trace_zmod_two_pow_two_pow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (x : K) (r : ℕ) :
    Algebra.trace (ZMod 2) K (x ^ (2 ^ r)) = Algebra.trace (ZMod 2) K x := by
  let _ : CharP K 2 := charP_two_of_algebra K
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  set k := Module.finrank (ZMod 2) K
  rw [← relTrace_one_eq_algebraMap_trace 2 rfl, ← relTrace_one_eq_algebraMap_trace 2 rfl,
    ← relTrace_pow_char_pow 2 1 k r x, relTrace_one_eq_algebraMap_trace 2 rfl, ← map_pow]
  congr 1
  have hz : ∀ t : ZMod 2, t ^ (2 ^ r) = t := fun t ↦ by
    fin_cases t
    · exact zero_pow (pow_ne_zero r two_ne_zero)
    · exact one_pow _
  exact hz _

/-- Translation invariance of `goldBinomTraceForm a b u`: when $a \le b$, $d \mid (b - a)$, and
$u^{2^d} = u$, adding any $z$ with $z^{2^d} = z$ leaves `goldBinomTraceForm a b u` unchanged. -/
theorem goldBinomTraceForm_add_of_pow_eq {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {a b d : ℕ} (hab : a ≤ b) (hd : d ∣ b - a) {u z : K} (hu : u ^ (2 ^ d) = u)
    (hz : z ^ (2 ^ d) = z) (y : K) :
    goldBinomTraceForm a b u (y + z) = goldBinomTraceForm a b u y := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases hd with ⟨t, ht⟩
  have hzb : z ^ (2 ^ b) = z ^ (2 ^ a) := pow_two_pow_eq_of_dvd_sub hab ⟨t, ht⟩ hz
  have hexp : ∀ r : ℕ, (y + z) ^ (2 ^ r + 1) =
      y ^ (2 ^ r + 1) + y ^ (2 ^ r) * z + z ^ (2 ^ r) * y + z ^ (2 ^ r + 1) := fun r ↦ by
    rw [pow_add, pow_one, add_pow_expChar_pow y z 2 r, pow_add, pow_one, pow_add, pow_one]
    ring
  have hsum : u * ((y + z) ^ (2 ^ a + 1) + (y + z) ^ (2 ^ b + 1)) =
      u * (y ^ (2 ^ a + 1) + y ^ (2 ^ b + 1)) + (u * z * y ^ (2 ^ a) + u * z * y ^ (2 ^ b)) +
        u * (z ^ (2 ^ a) * y + z ^ (2 ^ b) * y) + u * (z ^ (2 ^ a + 1) + z ^ (2 ^ b + 1)) := by
    rw [hexp a, hexp b]
    ring
  have hpow_tr : u * z * y ^ (2 ^ b) = (u * z * y ^ (2 ^ a)) ^ (2 ^ (d * t)) := by
    rw [mul_pow, mul_pow, pow_two_pow_mul_eq_self hu t, pow_two_pow_mul_eq_self hz t,
      ← pow_mul, ← pow_add, show a + d * t = b by omega]
  rw [goldBinomTraceForm_def, goldBinomTraceForm_def, hsum,
    show z ^ (2 ^ a) * y + z ^ (2 ^ b) * y = 0 by rw [hzb, CharTwo.add_self_eq_zero],
    show z ^ (2 ^ a + 1) + z ^ (2 ^ b + 1) = 0 by
      rw [pow_add, pow_one, pow_add, pow_one, hzb, CharTwo.add_self_eq_zero],
    mul_zero, add_zero, add_zero, map_add, map_add, hpow_tr, trace_zmod_two_pow_two_pow,
    CharTwo.add_self_eq_zero, add_zero]

end GoldBinomForm

/-! ### 2. Periodicity and General $S_{d_1} \cap S_{d_2}$ Vanishing Criteria -/

section GeneralVanishing

private lemma coe_relTrace_intermediate {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (d p m n : ℕ) (x : IntermediateField.frobeniusPow (ZMod 2) K d) :
    ((relTrace p m n x : IntermediateField.frobeniusPow (ZMod 2) K d) : K) =
      relTrace p m n (x : K) := by
  simp [relTrace_def]

private lemma exists_pow_two_pow_eq_and_trace_mul_eq_one {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k d : ℕ} (hcard : Nat.card K = 2 ^ k) (hd : 0 < d) (hdk : d ∣ k)
    {α : K} (hα : relTrace 2 d k α ≠ 0) :
    ∃ z : K, z ^ (2 ^ d) = z ∧ Algebra.trace (ZMod 2) K (α * z) = 1 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hfin : Module.finrank (ZMod 2) K = k := finrank_eq_of_natCard_eq_two_pow hcard
  let E := IntermediateField.frobeniusPow (ZMod 2) K d
  have hE_fin : Module.finrank (ZMod 2) E = d :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ hdk)
  let w : E := ⟨relTrace 2 d k α, relTrace_mem_frobeniusPow hd hdk hcard α⟩
  have hw0 : w ≠ 0 := fun h ↦ hα (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) (1 : ZMod 2)
  let zE : E := y * w⁻¹
  have hz_pow : (zE : K) ^ (2 ^ d) = (zE : K) :=
    (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d)).mp zE.property
  refine ⟨(zE : K), hz_pow, ?_⟩
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  calc algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (α * (zE : K)))
      = relTrace 2 1 k (α * (zE : K)) :=
        (relTrace_one_eq_algebraMap_trace 2 hfin (α * (zE : K))).symm
    _ = relTrace 2 1 d ((zE : K) * relTrace 2 d k α) := by
        rw [mul_comm α (zE : K), ← relTrace_relTrace 2 one_pos hd (one_dvd d) hdk,
          relTrace_mul_of_pow_eq 2 d k hz_pow]
    _ = ((relTrace 2 1 d (zE * w) : E) : K) := by
        rw [coe_relTrace_intermediate, IntermediateField.coe_mul]
        rfl
    _ = ((algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E y) : E) : K) := by
        rw [relTrace_one_eq_algebraMap_trace 2 hE_fin, inv_mul_cancel_right₀ hw0 y]
    _ = algebraMap (ZMod 2) K (1 : ZMod 2) := by rw [hy]; rfl

/-- General $\mathbb{F}_{2^{d_1}}$-periodicity vanishing criterion: when $K$ has cardinality
$2^k$ ($k > 0$), $a \le b$, $d_1 = \gcd(b - a, k)$, and $u^{2^{d_1}} = u$, if
$\mathrm{Tr}_{d_1}^k(\alpha) \neq 0$, then $\mathcal{W}_{f_u}(\alpha) = 0$. -/
theorem walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b)
    {u α : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u)
    (hα : relTrace 2 (Nat.gcd (b - a) k) k α ≠ 0) :
    walshTransform (goldBinomTraceForm a b u) α = 0 := by
  let _ := Fintype.ofFinite K
  obtain ⟨z, hz_pow, hz_tr⟩ := exists_pow_two_pow_eq_and_trace_mul_eq_one hcard
    (Nat.gcd_pos_of_pos_right (b - a) hk) (Nat.gcd_dvd_right (b - a) k) hα
  have hsub1 : ∀ c d : ZMod 2, c - (d + 1) = c - d + 1 := by decide
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
    rw [stdAddChar_zmod_two_eq_ite]; simp
  have hneg : walshTransform (goldBinomTraceForm a b u) α =
      -walshTransform (goldBinomTraceForm a b u) α := by
    calc walshTransform (goldBinomTraceForm a b u) α
        = ∑ x : K, ZMod.stdAddChar
            (goldBinomTraceForm a b u x - Algebra.trace (ZMod 2) K (α * x)) :=
          walshTransform_def _ _
      _ = ∑ x : K, ZMod.stdAddChar
            (goldBinomTraceForm a b u (x + z) - Algebra.trace (ZMod 2) K (α * (x + z))) :=
          (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl).symm
      _ = ∑ x : K, ZMod.stdAddChar
            (goldBinomTraceForm a b u x - Algebra.trace (ZMod 2) K (α * x)) *
            ZMod.stdAddChar (1 : ZMod 2) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [goldBinomTraceForm_add_of_pow_eq hab (Nat.gcd_dvd_left (b - a) k) hu hz_pow x,
            mul_add, map_add, hz_tr, hsub1, AddChar.map_add_eq_mul]
      _ = -walshTransform (goldBinomTraceForm a b u) α := by
          simp only [h1, mul_neg, mul_one, Finset.sum_neg_distrib, walshTransform_def]
  have h2 : (2 : ℂ) * walshTransform (goldBinomTraceForm a b u) α = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Scaled-input periodicity vanishing criterion: under the hypotheses of
`walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero` with $u \neq 0$, if
$\mathrm{Tr}_{d_1}^k(\alpha / u^r) \neq 0$ for any $r \in \mathbb{N}$, then
$\mathcal{W}_{f_u}(\alpha) = 0$. -/
theorem walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_div_ne_zero
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b)
    {u α : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u) (hu0 : u ≠ 0) (r : ℕ)
    (hα : relTrace 2 (Nat.gcd (b - a) k) k (α / u ^ r) ≠ 0) :
    walshTransform (goldBinomTraceForm a b u) α = 0 := by
  set d₁ := Nat.gcd (b - a) k
  have hur : (u ^ r) ^ (2 ^ d₁) = u ^ r := by
    rw [← pow_mul, mul_comm r (2 ^ d₁), pow_mul, hu]
  have hne : relTrace 2 d₁ k α ≠ 0 := by
    rw [← mul_div_cancel₀ α (pow_ne_zero r hu0), relTrace_mul_of_pow_eq 2 d₁ k hur (α / u ^ r)]
    exact mul_ne_zero (pow_ne_zero r hu0) hα
  exact walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero hcard hk hab hu hne

private def goldBinomLin {K : Type*} [CommSemiring K] (k a b : ℕ) (z : K) : K :=
  let M := (a + b + 1) * k
  z ^ (2 ^ a) + z ^ (2 ^ (M - a)) + z ^ (2 ^ b) + z ^ (2 ^ (M - b))

private lemma goldBinomLin_add {K : Type*} [CommSemiring K] [CharP K 2] (k a b : ℕ) (z₁ z₂ : K) :
    goldBinomLin k a b (z₁ + z₂) = goldBinomLin k a b z₁ + goldBinomLin k a b z₂ := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  simp only [goldBinomLin, add_pow_expChar_pow]
  ring

private lemma goldBinomLin_zero {K : Type*} [CommSemiring K] (k a b : ℕ) :
    goldBinomLin k a b (0 : K) = 0 := by
  simp [goldBinomLin, zero_pow (pow_ne_zero _ two_ne_zero)]

private lemma pow_two_pow_mul_card_eq_self {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (m : ℕ) (y : K) :
    y ^ (2 ^ (m * k)) = y := by
  rw [mul_comm m k]
  exact pow_two_pow_mul_eq_self (pow_two_pow_card hcard y) m

private lemma trace_polar_goldBinom {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (y z : K) :
    goldBinomTraceForm a b 1 (y + z) + goldBinomTraceForm a b 1 y +
        goldBinomTraceForm a b 1 z =
      Algebra.trace (ZMod 2) K (y * goldBinomLin k a b z) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  set M := (a + b + 1) * k
  have hkM : a + b + 1 ≤ M := Nat.le_mul_of_pos_right _ hk
  have hyM : y ^ (2 ^ M) = y := pow_two_pow_mul_card_eq_self hcard (a + b + 1) y
  have hshift : ∀ r : ℕ, r ≤ M →
      Algebra.trace (ZMod 2) K (z * y ^ (2 ^ r)) =
        Algebra.trace (ZMod 2) K (y * z ^ (2 ^ (M - r))) := fun r hrM ↦ by
    rw [← trace_zmod_two_pow_two_pow (z * y ^ (2 ^ r)) (M - r), mul_pow, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le hrM, hyM, mul_comm]
  have hbilin : ∀ r : ℕ, (y + z) ^ (2 ^ r + 1) + y ^ (2 ^ r + 1) + z ^ (2 ^ r + 1) =
      y * z ^ (2 ^ r) + z * y ^ (2 ^ r) := fun r ↦ by
    rw [pow_add, pow_one, add_pow_expChar_pow y z 2 r, pow_add, pow_one, pow_add, pow_one]
    have h2y : y ^ (2 ^ r) * y + y ^ (2 ^ r) * y = 0 := CharTwo.add_self_eq_zero _
    have h2z : z ^ (2 ^ r) * z + z ^ (2 ^ r) * z = 0 := CharTwo.add_self_eq_zero _
    linear_combination h2y + h2z
  simp only [goldBinomTraceForm_def, one_mul, ← map_add]
  have hsum : (y + z) ^ (2 ^ a + 1) + (y + z) ^ (2 ^ b + 1) +
      (y ^ (2 ^ a + 1) + y ^ (2 ^ b + 1)) + (z ^ (2 ^ a + 1) + z ^ (2 ^ b + 1)) =
      (y * z ^ (2 ^ a) + z * y ^ (2 ^ a)) + (y * z ^ (2 ^ b) + z * y ^ (2 ^ b)) := by
    rw [← hbilin a, ← hbilin b]; ring
  rw [hsum, map_add, map_add, map_add, hshift a (by omega), hshift b (by omega), goldBinomLin]
  simp only [mul_add, map_add]
  ring

private lemma goldBinomLin_pow_two_pow_b_eq {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b) (z : K) :
    (goldBinomLin k a b z) ^ (2 ^ b) =
      z ^ (2 ^ (b + a)) + z ^ (2 ^ (b - a)) + z ^ (2 ^ (b + b)) + z := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  set M := (a + b + 1) * k
  have hkM : a + b + 1 ≤ M := Nat.le_mul_of_pos_right _ hk
  have hzM : z ^ (2 ^ M) = z := pow_two_pow_mul_card_eq_self hcard (a + b + 1) z
  simp only [goldBinomLin, add_pow_expChar_pow, ← pow_mul, ← pow_add]
  rw [show M - a + b = M + (b - a) by omega, show M - b + b = M by omega,
    pow_add 2 M (b - a), pow_mul, hzM, add_comm a b]

private lemma goldBinomLin_eq_zero_of_pow_add {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b) {z : K}
    (hz : z ^ (2 ^ (b + a)) = z) :
    goldBinomLin k a b z = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hpow : (goldBinomLin k a b z) ^ (2 ^ b) = 0 := by
    rw [goldBinomLin_pow_two_pow_b_eq hcard hk hab z]
    have hfac : z ^ (2 ^ (b + a)) + z ^ (2 ^ (b - a)) + z ^ (2 ^ (b + b)) + z =
        (z ^ (2 ^ (b + a)) + z) ^ (2 ^ (b - a)) + (z ^ (2 ^ (b + a)) + z) := by
      rw [add_pow_expChar_pow, ← pow_mul, ← pow_add, show (b + a) + (b - a) = b + b by omega]
      ring
    rw [hfac, hz, CharTwo.add_self_eq_zero, zero_pow (pow_ne_zero _ two_ne_zero), add_zero]
  exact (pow_eq_zero_iff (pow_ne_zero b two_ne_zero)).mp hpow

private lemma stdAddChar_trace_two_eq {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (u : K) :
    ZMod.stdAddChar (Algebra.trace (ZMod 2) K u) = AddChar.FiniteField.stdAddChar K u := by
  let instOuter : Algebra (ZMod 2) K := inferInstance
  have hring : ringChar K = 2 := CharP.eq K (ringChar.charP K) (charP_two_of_algebra K)
  let _ : CharP K (ringChar K) := ringChar.charP K
  let _ : Fact (ringChar K).Prime := ⟨hring ▸ Nat.prime_two⟩
  let _ : NeZero (ringChar K) := ⟨(Fact.out : (ringChar K).Prime).ne_zero⟩
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  rw [AddChar.FiniteField.stdAddChar_apply]
  have hcast : ∀ (q : ℕ) [NeZero q] (instA : Algebra (ZMod q) K), q = 2 →
      ZMod.stdAddChar (@Algebra.trace (ZMod q) K _ _ instA u) =
        ZMod.stdAddChar (@Algebra.trace (ZMod 2) K _ _ instOuter u) := by
    intro q _ instA hq2
    subst hq2
    rw [Subsingleton.elim instA instOuter]
  exact (hcast (ringChar K) _ hring).symm

private lemma walshTransform_goldBinom_eq_zero_of_exists_ker {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (α : K)
    (hker : ∃ z₀ : K, goldBinomLin k a b z₀ = 0 ∧
      goldBinomTraceForm a b 1 z₀ + Algebra.trace (ZMod 2) K (α * z₀) ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 := by
  classical
  let _ := Fintype.ofFinite K
  let _ : CharP K 2 := charP_two_of_algebra K
  let W : AddSubgroup K :=
    { carrier := {z : K | goldBinomLin k a b z = 0}
      zero_mem' := goldBinomLin_zero k a b
      add_mem' := fun {x y} hx hy ↦ by
        change goldBinomLin k a b (x + y) = 0; rw [goldBinomLin_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx ↦ by change goldBinomLin k a b (-x) = 0; rwa [CharTwo.neg_eq] }
  let g : W →+ ZMod 2 :=
    { toFun := fun z ↦ goldBinomTraceForm a b 1 z.val + Algebra.trace (ZMod 2) K (α * z.val)
      map_zero' := by simp [zero_pow (Nat.succ_ne_zero _)]
      map_add' := fun z₁ z₂ ↦ by
        have hpol := trace_polar_goldBinom (a := a) (b := b) hcard hk z₁.val z₂.val
        have hLz₂ : goldBinomLin k a b z₂.val = 0 := z₂.property
        rw [hLz₂, mul_zero, map_zero, add_assoc] at hpol
        rw [AddSubgroup.coe_add, CharTwo.add_eq_zero.mp hpol, mul_add, map_add]
        ring }
  have hsq : walshTransform (goldBinomTraceForm a b 1) α ^ 2 =
      (Fintype.card K : ℂ) * ∑ z : W, ZMod.stdAddChar (g z) := by
    rw [sq, walshTransform_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y : K,
        (∑ x : K, ZMod.stdAddChar
          ((goldBinomTraceForm a b 1 x - Algebra.trace (ZMod 2) K (α * x)) +
            (goldBinomTraceForm a b 1 y - Algebra.trace (ZMod 2) K (α * y)))) =
        ∑ z : K, (ZMod.stdAddChar
          (goldBinomTraceForm a b 1 z + Algebra.trace (ZMod 2) K (α * z)) *
          ZMod.stdAddChar (Algebra.trace (ZMod 2) K (y * goldBinomLin k a b z))) := by
      intro y
      refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ ?_).symm
      have hpol := trace_polar_goldBinom (a := a) (b := b) hcard hk y z
      have hα_yz : Algebra.trace (ZMod 2) K (α * (y + z)) =
          Algebra.trace (ZMod 2) K (α * y) + Algebra.trace (ZMod 2) K (α * z) := by
        rw [mul_add, map_add]
      have hz_eq : (goldBinomTraceForm a b 1 (y + z) - Algebra.trace (ZMod 2) K (α * (y + z))) +
          (goldBinomTraceForm a b 1 y - Algebra.trace (ZMod 2) K (α * y)) =
          (goldBinomTraceForm a b 1 z + Algebra.trace (ZMod 2) K (α * z)) +
            Algebra.trace (ZMod 2) K (y * goldBinomLin k a b z) := by
        have h1 : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ZMod 2,
            a₁ + a₂ + a₃ = a₄ → b₁ = b₂ + b₃ →
              (a₁ - b₁) + (a₂ - b₂) = (a₃ + b₃) + a₄ := by decide
        exact h1 _ _ _ _ _ _ _ hpol hα_yz
      change _ = ZMod.stdAddChar
        ((goldBinomTraceForm a b 1 (y + z) - Algebra.trace (ZMod 2) K (α * (y + z))) +
          (goldBinomTraceForm a b 1 y - Algebra.trace (ZMod 2) K (α * y)))
      rw [hz_eq]
      exact (AddChar.map_add_eq_mul _ _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hy_sum : ∀ z : K,
        (∑ y : K, ZMod.stdAddChar (Algebra.trace (ZMod 2) K (y * goldBinomLin k a b z))) =
          if z ∈ W then (Fintype.card K : ℂ) else 0 := by
      intro z
      simp_rw [stdAddChar_trace_two_eq]
      by_cases hz : z ∈ W
      · have hLz : goldBinomLin k a b z = 0 := hz; simp [hz, hLz]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
        have hsum := AddChar.sum_eq_zero_of_ne_one (AddChar.FiniteField.isPrimitive_stdAddChar K hz)
        simpa only [AddChar.mulShift_apply, mul_comm (goldBinomLin k a b z)] using hsum
    simp_rw [hy_sum, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
    congr 1
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ W))
      (fun x ↦ Finset.mem_filter_univ x)
      (fun z ↦ ZMod.stdAddChar (goldBinomTraceForm a b 1 z + Algebra.trace (ZMod 2) K (α * z)))
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hker
  let ψ : AddChar W ℂ := ZMod.stdAddChar.compAddMonoidHom g
  have hψ_ne : ψ ≠ 1 := by
    rw [AddChar.ne_one_iff]
    refine ⟨⟨z₀, hz₀_mem⟩, ?_⟩
    change ZMod.stdAddChar (g ⟨z₀, hz₀_mem⟩) ≠ 1
    exact fun h1 ↦ hz₀_ne (((ZMod.isPrimitive_stdAddChar 2).zmod_char_eq_one_iff 2 _).mp h1)
  have hsum : ∑ z : W, ZMod.stdAddChar (g z) = 0 := AddChar.sum_eq_zero_of_ne_one hψ_ne
  rw [hsum, mul_zero] at hsq
  exact sq_eq_zero_iff.mp hsq

/-- General $S_{d_1} \cap S_{d_2}$ vanishing criterion for $u = 1$: when $|K| = 2^k$ ($k > 0$),
$a \le b$, $d_1 = \gcd(b - a, k)$, and $d_2 = \gcd(b + a, k)$, if
$\mathrm{Tr}_{d_1}^k(\alpha) \neq 0$ or $\mathrm{Tr}_{d_2}^k(\alpha) \neq 0$, then
$\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a ≤ b) {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) k α ≠ 0 ∨
      relTrace 2 (Nat.gcd (b + a) k) k α ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  rcases hα with hα₁ | hα₂
  · exact walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero
      hcard hk hab (one_pow _) hα₁
  · obtain ⟨z, hz_pow, hz_tr⟩ := exists_pow_two_pow_eq_and_trace_mul_eq_one hcard
      (Nat.gcd_pos_of_pos_right (b + a) hk) (Nat.gcd_dvd_right (b + a) k) hα₂
    have hz_ba : z ^ (2 ^ (b + a)) = z := by
      rcases Nat.gcd_dvd_left (b + a) k with ⟨t, ht⟩
      rw [ht]
      exact pow_two_pow_mul_eq_self hz_pow t
    have hfz : goldBinomTraceForm a b 1 z = 0 := by
      have hpow_eq : (z ^ (2 ^ a + 1)) ^ (2 ^ b) = z ^ (2 ^ b + 1) := by
        rw [← pow_mul, add_mul, one_mul, ← pow_add, add_comm a b, pow_add z, hz_ba,
          mul_comm z (z ^ (2 ^ b)), ← pow_succ]
      rw [goldBinomTraceForm_def, one_mul, map_add,
        ← trace_zmod_two_pow_two_pow (z ^ (2 ^ a + 1)) b, hpow_eq, CharTwo.add_self_eq_zero]
    refine walshTransform_goldBinom_eq_zero_of_exists_ker hcard hk α
      ⟨z, goldBinomLin_eq_zero_of_pow_add hcard hk hab hz_ba, ?_⟩
    rw [hfz, zero_add, hz_tr]
    exact one_ne_zero

end GeneralVanishing

/-! ### 3. Adjoint Trace Operators and Even-Degree Vanishing (Cases 1(2) and 2) -/

section AdjointCases

private lemma pow_padicValNat_two_dvd (x : ℕ) : 2 ^ padicValNat 2 x ∣ x := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 x

private lemma not_pow_succ_padicValNat_two_dvd {x : ℕ} (hx : x ≠ 0) :
    ¬ 2 ^ (padicValNat 2 x + 1) ∣ x := by
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (Nat.Prime.ne_one Nat.prime_two) hx,
    ← Nat.padicValNat_def]
  omega

private lemma le_padicValNat_two_iff {n x : ℕ} (hx : x ≠ 0) :
    n ≤ padicValNat 2 x ↔ 2 ^ n ∣ x := by
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (Nat.Prime.ne_one Nat.prime_two) hx]

private lemma padicValNat_two_eq_zero_of_odd {x : ℕ} (h : ¬ 2 ∣ x) : padicValNat 2 x = 0 := by
  by_contra h0
  exact h (dvd_trans (pow_dvd_pow 2 (Nat.one_le_iff_ne_zero.mpr h0))
    (by simpa using pow_padicValNat_two_dvd x))

private lemma natCast_eq_one_of_not_two_dvd {K : Type*} [Ring K] [CharP K 2] {n : ℕ}
    (hn : ¬ 2 ∣ n) :
    (n : K) = 1 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun hev ↦
    hn (even_iff_two_dvd.mp hev))
  have h2K : ((2 : ℕ) : K) = 0 := by norm_cast; exact CharTwo.two_eq_zero
  conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
  rw [Nat.cast_add, Nat.cast_mul, h2K, zero_mul, zero_add, Nat.cast_one]

private lemma dvd_of_dvd_two_mul_of_not_pow_dvd {d m e : ℕ} (hdm : d ∣ 2 * m)
    (he : 2 ^ e ∣ 2 * m) (hd_not : ¬ 2 ^ e ∣ d) :
    d ∣ m := by
  rcases hdm with ⟨q, hq⟩
  by_cases h2q : 2 ∣ q
  · rcases h2q with ⟨q', rfl⟩
    exact ⟨q', Nat.mul_left_cancel two_pos (by linarith)⟩
  · exfalso
    have hcop : Nat.Coprime (2 ^ e) q :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2q).pow_left e
    rw [hq] at he
    exact hd_not (hcop.dvd_of_dvd_mul_right he)

private lemma even_of_padicValNat_lt {k x : ℕ} (hlt : padicValNat 2 x < padicValNat 2 k) :
    2 ∣ k := by
  have h1 : 1 ≤ padicValNat 2 k := by omega
  exact dvd_trans (pow_dvd_pow 2 h1) (by simpa using pow_padicValNat_two_dvd k)

private lemma dvd_half_of_gcd_lt {k x : ℕ} (hx : x ≠ 0)
    (hlt : padicValNat 2 x < padicValNat 2 k) :
    Nat.gcd x k ∣ k / 2 := by
  set e := padicValNat 2 k
  have h2k : 2 ∣ k := even_of_padicValNat_lt hlt
  have he_k : 2 ^ e ∣ 2 * (k / 2) := by
    rw [Nat.mul_div_cancel' h2k]
    exact pow_padicValNat_two_dvd k
  have hnot_x : ¬ 2 ^ e ∣ x := by rw [← le_padicValNat_two_iff hx]; omega
  have hd2m : Nat.gcd x k ∣ 2 * (k / 2) := by
    rw [Nat.mul_div_cancel' h2k]
    exact Nat.gcd_dvd_right x k
  exact dvd_of_dvd_two_mul_of_not_pow_dvd hd2m he_k fun hd ↦
    hnot_x (dvd_trans hd (Nat.gcd_dvd_left x k))

private lemma div_odd_of_padicValNat_succ_eq {k x : ℕ} (hk : 0 < k) (hx : x ≠ 0)
    (heq : padicValNat 2 x + 1 = padicValNat 2 k) :
    ¬ 2 ∣ (k / 2) / Nat.gcd x k := by
  set d := Nat.gcd x k
  set v := padicValNat 2 x
  have hvd : 2 ^ v ∣ d := Nat.dvd_gcd (pow_padicValNat_two_dvd x)
    (dvd_trans (pow_dvd_pow 2 (by omega)) (pow_padicValNat_two_dvd k))
  have h2k : 2 ∣ k := even_of_padicValNat_lt (by omega : padicValNat 2 x < padicValNat 2 k)
  have hdvd_m : d ∣ k / 2 := dvd_half_of_gcd_lt hx (by omega)
  intro ⟨t, ht⟩
  have hm_eq : k / 2 = d * (2 * t) := by rw [← ht, Nat.mul_div_cancel' hdvd_m]
  have hk_mul : 2 * (k / 2) = k := Nat.mul_div_cancel' h2k
  have hk_eq : k = 2 * d * (2 * t) := by linarith
  have hpow_k : 2 ^ (v + 2) ∣ k := by
    rcases hvd with ⟨s, hs⟩
    exact ⟨s * t, by rw [hk_eq, hs]; ring⟩
  have hle : v + 2 ≤ padicValNat 2 k := (le_padicValNat_two_iff hk.ne').mpr hpow_k
  omega

private lemma two_dvd_div_of_padicValNat_succ_lt {k x : ℕ} (hk : 0 < k) (hx : x ≠ 0)
    (hlt : padicValNat 2 x + 1 < padicValNat 2 k) :
    2 ∣ (k / 2) / Nat.gcd x k := by
  set d := Nat.gcd x k
  set v := padicValNat 2 x
  have h2k : 2 ∣ k := even_of_padicValNat_lt (by omega : padicValNat 2 x < padicValNat 2 k)
  have hdvd_m : d ∣ k / 2 := dvd_half_of_gcd_lt hx (by omega)
  have hpow_m : 2 ^ (v + 1) ∣ k / 2 := by
    have hpow_k : 2 ^ (v + 2) ∣ k :=
      dvd_trans (pow_dvd_pow 2 (by omega : v + 2 ≤ padicValNat 2 k)) (pow_padicValNat_two_dvd k)
    rcases hpow_k with ⟨t, ht⟩
    refine ⟨t, Nat.mul_left_cancel two_pos ?_⟩
    rw [Nat.mul_div_cancel' h2k, ht]; ring
  have hnot_d : ¬ 2 ^ (v + 1) ∣ d := fun hd ↦
    not_pow_succ_padicValNat_two_dvd hx (dvd_trans hd (Nat.gcd_dvd_left x k))
  rcases hdvd_m with ⟨q, hq⟩
  rw [hq, Nat.mul_div_cancel_left q (Nat.gcd_pos_of_pos_right x hk)]
  by_contra h2q
  have hcop : Nat.Coprime (2 ^ (v + 1)) q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2q).pow_left (v + 1)
  rw [hq] at hpow_m
  exact hnot_d (hcop.dvd_of_dvd_mul_right hpow_m)

private lemma div_odd_of_gcd_lt {x k : ℕ} (hx : x ≠ 0)
    (hlt : padicValNat 2 x < padicValNat 2 k) :
    ¬ 2 ∣ x / Nat.gcd x k := by
  set d := Nat.gcd x k
  set v := padicValNat 2 x
  have hvd : 2 ^ v ∣ d := Nat.dvd_gcd (pow_padicValNat_two_dvd x)
    (dvd_trans (pow_dvd_pow 2 hlt.le) (pow_padicValNat_two_dvd k))
  intro ⟨t, ht⟩
  have hx_eq : x = d * (2 * t) := by rw [← ht, Nat.mul_div_cancel' (Nat.gcd_dvd_left x k)]
  rcases hvd with ⟨s, hs⟩
  have hx_div : 2 ^ (v + 1) ∣ x := ⟨s * t, by rw [hx_eq, hs]; ring⟩
  exact not_pow_succ_padicValNat_two_dvd hx hx_div

private def relTraceAdjoint {R : Type*} [Semiring R] (d m : ℕ) (w : R) : R :=
  (relTrace 2 d m w) ^ (2 ^ (m + d))

private lemma relTrace_pow_two_pow_add_self {K : Type*} [CommRing K] [CharP K 2]
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (w : K) :
    (relTrace 2 d m w) ^ (2 ^ d) + relTrace 2 d m w = w ^ (2 ^ m) + w := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases hdm with ⟨q, rfl⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
  have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
  rw [relTrace_pow_char_pow 2 d (d * q) d w, relTrace_def, relTrace_def,
    Nat.mul_div_cancel_left q hd, hq1, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : (w ^ (2 ^ d)) ^ (2 ^ (d * (q - 1))) = w ^ (2 ^ (d * q)) := by
    rw [← pow_mul, ← pow_add, show d + d * (q - 1) = d * ((q - 1) + 1) by ring, ← hq1]
  have hrest : ∑ i ∈ Finset.range (q - 1), (w ^ (2 ^ d)) ^ (2 ^ (d * i)) =
      ∑ i ∈ Finset.range (q - 1), w ^ (2 ^ (d * (i + 1))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← pow_mul, ← pow_add, show d + d * i = d * (i + 1) by ring]
  rw [hlast, hrest, mul_zero, pow_zero, pow_one, ← hq1]
  set S := ∑ i ∈ Finset.range (q - 1), w ^ (2 ^ (d * (i + 1)))
  have hS : S + S = 0 := CharTwo.add_self_eq_zero S
  linear_combination hS

private lemma relTraceAdjoint_pow_two_pow_add_self {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m d : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hd : 0 < d)
    (hm : 0 < m) (hdm : d ∣ m) (w : K) :
    (relTraceAdjoint d m w) ^ (2 ^ d) + relTraceAdjoint d m w =
      (w ^ (2 ^ m) + w) ^ (2 ^ d) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hpow : (relTraceAdjoint d m w) ^ (2 ^ d) + relTraceAdjoint d m w =
      (w ^ (2 ^ m) + w) ^ (2 ^ (m + d)) := by
    rw [relTraceAdjoint, ← pow_mul, mul_comm (2 ^ (m + d)) (2 ^ d), pow_mul,
      ← add_pow_expChar_pow, relTrace_pow_two_pow_add_self hd hm hdm w]
  have hw2m : (w ^ (2 ^ m) + w) ^ (2 ^ m) = w ^ (2 ^ m) + w := by
    rw [add_pow_expChar_pow, ← pow_mul, ← pow_add, ← two_mul, pow_two_pow_card hcard w, add_comm]
  rw [hpow, pow_add 2 m d, pow_mul, hw2m]

private lemma relTraceAdjoint_pow_half_add_self {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m d : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hd : 0 < d)
    (hm : 0 < m) (hdm : d ∣ m) (y : K) :
    (relTraceAdjoint d m y) ^ (2 ^ m) + relTraceAdjoint d m y =
      relTrace 2 d (2 * m) y := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have htr_eq : (relTrace 2 d m y) ^ (2 ^ m) + relTrace 2 d m y = relTrace 2 d (2 * m) y := by
    rw [relTrace_pow_char_pow 2 d m m y, ← relTrace_add 2 d m, add_comm (y ^ (2 ^ m)) y,
      ← relTrace_two_mul 2 hm y, relTrace_relTrace 2 hd hm hdm (dvd_mul_left m 2)]
  have hfix : (relTrace 2 d (2 * m) y) ^ (2 ^ d) = relTrace 2 d (2 * m) y :=
    (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d)).mp
      (relTrace_mem_frobeniusPow hd (dvd_trans hdm (dvd_mul_left m 2)) hcard y)
  have hfix_m : (relTrace 2 d (2 * m) y) ^ (2 ^ m) = relTrace 2 d (2 * m) y := by
    rcases hdm with ⟨q, rfl⟩
    exact pow_two_pow_mul_eq_self hfix q
  rw [relTraceAdjoint, ← pow_mul, mul_comm (2 ^ (m + d)) (2 ^ m), pow_mul,
    ← add_pow_expChar_pow, htr_eq, pow_add, pow_mul, hfix_m, hfix]

private lemma relTraceAdjoint_comm {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m d₁ d₂ : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₁m : d₁ ∣ m) (hd₂m : d₂ ∣ m) (y : K) :
    relTraceAdjoint d₂ m (relTraceAdjoint d₁ m y) =
      relTraceAdjoint d₁ m (relTraceAdjoint d₂ m y) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hexp : ∀ r s : ℕ, relTraceAdjoint r m (relTraceAdjoint s m y) =
      (relTrace 2 r m (relTrace 2 s m y)) ^ (2 ^ (r + s)) := fun r s ↦ by
    rw [relTraceAdjoint, relTraceAdjoint, ← relTrace_pow_char_pow 2 r m (m + s), ← pow_mul,
      ← pow_add, show (m + s) + (m + r) = 2 * m + (r + s) by ring, pow_add, pow_mul,
      pow_two_pow_card hcard]
  rw [hexp d₂ d₁, hexp d₁ d₂, add_comm d₂ d₁]
  congr 1
  rcases hd₁m with ⟨q₁, hq₁⟩
  rcases hd₂m with ⟨q₂, hq₂⟩
  rw [relTrace_def, relTrace_def, relTrace_def, relTrace_def,
    show m / d₁ = q₁ by rw [hq₁, Nat.mul_div_cancel_left q₁ hd₁],
    show m / d₂ = q₂ by rw [hq₂, Nat.mul_div_cancel_left q₂ hd₂]]
  simp_rw [sum_pow_char_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm (d₁ * i) (d₂ * j)]

private lemma trace_mul_relTraceAdjoint {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m d : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hd : 0 < d) (hdm : d ∣ m) (α w : K) :
    Algebra.trace (ZMod 2) K (α * relTraceAdjoint d m w) =
      Algebra.trace (ZMod 2) K (w * relTrace 2 d m α) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases hdm with ⟨q, hq⟩
  have hdiv : m / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
  rw [relTraceAdjoint, relTrace_def, hdiv, sum_pow_char_pow, Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range q,
      Algebra.trace (ZMod 2) K (α * (w ^ (2 ^ (d * i))) ^ (2 ^ (m + d))) =
        Algebra.trace (ZMod 2) K (w * α ^ (2 ^ (d * (q - 1 - i)))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : (m + d + d * i) + d * (q - 1 - i) = 2 * m := by
      have hsum : (i + 1) + (q - 1 - i) = q := by omega
      calc m + d + d * i + d * (q - 1 - i)
          = m + d * ((i + 1) + (q - 1 - i)) := by ring
        _ = m + d * q := by rw [hsum]
        _ = 2 * m := by rw [← hq]; ring
    rw [← pow_mul, ← pow_add, add_comm (d * i) (m + d),
      ← trace_zmod_two_pow_two_pow _ (d * (q - 1 - i)), mul_pow, ← pow_mul, ← pow_add, hexp,
      pow_two_pow_card hcard w, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum, relTrace_def, hdiv,
    ← Finset.sum_range_reflect (fun j ↦ α ^ (2 ^ (d * j))) q]

private lemma pow_two_pow_mul_add_self {R : Type*} [CommRing R] [CharP R 2]
    (x : R) (d r : ℕ) :
    x ^ (2 ^ (d * r)) + x =
      ∑ j ∈ Finset.range r, (x ^ (2 ^ d) + x) ^ (2 ^ (d * j)) := by
  let _ : ExpChar R 2 := ExpChar.prime Nat.prime_two
  induction r with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, add_pow_expChar_pow]
    have hstep : (x ^ (2 ^ d)) ^ (2 ^ (d * r)) = x ^ (2 ^ (d * (r + 1))) := by
      rw [← pow_mul, ← pow_add, show d + d * r = d * (r + 1) by ring]
    rw [hstep, show x ^ (2 ^ (d * r)) + x + (x ^ (2 ^ (d * (r + 1))) + x ^ (2 ^ (d * r))) =
        (x ^ (2 ^ (d * r)) + x ^ (2 ^ (d * r))) + (x ^ (2 ^ (d * (r + 1))) + x) by ring,
      CharTwo.add_self_eq_zero, zero_add]

private lemma goldBinomLin_relTraceAdjoint {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m a b : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hm : 0 < m) (hab : a ≤ b)
    (hd₁m : Nat.gcd (b - a) (2 * m) ∣ m) (hd₂m : Nat.gcd (b + a) (2 * m) ∣ m) (y : K) :
    let d₁ := Nat.gcd (b - a) (2 * m)
    let d₂ := Nat.gcd (b + a) (2 * m)
    goldBinomLin (2 * m) a b (relTraceAdjoint d₂ m (relTraceAdjoint d₁ m y)) = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  set d₁ := Nat.gcd (b - a) (2 * m)
  set d₂ := Nat.gcd (b + a) (2 * m)
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd₂_pos : 0 < d₂ := Nat.gcd_pos_of_pos_right _ (by omega)
  set w := relTraceAdjoint d₁ m y
  set x := relTraceAdjoint d₂ m w
  have hw_in : (w ^ (2 ^ m) + w) ^ (2 ^ d₁) = w ^ (2 ^ m) + w := by
    rw [relTraceAdjoint_pow_half_add_self hcard hd₁_pos hm hd₁m y]
    exact (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₁)).mp
      (relTrace_mem_frobeniusPow hd₁_pos (Nat.gcd_dvd_right _ _) hcard y)
  have hx_in : (x ^ (2 ^ d₂) + x) ^ (2 ^ d₁) = x ^ (2 ^ d₂) + x := by
    rw [relTraceAdjoint_pow_two_pow_add_self hcard hd₂_pos hm hd₂m w, ← pow_mul,
      mul_comm (2 ^ d₂) (2 ^ d₁), pow_mul, hw_in]
  have hx_add_in : (x ^ (2 ^ (b + a)) + x) ^ (2 ^ d₁) = x ^ (2 ^ (b + a)) + x := by
    rcases Nat.gcd_dvd_left (b + a) (2 * m) with ⟨r, hr⟩
    rw [hr, pow_two_pow_mul_add_self x d₂ r, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← pow_mul, mul_comm (2 ^ (d₂ * j)) (2 ^ d₁), pow_mul, hx_in]
  have hx_ba : (x ^ (2 ^ (b + a)) + x) ^ (2 ^ (b - a)) = x ^ (2 ^ (b + a)) + x := by
    rcases Nat.gcd_dvd_left (b - a) (2 * m) with ⟨s, hs⟩
    rw [hs]; exact pow_two_pow_mul_eq_self hx_add_in s
  have hpow : (goldBinomLin (2 * m) a b x) ^ (2 ^ b) = 0 := by
    rw [goldBinomLin_pow_two_pow_b_eq hcard (by omega : 0 < 2 * m) hab x]
    have hfac : x ^ (2 ^ (b + a)) + x ^ (2 ^ (b - a)) + x ^ (2 ^ (b + b)) + x =
        (x ^ (2 ^ (b + a)) + x) ^ (2 ^ (b - a)) + (x ^ (2 ^ (b + a)) + x) := by
      rw [add_pow_expChar_pow, ← pow_mul, ← pow_add, show (b + a) + (b - a) = b + b by omega]
      ring
    rw [hfac, hx_ba, CharTwo.add_self_eq_zero]
  exact (pow_eq_zero_iff (pow_ne_zero b two_ne_zero)).mp hpow

private lemma relTrace_one_pow_two_pow_eq_self_of_pow_eq {K : Type*} [Field K] [CharP K 2]
    {d : ℕ} (hd : 0 < d) {w : K} (hw : w ^ (2 ^ d) = w) (r : ℕ) :
    relTrace 2 1 d (w ^ (2 ^ r)) = relTrace 2 1 d w := by
  rw [← relTrace_pow_char_pow 2 1 d r w]
  have hs : (relTrace 2 1 d w) ^ 2 = relTrace 2 1 d w := by
    have h2 : (relTrace 2 1 d w) ^ 2 + relTrace 2 1 d w = w ^ (2 ^ d) + w := by
      simpa only [pow_one] using relTrace_pow_two_pow_add_self one_pos hd (one_dvd d) w
    rw [hw, CharTwo.add_self_eq_zero] at h2
    exact CharTwo.add_eq_zero.mp h2
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, hs]

private lemma relTrace_gcd_eq_of_odd_div {K : Type*} [Field K] [CharP K 2]
    {d₁ d₂ m : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₁m : d₁ ∣ m) (hd₂m : d₂ ∣ m)
    (hodd : ¬ 2 ∣ m / d₂) {T : K} (hT : T ^ (2 ^ d₂) = T) :
    relTrace 2 d₁ m T = relTrace 2 (Nat.gcd d₁ d₂) d₂ T := by
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
  set q₁ := d₁ / g
  set q₂ := d₂ / g
  have hq₁_eq : d₁ = g * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hq₂_eq : d₂ = g * q₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have hq₂_pos : 0 < q₂ := Nat.div_pos (Nat.le_of_dvd hd₂ (Nat.gcd_dvd_right d₁ d₂)) hg_pos
  have hcop : Nat.Coprime q₁ q₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlcm_eq : Nat.lcm d₁ d₂ = g * q₁ * q₂ := by
    have hrhs : g * (g * q₁ * q₂) = d₁ * d₂ := by
      conv_rhs => rw [hq₁_eq, hq₂_eq]
      ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos ((Nat.gcd_mul_lcm d₁ d₂).trans hrhs.symm)
  rcases Nat.lcm_dvd hd₁m hd₂m with ⟨t, ht⟩
  have hm_d₁ : m / d₁ = q₂ * t := by
    rw [show m = d₁ * (q₂ * t) by rw [ht, hlcm_eq, hq₁_eq]; ring, Nat.mul_div_cancel_left _ hd₁]
  have hm_d₂ : m / d₂ = q₁ * t := by
    rw [show m = d₂ * (q₁ * t) by rw [ht, hlcm_eq, hq₂_eq]; ring, Nat.mul_div_cancel_left _ hd₂]
  have ht_mod : (t : K) = 1 :=
    natCast_eq_one_of_not_two_dvd fun h2t ↦ hodd (hm_d₂ ▸ dvd_mul_of_dvd_right h2t q₁)
  have hT_mod : ∀ n : ℕ, T ^ (2 ^ (g * n)) = T ^ (2 ^ (g * (n % q₂))) := fun n ↦ by
    conv_lhs =>
      rw [← Nat.div_add_mod n q₂, mul_add, pow_add, pow_mul, ← mul_assoc, ← hq₂_eq,
        pow_two_pow_mul_eq_self hT (n / q₂)]
  have hinner : ∑ b ∈ Finset.range q₂, T ^ (2 ^ (d₁ * b)) =
      ∑ j ∈ Finset.range q₂, T ^ (2 ^ (g * j)) := by
    let f : ℕ → ℕ := fun b ↦ (q₁ * b) % q₂
    have hinj_le : ∀ b₁ b₂, b₁ < q₂ → b₂ < q₂ → b₁ ≤ b₂ → f b₁ = f b₂ → b₁ = b₂ := by
      intro b₁ b₂ _ hb₂ hle hfeq
      have hmod : q₁ * b₁ ≡ q₁ * b₂ [MOD q₂] := hfeq
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left q₁ hle), ← Nat.mul_sub_left_distrib] at hmod
      have hdiff0 : b₂ - b₁ = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hmod) (by omega)
      omega
    have hinj : Set.InjOn f ↑(Finset.range q₂) := by
      intro b₁ hb₁ b₂ hb₂ hfeq
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      rcases le_total b₁ b₂ with hle | hle
      · exact hinj_le b₁ b₂ hb₁ hb₂ hle hfeq
      · exact (hinj_le b₂ b₁ hb₂ hb₁ hle hfeq.symm).symm
    have himg : Finset.image f (Finset.range q₂) = Finset.range q₂ := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq₂_pos)
      · rw [Finset.card_image_of_injOn hinj]
    calc ∑ b ∈ Finset.range q₂, T ^ (2 ^ (d₁ * b))
        = ∑ b ∈ Finset.range q₂, T ^ (2 ^ (g * f b)) :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hq₁_eq, mul_assoc]; exact hT_mod (q₁ * b)
      _ = ∑ j ∈ Finset.image f (Finset.range q₂), T ^ (2 ^ (g * j)) :=
          (Finset.sum_image (f := fun j ↦ T ^ (2 ^ (g * j))) hinj).symm
      _ = ∑ j ∈ Finset.range q₂, T ^ (2 ^ (g * j)) := by rw [himg]
  have hprod : ∀ n : ℕ, ∑ i ∈ Finset.range (q₂ * n), T ^ (2 ^ (d₁ * i)) =
      (n : K) * ∑ b ∈ Finset.range q₂, T ^ (2 ^ (d₁ * b)) := by
    have hper : ∀ a b : ℕ, T ^ (2 ^ (d₁ * (q₂ * a + b))) = T ^ (2 ^ (d₁ * b)) := fun a b ↦ by
      rw [hq₁_eq, mul_assoc, mul_assoc, hT_mod (q₁ * (q₂ * a + b)),
        show q₁ * (q₂ * a + b) = q₂ * (q₁ * a) + q₁ * b by ring, Nat.mul_add_mod, ← hT_mod]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ hper n b
  rw [relTrace_def, relTrace_def, hm_d₁, hq₂_eq, Nat.mul_div_cancel_left q₂ hg_pos, hprod t,
    ht_mod, one_mul, hinner]

private lemma exists_adjoint_ker_witness {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m a b : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) (hm : 0 < m) (hab : a < b)
    (hlt₁ : padicValNat 2 (b - a) < padicValNat 2 (2 * m))
    (hlt₂ : padicValNat 2 (b + a) < padicValNat 2 (2 * m)) {γ : K}
    (hγ : relTrace 2 (Nat.gcd (b - a) (2 * m)) m
      (relTrace 2 (Nat.gcd (b + a) (2 * m)) m γ) ≠ 0) :
    let k := 2 * m
    let d₁ := Nat.gcd (b - a) k
    let d₂ := Nat.gcd (b + a) k
    ∃ x T z : K,
      goldBinomLin k a b x = 0 ∧
      Algebra.trace (ZMod 2) K (γ * x) = 1 ∧
      z ^ (2 ^ Nat.gcd d₁ d₂) = z ∧
      relTrace 2 d₂ k x = ((m / d₂ : ℕ) : K) * z ∧
      algebraMap (ZMod 2) K (goldBinomTraceForm a b 1 x) =
        ((m / d₂ : ℕ) : K) * relTrace 2 1 d₂ (z * T ^ (2 ^ a)) ∧
      ((¬ 2 ∣ m / d₂) → z = relTrace 2 (Nat.gcd d₁ d₂) d₂ T) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  set k := 2 * m
  set d₁ := Nat.gcd (b - a) k
  set d₂ := Nat.gcd (b + a) k
  have hk_pos : 0 < k := by omega
  have hba_ne : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hab
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right _ hk_pos
  have hd₂_pos : 0 < d₂ := Nat.gcd_pos_of_pos_right _ hk_pos
  have hd₁m : d₁ ∣ m := by
    simpa [k, Nat.mul_div_cancel_left _ two_pos] using dvd_half_of_gcd_lt hba_ne hlt₁
  have hd₂m : d₂ ∣ m := by
    simpa [k, Nat.mul_div_cancel_left _ two_pos] using dvd_half_of_gcd_lt (by omega) hlt₂
  have hd₁k : d₁ ∣ k := Nat.gcd_dvd_right _ _
  have hd₂k : d₂ ∣ k := Nat.gcd_dvd_right _ _
  obtain ⟨z₀, hz₀⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := K) (1 : ZMod 2)
  set y := z₀ * (relTrace 2 d₁ m (relTrace 2 d₂ m γ))⁻¹
  set x := relTraceAdjoint d₂ m (relTraceAdjoint d₁ m y)
  have htr_γx : Algebra.trace (ZMod 2) K (γ * x) = 1 := by
    rw [trace_mul_relTraceAdjoint hcard hd₂_pos hd₂m γ (relTraceAdjoint d₁ m y),
      mul_comm (relTraceAdjoint d₁ m y) _,
      trace_mul_relTraceAdjoint hcard hd₁_pos hd₁m (relTrace 2 d₂ m γ) y,
      inv_mul_cancel_right₀ hγ z₀, hz₀]
  have hx_alt : x = relTraceAdjoint d₁ m (relTraceAdjoint d₂ m y) :=
    relTraceAdjoint_comm hcard hd₁_pos hd₂_pos hd₁m hd₂m y
  set u := x ^ (2 ^ d₁) + x
  set T := relTrace 2 d₂ k y
  have hT_mem : T ^ (2 ^ d₂) = T :=
    (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₂)).mp
      (relTrace_mem_frobeniusPow hd₂_pos hd₂k hcard y)
  have hu_eq : u = T ^ (2 ^ d₁) := by
    have h1 := relTraceAdjoint_pow_two_pow_add_self hcard hd₁_pos hm hd₁m (relTraceAdjoint d₂ m y)
    change (relTraceAdjoint d₁ m (relTraceAdjoint d₂ m y)) ^ (2 ^ d₁) +
        relTraceAdjoint d₁ m (relTraceAdjoint d₂ m y) = _ at h1
    rwa [← hx_alt, relTraceAdjoint_pow_half_add_self hcard hd₂_pos hm hd₂m y] at h1
  have hu_in : u ^ (2 ^ d₂) = u := by
    rw [hu_eq, ← pow_mul, mul_comm (2 ^ d₁) (2 ^ d₂), pow_mul, hT_mem]
  set z := x ^ (2 ^ m) + x
  have hz_eq_L1u : z = relTrace 2 d₁ m u := by
    have htel : relTrace 2 d₁ m (x ^ (2 ^ d₁) + x) = x ^ (2 ^ m) + x := by
      rw [relTrace_add 2 d₁ m, ← relTrace_pow_char_pow 2 d₁ m d₁ x]
      exact relTrace_pow_two_pow_add_self hd₁_pos hm hd₁m x
    exact htel.symm
  have hTm : T ^ (2 ^ m) = T := by
    rcases hd₂m with ⟨s, hs⟩
    rw [hs]
    exact pow_two_pow_mul_eq_self hT_mem s
  have hT_fix : (relTrace 2 d₁ m T) ^ (2 ^ d₁) = relTrace 2 d₁ m T := by
    have hfix := relTrace_pow_two_pow_add_self hd₁_pos hm hd₁m T
    rw [hTm, CharTwo.add_self_eq_zero] at hfix
    exact CharTwo.add_eq_zero.mp hfix
  have hz_T₁ : z = relTrace 2 d₁ m T := by
    rw [hz_eq_L1u, hu_eq, ← relTrace_pow_char_pow 2 d₁ m d₁ T]; exact hT_fix
  have hz_in_d₁ : z ^ (2 ^ d₁) = z := by rw [hz_T₁]; exact hT_fix
  have hz_in_d₂ : z ^ (2 ^ d₂) = z := by rw [hz_eq_L1u, relTrace_pow_char_pow 2 d₁ m d₂ u, hu_in]
  set g := Nat.gcd d₁ d₂
  have hz_in_g : z ^ (2 ^ g) = z := by
    have hfin : Module.finrank (ZMod 2) K = k := finrank_eq_of_natCard_eq_two_pow hcard
    let E₁ := IntermediateField.frobeniusPow (ZMod 2) K d₁
    let E₂ := IntermediateField.frobeniusPow (ZMod 2) K d₂
    have hdeg : Module.finrank (ZMod 2) ↥(E₁ ⊓ E₂) = g := by
      rw [IntermediateField.finrank_inf_eq_gcd,
        IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ hd₁k),
        IntermediateField.finrank_frobeniusPow_of_dvd (hfin ▸ hd₂k)]
    have hz_inf : z ∈ E₁ ⊓ E₂ :=
      ⟨(mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₁)).mpr hz_in_d₁,
       (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₂)).mpr hz_in_d₂⟩
    rw [← IntermediateField.frobeniusPow_finrank (E₁ ⊓ E₂), hdeg, mem_frobeniusPow_zmod_iff]
      at hz_inf
    exact hz_inf
  rcases Nat.gcd_dvd_left (b - a) k with ⟨r₁, hr₁⟩
  have hr₁_odd : ¬ 2 ∣ r₁ := by
    have : (b - a) / d₁ = r₁ := by rw [hr₁, Nat.mul_div_cancel_left r₁ hd₁_pos]
    rw [← this]; exact div_odd_of_gcd_lt hba_ne hlt₁
  have hx_ba : x ^ (2 ^ (b - a)) + x = ∑ j ∈ Finset.range r₁, u ^ (2 ^ (d₁ * j)) := by
    rw [hr₁]; exact pow_two_pow_mul_add_self x d₁ r₁
  have hfx_ba_in : (x ^ (2 ^ (b - a)) + x) ^ (2 ^ d₂) = x ^ (2 ^ (b - a)) + x := by
    rw [hx_ba, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← pow_mul, mul_comm (2 ^ (d₁ * j)) (2 ^ d₂), pow_mul, hu_in]
  have hTr_x : relTrace 2 d₂ k x = ((m / d₂ : ℕ) : K) * z := by
    change relTrace 2 d₂ (2 * m) x = _
    rw [← relTrace_relTrace 2 hd₂_pos hm hd₂m (dvd_mul_left m 2), relTrace_two_mul 2 hm,
      add_comm x (x ^ (2 ^ m)), relTrace_def]
    have hterm : ∀ i ∈ Finset.range (m / d₂), z ^ (2 ^ (d₂ * i)) = z := fun i _ ↦
      pow_two_pow_mul_eq_self hz_in_d₂ i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin : Module.finrank (ZMod 2) K = 2 * m := finrank_eq_of_natCard_eq_two_pow hcard
  have hf_form : algebraMap (ZMod 2) K (goldBinomTraceForm a b 1 x) =
      ((m / d₂ : ℕ) : K) * relTrace 2 1 d₂ (z * T ^ (2 ^ a)) := by
    have hpoly : x ^ (2 ^ a + 1) + x ^ (2 ^ b + 1) = x * (x ^ (2 ^ (b - a)) + x) ^ (2 ^ a) := by
      rw [add_pow_expChar_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le, mul_add,
        pow_add x (2 ^ a) 1, pow_add x (2 ^ b) 1, pow_one, mul_comm (x ^ (2 ^ b)) x,
        mul_comm (x ^ (2 ^ a)) x, add_comm]
    have hpow_d2 : ((x ^ (2 ^ (b - a)) + x) ^ (2 ^ a)) ^ (2 ^ d₂) =
        (x ^ (2 ^ (b - a)) + x) ^ (2 ^ a) := by
      rw [← pow_mul, mul_comm (2 ^ a) (2 ^ d₂), pow_mul, hfx_ba_in]
    have hc_sq : ((m / d₂ : ℕ) : K) ^ 2 = ((m / d₂ : ℕ) : K) := by
      by_cases h2m : 2 ∣ m / d₂
      · rw [(CharP.cast_eq_zero_iff K 2 _).mpr h2m, zero_pow two_ne_zero]
      · rw [natCast_eq_one_of_not_two_dvd h2m, one_pow]
    rw [goldBinomTraceForm_def, one_mul, ← relTrace_one_eq_algebraMap_trace 2 hfin, hpoly,
      ← relTrace_relTrace 2 one_pos hd₂_pos (one_dvd d₂) hd₂k, mul_comm x _,
      relTrace_mul_of_pow_eq 2 d₂ k hpow_d2 x, hTr_x, mul_comm _ z, ← mul_assoc,
      mul_comm ((x ^ (2 ^ (b - a)) + x) ^ (2 ^ a)) z, mul_comm _ ((m / d₂ : ℕ) : K),
      relTrace_mul_of_pow_eq 2 1 d₂ (by simpa only [pow_one] using hc_sq)]
    congr 1
    rw [hx_ba, sum_pow_char_pow, Finset.mul_sum]
    have hsum_terms : (∑ j ∈ Finset.range r₁, z * (u ^ (2 ^ (d₁ * j))) ^ (2 ^ a)) =
        ∑ j ∈ Finset.range r₁, (z * T ^ (2 ^ a)) ^ (2 ^ (d₁ * (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_two_pow_mul_eq_self hz_in_d₁ (j + 1), hu_eq, ← pow_mul, ← pow_mul,
        ← pow_mul]
      congr 2; ring
    have hrel_add : ∀ n : ℕ, relTrace 2 1 d₂ (∑ j ∈ Finset.range n,
        (z * T ^ (2 ^ a)) ^ (2 ^ (d₁ * (j + 1)))) =
        (n : K) * relTrace 2 1 d₂ (z * T ^ (2 ^ a)) := fun n ↦ by
      induction n with
      | zero => simp [relTrace_zero two_ne_zero]
      | succ n ih =>
        have hterm_in : (z * T ^ (2 ^ a)) ^ (2 ^ d₂) = z * T ^ (2 ^ a) := by
          rw [mul_pow, hz_in_d₂, ← pow_mul, mul_comm (2 ^ a) (2 ^ d₂), pow_mul, hT_mem]
        rw [Finset.sum_range_succ, relTrace_add 2 1 d₂, ih,
          relTrace_one_pow_two_pow_eq_self_of_pow_eq hd₂_pos hterm_in (d₁ * (n + 1))]
        push_cast; ring
    rw [hsum_terms, hrel_add, natCast_eq_one_of_not_two_dvd hr₁_odd, one_mul]
  refine ⟨x, T, z, goldBinomLin_relTraceAdjoint hcard hm hab.le hd₁m hd₂m y,
    htr_γx, hz_in_g, hTr_x, hf_form, fun hodd ↦ ?_⟩
  change z = relTrace 2 g d₂ T
  rw [hz_T₁]
  exact relTrace_gcd_eq_of_odd_div hd₁_pos hd₂_pos hd₁m hd₂m hodd hT_mem

/-- **Theorem 2, Case 1(2) ($u = 1$)**: over a field $K$ of cardinality $2^k$ ($k > 0$) with
$a < b$, suppose $\max(v_2(b - a), v_2(b + a)) < v_2(k)$ and we are not in the equal-valuation
boundary case $v_2(b - a) + 1 = v_2(b + a) + 1 = v_2(k)$. Putting $d_1 = \gcd(b - a, k)$ and
$d_2 = \gcd(b + a, k)$, if $\mathrm{Tr}_{d_1}^{k / 2}(\mathrm{Tr}_{d_2}^{k / 2}(\alpha)) \neq 0$,
then $\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_case1_two
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    (hne : ¬ (padicValNat 2 (b - a) + 1 = padicValNat 2 k ∧
      padicValNat 2 (b + a) + 1 = padicValNat 2 k))
    (hlt : max (padicValNat 2 (b - a)) (padicValNat 2 (b + a)) < padicValNat 2 k)
    {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) (k / 2)
      (relTrace 2 (Nat.gcd (b + a) k) (k / 2) α) ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hba_ne : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hab
  have hlt₁ : padicValNat 2 (b - a) < padicValNat 2 k := lt_of_le_of_lt (le_max_left _ _) hlt
  have hlt₂ : padicValNat 2 (b + a) < padicValNat 2 k := lt_of_le_of_lt (le_max_right _ _) hlt
  set m := k / 2
  have hk_eq : k = 2 * m := (Nat.mul_div_cancel' (even_of_padicValNat_lt hlt₁)).symm
  have hm : 0 < m := by omega
  have hcard' : Nat.card K = 2 ^ (2 * m) := by rwa [← hk_eq]
  have hlt₁' : padicValNat 2 (b - a) < padicValNat 2 (2 * m) := hk_eq ▸ hlt₁
  have hlt₂' : padicValNat 2 (b + a) < padicValNat 2 (2 * m) := hk_eq ▸ hlt₂
  set d₁ := Nat.gcd (b - a) (2 * m)
  set d₂ := Nat.gcd (b + a) (2 * m)
  obtain ⟨x, T, z, hlin, htr_ax, hz_in_g, _, hf_form, hz_T⟩ :=
    exists_adjoint_ker_witness hcard' hm hab hlt₁' hlt₂' (by simpa only [m, ← hk_eq] using hα)
  set g := Nat.gcd d₁ d₂
  have hfx : goldBinomTraceForm a b 1 x = 0 := by
    apply FaithfulSMul.algebraMap_injective (ZMod 2) K
    rw [map_zero, hf_form]
    by_cases h2_md₂ : 2 ∣ m / d₂
    · rw [(CharP.cast_eq_zero_iff K 2 _).mpr h2_md₂, zero_mul]
    · have hlt₂_m : ¬ padicValNat 2 (b + a) + 1 < padicValNat 2 (2 * m) := fun h ↦
        h2_md₂ (by simpa [Nat.mul_div_cancel_left _ two_pos] using
          two_dvd_div_of_padicValNat_succ_lt (by omega) (by omega) h)
      have hlt₁_m : padicValNat 2 (b - a) + 1 < padicValNat 2 (2 * m) := by
        have : ¬ padicValNat 2 (b - a) + 1 = padicValNat 2 (2 * m) := fun h ↦
          hne ⟨by rwa [hk_eq], by rw [hk_eq]; omega⟩
        omega
      have hv_lt : padicValNat 2 (b - a) < padicValNat 2 (b + a) := by omega
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.gcd_pos_of_pos_right _ (by omega))
      have htr_z : relTrace 2 1 d₂ (z * T ^ (2 ^ a)) = relTrace 2 1 g (z ^ (2 ^ a + 1)) := by
        rw [← relTrace_relTrace 2 one_pos hg_pos (one_dvd g) (Nat.gcd_dvd_right d₁ d₂),
          relTrace_mul_of_pow_eq 2 g d₂ hz_in_g, ← relTrace_pow_char_pow 2 g d₂ a T,
          ← hz_T h2_md₂, mul_comm z _, ← pow_succ]
      set w := padicValNat 2 (b - a)
      have hpow_add : 2 ^ (w + 1) ∣ b + a :=
        dvd_trans (pow_dvd_pow 2 hv_lt) (pow_padicValNat_two_dvd (b + a))
      have hw_g : 2 ^ w ∣ g := Nat.dvd_gcd
        (Nat.dvd_gcd (pow_padicValNat_two_dvd (b - a))
          (dvd_trans (pow_dvd_pow 2 hlt₁'.le) (pow_padicValNat_two_dvd (2 * m))))
        (Nat.dvd_gcd (dvd_trans (pow_dvd_pow 2 (Nat.le_succ w)) hpow_add)
          (dvd_trans (pow_dvd_pow 2 (by omega)) (pow_padicValNat_two_dvd (2 * m))))
      have hw_pos : 0 < w := by
        by_contra hw0
        have hwz : padicValNat 2 (b - a) = 0 := Nat.eq_zero_of_not_pos hw0
        have h2_add : 2 ∣ b + a := by simpa [w, hwz] using hpow_add
        rcases h2_add with ⟨t, ht⟩
        exact not_pow_succ_padicValNat_two_dvd hba_ne
          (by rw [hwz, zero_add, pow_one]; exact ⟨t - a, by omega⟩)
      have h2g : 2 ∣ g := dvd_trans (pow_dvd_pow 2 hw_pos) (by simpa using hw_g)
      set g' := g / 2
      have hg_eq : g = 2 * g' := (Nat.mul_div_cancel' h2g).symm
      have hg'_pos : 0 < g' := by omega
      have h2a_div : g ∣ 2 * a := by
        have hg_ba : g ∣ b - a := dvd_trans (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_left _ _)
        have hg_add : g ∣ b + a := dvd_trans (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left _ _)
        rw [show 2 * a = (b + a) - (b - a) by omega]; exact Nat.dvd_sub hg_add hg_ba
      have h2a_odd : ¬ 2 ∣ (2 * a) / g := fun ⟨t, ht⟩ ↦ by
        have h2a_eq : 2 * a = g * (2 * t) := by rw [← ht, Nat.mul_div_cancel' h2a_div]
        rcases hw_g with ⟨s, hs⟩
        have hpow_2a : 2 ^ (w + 1) ∣ 2 * a := ⟨s * t, by rw [h2a_eq, hs]; ring⟩
        have hpow_ba : 2 ^ (w + 1) ∣ b - a := by
          rw [show b - a = (b + a) - 2 * a by omega]; exact Nat.dvd_sub hpow_add hpow_2a
        exact not_pow_succ_padicValNat_two_dvd hba_ne hpow_ba
      have ha_mod : z ^ (2 ^ a) = z ^ (2 ^ g') := by
        rcases h2a_div with ⟨q, hq⟩
        have hq_odd : ¬ 2 ∣ q := by
          have : (2 * a) / g = q := by rw [hq, Nat.mul_div_cancel_left q hg_pos]
          rwa [← this]
        have hq_mod : q % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun hev ↦
          hq_odd (even_iff_two_dvd.mp hev))
        set kq := q / 2
        have hq_eq : q = 2 * kq + 1 := by omega
        have ha_eq : a = g * kq + g' := by
          have hmul : 2 * a = 2 * (g * kq + g') := by
            calc 2 * a = g * q := hq
              _ = (2 * g') * (2 * kq + 1) := by rw [hg_eq, hq_eq]
              _ = 2 * (g * kq + g') := by rw [hg_eq]; ring
          omega
        rw [ha_eq, pow_add, pow_mul, pow_two_pow_mul_eq_self hz_in_g kq]
      rw [natCast_eq_one_of_not_two_dvd h2_md₂, one_mul, htr_z, pow_add, pow_one, ha_mod, hg_eq,
        ← relTrace_relTrace 2 one_pos hg'_pos (one_dvd g') (dvd_mul_left g' 2),
        relTrace_two_mul 2 hg'_pos]
      have hfix : (z ^ (2 ^ g') * z) ^ (2 ^ g') = z ^ (2 ^ g') * z := by
        rw [mul_pow, ← pow_mul, ← pow_add 2 g' g', ← two_mul, ← hg_eq, hz_in_g, mul_comm]
      rw [hfix, CharTwo.add_self_eq_zero, relTrace_zero two_ne_zero]
  refine walshTransform_goldBinom_eq_zero_of_exists_ker hcard hk α
    ⟨x, by simpa only [← hk_eq] using hlin, ?_⟩
  rw [hfx, zero_add, htr_ax]
  exact one_ne_zero

/-- **Theorem 2, Case 2 ($u = 1$)**: over a field $K$ of cardinality $2^k$ ($k > 0$) with
$a < b$, suppose $v_2(b - a) + 1 = v_2(k)$ and $v_2(b + a) + 1 = v_2(k)$. Putting
$d_1 = \gcd(b - a, k)$ and $d_2 = \gcd(b + a, k)$, if
$\mathrm{Tr}_{d_1}^{k / 2}(\mathrm{Tr}_{d_2}^{k / 2}(\alpha + 1)) \neq 0$, then
$\mathcal{W}_{f_1}(\alpha) = 0$. -/
theorem walshTransform_goldBinom_case2
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    (hsub : padicValNat 2 (b - a) + 1 = padicValNat 2 k)
    (hadd : padicValNat 2 (b + a) + 1 = padicValNat 2 k)
    {α : K}
    (hα : relTrace 2 (Nat.gcd (b - a) k) (k / 2)
      (relTrace 2 (Nat.gcd (b + a) k) (k / 2) (α + 1)) ≠ 0) :
    walshTransform (goldBinomTraceForm a b 1) α = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hba_ne : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hab
  have h2k : 2 ∣ k := even_of_padicValNat_lt (by omega : padicValNat 2 (b - a) < padicValNat 2 k)
  set m := k / 2
  have hk_eq : k = 2 * m := (Nat.mul_div_cancel' h2k).symm
  have hm : 0 < m := by omega
  have hcard' : Nat.card K = 2 ^ (2 * m) := by rwa [← hk_eq]
  have hlt₁' : padicValNat 2 (b - a) < padicValNat 2 (2 * m) := by rw [← hk_eq]; omega
  have hlt₂' : padicValNat 2 (b + a) < padicValNat 2 (2 * m) := by rw [← hk_eq]; omega
  set d₁ := Nat.gcd (b - a) (2 * m)
  set d₂ := Nat.gcd (b + a) (2 * m)
  obtain ⟨x, T, z, hlin, htr_ax, hz_in_g, hTr_x, hf_form, hz_T⟩ :=
    exists_adjoint_ker_witness hcard' hm hab hlt₁' hlt₂' (by simpa only [m, ← hk_eq] using hα)
  have hodd₂ : ¬ 2 ∣ m / d₂ := by
    simpa only [d₂, m, ← hk_eq] using div_odd_of_padicValNat_succ_eq hk (by omega) hadd
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.gcd_pos_of_pos_right _ (by omega))
  have hd₂_pos : 0 < d₂ := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_d₂ : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  set v := padicValNat 2 (b - a)
  have hv_add : padicValNat 2 (b + a) = v := by omega
  have hpow_g : 2 ^ v ∣ g := Nat.dvd_gcd
    (Nat.dvd_gcd (pow_padicValNat_two_dvd (b - a))
      (dvd_trans (pow_dvd_pow 2 hlt₁'.le) (pow_padicValNat_two_dvd (2 * m))))
    (Nat.dvd_gcd (by rw [← hv_add]; exact pow_padicValNat_two_dvd (b + a))
      (dvd_trans (pow_dvd_pow 2 (by rw [← hv_add]; exact hlt₂'.le))
        (pow_padicValNat_two_dvd (2 * m))))
  have hg_a : g ∣ a := by
    have hg_2a : g ∣ 2 * a := by
      have hg_ba : g ∣ b - a := dvd_trans (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_left _ _)
      have hg_add : g ∣ b + a := dvd_trans (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left _ _)
      rw [show 2 * a = (b + a) - (b - a) by omega]; exact Nat.dvd_sub hg_add hg_ba
    have hpow_ba : 2 ^ v ∣ b - a := pow_padicValNat_two_dvd (b - a)
    have hpow_add : 2 ^ v ∣ b + a := by rw [← hv_add]; exact pow_padicValNat_two_dvd (b + a)
    have hodd_div : ∀ w : ℕ, w ≠ 0 → padicValNat 2 w = v → ¬ 2 ∣ w / 2 ^ v := by
      intro w hw0 hwv ⟨t, ht⟩
      have hw_eq : w = 2 ^ v * (2 * t) := by
        rw [← ht, Nat.mul_div_cancel' (hwv ▸ pow_padicValNat_two_dvd w)]
      have hpow_w : 2 ^ (v + 1) ∣ w := ⟨t, by rw [hw_eq]; ring⟩
      exact not_pow_succ_padicValNat_two_dvd hw0 (hwv ▸ hpow_w)
    have hs₁_odd : ((b - a) / 2 ^ v) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun hev ↦
      hodd_div (b - a) hba_ne rfl (even_iff_two_dvd.mp hev))
    have hs₂_odd : ((b + a) / 2 ^ v) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun hev ↦
      hodd_div (b + a) (by omega) hv_add (even_iff_two_dvd.mp hev))
    have hs_le : (b - a) / 2 ^ v ≤ (b + a) / 2 ^ v :=
      Nat.div_le_div_right (by omega : b - a ≤ b + a)
    have h2_diff : 2 ∣ (b + a) / 2 ^ v - (b - a) / 2 ^ v := by omega
    rcases h2_diff with ⟨t, ht⟩
    have hpow_2a : 2 ^ (v + 1) ∣ 2 * a := by
      refine ⟨t, ?_⟩
      have hbs₁ : b - a = 2 ^ v * ((b - a) / 2 ^ v) := (Nat.mul_div_cancel' hpow_ba).symm
      have hbs₂ : b + a = 2 ^ v * ((b + a) / 2 ^ v) := (Nat.mul_div_cancel' hpow_add).symm
      calc 2 * a = (b + a) - (b - a) := by omega
        _ = 2 ^ v * ((b + a) / 2 ^ v) - 2 ^ v * ((b - a) / 2 ^ v) := by
            conv_lhs => rw [hbs₂, hbs₁]
        _ = 2 ^ v * ((b + a) / 2 ^ v - (b - a) / 2 ^ v) := (Nat.mul_sub_left_distrib _ _ _).symm
        _ = 2 ^ (v + 1) * t := by rw [ht]; ring
    have hnot_g : ¬ 2 ^ (v + 1) ∣ g := fun hpg ↦
      not_pow_succ_padicValNat_two_dvd hba_ne
        (dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left d₁ d₂) (Nat.gcd_dvd_left _ _)))
    exact dvd_of_dvd_two_mul_of_not_pow_dvd hg_2a hpow_2a hnot_g
  have hodd_d₂g : ¬ 2 ∣ d₂ / g := fun ⟨t, ht⟩ ↦ by
    have hd₂_eq : d₂ = g * (2 * t) := by rw [← ht, Nat.mul_div_cancel' hg_d₂]
    rcases hpow_g with ⟨s, hs⟩
    have hpow_d₂ : 2 ^ (v + 1) ∣ d₂ := ⟨s * t, by rw [hd₂_eq, hs]; ring⟩
    exact not_pow_succ_padicValNat_two_dvd (by omega : b + a ≠ 0)
      (hv_add.symm ▸ dvd_trans hpow_d₂ (Nat.gcd_dvd_left (b + a) (2 * m)))
  have hz_a : z ^ (2 ^ a) = z := by
    rcases hg_a with ⟨s, hs⟩; rw [hs]; exact pow_two_pow_mul_eq_self hz_in_g s
  have hfx : goldBinomTraceForm a b 1 x = Algebra.trace (ZMod 2) K x := by
    apply FaithfulSMul.algebraMap_injective (ZMod 2) K
    have hfin : Module.finrank (ZMod 2) K = 2 * m := finrank_eq_of_natCard_eq_two_pow hcard'
    rw [hf_form, natCast_eq_one_of_not_two_dvd hodd₂, one_mul,
      ← relTrace_one_eq_algebraMap_trace 2 hfin]
    calc relTrace 2 1 d₂ (z * T ^ (2 ^ a))
        = relTrace 2 1 g (relTrace 2 g d₂ (z * T ^ (2 ^ a))) :=
          (relTrace_relTrace 2 one_pos hg_pos (one_dvd g) hg_d₂ _).symm
      _ = relTrace 2 1 g (z * (relTrace 2 g d₂ T) ^ (2 ^ a)) := by
          rw [relTrace_mul_of_pow_eq 2 g d₂ hz_in_g, ← relTrace_pow_char_pow 2 g d₂ a T]
      _ = relTrace 2 1 g (z ^ 2) := by rw [← hz_T hodd₂, hz_a, sq]
      _ = relTrace 2 1 g z := by
          simpa only [pow_one] using relTrace_one_pow_two_pow_eq_self_of_pow_eq hg_pos hz_in_g 1
      _ = relTrace 2 1 g (((d₂ / g : ℕ) : K) * z) := by
          rw [natCast_eq_one_of_not_two_dvd hodd_d₂g, one_mul]
      _ = relTrace 2 1 g (relTrace 2 g d₂ z) := by
          congr 1; rw [relTrace_def]
          have hterm : ∀ i ∈ Finset.range (d₂ / g), z ^ (2 ^ (g * i)) = z := fun i _ ↦
            pow_two_pow_mul_eq_self hz_in_g i
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = relTrace 2 1 (2 * m) x := by
          rw [relTrace_relTrace 2 one_pos hg_pos (one_dvd g) hg_d₂ z, ← one_mul z,
            ← natCast_eq_one_of_not_two_dvd hodd₂, ← hTr_x,
            relTrace_relTrace 2 one_pos hd₂_pos (one_dvd d₂) (Nat.gcd_dvd_right _ _) x]
  refine walshTransform_goldBinom_eq_zero_of_exists_ker hcard hk α
    ⟨x, by simpa only [← hk_eq] using hlin, ?_⟩
  rw [hfx, ← map_add, show x + α * x = (α + 1) * x by ring, htr_ax]
  exact one_ne_zero

end AdjointCases

/-! ### 4. Theorem 3 Case 1: Multiplier Reduction for $u \in \mathbb{F}_{2^{d_1}}^\times$ -/

section MultiplierReduction

private lemma coprime_two_pow_add_one_two_pow_sub_one {k a b : ℕ} (hk : 0 < k) (hab : a < b)
    (hne : ¬ (a ≠ 0 ∧ padicValNat 2 a = padicValNat 2 b ∧
      padicValNat 2 b < padicValNat 2 k)) :
    Nat.Coprime (2 ^ a + 1) (2 ^ Nat.gcd (b - a) k - 1) := by
  set d₁ := Nat.gcd (b - a) k
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right (b - a) hk
  by_cases ha0 : a = 0
  · subst ha0
    have hpow_ge : 2 ≤ 2 ^ d₁ := Nat.le_self_pow hd₁_pos.ne' 2
    have hodd : ¬ 2 ∣ 2 ^ d₁ - 1 := fun h2sub ↦ by
      have : 2 ∣ 1 := (show 1 = 2 ^ d₁ - (2 ^ d₁ - 1) by omega) ▸
        Nat.dvd_sub (dvd_pow_self 2 hd₁_pos.ne') h2sub
      omega
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  · by_contra hncop
    obtain ⟨p, hp, hpa, hpd₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 ha0)).mp hpa
      omega
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      hp2 (((Nat.dvd_prime hp).mp h).resolve_left (Nat.Prime.ne_one Nat.prime_two)).symm
    let u₂ : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop2p
    have hu₂_val : (u₂ : ZMod p) = 2 := ZMod.coe_unitOfCoprime 2 hcop2p
    have hu₂_a : u₂ ^ a = -1 := by
      ext; push_cast; rw [hu₂_val, eq_neg_iff_add_eq_zero]
      have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpa
      push_cast at h0; exact h0
    have hu₂_2a : u₂ ^ (2 * a) = 1 := by rw [mul_comm, pow_mul, hu₂_a, neg_one_sq]
    have hne_neg1 : (-1 : (ZMod p)ˣ) ≠ 1 := fun h1 ↦ by
      have hval : (-1 : ZMod p) = 1 := congrArg Units.val h1
      have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by linear_combination -hval)
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hp_dvd2).resolve_left hp.ne_one)
    set o := orderOf u₂
    have ho_not_a : ¬ o ∣ a := fun hoa ↦
      hne_neg1 (hu₂_a ▸ orderOf_dvd_iff_pow_eq_one.mp hoa)
    have hu₂_d₁ : u₂ ^ d₁ = 1 := by
      ext; push_cast; rw [hu₂_val]
      have h0 : ((2 ^ d₁ - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 ^ d₁ - 1) p).mpr hpd₁
      rw [Nat.cast_sub (Nat.one_le_pow d₁ 2 two_pos), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have ho_d₁ : o ∣ d₁ := orderOf_dvd_iff_pow_eq_one.mpr hu₂_d₁
    set v := padicValNat 2 a
    have hpow_a : 2 ^ v ∣ a := pow_padicValNat_two_dvd a
    have hnot_a : ¬ 2 ^ (v + 1) ∣ a := not_pow_succ_padicValNat_two_dvd ha0
    have hpow_2a : 2 ^ (v + 1) ∣ 2 * a := by
      rcases hpow_a with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
    have hpow_o : 2 ^ (v + 1) ∣ o := by
      by_contra hnot_o
      exact ho_not_a (dvd_of_dvd_two_mul_of_not_pow_dvd
        (orderOf_dvd_iff_pow_eq_one.mpr hu₂_2a) hpow_2a hnot_o)
    have hpow_ba : 2 ^ (v + 1) ∣ b - a :=
      dvd_trans hpow_o (dvd_trans ho_d₁ (Nat.gcd_dvd_left (b - a) k))
    have hpow_k : 2 ^ (v + 1) ∣ k :=
      dvd_trans hpow_o (dvd_trans ho_d₁ (Nat.gcd_dvd_right (b - a) k))
    have hpow_b : 2 ^ v ∣ b := by
      rw [show b = a + (b - a) by omega]
      exact Nat.dvd_add hpow_a (dvd_trans (pow_dvd_pow 2 (Nat.le_succ v)) hpow_ba)
    have hnot_b : ¬ 2 ^ (v + 1) ∣ b := fun hpb ↦
      hnot_a (show a = b - (b - a) by omega ▸ Nat.dvd_sub hpb hpow_ba)
    have hb_ne : b ≠ 0 := by omega
    have hv_b : padicValNat 2 b = v := by
      have hle : v ≤ padicValNat 2 b := (le_padicValNat_two_iff hb_ne).mpr hpow_b
      have hlt : ¬ v + 1 ≤ padicValNat 2 b := by rwa [le_padicValNat_two_iff hb_ne]
      omega
    have hv_k : v + 1 ≤ padicValNat 2 k := (le_padicValNat_two_iff hk.ne').mpr hpow_k
    exact hne ⟨ha0, hv_b.symm, by omega⟩

/-- **Theorem 3, Case 1**: over a field $K$ of cardinality $2^k$ ($k > 0$) with $a < b$ and
$d_1 = \gcd(b - a, k)$, let $u \in \mathbb{F}_{2^{d_1}}^\times$ ($u^{2^{d_1}} = u$, $u \neq 0$).
If it is not the case that $a \neq 0$ with $v_2(a) = v_2(b) < v_2(k)$, then there exists
$\beta \in \mathbb{F}_{2^{d_1}}^\times$ such that $\beta^{2^a + 1} = u$ and
$$\mathcal{W}_{f_u}(\alpha) = \mathcal{W}_{f_1}(\alpha / \beta)$$
for every $\alpha \in K$. -/
theorem exists_pow_two_pow_add_one_eq_and_walshTransform_eq
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k a b : ℕ} (hcard : Nat.card K = 2 ^ k) (hk : 0 < k) (hab : a < b)
    {u : K} (hu : u ^ (2 ^ Nat.gcd (b - a) k) = u) (hu0 : u ≠ 0)
    (hne : ¬ (a ≠ 0 ∧ padicValNat 2 a = padicValNat 2 b ∧
      padicValNat 2 b < padicValNat 2 k))
    (α : K) :
    ∃ β : K, β ^ (2 ^ Nat.gcd (b - a) k) = β ∧ β ≠ 0 ∧ β ^ (2 ^ a + 1) = u ∧
      walshTransform (goldBinomTraceForm a b u) α =
        walshTransform (goldBinomTraceForm a b 1) (α / β) := by
  let _ := Fintype.ofFinite K
  set d₁ := Nat.gcd (b - a) k
  have hfin : Module.finrank (ZMod 2) K = k := finrank_eq_of_natCard_eq_two_pow hcard
  let E := IntermediateField.frobeniusPow (ZMod 2) K d₁
  have hcard_E : Nat.card E = 2 ^ d₁ := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (hfin ▸ Nat.gcd_dvd_right (b - a) k),
      Nat.card_zmod]
  have hcop : Nat.Coprime (2 ^ a + 1) (Nat.card E - 1) := by
    rw [hcard_E]; exact coprime_two_pow_add_one_two_pow_sub_one hk hab hne
  have hperm : (Polynomial.X ^ (2 ^ a + 1) : Polynomial E).IsPermutation :=
    (isPermutation_X_pow_iff (K := E) (Nat.succ_pos _)).mpr hcop
  let uE : E := ⟨u, (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₁)).mpr hu⟩
  obtain ⟨βE, hβE⟩ := hperm.2 uE
  have hβE_pow : βE ^ (2 ^ a + 1) = uE := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hβE
  set β : K := (βE : K)
  have hβ_pow : β ^ (2 ^ d₁) = β :=
    (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := d₁)).mp βE.property
  have hβ_eq_u : β ^ (2 ^ a + 1) = u := congrArg Subtype.val hβE_pow
  have hβ0 : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hβ_eq_u; exact hu0 hβ_eq_u.symm
  have hβ_b_eq_u : β ^ (2 ^ b + 1) = u := by
    rw [pow_add, pow_one, pow_two_pow_eq_of_dvd_sub hab.le (Nat.gcd_dvd_left (b - a) k) hβ_pow,
      ← pow_succ]
    exact hβ_eq_u
  refine ⟨β, hβ_pow, hβ0, hβ_eq_u, ?_⟩
  rw [walshTransform_def, walshTransform_def]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ β hβ0) _ _ fun x ↦ ?_
  have hform : goldBinomTraceForm a b u x = goldBinomTraceForm a b 1 (β * x) := by
    rw [goldBinomTraceForm_def, goldBinomTraceForm_def, one_mul, mul_pow, mul_pow, mul_add]
    congr 1; rw [hβ_eq_u, hβ_b_eq_u]
  have htr : Algebra.trace (ZMod 2) K (α * x) =
      Algebra.trace (ZMod 2) K ((α / β) * (β * x)) := by
    congr 1; field_simp [hβ0]
  simp only [Equiv.mulLeft₀_apply, hform, htr]

end MultiplierReduction

/-! ### 5. Concrete Finite-Field Witnesses -/

section Witnesses

/-- Non-vacuity witness for `walshTransform_goldBinom_case2` on `GaloisField 2 2` ($\mathbb{F}_4$)
with $a = 0$, $b = 1$, $u = 1$, and $\alpha = 0$. -/
theorem walshTransform_goldBinom_zero_one_galoisField_two_two :
    walshTransform (goldBinomTraceForm (K := GaloisField 2 2) 0 1 1) 0 = 0 := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
  have hsub : padicValNat 2 (1 - 0) + 1 = padicValNat 2 2 := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]; simp
  have hadd : padicValNat 2 (1 + 0) + 1 = padicValNat 2 2 := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]; simp
  have htr : relTrace 2 (Nat.gcd (1 - 0) 2) (2 / 2)
      (relTrace 2 (Nat.gcd (1 + 0) 2) (2 / 2) ((0 : GaloisField 2 2) + 1)) ≠ 0 := by simp
  exact walshTransform_goldBinom_case2 hcard two_pos zero_lt_one hsub hadd htr

/-- Non-vacuity witness for `walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero` on
`GaloisField 2 4` ($\mathbb{F}_{16}$) with $a = 1$, $b = 3$, $u = 1$, and $\alpha = 1$. -/
theorem walshTransform_goldBinom_one_three_one_galoisField_two_four :
    walshTransform (goldBinomTraceForm (K := GaloisField 2 4) 1 3 1) 1 = 0 := by
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by norm_num)
  have hα : relTrace 2 (Nat.gcd (3 + 1) 4) 4 (1 : GaloisField 2 4) ≠ 0 := by
    rw [show Nat.gcd (3 + 1) 4 = 4 by decide, relTrace_self 2 (by norm_num)]
    exact one_ne_zero
  exact walshTransform_goldBinom_eq_zero_of_relTrace_ne_zero hcard (by norm_num) (by norm_num)
    (Or.inr hα)

/-- Non-vacuity witness for `walshTransform_goldBinom_case1_two` on `GaloisField 2 4`
($\mathbb{F}_{16}$) with $a = 1$ and $b = 2$. -/
theorem exists_walshTransform_goldBinom_case1_two_galoisField_two_four :
    ∃ α : GaloisField 2 4,
      relTrace 2 (Nat.gcd (2 - 1) 4) (4 / 2)
        (relTrace 2 (Nat.gcd (2 + 1) 4) (4 / 2) α) ≠ 0 ∧
      walshTransform (goldBinomTraceForm (K := GaloisField 2 4) 1 2 1) α = 0 := by
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by norm_num)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    finrank_eq_of_natCard_eq_two_pow hcard
  let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2
  have hdeg : Module.finrank (ZMod 2) E = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; norm_num)
  have hne_top : E ≠ ⊤ := fun htop ↦ by
    have h4 : Module.finrank (ZMod 2) E = 4 := by rw [htop, IntermediateField.finrank_top', hfin]
    omega
  obtain ⟨α, hα_nmem⟩ : ∃ α : GaloisField 2 4, α ∉ E := by
    by_contra hnot; push Not at hnot; exact hne_top (eq_top_iff.mpr fun x _ ↦ hnot x)
  have hα_pow : α ^ (2 ^ 2) ≠ α := by simpa [E, mem_frobeniusPow_zmod_iff] using hα_nmem
  let _ : CharP (GaloisField 2 4) 2 := charP_two_of_algebra (GaloisField 2 4)
  let _ : ExpChar (GaloisField 2 4) 2 := ExpChar.prime Nat.prime_two
  have htr2 : ∀ w : GaloisField 2 4, relTrace 2 1 2 w = w + w ^ 2 := fun w ↦ by
    simpa [pow_one] using relTrace_two_mul 2 one_pos w
  have hsq : (α + α ^ 2) ^ 2 = α ^ 2 + α ^ (2 ^ 2) := by
    have h1 := add_pow_expChar_pow α (α ^ 2) 2 1
    rw [pow_one, ← pow_mul, ← pow_two (2 : ℕ)] at h1
    exact h1
  have hrel : relTrace 2 (Nat.gcd (2 - 1) 4) (4 / 2)
      (relTrace 2 (Nat.gcd (2 + 1) 4) (4 / 2) α) ≠ 0 := by
    rw [show Nat.gcd (2 - 1) 4 = 1 by decide, show Nat.gcd (2 + 1) 4 = 1 by decide,
      show 4 / 2 = 2 by norm_num, htr2, htr2, hsq,
      show α + α ^ 2 + (α ^ 2 + α ^ (2 ^ 2)) = α + (α ^ 2 + α ^ 2) + α ^ (2 ^ 2) by ring,
      CharTwo.add_self_eq_zero, add_zero]
    exact fun h0 ↦ hα_pow (CharTwo.add_eq_zero.mp h0).symm
  have h1 : padicValNat 2 1 = 0 := padicValNat_two_eq_zero_of_odd (by decide)
  have h3 : padicValNat 2 3 = 0 := padicValNat_two_eq_zero_of_odd (by decide)
  have h4 : padicValNat 2 4 = 2 := by
    rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by norm_num, multiplicity_base_pow one_lt_two]
  have hne : ¬ (padicValNat 2 (2 - 1) + 1 = padicValNat 2 4 ∧
      padicValNat 2 (2 + 1) + 1 = padicValNat 2 4) := by
    rw [show 2 - 1 = 1 by norm_num, h1, h4]; omega
  have hlt : max (padicValNat 2 (2 - 1)) (padicValNat 2 (2 + 1)) < padicValNat 2 4 := by
    rw [show 2 - 1 = 1 by norm_num, show 2 + 1 = 3 by norm_num, h1, h3, h4]; norm_num
  exact ⟨α, hrel, walshTransform_goldBinom_case1_two hcard (by norm_num) (by norm_num) hne hlt hrel⟩

/-- Non-vacuity witness for `exists_pow_two_pow_add_one_eq_and_walshTransform_eq` on
`GaloisField 2 4` ($\mathbb{F}_{16}$) with $a = 1$, $b = 2$, and $u = 1$. -/
theorem exists_pow_two_pow_add_one_eq_galoisField_two_four (α : GaloisField 2 4) :
    ∃ β : GaloisField 2 4, β ^ (2 ^ Nat.gcd (2 - 1) 4) = β ∧ β ≠ 0 ∧ β ^ (2 ^ 1 + 1) = 1 ∧
      walshTransform (goldBinomTraceForm 1 2 (1 : GaloisField 2 4)) α =
        walshTransform (goldBinomTraceForm 1 2 1) (α / β) := by
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by norm_num)
  have hne : ¬ (1 ≠ 0 ∧ padicValNat 2 1 = padicValNat 2 2 ∧
      padicValNat 2 2 < padicValNat 2 4) := by
    intro ⟨_, h12, _⟩
    have h1 : padicValNat 2 1 = 0 := padicValNat_two_eq_zero_of_odd (by decide)
    have h2 : padicValNat 2 2 = 1 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_self one_lt_two]
    omega
  exact exists_pow_two_pow_add_one_eq_and_walshTransform_eq hcard (by norm_num) (by norm_num)
    (one_pow _) one_ne_zero hne α

end Witnesses

end FiniteField
