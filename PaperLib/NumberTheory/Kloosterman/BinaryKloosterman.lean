module

public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace

/-!
# Characteristic-Two Traces, Subtraces, and Binary Kloosterman Sums

This module develops the degree `FiniteField.binaryDegree` of a characteristic-$2$ field over its
prime subfield $\mathbb{Z}/2\mathbb{Z}$, the characteristic-$2$ absolute trace sum
$\mathrm{Tr}_{2^t}(a) = \sum_{0 \le i < t} a^{2^i}$ (`FiniteField.absTrace`), the quadratic
subtrace $\mathrm{S}_{2^t}(a) = \sum_{0 \le i < j < t} a^{2^i + 2^j}$ (`FiniteField.subtrace`),
the canonical binary additive character $x \mapsto (-1)^{\mathrm{Tr}_{F/\mathbb{F}_2}(x)}$
(`FiniteField.binaryAddChar`), and the integer-valued binary Kloosterman sum
$\mathcal{K}_{2^m}(a) = 1 + \sum_{x \in F^\times} (-1)^{\mathrm{Tr}_{F/\mathbb{F}_2}(x^{-1} + a x)}$
(`FiniteField.binaryKloostermanSum`), together with bridges to `AddChar.kloostermanSum`,
Frobenius and ring-isomorphism invariance, the unit first moment, modulo-$4$ divisibility for
$[F : \mathbb{F}_2] \ge 2$, and exact evaluations in degrees $1$ and $2$. All declarations are
proved under standard Lean axioms.

## Main declarations

- `FiniteField.binaryDegree`, `FiniteField.binaryDegree_eq_finrank`,
  `FiniteField.card_eq_two_pow_binaryDegree`, `FiniteField.binaryDegree_pos`,
  `FiniteField.binaryDegree_ringEquiv`, `FiniteField.binaryDegree_eq_mul_finrank`,
  `FiniteField.binaryDegree_dvd_of_algebra`, `FiniteField.binaryDegree_zmod_two`,
  `FiniteField.binaryDegree_galoisField`: canonical degree over $\mathbb{Z}/2\mathbb{Z}$ without
  requiring an ambient `Algebra (ZMod 2) F` instance.
- `FiniteField.absTrace`, `FiniteField.subtrace`, `FiniteField.absTrace_add`,
  `FiniteField.absTrace_sq_eq_self`, `FiniteField.absTrace_binaryDegree_eq_zero_or_one`,
  `FiniteField.algebraMap_trace_zmod_two_eq_absTrace`, `FiniteField.subtrace_sq_eq_self`,
  `FiniteField.subtrace_binaryDegree_eq_zero_or_one`: characteristic-$2$ absolute trace and
  quadratic subtrace sums with prime-subfield idempotence and `Algebra.trace` bridge.
- `FiniteField.binaryAddChar`, `FiniteField.binaryAddChar_apply`, `FiniteField.binaryAddChar_sq`,
  `FiniteField.binaryAddChar_ne_one`, `FiniteField.binaryAddChar_comp_trace`,
  `FiniteField.binaryKloostermanSum`, `FiniteField.binaryKloostermanSum_eq_one_add_kloostermanSum`,
  `FiniteField.binaryKloostermanSum_def`,
  `FiniteField.intCast_binaryKloostermanSum_eq_one_add_kloostermanSum`: canonical binary additive
  character and binary Kloosterman sum with `AddChar.kloostermanSum` bridges over $\mathbb{Z}$ and
  $\mathbb{C}$.
- `FiniteField.binaryKloostermanSum_zero`, `FiniteField.binaryKloostermanSum_sq`,
  `FiniteField.binaryKloostermanSum_ringEquiv`, `FiniteField.sum_units_binaryKloostermanSum`,
  `FiniteField.four_dvd_binaryKloostermanSum`, `FiniteField.binaryKloostermanSum_zmod_two_one`,
  `FiniteField.not_four_dvd_binaryKloostermanSum_zmod_two_one`,
  `FiniteField.binaryKloostermanSum_one_of_binaryDegree_eq_two`,
  `FiniteField.binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two`: symmetries, unit first
  moment, modulo-$4$ divisibility for $[F : \mathbb{F}_2] \ge 2$, sharpness at $\mathbb{F}_2$,
  and complete degree-$2$ evaluation.

## References

* Lucien Lapierre, Petr Lisonek, *Non-existence results for vectorial bent functions with Dillon
  exponent*, arXiv:2110.15585 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FiniteField

/-! ### 1. Binary Degree over the Prime Subfield -/

section BinaryDegree

/-- Degree $[F : \mathbb{F}_2]$ of a field $F$ of characteristic $2$ over its prime subfield
$\mathbb{Z}/2\mathbb{Z}$, defined via `ZMod.algebra F 2` without requiring an ambient
`Algebra (ZMod 2) F` instance. -/
noncomputable def binaryDegree (F : Type*) [Field F] [CharP F 2] : ℕ :=
  @Module.finrank (ZMod 2) F _ _ (ZMod.algebra F 2).toModule

/-- Defining formula for `FiniteField.binaryDegree` in terms of `ZMod.algebra F 2`. -/
theorem binaryDegree_def (F : Type*) [Field F] [CharP F 2] :
    binaryDegree F = @Module.finrank (ZMod 2) F _ _ (ZMod.algebra F 2).toModule := by rfl

/-- Agreement of `FiniteField.binaryDegree F` with `Module.finrank (ZMod 2) F` for any
`Algebra (ZMod 2) F` instance. -/
@[simp, grind =]
theorem binaryDegree_eq_finrank (F : Type*) [Field F] [CharP F 2] [Algebra (ZMod 2) F] :
    binaryDegree F = Module.finrank (ZMod 2) F := by
  rw [binaryDegree_def]
  have halg : ZMod.algebra F 2 = ‹Algebra (ZMod 2) F› := Subsingleton.elim _ _
  rw [halg]

/-- Cardinality formula $|F| = 2^{[F : \mathbb{F}_2]}$ for a finite field $F$ of characteristic
$2$. -/
theorem card_eq_two_pow_binaryDegree (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    Fintype.card F = 2 ^ binaryDegree F := by
  let _ := ZMod.algebra F 2
  rw [binaryDegree_eq_finrank, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Every finite field $F$ of characteristic $2$ has positive binary degree
$0 < [F : \mathbb{F}_2]$. -/
theorem binaryDegree_pos (F : Type*) [Field F] [Finite F] [CharP F 2] :
    0 < binaryDegree F := by
  let _ := ZMod.algebra F 2
  rw [binaryDegree_eq_finrank]
  exact Module.finrank_pos

/-- Ring-isomorphic finite fields of characteristic $2$ have equal binary degree. -/
theorem binaryDegree_ringEquiv {F E : Type*} [Field F] [Finite F] [CharP F 2]
    [Field E] [Finite E] [CharP E 2] (e : F ≃+* E) :
    binaryDegree F = binaryDegree E := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have hcard : Fintype.card F = Fintype.card E := Fintype.card_congr e.toEquiv
  rw [card_eq_two_pow_binaryDegree, card_eq_two_pow_binaryDegree] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- Multiplicativity $[E : \mathbb{F}_2] = [K : \mathbb{F}_2] \cdot [E : K]$ along any extension
$E / K$ of finite fields of characteristic $2$. -/
theorem binaryDegree_eq_mul_finrank (K E : Type*) [Field K] [Finite K] [CharP K 2]
    [Field E] [Finite E] [CharP E 2] [Algebra K E] :
    binaryDegree E = binaryDegree K * Module.finrank K E := by
  let _ := ZMod.algebra K 2
  let _ := ZMod.algebra E 2
  have _ : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rcases ZMod.intCast_surjective c with ⟨n, rfl⟩
    simp
  rw [binaryDegree_eq_finrank, binaryDegree_eq_finrank,
    ← Module.finrank_mul_finrank (ZMod 2) K E]

/-- Divisibility $[K : \mathbb{F}_2] \mid [E : \mathbb{F}_2]$ along any extension $E / K$ of
finite fields of characteristic $2$. -/
theorem binaryDegree_dvd_of_algebra (K E : Type*) [Field K] [Finite K] [CharP K 2]
    [Field E] [Finite E] [CharP E 2] [Algebra K E] :
    binaryDegree K ∣ binaryDegree E :=
  ⟨Module.finrank K E, binaryDegree_eq_mul_finrank K E⟩

/-- The prime field $\mathbb{Z}/2\mathbb{Z}$ has binary degree $1$. -/
@[grind =]
theorem binaryDegree_zmod_two : binaryDegree (ZMod 2) = 1 := by
  rw [binaryDegree_eq_finrank, Module.finrank_self]

/-- The Galois field $\mathrm{GF}(2^k)$ ($k > 0$) has binary degree $k$. -/
theorem binaryDegree_galoisField {k : ℕ} [Fact (0 < k)] :
    binaryDegree (GaloisField 2 k) = k := by
  rw [binaryDegree_eq_finrank]
  exact GaloisField.finrank 2 (Nat.ne_of_gt Fact.out)

end BinaryDegree

/-! ### 2. Characteristic-Two Absolute Trace and Quadratic Subtrace -/

section TraceAndSubtrace

private lemma sum_sq_char_two {ι F : Type*} [CommRing F] [CharP F 2] (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- Characteristic-$2$ absolute trace sum $\mathrm{Tr}_{2^t}(a) = \sum_{0 \le i < t} a^{2^i}$. -/
def absTrace {F : Type*} [CommRing F] (t : ℕ) (a : F) : F :=
  ∑ i ∈ Finset.range t, a ^ 2 ^ i

/-- Defining sum expansion of `FiniteField.absTrace`. -/
theorem absTrace_def {F : Type*} [CommRing F] (t : ℕ) (a : F) :
    absTrace t a = ∑ i ∈ Finset.range t, a ^ 2 ^ i := by rfl

/-- At `t = 0`, `FiniteField.absTrace 0 a` is `0`. -/
@[simp, grind =]
theorem absTrace_zero {F : Type*} [CommRing F] (a : F) : absTrace 0 a = 0 := by
  simp [absTrace_def]

/-- Inductive step for `FiniteField.absTrace` at `t + 1`. -/
theorem absTrace_succ {F : Type*} [CommRing F] (t : ℕ) (a : F) :
    absTrace (t + 1) a = absTrace t a + a ^ 2 ^ t := by
  simp [absTrace_def, Finset.sum_range_succ]

/-- At `a = 0`, `FiniteField.absTrace t 0` is `0`. -/
@[simp, grind =]
theorem absTrace_zero_arg {F : Type*} [CommRing F] (t : ℕ) : absTrace t (0 : F) = 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [absTrace_succ, ih, zero_add, zero_pow (pow_ne_zero t two_ne_zero)]

/-- At `a = 1`, `FiniteField.absTrace t 1` equals `(t : F)`. -/
@[simp, grind =]
theorem absTrace_one {F : Type*} [CommRing F] (t : ℕ) : absTrace t (1 : F) = (t : F) := by
  simp [absTrace_def]

/-- Additivity of `FiniteField.absTrace` in characteristic `2`. -/
theorem absTrace_add {F : Type*} [CommRing F] [CharP F 2] (t : ℕ) (a b : F) :
    absTrace t (a + b) = absTrace t a + absTrace t b := by
  simp only [absTrace_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact add_pow_char_pow a b 2 i

/-- Scalar homogeneity of `FiniteField.absTrace` with respect to `c` when `c ^ 2 = c`. -/
theorem absTrace_mul_of_sq_eq {F : Type*} [CommRing F] (t : ℕ) {c : F} (hc : c ^ 2 = c) (a : F) :
    absTrace t (c * a) = c * absTrace t a := by
  have hpow : ∀ i : ℕ, c ^ 2 ^ i = c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hc]
  simp only [absTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, hpow i]

/-- Commutation of `FiniteField.absTrace` with squaring in characteristic `2`. -/
theorem absTrace_sq_arg {F : Type*} [CommRing F] [CharP F 2] (t : ℕ) (a : F) :
    absTrace t (a ^ 2) = absTrace t a ^ 2 := by
  rw [absTrace_def, absTrace_def, sum_sq_char_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Frobenius idempotence of `FiniteField.absTrace` when `a ^ 2 ^ t = a` in characteristic `2`. -/
theorem absTrace_sq_eq_self {F : Type*} [CommRing F] [CharP F 2] {t : ℕ} {a : F}
    (ha : a ^ 2 ^ t = a) : absTrace t a ^ 2 = absTrace t a := by
  rcases t with _ | t
  · simp
  · rw [absTrace_def, sum_sq_char_two]
    have hpow : ∀ i ∈ Finset.range (t + 1), (a ^ 2 ^ i) ^ 2 = a ^ 2 ^ (i + 1) := by
      intro i _
      rw [← pow_mul, ← pow_succ]
    rw [Finset.sum_congr rfl hpow, Finset.sum_range_succ, ha]
    symm
    rw [Finset.sum_range_succ', pow_zero, pow_one]

/-- Over a finite field `F` of characteristic `2`, `absTrace (binaryDegree F) a` is idempotent. -/
theorem absTrace_binaryDegree_sq_eq_self {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) :
    absTrace (binaryDegree F) a ^ 2 = absTrace (binaryDegree F) a := by
  let _ := Fintype.ofFinite F
  apply absTrace_sq_eq_self
  rw [← card_eq_two_pow_binaryDegree]
  exact FiniteField.pow_card a

/-- Over a finite field `F` of characteristic `2`, `absTrace (binaryDegree F) a` equals `0` or
`1`. -/
theorem absTrace_binaryDegree_eq_zero_or_one {F : Type*} [Field F] [Finite F] [CharP F 2]
    (a : F) :
    absTrace (binaryDegree F) a = 0 ∨ absTrace (binaryDegree F) a = 1 := by
  have hsq := absTrace_binaryDegree_sq_eq_self a
  have hfac : absTrace (binaryDegree F) a * (absTrace (binaryDegree F) a - 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Bridge identifying `Algebra.trace (ZMod 2) F` inside `F` with
`absTrace (binaryDegree F)`. -/
theorem algebraMap_trace_zmod_two_eq_absTrace {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F a) = absTrace (binaryDegree F) a := by
  let _ := Fintype.ofFinite F
  rw [binaryDegree_eq_finrank, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod,
    absTrace_def]

/-- Characteristic-$2$ quadratic subtrace $\mathrm{S}_{2^t}(a) = \sum_{0 \le i < j < t}
a^{2^i + 2^j}$. -/
def subtrace {F : Type*} [CommRing F] (t : ℕ) (a : F) : F :=
  ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, a ^ (2 ^ i + 2 ^ j)

/-- Defining double-sum expansion of `FiniteField.subtrace`. -/
theorem subtrace_def {F : Type*} [CommRing F] (t : ℕ) (a : F) :
    subtrace t a = ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, a ^ (2 ^ i + 2 ^ j) := by rfl

/-- At `t = 0`, `FiniteField.subtrace 0 a` is `0`. -/
@[simp, grind =]
theorem subtrace_zero {F : Type*} [CommRing F] (a : F) : subtrace 0 a = 0 := by
  simp [subtrace_def]

/-- At `t = 1`, `FiniteField.subtrace 1 a` is `0`. -/
@[simp, grind =]
theorem subtrace_one {F : Type*} [CommRing F] (a : F) : subtrace 1 a = 0 := by
  simp [subtrace_def]

/-- Inductive step for `FiniteField.subtrace` at `t + 1`. -/
theorem subtrace_succ {F : Type*} [CommRing F] (t : ℕ) (a : F) :
    subtrace (t + 1) a = subtrace t a + absTrace t a * a ^ 2 ^ t := by
  rw [subtrace_def, Finset.sum_range_succ, ← subtrace_def, absTrace_def, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_add]

/-- At `a = 0`, `FiniteField.subtrace t 0` is `0`. -/
@[simp, grind =]
theorem subtrace_zero_arg {F : Type*} [CommRing F] (t : ℕ) : subtrace t (0 : F) = 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [subtrace_succ, ih, absTrace_zero_arg, zero_mul, add_zero]

/-- Frobenius idempotence of `FiniteField.subtrace` when `a ^ 2 ^ t = a` in characteristic `2`. -/
theorem subtrace_sq_eq_self {F : Type*} [CommRing F] [CharP F 2] {t : ℕ} {a : F}
    (ha : a ^ 2 ^ t = a) : subtrace t a ^ 2 = subtrace t a := by
  rcases t with _ | _ | t
  · simp
  · simp
  · rw [subtrace_def, Finset.sum_range_succ']
    have hzero_j : (∑ i ∈ Finset.range 0, a ^ (2 ^ i + 2 ^ 0)) = 0 := by simp
    rw [hzero_j, add_zero, sum_sq_char_two]
    have hterm : ∀ j ∈ Finset.range (t + 1),
        (∑ i ∈ Finset.range (j + 1), a ^ (2 ^ i + 2 ^ (j + 1))) ^ 2 =
          ∑ i ∈ Finset.range (j + 1), a ^ (2 ^ (i + 1) + 2 ^ (j + 2)) := by
      intro j _
      rw [sum_sq_char_two]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, add_mul, ← pow_succ, ← pow_succ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
    have hlast : (∑ i ∈ Finset.range (t + 1), a ^ (2 ^ (i + 1) + 2 ^ (t + 2))) =
        ∑ i ∈ Finset.range (t + 1), a ^ (2 ^ 0 + 2 ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, ha, pow_zero, mul_comm]
      symm
      rw [pow_add, pow_one]
    rw [hlast]
    have hmerge : (∑ x ∈ Finset.range t, ∑ i ∈ Finset.range (x + 1),
        a ^ (2 ^ (i + 1) + 2 ^ (x + 2))) +
        ∑ i ∈ Finset.range (t + 1), a ^ (2 ^ 0 + 2 ^ (i + 1)) =
        ∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (j + 1),
          a ^ (2 ^ i + 2 ^ (j + 1)) := by
      symm
      rw [Finset.sum_range_succ']
      have h0 : (∑ i ∈ Finset.range 1, a ^ (2 ^ i + 2 ^ 1)) = a ^ (2 ^ 0 + 2 ^ 1) := by simp
      rw [h0]
      have htail : ∀ j ∈ Finset.range t,
          (∑ i ∈ Finset.range (j + 2), a ^ (2 ^ i + 2 ^ (j + 2))) =
            a ^ (2 ^ 0 + 2 ^ (j + 2)) +
              ∑ i ∈ Finset.range (j + 1), a ^ (2 ^ (i + 1) + 2 ^ (j + 2)) := by
        intro j _
        rw [Finset.sum_range_succ', add_comm]
      rw [Finset.sum_congr rfl htail, Finset.sum_add_distrib, Finset.sum_range_succ' (n := t)
        (f := fun j ↦ a ^ (2 ^ 0 + 2 ^ (j + 1)))]
      ring
    rw [hmerge]

/-- Over a finite field `F` of characteristic `2`, `subtrace (binaryDegree F) a` is idempotent. -/
theorem subtrace_binaryDegree_sq_eq_self {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) :
    subtrace (binaryDegree F) a ^ 2 = subtrace (binaryDegree F) a := by
  let _ := Fintype.ofFinite F
  apply subtrace_sq_eq_self
  rw [← card_eq_two_pow_binaryDegree]
  exact FiniteField.pow_card a

/-- Over a finite field `F` of characteristic `2`, `subtrace (binaryDegree F) a` equals `0` or
`1`. -/
theorem subtrace_binaryDegree_eq_zero_or_one {F : Type*} [Field F] [Finite F] [CharP F 2]
    (a : F) :
    subtrace (binaryDegree F) a = 0 ∨ subtrace (binaryDegree F) a = 1 := by
  have hsq := subtrace_binaryDegree_sq_eq_self a
  have hfac : subtrace (binaryDegree F) a * (subtrace (binaryDegree F) a - 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end TraceAndSubtrace

/-! ### 3. Canonical Binary Additive Character and Binary Kloosterman Sums -/

section BinaryKloosterman

/-- Canonical binary additive character $x \mapsto (-1)^{\mathrm{Tr}_{F/\mathbb{F}_2}(x)}$ on a
finite field `F` of characteristic `2`, taking values in any commutative ring `R`. -/
noncomputable def binaryAddChar (F R : Type*) [Field F] [Finite F] [CharP F 2] [CommRing R] :
    AddChar F R where
  toFun x :=
    let _ := Classical.decEq F
    if absTrace (binaryDegree F) x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    let _ := Classical.decEq F
    dsimp only
    rw [absTrace_add]
    rcases absTrace_binaryDegree_eq_zero_or_one x with hx | hx <;>
      rcases absTrace_binaryDegree_eq_zero_or_one y with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have h2 : (1 : F) + 1 = 0 := by linear_combination CharP.cast_eq_zero F 2
      simp [hx, hy, h2]

/-- Defining formula for `FiniteField.binaryAddChar` in terms of `absTrace` and `binaryDegree`. -/
theorem binaryAddChar_def (F R : Type*) [Field F] [Finite F] [CharP F 2] [CommRing R] (x : F) :
    binaryAddChar F R x =
      (let _ := Classical.decEq F
       if absTrace (binaryDegree F) x = 0 then 1 else -1) := by rfl

/-- Evaluation of `FiniteField.binaryAddChar` in terms of `Algebra.trace (ZMod 2) F`. -/
@[simp, grind =]
theorem binaryAddChar_apply (F R : Type*) [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    [CommRing R] (x : F) :
    binaryAddChar F R x = if Algebra.trace (ZMod 2) F x = 0 then 1 else -1 := by
  rw [binaryAddChar_def]
  dsimp only
  refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [← algebraMap_trace_zmod_two_eq_absTrace, ← map_zero (algebraMap (ZMod 2) F),
    (FaithfulSMul.algebraMap_injective (ZMod 2) F).eq_iff]

/-- Frobenius invariance of `FiniteField.binaryAddChar`:
$\psi_F(x^2) = \psi_F(x)$ for every $x \in F$. -/
@[simp, grind =]
theorem binaryAddChar_sq (F R : Type*) [Field F] [Finite F] [CharP F 2] [CommRing R] (x : F) :
    binaryAddChar F R (x ^ 2) = binaryAddChar F R x := by
  rw [binaryAddChar_def, binaryAddChar_def]
  dsimp only
  rw [absTrace_sq_arg, absTrace_binaryDegree_sq_eq_self]

/-- The canonical binary additive character `binaryAddChar F R` is nontrivial whenever
`(2 : R) ≠ 0`. -/
theorem binaryAddChar_ne_one {F R : Type*} [Field F] [Finite F] [CharP F 2] [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    binaryAddChar F R ≠ 1 := by
  let _ := ZMod.algebra F 2
  have hnondeg : ∃ b : F, Algebra.trace (ZMod 2) F ((1 : F) * b) ≠ 0 := by
    have htr := (traceForm_nondegenerate (ZMod 2) F).1 (1 : F)
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    exact one_ne_zero (htr hf)
  rcases hnondeg with ⟨b, hb⟩
  rw [one_mul] at hb
  intro hchar
  have hval : binaryAddChar F R b = 1 := by rw [hchar]; rfl
  rw [binaryAddChar_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hval
  apply h2
  linear_combination -hval

/-- Along any extension $E / F$ of finite fields of characteristic $2$, `binaryAddChar E R`
factors through `Algebra.trace F E`. -/
theorem binaryAddChar_comp_trace {F E R : Type*} [Field F] [Finite F] [CharP F 2]
    [Field E] [Finite E] [CharP E 2] [Algebra F E] [CommRing R] (x : E) :
    binaryAddChar E R x = binaryAddChar F R (Algebra.trace F E x) := by
  let _ := ZMod.algebra F 2
  let _ := ZMod.algebra E 2
  have _ : IsScalarTower (ZMod 2) F E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rcases ZMod.intCast_surjective c with ⟨n, rfl⟩
    simp
  rw [binaryAddChar_apply, binaryAddChar_apply, Algebra.trace_trace]

/-- Binary Kloosterman sum
$\mathcal{K}_{2^m}(a) = 1 + \sum_{x \in F^\times} (-1)^{\mathrm{Tr}_{F/\mathbb{F}_2}(x^{-1} + a x)}$
over a finite field `F` of characteristic `2`, defined via `AddChar.kloostermanSum` without
requiring ambient `[DecidableEq F]` or `[Fintype Fˣ]` instances. -/
noncomputable def binaryKloostermanSum (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : F) :
    ℤ :=
  let _ := Classical.decEq F
  1 + AddChar.kloostermanSum (binaryAddChar F ℤ) a 1

/-- Bridge expressing `FiniteField.binaryKloostermanSum` in terms of `AddChar.kloostermanSum`
over any `Fintype Fˣ` instance. -/
theorem binaryKloostermanSum_eq_one_add_kloostermanSum (F : Type*) [Field F] [Fintype F]
    [Fintype Fˣ] [CharP F 2] (a : F) :
    binaryKloostermanSum F a = 1 + AddChar.kloostermanSum (binaryAddChar F ℤ) a 1 := by
  dsimp only [binaryKloostermanSum]
  congr 1
  exact congrArg (fun inst : Fintype Fˣ ↦
    @AddChar.kloostermanSum F ℤ _ inst _ (binaryAddChar F ℤ) a 1) (Subsingleton.elim _ _)

/-- Unit-sum expansion of `FiniteField.binaryKloostermanSum` in terms of `binaryAddChar`. -/
theorem binaryKloostermanSum_eq_one_add_sum_units (F : Type*) [Field F] [Fintype F]
    [Fintype Fˣ] [CharP F 2] (a : F) :
    binaryKloostermanSum F a =
      1 + ∑ x : Fˣ, binaryAddChar F ℤ ((x : F)⁻¹ + a * (x : F)) := by
  rw [binaryKloostermanSum_eq_one_add_kloostermanSum, AddChar.kloostermanSum_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [one_mul, Units.val_inv_eq_inv_val, add_comm (a * (x : F)) (x : F)⁻¹]

/-- Explicit finite-unit sum formula for `FiniteField.binaryKloostermanSum` via
`Algebra.trace (ZMod 2) F`. -/
theorem binaryKloostermanSum_def (F : Type*) [Field F] [Fintype F] [Fintype Fˣ] [CharP F 2]
    [Algebra (ZMod 2) F] (a : F) :
    binaryKloostermanSum F a =
      1 + ∑ x : Fˣ,
        if Algebra.trace (ZMod 2) F ((x : F)⁻¹ + a * (x : F)) = 0 then 1 else -1 := by
  rw [binaryKloostermanSum_eq_one_add_sum_units]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binaryAddChar_apply]

/-- Complex-valued bridge between `FiniteField.binaryKloostermanSum` and
`AddChar.kloostermanSum`. -/
theorem intCast_binaryKloostermanSum_eq_one_add_kloostermanSum (F : Type*) [Field F] [Fintype F]
    [Fintype Fˣ] [CharP F 2] (a : F) :
    (binaryKloostermanSum F a : ℂ) = 1 + AddChar.kloostermanSum (binaryAddChar F ℂ) a 1 := by
  let _ := ZMod.algebra F 2
  rw [binaryKloostermanSum_def, AddChar.kloostermanSum_def]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [one_mul, add_comm (a * (x : F)) (x : F)⁻¹, binaryAddChar_apply]

/-- At $a = 0$, the binary Kloosterman sum vanishes: $\mathcal{K}_{2^m}(0) = 0$. -/
@[simp, grind =]
theorem binaryKloostermanSum_zero (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    binaryKloostermanSum F 0 = 0 := by
  let _ := Classical.decEq F
  rw [binaryKloostermanSum_eq_one_add_kloostermanSum,
    AddChar.kloostermanSum_zero_left (binaryAddChar_ne_one (by decide : (2 : ℤ) ≠ 0))
      one_ne_zero,
    add_neg_cancel]

/-- Frobenius invariance of `FiniteField.binaryKloostermanSum`:
$\mathcal{K}_{2^m}(a^2) = \mathcal{K}_{2^m}(a)$. -/
@[simp, grind =]
theorem binaryKloostermanSum_sq (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : F) :
    binaryKloostermanSum F (a ^ 2) = binaryKloostermanSum F a := by
  let _ := Classical.decEq F
  rw [binaryKloostermanSum_eq_one_add_kloostermanSum,
    binaryKloostermanSum_eq_one_add_kloostermanSum]
  have hfrob := AddChar.kloostermanSum_pow_char (p := 2) (binaryAddChar_sq F ℤ) a 1
  rw [one_pow] at hfrob
  rw [hfrob]

private lemma map_absTrace {F E H : Type*} [CommRing F] [CommRing E] [FunLike H F E]
    [RingHomClass H F E] (f : H) (t : ℕ) (a : F) :
    f (absTrace t a) = absTrace t (f a) := by
  simp [absTrace_def]

private lemma binaryAddChar_ringEquiv {F E R : Type*} [Field F] [Finite F] [CharP F 2]
    [Field E] [Finite E] [CharP E 2] [CommRing R] (e : F ≃+* E) :
    (binaryAddChar E R).compAddMonoidHom e.toAddMonoidHom = binaryAddChar F R := by
  let _ := Classical.decEq F
  let _ := Classical.decEq E
  ext x
  rw [AddChar.compAddMonoidHom_apply, binaryAddChar_def, binaryAddChar_def]
  dsimp only
  refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdeg : binaryDegree E = binaryDegree F := (binaryDegree_ringEquiv e).symm
  change absTrace (binaryDegree E) (e x) = 0 ↔ absTrace (binaryDegree F) x = 0
  rw [hdeg, ← map_absTrace e, map_eq_zero_iff e e.injective]

/-- Invariance of `FiniteField.binaryKloostermanSum` under a ring isomorphism $e : F \simeq+* E$
between finite fields of characteristic $2$. -/
theorem binaryKloostermanSum_ringEquiv {F E : Type*} [Field F] [Fintype F] [CharP F 2]
    [Field E] [Fintype E] [CharP E 2] (e : F ≃+* E) (a : F) :
    binaryKloostermanSum E (e a) = binaryKloostermanSum F a := by
  let _ := Classical.decEq F
  let _ := Classical.decEq E
  rw [binaryKloostermanSum_eq_one_add_kloostermanSum,
    binaryKloostermanSum_eq_one_add_kloostermanSum]
  have h1 : e 1 = 1 := map_one e
  rw [← h1, ← AddChar.kloostermanSum_ringEquiv e (binaryAddChar E ℤ) a 1,
    binaryAddChar_ringEquiv e]

/-- Unit first moment $\sum_{u \in F^\times} \mathcal{K}_{2^m}(u) = |F|$ over a finite field `F`
of characteristic `2`. -/
theorem sum_units_binaryKloostermanSum (F : Type*) [Field F] [Fintype F] [Fintype Fˣ]
    [CharP F 2] :
    ∑ u : Fˣ, binaryKloostermanSum F (u : F) = Fintype.card F := by
  simp_rw [binaryKloostermanSum_eq_one_add_kloostermanSum]
  rw [Finset.sum_add_distrib]
  have hcomm : (∑ u : Fˣ, AddChar.kloostermanSum (binaryAddChar F ℤ) (u : F) 1) =
      ∑ u : Fˣ, AddChar.kloostermanSum (binaryAddChar F ℤ) 1 (u : F) :=
    Finset.sum_congr rfl fun u _ ↦ AddChar.kloostermanSum_comm _ _ _
  rw [hcomm,
    AddChar.sum_unit_kloostermanSum_right (binaryAddChar_ne_one (by decide : (2 : ℤ) ≠ 0))
      one_ne_zero]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-! ### 4. Modulo-Four Divisibility and Small-Degree Evaluations -/

private lemma even_card_of_fpf_involution {α : Type*} (s : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ s, τ x ∈ s) (hinv : ∀ x ∈ s, τ (τ x) = x) (hne : ∀ x ∈ s, τ x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hn; exact Even.zero
    · have hτx : τ x ∈ s := hmem x hx
      have hne_x : x ≠ τ x := (hne x hx).symm
      let s' : Finset α := (s.erase (τ x)).erase x
      have hx_er : x ∈ s.erase (τ x) := Finset.mem_erase.mpr ⟨hne_x, hx⟩
      have hcard' : s'.card + 2 = n := by
        rw [← hn]
        have h1 : (s.erase (τ x)).card + 1 = s.card := Finset.card_erase_add_one hτx
        have h2 : s'.card + 1 = (s.erase (τ x)).card := Finset.card_erase_add_one hx_er
        omega
      have hmem' : ∀ y ∈ s', τ y ∈ s' := by
        intro y hy
        have hy1 : y ≠ x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ s.erase (τ x) := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ τ x := (Finset.mem_erase.mp hy2).1
        have hys : y ∈ s := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hys⟩⟩
        · intro h
          apply hy3
          rw [← h, hinv y hys]
        · intro h
          apply hy1
          have h' := congrArg τ h
          rwa [hinv y hys, hinv x hx] at h'
      have hsub : ∀ y ∈ s', y ∈ s := fun y hy ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have heven' : Even s'.card :=
        ih s'.card (by omega) s' (fun y hy ↦ hmem' y hy)
          (fun y hy ↦ hinv y (hsub y hy)) (fun y hy ↦ hne y (hsub y hy)) rfl
      rw [← hcard']
      exact heven'.add (by decide : Even 2)

/-- For every finite field `F` of characteristic `2` with `[F : 𝔽₂] ≥ 2` and every `a ≠ 0` in
`F`, the binary Kloosterman sum `binaryKloostermanSum F a` is divisible by `4`. -/
theorem four_dvd_binaryKloostermanSum {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 2 ≤ binaryDegree F) {a : F} (ha : a ≠ 0) :
    (4 : ℤ) ∣ binaryKloostermanSum F a := by
  let _ := Classical.decEq F
  let ua : Fˣ := Units.mk0 a ha
  let τ : Fˣ → Fˣ := fun x ↦ (ua * x)⁻¹
  let g : Fˣ → ℤ := fun x ↦ binaryAddChar F ℤ ((x : F)⁻¹ + a * (x : F))
  let S : Finset Fˣ := Finset.univ.filter fun x ↦ g x = -1
  have hg_or : ∀ x : Fˣ, g x = 1 ∨ g x = -1 := by
    intro x
    dsimp only [g]
    rw [binaryAddChar_def]
    dsimp only
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsum_diff : ∑ x : Fˣ, (1 - g x) = 2 * (S.card : ℤ) := by
    have hterm : ∀ x ∈ (Finset.univ : Finset Fˣ),
        (1 - g x) = if x ∈ S then (2 : ℤ) else 0 := by
      intro x _
      rcases hg_or x with hx | hx <;> simp [S, hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hsum_eq : binaryKloostermanSum F a = (Fintype.card F : ℤ) - 2 * (S.card : ℤ) := by
    rw [binaryKloostermanSum_eq_one_add_sum_units]
    change 1 + ∑ x : Fˣ, g x = (Fintype.card F : ℤ) - 2 * (S.card : ℤ)
    have hsplit : ∑ x : Fˣ, (1 - g x) = (Fintype.card Fˣ : ℤ) - ∑ x : Fˣ, g x := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_u : (Fintype.card Fˣ : ℤ) + 1 = (Fintype.card F : ℤ) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
      have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
      omega
    linarith
  have hτ_inv : ∀ x : Fˣ, τ (τ x) = x := by
    intro x
    dsimp only [τ]
    ext
    simp [ua, mul_comm, mul_left_comm]
  have hg_τ : ∀ x : Fˣ, g (τ x) = g x := by
    intro x
    dsimp only [g, τ]
    congr 1
    have hval : (((ua * x)⁻¹ : Fˣ) : F) = a⁻¹ * (x : F)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, mul_inv]
    rw [hval, mul_inv, inv_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_comm]
  have hτ_fpf : ∀ x ∈ S, τ x ≠ x := by
    intro x hx hfix
    have hxS : g x = -1 := (Finset.mem_filter.mp hx).2
    have hux : ua * x = x⁻¹ := by
      have h1 := congrArg Inv.inv hfix
      dsimp only [τ] at h1
      rwa [inv_inv] at h1
    have hval : a * (x : F) = (x : F)⁻¹ := by
      have h2 := congrArg Units.val hux
      simpa [ua] using h2
    have hadd : (x : F)⁻¹ + a * (x : F) = 0 := by
      rw [hval]
      have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination (x : F)⁻¹ * hchar
    have hg1 : g x = 1 := by
      dsimp only [g]
      rw [hadd, AddChar.map_zero_eq_one]
    omega
  have heven : Even S.card :=
    even_card_of_fpf_involution S τ
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hg_τ, (Finset.mem_filter.mp hx).2]⟩)
      (fun x _ ↦ hτ_inv x) hτ_fpf
  rcases heven with ⟨k, hk⟩
  have hcard4 : (4 : ℤ) ∣ (Fintype.card F : ℤ) := by
    rw [card_eq_two_pow_binaryDegree]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    rw [hd, pow_add]
    push_cast
    exact ⟨(2 : ℤ) ^ d, by ring⟩
  have hS4 : (4 : ℤ) ∣ 2 * (S.card : ℤ) := by
    rw [hk]
    push_cast
    exact ⟨(k : ℤ), by ring⟩
  rw [hsum_eq]
  exact dvd_sub hcard4 hS4

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\mathcal{K}_2(1) = 2$. -/
@[simp, grind =]
theorem binaryKloostermanSum_zmod_two_one :
    binaryKloostermanSum (ZMod 2) 1 = 2 := by
  rw [binaryKloostermanSum_def]
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
  rw [huniv, Finset.sum_singleton]
  have h0 : ((1 : (ZMod 2)ˣ) : ZMod 2)⁻¹ + 1 * ((1 : (ZMod 2)ˣ) : ZMod 2) = 0 := by
    rw [Units.val_one, inv_one, one_mul]
    decide
  rw [h0, map_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  norm_num

/-- Sharpness of `2 ≤ binaryDegree F` in `FiniteField.four_dvd_binaryKloostermanSum`: at
$F = \mathbb{Z}/2\mathbb{Z}$ ($[F : \mathbb{F}_2] = 1$), $\mathcal{K}_2(1) = 2$ is not
divisible by $4$. -/
theorem not_four_dvd_binaryKloostermanSum_zmod_two_one :
    ¬ (4 : ℤ) ∣ binaryKloostermanSum (ZMod 2) 1 := by
  rw [binaryKloostermanSum_zmod_two_one]
  decide

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] = 2` ($|F| = 4$),
$\mathcal{K}_4(1) = 4$. -/
theorem binaryKloostermanSum_one_of_binaryDegree_eq_two {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hm : binaryDegree F = 2) :
    binaryKloostermanSum F 1 = 4 := by
  let _ := Classical.decEq F
  rw [binaryKloostermanSum_eq_one_add_sum_units]
  have hcard : Fintype.card F = 4 := by
    rw [card_eq_two_pow_binaryDegree, hm]
    norm_num
  have hcard_u : Fintype.card Fˣ = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hterm : ∀ x ∈ (Finset.univ : Finset Fˣ),
      binaryAddChar F ℤ ((x : F)⁻¹ + 1 * (x : F)) = 1 := by
    intro x _
    rw [one_mul, binaryAddChar_def]
    dsimp only
    suffices htr0 : absTrace (binaryDegree F) ((x : F)⁻¹ + (x : F)) = 0 by
      exact ite_eq_left_iff.mpr fun h ↦ absurd htr0 h
    by_cases hx1 : x = 1
    · subst hx1
      have h0 : ((1 : Fˣ) : F)⁻¹ + ((1 : Fˣ) : F) = 0 := by
        simp only [Units.val_one, inv_one]
        linear_combination hchar
      rw [h0, absTrace_zero_arg]
    · have hx_val_ne : (x : F) ≠ 1 := fun h ↦ hx1 (Units.ext h)
      have hpow3 : x ^ 3 = 1 := by
        rw [← hcard_u]
        exact pow_card_eq_one
      have hpow3_val : (x : F) ^ 3 = 1 := by
        simpa using congrArg Units.val hpow3
      have hfac : ((x : F) - 1) * ((x : F) ^ 2 + (x : F) + 1) = 0 := by
        linear_combination hpow3_val
      have hquad : (x : F) ^ 2 + (x : F) + 1 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx_val_ne)
      have hsum1 : (x : F)⁻¹ + (x : F) = 1 := by
        have hmul := congrArg ((x : F)⁻¹ * ·) hquad
        simp only [mul_zero] at hmul
        have hrew : (x : F)⁻¹ * ((x : F) ^ 2 + (x : F) + 1) = (x : F) + 1 + (x : F)⁻¹ := by
          calc
            (x : F)⁻¹ * ((x : F) ^ 2 + (x : F) + 1)
                = (x : F)⁻¹ * (x : F) * (x : F) + (x : F)⁻¹ * (x : F) + (x : F)⁻¹ := by ring
            _ = (x : F) + 1 + (x : F)⁻¹ := by
              rw [inv_mul_cancel₀ x.ne_zero, one_mul]
        rw [hrew] at hmul
        linear_combination hmul - hchar
      rw [hsum1, hm, absTrace_one]
      exact hchar
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, hcard_u]
  norm_num

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] = 2` ($|F| = 4$),
$\mathcal{K}_4(a) = 0$ for every $a \in F \setminus \{0, 1\}$. -/
theorem binaryKloostermanSum_eq_zero_of_binaryDegree_eq_two {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hm : binaryDegree F = 2) {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    binaryKloostermanSum F a = 0 := by
  let _ := Classical.decEq F
  have hcard : Fintype.card F = 4 := by
    rw [card_eq_two_pow_binaryDegree, hm]
    norm_num
  have hcard_u : Fintype.card Fˣ = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  let ua : Fˣ := Units.mk0 a ha0
  have hua1 : ua ≠ 1 := fun h ↦ ha1 (by simpa [ua] using congrArg Units.val h)
  have hpow3 : ua ^ 3 = 1 := by
    rw [← hcard_u]
    exact pow_card_eq_one
  have hua2_ne_one : ua ^ 2 ≠ 1 := by
    intro h2
    apply hua1
    calc
      ua = ua ^ 3 * (ua ^ 2)⁻¹ := by group
      _ = 1 := by rw [hpow3, h2, inv_one, mul_one]
  have hua2_ne_ua : ua ^ 2 ≠ ua := by
    intro h2
    apply hua1
    exact mul_left_cancel (a := ua) (by simpa [sq] using h2)
  let T : Finset Fˣ := {1, ua, ua ^ 2}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hua2_ne_ua.symm]
    · simp [hua1.symm, hua2_ne_one.symm]
  have hT_univ : T = Finset.univ :=
    Finset.eq_univ_of_card T (hT_card.trans hcard_u.symm)
  have hmom := sum_units_binaryKloostermanSum F
  rw [hcard, ← hT_univ] at hmom
  have hsumT : ∑ u ∈ T, binaryKloostermanSum F (u : F) =
      binaryKloostermanSum F 1 + binaryKloostermanSum F a +
        binaryKloostermanSum F (a ^ 2) := by
    simp only [T]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hua_val : (ua : F) = a := rfl
      rw [Units.val_one, Units.val_pow_eq_pow_val, hua_val]
      ring
    · simp [hua2_ne_ua.symm]
    · simp [hua1.symm, hua2_ne_one.symm]
  rw [hsumT, binaryKloostermanSum_one_of_binaryDegree_eq_two hm, binaryKloostermanSum_sq] at hmom
  omega

end BinaryKloosterman

end FiniteField
