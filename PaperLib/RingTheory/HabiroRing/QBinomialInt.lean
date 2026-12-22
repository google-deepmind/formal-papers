module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.RingTheory.HabiroRing.QMultinomial
public import Mathlib.Data.Int.Interval

/-!
# Integer-Indexed Gaussian $q$-Binomial Coefficients and Positivity

This module extends characteristic-free Gaussian $q$-binomial coefficients $\binom{n}{k}_q$ from
$\mathbb{N} \times \mathbb{N}$ to $\mathbb{Z} \times \mathbb{Z}$ by zero-padding outside
$0 \le v \le u$, introduces integer-indexed trinomial factor products
$\binom{L}{m}_q \binom{L - m}{n}_q$, establishes coefficient nonnegativity in $R[X]$ via
`Polynomial.HasNonnegCoeffs`, and proves three core algebraic identities over any commutative ring
without inverting $q$ or $1 - q$: Prodinger's two-step recurrence, the finite Cauchy $q$-binomial
theorem, and Burge's $v = 1$ alternating identity.

## Main declarations

- `QAnalogue.qBinomZ`, `QAnalogue.polyQBinomZ`: integer-indexed Gaussian $q$-binomial coefficients
  $\binom{u}{v}_q$ over any semiring and their universal polynomial lift $\binom{u}{v}_X \in R[X]$.
- `QAnalogue.qTrinomPair`, `QAnalogue.polyQTrinomPair`: integer-indexed trinomial factor products
  $\binom{L}{m}_q \binom{L - m}{n}_q$ and their polynomial lift in $R[X]$.
- `QAnalogue.qBinomZ_sub_self`, `QAnalogue.qBinomZ_recurrence`,
  `QAnalogue.qBinomZ_recurrence_dual`, `QAnalogue.qTrinomPair_natCast_eq_qMultinom`:
  unconditional symmetry, $q$-Pascal recurrences for $(u, v) \ne (0, 0)$, and multinomial
  matching.
- `QAnalogue.hasNonnegCoeffs_polyQInt`, `QAnalogue.hasNonnegCoeffs_polyQFactorial`,
  `QAnalogue.hasNonnegCoeffs_polyQBinom`, `QAnalogue.hasNonnegCoeffs_polyQBinomZ`,
  `QAnalogue.hasNonnegCoeffs_polyQMultinom`, `QAnalogue.hasNonnegCoeffs_polyQTrinomPair`,
  `QAnalogue.hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs`,
  `QAnalogue.hasNonnegCoeffs_qBinomZ_X_pow`: polynomial coefficient nonnegativity.
- `QAnalogue.prodinger_recurrence`, `QAnalogue.sum_qBinom_mul_pow_choose_two`,
  `QAnalogue.qPochhammer_sq_sq_eq_mul_neg`,
  `QAnalogue.sum_neg_one_pow_mul_qBinomZ_sq_eq_qBinomZ_sq`:
  Prodinger's recurrence, the finite Cauchy $q$-binomial theorem, the $q$-Pochhammer duplication
  identity, and Burge's $v = 1$ alternating sum identity over any commutative ring.

## References

* Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related
  positivity results*, arXiv:2111.13994 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section QBinomZSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The integer-indexed Gaussian $q$-binomial coefficient $\binom{u}{v}_q \in A$ in a semiring
`A`, equal to $\binom{|u|}{|v|}_q$ when $0 \le v \le u$ and $0$ otherwise. -/
def qBinomZ (q : A) (u v : ℤ) : A :=
  if 0 ≤ u ∧ 0 ≤ v ∧ v ≤ u then qBinom q u.natAbs v.natAbs else 0

/-- Explicit unfolding of `QAnalogue.qBinomZ` in a semiring `A`. -/
lemma qBinomZ_def (q : A) (u v : ℤ) :
    qBinomZ q u v = if 0 ≤ u ∧ 0 ≤ v ∧ v ≤ u then qBinom q u.natAbs v.natAbs else 0 := rfl

/-- The integer-indexed trinomial pair product $\binom{L}{m}_q \binom{L - m}{n}_q$ in a semiring
`A`. -/
def qTrinomPair (q : A) (L m n : ℤ) : A := qBinomZ q L m * qBinomZ q (L - m) n

/-- Explicit unfolding of `QAnalogue.qTrinomPair` in terms of `QAnalogue.qBinomZ`. -/
lemma qTrinomPair_def (q : A) (L m n : ℤ) :
    qTrinomPair q L m n = qBinomZ q L m * qBinomZ q (L - m) n := rfl

/-- On natural numbers, `QAnalogue.qBinomZ` coincides unconditionally with `QAnalogue.qBinom`. -/
@[simp, grind =] lemma qBinomZ_natCast (q : A) (n k : ℕ) :
    qBinomZ q (n : ℤ) (k : ℤ) = qBinom q n k := by
  rw [qBinomZ_def]
  split_ifs with h
  · rfl
  · exact (qBinom_eq_zero_of_lt q (by omega : n < k)).symm

/-- Vanishing of `QAnalogue.qBinomZ` when the upper index is negative. -/
@[simp, grind =] lemma qBinomZ_of_neg_left (q : A) {u : ℤ} (hu : u < 0) (v : ℤ) :
    qBinomZ q u v = 0 := by
  rw [qBinomZ_def]; split_ifs <;> first | omega | rfl

/-- Vanishing of `QAnalogue.qBinomZ` when the lower index is negative. -/
@[simp, grind =] lemma qBinomZ_of_neg_right (q : A) (u : ℤ) {v : ℤ} (hv : v < 0) :
    qBinomZ q u v = 0 := by
  rw [qBinomZ_def]; split_ifs <;> first | omega | rfl

/-- Vanishing of `QAnalogue.qBinomZ` when the lower index exceeds the upper index. -/
@[simp, grind =] lemma qBinomZ_of_lt (q : A) {u v : ℤ} (h : u < v) :
    qBinomZ q u v = 0 := by
  rw [qBinomZ_def]; split_ifs <;> first | omega | rfl

/-- Top-zero evaluation $\binom{0}{v}_q = \delta_{v, 0}$ for integer $v$ in a semiring `A`. -/
@[simp, grind =] lemma qBinomZ_zero_left (q : A) (v : ℤ) :
    qBinomZ q 0 v = if v = 0 then 1 else 0 := by
  rw [qBinomZ_def]
  split_ifs with h hv
  · subst hv; simp
  · omega
  · omega
  · rfl

/-- Bottom-zero evaluation $\binom{u}{0}_q = 1$ for $0 \le u$ in a semiring `A`. -/
@[simp, grind =] lemma qBinomZ_zero_right (q : A) {u : ℤ} (hu : 0 ≤ u) :
    qBinomZ q u 0 = 1 := by
  rw [qBinomZ_def]; split_ifs <;> first | simp | omega

/-- Diagonal evaluation $\binom{u}{u}_q = 1$ for $0 \le u$ in a semiring `A`. -/
@[simp, grind =] lemma qBinomZ_self (q : A) {u : ℤ} (hu : 0 ≤ u) :
    qBinomZ q u u = 1 := by
  rw [qBinomZ_def]; split_ifs <;> first | simp | omega

/-- Lower-one evaluation $\binom{u}{1}_q = [|u|]_q$ for $0 \le u$ in a semiring `A`. -/
@[simp, grind =] lemma qBinomZ_one_right (q : A) {u : ℤ} (hu : 0 ≤ u) :
    qBinomZ q u 1 = qInt q u.natAbs := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rw [qBinomZ_def]
    split_ifs with h
    · simp
    · omega

/-- Specialization at $q = 1$ in a semiring `A`:
$\binom{u}{v}_1 = \binom{|u|}{|v|}$ when $0 \le u, v$ and $0$ otherwise. -/
@[simp, grind =] lemma qBinomZ_one_left (u v : ℤ) :
    qBinomZ (1 : A) u v =
      if 0 ≤ u ∧ 0 ≤ v then (Nat.choose u.natAbs v.natAbs : A) else 0 := by
  rw [qBinomZ_def]
  split_ifs with h1 h2
  · rw [qBinom_one_left]
  · exfalso
    exact h2 ⟨h1.1, h1.2.1⟩
  · have hlt : u.natAbs < v.natAbs := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · rfl

/-- Unconditional symmetry $\binom{u}{u - v}_q = \binom{u}{v}_q$ for all $u, v \in \mathbb{Z}$
in any semiring `A`. -/
theorem qBinomZ_sub_self (q : A) (u v : ℤ) : qBinomZ q u (u - v) = qBinomZ q u v := by
  rw [qBinomZ_def, qBinomZ_def]
  split_ifs with h1 h2
  · have hle : v.natAbs ≤ u.natAbs := by omega
    have hsub : (u - v).natAbs = u.natAbs - v.natAbs := by omega
    rw [hsub, qBinom_sub_self q hle]
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Every ring homomorphism between semirings preserves `QAnalogue.qBinomZ`. -/
lemma map_qBinomZ (f : A →+* B) (q : A) (u v : ℤ) :
    f (qBinomZ q u v) = qBinomZ (f q) u v := by
  rw [qBinomZ_def, qBinomZ_def]
  split_ifs
  · exact map_qBinom f q u.natAbs v.natAbs
  · exact map_zero f

/-- Every ring homomorphism between semirings preserves `QAnalogue.qTrinomPair`. -/
lemma map_qTrinomPair (f : A →+* B) (q : A) (L m n : ℤ) :
    f (qTrinomPair q L m n) = qTrinomPair (f q) L m n := by
  simp [qTrinomPair_def, map_qBinomZ]

/-- Multivariable compatibility: when $m + n \le L$ in $\mathbb{N}$, `QAnalogue.qTrinomPair`
equals the three-part $q$-multinomial $\binom{L}{m, n, L - m - n}_q$ in any semiring `A`. -/
theorem qTrinomPair_natCast_eq_qMultinom (q : A) {L m n : ℕ} (h : m + n ≤ L) :
    qTrinomPair q (L : ℤ) (m : ℤ) (n : ℤ) = qMultinom q [m, n, L - m - n] := by
  have hsub : (L : ℤ) - (m : ℤ) = ((L - m : ℕ) : ℤ) := by omega
  rw [qTrinomPair_def, qBinomZ_natCast, hsub, qBinomZ_natCast, qMultinom_cons, qMultinom_pair]
  have hs1 : m + [n, L - m - n].sum = L := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  have hs2 : n + (L - m - n) = L - m := by omega
  rw [hs1, hs2]

/-- Primary integer-indexed $q$-Pascal recurrence in any semiring `A`: for $(u, v) \ne (0, 0)$,
$\binom{u}{v}_q = q^{|v|} \binom{u - 1}{v}_q + \binom{u - 1}{v - 1}_q$. -/
theorem qBinomZ_recurrence (q : A) {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    qBinomZ q u v = q ^ v.natAbs * qBinomZ q (u - 1) v + qBinomZ q (u - 1) (v - 1) := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · rw [qBinomZ_of_neg_left q hu_neg, qBinomZ_of_neg_left q (by omega),
      qBinomZ_of_neg_left q (by omega), mul_zero, add_zero]
  · have hv : v ≠ 0 := h.resolve_left (not_not.mpr rfl)
    rw [qBinomZ_zero_left]
    split_ifs with hv0
    · exact absurd hv0 hv
    · rw [qBinomZ_of_neg_left q (by omega), qBinomZ_of_neg_left q (by omega), mul_zero, add_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u - 1)
    rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
    · rw [qBinomZ_of_neg_right q u hv_neg, qBinomZ_of_neg_right q (u - 1) hv_neg,
        qBinomZ_of_neg_right q (u - 1) (by omega), mul_zero, add_zero]
    · rw [qBinomZ_zero_right q (by omega), qBinomZ_zero_right q (by omega),
        qBinomZ_of_neg_right q (u - 1) (by omega), Int.natAbs_zero, pow_zero, mul_one, add_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ v - 1)
      rw [show u - 1 = (n : ℤ) by omega, show v - 1 = (k : ℤ) by omega,
        show u = ((n + 1 : ℕ) : ℤ) by omega, show v = ((k + 1 : ℕ) : ℤ) by omega,
        qBinomZ_natCast, qBinomZ_natCast, qBinomZ_natCast, Int.natAbs_natCast, qBinom_succ_succ]

/-- Dual integer-indexed $q$-Pascal recurrence in any semiring `A`: for $(u, v) \ne (0, 0)$,
$\binom{u}{v}_q = \binom{u - 1}{v}_q + q^{|u - v|} \binom{u - 1}{v - 1}_q$. -/
theorem qBinomZ_recurrence_dual (q : A) {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    qBinomZ q u v = qBinomZ q (u - 1) v + q ^ (u - v).natAbs * qBinomZ q (u - 1) (v - 1) := by
  rw [← qBinomZ_sub_self q u v, qBinomZ_recurrence q (by omega), add_comm,
    ← qBinomZ_sub_self q (u - 1) (u - v), ← qBinomZ_sub_self q (u - 1) v,
    show u - 1 - (u - v) = v - 1 by omega, show u - 1 - v = u - v - 1 by omega]

/-- Positive-upper-index specialization of `QAnalogue.qBinomZ_recurrence` for $0 < u$. -/
theorem qBinomZ_recurrence_of_pos (q : A) {u : ℤ} (hu : 0 < u) (v : ℤ) :
    qBinomZ q u v = q ^ v.natAbs * qBinomZ q (u - 1) v + qBinomZ q (u - 1) (v - 1) :=
  qBinomZ_recurrence q (Or.inl hu.ne')

/-- Positive-upper-index specialization of `QAnalogue.qBinomZ_recurrence_dual` for $0 < u$. -/
theorem qBinomZ_recurrence_dual_of_pos (q : A) {u : ℤ} (hu : 0 < u) (v : ℤ) :
    qBinomZ q u v = qBinomZ q (u - 1) v + q ^ (u - v).natAbs * qBinomZ q (u - 1) (v - 1) :=
  qBinomZ_recurrence_dual q (Or.inl hu.ne')

end QBinomZSemiring

section PolyQBinomZ
open scoped Polynomial

variable (R : Type*) [Semiring R]

/-- The universal integer-indexed Gaussian $q$-binomial polynomial $\binom{u}{v}_X \in R[X]$ over
a semiring `R`. -/
noncomputable def polyQBinomZ (u v : ℤ) : R[X] := qBinomZ (Polynomial.X : R[X]) u v

/-- Explicit unfolding of `QAnalogue.polyQBinomZ` in terms of `QAnalogue.qBinomZ`. -/
lemma polyQBinomZ_def (u v : ℤ) :
    polyQBinomZ R u v = qBinomZ (Polynomial.X : R[X]) u v := rfl

/-- The universal integer-indexed trinomial pair polynomial
$\binom{L}{m}_X \binom{L - m}{n}_X \in R[X]$ over a semiring `R`. -/
noncomputable def polyQTrinomPair (L m n : ℤ) : R[X] :=
  qTrinomPair (Polynomial.X : R[X]) L m n

/-- Explicit unfolding of `QAnalogue.polyQTrinomPair` in terms of `QAnalogue.qTrinomPair`. -/
lemma polyQTrinomPair_def (L m n : ℤ) :
    polyQTrinomPair R L m n = qTrinomPair (Polynomial.X : R[X]) L m n := rfl

/-- On natural numbers, `QAnalogue.polyQBinomZ` reduces to `QAnalogue.polyQBinom`. -/
@[simp, grind =] lemma polyQBinomZ_natCast (n k : ℕ) :
    polyQBinomZ R (n : ℤ) (k : ℤ) = polyQBinom R n k :=
  qBinomZ_natCast _ n k

end PolyQBinomZ

section EvalMapPolyQBinomZ
open scoped Polynomial

/-- Evaluating `QAnalogue.polyQBinomZ` at $q \in R$ recovers `QAnalogue.qBinomZ` over a
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQBinomZ {R : Type*} [CommSemiring R] (q : R) (u v : ℤ) :
    (polyQBinomZ R u v).eval q = qBinomZ q u v := by
  simpa [polyQBinomZ_def] using map_qBinomZ (Polynomial.evalRingHom q) (Polynomial.X : R[X]) u v

/-- Mapping `QAnalogue.polyQBinomZ` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQBinomZ` over `S`. -/
@[simp, grind =]
lemma map_polyQBinomZ {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (u v : ℤ) :
    (polyQBinomZ R u v).map f = polyQBinomZ S u v := by
  simpa [polyQBinomZ_def] using map_qBinomZ (Polynomial.mapRingHom f) (Polynomial.X : R[X]) u v

/-- Algebra evaluation of `QAnalogue.polyQBinomZ` at $q \in A$ recovers `QAnalogue.qBinomZ` for
any `R`-algebra `A`. -/
@[simp, grind =]
lemma aeval_polyQBinomZ {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (u v : ℤ) :
    Polynomial.aeval q (polyQBinomZ R u v) = qBinomZ q u v := by
  simpa [polyQBinomZ_def] using
    map_qBinomZ (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) u v

/-- Evaluating `QAnalogue.polyQTrinomPair` at $q \in R$ recovers `QAnalogue.qTrinomPair` over a
commutative semiring `R`. -/
@[simp, grind =]
lemma eval_polyQTrinomPair {R : Type*} [CommSemiring R] (q : R) (L m n : ℤ) :
    (polyQTrinomPair R L m n).eval q = qTrinomPair q L m n := by
  simpa [polyQTrinomPair_def] using
    map_qTrinomPair (Polynomial.evalRingHom q) (Polynomial.X : R[X]) L m n

/-- Mapping `QAnalogue.polyQTrinomPair` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQTrinomPair` over `S`. -/
@[simp, grind =]
lemma map_polyQTrinomPair {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L m n : ℤ) :
    (polyQTrinomPair R L m n).map f = polyQTrinomPair S L m n := by
  simpa [polyQTrinomPair_def] using
    map_qTrinomPair (Polynomial.mapRingHom f) (Polynomial.X : R[X]) L m n

/-- Algebra evaluation of `QAnalogue.polyQTrinomPair` at $q \in A$ recovers `QAnalogue.qTrinomPair`
for any `R`-algebra `A`. -/
@[simp, grind =]
lemma aeval_polyQTrinomPair {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (L m n : ℤ) :
    Polynomial.aeval q (polyQTrinomPair R L m n) = qTrinomPair q L m n := by
  simpa [polyQTrinomPair_def] using
    map_qTrinomPair (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) L m n

/-- Substituting a polynomial $p \in R[X]$ into `QAnalogue.polyQBinomZ` recovers
`QAnalogue.qBinomZ p` over a commutative semiring `R`. -/
lemma polyQBinomZ_comp {R : Type*} [CommSemiring R] (p : R[X]) (u v : ℤ) :
    (polyQBinomZ R u v).comp p = qBinomZ p u v := by
  simpa [polyQBinomZ_def, Polynomial.comp] using
    map_qBinomZ (Polynomial.eval₂RingHom Polynomial.C p) (Polynomial.X : R[X]) u v

/-- Substituting $X^m$ into `QAnalogue.polyQBinomZ` recovers `QAnalogue.qBinomZ (X ^ m)` over a
commutative semiring `R`. -/
lemma polyQBinomZ_comp_X_pow (R : Type*) [CommSemiring R] (m : ℕ) (u v : ℤ) :
    (polyQBinomZ R u v).comp (Polynomial.X ^ m) = qBinomZ (Polynomial.X ^ m) u v :=
  polyQBinomZ_comp (Polynomial.X ^ m : R[X]) u v

end EvalMapPolyQBinomZ

section CoefficientNonnegativity
open scoped Polynomial

/-- Every universal polynomial $q$-integer $[n]_X \in R[X]$ has nonnegative coefficients over any
ordered semiring `R` with $0 \le 1$. -/
theorem hasNonnegCoeffs_polyQInt (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] (n : ℕ) : (polyQInt R n).HasNonnegCoeffs := by
  rw [polyQInt_def, qInt_def]
  exact Polynomial.HasNonnegCoeffs.sum _ fun i _ ↦ Polynomial.hasNonnegCoeffs_X_pow i

/-- Every universal polynomial $q$-factorial $[n]_X! \in R[X]$ has nonnegative coefficients over
any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQFactorial (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) : (polyQFactorial R n).HasNonnegCoeffs := by
  induction n with
  | zero => rw [polyQFactorial_zero]; exact Polynomial.hasNonnegCoeffs_one
  | succ n ih => rw [polyQFactorial_succ]; exact ih.mul (hasNonnegCoeffs_polyQInt R (n + 1))

/-- If $f \in R[X]$ has nonnegative coefficients over an ordered semiring `R`, then
$\binom{n}{k}_f$ also has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qBinom_of_hasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {f : R[X]} (hf : f.HasNonnegCoeffs) (n k : ℕ) :
    (qBinom f n k).HasNonnegCoeffs := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [qBinom_zero_right]; exact Polynomial.hasNonnegCoeffs_one
    | succ k => rw [qBinom_zero_left_succ]; exact Polynomial.hasNonnegCoeffs_zero
  | succ n ih =>
    cases k with
    | zero => rw [qBinom_zero_right]; exact Polynomial.hasNonnegCoeffs_one
    | succ k => rw [qBinom_succ_succ]; exact ((hf.pow (k + 1)).mul (ih (k + 1))).add (ih k)

/-- Every universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in R[X]$ has nonnegative
coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQBinom (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n k : ℕ) : (polyQBinom R n k).HasNonnegCoeffs := by
  rw [polyQBinom_def]
  exact hasNonnegCoeffs_qBinom_of_hasNonnegCoeffs Polynomial.hasNonnegCoeffs_X n k

/-- If $f \in R[X]$ has nonnegative coefficients over an ordered semiring `R`, then the
integer-indexed $q$-binomial $\binom{u}{v}_f$ also has nonnegative coefficients. -/
theorem hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {f : R[X]} (hf : f.HasNonnegCoeffs) (u v : ℤ) :
    (qBinomZ f u v).HasNonnegCoeffs := by
  rw [qBinomZ_def]; split_ifs
  · exact hasNonnegCoeffs_qBinom_of_hasNonnegCoeffs hf u.natAbs v.natAbs
  · exact Polynomial.hasNonnegCoeffs_zero

/-- Every universal integer-indexed Gaussian $q$-binomial polynomial $\binom{u}{v}_X \in R[X]$
has nonnegative coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQBinomZ (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (u v : ℤ) : (polyQBinomZ R u v).HasNonnegCoeffs := by
  rw [polyQBinomZ_def]
  exact hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs Polynomial.hasNonnegCoeffs_X u v

/-- For every $m \in \mathbb{N}$ and $u, v \in \mathbb{Z}$, the substituted polynomial
$\binom{u}{v}_{X^m} \in R[X]$ has nonnegative coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_qBinomZ_X_pow (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (m : ℕ) (u v : ℤ) : (qBinomZ (Polynomial.X ^ m : R[X]) u v).HasNonnegCoeffs :=
  hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs (Polynomial.hasNonnegCoeffs_X_pow m) u v

/-- Every universal polynomial $q$-multinomial coefficient $\binom{|l|}{l}_X \in R[X]$ has
nonnegative coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQMultinom (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (l : List ℕ) : (polyQMultinom R l).HasNonnegCoeffs := by
  induction l with
  | nil => rw [polyQMultinom_nil]; exact Polynomial.hasNonnegCoeffs_one
  | cons a l ih =>
    rw [polyQMultinom_cons]
    exact (hasNonnegCoeffs_polyQBinom R (a + l.sum) a).mul ih

/-- Every universal trinomial pair polynomial $\binom{L}{m}_X \binom{L - m}{n}_X \in R[X]$ has
nonnegative coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQTrinomPair (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (L m n : ℤ) : (polyQTrinomPair R L m n).HasNonnegCoeffs := by
  rw [polyQTrinomPair_def, qTrinomPair_def]
  exact (hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs Polynomial.hasNonnegCoeffs_X L m).mul
    (hasNonnegCoeffs_qBinomZ_of_hasNonnegCoeffs Polynomial.hasNonnegCoeffs_X (L - m) n)

end CoefficientNonnegativity

section ProdingerCauchyBurge
open scoped Polynomial

/-- Prodinger's two-step $q$-binomial recurrence over any commutative ring `A`: for every $L > 0$
and $k \in \mathbb{Z}$,
$\binom{L}{k}_q = (1 + q - q^L) \binom{L - 1}{k}_q + q^{2 |L - k|} \binom{L - 1}{k - 1}_q +
(q^L - q) \binom{L - 2}{k}_q$. -/
theorem prodinger_recurrence {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 0 < L) (k : ℤ) :
    qBinomZ q (L : ℤ) k =
      (1 + q - q ^ L) * qBinomZ q ((L : ℤ) - 1) k +
      q ^ (2 * ((L : ℤ) - k).natAbs) * qBinomZ q ((L : ℤ) - 1) (k - 1) +
      (q ^ L - q) * qBinomZ q ((L : ℤ) - 2) k := by
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · rw [Nat.cast_one, pow_one, add_sub_cancel_right, one_mul, sub_self q, zero_mul, add_zero,
      show (1 : ℤ) - 1 = 0 by rfl]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp
      · have hk1' : k - 1 ≠ 0 := by omega
        rw [qBinomZ_zero_left, qBinomZ_zero_left]
        split_ifs <;> try omega
        rw [mul_zero, zero_add]
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
        · exact qBinomZ_of_neg_right q 1 hk_neg
        · exact qBinomZ_of_lt q (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    rcases lt_or_ge k 0 with hk_neg | hk_nonneg
    · rw [qBinomZ_of_neg_right q _ hk_neg, qBinomZ_of_neg_right q _ hk_neg,
        qBinomZ_of_neg_right q _ (by omega : k - 1 < 0), qBinomZ_of_neg_right q _ hk_neg]
      ring
    · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
      rcases eq_or_ne k' 0 with rfl | hk_pos
      · rw [Nat.cast_zero, sub_zero, qBinomZ_zero_right q (by omega),
          qBinomZ_zero_right q (by omega), qBinomZ_zero_right q (by omega),
          qBinomZ_of_neg_right q _ (by omega : (0 : ℤ) - 1 < 0)]
        ring
      · obtain ⟨r, hr_eq⟩ : ∃ r, k' = r + 1 := ⟨k' - 1, by omega⟩
        subst hr_eq
        rcases lt_or_ge (m + 1) r with hlt | hle
        · rw [qBinomZ_of_lt q (by omega), qBinomZ_of_lt q (by omega),
            qBinomZ_of_lt q (by omega), qBinomZ_of_lt q (by omega)]
          ring
        · rcases eq_or_lt_of_le hle with hrm | hlt
          · subst hrm
            rw [qBinomZ_self q (by omega), show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
              show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
              qBinomZ_of_lt q (by omega), qBinomZ_self q (by omega), qBinomZ_of_lt q (by omega),
              show (((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).natAbs = 0 by omega]
            simp
          · have hr : r ≤ m := by omega
            rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
              show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega,
              show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
              show (((m + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)).natAbs = m - r + 1 by omega,
              qBinomZ_natCast, qBinomZ_natCast, qBinomZ_natCast, qBinomZ_natCast]
            have h1 := qBinom_succ_succ' q (m + 1) r
            have h2 := qBinom_succ_succ' q m r
            have h3 : (1 - q ^ (m + 1 - r)) * qBinom q (m + 1) r =
                (1 - q ^ (m + 1)) * qBinom q m r := by
              have hmul := congrArg ((1 - q) * ·) (qBinom_mul_qInt_sub q m r)
              have hl : (1 - q) * (qBinom q (m + 1) r * qInt q (m + 1 - r)) =
                  (1 - q ^ (m + 1 - r)) * qBinom q (m + 1) r := by
                rw [mul_left_comm (1 - q), one_sub_mul_qInt, mul_comm]
              have hr' : (1 - q) * (qInt q (m + 1) * qBinom q m r) =
                  (1 - q ^ (m + 1)) * qBinom q m r := by
                rw [← mul_assoc, one_sub_mul_qInt]
              rwa [hl, hr'] at hmul
            symm
            calc
              (1 + q - q ^ (m + 2)) * qBinom q (m + 1) (r + 1) +
                  q ^ (2 * (m - r + 1)) * qBinom q (m + 1) r +
                  (q ^ (m + 2) - q) * qBinom q m (r + 1)
                = qBinom q m (r + 1) + q ^ (m - r) * qBinom q m r +
                    q ^ (m + 1 - r) * ((1 - q ^ (m + 1)) * qBinom q m r +
                      q ^ (m + 1 - r) * qBinom q (m + 1) r) := by
                    rw [h2, show m + 1 - r = m - r + 1 by omega,
                      show 2 * (m - r + 1) = (m - r + 1) + (m - r + 1) by omega,
                      show m + 2 = (m + 1) + 1 from rfl,
                      pow_add q (m - r + 1), pow_succ' q (m - r), pow_succ' q (m + 1)]
                    ring
              _ = qBinom q m (r + 1) + q ^ (m - r) * qBinom q m r +
                    q ^ (m + 1 - r) * qBinom q (m + 1) r := by
                    rw [← h3]
                    ring
              _ = qBinom q (m + 2) (r + 1) := by rw [← h2, ← h1]

/-- Universal polynomial version of Prodinger's recurrence in $R[X]$ over any commutative ring
`R`. -/
theorem prodinger_recurrence_poly (R : Type*) [CommRing R] {L : ℕ} (hL : 0 < L) (k : ℤ) :
    polyQBinomZ R (L : ℤ) k =
      (1 + Polynomial.X - Polynomial.X ^ L) * polyQBinomZ R ((L : ℤ) - 1) k +
      Polynomial.X ^ (2 * ((L : ℤ) - k).natAbs) * polyQBinomZ R ((L : ℤ) - 1) (k - 1) +
      (Polynomial.X ^ L - Polynomial.X) * polyQBinomZ R ((L : ℤ) - 2) k :=
  prodinger_recurrence (Polynomial.X : R[X]) hL k

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Finite Cauchy $q$-binomial theorem over any commutative ring `A`:
$\sum_{n = 0}^L q^{\binom{n}{2}} z^n \binom{L}{n}_q = (-z; q)_L$. -/
theorem sum_qBinom_mul_pow_choose_two {A : Type*} [CommRing A] (z q : A) (L : ℕ) :
    ∑ n ∈ Finset.range (L + 1), q ^ (n.choose 2) * z ^ n * qBinom q L n =
      qPochhammer (-z) q L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [qPochhammer_succ_right, ← ih, Finset.sum_mul]
    have hsplit1 :
        ∑ n ∈ Finset.range (L + 2), q ^ (n.choose 2) * z ^ n * qBinom q (L + 1) n =
          1 + ∑ n ∈ Finset.range L,
            q ^ ((n + 1).choose 2) * z ^ (n + 1) * qBinom q (L + 1) (n + 1) +
            q ^ ((L + 1).choose 2) * z ^ (L + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [show Nat.choose 0 2 = 0 from rfl]; ring
    have hsplit2 :
        ∑ n ∈ Finset.range (L + 1),
          q ^ (n.choose 2) * z ^ n * qBinom q L n * (1 - -z * q ^ L) =
        ∑ n ∈ Finset.range (L + 1), q ^ (n.choose 2) * z ^ n * qBinom q L n +
        ∑ n ∈ Finset.range (L + 1),
          q ^ ((n + 1).choose 2) * z ^ (n + 1) * (q ^ (L - n) * qBinom q L n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : n ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hqn : q ^ L = q ^ n * q ^ (L - n) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [choose_two_succ, hqn, pow_add, pow_succ z]; ring
    rw [hsplit1, hsplit2,
      Finset.sum_range_succ' (fun n ↦ q ^ (n.choose 2) * z ^ n * qBinom q L n) L,
      Finset.sum_range_succ
        (fun n ↦ q ^ ((n + 1).choose 2) * z ^ (n + 1) * (q ^ (L - n) * qBinom q L n)) L]
    simp only [show Nat.choose 0 2 = 0 from rfl, pow_zero, qBinom_zero_right, Nat.sub_self,
      qBinom_self, mul_one]
    have hmid :
        ∑ n ∈ Finset.range L, q ^ ((n + 1).choose 2) * z ^ (n + 1) * qBinom q (L + 1) (n + 1) =
          ∑ n ∈ Finset.range L, q ^ ((n + 1).choose 2) * z ^ (n + 1) * qBinom q L (n + 1) +
          ∑ n ∈ Finset.range L,
            q ^ ((n + 1).choose 2) * z ^ (n + 1) * (q ^ (L - n) * qBinom q L n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [qBinom_succ_succ']; ring
    rw [hmid]; ring

/-- Universal polynomial version of the finite Cauchy $q$-binomial theorem in $R[X]$ over any
commutative ring `R`. -/
theorem sum_polyQBinom_mul_pow_choose_two (R : Type*) [CommRing R] (z : R[X]) (L : ℕ) :
    ∑ n ∈ Finset.range (L + 1), Polynomial.X ^ (n.choose 2) * z ^ n * polyQBinom R L n =
      qPochhammer (-z) (Polynomial.X : R[X]) L := by
  simpa [polyQBinom_def] using sum_qBinom_mul_pow_choose_two z (Polynomial.X : R[X]) L

/-- Duplication product identity $(u^2; q^2)_n = (u; q)_n (-u; q)_n$ for finite $q$-Pochhammer
symbols over any commutative ring `A`. -/
theorem qPochhammer_sq_sq_eq_mul_neg {A : Type*} [CommRing A] (u q : A) (n : ℕ) :
    qPochhammer (u ^ 2) (q ^ 2) n = qPochhammer u q n * qPochhammer (-u) q n := by
  rw [qPochhammer_def, qPochhammer_def, qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_comm 2 k, pow_mul]
  ring

private lemma two_mul_choose_two_cast (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hs : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← hs]
    exact_mod_cast h2

private lemma burges_exp_identity (L : ℕ) {j : ℤ} (hjL : -(L : ℤ) ≤ j) (hjR : j ≤ L) :
    (L - j).natAbs.choose 2 + (L + j).natAbs.choose 2 = L * (L - 1) + (j * j).natAbs := by
  have ha : ((L - j).natAbs : ℤ) = L - j := Int.natAbs_of_nonneg (by omega)
  have hb : ((L + j).natAbs : ℤ) = L + j := Int.natAbs_of_nonneg (by omega)
  have hjj : ((j * j).natAbs : ℤ) = j * j := Int.natAbs_of_nonneg (mul_self_nonneg j)
  have hmul : (2 : ℤ) * (((L - j).natAbs.choose 2 : ℤ) + ((L + j).natAbs.choose 2 : ℤ)) =
      (2 : ℤ) * ((L : ℤ) * ((L - 1 : ℕ) : ℤ) + ((j * j).natAbs : ℤ)) := by
    rcases eq_or_ne L 0 with rfl | hL0
    · have hj0 : j = 0 := by omega
      subst hj0; simp
    · have hL1 : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
      rw [mul_add, two_mul_choose_two_cast, two_mul_choose_two_cast, ha, hb, hL1, hjj]
      ring
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul

private lemma neg_one_pow_mul_sub_natAbs {A : Type*} [CommRing A] (L : ℕ) {j : ℤ}
    (hjR : j ≤ L) :
    (-1 : A) ^ L * (-1 : A) ^ (L - j).natAbs = (-1 : A) ^ j.natAbs := by
  rcases le_or_gt 0 j with hj_nonneg | hj_neg
  · nth_rw 1 [show L = (L - j).natAbs + j.natAbs by omega]
    rw [pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [show (L - j).natAbs = L + j.natAbs by omega, pow_add, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]

private lemma qPochhammer_C_mul_X_eq_sum_monomial (s : ℤ[X]) (N : ℕ) :
    qPochhammer (Polynomial.C s * (Polynomial.X : ℤ[X][X]))
      (Polynomial.C (Polynomial.X : ℤ[X])) N =
      ∑ a ∈ Finset.range (N + 1),
        Polynomial.monomial a ((-s) ^ a * (Polynomial.X : ℤ[X]) ^ (a.choose 2) *
          polyQBinom ℤ N a) := by
  have h0 := sum_qBinom_mul_pow_choose_two (-(Polynomial.C s * (Polynomial.X : ℤ[X][X])))
    (Polynomial.C (Polynomial.X : ℤ[X])) N
  rw [neg_neg] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hbin : qBinom (Polynomial.C (Polynomial.X : ℤ[X])) N a =
      Polynomial.C (polyQBinom ℤ N a) := by
    simpa [polyQBinom_def] using (map_qBinom Polynomial.C (Polynomial.X : ℤ[X]) N a).symm
  rw [hbin, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg]
  ring

private lemma coeff_sum_monomial_range {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (k : ℕ) :
    (∑ a ∈ Finset.range (N + 1), Polynomial.monomial a (c a)).coeff k =
      if k < N + 1 then c k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro a _ hne
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
      exact fun heq ↦ absurd heq.symm hne
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    have halt := Finset.mem_range.mp ha
    rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
    intro heq; omega

private lemma burge_poly_Icc_L (L M : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ (j * j).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) (L + M) (L - j) *
        qBinomZ (Polynomial.X : ℤ[X]) (L + M) (L + j) =
      qBinom ((Polynomial.X : ℤ[X]) ^ 2) (L + M) L := by
  let N := L + M
  let qX : ℤ[X][X] := Polynomial.C (Polynomial.X : ℤ[X])
  let fNeg : ℤ[X][X] := qPochhammer (Polynomial.X : ℤ[X][X]) qX N
  let fPos : ℤ[X][X] := qPochhammer (-Polynomial.X : ℤ[X][X]) qX N
  let fSq : ℤ[X][X] := qPochhammer ((Polynomial.X : ℤ[X][X]) ^ 2) (qX ^ 2) N
  have hcNeg : fNeg = ∑ a ∈ Finset.range (N + 1), Polynomial.monomial a
      ((-1 : ℤ[X]) ^ a * (Polynomial.X : ℤ[X]) ^ (a.choose 2) * polyQBinom ℤ N a) := by
    simpa [fNeg, qX] using qPochhammer_C_mul_X_eq_sum_monomial 1 N
  have hcPos : fPos = ∑ b ∈ Finset.range (N + 1), Polynomial.monomial b
      ((Polynomial.X : ℤ[X]) ^ (b.choose 2) * polyQBinom ℤ N b) := by
    simpa [fPos, qX] using qPochhammer_C_mul_X_eq_sum_monomial (-1) N
  have hcSq : fSq = ∑ k ∈ Finset.range (N + 1), Polynomial.monomial (2 * k)
      ((-1 : ℤ[X]) ^ k * ((Polynomial.X : ℤ[X]) ^ 2) ^ (k.choose 2) *
        qBinom ((Polynomial.X : ℤ[X]) ^ 2) N k) := by
    have h0 := sum_qBinom_mul_pow_choose_two (-((Polynomial.X : ℤ[X][X]) ^ 2)) (qX ^ 2) N
    rw [neg_neg] at h0
    dsimp only [fSq]
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbin : qBinom (qX ^ 2) N k =
        Polynomial.C (qBinom ((Polynomial.X : ℤ[X]) ^ 2) N k) := by
      dsimp only [qX]; rw [← map_pow, map_qBinom]
    rw [hbin, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm 2 k, pow_mul]
    simp only [map_mul, map_pow, map_neg, map_one]; dsimp only [qX]; ring
  have hlhs : fSq.coeff (2 * L) = (-1 : ℤ[X]) ^ L * (Polynomial.X : ℤ[X]) ^ (L * (L - 1)) *
      qBinom ((Polynomial.X : ℤ[X]) ^ 2) N L := by
    rw [hcSq, Polynomial.finsetSum_coeff, Finset.sum_eq_single L]
    · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte, ← pow_mul, Nat.choose_two_right,
        show 2 * (L * (L - 1) / 2) = L * (L - 1) from
          Nat.mul_div_cancel' (Nat.even_mul_pred_self L).two_dvd]
    · intro k _ hne
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
      intro heq; exact absurd (by omega) hne
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hcoeff_neg : ∀ a : ℕ, fNeg.coeff a = (-1 : ℤ[X]) ^ a *
      (Polynomial.X : ℤ[X]) ^ (a.choose 2) * qBinomZ (Polynomial.X : ℤ[X]) N a := by
    intro a; rw [hcNeg, coeff_sum_monomial_range]
    split_ifs <;> [simp [polyQBinom_def]; rw [qBinomZ_of_lt _ (by omega : (N : ℤ) < a), mul_zero]]
  have hcoeff_pos : ∀ b : ℕ, fPos.coeff b =
      (Polynomial.X : ℤ[X]) ^ (b.choose 2) * qBinomZ (Polynomial.X : ℤ[X]) N b := by
    intro b; rw [hcPos, coeff_sum_monomial_range]
    split_ifs <;> [simp [polyQBinom_def]; rw [qBinomZ_of_lt _ (by omega : (N : ℤ) < b), mul_zero]]
  have hrhs : (-1 : ℤ[X]) ^ L * (fNeg * fPos).coeff (2 * L) =
      (Polynomial.X : ℤ[X]) ^ (L * (L - 1)) *
        ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ (j * j).natAbs *
            qBinomZ (Polynomial.X : ℤ[X]) N (L - j) *
            qBinomZ (Polynomial.X : ℤ[X]) N (L + j) := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ fNeg.coeff a * fPos.coeff b),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ (L : ℤ) - (a : ℤ))
      (fun a ha ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ha; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨(L - j).natAbs, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun a ha ↦ ?_)
    have ha' := Finset.mem_range.mp ha
    set j : ℤ := (L : ℤ) - (a : ℤ)
    have hja : (L - j).natAbs = a := by omega
    have hjb : (L + j).natAbs = 2 * L - a := by omega
    have hexp := burges_exp_identity L (by omega : -(L : ℤ) ≤ j) (by omega : j ≤ L)
    rw [hja, hjb] at hexp
    have hsgn := neg_one_pow_mul_sub_natAbs (A := ℤ[X]) L (by omega : j ≤ L)
    rw [hja] at hsgn
    rw [hcoeff_neg a, hcoeff_pos (2 * L - a), show (a : ℤ) = (L : ℤ) - j by omega,
      show ((2 * L - a : ℕ) : ℤ) = (L : ℤ) + j by omega,
      show (-1 : ℤ[X]) ^ L * ((-1 : ℤ[X]) ^ a * (Polynomial.X : ℤ[X]) ^ (a.choose 2) *
          qBinomZ (Polynomial.X : ℤ[X]) N (L - j) *
          ((Polynomial.X : ℤ[X]) ^ ((2 * L - a).choose 2) *
            qBinomZ (Polynomial.X : ℤ[X]) N (L + j))) =
        ((-1 : ℤ[X]) ^ L * (-1 : ℤ[X]) ^ a) *
          ((Polynomial.X : ℤ[X]) ^ (a.choose 2) *
            (Polynomial.X : ℤ[X]) ^ ((2 * L - a).choose 2)) *
          qBinomZ (Polynomial.X : ℤ[X]) N (L - j) *
          qBinomZ (Polynomial.X : ℤ[X]) N (L + j) by ring,
      ← pow_add (Polynomial.X : ℤ[X]), hsgn, hexp, pow_add]
    ring
  have hmul_eq : (-1 : ℤ[X]) ^ L * fSq.coeff (2 * L) =
      (-1 : ℤ[X]) ^ L * (fNeg * fPos).coeff (2 * L) := by
    rw [show fSq = fNeg * fPos from qPochhammer_sq_sq_eq_mul_neg _ qX N]
  rw [hlhs, hrhs, ← mul_assoc _ _ (qBinom ((Polynomial.X : ℤ[X]) ^ 2) N L),
    ← mul_assoc ((-1 : ℤ[X]) ^ L), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul_eq
  exact ((Polynomial.monic_X_pow (L * (L - 1))).isRegular.left hmul_eq).symm

/-- Burge's $v = 1$ alternating identity over any commutative ring `A`: for $L \le B$ and
$M \le B$ in $\mathbb{N}$,
$\sum_{j = -B}^B (-1)^{|j|} q^{j^2} \binom{L + M}{L - j}_q \binom{L + M}{L + j}_q =
\binom{L + M}{L}_{q^2}$. -/
theorem sum_neg_one_pow_mul_qBinomZ_sq_eq_qBinomZ_sq {A : Type*} [CommRing A] (q : A)
    (L M B : ℕ) (hBL : L ≤ B) (hBM : M ≤ B) :
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      (-1 : A) ^ j.natAbs * q ^ (j * j).natAbs *
        qBinomZ q (L + M) (L - j) * qBinomZ q (L + M) (L + j) =
      qBinom (q ^ 2) (L + M) L := by
  let g : ℤ → ℤ[X] := fun j ↦
    (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ (j * j).natAbs *
      qBinomZ (Polynomial.X : ℤ[X]) (L + M) (L - j) *
      qBinomZ (Polynomial.X : ℤ[X]) (L + M) (L + j)
  have hinner : ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g j =
      qBinom ((Polynomial.X : ℤ[X]) ^ 2) (L + M) L := burge_poly_Icc_L L M
  have hvanishL : ∀ j : ℤ, j ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) → g j = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    dsimp only [g]
    rcases lt_or_ge j (-(L : ℤ)) with hjl | hjr
    · rw [qBinomZ_of_neg_right _ _ (by omega : (L : ℤ) + j < 0), mul_zero]
    · rw [qBinomZ_of_neg_right _ _ (by omega : (L : ℤ) - j < 0), mul_zero, zero_mul]
  have hvanishM : ∀ j : ℤ, j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) → g j = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    dsimp only [g]
    rcases lt_or_ge j (-(M : ℤ)) with hjl | hjr
    · rw [qBinomZ_of_lt _ (by omega : (L : ℤ) + M < (L : ℤ) - j), mul_zero, zero_mul]
    · rw [qBinomZ_of_lt _ (by omega : (L : ℤ) + M < (L : ℤ) + j), mul_zero]
  have hZ : ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), g j =
      qBinom ((Polynomial.X : ℤ[X]) ^ 2) (L + M) L := by
    rcases le_or_gt L M with _ | hML
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) (fun j _ ↦ hvanishL j)]
      exact hinner
    · have hsubM : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      have hsumM : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g j =
          qBinom ((Polynomial.X : ℤ[X]) ^ 2) (L + M) L := by
        rw [Finset.sum_subset hsubM (fun j _ ↦ hvanishM j)]
        exact hinner
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) (fun j _ ↦ hvanishM j)]
      exact hsumM
  have hmap := congrArg (Polynomial.aeval q).toRingHom hZ
  simpa only [g, map_sum, map_mul, map_pow, map_neg, map_one, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.aeval_X, map_qBinomZ, map_qBinom] using hmap

end ProdingerCauchyBurge

section ConcreteWitnesses
open scoped Polynomial

/-- Concrete polynomial evaluation $\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4$ in
$\mathbb{Z}[X]$. -/
theorem polyQBinomZ_four_two_eq :
    polyQBinomZ ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have h42 : polyQBinomZ ℤ 4 2 =
      Polynomial.X ^ 2 * polyQBinom ℤ 3 2 + polyQBinom ℤ 3 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      polyQBinomZ_natCast, polyQBinom_def, qBinom_succ_succ, polyQBinom_def, polyQBinom_def]
  have h32 : polyQBinom ℤ 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_def, ← qBinom_sub_self _ (by omega : 2 ≤ 3),
      show 3 - 2 = 1 from rfl, qBinom_one_right]
    simp [qInt_succ]
  have h31 : polyQBinom ℤ 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_def, qBinom_one_right]
    simp [qInt_succ]
  rw [h42, h32, h31]
  ring

/-- Non-closure / cancellation witness for `Polynomial.HasNonnegCoeffs`: although both
$\binom{4}{2}_X$ and $\binom{2}{1}_X^2$ have nonnegative coefficients, their difference
$\binom{4}{2}_X - \binom{2}{1}_X^2$ has $X$-coefficient $-1$ and thus fails
`Polynomial.HasNonnegCoeffs`. -/
theorem not_hasNonnegCoeffs_polyQBinomZ_sub_witness :
    ¬ (polyQBinomZ ℤ 4 2 - (polyQBinomZ ℤ 2 1) ^ 2).HasNonnegCoeffs := by
  intro h
  have h21 : polyQBinomZ ℤ 2 1 = 1 + Polynomial.X := by
    rw [polyQBinomZ_def, qBinomZ_one_right _ (by omega), show (2 : ℤ).natAbs = 2 from rfl]
    simp [qInt_succ]
  have hc : (polyQBinomZ ℤ 4 2 - (polyQBinomZ ℤ 2 1) ^ 2).coeff 1 = -1 := by
    rw [polyQBinomZ_four_two_eq, h21]
    simp [pow_two, mul_add, add_mul]
  have h1 := h 1
  omega

/-- Sharpness witness for the hypothesis $u \ne 0 \lor v \ne 0$ in
`QAnalogue.qBinomZ_recurrence`: over any nontrivial semiring `A`, at $(u, v) = (0, 0)$ the left-hand
side equals $1$ while the right-hand side equals $0$. -/
theorem not_qBinomZ_recurrence_zero_zero {A : Type*} [Semiring A] [Nontrivial A] (q : A) :
    qBinomZ q 0 0 ≠
      q ^ (0 : ℤ).natAbs * qBinomZ q (0 - 1) 0 + qBinomZ q (0 - 1) (0 - 1) := by
  rw [qBinomZ_zero_right q le_rfl, qBinomZ_of_neg_left q (by omega),
    qBinomZ_of_neg_left q (by omega), mul_zero, add_zero]
  exact one_ne_zero

end ConcreteWitnesses

end QAnalogue
