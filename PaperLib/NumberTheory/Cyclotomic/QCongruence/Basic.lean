module

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.RingTheory.HabiroRing.Cyclotomic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Rational $q$-Congruences, Cyclotomic Localization, and $q$-Binomial Congruences

Foundational $q$-congruence framework over polynomial rings and rational function fields:

1. **Rational $q$-congruences (`PaperLib.RatFunc.IsQLocalAt`,
   `PaperLib.RatFunc.IsQCongruentZero`, `PaperLib.RatFunc.QModEq`)**: local integrality at a
   polynomial modulus $P \in R[X]$, divisibility congruences modulo $P$, ring-congruence closure
   over UFDs, supercongruence product lifting modulo $P^2$ and $P^{a+b}$, and specialization at
   $X = 1$ to `Rat.QModEq`.
2. **Cyclotomic coprimality and localization**: irreducibility-based coprimality in
   $\mathbb{Z}[X]$, coprimality of $X^k$, $1 + X^n$, $1 - X^k$, $[k]_X$, $[k]_X!$, and
   $(X; X)_k$ with $\Phi_n(X)$, Laurent monomial localization and reduction
   $X^{z + m n} \equiv X^z \pmod{\Phi_n(X)}$, and separation witnesses.
3. **$q$-Chu--Vandermonde, cyclotomic truncations, Tauraso reflection, and Schur pentagonal
   polynomials**: characteristic-free $q$-Chu--Vandermonde identity
   `PaperLib.QAnalogue.qBinom_add`, modulo-$\Phi_n(X)^2$ truncations of $\binom{n}{k}_X$ and
   $\binom{2n}{k}_X$, Tauraso's reflection congruence modulo $\Phi_n(X)$, and Schur's finite
   pentagonal polynomial closed form.

## Main declarations

- `PaperLib.RatFunc.IsQLocalAt`, `PaperLib.RatFunc.IsQCongruentZero`, `PaperLib.RatFunc.QModEq`,
  `PaperLib.RatFunc.qModEq_eval_one_rat`
- `PaperLib.Polynomial.isRelPrime_of_irreducible_right`,
  `PaperLib.Polynomial.isRelPrime_cyclotomic_iff_not_dvd`,
  `PaperLib.Polynomial.cyclotomic_dvd_one_sub_X_pow_iff`,
  `PaperLib.QAnalogue.isRelPrime_polyQPochhammer_cyclotomic`,
  `PaperLib.RatFunc.qModEq_X_zpow_add_mul_cyclotomic`
- `PaperLib.QAnalogue.qBinom_add`, `PaperLib.QAnalogue.qModEq_polyQBinom_cyclotomic_sq`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_sub_cyclotomic_sq`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_two_mul_cyclotomic_sq`,
  `PaperLib.QAnalogue.cyclotomic_dvd_polyQBinom_two_mul_sub_one`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_two_mul_sub_one_cyclotomic`,
  `PaperLib.QAnalogue.sum_alternating_pow_qBinom_sub`

## References

* Ji-Cai Liu, *On the divisibility of $q$-trinomial coefficients*, arXiv:2106.13613 (2021)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.RatFunc

section Domain
open scoped _root_.Polynomial _root_.RatFunc

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A rational function $f \in R(X)$ is $P$-local (`IsQLocalAt P f`) if it can be written as
$A_1 / A_2$ with $A_2 \ne 0$ and $A_2$ relatively prime to $P$ in $R[X]$. -/
@[expose] def IsQLocalAt (P : R[X]) (f : R⟮X⟯) : Prop :=
  ∃ A₁ A₂ : R[X], A₂ ≠ 0 ∧
    f = algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ ∧ IsRelPrime A₂ P

/-- A rational function $f \in R(X)$ is congruent to $0$ modulo $P$ (`IsQCongruentZero P f`) if
it can be written as $A_1 / A_2$ with $A_2 \ne 0$, $P \mid A_1$, and $A_2$ relatively prime to
$P$ in $R[X]$. -/
@[expose] def IsQCongruentZero (P : R[X]) (f : R⟮X⟯) : Prop :=
  ∃ A₁ A₂ : R[X], A₂ ≠ 0 ∧
    f = algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ ∧ P ∣ A₁ ∧ IsRelPrime A₂ P

/-- Two rational functions $f, g \in R(X)$ are congruent modulo $P$ (`QModEq P f g`) if
$f - g$ is congruent to $0$ modulo $P$. -/
@[expose] def QModEq (P : R[X]) (f g : R⟮X⟯) : Prop :=
  IsQCongruentZero P (f - g)

/-- Definitional unfolding of `PaperLib.RatFunc.IsQLocalAt`. -/
lemma isQLocalAt_def (P : R[X]) (f : R⟮X⟯) :
    IsQLocalAt P f ↔ ∃ A₁ A₂ : R[X], A₂ ≠ 0 ∧
      f = algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ ∧ IsRelPrime A₂ P :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.RatFunc.IsQCongruentZero`. -/
lemma isQCongruentZero_def (P : R[X]) (f : R⟮X⟯) :
    IsQCongruentZero P f ↔ ∃ A₁ A₂ : R[X], A₂ ≠ 0 ∧
      f = algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ ∧ P ∣ A₁ ∧ IsRelPrime A₂ P :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.RatFunc.QModEq`. -/
lemma qModEq_def (P : R[X]) (f g : R⟮X⟯) :
    QModEq P f g ↔ IsQCongruentZero P (f - g) :=
  Iff.rfl

/-- Every polynomial in $R[X]$ is $P$-local in $R(X)$. -/
@[simp, grind .]
lemma isQLocalAt_algebraMap (P A : R[X]) :
    IsQLocalAt P (algebraMap R[X] R⟮X⟯ A) :=
  ⟨A, 1, one_ne_zero, by simp, isRelPrime_one_left⟩

/-- Zero is $P$-local in $R(X)$. -/
@[simp, grind .] lemma isQLocalAt_zero (P : R[X]) : IsQLocalAt P (0 : R⟮X⟯) := by
  simpa using isQLocalAt_algebraMap P (0 : R[X])

/-- One is $P$-local in $R(X)$. -/
@[simp, grind .] lemma isQLocalAt_one (P : R[X]) : IsQLocalAt P (1 : R⟮X⟯) := by
  simpa using isQLocalAt_algebraMap P (1 : R[X])

/-- Natural-number casts are $P$-local in $R(X)$. -/
@[simp, grind .] lemma isQLocalAt_natCast (P : R[X]) (n : ℕ) : IsQLocalAt P (n : R⟮X⟯) := by
  simpa using isQLocalAt_algebraMap P (n : R[X])

/-- Integer casts are $P$-local in $R(X)$. -/
@[simp, grind .] lemma isQLocalAt_intCast (P : R[X]) (z : ℤ) : IsQLocalAt P (z : R⟮X⟯) := by
  simpa using isQLocalAt_algebraMap P (z : R[X])

/-- Zero is congruent to $0$ modulo any $P \in R[X]$. -/
@[simp, grind .] lemma isQCongruentZero_zero (P : R[X]) : IsQCongruentZero P (0 : R⟮X⟯) :=
  ⟨0, 1, one_ne_zero, by simp, dvd_zero P, isRelPrime_one_left⟩

/-- Congruence modulo $P$ in $R(X)$ is reflexive. -/
@[simp, grind ., refl] lemma qModEq_refl (P : R[X]) (f : R⟮X⟯) : QModEq P f f := by
  simp [qModEq_def]

/-- Equality transport for `PaperLib.RatFunc.IsQLocalAt`. -/
lemma IsQLocalAt.congr {P : R[X]} {f g : R⟮X⟯} (h : IsQLocalAt P f) (hfg : f = g) :
    IsQLocalAt P g := hfg ▸ h

/-- Equality transport for `PaperLib.RatFunc.IsQCongruentZero`. -/
lemma IsQCongruentZero.congr {P : R[X]} {f g : R⟮X⟯} (h : IsQCongruentZero P f) (hfg : f = g) :
    IsQCongruentZero P g := hfg ▸ h

/-- Equality transport on both sides of `PaperLib.RatFunc.QModEq`. -/
lemma QModEq.congr {P : R[X]} {f₁ g₁ f₂ g₂ : R⟮X⟯} (h : QModEq P f₁ g₁) (hf : f₁ = f₂)
    (hg : g₁ = g₂) : QModEq P f₂ g₂ := hf ▸ hg ▸ h

/-- Any rational function congruent to $0$ modulo $P$ is $P$-local. -/
lemma IsQCongruentZero.isQLocalAt {P : R[X]} {f : R⟮X⟯} (h : IsQCongruentZero P f) :
    IsQLocalAt P f :=
  let ⟨A₁, A₂, hA₂, hf, _, hrel⟩ := h; ⟨A₁, A₂, hA₂, hf, hrel⟩

/-- A fraction $A_1 / A_2$ with $A_2 \ne 0$ and $A_2$ relatively prime to $P$ is $P$-local. -/
lemma isQLocalAt_div_of_isRelPrime {P A₁ A₂ : R[X]} (hA₂ : A₂ ≠ 0) (hrel : IsRelPrime A₂ P) :
    IsQLocalAt P (algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂) :=
  ⟨A₁, A₂, hA₂, rfl, hrel⟩

/-- Weakening the modulus of $P$-locality along divisibility $P_1 \mid P_2$. -/
lemma IsQLocalAt.of_dvd {P₁ P₂ : R[X]} (hd : P₁ ∣ P₂) {f : R⟮X⟯} (h : IsQLocalAt P₂ f) :
    IsQLocalAt P₁ f :=
  let ⟨A₁, A₂, hA₂, hf, hrel⟩ := h; ⟨A₁, A₂, hA₂, hf, hrel.of_dvd_right hd⟩

/-- Weakening the modulus of zero-congruence along divisibility $P_1 \mid P_2$. -/
lemma IsQCongruentZero.of_dvd {P₁ P₂ : R[X]} (hd : P₁ ∣ P₂) {f : R⟮X⟯}
    (h : IsQCongruentZero P₂ f) : IsQCongruentZero P₁ f :=
  let ⟨A₁, A₂, hA₂, hf, hdvd, hrel⟩ := h
  ⟨A₁, A₂, hA₂, hf, hd.trans hdvd, hrel.of_dvd_right hd⟩

/-- Weakening the modulus of `PaperLib.RatFunc.QModEq` along divisibility $P_1 \mid P_2$. -/
lemma QModEq.of_dvd {P₁ P₂ : R[X]} (hd : P₁ ∣ P₂) {f g : R⟮X⟯} (h : QModEq P₂ f g) :
    QModEq P₁ f g := IsQCongruentZero.of_dvd hd h

/-- Negation preserves $P$-locality. -/
lemma IsQLocalAt.neg {P : R[X]} {f : R⟮X⟯} (h : IsQLocalAt P f) : IsQLocalAt P (-f) := by
  rcases h with ⟨A₁, A₂, hA₂, rfl, hrel⟩
  exact ⟨-A₁, A₂, hA₂, by rw [map_neg, neg_div], hrel⟩

/-- Negation preserves congruence to $0$ modulo $P$. -/
lemma IsQCongruentZero.neg {P : R[X]} {f : R⟮X⟯} (h : IsQCongruentZero P f) :
    IsQCongruentZero P (-f) := by
  rcases h with ⟨A₁, A₂, hA₂, rfl, hdvd, hrel⟩
  exact ⟨-A₁, A₂, hA₂, by rw [map_neg, neg_div], dvd_neg.mpr hdvd, hrel⟩

/-- Symmetry of `PaperLib.RatFunc.QModEq`. -/
@[symm] lemma QModEq.symm {P : R[X]} {f g : R⟮X⟯} (h : QModEq P f g) : QModEq P g f := by
  rw [qModEq_def, ← neg_sub]; exact h.neg

/-- Symmetry equivalence for `PaperLib.RatFunc.QModEq`. -/
lemma qModEq_comm {P : R[X]} {f g : R⟮X⟯} : QModEq P f g ↔ QModEq P g f :=
  ⟨QModEq.symm, QModEq.symm⟩

/-- Congruence to $0$ characterization for `PaperLib.RatFunc.QModEq`. -/
@[simp, grind =] lemma qModEq_zero_iff {P : R[X]} {f : R⟮X⟯} :
    QModEq P f 0 ↔ IsQCongruentZero P f := by rw [qModEq_def, sub_zero]

/-- Negation preserves `PaperLib.RatFunc.QModEq`. -/
lemma QModEq.neg {P : R[X]} {f g : R⟮X⟯} (h : QModEq P f g) : QModEq P (-f) (-g) := by
  rw [qModEq_def, show (-f - -g : R⟮X⟯) = -(f - g) by ring]; exact IsQCongruentZero.neg h

end Domain

section UFD
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- Addition preserves $P$-locality over a UFD. -/
lemma IsQLocalAt.add {P : R[X]} {f g : R⟮X⟯} (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    IsQLocalAt P (f + g) := by
  rcases hf with ⟨A₁, A₂, hA₂, rfl, hPA⟩; rcases hg with ⟨B₁, B₂, hB₂, rfl, hPB⟩
  refine ⟨A₁ * B₂ + B₁ * A₂, A₂ * B₂, mul_ne_zero hA₂ hB₂, ?_, hPA.mul_left hPB⟩
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hA₂) (RatFunc.algebraMap_ne_zero hB₂),
    map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap R[X] R⟮X⟯ A₂)]

/-- Subtraction preserves $P$-locality over a UFD. -/
lemma IsQLocalAt.sub {P : R[X]} {f g : R⟮X⟯} (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    IsQLocalAt P (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Multiplication preserves $P$-locality over a UFD. -/
lemma IsQLocalAt.mul {P : R[X]} {f g : R⟮X⟯} (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    IsQLocalAt P (f * g) := by
  rcases hf with ⟨A₁, A₂, hA₂, rfl, hPA⟩; rcases hg with ⟨B₁, B₂, hB₂, rfl, hPB⟩
  exact ⟨A₁ * B₁, A₂ * B₂, mul_ne_zero hA₂ hB₂,
    by rw [div_mul_div_comm, map_mul, map_mul], hPA.mul_left hPB⟩

/-- Natural powers preserve $P$-locality over a UFD. -/
lemma IsQLocalAt.pow {P : R[X]} {f : R⟮X⟯} (hf : IsQLocalAt P f) (m : ℕ) :
    IsQLocalAt P (f ^ m) := by
  induction m with | zero => simp | succ m ih => rw [pow_succ]; exact ih.mul hf

/-- Finite sums preserve $P$-locality over a UFD. -/
lemma IsQLocalAt.sum {ι : Type*} {P : R[X]} (s : Finset ι) {f : ι → R⟮X⟯}
    (hf : ∀ i ∈ s, IsQLocalAt P (f i)) : IsQLocalAt P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products preserve $P$-locality over a UFD. -/
lemma IsQLocalAt.prod {ι : Type*} {P : R[X]} (s : Finset ι) {f : ι → R⟮X⟯}
    (hf : ∀ i ∈ s, IsQLocalAt P (f i)) : IsQLocalAt P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For $k \ge 1$, $P^k$-locality is equivalent to $P$-locality over a UFD. -/
lemma isQLocalAt_pow_iff {P : R[X]} {k : ℕ} (hk : 1 ≤ k) {f : R⟮X⟯} :
    IsQLocalAt (P ^ k) f ↔ IsQLocalAt P f := by
  refine ⟨fun h ↦ h.of_dvd (dvd_pow_self P (by omega)), fun ⟨A₁, A₂, hA₂, hf, hrel⟩ ↦ ?_⟩
  exact ⟨A₁, A₂, hA₂, hf, hrel.pow_right⟩

/-- A polynomial $A \in R[X]$ is congruent to $0$ modulo $P$ iff $P \mid A$. -/
@[simp, grind =]
lemma isQCongruentZero_algebraMap_iff {P A : R[X]} :
    IsQCongruentZero P (algebraMap R[X] R⟮X⟯ A) ↔ P ∣ A := by
  refine ⟨fun ⟨A₁, A₂, hA₂, hEq, hdvd, hrel⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmul : algebraMap R[X] R⟮X⟯ (A * A₂) = algebraMap R[X] R⟮X⟯ A₁ := by
      rw [map_mul, hEq, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hA₂)]
    have hEqP : A * A₂ = A₁ := RatFunc.algebraMap_injective R hmul
    exact hrel.symm.dvd_of_dvd_mul_right (hEqP ▸ hdvd)
  · exact ⟨A, 1, one_ne_zero, by simp, h, isRelPrime_one_left⟩

/-- Addition preserves congruence to $0$ modulo $P$ over a UFD. -/
lemma IsQCongruentZero.add {P : R[X]} {f g : R⟮X⟯} (hf : IsQCongruentZero P f)
    (hg : IsQCongruentZero P g) : IsQCongruentZero P (f + g) := by
  rcases hf with ⟨A₁, A₂, hA₂, rfl, hdA, hPA⟩
  rcases hg with ⟨B₁, B₂, hB₂, rfl, hdB, hPB⟩
  refine ⟨A₁ * B₂ + B₁ * A₂, A₂ * B₂, mul_ne_zero hA₂ hB₂, ?_,
    dvd_add (dvd_mul_of_dvd_left hdA B₂) (dvd_mul_of_dvd_left hdB A₂), hPA.mul_left hPB⟩
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hA₂) (RatFunc.algebraMap_ne_zero hB₂),
    map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap R[X] R⟮X⟯ A₂)]

/-- Subtraction preserves congruence to $0$ modulo $P$ over a UFD. -/
lemma IsQCongruentZero.sub {P : R[X]} {f g : R⟮X⟯} (hf : IsQCongruentZero P f)
    (hg : IsQCongruentZero P g) : IsQCongruentZero P (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Finite sums preserve congruence to $0$ modulo $P$ over a UFD. -/
lemma IsQCongruentZero.sum {ι : Type*} {P : R[X]} (s : Finset ι) {f : ι → R⟮X⟯}
    (hf : ∀ i ∈ s, IsQCongruentZero P (f i)) : IsQCongruentZero P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Multiplying on the left by a $P$-local function preserves congruence to $0$ modulo $P$. -/
lemma IsQCongruentZero.mul_left {P : R[X]} {c f : R⟮X⟯} (hc : IsQLocalAt P c)
    (hf : IsQCongruentZero P f) : IsQCongruentZero P (c * f) := by
  rcases hc with ⟨C₁, C₂, hC₂, rfl, hPC⟩; rcases hf with ⟨A₁, A₂, hA₂, rfl, hdA, hPA⟩
  exact ⟨C₁ * A₁, C₂ * A₂, mul_ne_zero hC₂ hA₂,
    by rw [div_mul_div_comm, map_mul, map_mul], dvd_mul_of_dvd_right hdA C₁, hPC.mul_left hPA⟩

/-- Multiplying on the right by a $P$-local function preserves congruence to $0$ modulo $P$. -/
lemma IsQCongruentZero.mul_right {P : R[X]} {f c : R⟮X⟯} (hf : IsQCongruentZero P f)
    (hc : IsQLocalAt P c) : IsQCongruentZero P (f * c) := by rw [mul_comm]; exact hf.mul_left hc

/-- Product of zero-congruences modulo $P^a$ and $P^b$ ($a, b \ge 1$) is congruent to $0$
modulo $P^{a + b}$. -/
lemma IsQCongruentZero.mul_pow {P : R[X]} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {u v : R⟮X⟯}
    (hu : IsQCongruentZero (P ^ a) u) (hv : IsQCongruentZero (P ^ b) v) :
    IsQCongruentZero (P ^ (a + b)) (u * v) := by
  rcases hu with ⟨A₁, A₂, hA₂, rfl, hdA, hPA⟩; rcases hv with ⟨B₁, B₂, hB₂, rfl, hdB, hPB⟩
  have hPA' : IsRelPrime A₂ P := (IsRelPrime.pow_right_iff (by omega)).mp hPA
  have hPB' : IsRelPrime B₂ P := (IsRelPrime.pow_right_iff (by omega)).mp hPB
  refine ⟨A₁ * B₁, A₂ * B₂, mul_ne_zero hA₂ hB₂, by rw [div_mul_div_comm, map_mul, map_mul],
    ?_, (hPA'.mul_left hPB').pow_right⟩
  rw [pow_add]; exact mul_dvd_mul hdA hdB

/-- Product of two zero-congruences modulo $P$ is congruent to $0$ modulo $P^2$. -/
lemma IsQCongruentZero.mul_self_sq {P : R[X]} {u v : R⟮X⟯} (hu : IsQCongruentZero P u)
    (hv : IsQCongruentZero P v) : IsQCongruentZero (P ^ 2) (u * v) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  exact IsQCongruentZero.mul_pow le_rfl le_rfl (by simpa using hu) (by simpa using hv)

/-- Transitivity of `PaperLib.RatFunc.QModEq`. -/
@[trans] lemma QModEq.trans {P : R[X]} {f g h : R⟮X⟯} (h₁ : QModEq P f g) (h₂ : QModEq P g h) :
    QModEq P f h := by
  rw [qModEq_def, show f - h = (f - g) + (g - h) by ring]; exact IsQCongruentZero.add h₁ h₂

/-- Addition of congruences modulo $P$ over a UFD. -/
lemma QModEq.add {P : R[X]} {f₁ g₁ f₂ g₂ : R⟮X⟯} (h₁ : QModEq P f₁ g₁) (h₂ : QModEq P f₂ g₂) :
    QModEq P (f₁ + f₂) (g₁ + g₂) := by
  rw [qModEq_def, show (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by ring]
  exact IsQCongruentZero.add h₁ h₂

/-- Subtraction of congruences modulo $P$ over a UFD. -/
lemma QModEq.sub {P : R[X]} {f₁ g₁ f₂ g₂ : R⟮X⟯} (h₁ : QModEq P f₁ g₁) (h₂ : QModEq P f₂ g₂) :
    QModEq P (f₁ - f₂) (g₁ - g₂) := by
  rw [qModEq_def, show (f₁ - f₂) - (g₁ - g₂) = (f₁ - g₁) - (f₂ - g₂) by ring]
  exact IsQCongruentZero.sub h₁ h₂

/-- Finite sums preserve `PaperLib.RatFunc.QModEq`. -/
lemma QModEq.sum {ι : Type*} {P : R[X]} (s : Finset ι) {f g : ι → R⟮X⟯}
    (h : ∀ i ∈ s, QModEq P (f i) (g i)) : QModEq P (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [qModEq_def, ← Finset.sum_sub_distrib]; exact IsQCongruentZero.sum s fun i hi ↦ h i hi

/-- Multiplying a congruence modulo $P$ on the left by a $P$-local function. -/
lemma QModEq.mul_left {P : R[X]} {c f g : R⟮X⟯} (hc : IsQLocalAt P c) (h : QModEq P f g) :
    QModEq P (c * f) (c * g) := by
  rw [qModEq_def, ← mul_sub]; exact IsQCongruentZero.mul_left hc h

/-- Multiplying a congruence modulo $P$ on the right by a $P$-local function. -/
lemma QModEq.mul_right {P : R[X]} {c f g : R⟮X⟯} (hc : IsQLocalAt P c) (h : QModEq P f g) :
    QModEq P (f * c) (g * c) := by rw [mul_comm f c, mul_comm g c]; exact h.mul_left hc

/-- Product of congruences modulo $P$ for $P$-local rational functions. -/
lemma QModEq.mul {P : R[X]} {f₁ g₁ f₂ g₂ : R⟮X⟯} (hf₁ : IsQLocalAt P f₁)
    (hg₂ : IsQLocalAt P g₂) (h₁ : QModEq P f₁ g₁) (h₂ : QModEq P f₂ g₂) :
    QModEq P (f₁ * f₂) (g₁ * g₂) := (h₂.mul_left hf₁).trans (h₁.mul_right hg₂)

/-- Natural powers preserve `PaperLib.RatFunc.QModEq` on $P$-local functions. -/
lemma QModEq.pow {P : R[X]} {f g : R⟮X⟯} (hf : IsQLocalAt P f) (hg : IsQLocalAt P g)
    (h : QModEq P f g) (m : ℕ) : QModEq P (f ^ m) (g ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul (hf.pow m) hg h

/-- Transport of $P$-locality across `QModEq P`. -/
lemma QModEq.isQLocalAt_right {P : R[X]} {f g : R⟮X⟯} (h : QModEq P f g) (hf : IsQLocalAt P f) :
    IsQLocalAt P g := by simpa using hf.sub h.isQLocalAt

/-- Finite products of $P$-local rational functions preserve `PaperLib.RatFunc.QModEq`. -/
lemma QModEq.prod {ι : Type*} {P : R[X]} (s : Finset ι) {f g : ι → R⟮X⟯}
    (hf : ∀ i ∈ s, IsQLocalAt P (f i)) (h : ∀ i ∈ s, QModEq P (f i) (g i)) :
    QModEq P (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haMem := Finset.mem_insert_self a s
    have hSub : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hgProd : IsQLocalAt P (∏ i ∈ s, g i) :=
      IsQLocalAt.prod s fun i hi ↦ (h i (hSub i hi)).isQLocalAt_right (hf i (hSub i hi))
    exact (h a haMem).mul (hf a haMem) hgProd
      (ih (fun i hi ↦ hf i (hSub i hi)) (fun i hi ↦ h i (hSub i hi)))

/-- Polynomial congruence characterization in $R(X)$: $A \equiv B \pmod P$ iff $P \mid A - B$. -/
@[simp, grind =] lemma qModEq_algebraMap_iff {P A B : R[X]} :
    QModEq P (algebraMap R[X] R⟮X⟯ A) (algebraMap R[X] R⟮X⟯ B) ↔ P ∣ A - B := by
  rw [qModEq_def, ← map_sub, isQCongruentZero_algebraMap_iff]

/-- Fraction congruence criterion: when $A_2, B_2 \ne 0$ are relatively prime to $P$,
$A_1 / A_2 \equiv B_1 / B_2 \pmod P$ iff $P \mid A_1 B_2 - B_1 A_2$. -/
lemma qModEq_div_iff_dvd {P A₁ A₂ B₁ B₂ : R[X]} (hA₂ : A₂ ≠ 0) (hB₂ : B₂ ≠ 0)
    (hPA : IsRelPrime A₂ P) (hPB : IsRelPrime B₂ P) :
    QModEq P (algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂)
      (algebraMap R[X] R⟮X⟯ B₁ / algebraMap R[X] R⟮X⟯ B₂) ↔ P ∣ A₁ * B₂ - B₁ * A₂ := by
  have hDiff : algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ -
      algebraMap R[X] R⟮X⟯ B₁ / algebraMap R[X] R⟮X⟯ B₂ =
      algebraMap R[X] R⟮X⟯ (A₁ * B₂ - B₁ * A₂) / algebraMap R[X] R⟮X⟯ (A₂ * B₂) := by
    rw [div_sub_div _ _ (RatFunc.algebraMap_ne_zero hA₂) (RatFunc.algebraMap_ne_zero hB₂),
      map_sub, map_mul, map_mul, map_mul, mul_comm (algebraMap R[X] R⟮X⟯ A₂)]
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · have hmul : IsQCongruentZero P ((algebraMap R[X] R⟮X⟯ A₁ / algebraMap R[X] R⟮X⟯ A₂ -
        algebraMap R[X] R⟮X⟯ B₁ / algebraMap R[X] R⟮X⟯ B₂) *
          algebraMap R[X] R⟮X⟯ (A₂ * B₂)) :=
      IsQCongruentZero.mul_right h (isQLocalAt_algebraMap P (A₂ * B₂))
    rwa [hDiff, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (mul_ne_zero hA₂ hB₂)),
      isQCongruentZero_algebraMap_iff] at hmul
  · rw [qModEq_def, hDiff]
    exact ⟨A₁ * B₂ - B₁ * A₂, A₂ * B₂, mul_ne_zero hA₂ hB₂, rfl, hd, hPA.mul_left hPB⟩

/-- Supercongruence product lifting: if $u \equiv 0 \pmod P$ and $f \equiv g \pmod P$, then
$u f \equiv u g \pmod{P^2}$. -/
theorem QModEq.mul_of_isQCongruentZero {P : R[X]} {u f g : R⟮X⟯}
    (hu : IsQCongruentZero P u) (h : QModEq P f g) : QModEq (P ^ 2) (u * f) (u * g) := by
  rw [qModEq_def, ← mul_sub]; exact hu.mul_self_sq h

/-- General supercongruence product lifting: if $u \equiv 0 \pmod{P^a}$ and
$f \equiv g \pmod{P^b}$ ($a, b \ge 1$), then $u f \equiv u g \pmod{P^{a + b}}$. -/
theorem QModEq.mul_pow_of_isQCongruentZero {P : R[X]} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u f g : R⟮X⟯} (hu : IsQCongruentZero (P ^ a) u) (h : QModEq (P ^ b) f g) :
    QModEq (P ^ (a + b)) (u * f) (u * g) := by
  rw [qModEq_def, ← mul_sub]; exact IsQCongruentZero.mul_pow ha hb hu h

/-- Mixed square-modulus product congruence: if $f_1 \equiv g_1 \pmod{P^2}$ with
$g_1 \equiv 0 \pmod P$, and $f_2 \equiv g_2 \pmod P$ with $f_2$ $P$-local, then
$f_1 f_2 \equiv g_1 g_2 \pmod{P^2}$. -/
theorem QModEq.mul_sq_of_isQCongruentZero {P : R[X]} {f₁ g₁ f₂ g₂ : R⟮X⟯}
    (h₁ : QModEq (P ^ 2) f₁ g₁) (hf₂ : IsQLocalAt P f₂) (hg₁ : IsQCongruentZero P g₁)
    (h₂ : QModEq P f₂ g₂) : QModEq (P ^ 2) (f₁ * f₂) (g₁ * g₂) := by
  rw [qModEq_def, show f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) by ring]
  exact (IsQCongruentZero.mul_right h₁ ((isQLocalAt_pow_iff (by omega)).mpr hf₂)).add
    (hg₁.mul_self_sq h₂)

end UFD

section EvalOneRat
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

private lemma isRelPrime_div_gcd {R : Type*} [CommRing R] [IsDomain R] {d a b a' b' : R}
    (hd : d ≠ 0) (ha : a = d * a') (hb : b = d * b')
    (hgcd : ∀ e : R, e ∣ a → e ∣ b → e ∣ d) : IsRelPrime a' b' := by
  intro e hea heb
  have h1 : d * e ∣ a := ha ▸ mul_dvd_mul_left d hea
  have h2 : d * e ∣ b := hb ▸ mul_dvd_mul_left d heb
  obtain ⟨k, hk⟩ := hgcd (d * e) h1 h2
  have hk' : d * (e * k) = d * 1 := by linear_combination -hk
  have hek : e * k = 1 := mul_left_cancel₀ hd hk'
  exact isUnit_iff_exists_inv.mpr ⟨k, hek⟩

/-- Specialization of a rational $q$-congruence over $\mathbb{Z}(X)$ at $X = 1$ to a modular
congruence `Rat.QModEq M` on $\mathbb{Q}$. -/
theorem qModEq_eval_one_rat {P F₁ F₂ G₁ G₂ : ℤ[X]} {M : ℕ}
    (h : QModEq P (algebraMap ℤ[X] ℤ⟮X⟯ F₁ / algebraMap ℤ[X] ℤ⟮X⟯ F₂)
      (algebraMap ℤ[X] ℤ⟮X⟯ G₁ / algebraMap ℤ[X] ℤ⟮X⟯ G₂))
    (hF₂ : F₂.eval 1 ≠ 0) (hG₂ : G₂.eval 1 ≠ 0)
    (hcF₂ : (F₂.eval 1).natAbs.Coprime M) (hcG₂ : (G₂.eval 1).natAbs.Coprime M)
    (hMP : (M : ℤ) ∣ P.eval 1) :
    Rat.QModEq M (((F₁.eval 1 : ℤ) : ℚ) / ((F₂.eval 1 : ℤ) : ℚ))
      (((G₁.eval 1 : ℤ) : ℚ) / ((G₂.eval 1 : ℤ) : ℚ)) := by
  have hF₂0 : F₂ ≠ 0 := fun h0 ↦ hF₂ (by simp [h0])
  have hG₂0 : G₂ ≠ 0 := fun h0 ↦ hG₂ (by simp [h0])
  rcases h with ⟨A₁, A₂, hA₂, hEq, hPA₁, hPA₂⟩
  have hDiff : algebraMap ℤ[X] ℤ⟮X⟯ (F₁ * G₂ - G₁ * F₂) / algebraMap ℤ[X] ℤ⟮X⟯ (F₂ * G₂) =
      algebraMap ℤ[X] ℤ⟮X⟯ A₁ / algebraMap ℤ[X] ℤ⟮X⟯ A₂ := by
    rw [map_sub, map_mul, map_mul, map_mul, mul_comm (algebraMap ℤ[X] ℤ⟮X⟯ G₁),
      ← div_sub_div _ _ (RatFunc.algebraMap_ne_zero hF₂0) (RatFunc.algebraMap_ne_zero hG₂0), hEq]
  have hCross : (F₁ * G₂ - G₁ * F₂) * A₂ = A₁ * (F₂ * G₂) := RatFunc.algebraMap_injective ℤ <| by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero (mul_ne_zero hF₂0 hG₂0))
      (RatFunc.algebraMap_ne_zero hA₂)).mp hDiff
  let _ : NormalizedGCDMonoid ℤ[X] := Polynomial.normalizedGcdMonoid
  let d : ℤ[X] := GCDMonoid.gcd A₁ A₂
  have hd0 : d ≠ 0 := fun hd ↦ hA₂ (zero_dvd_iff.mp (hd ▸ GCDMonoid.gcd_dvd_right A₁ A₂))
  obtain ⟨A₁', hA₁'⟩ := GCDMonoid.gcd_dvd_left A₁ A₂
  obtain ⟨A₂', hA₂'⟩ := GCDMonoid.gcd_dvd_right A₁ A₂
  have hRel12 : IsRelPrime A₁' A₂' :=
    isRelPrime_div_gcd hd0 hA₁' hA₂' (fun _ h1 h2 ↦ GCDMonoid.dvd_gcd h1 h2)
  have hPA₁' : P ∣ A₁' :=
    (hPA₂.of_dvd_left ⟨A₂', hA₂'⟩).symm.dvd_of_dvd_mul_left (hA₁' ▸ hPA₁)
  have hCross' : (F₁ * G₂ - G₁ * F₂) * A₂' = A₁' * (F₂ * G₂) := mul_left_cancel₀ hd0 <| by
    calc d * ((F₁ * G₂ - G₁ * F₂) * A₂') = (F₁ * G₂ - G₁ * F₂) * (d * A₂') := by ring
      _ = (d * A₁') * (F₂ * G₂) := by rw [← hA₂', hCross, ← hA₁']
      _ = d * (A₁' * (F₂ * G₂)) := by ring
  have hA₂'Dvd : A₂' ∣ F₂ * G₂ :=
    hRel12.symm.dvd_of_dvd_mul_left ⟨F₁ * G₂ - G₁ * F₂, by linear_combination -hCross'⟩
  have hEvalDvd : A₂'.eval 1 ∣ F₂.eval 1 * G₂.eval 1 := by
    simpa [Polynomial.eval_mul] using Polynomial.eval_dvd hA₂'Dvd
  have hEvalA₂'Ne : A₂'.eval 1 ≠ 0 := fun h0 ↦
    mul_ne_zero hF₂ hG₂ (zero_dvd_iff.mp (h0 ▸ hEvalDvd))
  have hCopA₂' : (A₂'.eval 1).natAbs.Coprime M :=
    (hcF₂.mul_left hcG₂).coprime_dvd_left
      (by rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hEvalDvd)
  have hEvalCross : (F₁.eval 1 * G₂.eval 1 - G₁.eval 1 * F₂.eval 1) * A₂'.eval 1 =
      A₁'.eval 1 * (F₂.eval 1 * G₂.eval 1) := by
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using
      congrArg (Polynomial.eval (1 : ℤ)) hCross'
  have hSubQ : ((F₁.eval 1 : ℤ) : ℚ) / ((F₂.eval 1 : ℤ) : ℚ) -
      ((G₁.eval 1 : ℤ) : ℚ) / ((G₂.eval 1 : ℤ) : ℚ) =
      ((Int.sign (A₂'.eval 1) * A₁'.eval 1 : ℤ) : ℚ) / ((A₂'.eval 1).natAbs : ℚ) := by
    have hF₂Q : ((F₂.eval 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hF₂
    have hG₂Q : ((G₂.eval 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hG₂
    have hAbsQ : ((A₂'.eval 1).natAbs : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hEvalA₂'Ne)
    have hSignMul : Int.sign (A₂'.eval 1) * ((A₂'.eval 1).natAbs : ℤ) = A₂'.eval 1 :=
      Int.sign_mul_natAbs _
    have hSignSq : Int.sign (A₂'.eval 1) * Int.sign (A₂'.eval 1) = 1 := by
      rcases Int.sign_trichotomy (A₂'.eval 1) with hs | hs | hs
      · rw [hs]; rfl
      · exact (hEvalA₂'Ne (Int.sign_eq_zero_iff_zero.mp hs)).elim
      · rw [hs]; rfl
    have hCrossZ : (F₁.eval 1 * G₂.eval 1 - F₂.eval 1 * G₁.eval 1) *
        ((A₂'.eval 1).natAbs : ℤ) =
        (Int.sign (A₂'.eval 1) * A₁'.eval 1) * (F₂.eval 1 * G₂.eval 1) := by
      calc (F₁.eval 1 * G₂.eval 1 - F₂.eval 1 * G₁.eval 1) * ((A₂'.eval 1).natAbs : ℤ)
          = (F₁.eval 1 * G₂.eval 1 - G₁.eval 1 * F₂.eval 1) *
              ((Int.sign (A₂'.eval 1) * Int.sign (A₂'.eval 1)) *
                ((A₂'.eval 1).natAbs : ℤ)) := by
              rw [hSignSq, one_mul, mul_comm (F₂.eval 1) (G₁.eval 1)]
        _ = Int.sign (A₂'.eval 1) * ((F₁.eval 1 * G₂.eval 1 - G₁.eval 1 * F₂.eval 1) *
              (Int.sign (A₂'.eval 1) * ((A₂'.eval 1).natAbs : ℤ))) := by ring
        _ = (Int.sign (A₂'.eval 1) * A₁'.eval 1) * (F₂.eval 1 * G₂.eval 1) := by
              rw [hSignMul, hEvalCross]; ring
    rw [div_sub_div _ _ hF₂Q hG₂Q, div_eq_div_iff (mul_ne_zero hF₂Q hG₂Q) hAbsQ]
    simpa [Int.cast_mul, Int.cast_sub] using congrArg (Int.cast : ℤ → ℚ) hCrossZ
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
    (Int.natAbs_ne_zero.mpr hEvalA₂'Ne) hCopA₂' hSubQ
  exact ⟨hPair.1, hPair.2 (dvd_mul_of_dvd_right (hMP.trans (Polynomial.eval_dvd hPA₁')) _)⟩

end EvalOneRat

end PaperLib.RatFunc

namespace PaperLib.Polynomial

section CyclotomicCoprime
open scoped _root_.Polynomial
open _root_.Polynomial

/-- An element is relatively prime on the left to an irreducible polynomial iff the irreducible
polynomial does not divide it. -/
lemma isRelPrime_of_irreducible_right {R : Type*} [CommSemiring R] {a p : R[X]}
    (hp : Irreducible p) : IsRelPrime a p ↔ ¬ p ∣ a :=
  isRelPrime_comm.trans hp.isRelPrime_iff_not_dvd

/-- Over $\mathbb{Z}[X]$, a polynomial $a$ is relatively prime to $\Phi_n(X)$ ($n > 0$) iff
$\Phi_n(X) \nmid a$. -/
lemma isRelPrime_cyclotomic_iff_not_dvd {n : ℕ} (hn : 0 < n) {a : ℤ[X]} :
    IsRelPrime a (cyclotomic n ℤ) ↔ ¬ cyclotomic n ℤ ∣ a :=
  isRelPrime_of_irreducible_right (cyclotomic.irreducible hn)

private lemma aeval_complex_exp_eq_zero_of_cyclotomic_dvd {n : ℕ} (hn : 0 < n) {p : ℤ[X]}
    (hdvd : cyclotomic n ℤ ∣ p) :
    p.aeval (Complex.exp (2 * Real.pi * Complex.I / n)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hroot : (cyclotomic n ℤ).aeval ζ = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hζ.isRoot_cyclotomic hn
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg (aeval (R := ℤ) ζ) hq
  simpa [hroot] using hev

/-- For $n > 0$ and $m \ge 1$, $\Phi_n(X) \mid 1 - X^m$ in $\mathbb{Z}[X]$ iff $n \mid m$. -/
lemma cyclotomic_dvd_one_sub_X_pow_iff {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) :
    cyclotomic n ℤ ∣ 1 - X ^ m ↔ n ∣ m := by
  refine ⟨fun h ↦ ?_, fun hnm ↦ ?_⟩
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hζm : 1 - ζ ^ m = 0 := by
      simpa using aeval_complex_exp_eq_zero_of_cyclotomic_dvd hn h
    exact hζ.dvd_of_pow_eq_one m (sub_eq_zero.mp hζm).symm
  · have hprod := prod_cyclotomic_eq_X_pow_sub_one hm ℤ
    have hmem : n ∈ m.divisors := Nat.mem_divisors.mpr ⟨hnm, (Nat.succ_le_iff.mp hm).ne'⟩
    have hdvd : cyclotomic n ℤ ∣ X ^ m - 1 := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hmem
    simpa [neg_sub] using hdvd.neg_right

/-- Any nonzero constant polynomial $C(c) \in \mathbb{Z}[X]$ is relatively prime to $\Phi_n(X)$
for $n > 0$. -/
lemma isRelPrime_C_cyclotomic {n : ℕ} (hn : 0 < n) {c : ℤ} (hc : c ≠ 0) :
    IsRelPrime (C c) (cyclotomic n ℤ) := by
  rw [isRelPrime_cyclotomic_iff_not_dvd hn]
  intro hdvd
  have hdeg := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hc)
  rw [natDegree_C, natDegree_cyclotomic] at hdeg
  exact (Nat.totient_pos.mpr hn).not_ge hdeg

/-- The indeterminate $X \in \mathbb{Z}[X]$ is relatively prime to $\Phi_n(X)$ for $n > 0$. -/
lemma isRelPrime_X_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsRelPrime (X : ℤ[X]) (cyclotomic n ℤ) := by
  rw [isRelPrime_cyclotomic_iff_not_dvd hn]
  intro hdvd
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζ0 : ζ = 0 := by simpa using aeval_complex_exp_eq_zero_of_cyclotomic_dvd hn hdvd
  have hpow := hζ.pow_eq_one
  rw [hζ0, zero_pow hn.ne'] at hpow
  exact zero_ne_one hpow

/-- Every power $X^k \in \mathbb{Z}[X]$ is relatively prime to $\Phi_n(X)$ for $n > 0$. -/
lemma isRelPrime_X_pow_cyclotomic {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsRelPrime ((X : ℤ[X]) ^ k) (cyclotomic n ℤ) :=
  (isRelPrime_X_cyclotomic hn).pow_left

/-- For $n > 0$, $1 + X^n \in \mathbb{Z}[X]$ is relatively prime to $\Phi_n(X)$. -/
lemma isRelPrime_one_add_X_pow_self_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsRelPrime (1 + (X : ℤ[X]) ^ n) (cyclotomic n ℤ) := by
  rw [isRelPrime_cyclotomic_iff_not_dvd hn]
  intro hdvd
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h2 : (1 + ζ ^ n : ℂ) = 0 := by
    simpa using aeval_complex_exp_eq_zero_of_cyclotomic_dvd hn hdvd
  rw [hζ.pow_eq_one] at h2
  norm_num at h2

/-- For $n > 0$ and $k \ge 1$ with $n \nmid k$, $1 - X^k \in \mathbb{Z}[X]$ is relatively prime to
$\Phi_n(X)$. -/
lemma isRelPrime_one_sub_X_pow_cyclotomic {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hnk : ¬ n ∣ k) :
    IsRelPrime (1 - (X : ℤ[X]) ^ k) (cyclotomic n ℤ) :=
  (isRelPrime_cyclotomic_iff_not_dvd hn).mpr ((cyclotomic_dvd_one_sub_X_pow_iff hn hk).not.mpr hnk)

end CyclotomicCoprime

end PaperLib.Polynomial

namespace PaperLib.QAnalogue

section CyclotomicCoprime
open scoped _root_.Polynomial
open _root_.QAnalogue

/-- For $n > 0$ and $k \ge 1$ with $n \nmid k$, the polynomial $q$-integer $[k]_X \in \mathbb{Z}[X]$
is relatively prime to $\Phi_n(X)$. -/
lemma isRelPrime_polyQInt_cyclotomic {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hnk : ¬ n ∣ k) :
    IsRelPrime (polyQInt ℤ k) (Polynomial.cyclotomic n ℤ) := by
  have hdvd : polyQInt ℤ k ∣ 1 - (Polynomial.X : ℤ[X]) ^ k :=
    ⟨1 - Polynomial.X, by rw [mul_comm, polyQInt_def, one_sub_mul_qInt]⟩
  exact (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hk hnk).of_dvd_left hdvd

/-- For $n > 0$ and $k < n$, the universal $q$-Pochhammer polynomial
$(X; X)_k \in \mathbb{Z}[X]$ is relatively prime to $\Phi_n(X)$. -/
lemma isRelPrime_polyQPochhammer_cyclotomic {n k : ℕ} (hn : 0 < n) (hkn : k < n) :
    IsRelPrime (polyQPochhammer ℤ k) (Polynomial.cyclotomic n ℤ) := by
  rw [polyQPochhammer_def, qPochhammer_self_eq_prod_range]
  refine IsRelPrime.prod_left fun i hi ↦ ?_
  have hiLt : i < k := Finset.mem_range.mp hi
  exact Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn (Nat.succ_pos i)
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))

/-- For $n > 0$ and $k < n$, the polynomial $q$-factorial $[k]_X! \in \mathbb{Z}[X]$ is
relatively prime to $\Phi_n(X)$. -/
lemma isRelPrime_polyQFactorial_cyclotomic {n k : ℕ} (hn : 0 < n) (hkn : k < n) :
    IsRelPrime (polyQFactorial ℤ k) (Polynomial.cyclotomic n ℤ) := by
  rw [polyQFactorial_def, qFactorial_def]
  refine IsRelPrime.prod_left fun i hi ↦ ?_
  have hiLt : i < k := Finset.mem_range.mp hi
  exact isRelPrime_polyQInt_cyclotomic hn (Nat.succ_pos i)
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))

end CyclotomicCoprime

end PaperLib.QAnalogue

namespace PaperLib.RatFunc

section CyclotomicLocalization
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

/-- Every Laurent monomial $X^z \in \mathbb{Z}(X)$ ($z \in \mathbb{Z}$) is $\Phi_n(X)^r$-local
for all $n > 0$ and $r \in \mathbb{N}$. -/
lemma isQLocalAt_X_zpow_cyclotomic_pow {n : ℕ} (hn : 0 < n) (z : ℤ) (r : ℕ) :
    IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ r) ((X : ℤ⟮X⟯) ^ z) := by
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow]
    exact isQLocalAt_algebraMap _ _
  | negSucc k =>
    rw [zpow_negSucc, ← one_div, ← RatFunc.algebraMap_X, ← map_pow,
      ← map_one (algebraMap ℤ[X] ℤ⟮X⟯)]
    exact isQLocalAt_div_of_isRelPrime (pow_ne_zero _ Polynomial.X_ne_zero)
      (Polynomial.isRelPrime_X_pow_cyclotomic hn (k + 1)).pow_right

/-- For $n > 0$, $X^n \equiv 1 \pmod{\Phi_n(X)}$ in $\mathbb{Z}(X)$. -/
lemma qModEq_X_pow_self_cyclotomic {n : ℕ} (hn : 0 < n) :
    QModEq (Polynomial.cyclotomic n ℤ) ((X : ℤ⟮X⟯) ^ n) 1 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯),
    qModEq_algebraMap_iff, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private lemma qModEq_X_pow_mul_cyclotomic {n : ℕ} (hn : 0 < n) (m : ℤ) :
    QModEq (Polynomial.cyclotomic n ℤ) ((X : ℤ⟮X⟯) ^ (m * (n : ℤ))) 1 := by
  have hX0 : (X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hXnLoc : IsQLocalAt (Polynomial.cyclotomic n ℤ) ((X : ℤ⟮X⟯) ^ n) := by
    rw [← RatFunc.algebraMap_X, ← map_pow]
    exact isQLocalAt_algebraMap _ _
  cases m with
  | ofNat k =>
    have hpow : ((X : ℤ⟮X⟯) ^ (Int.ofNat k * (n : ℤ))) = ((X : ℤ⟮X⟯) ^ n) ^ k := by
      rw [Int.ofNat_eq_natCast, mul_comm, zpow_mul, zpow_natCast, zpow_natCast]
    rw [hpow]
    exact (QModEq.pow hXnLoc (isQLocalAt_one _) (qModEq_X_pow_self_cyclotomic hn) k).congr
      rfl (one_pow k)
  | negSucc k =>
    have hpow : QModEq (Polynomial.cyclotomic n ℤ) (((X : ℤ⟮X⟯) ^ n) ^ (k + 1)) 1 :=
      (QModEq.pow hXnLoc (isQLocalAt_one _) (qModEq_X_pow_self_cyclotomic hn) (k + 1)).congr
        rfl (one_pow (k + 1))
    have hloc : IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((X : ℤ⟮X⟯) ^ (Int.negSucc k * (n : ℤ))) := by
      simpa using isQLocalAt_X_zpow_cyclotomic_pow hn (Int.negSucc k * (n : ℤ)) 1
    have hmul := hpow.mul_left hloc
    have hprod : (X : ℤ⟮X⟯) ^ (Int.negSucc k * (n : ℤ)) * ((X : ℤ⟮X⟯) ^ n) ^ (k + 1) = 1 := by
      rw [← zpow_natCast ((X : ℤ⟮X⟯) ^ n), ← zpow_natCast (X : ℤ⟮X⟯), ← zpow_mul, ← zpow_add₀ hX0]
      have hexp : Int.negSucc k * (n : ℤ) + (n : ℤ) * ((k + 1 : ℕ) : ℤ) = 0 := by
        have hns : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
        rw [hns]
        ring
      rw [hexp, zpow_zero]
    exact hmul.symm.congr (mul_one _) hprod

/-- Exponent reduction modulo $\Phi_n(X)$ in $\mathbb{Z}(X)$: for $n > 0$ and $z, m \in \mathbb{Z}$,
$X^{z + m n} \equiv X^z \pmod{\Phi_n(X)}$. -/
theorem qModEq_X_zpow_add_mul_cyclotomic {n : ℕ} (hn : 0 < n) (z m : ℤ) :
    QModEq (Polynomial.cyclotomic n ℤ) ((X : ℤ⟮X⟯) ^ (z + m * (n : ℤ))) ((X : ℤ⟮X⟯) ^ z) := by
  have hX0 : (X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hsplit : (X : ℤ⟮X⟯) ^ (z + m * (n : ℤ)) = (X : ℤ⟮X⟯) ^ z * (X : ℤ⟮X⟯) ^ (m * (n : ℤ)) :=
    zpow_add₀ hX0 z (m * (n : ℤ))
  have hloc : IsQLocalAt (Polynomial.cyclotomic n ℤ) ((X : ℤ⟮X⟯) ^ z) := by
    simpa using isQLocalAt_X_zpow_cyclotomic_pow hn z 1
  exact ((qModEq_X_pow_mul_cyclotomic hn m).mul_left hloc).congr hsplit.symm (mul_one _)

/-- Benchmark separation witness: $1 / (1 + X)$ is not $\Phi_2(X)$-local in $\mathbb{Z}(X)$. -/
theorem not_isQLocalAt_cyclotomic_two_div_one_add_X :
    ¬ IsQLocalAt (Polynomial.cyclotomic 2 ℤ) (1 / (1 + (X : ℤ⟮X⟯))) := by
  rintro ⟨A₁, A₂, hA₂, hEq, hrel⟩
  have hcyc : Polynomial.cyclotomic 2 ℤ = 1 + Polynomial.X := by
    rw [Polynomial.cyclotomic_two, add_comm]
  have h1X : (1 + (X : ℤ⟮X⟯)) = algebraMap ℤ[X] ℤ⟮X⟯ (1 + Polynomial.X) := by
    rw [map_add, map_one, RatFunc.algebraMap_X]
  have h1X0 : (1 + Polynomial.X : ℤ[X]) ≠ 0 := by
    rw [← hcyc]
    exact Polynomial.cyclotomic_ne_zero 2 ℤ
  rw [h1X, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯),
    div_eq_div_iff (RatFunc.algebraMap_ne_zero h1X0) (RatFunc.algebraMap_ne_zero hA₂),
    map_one, one_mul, ← map_mul] at hEq
  have hA₂Eq : A₂ = A₁ * (1 + Polynomial.X) := RatFunc.algebraMap_injective ℤ hEq
  have hdvd : Polynomial.cyclotomic 2 ℤ ∣ A₂ := ⟨A₁, by rw [hA₂Eq, hcyc, mul_comm]⟩
  exact (Polynomial.isRelPrime_cyclotomic_iff_not_dvd (by decide)).mp hrel hdvd

/-- Benchmark sharpness witness for `PaperLib.RatFunc.qModEq_eval_one_rat`: omitting denominator
coprimality to $M$ fails at $F_2 = 2$, $P = \Phi_2(X)$, $M = 2$, where
$(X + 1)/2 \equiv 0 \pmod{\Phi_2(X)}$ in $\mathbb{Z}(X)$ yet $1 \not\equiv 0 \pmod{2}$ in
$\mathbb{Q}$. -/
theorem not_qModEq_eval_one_rat_without_coprime :
    QModEq (Polynomial.cyclotomic 2 ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (Polynomial.X + 1) / algebraMap ℤ[X] ℤ⟮X⟯ (Polynomial.C 2))
      (algebraMap ℤ[X] ℤ⟮X⟯ 0 / algebraMap ℤ[X] ℤ⟮X⟯ 1) ∧
      ¬ Rat.QModEq 2 ((((Polynomial.X + 1 : ℤ[X]).eval 1 : ℤ) : ℚ) /
          (((Polynomial.C (2 : ℤ)).eval 1 : ℤ) : ℚ))
        ((((0 : ℤ[X]).eval 1 : ℤ) : ℚ) / (((1 : ℤ[X]).eval 1 : ℤ) : ℚ)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨Polynomial.X + 1, Polynomial.C 2, Polynomial.C_ne_zero.mpr (by decide), by simp, ?_, ?_⟩
    · rw [Polynomial.cyclotomic_two]
    · exact Polynomial.isRelPrime_C_cyclotomic (by decide) (by decide)
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_zero]
    norm_num [Rat.qModEq_iff]

end CyclotomicLocalization

end PaperLib.RatFunc

namespace PaperLib.QAnalogue

section QChuVandermonde
open _root_.QAnalogue

/-- The characteristic-free $q$-Chu--Vandermonde identity in any commutative semiring `A`:
$\binom{m + n}{k}_q = \sum_{j = 0}^k q^{(m - j)(k - j)} \binom{m}{j}_q \binom{n}{k - j}_q$. -/
theorem qBinom_add {A : Type*} [CommSemiring A] (q : A) (m n k : ℕ) :
    qBinom q (m + n) k =
      ∑ j ∈ Finset.range (k + 1),
        q ^ ((m - j) * (k - j)) * qBinom q m j * qBinom q n (k - j) := by
  induction n generalizing k with
  | zero =>
    rw [add_zero, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_mul,
      qBinom_zero_right, mul_one]
    have hzero : ∑ j ∈ Finset.range k,
        q ^ ((m - j) * (k - j)) * qBinom q m j * qBinom q 0 (k - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [qBinom_eq_zero_of_lt q (by omega : 0 < k - j), mul_zero]
    rw [hzero, zero_add]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rw [← add_assoc, qBinom_succ_succ', ih (r + 1), ih r]
      rw [Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ (fun j ↦
        q ^ ((m - j) * (r + 1 - j)) * qBinom q m j * qBinom q (n + 1) (r + 1 - j)) (r + 1),
        Nat.sub_self, mul_zero, pow_zero, one_mul, qBinom_zero_right, qBinom_zero_right,
        mul_one]
      have hsplit : ∑ j ∈ Finset.range (r + 1),
          q ^ ((m - j) * (r + 1 - j)) * qBinom q m j * qBinom q (n + 1) (r + 1 - j) =
          (∑ j ∈ Finset.range (r + 1),
            q ^ ((m - j) * (r + 1 - j)) * qBinom q m j * qBinom q n (r + 1 - j)) +
          ∑ j ∈ Finset.range (r + 1),
            q ^ ((m - j) * (r + 1 - j)) * qBinom q m j *
              (q ^ (n - (r - j)) * qBinom q n (r - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show r + 1 - j = (r - j) + 1 by omega, qBinom_succ_succ' q n (r - j), mul_add]
      rw [hsplit, Finset.mul_sum]
      have htail :
          ∑ j ∈ Finset.range (r + 1),
            q ^ ((m - j) * (r + 1 - j)) * qBinom q m j *
              (q ^ (n - (r - j)) * qBinom q n (r - j)) =
          ∑ j ∈ Finset.range (r + 1),
            q ^ (m + n - r) * (q ^ ((m - j) * (r - j)) * qBinom q m j * qBinom q n (r - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases le_or_gt j m with hjm | hmj
        · rcases le_or_gt (r - j) n with hrn | hnr
          · have hexp : (m - j) * (r + 1 - j) + (n - (r - j)) =
                (m + n - r) + (m - j) * (r - j) := by
              rw [show r + 1 - j = (r - j) + 1 by omega, mul_add, mul_one]
              omega
            calc q ^ ((m - j) * (r + 1 - j)) * qBinom q m j *
                  (q ^ (n - (r - j)) * qBinom q n (r - j))
                = q ^ ((m - j) * (r + 1 - j) + (n - (r - j))) *
                    (qBinom q m j * qBinom q n (r - j)) := by rw [pow_add]; ring
              _ = q ^ (m + n - r) *
                    (q ^ ((m - j) * (r - j)) * qBinom q m j * qBinom q n (r - j)) := by
                  rw [hexp, pow_add]; ring
          · simp [qBinom_eq_zero_of_lt q hnr]
        · simp [qBinom_eq_zero_of_lt q hmj]
      rw [htail]
      ring

end QChuVandermonde

section CyclotomicTruncations
open scoped _root_.Polynomial _root_.RatFunc
open _root_.QAnalogue

private lemma two_mul_tri_div_two (k : ℕ) : k * (k + 1) / 2 * 2 = k * (k + 1) := by
  have hk : k * (k + 1) = (k + 1) * (k + 1 - 1) := by rw [Nat.add_sub_cancel, mul_comm]
  rw [hk]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd

private lemma two_mul_pred_tri_div_two (k : ℕ) : k * (k - 1) / 2 * 2 = k * (k - 1) :=
  Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd

private lemma prod_zpow_eq_zpow_sum {ι : Type*} {G : Type*} [CommGroupWithZero G]
    {x : G} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private lemma polyQBinom_mul_polyQPochhammer (m k : ℕ) :
    polyQBinom ℤ m k * polyQPochhammer ℤ k =
      ∏ j ∈ Finset.range k, (1 - (Polynomial.X : ℤ[X]) ^ (m - j)) := by
  rcases lt_or_ge m k with hmk | hkm
  · have hL : polyQBinom ℤ m k = 0 := by rw [polyQBinom_def]; exact qBinom_eq_zero_of_lt _ hmk
    have hR : ∏ j ∈ Finset.range k, (1 - (Polynomial.X : ℤ[X]) ^ (m - j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (by simp)
    rw [hL, zero_mul, hR]
  · refine (isRegular_polyQPochhammer ℤ (m - k)).right ?_
    have hL : (polyQBinom ℤ m k * polyQPochhammer ℤ k) * polyQPochhammer ℤ (m - k) =
        polyQPochhammer ℤ m := by
      simp only [polyQPochhammer_def, qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
        ← polyQFactorial_def]
      calc polyQBinom ℤ m k * ((1 - Polynomial.X) ^ k * polyQFactorial ℤ k) *
            ((1 - Polynomial.X) ^ (m - k) * polyQFactorial ℤ (m - k))
          = ((1 - Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m - k)) *
              (polyQBinom ℤ m k * (polyQFactorial ℤ k * polyQFactorial ℤ (m - k))) := by ring
        _ = (1 - Polynomial.X) ^ m * polyQFactorial ℤ m := by
            rw [← pow_add, Nat.add_sub_of_le hkm, polyQBinom_def, polyQFactorial_def,
              polyQFactorial_def, polyQFactorial_def, qBinom_mul_qFactorial _ hkm]
    have hR1 : polyQPochhammer ℤ m = polyQPochhammer ℤ (m - k) *
        qPochhammer ((Polynomial.X : ℤ[X]) * (Polynomial.X : ℤ[X]) ^ (m - k))
          (Polynomial.X : ℤ[X]) k := by
      conv_lhs => rw [← Nat.sub_add_cancel hkm, polyQPochhammer_def, qPochhammer_add,
        ← polyQPochhammer_def]
    have hR2 : qPochhammer ((Polynomial.X : ℤ[X]) * (Polynomial.X : ℤ[X]) ^ (m - k))
        (Polynomial.X : ℤ[X]) k = ∏ j ∈ Finset.range k, (1 - (Polynomial.X : ℤ[X]) ^ (m - j)) := by
      rw [qPochhammer_def, ← Finset.prod_range_reflect _ k]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : m - k + 1 + (k - 1 - j) = m - j := by omega
      rw [← pow_succ', ← pow_add, hexp]
    exact hL.trans (hR1.trans (by rw [hR2, mul_comm]))

private lemma prod_range_one_sub_X_pow_sub_eq {m k : ℕ} (hk : 1 ≤ k) :
    ∏ j ∈ Finset.range k, (1 - (Polynomial.X : ℤ[X]) ^ (m - j)) =
      (1 - (Polynomial.X : ℤ[X]) ^ m) *
        ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (m - i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.prod_range_succ, ih (Nat.succ_pos k), Nat.add_sub_cancel,
        show k + 1 + 1 - 1 = k + 1 from rfl, Finset.prod_Icc_succ_top (by omega), mul_assoc]

private lemma polyQPochhammer_eq_prod_Icc_mul {k : ℕ} (hk : 1 ≤ k) :
    polyQPochhammer ℤ k =
      (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ i)) *
        (1 - (Polynomial.X : ℤ[X]) ^ k) := by
  rw [polyQPochhammer_def, qPochhammer_self_eq_prod_Icc]
  nth_rw 1 [show k = (k - 1) + 1 by omega]
  rw [Finset.prod_Icc_succ_top (by omega), Nat.sub_add_cancel hk]

private lemma sum_Icc_one_to_pred (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℤ) = ((k * (k - 1) / 2 : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      have h1 := two_mul_tri_div_two k
      have h2 := two_mul_tri_div_two (k + 1)
      rw [mul_comm] at h1
      rw [show k + 1 + 1 = k + 2 from rfl, mul_comm (k + 1) (k + 2)] at h2
      have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      have hnat : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by omega
      rw [hnat]; push_cast; ring

private lemma qModEq_one_sub_X_pow_sub_cyclotomic {n i c : ℕ} (hn : 0 < n) (hic : i ≤ c * n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hexp : ((c * n - i : ℕ) : ℤ) = -(i : ℤ) + (c : ℤ) * (n : ℤ) := by omega
  have hred : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) ((RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      ((RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) := by
    rw [← zpow_natCast, hexp]
    exact RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn (-(i : ℤ)) c
  have hrhs : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) =
      -(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
    have hi : (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (RatFunc.X : ℤ⟮X⟯) ^ i = 1 := by
      rw [← zpow_natCast (RatFunc.X : ℤ⟮X⟯) i, ← zpow_add₀ hX0, neg_add_cancel, zpow_zero]
    linear_combination -hi
  exact ((RatFunc.qModEq_refl (Polynomial.cyclotomic n ℤ) 1).sub hred).congr rfl hrhs

private lemma qModEq_prod_Icc_sub_cyclotomic {n k c : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hc : 1 ≤ c) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i)))
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
  have hn : 0 < n := by omega
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hloc : ∀ i ∈ Finset.Icc 1 (k - 1),
      RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i)) := by
    intro i _
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
    exact RatFunc.isQLocalAt_algebraMap _ _
  have hterm : ∀ i ∈ Finset.Icc 1 (k - 1),
      RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
        (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
    intro i hi
    have hiLt : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    have hncn : n ≤ c * n := Nat.le_mul_of_pos_left n hc
    exact qModEq_one_sub_X_pow_sub_cyclotomic hn (by omega)
  have hrearr :
      ∏ i ∈ Finset.Icc 1 (k - 1),
          (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) =
        (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
    have hneg : ∀ i : ℕ, -(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) =
        (-1 : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := fun i ↦ by
      ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← mul_assoc]
    congr 2
    rw [prod_zpow_eq_zpow_sum hX0, Finset.sum_neg_distrib, sum_Icc_one_to_pred]
  exact (RatFunc.QModEq.prod (Finset.Icc 1 (k - 1)) hloc hterm).congr rfl hrearr

private lemma prod_Icc_one_sub_X_pow_ne_zero (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : i ≠ 0)] at h1

private lemma one_sub_X_pow_ne_zero_ratFunc {k : ℕ} (hk : 1 ≤ k) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : k ≠ 0)] at h1

private lemma qModEq_polyQBinom_mul_cyclotomic_sq {n k c : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hc : 1 ≤ c) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (c * n) k))
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
  have hn : 0 < n := by omega
  have hcn : 1 ≤ c * n := by nlinarith
  let u : ℤ⟮X⟯ := (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n)) / algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ k)
  have hu : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) u := by
    refine ⟨1 - Polynomial.X ^ (c * n), polyQPochhammer ℤ k,
      (isRegular_polyQPochhammer ℤ k).ne_zero, ?_,
      (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hcn).mpr (dvd_mul_left n c),
      isRelPrime_polyQPochhammer_cyclotomic hn hkn⟩
    simp [u]
  have hlift := (qModEq_prod_Icc_sub_cyclotomic hk hkn hc).mul_of_isQCongruentZero hu
  have hpoch0 : algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ k) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (isRegular_polyQPochhammer ℤ k).ne_zero
  have hL : u * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (c * n) k) := by
    have hpoly := polyQBinom_mul_polyQPochhammer (c * n) k
    rw [prod_range_one_sub_X_pow_sub_eq hk] at hpoly
    have hmap := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) hpoly
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at hmap
    have hdiv := (eq_div_iff hpoch0).mpr hmap
    dsimp only [u]
    rw [hdiv]; ring
  have hR : u * ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) =
      (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
    have hpochFact : algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ k) =
        (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) *
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
      have hmap := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) (polyQPochhammer_eq_prod_Icc_mul hk)
      simpa [map_mul, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hmap
    have hpne := prod_Icc_one_sub_X_pow_ne_zero k
    have hkne := one_sub_X_pow_ne_zero_ratFunc hk
    dsimp only [u]
    rw [hpochFact]
    field_simp [hpne, hkne]
  exact hlift.congr hL hR

/-- Second-order cyclotomic truncation of $\binom{n}{k}_X$ modulo $\Phi_n(X)^2$ for
$1 \le k < n$. -/
theorem qModEq_polyQBinom_cyclotomic_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n k))
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
  simpa using qModEq_polyQBinom_mul_cyclotomic_sq hk hkn le_rfl

/-- Alternative second-order cyclotomic truncation of $\binom{n}{k}_X$ modulo $\Phi_n(X)^2$ with
denominator $1 - X^{n - k}$ for $1 \le k < n$. -/
theorem qModEq_polyQBinom_sub_cyclotomic_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n k))
      ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) := by
  have hn : 0 < n := by omega
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hk0 : (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := one_sub_X_pow_ne_zero_ratFunc hk
  have hnk1 : 1 ≤ n - k := by omega
  have hnk0 : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) ≠ 0 := one_sub_X_pow_ne_zero_ratFunc hnk1
  let den : ℤ[X] := (1 - Polynomial.X ^ k) * (1 - Polynomial.X ^ (n - k))
  have hdenNe : den ≠ 0 := mul_ne_zero
    (fun h ↦ hk0 (by have h' := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h
                     simpa [RatFunc.algebraMap_X] using h'))
    (fun h ↦ hnk0 (by have h' := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h
                      simpa [RatFunc.algebraMap_X] using h'))
  have hrelDen : IsRelPrime den (Polynomial.cyclotomic n ℤ) :=
    (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hk
        (Nat.not_dvd_of_pos_of_lt hk hkn)).mul_left
      (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hnk1
        (Nat.not_dvd_of_pos_of_lt hnk1 (by omega)))
  let u₀ : ℤ⟮X⟯ := (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) /
    ((1 - (RatFunc.X : ℤ⟮X⟯) ^ k) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)))
  have hu₀ : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) u₀ := by
    refine ⟨1 - Polynomial.X ^ n, den, hdenNe, ?_,
      (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl, hrelDen⟩
    simp [u₀, den]
  have hsub : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))
      (-(RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
    simpa using qModEq_one_sub_X_pow_sub_cyclotomic hn (by omega : k ≤ 1 * n)
  have hloc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) :=
    ((RatFunc.isQLocalAt_one _).neg.pow (k - 1)).mul
      ((RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn _ 1).of_dvd (by simp))
  have hEqR :
      (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          (-(RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) =
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
    have hpow1 : (-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) = (-1 : ℤ⟮X⟯) ^ k := by
      rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk]
    have hexp : -((k * (k - 1) / 2 : ℕ) : ℤ) + -(k : ℤ) =
        -((k * (k + 1) / 2 : ℕ) : ℤ) := by
      have hd1 := two_mul_pred_tri_div_two k
      have hd2 := two_mul_tri_div_two k
      have hkm : k * (k - 1) + 2 * k = k * (k + 1) := by
        cases k with | zero => omega | succ m => simp; ring
      omega
    calc _ = ((-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯)) *
            ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ))) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by ring
      _ = _ := by rw [hpow1, ← zpow_add₀ hX0, hexp]
  have hlift := ((hsub.mul_left hloc).congr rfl hEqR).mul_of_isQCongruentZero hu₀
  have hL : u₀ * ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) =
      (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
    dsimp only [u₀]; field_simp [hk0, hnk0]
  have hR : u₀ * ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) =
      (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) := by
    dsimp only [u₀]; field_simp [hk0, hnk0]
  exact (qModEq_polyQBinom_cyclotomic_sq hk hkn).trans (hlift.congr hL hR)

/-- Second-order cyclotomic truncation of $\binom{2n}{k}_X$ modulo $\Phi_n(X)^2$ for
$1 \le k < n$. -/
theorem qModEq_polyQBinom_two_mul_cyclotomic_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) k))
      (2 * (-1 : ℤ⟮X⟯) ^ (k - 1) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
  have hn : 0 < n := by omega
  have hstep1 := qModEq_polyQBinom_mul_cyclotomic_sq hk hkn (by decide : 1 ≤ 2)
  have h2n : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n)) (2 * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
    rw [RatFunc.qModEq_def, show (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n)) -
        2 * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) = -((1 - (RatFunc.X : ℤ⟮X⟯) ^ n) *
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) by rw [mul_comm 2 n, pow_mul]; ring]
    have hzero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
      rw [← RatFunc.qModEq_zero_iff, ← RatFunc.algebraMap_X, ← map_pow,
        ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub, ← map_zero (algebraMap ℤ[X] ℤ⟮X⟯),
        RatFunc.qModEq_algebraMap_iff, sub_zero]
      exact (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
    exact (hzero.mul_self_sq hzero).neg
  have hcoefLoc : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) /
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
    rw [div_eq_mul_inv]
    refine (((RatFunc.isQLocalAt_one _).neg.pow (k - 1)).mul
      (RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn _ 2)).mul ?_
    rw [← one_div]
    refine (RatFunc.isQLocalAt_pow_iff (by omega : 1 ≤ 2)).mpr ?_
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
    refine RatFunc.isQLocalAt_div_of_isRelPrime (fun h0 ↦ one_sub_X_pow_ne_zero_ratFunc hk
      (by have := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h0; simpa [RatFunc.algebraMap_X] using this)) ?_
    exact Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hk
      (Nat.not_dvd_of_pos_of_lt hk hkn)
  have hL1 : (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) =
      ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) /
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n)) := by ring
  have hR2 : ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) /
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) * (2 * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) =
      2 * (-1 : ℤ⟮X⟯) ^ (k - 1) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by ring
  exact (hstep1.congr rfl hL1).trans ((h2n.mul_left hcoefLoc).congr rfl hR2)

end CyclotomicTruncations

section Tauraso
open scoped _root_.Polynomial _root_.RatFunc
open _root_.QAnalogue

private lemma two_mul_pent_div_two (r : ℕ) : r * (3 * r - 1) / 2 * 2 = r * (3 * r - 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) - 1), by ring⟩
  · refine Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
    rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring

private lemma two_mul_pent_plus_div_two (r : ℕ) : r * (3 * r + 1) / 2 * 2 = r * (3 * r + 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) + 1), by ring⟩
  · exact Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 2), by ring⟩

/-- Tauraso's reflection divisibility: for $1 \le k < n$, $\Phi_n(X)$ divides
$\binom{2k - 1}{k}_X - (-1)^k X^{k(3k - 1)/2} \binom{n - k}{k}_X$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_polyQBinom_two_mul_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Polynomial.cyclotomic n ℤ ∣
      polyQBinom ℤ (2 * k - 1) k -
        (-1 : ℤ[X]) ^ k * Polynomial.X ^ (k * (3 * k - 1) / 2) * polyQBinom ℤ (n - k) k := by
  have hn : 0 < n := by omega
  have hrelPoch : IsRelPrime (polyQPochhammer ℤ k) (Polynomial.cyclotomic n ℤ) :=
    isRelPrime_polyQPochhammer_cyclotomic hn hkn
  rcases lt_or_ge n (2 * k) with hlt | hle
  · have hzero : polyQBinom ℤ (n - k) k = 0 := by
      rw [polyQBinom_def]; exact qBinom_eq_zero_of_lt _ (by omega)
    rw [hzero, mul_zero, sub_zero]
    have hdvdProd : Polynomial.cyclotomic n ℤ ∣
        polyQBinom ℤ (2 * k - 1) k * polyQPochhammer ℤ k := by
      rw [polyQBinom_mul_polyQPochhammer]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega :
        2 * k - 1 - n < k)))
      rw [show 2 * k - 1 - (2 * k - 1 - n) = n by omega]
      exact (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
    exact hrelPoch.symm.dvd_of_dvd_mul_right hdvdProd
  · have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    have hpoly1 : polyQBinom ℤ (2 * k - 1) k * polyQPochhammer ℤ k =
        ∏ j ∈ Finset.range k, (1 - (Polynomial.X : ℤ[X]) ^ (k + j)) := by
      rw [polyQBinom_mul_polyQPochhammer, ← Finset.prod_range_reflect _ k]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show 2 * k - 1 - (k - 1 - j) = k + j by omega]
    have hloc : ∀ j ∈ Finset.range k,
        RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k - j)) :=
      fun j _ ↦ by rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯),
        ← map_sub]; exact RatFunc.isQLocalAt_algebraMap _ _
    have hterm : ∀ j ∈ Finset.range k,
        RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k - j))
          (-(RatFunc.X : ℤ⟮X⟯) ^ (-((k + j : ℕ) : ℤ)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j))) := fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show n - k - j = 1 * n - (k + j) by omega]
      exact qModEq_one_sub_X_pow_sub_cyclotomic hn (by omega)
    have hsumExp : ∑ j ∈ Finset.range k, ((k + j : ℕ) : ℤ) =
        ((k * (3 * k - 1) / 2 : ℕ) : ℤ) := by
      have hnat : ∑ j ∈ Finset.range k, (k + j) = k * (3 * k - 1) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.sum_range_id]
        have hd1 := two_mul_pred_tri_div_two k
        have hd2 := two_mul_pent_div_two k
        have heq : 2 * (k * k) + k * (k - 1) = k * (3 * k - 1) := by
          cases k with
          | zero => omega
          | succ m => rw [Nat.add_sub_cancel, show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring
        omega
      rw [← hnat]; push_cast; rfl
    have hrearr :
        (∏ j ∈ Finset.range k, (-(RatFunc.X : ℤ⟮X⟯) ^ (-((k + j : ℕ) : ℤ)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j)))) =
          (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)) *
            ∏ j ∈ Finset.range k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j)) := by
      have hneg : ∀ j : ℕ, -(RatFunc.X : ℤ⟮X⟯) ^ (-((k + j : ℕ) : ℤ)) *
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j)) =
          (-1 : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ (-((k + j : ℕ) : ℤ)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j))) := fun j ↦ by ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc]
      congr 2
      rw [prod_zpow_eq_zpow_sum hX0, Finset.sum_neg_distrib, hsumExp]
    have hcoefLoc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ ((k * (3 * k - 1) / 2 : ℕ) : ℤ)) :=
      ((RatFunc.isQLocalAt_one _).neg.pow k).mul
        ((RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn _ 1).of_dvd (by simp))
    have hmul := (((RatFunc.QModEq.prod (Finset.range k) hloc hterm).congr rfl hrearr).mul_left
      hcoefLoc).symm
    have hL : (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ ((k * (3 * k - 1) / 2 : ℕ) : ℤ) *
          ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)) *
            ∏ j ∈ Finset.range k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j))) =
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k * polyQPochhammer ℤ k) := by
      have hsign : (-1 : ℤ⟮X⟯) ^ k * (-1 : ℤ⟮X⟯) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hxp : (RatFunc.X : ℤ⟮X⟯) ^ ((k * (3 * k - 1) / 2 : ℕ) : ℤ) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_add₀ hX0, add_neg_cancel, zpow_zero]
      have hmap := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) hpoly1
      simp only [map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at hmap
      rw [hmap]
      calc _ = ((-1 : ℤ⟮X⟯) ^ k * (-1 : ℤ⟮X⟯) ^ k) *
              ((RatFunc.X : ℤ⟮X⟯) ^ ((k * (3 * k - 1) / 2 : ℕ) : ℤ) *
                (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ))) *
              ∏ j ∈ Finset.range k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (k + j)) := by ring
        _ = _ := by rw [hsign, hxp, one_mul, one_mul]
    have hR : (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ ((k * (3 * k - 1) / 2 : ℕ) : ℤ) *
          ∏ j ∈ Finset.range k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k - j)) =
        algebraMap ℤ[X] ℤ⟮X⟯ ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (k * (3 * k - 1) / 2) *
          polyQBinom ℤ (n - k) k * polyQPochhammer ℤ k) := by
      have hmap := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) (polyQBinom_mul_polyQPochhammer (n - k) k)
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_neg,
        RatFunc.algebraMap_X] at hmap ⊢
      rw [← hmap, zpow_natCast]; ring
    have hpolyMod := hmul.congr hL hR
    rw [RatFunc.qModEq_algebraMap_iff] at hpolyMod
    exact hrelPoch.symm.dvd_of_dvd_mul_right (by simpa [sub_mul] using hpolyMod)

/-- Tauraso's reflection congruence modulo $\Phi_n(X)$ in $\mathbb{Z}(X)$ for $1 \le k < n$. -/
theorem qModEq_polyQBinom_two_mul_sub_one_cyclotomic {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k))
      ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (3 * k - 1) / 2) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
  have hdvd := cyclotomic_dvd_polyQBinom_two_mul_sub_one hk hkn
  rw [← RatFunc.qModEq_algebraMap_iff] at hdvd
  simpa [map_mul, map_pow, map_neg, map_one, RatFunc.algebraMap_X] using hdvd

end Tauraso

section SchurPentagonal
open _root_.QAnalogue

private def schurA {A : Type*} [CommRing A] (q : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k

private def schurB {A : Type*} [CommRing A] (q : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n - k) k

private lemma schurA_eq_sum_of_le {A : Type*} [CommRing A] (q : A) {n N : ℕ}
    (hN : n / 2 + 1 ≤ N) :
    schurA q n =
      ∑ k ∈ Finset.range N, (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k := by
  unfold schurA
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hge : n / 2 + 1 ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
  rw [qBinom_eq_zero_of_lt q (by omega), mul_zero]

private lemma schurB_eq_sum_of_le {A : Type*} [CommRing A] (q : A) {n N : ℕ}
    (hN : n / 2 + 1 ≤ N) :
    schurB q n =
      ∑ k ∈ Finset.range N, (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n - k) k := by
  unfold schurB
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hge : n / 2 + 1 ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
  rw [qBinom_eq_zero_of_lt q (by omega), mul_zero]

private lemma schurA_add_two {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    schurA q (n + 2) = schurB q (n + 1) - schurB q n := by
  rw [schurA_eq_sum_of_le q (by omega : (n + 2) / 2 + 1 ≤ n + 2),
    schurB_eq_sum_of_le q (by omega : (n + 1) / 2 + 1 ≤ n + 2),
    schurB_eq_sum_of_le q (by omega : n / 2 + 1 ≤ n + 1),
    Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' (fun k ↦
      (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n + 1 - k) k) (n + 1)]
  simp only [Nat.sub_zero, pow_zero, Nat.zero_mul, Nat.zero_div, one_mul, qBinom_zero_right]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 1 - 1) / 2) *
        qBinom q (n + 2 - (k + 1)) (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
        qBinom q (n + 1 - (k + 1)) (k + 1)) -
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n - k) k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp1 : (k + 1) * (k + 1 - 1) / 2 + (k + 1) = (k + 1) * (k + 1 + 1) / 2 := by
      rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl]
      have hd1 := two_mul_tri_div_two k
      have hd2 := two_mul_tri_div_two (k + 1)
      rw [show k + 1 + 1 = k + 2 from rfl] at hd2
      rw [mul_comm (k + 1) k]
      have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    have hexp2 : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
      rw [Nat.add_sub_cancel, mul_comm]
    rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, qBinom_succ_succ q (n - k) k,
      show n + 1 - (k + 1) = n - k by omega, pow_succ' (-1 : A) k]
    calc _ = (-1 : A) * (-1 : A) ^ k * (q ^ ((k + 1) * (k + 1 - 1) / 2) * q ^ (k + 1)) *
            qBinom q (n - k) (k + 1) -
          (-1 : A) ^ k * q ^ ((k + 1) * (k + 1 - 1) / 2) * qBinom q (n - k) k := by ring
      _ = _ := by rw [← pow_add, hexp1, hexp2]
  rw [hsum]; ring

private lemma schurB_add_two {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    schurB q (n + 2) = schurB q (n + 1) - q ^ (n + 1) * schurA q n := by
  rw [schurB_eq_sum_of_le q (by omega : (n + 2) / 2 + 1 ≤ n + 2),
    schurB_eq_sum_of_le q (by omega : (n + 1) / 2 + 1 ≤ n + 2),
    schurA_eq_sum_of_le q (by omega : n / 2 + 1 ≤ n + 1),
    Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' (fun k ↦
      (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n + 1 - k) k) (n + 1)]
  simp only [Nat.sub_zero, pow_zero, Nat.zero_mul, Nat.zero_div, one_mul, qBinom_zero_right]
  rw [Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
        qBinom q (n + 2 - (k + 1)) (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
        qBinom q (n + 1 - (k + 1)) (k + 1)) -
      ∑ k ∈ Finset.range (n + 1),
        q ^ (n + 1) * ((-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, qBinom_succ_succ' q (n - k) k,
      show n + 1 - (k + 1) = n - k by omega]
    rcases le_or_gt (2 * k) n with h2k | h2k
    · rw [show k + 1 + 1 = k + 2 from rfl]
      have hexp : (k + 1) * (k + 2) / 2 + (n - k - k) = (n + 1) + k * (k - 1) / 2 := by
        have hd1 := two_mul_pred_tri_div_two k
        have hd2 := two_mul_tri_div_two (k + 1)
        rw [show k + 1 + 1 = k + 2 from rfl] at hd2
        have htri : (k + 1) * (k + 2) = k * (k - 1) + 4 * k + 2 := by
          cases k with | zero => simp | succ m => simp; ring
        omega
      rw [pow_succ' (-1 : A) k]
      calc _ = (-1 : A) * (-1 : A) ^ k * q ^ ((k + 1) * (k + 2) / 2) *
              qBinom q (n - k) (k + 1) -
            (-1 : A) ^ k * (q ^ ((k + 1) * (k + 2) / 2) * q ^ (n - k - k)) *
              qBinom q (n - k) k := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
    · simp [qBinom_eq_zero_of_lt q (by omega : n - k < k)]
  rw [hsum]; ring

private lemma schurA_add_three {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    schurA q (n + 3) = -(q ^ (n + 1) * schurA q n) := by
  rw [show n + 3 = (n + 1) + 2 from rfl, schurA_add_two q (n + 1), schurB_add_two q n]; ring

/-- Schur's finite pentagonal polynomial identity in any commutative ring `A`. -/
theorem sum_alternating_pow_qBinom_sub {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
      if n % 3 = 0 then
        (-1 : A) ^ (n / 3) * q ^ ((n / 3) * (3 * (n / 3) - 1) / 2)
      else if n % 3 = 1 then
        (-1 : A) ^ (n / 3) * q ^ ((n / 3) * (3 * (n / 3) + 1) / 2)
      else 0 := by
  change schurA q n = _
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases lt_or_ge n 3 with hlt | hge
  · interval_cases n <;> simp [schurA, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [schurA_add_three, ih m (by omega), Nat.add_mod_right,
      show (m + 3) / 3 = m / 3 + 1 by omega]
    split_ifs with h0 h1
    · set r := m / 3
      have _hm : m = 3 * r := by omega
      have hexp : (r + 1) * (3 * (r + 1) - 1) / 2 = (m + 1) + r * (3 * r - 1) / 2 := by
        have hd1 := two_mul_pent_div_two r
        have hd2 := two_mul_pent_div_two (r + 1)
        have heq : (r + 1) * (3 * (r + 1) - 1) = 2 * (3 * r + 1) + r * (3 * r - 1) := by
          cases r with
          | zero => simp
          | succ s =>
            rw [show 3 * (s + 1) - 1 = 3 * s + 2 by omega,
              show 3 * (s + 1 + 1) - 1 = 3 * s + 5 by omega]
            ring
        omega
      rw [hexp, pow_add, pow_succ' (-1 : A) r]; ring
    · set r := m / 3
      have _hm : m = 3 * r + 1 := by omega
      have hexp : (r + 1) * (3 * (r + 1) + 1) / 2 = (m + 1) + r * (3 * r + 1) / 2 := by
        have hd1 := two_mul_pent_plus_div_two r
        have hd2 := two_mul_pent_plus_div_two (r + 1)
        have heq : (r + 1) * (3 * (r + 1) + 1) = 2 * (3 * r + 2) + r * (3 * r + 1) := by ring
        omega
      rw [hexp, pow_add, pow_succ' (-1 : A) r]; ring
    · simp

end SchurPentagonal

end PaperLib.QAnalogue
