module

public import PaperLib.RingTheory.DedekindDomain.HalfFactorial
public import Mathlib.RingTheory.ClassGroup.Basic

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral

/-!
# Zaks's Factorization Length, Coykendall's Boundary Valuation, and Zaks–Carlitz Sufficiency

This module develops Zaks's factorization length function, Coykendall's boundary valuation and
boundary homomorphism on fraction fields of half-factorial domains, overring boundary-valuation
comparison along integral extensions, and weighted prime-ideal counts and Zaks–Carlitz sufficiency
for Dedekind domains:

1. **Zaks's length and Coykendall's boundary valuation** (`factorLength`,
   `IsHalfFactorialMonoid.boundaryVal`, `IsHalfFactorialMonoid.boundaryHom`): $\ell(x) :=
   \inf \mathsf{L}(x)$ on commutative monoids, representation-independent fraction-field extension
   $\partial_R : K \to \mathbb{Z}$ and multiplicative-to-additive homomorphism $\partial_R^\times :
   K^\times \to \mathrm{Multiplicative}\,\mathbb{Z}$ over half-factorial integral domains, with
   concrete evaluations `factorLength (6 : ℤ) = 2` and
   `IsHalfFactorialMonoid.boundaryVal ℤ (6 / 5 : ℚ) = 1`.
2. **Integral closure nonnegativity and overring factorization bounds**
   (`exists_ne_zero_forall_pow_mem_range_algebraMap_of_isIntegral`,
   `IsHalfFactorialMonoid.boundaryVal_nonneg_of_isIntegral`,
   `IsHalfFactorialMonoid.of_forall_irreducible_boundaryVal_eq_one`,
   `IsHalfFactorialMonoid.card_le_mul_card_of_boundaryVal_le`): almost-integrality of integral
   elements in $K = \mathrm{Frac}(R)$, nonnegativity and unit vanishing of $\partial_R$ along
   integral $R$-algebras $T \to K$, and half-factoriality and length-ratio bounds for overrings.
3. **Totalized ideal classes, weighted prime-ideal counts, and Zaks–Carlitz sufficiency**
   (`IsDedekindDomain.idealClass`, `IsDedekindDomain.primeIdealWeight`,
   `IsDedekindDomain.spanWeight`,
   `IsDedekindDomain.isHalfFactorialMonoid_of_card_classGroup_le_two`,
   `IsDedekindDomain.exists_irreducible_span_eq_pow_orderOf`): totalized class projection on
   `Ideal R`, principal/nonprincipal prime weights $w(\mathfrak{p}) \in \{2, 1\}$, proof that
   $|\mathrm{Cl}(R)| \le 2$ implies `IsHalfFactorialMonoid R`, concrete witness
   `IsDedekindDomain.spanWeight (6 : ℤ) = 4`, and irreducible prime-power generators.

## Main declarations

- `factorLength`: Zaks's factorization length $\ell(x) := \inf \mathsf{L}(x)$ on a commutative
  monoid.
- `IsHalfFactorialMonoid.boundaryVal`, `IsHalfFactorialMonoid.boundaryHom`: Coykendall's boundary
  valuation $\partial_R : K \to \mathbb{Z}$ and unit-group homomorphism $\partial_R^\times :
  K^\times \to \mathrm{Multiplicative}\,\mathbb{Z}$.
- `exists_ne_zero_forall_pow_mem_range_algebraMap_of_isIntegral`,
  `IsHalfFactorialMonoid.boundaryVal_nonneg_of_isIntegral`,
  `IsHalfFactorialMonoid.of_forall_irreducible_boundaryVal_eq_one`,
  `IsHalfFactorialMonoid.card_le_mul_card_of_boundaryVal_le`: almost-integrality and boundary
  valuation bounds on integral extensions.
- `IsDedekindDomain.idealClass`, `IsDedekindDomain.primeIdealWeight`,
  `IsDedekindDomain.spanWeight`: totalized ideal-class map and weighted prime-ideal factor count.
- `IsDedekindDomain.isHalfFactorialMonoid_of_card_classGroup_le_two`,
  `IsDedekindDomain.exists_pos_lt_span_eq_pow_of_mul_span_eq_pow`,
  `IsDedekindDomain.exists_irreducible_span_eq_pow_orderOf`: Zaks–Carlitz sufficiency and
  irreducible generators of $P^{\mathrm{orderOf}([P])}$.
-/

@[expose] public section

section BoundaryValuation

open scoped nonZeroDivisors

variable {M : Type*} [CommMonoid M]

/-- Zaks's factorization length function $\ell(x) := \inf \mathsf{L}(x)$ on a commutative monoid
$M$. -/
noncomputable def factorLength (x : M) : ℕ := sInf (factorizationLengths x)

/-- Unfolding equation for `factorLength`. -/
lemma factorLength_def (x : M) : factorLength x = sInf (factorizationLengths x) := rfl

/-- In a nontrivial zero-divisor-free commutative monoid with zero, $\ell(0) = 0$. -/
@[simp, grind =] lemma factorLength_zero {N₀ : Type*} [CommMonoidWithZero N₀] [NoZeroDivisors N₀]
    [Nontrivial N₀] : factorLength (0 : N₀) = 0 := by
  rw [factorLength_def, factorizationLengths_zero, Nat.sInf_empty]

/-- If $\mathsf{L}(x) = \{n\}$ in a commutative monoid $M$, then $\ell(x) = n$. -/
theorem factorLength_eq_of_factorizationLengths_eq_singleton {x : M} {n : ℕ}
    (h : factorizationLengths x = {n}) : factorLength x = n := by
  rw [factorLength_def, h, csInf_singleton]

/-- Every unit $x \in M^\times$ in a commutative monoid $M$ has factorization length
$\ell(x) = 0$. -/
theorem IsUnit.factorLength_eq_zero {x : M} (hx : IsUnit x) : factorLength x = 0 :=
  factorLength_eq_of_factorizationLengths_eq_singleton hx.factorizationLengths_eq

/-- The multiplicative identity $1 \in M$ has factorization length $\ell(1) = 0$. -/
@[simp, grind =] lemma factorLength_one : factorLength (1 : M) = 0 :=
  isUnit_one.factorLength_eq_zero

/-- Every irreducible element $x$ of a commutative monoid $M$ has factorization length
$\ell(x) = 1$. -/
theorem Irreducible.factorLength_eq_one {x : M} (hx : Irreducible x) : factorLength x = 1 :=
  factorLength_eq_of_factorizationLengths_eq_singleton hx.factorizationLengths_eq

namespace IsHalfFactorialMonoid

section MonoidLength

variable {M₀ : Type*} [CommMonoidWithZero M₀] [IsHalfFactorialMonoid M₀]

/-- In a half-factorial monoid with zero, any $n \in \mathsf{L}(x)$ equals `factorLength x`. -/
theorem factorLength_eq_of_mem_factorizationLengths {x : M₀} {n : ℕ}
    (hn : n ∈ factorizationLengths x) : factorLength x = n :=
  factorLength_eq_of_factorizationLengths_eq_singleton
    ((subsingleton_factorizationLengths x).eq_singleton_of_mem hn)

/-- In a half-factorial monoid with zero, `factorLength x ∈ factorizationLengths x` for every
$x \ne 0$. -/
theorem factorLength_mem_factorizationLengths {x : M₀} (hx0 : x ≠ 0) :
    factorLength x ∈ factorizationLengths x := by
  obtain ⟨L, hL⟩ := IsAtomicMonoid.isAtomicElement hx0
  have hn : L.card ∈ factorizationLengths x := ⟨L, hL, rfl⟩
  rwa [factorLength_eq_of_mem_factorizationLengths hn]

/-- In a half-factorial monoid with zero, $\ell(xy) = \ell(x) + \ell(y)$ for all $x, y \ne 0$. -/
theorem factorLength_mul {x y : M₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    factorLength (x * y) = factorLength x + factorLength y :=
  factorLength_eq_of_mem_factorizationLengths <| add_mem_factorizationLengths_mul
    (factorLength_mem_factorizationLengths hx) (factorLength_mem_factorizationLengths hy)

end MonoidLength

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) in
/-- Coykendall's boundary valuation on a fraction field $K$ of $R$, sending $0 \mapsto 0$ and
$\alpha \ne 0$ to $\ell_R(a) - \ell_R(b)$ for $(a, b) = \mathrm{sec}_{R^0}(\alpha)$. -/
noncomputable def boundaryVal (α : K) : ℤ := by
  classical exact if α = 0 then 0
    else (factorLength (IsLocalization.sec R⁰ α).1 : ℤ) -
      (factorLength (IsLocalization.sec R⁰ α).2.val : ℤ)

variable (R) in
/-- Unfolding equation for `IsHalfFactorialMonoid.boundaryVal`. -/
lemma boundaryVal_def (α : K) : boundaryVal R α = @ite ℤ (α = 0) (Classical.propDecidable _) 0
    ((factorLength (IsLocalization.sec R⁰ α).1 : ℤ) -
      (factorLength (IsLocalization.sec R⁰ α).2.val : ℤ)) := (rfl)

variable (R) in
/-- Coykendall's boundary valuation maps $0 \in K$ to $0 \in \mathbb{Z}$. -/
@[simp, grind =] lemma boundaryVal_zero : boundaryVal R (0 : K) = 0 := by simp [boundaryVal]

variable (R) in
/-- Coykendall's boundary valuation maps $1 \in K$ to $0 \in \mathbb{Z}$. -/
@[simp, grind =] lemma boundaryVal_one : boundaryVal R (1 : K) = 0 := by
  simp only [boundaryVal, one_ne_zero, ↓reduceIte, sub_eq_zero, Nat.cast_inj]
  have hs := IsLocalization.sec_spec R⁰ (1 : K); rw [one_mul] at hs
  rw [IsFractionRing.injective R K hs]

private lemma ne_zero_of_mul_algebraMap_eq {α : K} (hα : α ≠ 0) {a b : R} (hb : b ≠ 0)
    (h : α * algebraMap R K b = algebraMap R K a) : a ≠ 0 := fun ha0 ↦
  mul_ne_zero hα (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp hb)
    (h.trans (by rw [ha0, map_zero]))

variable [IsDomain R] [IsHalfFactorialMonoid R]

/-- Representation independence of `boundaryVal` on $K^\times$ over a half-factorial integral
domain $R$: if $\alpha \ne 0$, $b \ne 0$, and $\alpha\,\iota(b) = \iota(a)$, then
$\partial_R(\alpha) = \ell_R(a) - \ell_R(b)$. -/
theorem boundaryVal_eq_sub_of_mul_eq {α : K} (hα : α ≠ 0) {a b : R} (hb : b ≠ 0)
    (heq : α * algebraMap R K b = algebraMap R K a) :
    boundaryVal R α = (factorLength a : ℤ) - (factorLength b : ℤ) := by
  classical
  simp only [boundaryVal, hα, ↓reduceIte]; set s := IsLocalization.sec R⁰ α
  have hs : α * algebraMap R K s.2.val = algebraMap R K s.1 := IsLocalization.sec_spec R⁰ α
  have hs2 : s.2.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2.property
  have ha := ne_zero_of_mul_algebraMap_eq hα hb heq
  have hs1 := ne_zero_of_mul_algebraMap_eq hα hs2 hs
  have hcross : s.1 * b = a * s.2.val := IsFractionRing.injective R K <| by
    calc algebraMap R K (s.1 * b) = (α * algebraMap R K s.2.val) * algebraMap R K b := by
          rw [map_mul, hs]
      _ = (α * algebraMap R K b) * algebraMap R K s.2.val := by ring
      _ = algebraMap R K (a * s.2.val) := by rw [heq, map_mul]
  have hlen : factorLength s.1 + factorLength b = factorLength a + factorLength s.2.val := by
    rw [← factorLength_mul hs1 hb, hcross, factorLength_mul ha hs2]
  omega

/-- On elements of a half-factorial domain $R$ embedded in $K$, $\partial_R(\iota(a)) =
\ell_R(a)$. -/
@[simp, grind =] theorem boundaryVal_algebraMap (a : R) :
    boundaryVal R (algebraMap R K a) = (factorLength a : ℤ) := by
  by_cases ha : a = 0
  · simp [ha]
  · simpa using boundaryVal_eq_sub_of_mul_eq (a := a) (b := 1)
      (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp ha) (one_ne_zero : (1 : R) ≠ 0)
      (by rw [map_one, mul_one])

/-- For every unit $u \in R^\times$ in a half-factorial domain $R$, $\partial_R(\iota(u)) = 0$. -/
theorem boundaryVal_algebraMap_eq_zero_of_isUnit {u : R} (hu : IsUnit u) :
    boundaryVal R (algebraMap R K u) = 0 := by
  rw [boundaryVal_algebraMap, hu.factorLength_eq_zero, Nat.cast_zero]

/-- For every nonzero nonunit $a \in R$ in a half-factorial domain $R$,
$1 \le \partial_R(\iota(a))$. -/
theorem one_le_boundaryVal_algebraMap_of_not_isUnit {a : R} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    1 ≤ boundaryVal R (algebraMap R K a) := by
  rw [boundaryVal_algebraMap]
  exact_mod_cast pos_of_mem_factorizationLengths hau (factorLength_mem_factorizationLengths ha0)

/-- For every irreducible element $a \in R$ in a half-factorial domain $R$,
$\partial_R(\iota(a)) = 1$. -/
theorem boundaryVal_algebraMap_of_irreducible {a : R} (ha : Irreducible a) :
    boundaryVal R (algebraMap R K a) = 1 := by
  rw [boundaryVal_algebraMap, ha.factorLength_eq_one, Nat.cast_one]

/-- Additivity $\partial_R(\alpha \beta) = \partial_R(\alpha) + \partial_R(\beta)$ for nonzero
elements $\alpha, \beta \in K^\times$ over a half-factorial domain $R$. -/
theorem boundaryVal_mul {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    boundaryVal R (α * β) = boundaryVal R α + boundaryVal R β := by
  set sα := IsLocalization.sec R⁰ α; set sβ := IsLocalization.sec R⁰ β
  have hsα : α * algebraMap R K sα.2.val = algebraMap R K sα.1 := IsLocalization.sec_spec R⁰ α
  have hsβ : β * algebraMap R K sβ.2.val = algebraMap R K sβ.1 := IsLocalization.sec_spec R⁰ β
  have hsα2 : sα.2.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp sα.2.property
  have hsβ2 : sβ.2.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp sβ.2.property
  have hmul : (α * β) * algebraMap R K (sα.2.val * sβ.2.val) = algebraMap R K (sα.1 * sβ.1) := by
    rw [map_mul, map_mul, ← hsα, ← hsβ]; ring
  rw [boundaryVal_eq_sub_of_mul_eq (mul_ne_zero hα hβ) (mul_ne_zero hsα2 hsβ2) hmul,
    boundaryVal_eq_sub_of_mul_eq hα hsα2 hsα, boundaryVal_eq_sub_of_mul_eq hβ hsβ2 hsβ,
    factorLength_mul (ne_zero_of_mul_algebraMap_eq hα hsα2 hsα)
      (ne_zero_of_mul_algebraMap_eq hβ hsβ2 hsβ),
    factorLength_mul hsα2 hsβ2]; push_cast; ring

/-- Power identity $\partial_R(\alpha^n) = n\,\partial_R(\alpha)$ for $\alpha \in K^\times$ and
$n \in \mathbb{N}$ over a half-factorial domain $R$. -/
theorem boundaryVal_pow {α : K} (hα : α ≠ 0) (n : ℕ) :
    boundaryVal R (α ^ n) = (n : ℤ) * boundaryVal R α := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', boundaryVal_mul hα (pow_ne_zero n hα), ih]; push_cast; ring

/-- Multiset additivity $\partial_R\bigl(\prod_{x \in L} x\bigr) = \sum_{x \in L} \partial_R(x)$ for
multisets $L$ of nonzero elements of $K$ over a half-factorial domain $R$. -/
theorem boundaryVal_prod {L : Multiset K} (hL : ∀ x ∈ L, x ≠ 0) :
    boundaryVal R L.prod = (L.map (boundaryVal R)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hL x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, boundaryVal_mul (hL a (Multiset.mem_cons_self a s))
      (Multiset.prod_ne_zero (fun h0 ↦ hs 0 h0 rfl)), ih hs, Multiset.map_cons, Multiset.sum_cons]

variable (R K) in
/-- Bundled Coykendall boundary homomorphism $\partial_R^\times : K^\times \to
\mathrm{Multiplicative}\,\mathbb{Z}$ over a half-factorial domain $R$. -/
noncomputable def boundaryHom : Kˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (boundaryVal R (u : K))
  map_one' := by simp
  map_mul' u v := by simp [boundaryVal_mul u.ne_zero v.ne_zero, ofAdd_add]

variable (R K) in
/-- Unfolding equation for `IsHalfFactorialMonoid.boundaryHom`. -/
lemma boundaryHom_def (u : Kˣ) :
    boundaryHom R K u = Multiplicative.ofAdd (boundaryVal R (u : K)) := rfl

/-- Applying `Multiplicative.toAdd` to `boundaryHom R K u` recovers `boundaryVal R u`. -/
@[simp, grind =] lemma toAdd_boundaryHom_apply (u : Kˣ) :
    Multiplicative.toAdd (boundaryHom R K u) = boundaryVal R u.val := rfl

/-- Coykendall's boundary homomorphism vanishes on units of $R$ embedded in $K^\times$. -/
@[simp, grind =] lemma boundaryHom_algebraMap_units (u : Rˣ) :
    boundaryHom R K (Units.map (algebraMap R K : R →* K) u) = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, toAdd_boundaryHom_apply]
  exact boundaryVal_algebraMap_eq_zero_of_isUnit u.isUnit

end IsHalfFactorialMonoid

/-- Concrete evaluation on $\mathbb{Z}$: Zaks's factorization length of $6 = 2 \cdot 3$ is $2$. -/
theorem factorLength_six_int : factorLength (6 : ℤ) = 2 := by
  have h2 : Irreducible (2 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have h3 : Irreducible (3 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_three).irreducible
  have h6 : (6 : ℤ) = 2 * 3 := by norm_num
  rw [h6, IsHalfFactorialMonoid.factorLength_mul (by norm_num) (by norm_num),
    h2.factorLength_eq_one, h3.factorLength_eq_one]

/-- Concrete evaluation on $\mathbb{Q} = \mathrm{Frac}(\mathbb{Z})$: Coykendall's boundary valuation
satisfies $\partial_{\mathbb{Z}}(6 / 5) = 1$. -/
theorem IsHalfFactorialMonoid.boundaryVal_six_div_five_rat :
    IsHalfFactorialMonoid.boundaryVal ℤ (6 / 5 : ℚ) = 1 := by
  have h5 : Irreducible (5 : ℤ) := (Nat.prime_iff_prime_int.mp (by decide)).irreducible
  rw [IsHalfFactorialMonoid.boundaryVal_eq_sub_of_mul_eq (a := 6) (b := 5) (by norm_num)
      (by norm_num) (by norm_num),
    factorLength_six_int, h5.factorLength_eq_one]
  norm_num

end BoundaryValuation

section OverringBoundaryComparison

open scoped nonZeroDivisors

/-- In an injective integral extension of commutative rings $R \hookrightarrow S$, $x \in R$ is a
unit in $R$ if and only if its image is a unit in $S$. -/
theorem isUnit_algebraMap_iff_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) (x : R) :
    IsUnit (algebraMap R S x) ↔ IsUnit x := by
  rw [← Ideal.span_singleton_eq_top (x := x), ← Ideal.span_singleton_eq_top (x := algebraMap R S x),
    ← Set.image_singleton, ← Ideal.map_span]
  exact Ideal.map_eq_top_iff (algebraMap R S) hinj Algebra.IsIntegral.isIntegral

/-- In a scalar tower $R \to T \to K$ where $K$ is a fraction ring of $R$, `algebraMap R T` is
injective. -/
theorem IsFractionRing.algebraMap_injective_of_isScalarTower
    (R T K : Type*) [CommRing R] [CommSemiring T] [CommRing K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K] [IsFractionRing R K] :
    Function.Injective (algebraMap R T) := fun x y hxy ↦
  IsFractionRing.injective R K (by
    rw [IsScalarTower.algebraMap_apply R T K, IsScalarTower.algebraMap_apply R T K, hxy])

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every $\alpha \in K$ in a fraction field of an integral domain $R$ that is integral over $R$ is
almost integral over $R$: some $r \in R \setminus \{0\}$ satisfies $\iota(r)\alpha^n \in \iota(R)$
for all $n \in \mathbb{N}$. -/
theorem exists_ne_zero_forall_pow_mem_range_algebraMap_of_isIntegral
    {α : K} (hα : IsIntegral R α) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, ∃ s : R, algebraMap R K r * α ^ n = algebraMap R K s := by
  obtain ⟨r, hr, halm⟩ := hα.isAlmostIntegral
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, fun n ↦ by
    obtain ⟨s, hs⟩ := halm n
    exact ⟨s, by rwa [← Algebra.smul_def, eq_comm]⟩⟩

namespace IsHalfFactorialMonoid

variable [IsHalfFactorialMonoid R] {T : Type*} [CommRing T] [Algebra R T] [Algebra T K]
  [IsScalarTower R T K] [Algebra.IsIntegral R T]

/-- Over a half-factorial domain $R$, every $\alpha \in K$ integral over $R$ satisfies
$\partial_R(\alpha) \ge 0$. -/
theorem boundaryVal_nonneg_of_isIntegral {α : K} (hα : IsIntegral R α) :
    0 ≤ boundaryVal R α := by
  obtain ⟨r, hr, halm⟩ := exists_ne_zero_forall_pow_mem_range_algebraMap_of_isIntegral hα
  by_cases hα0 : α = 0
  · subst hα0; simp
  · by_contra! hneg; set n := factorLength r + 1; obtain ⟨s, hs⟩ := halm n
    have hval := congrArg (boundaryVal R) hs
    rw [boundaryVal_mul (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp hr) (pow_ne_zero n hα0),
      boundaryVal_algebraMap, boundaryVal_pow hα0, boundaryVal_algebraMap] at hval
    have h1 : (n : ℤ) = (factorLength r : ℤ) + 1 := by simp [n]
    nlinarith

/-- Every element $x$ of an integral $R$-algebra $T$ mapping compatibly into $K = \mathrm{Frac}(R)$
satisfies $\partial_R(\iota_{T,K}(x)) \ge 0$. -/
theorem boundaryVal_algebraMap_nonneg_of_isIntegral (x : T) :
    0 ≤ boundaryVal R (algebraMap T K x) :=
  boundaryVal_nonneg_of_isIntegral
    ((Algebra.IsIntegral.isIntegral (R := R) x).map (IsScalarTower.toAlgHom R T K))

/-- Every unit $u \in T^\times$ in an integral $R$-algebra $T$ mapping compatibly into
$K = \mathrm{Frac}(R)$ satisfies $\partial_R(\iota_{T,K}(u)) = 0$. -/
theorem boundaryVal_algebraMap_eq_zero_of_isUnit_of_isIntegral {u : T} (hu : IsUnit u) :
    boundaryVal R (algebraMap T K u) = 0 := by
  rcases hu with ⟨u₀, rfl⟩
  have hsum : boundaryVal R (algebraMap T K u₀.val) +
      boundaryVal R (algebraMap T K (u₀⁻¹ : Tˣ).val) = 0 := by
    rw [← boundaryVal_mul (u₀.isUnit.map _).ne_zero (u₀⁻¹.isUnit.map _).ne_zero, ← map_mul,
      Units.mul_inv, map_one, boundaryVal_one]
  have := boundaryVal_algebraMap_nonneg_of_isIntegral (R := R) (K := K) u₀.val
  have := boundaryVal_algebraMap_nonneg_of_isIntegral (R := R) (K := K) (u₀⁻¹ : Tˣ).val; omega

/-- Associate elements $x \sim y$ in an integral $R$-algebra $T$ mapping compatibly into
$K = \mathrm{Frac}(R)$ satisfy $\partial_R(\iota_{T,K}(x)) = \partial_R(\iota_{T,K}(y))$. -/
theorem boundaryVal_algebraMap_eq_of_associated_of_isIntegral {x y : T} (hxy : Associated x y) :
    boundaryVal R (algebraMap T K x) = boundaryVal R (algebraMap T K y) := by
  rcases hxy with ⟨u, rfl⟩
  by_cases hx : algebraMap T K x = 0
  · simp [hx]
  · rw [map_mul, boundaryVal_mul hx (u.isUnit.map _).ne_zero,
      boundaryVal_algebraMap_eq_zero_of_isUnit_of_isIntegral u.isUnit, add_zero]

/-- For an integral $R$-algebra $T$ injecting into $K = \mathrm{Frac}(R)$ over a half-factorial
domain $R$, any irreducible factorization $L$ of $\beta \in T$ satisfies
$\partial_R(\iota_{T,K}(\beta)) = \sum_{p \in L} \partial_R(\iota_{T,K}(p))$. -/
theorem boundaryVal_eq_sum_of_isIrreducibleFactorization
    (hinj : Function.Injective (algebraMap T K)) {β : T} {L : Multiset T}
    (hL : IsIrreducibleFactorization β L) :
    boundaryVal R (algebraMap T K β) = (L.map (boundaryVal R ∘ algebraMap T K)).sum := by
  have hL0 : ∀ x ∈ L.map (algebraMap T K), x ≠ 0 := fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact fun h0 ↦ (hL.1 p hp).ne_zero (hinj (h0.trans (map_zero _).symm))
  rw [← boundaryVal_algebraMap_eq_of_associated_of_isIntegral hL.2,
    ← Multiset.prod_hom L (algebraMap T K), boundaryVal_prod hL0, Multiset.map_map]

/-- An atomic integral $R$-algebra $T$ injecting into $K = \mathrm{Frac}(R)$ over a half-factorial
domain $R$ in which every irreducible $\pi \in T$ satisfies $\partial_R(\iota_{T,K}(\pi)) = 1$ is
half-factorial. -/
theorem of_forall_irreducible_boundaryVal_eq_one [IsAtomicMonoid T]
    (hinj : Function.Injective (algebraMap T K))
    (hirr : ∀ π : T, Irreducible π → boundaryVal R (algebraMap T K π) = 1) :
    IsHalfFactorialMonoid T where
  card_eq_card_of_irreducible_prod_eq {L₁ L₂} h₁ h₂ hprod := by
    have hsum : ∀ L : Multiset T, (∀ p ∈ L, Irreducible p) →
        boundaryVal R (algebraMap T K L.prod) = (L.card : ℤ) := fun L hL ↦ by
      rw [boundaryVal_eq_sum_of_isIrreducibleFactorization hinj ⟨hL, Associated.refl _⟩,
        Multiset.map_congr rfl (f := boundaryVal R ∘ algebraMap T K) (g := fun _ ↦ (1 : ℤ))
          fun p hp ↦ hirr p (hL p hp),
        Multiset.map_const', Multiset.sum_replicate, nsmul_one]
    exact Nat.cast_inj.mp (by rw [← hsum L₁ h₁, ← hsum L₂ h₂, hprod])

/-- For an integral $R$-algebra $T$ injecting into $K = \mathrm{Frac}(R)$ over a half-factorial
domain $R$, if nonzero nonunits satisfy $1 \le \partial_R$ and irreducibles satisfy
$\partial_R \le M$, then any two irreducible factorizations $L_1, L_2$ of $\beta \in T$ satisfy
$|L_1| \le M |L_2|$. -/
theorem card_le_mul_card_of_boundaryVal_le (hinj : Function.Injective (algebraMap T K)) {M : ℤ}
    (hpos : ∀ x : T, x ≠ 0 → ¬ IsUnit x → 1 ≤ boundaryVal R (algebraMap T K x))
    (hub : ∀ π : T, Irreducible π → boundaryVal R (algebraMap T K π) ≤ M)
    {β : T} {L₁ L₂ : Multiset T}
    (h₁ : IsIrreducibleFactorization β L₁) (h₂ : IsIrreducibleFactorization β L₂) :
    (L₁.card : ℤ) ≤ M * (L₂.card : ℤ) := by
  have hle₁ := Multiset.card_nsmul_le_sum (s := L₁.map (boundaryVal R ∘ algebraMap T K))
    (a := (1 : ℤ)) fun z hz ↦ by
      rcases Multiset.mem_map.mp hz with ⟨p, hp, rfl⟩
      exact hpos p (h₁.1 p hp).ne_zero (h₁.1 p hp).not_isUnit
  rw [Multiset.card_map, nsmul_one,
    ← boundaryVal_eq_sum_of_isIrreducibleFactorization hinj h₁] at hle₁
  have hle₂ : boundaryVal R (algebraMap T K β) ≤ M * (L₂.card : ℤ) := by
    rw [boundaryVal_eq_sum_of_isIrreducibleFactorization hinj h₂, mul_comm, ← nsmul_eq_mul]
    simpa using Multiset.sum_le_card_nsmul (L₂.map (boundaryVal R ∘ algebraMap T K)) M fun z hz ↦ by
      rcases Multiset.mem_map.mp hz with ⟨p, hp, rfl⟩; exact hub p (h₂.1 p hp)
  exact hle₁.trans hle₂

end IsHalfFactorialMonoid

end OverringBoundaryComparison

section ZaksCarlitzDedekind

open Algebra Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors

/-- A finite group $G$ satisfies $|G| \le 2$ if and only if any two non-identity elements of $G$
are equal. -/
theorem Group.natCard_le_two_iff {G : Type*} [Group G] [Finite G] :
    Nat.card G ≤ 2 ↔ ∀ a b : G, a ≠ 1 → b ≠ 1 → a = b := by
  cases nonempty_fintype G; rw [Nat.card_eq_fintype_card]; classical
  refine ⟨fun h a b ha hb ↦ by_contra fun hab ↦ ?_, fun h ↦ ?_⟩
  · have h3 : 3 = ({1, a, b} : Finset G).card := by
      rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
        Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    exact absurd (h3.trans_le (Finset.card_le_univ _)) (by omega)
  · rcases em (∃ g : G, g ≠ 1) with ⟨g, hg⟩ | hex
    · exact (Fintype.card_le_of_surjective (fun b : Bool ↦ if b then g else 1) fun x ↦
        if hx : x = 1 then ⟨false, hx.symm⟩ else ⟨true, h g x hg hx⟩).trans_eq Fintype.card_bool
    · exact (Fintype.card_le_one_iff_subsingleton.mpr
        (subsingleton_of_forall_eq 1 fun y ↦ not_ne_iff.mp (not_exists.mp hex y))).trans (by decide)

namespace IsDedekindDomain

variable {R : Type*} [CommRing R]

private lemma span_singleton_ne_bot {x : R} (hx : x ≠ 0) :
    Ideal.span ({x} : Set R) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx

/-- Weight of an ideal $P$ of a commutative ring $R$, equal to $2$ if $P$ is principal and $1$
otherwise. -/
noncomputable def primeIdealWeight (P : Ideal R) : ℕ := by
  classical exact if P.IsPrincipal then 2 else 1

/-- Unfolding equation for `IsDedekindDomain.primeIdealWeight`. -/
lemma primeIdealWeight_def (P : Ideal R) :
    primeIdealWeight P = @ite ℕ P.IsPrincipal (Classical.propDecidable _) 2 1 := (rfl)

/-- Every principal ideal has `primeIdealWeight` equal to $2$. -/
@[simp, grind =] lemma primeIdealWeight_of_isPrincipal {P : Ideal R} (hP : P.IsPrincipal) :
    primeIdealWeight P = 2 := by simp [primeIdealWeight, hP]

/-- Every nonprincipal ideal has `primeIdealWeight` equal to $1$. -/
@[simp, grind =] lemma primeIdealWeight_of_not_isPrincipal {P : Ideal R} (hP : ¬ P.IsPrincipal) :
    primeIdealWeight P = 1 := by simp [primeIdealWeight, hP]

variable [IsDedekindDomain R]

private lemma prod_ne_top_of_forall_isPrime {T : Multiset (Ideal R)}
    (hprime : ∀ P ∈ T, P.IsPrime) (hT0 : T ≠ 0) : T.prod ≠ ⊤ := by
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hT0
  exact fun htop ↦ (hprime P hP).ne_top
    (top_le_iff.mp (Ideal.dvd_iff_le.mp (htop ▸ Multiset.dvd_prod hP)))

/-- For an irreducible $\pi \in R$ in a Dedekind domain, no nonempty proper submultiset of
`normalizedFactors (span {π})` has principal product. -/
theorem eq_normalizedFactors_span_of_le_of_isPrincipal {π : R} (hπ : Irreducible π)
    {T : Multiset (Ideal R)} (hT : T ≤ normalizedFactors (Ideal.span ({π} : Set R)))
    (hT0 : T ≠ 0) (hprin : T.prod.IsPrincipal) :
    T = normalizedFactors (Ideal.span ({π} : Set R)) := by
  set S := normalizedFactors (Ideal.span ({π} : Set R))
  have hI0 : Ideal.span ({π} : Set R) ≠ ⊥ := span_singleton_ne_bot hπ.ne_zero
  have hSprod : S.prod = Ideal.span ({π} : Set R) := Ideal.prod_normalizedFactors_eq_self hI0
  have hSprime : ∀ P ∈ S, P.IsPrime := fun P hP ↦ ((Ideal.mem_normalizedFactors_iff hI0).mp hP).1
  obtain ⟨b, hb_eq : T.prod = Ideal.span ({b} : Set R)⟩ := hprin
  have hb_unit : ¬ IsUnit b := fun hu ↦ prod_ne_top_of_forall_isPrime
    (fun P hP ↦ hSprime P (Multiset.mem_of_le hT hP)) hT0
    (hb_eq.trans (Ideal.span_singleton_eq_top.mpr hu))
  obtain ⟨c, hπbc⟩ : b ∣ π := by
    rw [← Ideal.span_singleton_le_span_singleton, ← hb_eq, ← hSprod, ← Ideal.dvd_iff_le]
    exact Multiset.prod_dvd_prod_of_le hT
  have hc : IsUnit c := (hπ.isUnit_or_isUnit hπbc).resolve_left hb_unit
  have hTprod : T.prod = S.prod := by
    rw [hb_eq, hSprod, Ideal.span_singleton_eq_span_singleton]; exact ⟨hc.unit, hπbc.symm⟩
  obtain ⟨U, hU⟩ := Multiset.le_iff_exists_add.mp hT
  have hmul : T.prod * U.prod = T.prod := by rw [← Multiset.prod_add, ← hU, hTprod]
  have hsub1 : U.prod = 1 :=
    (mul_right_eq_self₀.mp hmul).resolve_right (by rw [hTprod, hSprod]; exact hI0)
  have hU0 : U = 0 := by_contra fun hne ↦ prod_ne_top_of_forall_isPrime
    (fun P hP ↦ hSprime P (Multiset.mem_of_le (hU.symm ▸ le_add_left le_rfl) hP)) hne
    (hsub1.trans Ideal.one_eq_top)
  rw [hU, hU0, add_zero]

private lemma normalizedFactors_span_ne_zero {a : R} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    normalizedFactors (Ideal.span ({a} : Set R)) ≠ 0 :=
  (normalizedFactors_eq_zero_iff (span_singleton_ne_bot ha0)).not.mpr
    (mt Ideal.isUnit_iff.mp (mt Ideal.span_singleton_eq_top.mp hau))

/-- Totalized ideal-class projection on ideals of a Dedekind domain $R$, sending $I \ne \bot$ to
`ClassGroup.mk0` and $\bot$ to $1$. -/
noncomputable def idealClass (I : Ideal R) : ClassGroup R := by
  classical exact if hI : I ∈ nonZeroDivisors (Ideal R) then ClassGroup.mk0 ⟨I, hI⟩ else 1

/-- Unfolding equation for `IsDedekindDomain.idealClass`. -/
lemma idealClass_def (I : Ideal R) : idealClass I = @dite (ClassGroup R)
    (I ∈ nonZeroDivisors (Ideal R)) (Classical.propDecidable _) (fun hI ↦ ClassGroup.mk0 ⟨I, hI⟩)
    (fun _ ↦ 1) := (rfl)

/-- Totalized ideal class of the zero ideal $\bot$ is $1$. -/
@[simp, grind =] lemma idealClass_bot : idealClass (⊥ : Ideal R) = 1 := by simp [idealClass]

/-- For every nonzero ideal $I \ne \bot$ of a Dedekind domain $R$, `idealClass I` agrees with
`ClassGroup.mk0`. -/
lemma idealClass_eq_mk0 {I : Ideal R} (hI : I ≠ ⊥) :
    idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ := by
  simp [idealClass, mem_nonZeroDivisors_iff_ne_zero.mpr hI]

/-- Totalized ideal class of the unit ideal $1 = R$ is $1$. -/
lemma idealClass_one : idealClass (1 : Ideal R) = 1 := by
  rw [idealClass_eq_mk0 (one_ne_zero : (1 : Ideal R) ≠ ⊥)]; exact map_one ClassGroup.mk0

/-- Totalized ideal class of the top ideal $\top = R$ is $1$. -/
@[simp, grind =] lemma idealClass_top : idealClass (⊤ : Ideal R) = 1 :=
  (Ideal.one_eq_top : (1 : Ideal R) = ⊤) ▸ idealClass_one

/-- Multiplicativity of `idealClass` on nonzero ideals $I, J \ne \bot$ of a Dedekind domain. -/
lemma idealClass_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealClass (I * J) = idealClass I * idealClass J := by
  rw [idealClass_eq_mk0 (mul_ne_zero hI hJ), idealClass_eq_mk0 hI, idealClass_eq_mk0 hJ,
    ← map_mul]; rfl

/-- A nonzero ideal $I \ne \bot$ of a Dedekind domain has trivial ideal class if and only if $I$ is
principal. -/
lemma idealClass_eq_one_iff {I : Ideal R} (hI : I ≠ ⊥) : idealClass I = 1 ↔ I.IsPrincipal := by
  rw [idealClass_eq_mk0 hI, ClassGroup.mk0_eq_one_iff]

/-- Power compatibility `idealClass (I ^ m) = idealClass I ^ m` for nonzero ideals $I \ne \bot$. -/
lemma idealClass_pow {I : Ideal R} (hI : I ≠ ⊥) (m : ℕ) :
    idealClass (I ^ m) = idealClass I ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', idealClass_mul hI (pow_ne_zero m hI), ih]

/-- Weighted prime-ideal factor count of the principal ideal $a R$ for $a \in R$ in a Dedekind
domain. -/
noncomputable def spanWeight (a : R) : ℕ :=
  ((normalizedFactors (Ideal.span ({a} : Set R))).map primeIdealWeight).sum

/-- Unfolding equation for `IsDedekindDomain.spanWeight`. -/
lemma spanWeight_def (a : R) :
    spanWeight a = ((normalizedFactors (Ideal.span ({a} : Set R))).map primeIdealWeight).sum := rfl

/-- Weighted prime-ideal count of $0 \in R$ is $0$. -/
@[simp, grind =] lemma spanWeight_zero : spanWeight (0 : R) = 0 := by
  rw [spanWeight_def, Ideal.span_singleton_zero, ← Submodule.zero_eq_bot, normalizedFactors_zero,
    Multiset.map_zero, Multiset.sum_zero]

/-- Weighted prime-ideal count of $1 \in R$ is $0$. -/
@[simp, grind =] lemma spanWeight_one : spanWeight (1 : R) = 0 := by
  rw [spanWeight_def, Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one,
    Multiset.map_zero, Multiset.sum_zero]

/-- Additivity `spanWeight (a * b) = spanWeight a + spanWeight b` for nonzero $a, b \in R$. -/
lemma spanWeight_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    spanWeight (a * b) = spanWeight a + spanWeight b := by
  simp only [spanWeight_def, ← Ideal.span_singleton_mul_span_singleton]
  rw [normalizedFactors_mul (span_singleton_ne_bot ha) (span_singleton_ne_bot hb),
    Multiset.map_add, Multiset.sum_add]

/-- Multiset additivity `spanWeight L.prod = (L.map spanWeight).sum` for multisets of nonzero
elements of $R$. -/
lemma spanWeight_prod {L : Multiset R} (hL : ∀ x ∈ L, x ≠ 0) :
    spanWeight L.prod = (L.map spanWeight).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hL x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, spanWeight_mul (hL a (Multiset.mem_cons_self a s))
      (Multiset.prod_ne_zero (fun h0 ↦ hs 0 h0 rfl)), ih hs, Multiset.map_cons, Multiset.sum_cons]

/-- For irreducible $\pi \in R$, either `spanWeight π = 2` or every prime factor of $\pi R$ is
nonprincipal and `spanWeight π` equals the number of prime factors. -/
theorem spanWeight_eq_two_or_card_of_irreducible {π : R} (hπ : Irreducible π) :
    spanWeight π = 2 ∨
      ((∀ P ∈ normalizedFactors (Ideal.span ({π} : Set R)), ¬ P.IsPrincipal) ∧
        spanWeight π = (normalizedFactors (Ideal.span ({π} : Set R))).card) := by
  set S := normalizedFactors (Ideal.span ({π} : Set R))
  by_cases hprin : ∃ P ∈ S, P.IsPrincipal
  · obtain ⟨P, hP, hPprin⟩ := hprin
    have hSeq : S = {P} := (eq_normalizedFactors_span_of_le_of_isPrincipal hπ
      (Multiset.singleton_le.mpr hP) (Multiset.singleton_ne_zero P) (by simpa using hPprin)).symm
    exact Or.inl (by simp [spanWeight_def, S, hSeq])
  · push Not at hprin; refine Or.inr ⟨hprin, ?_⟩
    rw [spanWeight_def, Multiset.map_congr rfl fun P hP ↦
      primeIdealWeight_of_not_isPrincipal (hprin P hP), Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one]

/-- Every irreducible element $\pi$ in a Dedekind domain $R$ satisfies `2 ≤ spanWeight π`. -/
theorem two_le_spanWeight_of_irreducible {π : R} (hπ : Irreducible π) : 2 ≤ spanWeight π := by
  rcases spanWeight_eq_two_or_card_of_irreducible hπ with h2 | ⟨hprin, hcard⟩
  · omega
  · set S := normalizedFactors (Ideal.span ({π} : Set R))
    have hcard_pos : 0 < S.card :=
      Multiset.card_pos.mpr (normalizedFactors_span_ne_zero hπ.ne_zero hπ.not_isUnit)
    have hcard_ne1 : S.card ≠ 1 := fun hcard1 ↦ by
      obtain ⟨P, hSeq⟩ := Multiset.card_eq_one.mp hcard1
      have hPprod : P = Ideal.span ({π} : Set R) := by
        simpa [S, hSeq] using
          Ideal.prod_normalizedFactors_eq_self (span_singleton_ne_bot hπ.ne_zero)
      exact hprin P (by simp [S, hSeq]) (hPprod ▸ ⟨⟨π, rfl⟩⟩)
    rw [hcard]; omega

/-- In a Dedekind domain $R$ with $|\mathrm{Cl}(R)| \le 2$, every irreducible $\pi \in R$ satisfies
`spanWeight π = 2`. -/
theorem spanWeight_eq_two_of_irreducible_of_card_classGroup_le_two [Finite (ClassGroup R)]
    (hcard : Nat.card (ClassGroup R) ≤ 2) {π : R} (hπ : Irreducible π) : spanWeight π = 2 := by
  refine le_antisymm ?_ (two_le_spanWeight_of_irreducible hπ)
  rcases spanWeight_eq_two_or_card_of_irreducible hπ with h2 | ⟨hprin, hweight⟩
  · omega
  · set S := normalizedFactors (Ideal.span ({π} : Set R)); rw [hweight]; by_contra! hgt
    obtain ⟨P₁, hP₁⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.zero_lt_of_lt hgt))
    obtain ⟨S₁, hS₁⟩ := Multiset.exists_cons_of_mem hP₁
    have hS₁_pos : 0 < S₁.card := by
      have := congrArg Multiset.card hS₁; simp only [Multiset.card_cons] at this; omega
    obtain ⟨P₂, hP₂⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hS₁_pos)
    obtain ⟨S₂, hS₂⟩ := Multiset.exists_cons_of_mem hP₂
    have hP₂S : P₂ ∈ S := hS₁ ▸ Multiset.mem_cons_of_mem hP₂
    have hP₁0 : P₁ ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP₁
    have hP₂0 : P₂ ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP₂S
    have h12_prin : (P₁ ::ₘ {P₂}).prod.IsPrincipal := by
      rw [Multiset.prod_cons, Multiset.prod_singleton,
        ← idealClass_eq_one_iff (mul_ne_zero hP₁0 hP₂0), idealClass_mul hP₁0 hP₂0,
        Group.natCard_le_two_iff.mp hcard _ _
          (mt (idealClass_eq_one_iff hP₂0).mp (hprin P₂ hP₂S))
          (inv_ne_one.mpr (mt (idealClass_eq_one_iff hP₁0).mp (hprin P₁ hP₁))),
        mul_inv_cancel]
    have hle : P₁ ::ₘ {P₂} ≤ S := by
      rw [hS₁, hS₂, Multiset.cons_le_cons_iff, Multiset.singleton_le]
      exact Multiset.mem_cons_self P₂ S₂
    have hcard2 : S.card = 2 := (congrArg Multiset.card
      (eq_normalizedFactors_span_of_le_of_isPrincipal hπ hle (by simp) h12_prin)).symm; omega

/-- **Zaks–Carlitz sufficiency theorem**: any Dedekind domain $R$ with $|\mathrm{Cl}(R)| \le 2$ is
a half-factorial domain (`IsHalfFactorialMonoid`). -/
theorem isHalfFactorialMonoid_of_card_classGroup_le_two [Finite (ClassGroup R)]
    (h : Nat.card (ClassGroup R) ≤ 2) : IsHalfFactorialMonoid R where
  card_eq_card_of_irreducible_prod_eq {L₁ L₂} h₁ h₂ hprod := by
    have hsum : ∀ L : Multiset R, (∀ p ∈ L, Irreducible p) → spanWeight L.prod = 2 * L.card :=
      fun L hL ↦ by
        rw [spanWeight_prod (fun p hp ↦ (hL p hp).ne_zero), Multiset.map_congr rfl fun p hp ↦
            spanWeight_eq_two_of_irreducible_of_card_classGroup_le_two h (hL p hp),
          Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
    have heq : 2 * L₁.card = 2 * L₂.card := by rw [← hsum L₁ h₁, ← hsum L₂ h₂, hprod]
    omega

/-- Concrete evaluation on $\mathbb{Z}$: the weighted prime-ideal count of $6 \mathbb{Z} =
(2\mathbb{Z})(3\mathbb{Z})$ is $4$. -/
theorem spanWeight_six_int : spanWeight (6 : ℤ) = 4 := by
  have hcard : Nat.card (ClassGroup ℤ) ≤ 2 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]; decide
  have h2 : Irreducible (2 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have h3 : Irreducible (3 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_three).irreducible
  have h6 : (6 : ℤ) = 2 * 3 := by norm_num
  rw [h6, spanWeight_mul (by norm_num) (by norm_num),
    spanWeight_eq_two_of_irreducible_of_card_classGroup_le_two hcard h2,
    spanWeight_eq_two_of_irreducible_of_card_classGroup_le_two hcard h3]

/-- In a Dedekind domain $R$, if $P \ne \bot$ is prime with class order $d$ and nonzero nonunits
$u, v \in R$ satisfy $(uv)R = P^{dn}$, then $uR = P^{dm}$ for some $1 \le m < n$. -/
theorem exists_pos_lt_span_eq_pow_of_mul_span_eq_pow {P : Ideal R} (hPprime : P.IsPrime)
    (hP0 : P ≠ ⊥) {n : ℕ} {u v : R} (hu0 : u ≠ 0) (hu : ¬ IsUnit u) (hv0 : v ≠ 0) (hv : ¬ IsUnit v)
    (hspan : Ideal.span ({u * v} : Set R) = P ^ (orderOf (idealClass P) * n)) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ Ideal.span ({u} : Set R) = P ^ (orderOf (idealClass P) * m) := by
  set d := orderOf (idealClass P)
  set Su := normalizedFactors (Ideal.span ({u} : Set R))
  set Sv := normalizedFactors (Ideal.span ({v} : Set R))
  have hSu_pos : 0 < Su.card := Multiset.card_pos.mpr (normalizedFactors_span_ne_zero hu0 hu)
  have hSv_pos : 0 < Sv.card := Multiset.card_pos.mpr (normalizedFactors_span_ne_zero hv0 hv)
  have hS_sum : Su + Sv = Multiset.replicate (d * n) P := by
    rw [← normalizedFactors_mul (span_singleton_ne_bot hu0) (span_singleton_ne_bot hv0),
      Ideal.span_singleton_mul_span_singleton, hspan,
      normalizedFactors_of_irreducible_pow (Ideal.prime_of_isPrime hP0 hPprime).irreducible (d * n),
      normalize_eq]
  have hSu_eq : Su = Multiset.replicate Su.card P := Multiset.eq_replicate_card.mpr fun Q hQ ↦
    Multiset.eq_of_mem_replicate (Multiset.mem_of_le (hS_sum ▸ le_self_add) hQ)
  have hspan_u : Ideal.span ({u} : Set R) = P ^ Su.card := by
    rw [← Ideal.prod_normalizedFactors_eq_self (span_singleton_ne_bot hu0),
      ← Multiset.prod_replicate Su.card P, ← hSu_eq]
  have hpow1 : idealClass P ^ Su.card = 1 := by
    rw [← idealClass_pow hP0, idealClass_eq_one_iff (pow_ne_zero Su.card hP0), ← hspan_u]
    exact ⟨⟨u, rfl⟩⟩
  rcases orderOf_dvd_of_pow_eq_one hpow1 with ⟨m, hm_eq⟩
  have hcard_sum : Su.card + Sv.card = d * n := by simpa using congrArg Multiset.card hS_sum
  have hm1 : 1 ≤ m := by by_contra! hm0; interval_cases m; omega
  exact ⟨m, hm1, by nlinarith, hspan_u.trans (hm_eq ▸ rfl)⟩

/-- In a Dedekind domain $R$ with finite class group, for every nonzero prime ideal $P \subset R$
there exists an irreducible $\alpha \in R$ generating $P^{\mathrm{orderOf}([P])}$. -/
theorem exists_irreducible_span_eq_pow_orderOf [Finite (ClassGroup R)] {P : Ideal R}
    (hPprime : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ α : R, Irreducible α ∧ Ideal.span ({α} : Set R) = P ^ orderOf (idealClass P) := by
  set m := orderOf (idealClass P)
  have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  obtain ⟨α, hα_eq : P ^ m = Ideal.span ({α} : Set R)⟩ : (P ^ m).IsPrincipal := by
    rw [← idealClass_eq_one_iff (pow_ne_zero m hP0), idealClass_pow hP0, pow_orderOf_eq_one]
  have hα0 : α ≠ 0 := by rintro rfl; exact pow_ne_zero m hP0 (hα_eq.trans Ideal.span_singleton_zero)
  have hαu : ¬ IsUnit α := fun hu ↦ prod_ne_top_of_forall_isPrime
    (T := Multiset.replicate m P) (fun Q hQ ↦ (Multiset.eq_of_mem_replicate hQ) ▸ hPprime)
    (Multiset.card_pos.mp (by simp [hm_pos]))
    ((Multiset.prod_replicate m P).trans (hα_eq.trans (Ideal.span_singleton_eq_top.mpr hu)))
  refine ⟨α, ⟨hαu, fun a b hab ↦ ?_⟩, hα_eq.symm⟩; by_contra! hnot
  obtain ⟨k, hk1, hklt, -⟩ := exists_pos_lt_span_eq_pow_of_mul_span_eq_pow (n := 1) hPprime hP0
    (left_ne_zero_of_mul (hab ▸ hα0)) hnot.1 (right_ne_zero_of_mul (hab ▸ hα0)) hnot.2
    (by rw [← hab, ← hα_eq, mul_one]); omega

end IsDedekindDomain

end ZaksCarlitzDedekind
