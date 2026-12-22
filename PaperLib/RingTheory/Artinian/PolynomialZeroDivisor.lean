module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import TauCeti.Data.ZMod.LocalRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Zero Divisors and Polynomial Rings over Artinian Local Rings

This module develops commutative-algebraic and radical-theoretic infrastructure connecting zero
divisors in commutative monoids with zero, shifted units and the Jacobson radical `Ring.jacobson`,
and the radical and zero-divisor structure of univariate polynomial rings over Artinian local
commutative rings:

1. **Zero divisors in commutative monoids with zero**: the sets `Ring.zeroDivisors R` ($Z(R)$) and
   `Ring.nonZeroZeroDivisors R` ($Z^*(R)$), their set-theoretic complementation with
   `nonZeroDivisors R`, ideal-multiplication and principal-span absorption, disjointness from
   units, characterizations of `NoZeroDivisors` and `IsCancelMulZero`, invariance under
   multiplicative equivalences `R ≃* S`, and non-vacuity and non-tautology witnesses on `ZMod 4`.
2. **The Jacobson radical, shifted units, and local rings**: inclusion of `Ring.jacobson R` into
   the shifted-unit locus $\{1 - u \mid u \in R^\times\}$ for arbitrary rings, and inclusions
   $Z(R) \subseteq \mathfrak{m}_R = J(R) \subseteq 1 - R^\times$ over local commutative rings.
3. **Polynomial rings over Artinian local commutative rings**: equality
   $\mathfrak{m}_A = \mathrm{Nil}(A)$ and existence of a nonzero annihilator $s \neq 0$ of
   $\mathfrak{m}_A$, the equivalence (`List.TFAE`) for $f \in A[X]$ between membership in
   $\mathfrak{m}_A A[X]$, coefficientwise membership in $\mathfrak{m}_A$, and nilpotence, the
   general polynomial identity `Ring.jacobson R[X] = nilradical R[X]`, and the set-theoretic
   coincidences $\mathfrak{m}_A A[X] = J(A[X]) = Z(A[X])$.
4. **Principal maximal ideals, non-locality of $R[X]$, and prime-power residue rings**:
   specialization when $\mathfrak{m}_A = \langle t \rangle$ (including `[IsPrincipalIdealRing A]`)
   giving $\langle C(t) \rangle = J(A[X]) = Z(A[X])$ and non-domain witnesses when $t \neq 0$,
   non-locality `¬ IsLocalRing R[X]` over every nontrivial commutative ring $R$, prime-power
   maximal ideals `ZMod (p ^ r)`, and concrete witnesses on `(ZMod 4)[X]`.

## Main declarations

* `Ring.zeroDivisors`, `Ring.zeroDivisors_def`, `Ring.mem_zeroDivisors_iff`,
  `Ring.nonZeroZeroDivisors`, `Ring.nonZeroZeroDivisors_def`, `Ring.mem_nonZeroZeroDivisors_iff`:
  the sets $Z(R)$ and $Z^*(R)$ of zero divisors and nonzero zero divisors of a commutative monoid
  with zero $R$.
* `Ring.zeroDivisors_eq_compl_nonZeroDivisors`, `Ring.coe_span_singleton_subset_zeroDivisors`,
  `Ring.not_isUnit_of_mem_zeroDivisors`, `Ring.nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors`,
  `MulEquiv.mem_zeroDivisors_iff`, `MulEquiv.mem_nonZeroZeroDivisors_iff`: complementation,
  absorption, unit exclusion, cancellation characterization, and `MulEquiv` invariance.
* `Ring.exists_unit_eq_one_sub_of_mem_jacobson`,
  `Ring.jacobson_subset_one_sub_units`, `Ring.zeroDivisors_subset_maximalIdeal`,
  `Ring.zeroDivisors_subset_jacobson`, `IsLocalRing.exists_unit_eq_one_sub_of_mem_zeroDivisors`:
  shifted-unit representation of elements of `Ring.jacobson R` and local zero divisors.
* `Ring.jacobson_polynomial_eq_nilradical`, `IsLocalRing.maximalIdeal_eq_nilradical`,
  `IsLocalRing.exists_ne_zero_mul_eq_zero_of_mem_maximalIdeal`,
  `Polynomial.tfae_mem_map_C_maximalIdeal`, `Polynomial.map_C_maximalIdeal_eq_nilradical`,
  `Polynomial.map_C_maximalIdeal_eq_jacobson`, `Polynomial.coe_map_C_maximalIdeal_eq_zeroDivisors`,
  `Polynomial.coe_jacobson_eq_zeroDivisors`: radical and zero-divisor coincidences in $A[X]$ over
  an Artinian local ring $(A, \mathfrak{m}_A)$.
* `IsLocalRing.exists_maximalIdeal_eq_span_singleton`, `Polynomial.coe_span_C_eq_zeroDivisors`,
  `Polynomial.not_isDomain_of_maximalIdeal_eq_span`, `Polynomial.not_isDomain_of_not_isDomain`,
  `Polynomial.not_isLocalRing`, `ZMod.maximalIdeal_prime_pow_eq_span_polynomial_zero_divisor`,
  `ZMod.coe_span_C_two_eq_zeroDivisors_four`: principal-ideal specializations, non-locality of
  $R[X]$, and prime-power / `(ZMod 4)[X]` witnesses.

## References

* Joel A. Shelton, *Near-Trinions: Complete Classification of Unital Three-Dimensional Real
  Associative Algebras*, arXiv:2606.12773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ZeroDivisors

variable {R S : Type*} [CommMonoidWithZero R] [CommMonoidWithZero S]

namespace Ring

variable (R) in
/-- The set $Z(R) = \{r \in R \mid \exists s \neq 0,\; r s = 0\}$ of zero divisors of a commutative
monoid with zero $R$. -/
def zeroDivisors : Set R :=
  {r : R | ∃ s ≠ 0, r * s = 0}

variable (R) in
/-- Definitional unfolding of `Ring.zeroDivisors`. -/
theorem zeroDivisors_def : Ring.zeroDivisors R = {r : R | ∃ s ≠ 0, r * s = 0} :=
  rfl

variable (R) in
/-- The set $Z^*(R) = \{r \in R \mid r \neq 0 \wedge \exists s \neq 0,\; r s = 0\}$ of nonzero zero
divisors of a commutative monoid with zero $R$. -/
def nonZeroZeroDivisors : Set R :=
  {r : R | r ≠ 0 ∧ ∃ s ≠ 0, r * s = 0}

variable (R) in
/-- Definitional unfolding of `Ring.nonZeroZeroDivisors`. -/
theorem nonZeroZeroDivisors_def :
    Ring.nonZeroZeroDivisors R = {r : R | r ≠ 0 ∧ ∃ s ≠ 0, r * s = 0} :=
  rfl

/-- Membership characterization for `Ring.zeroDivisors` on $R$. -/
@[simp, grind =]
theorem mem_zeroDivisors_iff {r : R} :
    r ∈ Ring.zeroDivisors R ↔ ∃ s ≠ 0, r * s = 0 :=
  Iff.rfl

/-- Membership characterization for `Ring.nonZeroZeroDivisors` on $R$. -/
@[simp, grind =]
theorem mem_nonZeroZeroDivisors_iff {r : R} :
    r ∈ Ring.nonZeroZeroDivisors R ↔ r ≠ 0 ∧ ∃ s ≠ 0, r * s = 0 :=
  Iff.rfl

/-- An element belongs to $Z^*(R)$ if and only if it is nonzero and belongs to $Z(R)$. -/
theorem mem_nonZeroZeroDivisors_iff_mem_zeroDivisors {r : R} :
    r ∈ Ring.nonZeroZeroDivisors R ↔ r ≠ 0 ∧ r ∈ Ring.zeroDivisors R :=
  Iff.rfl

/-- Every nonzero zero divisor of $R$ is a zero divisor: $Z^*(R) \subseteq Z(R)$. -/
theorem nonZeroZeroDivisors_subset_zeroDivisors :
    Ring.nonZeroZeroDivisors R ⊆ Ring.zeroDivisors R :=
  fun _ h ↦ h.2

/-- The set of nonzero zero divisors $Z^*(R)$ equals $Z(R) \setminus \{0\}$. -/
theorem nonZeroZeroDivisors_eq_diff_zero :
    Ring.nonZeroZeroDivisors R = Ring.zeroDivisors R \ {0} := by
  ext r
  simp [mem_nonZeroZeroDivisors_iff, mem_zeroDivisors_iff, and_comm]

/-- In a commutative monoid with zero $R$, $0 \in Z(R)$ if and only if $R$ is nontrivial. -/
theorem zero_mem_zeroDivisors_iff : (0 : R) ∈ Ring.zeroDivisors R ↔ Nontrivial R := by
  rw [mem_zeroDivisors_iff, nontrivial_iff_exists_ne (0 : R)]
  simp

/-- In a nontrivial commutative monoid with zero $R$, $0 \in Z(R)$. -/
theorem zero_mem_zeroDivisors [Nontrivial R] : (0 : R) ∈ Ring.zeroDivisors R :=
  zero_mem_zeroDivisors_iff.mpr ‹_›

/-- In a nontrivial commutative monoid with zero $R$, $Z(R) = \{0\} \cup Z^*(R)$. -/
theorem zeroDivisors_eq_insert_zero [Nontrivial R] :
    Ring.zeroDivisors R = insert (0 : R) (Ring.nonZeroZeroDivisors R) := by
  ext r
  simp only [mem_zeroDivisors_iff, Set.mem_insert_iff, mem_nonZeroZeroDivisors_iff]
  by_cases hr : r = 0
  · subst hr
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, one_ne_zero, zero_mul 1⟩⟩
  · exact ⟨fun h ↦ Or.inr ⟨hr, h⟩, fun h ↦ (h.resolve_left hr).2⟩

/-- In a subsingleton commutative monoid with zero $R$, $Z(R) = \emptyset$. -/
@[simp]
theorem zeroDivisors_of_subsingleton [Subsingleton R] : Ring.zeroDivisors R = ∅ := by
  ext r
  simp [Subsingleton.elim _ (0 : R)]

/-- An element $r \in R$ lies in $Z(R)$ if and only if $r \notin \mathrm{nonZeroDivisors}(R)$. -/
theorem mem_zeroDivisors_iff_notMem_nonZeroDivisors {r : R} :
    r ∈ Ring.zeroDivisors R ↔ r ∉ nonZeroDivisors R := by
  rw [mem_zeroDivisors_iff, mem_nonZeroDivisors_iff_right]
  push Not
  exact ⟨fun ⟨s, hs, hrs⟩ ↦ ⟨s, mul_comm s r ▸ hrs, hs⟩,
    fun ⟨s, hrs, hs⟩ ↦ ⟨s, hs, mul_comm r s ▸ hrs⟩⟩

/-- The set $Z(R)$ is the set-theoretic complement of `nonZeroDivisors R`. -/
theorem zeroDivisors_eq_compl_nonZeroDivisors :
    Ring.zeroDivisors R = (nonZeroDivisors R : Set R)ᶜ :=
  Set.ext fun _ ↦ mem_zeroDivisors_iff_notMem_nonZeroDivisors

/-- Left multiplication absorbs into `Ring.zeroDivisors`: if $r \in Z(R)$, then $a r \in Z(R)$ for
every $a \in R$. -/
theorem mul_mem_zeroDivisors_left {r : R} (a : R) (hr : r ∈ Ring.zeroDivisors R) :
    a * r ∈ Ring.zeroDivisors R := by
  obtain ⟨s, hs, hrs⟩ := hr
  exact ⟨s, hs, by rw [mul_assoc, hrs, mul_zero]⟩

/-- Right multiplication absorbs into `Ring.zeroDivisors`: if $r \in Z(R)$, then $r a \in Z(R)$ for
every $a \in R$. -/
theorem mul_mem_zeroDivisors_right {r : R} (a : R) (hr : r ∈ Ring.zeroDivisors R) :
    r * a ∈ Ring.zeroDivisors R :=
  mul_comm r a ▸ mul_mem_zeroDivisors_left a hr

/-- In a commutative semiring $A$, the principal ideal generated by any $r \in Z(A)$ is contained
in $Z(A)$. -/
theorem coe_span_singleton_subset_zeroDivisors {A : Type*} [CommSemiring A] {r : A}
    (hr : r ∈ Ring.zeroDivisors A) :
    (Ideal.span {r} : Set A) ⊆ Ring.zeroDivisors A := by
  intro x hx
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  exact mul_mem_zeroDivisors_right c hr

/-- In a commutative monoid with zero $R$, no zero divisor is a unit. -/
theorem not_isUnit_of_mem_zeroDivisors {r : R} (hr : r ∈ Ring.zeroDivisors R) : ¬ IsUnit r := by
  intro hu
  obtain ⟨s, hs, hrs⟩ := hr
  exact hs (hu.mul_right_eq_zero.mp hrs)

/-- Every unit of a commutative monoid with zero $R$ lies outside `Ring.zeroDivisors R`. -/
theorem notMem_zeroDivisors_of_isUnit {r : R} (hr : IsUnit r) : r ∉ Ring.zeroDivisors R :=
  fun h ↦ not_isUnit_of_mem_zeroDivisors h hr

/-- The set $Z^*(R)$ is empty if and only if `NoZeroDivisors R` holds. -/
theorem nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors :
    Ring.nonZeroZeroDivisors R = ∅ ↔ NoZeroDivisors R := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_nonZeroZeroDivisors_iff, not_and, not_exists]
  refine ⟨fun h ↦ ⟨fun {a b} hab ↦ ?_⟩,
    fun h r hr s hs hrs ↦ (h.eq_zero_or_eq_zero_of_mul_eq_zero hrs).elim hr hs⟩
  by_contra! hne
  exact h a hne.1 b hne.2 hab

/-- In a commutative ring $A$, $Z^*(A) = \emptyset$ if and only if `IsCancelMulZero A` holds. -/
theorem nonZeroZeroDivisors_eq_empty_iff {A : Type*} [CommRing A] :
    Ring.nonZeroZeroDivisors A = ∅ ↔ IsCancelMulZero A := by
  rw [nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors]
  exact ⟨fun _ ↦ NoZeroDivisors.to_isCancelMulZero A, fun _ ↦ inferInstance⟩

/-- When `NoZeroDivisors R` holds on $R$, $Z^*(R) = \emptyset$. -/
@[simp]
theorem nonZeroZeroDivisors_eq_empty [NoZeroDivisors R] :
    Ring.nonZeroZeroDivisors R = ∅ :=
  nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors.mpr ‹_›

/-- In a nontrivial commutative monoid with zero $R$ without nonzero zero divisors,
$Z(R) = \{0\}$. -/
@[simp]
theorem zeroDivisors_eq_singleton_zero [Nontrivial R] [NoZeroDivisors R] :
    Ring.zeroDivisors R = {0} := by
  rw [zeroDivisors_eq_insert_zero, nonZeroZeroDivisors_eq_empty]
  ext
  simp

end Ring

namespace MulEquiv

private lemma map_eq_zero_iff_of_commMonoidWithZero (e : R ≃* S) {x : R} : e x = 0 ↔ x = 0 := by
  have h0 : e 0 = 0 := by
    rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]
  rw [← h0, e.injective.eq_iff]

/-- A multiplicative equivalence between commutative monoids with zero preserves and reflects
membership in `Ring.zeroDivisors`. -/
theorem mem_zeroDivisors_iff (e : R ≃* S) {r : R} :
    e r ∈ Ring.zeroDivisors S ↔ r ∈ Ring.zeroDivisors R := by
  simp only [Ring.mem_zeroDivisors_iff, e.surjective.exists, ← map_mul, ne_eq,
    e.map_eq_zero_iff_of_commMonoidWithZero]

/-- A multiplicative equivalence between commutative monoids with zero preserves and reflects
membership in `Ring.nonZeroZeroDivisors`. -/
theorem mem_nonZeroZeroDivisors_iff (e : R ≃* S) {r : R} :
    e r ∈ Ring.nonZeroZeroDivisors S ↔ r ∈ Ring.nonZeroZeroDivisors R := by
  simp only [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, e.mem_zeroDivisors_iff, ne_eq,
    e.map_eq_zero_iff_of_commMonoidWithZero]

/-- A multiplicative equivalence maps `Ring.zeroDivisors R` onto `Ring.zeroDivisors S`. -/
theorem image_zeroDivisors (e : R ≃* S) :
    e '' Ring.zeroDivisors R = Ring.zeroDivisors S := by
  ext s
  obtain ⟨r, rfl⟩ := e.surjective s
  simp [e.injective.eq_iff, e.mem_zeroDivisors_iff]

/-- A multiplicative equivalence maps `Ring.nonZeroZeroDivisors R` onto
`Ring.nonZeroZeroDivisors S`. -/
theorem image_nonZeroZeroDivisors (e : R ≃* S) :
    e '' Ring.nonZeroZeroDivisors R = Ring.nonZeroZeroDivisors S := by
  ext s
  obtain ⟨r, rfl⟩ := e.surjective s
  simp [e.injective.eq_iff, e.mem_nonZeroZeroDivisors_iff]

end MulEquiv

namespace Ring

/-- In $\mathbb{Z}/4\mathbb{Z}$, $\overline{2}$ is a nonzero zero divisor. -/
theorem two_mem_nonZeroZeroDivisors_zmod_four :
    (2 : ZMod 4) ∈ Ring.nonZeroZeroDivisors (ZMod 4) :=
  ⟨by decide, 2, by decide, by decide⟩

/-- In $\mathbb{Z}/4\mathbb{Z}$, the unit $\overline{1}$ is not a zero divisor. -/
theorem one_notMem_zeroDivisors_zmod_four : (1 : ZMod 4) ∉ Ring.zeroDivisors (ZMod 4) := by
  rw [mem_zeroDivisors_iff]
  decide

/-- Non-vacuity witness: $\mathbb{Z}/4\mathbb{Z}$ contains a nonzero zero divisor. -/
theorem exists_mem_nonZeroZeroDivisors_zmod_four :
    ∃ r : ZMod 4, r ∈ Ring.nonZeroZeroDivisors (ZMod 4) :=
  ⟨2, two_mem_nonZeroZeroDivisors_zmod_four⟩

/-- Non-tautology witness: $\mathbb{Z}/4\mathbb{Z}$ contains an element outside
$Z(\mathbb{Z}/4\mathbb{Z})$. -/
theorem exists_notMem_zeroDivisors_zmod_four :
    ∃ r : ZMod 4, r ∉ Ring.zeroDivisors (ZMod 4) :=
  ⟨1, one_notMem_zeroDivisors_zmod_four⟩

end Ring

end ZeroDivisors

section JacobsonShiftedUnits

namespace Ring

/-- Every element $r$ of the Jacobson radical `Ring.jacobson R` of a ring $R$ has the form
$r = 1 - u$ for some unit $u \in R^\times$. -/
theorem exists_unit_eq_one_sub_of_mem_jacobson {R : Type*} [Ring R] {r : R}
    (hr : r ∈ Ring.jacobson R) : ∃ u : Rˣ, r = 1 - (u : R) := by
  obtain ⟨u, hu⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hr
  exact ⟨u, by rw [hu, sub_sub_self]⟩

/-- For any ring $R$, the Jacobson radical `Ring.jacobson R` is contained in the shifted-unit set
$\{1 - u \mid u \in R^\times\}$. -/
theorem jacobson_subset_one_sub_units (R : Type*) [Ring R] :
    (Ring.jacobson R : Set R) ⊆ {r : R | ∃ u : Rˣ, r = 1 - (u : R)} :=
  fun _ hr ↦ exists_unit_eq_one_sub_of_mem_jacobson hr

section LocalCommRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a local commutative ring $(R, \mathfrak{m})$, every zero divisor lies in the maximal ideal:
$Z(R) \subseteq \mathfrak{m}$. -/
theorem zeroDivisors_subset_maximalIdeal :
    Ring.zeroDivisors R ⊆ (IsLocalRing.maximalIdeal R : Set R) := by
  intro r hr
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Ring.not_isUnit_of_mem_zeroDivisors hr

/-- In a local commutative ring $R$, every zero divisor lies in the Jacobson radical:
$Z(R) \subseteq J(R)$. -/
theorem zeroDivisors_subset_jacobson :
    Ring.zeroDivisors R ⊆ (Ring.jacobson R : Set R) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact zeroDivisors_subset_maximalIdeal

end LocalCommRing

end Ring

namespace IsLocalRing

/-- In a local commutative ring $R$, every zero divisor $r \in Z(R)$ has the form $r = 1 - u$ for
some unit $u \in R^\times$. -/
theorem exists_unit_eq_one_sub_of_mem_zeroDivisors {R : Type*} [CommRing R] [IsLocalRing R] {r : R}
    (hr : r ∈ Ring.zeroDivisors R) : ∃ u : Rˣ, r = 1 - (u : R) :=
  Ring.exists_unit_eq_one_sub_of_mem_jacobson (Ring.zeroDivisors_subset_jacobson hr)

end IsLocalRing

end JacobsonShiftedUnits

section PolynomialJacobsonAndRegular

open Polynomial

variable {R : Type*} [CommRing R]

variable (R) in
/-- For any commutative ring $R$, the Jacobson radical `Ring.jacobson R[X]` of the univariate
polynomial ring $R[X]$ coincides with its nilradical `nilradical R[X]`. -/
theorem Ring.jacobson_polynomial_eq_nilradical :
    Ring.jacobson R[X] = nilradical R[X] := by
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun g ↦
      mem_nilradical.mp ((nilradical R[X]).mul_mem_left g hf)
  have h1 : IsUnit (C (1 : R) + X * f) := by
    rw [map_one, add_comm, mul_comm]
    exact Ring.mem_jacobson_iff.mp hf X
  exact (isUnit_C_add_X_mul_iff.mp h1).2

namespace Polynomial

/-- A polynomial $p \in R[X]$ whose leading coefficient is a unit in $R$ is a non-zero-divisor:
if $p g = 0$, then $g = 0$. -/
theorem eq_zero_of_isUnit_leadingCoeff_of_mul_eq_zero {p g : R[X]} (hp : IsUnit p.leadingCoeff)
    (hpg : p * g = 0) : g = 0 := by
  by_contra hg
  have hcoeff : (p * g).coeff (p.natDegree + g.natDegree) = 0 := by
    rw [hpg, coeff_zero]
  rw [coeff_mul_degree_add_degree] at hcoeff
  exact leadingCoeff_ne_zero.mpr hg (hp.mul_right_eq_zero.mp hcoeff)

/-- In $R[X]$, if $p$ has unit leading coefficient and $q$ is nilpotent, then $p + q$ is a
non-zero-divisor: $(p + q) g = 0 \implies g = 0$. -/
theorem eq_zero_of_add_isNilpotent_mul_eq_zero {p q g : R[X]} (hp : IsUnit p.leadingCoeff)
    (hq : IsNilpotent q) (h : (p + q) * g = 0) : g = 0 := by
  have hpg : p * g = -(q * g) := eq_neg_of_add_eq_zero_left (by rwa [← add_mul])
  have hpow : ∀ m : ℕ, ∃ u : R[X], p ^ m * g = u * (q ^ m * g) := fun m ↦ by
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨-u, ?_⟩
      calc
        p ^ (m + 1) * g = p ^ m * (p * g) := by ring
        _ = -((p ^ m * g) * q) := by rw [hpg]; ring
        _ = -u * (q ^ (m + 1) * g) := by rw [hu]; ring
  obtain ⟨k, hk⟩ := hq
  obtain ⟨u, hu⟩ := hpow k
  rw [hk, zero_mul, mul_zero] at hu
  have hpk : ∀ m : ℕ, p ^ m * g = 0 → g = 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [pow_succ', mul_assoc] at hm
      exact ih (eq_zero_of_isUnit_leadingCoeff_of_mul_eq_zero hp hm)
  exact hpk k hu

/-- If $\mathfrak{m} = \langle t \rangle$ in a local commutative ring $R$, then the extended
maximal ideal $\mathfrak{m} R[X]$ equals the principal ideal $\langle C(t) \rangle$. -/
theorem span_C_eq_map_C_maximalIdeal [IsLocalRing R] {t : R}
    (ht : IsLocalRing.maximalIdeal R = Ideal.span {t}) :
    (Ideal.span {C t} : Ideal R[X]) = (IsLocalRing.maximalIdeal R).map C := by
  rw [ht, Ideal.map_span, Set.image_singleton]

/-- If a commutative ring $R$ is not an integral domain, then $R[X]$ is not an integral domain. -/
theorem not_isDomain_of_not_isDomain (hR : ¬ IsDomain R) : ¬ IsDomain R[X] := by
  intro _
  have : Nontrivial R := (C : R →+* R[X]).domain_nontrivial
  have : NoZeroDivisors R :=
    Function.Injective.noZeroDivisors C Polynomial.C_injective (map_zero C) (map_mul C)
  exact hR (NoZeroDivisors.to_isDomain R)

variable (R) in
/-- Over any nontrivial commutative ring $R$, the univariate polynomial ring $R[X]$ is not a local
ring. -/
theorem not_isLocalRing [Nontrivial R] : ¬ IsLocalRing R[X] := by
  intro _
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := (X : R[X])) (b := 1 - X) (by ring) with
    hX | h1X
  · have h0 := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hX).1
    rw [coeff_X_zero] at h0
    exact not_isUnit_zero h0
  · have hunit_eval : IsUnit ((1 - X : R[X]).eval 1) := h1X.map (evalRingHom 1)
    simp only [eval_sub, eval_one, eval_X, sub_self] at hunit_eval
    exact not_isUnit_zero hunit_eval

end Polynomial

namespace IsLocalRing

variable (R) in
/-- In a local commutative principal ideal ring $R$, the maximal ideal $\mathfrak{m}$ is generated
by a single element. -/
theorem exists_maximalIdeal_eq_span_singleton [IsLocalRing R] [IsPrincipalIdealRing R] :
    ∃ t : R, IsLocalRing.maximalIdeal R = Ideal.span {t} :=
  ⟨Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal R),
    (Submodule.IsPrincipal.span_singleton_generator (IsLocalRing.maximalIdeal R)).symm⟩

end IsLocalRing

end PolynomialJacobsonAndRegular

section ArtinianLocalPolynomials

open Polynomial

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]

namespace IsLocalRing

/-- In an Artinian local commutative ring $(A, \mathfrak{m})$, the maximal ideal coincides with the
nilradical: $\mathfrak{m} = \mathrm{Nil}(A)$. -/
theorem maximalIdeal_eq_nilradical : IsLocalRing.maximalIdeal A = nilradical A := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun b ↦
      mem_nilradical.mp ((nilradical A).mul_mem_left b ha)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hpow : a ^ k ∈ Ring.jacobson A ^ k := Ideal.pow_mem_pow ha k
  rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
  exact ⟨k, hpow⟩

/-- In an Artinian local commutative ring $(A, \mathfrak{m})$, an element $a \in A$ belongs to
$\mathfrak{m}$ if and only if $a$ is nilpotent. -/
theorem mem_maximalIdeal_iff_isNilpotent {a : A} :
    a ∈ IsLocalRing.maximalIdeal A ↔ IsNilpotent a := by
  rw [maximalIdeal_eq_nilradical, mem_nilradical]

/-- In an Artinian local commutative ring $(A, \mathfrak{m})$, there exists a nonzero element
$s \in A \setminus \{0\}$ annihilating every element of $\mathfrak{m}$. -/
theorem exists_ne_zero_mul_eq_zero_of_mem_maximalIdeal :
    ∃ s : A, s ≠ 0 ∧ ∀ a ∈ IsLocalRing.maximalIdeal A, a * s = 0 := by
  classical
  have hnil : ∃ k, IsLocalRing.maximalIdeal A ^ k = ⊥ := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson A
  let k := Nat.find hnil
  have hk : IsLocalRing.maximalIdeal A ^ k = ⊥ := Nat.find_spec hnil
  have hk0 : k ≠ 0 := fun h0 ↦ top_ne_bot (by rwa [h0, pow_zero, Ideal.one_eq_top] at hk)
  have hk1 := Nat.find_min hnil (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
  obtain ⟨s, hs_mem, hs_ne⟩ := (Submodule.ne_bot_iff _).mp hk1
  refine ⟨s, hs_ne, fun a ha ↦ ?_⟩
  rw [← Ideal.mem_bot, ← hk, ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), pow_add, pow_one]
  exact mul_comm a s ▸ Ideal.mul_mem_mul hs_mem ha

end IsLocalRing

namespace Polynomial

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, a polynomial $f \in A[X]$ belongs
to $\mathfrak{m} A[X]$ if and only if $f$ is nilpotent in $A[X]$. -/
theorem mem_map_C_maximalIdeal_iff_isNilpotent {f : A[X]} :
    f ∈ (IsLocalRing.maximalIdeal A).map C ↔ IsNilpotent f := by
  rw [Ideal.mem_map_C_iff, Polynomial.isNilpotent_iff]
  exact forall_congr' fun _ ↦ IsLocalRing.mem_maximalIdeal_iff_isNilpotent

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, the following are equivalent for
$f \in A[X]$: (1) $f \in \mathfrak{m} A[X]$; (2) every coefficient of $f$ lies in $\mathfrak{m}$;
(3) $f$ is nilpotent in $A[X]$. -/
theorem tfae_mem_map_C_maximalIdeal {f : A[X]} :
    [f ∈ (IsLocalRing.maximalIdeal A).map C,
      ∀ n, f.coeff n ∈ IsLocalRing.maximalIdeal A,
      IsNilpotent f].TFAE := by
  tfae_have 1 ↔ 2 := Ideal.mem_map_C_iff
  tfae_have 1 ↔ 3 := mem_map_C_maximalIdeal_iff_isNilpotent
  tfae_finish

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, the extended maximal ideal
$\mathfrak{m} A[X]$ coincides with the nilradical `nilradical A[X]`. -/
theorem map_C_maximalIdeal_eq_nilradical :
    (IsLocalRing.maximalIdeal A).map C = nilradical A[X] := by
  ext f
  rw [mem_map_C_maximalIdeal_iff_isNilpotent, mem_nilradical]

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, the extended maximal ideal
$\mathfrak{m} A[X]$ coincides with the Jacobson radical `Ring.jacobson A[X]`. -/
theorem map_C_maximalIdeal_eq_jacobson :
    (IsLocalRing.maximalIdeal A).map C = Ring.jacobson A[X] := by
  rw [map_C_maximalIdeal_eq_nilradical, Ring.jacobson_polynomial_eq_nilradical]

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, every polynomial
$f \notin \mathfrak{m} A[X]$ decomposes as $f = p + q$ where $p$ has unit leading coefficient in
$A$ and $q$ is nilpotent in $A[X]$. -/
theorem exists_isUnit_leadingCoeff_add_isNilpotent_of_notMem_map_C {f : A[X]}
    (hf : f ∉ (IsLocalRing.maximalIdeal A).map C) :
    ∃ p q : A[X], f = p + q ∧ IsUnit p.leadingCoeff ∧ IsNilpotent q := by
  classical
  rw [Ideal.mem_map_C_iff] at hf
  push Not at hf
  obtain ⟨i₀, hi₀⟩ := hf
  have hi₀_unit : IsUnit (f.coeff i₀) := IsLocalRing.notMem_maximalIdeal.mp hi₀
  let S := f.support.filter fun i ↦ IsUnit (f.coeff i)
  have hS : S.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hi₀_unit.ne_zero, hi₀_unit⟩⟩
  let d := S.max' hS
  have hd_unit : IsUnit (f.coeff d) := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let p := ∑ i ∈ Finset.range (d + 1), monomial i (f.coeff i)
  let q := ∑ i ∈ f.support.filter fun i ↦ d < i, monomial i (f.coeff i)
  refine ⟨p, q, ?_, ?_, ?_⟩
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    simp only [p, q, coeff_add, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter, mem_support_iff]
    by_cases hle : n ≤ d
    · have hnot : ¬ (f.coeff n ≠ 0 ∧ d < n) := by omega
      simp [hle, hnot]
    · have hlt : d < n := by omega
      by_cases hfn : f.coeff n = 0 <;> simp [hfn, hlt]
  · have hp_d : p.coeff d = f.coeff d := by
      simp only [p, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
        Nat.lt_succ_iff, le_rfl, ↓reduceIte]
    have hp_deg : p.natDegree = d := le_antisymm
      (natDegree_sum_le_of_forall_le _ _ fun i hi ↦
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (le_natDegree_of_ne_zero (hp_d ▸ hd_unit.ne_zero))
    rwa [leadingCoeff, hp_deg, hp_d]
  · refine isNilpotent_sum fun i hi ↦ isNilpotent_monomial_iff.mpr ?_
    refine IsLocalRing.mem_maximalIdeal_iff_isNilpotent.mp (by_contra fun hmem ↦ ?_)
    have hiS : i ∈ S := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, IsLocalRing.notMem_maximalIdeal.mp hmem⟩
    exact (Finset.le_max' S i hiS).not_gt (Finset.mem_filter.mp hi).2

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, every zero divisor of $A[X]$ lies
in the extended maximal ideal $\mathfrak{m} A[X]$. -/
theorem zeroDivisors_subset_map_C_maximalIdeal :
    Ring.zeroDivisors A[X] ⊆ ((IsLocalRing.maximalIdeal A).map C : Set A[X]) := by
  intro f ⟨g, hg, hfg⟩
  by_contra hf
  obtain ⟨p, q, rfl, hp, hq⟩ := exists_isUnit_leadingCoeff_add_isNilpotent_of_notMem_map_C hf
  exact hg (eq_zero_of_add_isNilpotent_mul_eq_zero hp hq hfg)

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, every element of
$\mathfrak{m} A[X]$ is a zero divisor of $A[X]$. -/
theorem map_C_maximalIdeal_subset_zeroDivisors :
    ((IsLocalRing.maximalIdeal A).map C : Set A[X]) ⊆ Ring.zeroDivisors A[X] := by
  obtain ⟨s, hs_ne, hs_ann⟩ := IsLocalRing.exists_ne_zero_mul_eq_zero_of_mem_maximalIdeal (A := A)
  refine fun f hf ↦ ⟨C s, C_ne_zero.mpr hs_ne, AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)⟩
  rw [coeff_mul_C, coeff_zero]
  exact hs_ann (f.coeff n) (Ideal.mem_map_C_iff.mp hf n)

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, the carrier of the extended
maximal ideal $\mathfrak{m} A[X]$ equals `Ring.zeroDivisors A[X]`. -/
theorem coe_map_C_maximalIdeal_eq_zeroDivisors :
    ((IsLocalRing.maximalIdeal A).map C : Set A[X]) = Ring.zeroDivisors A[X] :=
  Set.Subset.antisymm map_C_maximalIdeal_subset_zeroDivisors zeroDivisors_subset_map_C_maximalIdeal

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$, the carrier of the Jacobson
radical `Ring.jacobson A[X]` equals `Ring.zeroDivisors A[X]`. -/
theorem coe_jacobson_eq_zeroDivisors :
    (Ring.jacobson A[X] : Set A[X]) = Ring.zeroDivisors A[X] := by
  rw [← map_C_maximalIdeal_eq_jacobson, coe_map_C_maximalIdeal_eq_zeroDivisors]

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$ with
$\mathfrak{m} = \langle t \rangle$,
the principal ideal $\langle C(t) \rangle \subseteq A[X]$ coincides with `nilradical A[X]`. -/
theorem span_C_eq_nilradical {t : A} (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    (Ideal.span {C t} : Ideal A[X]) = nilradical A[X] := by
  rw [span_C_eq_map_C_maximalIdeal ht, map_C_maximalIdeal_eq_nilradical]

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$ with
$\mathfrak{m} = \langle t \rangle$,
the principal ideal $\langle C(t) \rangle \subseteq A[X]$ coincides with `Ring.jacobson A[X]`. -/
theorem span_C_eq_jacobson {t : A} (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    (Ideal.span {C t} : Ideal A[X]) = Ring.jacobson A[X] := by
  rw [span_C_eq_map_C_maximalIdeal ht, map_C_maximalIdeal_eq_jacobson]

/-- Over an Artinian local commutative ring $(A, \mathfrak{m})$ with
$\mathfrak{m} = \langle t \rangle$,
the carrier of $\langle C(t) \rangle$ in $A[X]$ equals `Ring.zeroDivisors A[X]`. -/
theorem coe_span_C_eq_zeroDivisors {t : A} (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    ((Ideal.span {C t} : Ideal A[X]) : Set A[X]) = Ring.zeroDivisors A[X] := by
  rw [span_C_eq_jacobson ht, coe_jacobson_eq_zeroDivisors]

/-- Over an Artinian local commutative ring $A$, every zero divisor $f \in Z(A[X])$ has the form
$f = 1 - u$ for some unit $u \in A[X]^\times$. -/
theorem exists_unit_eq_one_sub_of_mem_zeroDivisors_of_isArtinianRing {f : A[X]}
    (hf : f ∈ Ring.zeroDivisors A[X]) : ∃ u : A[X]ˣ, f = 1 - (u : A[X]) := by
  rw [← coe_jacobson_eq_zeroDivisors] at hf
  exact Ring.exists_unit_eq_one_sub_of_mem_jacobson hf

/-- Over an Artinian local commutative ring $(A, \langle t \rangle)$ with $t \neq 0$, the constant
polynomial $C(t)$ is a nonzero zero divisor in $A[X]$. -/
theorem C_mem_nonZeroZeroDivisors_of_maximalIdeal_eq_span {t : A}
    (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) (ht0 : t ≠ 0) :
    C t ∈ Ring.nonZeroZeroDivisors A[X] := by
  rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, ← coe_span_C_eq_zeroDivisors ht]
  exact ⟨C_ne_zero.mpr ht0, Ideal.mem_span_singleton_self (C t)⟩

/-- Over an Artinian local commutative ring $(A, \langle t \rangle)$ with $t \neq 0$, the set
`Ring.nonZeroZeroDivisors A[X]` is nonempty. -/
theorem nonZeroZeroDivisors_nonempty_of_maximalIdeal_eq_span {t : A}
    (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) (ht0 : t ≠ 0) :
    (Ring.nonZeroZeroDivisors A[X]).Nonempty :=
  ⟨C t, C_mem_nonZeroZeroDivisors_of_maximalIdeal_eq_span ht ht0⟩

/-- Over an Artinian local commutative ring $(A, \langle t \rangle)$ with $t \neq 0$, the
polynomial ring $A[X]$ is not an integral domain. -/
theorem not_isDomain_of_maximalIdeal_eq_span {t : A}
    (ht : IsLocalRing.maximalIdeal A = Ideal.span {t}) (ht0 : t ≠ 0) : ¬ IsDomain A[X] := by
  intro _
  have hmem := C_mem_nonZeroZeroDivisors_of_maximalIdeal_eq_span ht ht0
  rwa [Ring.nonZeroZeroDivisors_eq_empty] at hmem

end Polynomial

end ArtinianLocalPolynomials

section ZModPrimePowAndFour

open Polynomial

namespace ZMod

/-- For any prime $p$ and nonzero exponent $r \neq 0$, the unique maximal ideal of the local
Artinian ring $\mathbb{Z}/p^r\mathbb{Z}$ is generated by $\overline{p}$. -/
theorem maximalIdeal_prime_pow_eq_span_polynomial_zero_divisor (p r : ℕ) [Fact p.Prime] [NeZero r] :
    IsLocalRing.maximalIdeal (ZMod (p ^ r)) = Ideal.span {(p : ZMod (p ^ r))} :=
  ZMod.maximalIdeal_prime_pow_eq_span p r

/-- Over $\mathbb{Z}/p^r\mathbb{Z}$ ($p$ prime, $r \neq 0$), the zero divisors of
$(\mathbb{Z}/p^r\mathbb{Z})[X]$ coincide with the principal ideal
$\langle C(\overline{p}) \rangle$. -/
theorem coe_span_C_prime_eq_zeroDivisors_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    ((Ideal.span {C (p : ZMod (p ^ r))} : Ideal (ZMod (p ^ r))[X]) : Set (ZMod (p ^ r))[X]) =
      Ring.zeroDivisors (ZMod (p ^ r))[X] :=
  have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne r)⟩
  Polynomial.coe_span_C_eq_zeroDivisors (ZMod.maximalIdeal_prime_pow_eq_span p r)

/-- The residue ring $\mathbb{Z}/4\mathbb{Z}$ is a local commutative ring. -/
theorem isLocalRing_four : IsLocalRing (ZMod 4) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

attribute [local instance] isLocalRing_four

/-- The unique maximal ideal of $\mathbb{Z}/4\mathbb{Z}$ is generated by $\overline{2}$. -/
theorem maximalIdeal_four_eq_span_two :
    IsLocalRing.maximalIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ZMod.maximalIdeal_prime_pow_eq_span 2 2

/-- In $(\mathbb{Z}/4\mathbb{Z})[X]$, the principal ideal $\langle C(\overline{2}) \rangle$
coincides with the Jacobson radical `Ring.jacobson (ZMod 4)[X]`. -/
theorem span_C_two_eq_jacobson_four :
    (Ideal.span {C (2 : ZMod 4)} : Ideal (ZMod 4)[X]) = Ring.jacobson (ZMod 4)[X] :=
  have : Fact (1 < 4) := ⟨by decide⟩
  Polynomial.span_C_eq_jacobson maximalIdeal_four_eq_span_two

/-- In $(\mathbb{Z}/4\mathbb{Z})[X]$, the carrier of $\langle C(\overline{2}) \rangle$ equals
`Ring.zeroDivisors (ZMod 4)[X]`. -/
theorem coe_span_C_two_eq_zeroDivisors_four :
    ((Ideal.span {C (2 : ZMod 4)} : Ideal (ZMod 4)[X]) : Set (ZMod 4)[X]) =
      Ring.zeroDivisors (ZMod 4)[X] :=
  have : Fact (1 < 4) := ⟨by decide⟩
  Polynomial.coe_span_C_eq_zeroDivisors maximalIdeal_four_eq_span_two

/-- In $(\mathbb{Z}/4\mathbb{Z})[X]$, the constant polynomial $C(\overline{2})$ is a nonzero zero
divisor. -/
theorem C_two_mem_nonZeroZeroDivisors_four :
    C (2 : ZMod 4) ∈ Ring.nonZeroZeroDivisors (ZMod 4)[X] :=
  have : Fact (1 < 4) := ⟨by decide⟩
  Polynomial.C_mem_nonZeroZeroDivisors_of_maximalIdeal_eq_span maximalIdeal_four_eq_span_two
    (by decide)

/-- The polynomial ring $(\mathbb{Z}/4\mathbb{Z})[X]$ is not an integral domain. -/
theorem not_isDomain_polynomial_four : ¬ IsDomain (ZMod 4)[X] :=
  have : Fact (1 < 4) := ⟨by decide⟩
  Polynomial.not_isDomain_of_maximalIdeal_eq_span maximalIdeal_four_eq_span_two (by decide)

/-- The polynomial ring $(\mathbb{Z}/4\mathbb{Z})[X]$ is not a local ring. -/
theorem not_isLocalRing_polynomial_four : ¬ IsLocalRing (ZMod 4)[X] :=
  have : Fact (1 < 4) := ⟨by decide⟩
  Polynomial.not_isLocalRing (ZMod 4)

end ZMod

end ZModPrimePowAndFour

