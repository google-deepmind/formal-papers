module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Ring-Theoretic Structure, Minimum-Support Norm, and Linear Prime Ideals of Arithmetic Functions

This module develops the commutative-algebraic and factorization theory of `ArithmeticFunction R`:
unit-evaluation homomorphisms (`evalOneRingHom`, `evalOneAlgHom`) and additive subgroups
(`additiveSubgroup`, `completelyAdditiveSubgroup`); the Cashwell–Everett minimum-support norm
`minSupport`, its multiplicativity `minSupport_mul`, `minSupportHom`, and `NoZeroDivisors` /
`IsDomain` instances; `IsLocalRing` structure, maximal-ideal pullback, and essentiality
(`TauCeti.IsEssential`) of nonzero ideals over integral domains; the descending filtration
`minSupportIdeal R n` witnessing `¬ IsArtinianRing (ArithmeticFunction R)`; `WfDvdMonoid`,
irreducible factorizations `exists_irreducible_prod_eq`, and norms of irreducibles over fields;
and Weierstrass division at a prime generator proving primality of `Ideal.span {f}` when `f 1 = 0`
and `IsUnit (f p)`.

## Main declarations

* `ArithmeticFunction.evalOneRingHom`, `ArithmeticFunction.evalOneAlgHom`,
  `ArithmeticFunction.additiveSubgroup`, `ArithmeticFunction.completelyAdditiveSubgroup`,
  `ArithmeticFunction.IsAdditive.not_isUnit`, `ArithmeticFunction.IsCompletelyAdditive.not_isUnit`.
* `ArithmeticFunction.minSupport`, `ArithmeticFunction.minSupport_mul`,
  `ArithmeticFunction.minSupportHom`, `ArithmeticFunction.instNoZeroDivisors`,
  `ArithmeticFunction.instIsDomain`.
* `ArithmeticFunction.instIsLocalRing`, `ArithmeticFunction.maximalIdeal_eq_comap_evalOneRingHom`,
  `ArithmeticFunction.mem_maximalIdeal_iff`, `ArithmeticFunction.isEssential_of_ne_bot`,
  `ArithmeticFunction.isEssential_maximalIdeal`.
* `ArithmeticFunction.minSupportIdeal`, `ArithmeticFunction.minSupportIdeal_lt_of_lt`,
  `ArithmeticFunction.not_isArtinianRing`.
* `ArithmeticFunction.instWfDvdMonoid`, `ArithmeticFunction.exists_irreducible_prod_eq`,
  `ArithmeticFunction.irreducible_of_prime_apply_ne_zero`,
  `ArithmeticFunction.irreducible_of_minSupport_and_succ_ne_zero`,
  `ArithmeticFunction.exists_irreducible_minSupport_eq_iff`,
  `ArithmeticFunction.isPrime_span_singleton_of_prime_apply_isUnit`,
  `ArithmeticFunction.isPrime_span_singleton_of_prime_apply_ne_zero`,
  `ArithmeticFunction.isPrime_span_singleton_iff_apply_one_eq_zero_of_prime_apply_ne_zero`.

## References

* Amartya Goswami, Danielle Kleyn, Kerry Porrill, *Some structural aspects of the ring of
  arithmetical functions: prime ideals and beyond*, arXiv:2410.10824 (2024) (source licensed
  under CC BY 4.0).
-/

public section
open Finset Nat
namespace ArithmeticFunction

/-! ### Evaluation at `1` and additive subgroups of arithmetic functions -/

section EvalOneAndAdditiveSubgroup
/-- Evaluation at `1` bundled as a unital ring homomorphism `ArithmeticFunction R →+* R`. -/
def evalOneRingHom (R : Type*) [Semiring R] : ArithmeticFunction R →+* R where
  toFun f := f 1
  map_one' := one_one
  map_mul' _ _ := mul_apply_one
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `ArithmeticFunction.evalOneRingHom`. -/
theorem evalOneRingHom_def (R : Type*) [Semiring R] :
    evalOneRingHom R =
      { toFun := fun f ↦ f 1, map_one' := one_one, map_mul' := fun _ _ ↦ mul_apply_one,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := by rfl

/-- Evaluating `evalOneRingHom R` on `f` returns `f 1`. -/
@[simp, grind =] theorem evalOneRingHom_apply {R : Type*} [Semiring R] (f : ArithmeticFunction R) :
    evalOneRingHom R f = f 1 := by rfl

/-- Evaluation at `1` bundled as an `R`-algebra homomorphism `ArithmeticFunction R →ₐ[R] R`. -/
def evalOneAlgHom (R : Type*) [CommSemiring R] : ArithmeticFunction R →ₐ[R] R where
  toRingHom := evalOneRingHom R
  commutes' _ := by simp

/-- Definitional unfolding of `ArithmeticFunction.evalOneAlgHom`. -/
theorem evalOneAlgHom_def (R : Type*) [CommSemiring R] :
    evalOneAlgHom R = { toRingHom := evalOneRingHom R, commutes' := fun _ ↦ by simp } := by rfl

/-- Evaluating `evalOneAlgHom R` on `f` returns `f 1`. -/
@[simp, grind =] theorem evalOneAlgHom_apply {R : Type*} [CommSemiring R]
    (f : ArithmeticFunction R) : evalOneAlgHom R f = f 1 := by rfl

/-- Pointwise negation of an additive arithmetic function is additive. -/
theorem IsAdditive.neg {M : Type*} [AddCommGroup M] {f : ArithmeticFunction M}
    (hf : f.IsAdditive) : (-f).IsAdditive :=
  isAdditive_iff.mpr ⟨by simp [hf.map_one], fun _ _ hcop ↦ by
    simp only [neg_apply, hf.map_mul_of_coprime hcop, neg_add]⟩

/-- Pointwise difference of additive arithmetic functions is additive. -/
theorem IsAdditive.sub {M : Type*} [AddCommGroup M] {f g : ArithmeticFunction M}
    (hf : f.IsAdditive) (hg : g.IsAdditive) : (f - g).IsAdditive :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Pointwise negation of a completely additive arithmetic function is completely additive. -/
theorem IsCompletelyAdditive.neg {M : Type*} [AddCommGroup M] {f : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) : (-f).IsCompletelyAdditive :=
  isCompletelyAdditive_iff.mpr ⟨by simp [hf.map_one], fun hm hn ↦ by
    simp only [neg_apply, hf.map_mul hm hn, neg_add_rev, add_comm]⟩

/-- Pointwise difference of completely additive arithmetic functions is completely additive. -/
theorem IsCompletelyAdditive.sub {M : Type*} [AddCommGroup M] {f g : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) (hg : g.IsCompletelyAdditive) : (f - g).IsCompletelyAdditive :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The additive subgroup of additive arithmetic functions in `ArithmeticFunction M`. -/
def additiveSubgroup (M : Type*) [AddCommGroup M] : AddSubgroup (ArithmeticFunction M) where
  carrier := {f | f.IsAdditive}
  zero_mem' := isAdditive_zero
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- Definitional unfolding of `ArithmeticFunction.additiveSubgroup`. -/
theorem additiveSubgroup_def (M : Type*) [AddCommGroup M] :
    additiveSubgroup M =
      { carrier := {f | f.IsAdditive}, zero_mem' := isAdditive_zero,
        add_mem' := fun hf hg ↦ hf.add hg, neg_mem' := fun hf ↦ hf.neg } := by rfl

/-- Membership in `additiveSubgroup M` is equivalent to `IsAdditive`. -/
@[simp, grind =] theorem mem_additiveSubgroup_iff {M : Type*} [AddCommGroup M]
    {f : ArithmeticFunction M} : f ∈ additiveSubgroup M ↔ f.IsAdditive := by rfl

/-- The additive subgroup of completely additive arithmetic functions in `ArithmeticFunction M`. -/
def completelyAdditiveSubgroup (M : Type*) [AddCommGroup M] :
    AddSubgroup (ArithmeticFunction M) where
  carrier := {f | f.IsCompletelyAdditive}
  zero_mem' := isCompletelyAdditive_zero
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- Definitional unfolding of `ArithmeticFunction.completelyAdditiveSubgroup`. -/
theorem completelyAdditiveSubgroup_def (M : Type*) [AddCommGroup M] :
    completelyAdditiveSubgroup M =
      { carrier := {f | f.IsCompletelyAdditive}, zero_mem' := isCompletelyAdditive_zero,
        add_mem' := fun hf hg ↦ hf.add hg, neg_mem' := fun hf ↦ hf.neg } := by rfl

/-- Membership in `completelyAdditiveSubgroup M` is equivalent to `IsCompletelyAdditive`. -/
@[simp, grind =] theorem mem_completelyAdditiveSubgroup_iff {M : Type*} [AddCommGroup M]
    {f : ArithmeticFunction M} : f ∈ completelyAdditiveSubgroup M ↔ f.IsCompletelyAdditive := by rfl

/-- Every completely additive arithmetic function belongs to `additiveSubgroup M`. -/
theorem completelyAdditiveSubgroup_le_additiveSubgroup {M : Type*} [AddCommGroup M] :
    completelyAdditiveSubgroup M ≤ additiveSubgroup M := fun _ hf ↦ hf.isAdditive

/-- Over any nontrivial semiring `R`, no additive arithmetic function is a unit. -/
theorem IsAdditive.not_isUnit {R : Type*} [Semiring R] [Nontrivial R] {f : ArithmeticFunction R}
    (hf : f.IsAdditive) : ¬ IsUnit f := fun hu ↦
  not_isUnit_zero (hf.map_one ▸ hu.map (evalOneRingHom R))

/-- Over any nontrivial semiring `R`, no completely additive arithmetic function is a unit. -/
theorem IsCompletelyAdditive.not_isUnit {R : Type*} [Semiring R] [Nontrivial R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyAdditive) : ¬ IsUnit f :=
  hf.isAdditive.not_isUnit
end EvalOneAndAdditiveSubgroup

/-! ### Cashwell–Everett minimum-support norm and integral-domain structure -/

section MinSupport
/-- If `R` is nontrivial, then `ArithmeticFunction R` is nontrivial. -/
instance instNontrivial {R : Type*} [Zero R] [Nontrivial R] :
    Nontrivial (ArithmeticFunction R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨single 1 a, single 1 b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 1)⟩⟩

/-- The Cashwell–Everett minimum-support norm `minSupport f`, equal to the least index `n` with
`f n ≠ 0` when `f ≠ 0`, and `0` when `f = 0`. -/
noncomputable def minSupport {R : Type*} [Zero R] (f : ArithmeticFunction R) : ℕ := by
  classical exact if h : ∃ n, f n ≠ 0 then Nat.find h else 0

/-- Definitional unfolding of `ArithmeticFunction.minSupport`. -/
theorem minSupport_def {R : Type*} [Zero R] (f : ArithmeticFunction R) :
    f.minSupport = (by classical exact if h : ∃ n, f n ≠ 0 then Nat.find h else 0) := by rfl

private lemma exists_apply_ne_zero_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    (∃ n, f n ≠ 0) ↔ f ≠ 0 := by
  refine ⟨fun ⟨n, hn⟩ h0 ↦ hn (by simp [h0]), fun hf ↦ ?_⟩
  by_contra! h; exact hf (ext h)

/-- The zero arithmetic function has minimum-support norm `0`. -/
@[simp, grind =] theorem minSupport_zero {R : Type*} [Zero R] :
    (0 : ArithmeticFunction R).minSupport = 0 := by classical simp [minSupport_def]

/-- For a nonzero arithmetic function `f`, `f f.minSupport ≠ 0`. -/
theorem apply_minSupport_ne_zero {R : Type*} [Zero R] {f : ArithmeticFunction R} (hf : f ≠ 0) :
    f f.minSupport ≠ 0 := by
  classical
  have hex : ∃ n, f n ≠ 0 := exists_apply_ne_zero_iff.mpr hf
  rw [minSupport_def, dite_eq_left hex]; exact Nat.find_spec hex

/-- Every arithmetic function `f` vanishes at all indices strictly below `f.minSupport`. -/
theorem apply_eq_zero_of_lt_minSupport {R : Type*} [Zero R] {f : ArithmeticFunction R} {k : ℕ}
    (hk : k < f.minSupport) : f k = 0 := by
  classical
  rw [minSupport_def] at hk
  split_ifs at hk with hex
  · exact not_not.mp (Nat.find_min hex hk)
  · exact (Nat.not_lt_zero k hk).elim

/-- If `f n ≠ 0`, then `f.minSupport ≤ n`. -/
theorem minSupport_le_of_apply_ne_zero {R : Type*} [Zero R] {f : ArithmeticFunction R} {n : ℕ}
    (hfn : f n ≠ 0) : f.minSupport ≤ n := by
  by_contra! hlt; exact hfn (apply_eq_zero_of_lt_minSupport hlt)

/-- An arithmetic function `f` has `f.minSupport = 0` if and only if `f = 0`. -/
@[simp, grind =] theorem minSupport_eq_zero_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    f.minSupport = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf ▸ minSupport_zero⟩
  by_contra hf; have hne := apply_minSupport_ne_zero hf
  rw [h0, f.map_zero] at hne; exact hne rfl

/-- The minimum-support norm `f.minSupport` is nonzero if and only if `f ≠ 0`. -/
theorem minSupport_ne_zero_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    f.minSupport ≠ 0 ↔ f ≠ 0 := minSupport_eq_zero_iff.not

/-- The minimum-support norm `f.minSupport` is positive if and only if `f ≠ 0`. -/
theorem minSupport_pos_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    0 < f.minSupport ↔ f ≠ 0 := Nat.pos_iff_ne_zero.trans minSupport_ne_zero_iff

/-- For nonzero `n`, `f.minSupport = n` iff `f n ≠ 0` and `∀ k < n, f k = 0`. -/
theorem minSupport_eq_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} {n : ℕ} (hn : n ≠ 0) :
    f.minSupport = n ↔ f n ≠ 0 ∧ ∀ k < n, f k = 0 := by
  refine ⟨fun h ↦ ⟨h ▸ apply_minSupport_ne_zero (minSupport_ne_zero_iff.mp (h ▸ hn)),
    fun k hk ↦ apply_eq_zero_of_lt_minSupport (h.symm ▸ hk)⟩, fun ⟨hfn, hlt⟩ ↦ ?_⟩
  have hf : f ≠ 0 := fun h0 ↦ hfn (by simp [h0])
  refine le_antisymm (minSupport_le_of_apply_ne_zero hfn) ?_
  by_contra! h; exact apply_minSupport_ne_zero hf (hlt _ h)

/-- When `1 ≠ 0` in `R`, the Dirichlet identity `1` has minimum-support norm `1`. -/
@[simp, grind =] theorem minSupport_one {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    (1 : ArithmeticFunction R).minSupport = 1 := by
  rw [minSupport_eq_iff one_ne_zero]
  exact ⟨by simp [one_ne_zero], fun k hk ↦ by
    rw [Nat.lt_one_iff.mp hk]; exact (1 : ArithmeticFunction R).map_zero⟩

/-- An arithmetic function `f` has `f.minSupport = 1` if and only if `f 1 ≠ 0`. -/
theorem minSupport_eq_one_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    f.minSupport = 1 ↔ f 1 ≠ 0 := by
  rw [minSupport_eq_iff one_ne_zero]
  exact ⟨And.left, fun h ↦ ⟨h, fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact f.map_zero⟩⟩

/-- An arithmetic function `f` satisfies `2 ≤ f.minSupport` if and only if `f ≠ 0` and `f 1 = 0`. -/
theorem two_le_minSupport_iff {R : Type*} [Zero R] {f : ArithmeticFunction R} :
    2 ≤ f.minSupport ↔ f ≠ 0 ∧ f 1 = 0 := by
  rw [show 2 ≤ f.minSupport ↔ ¬ f.minSupport = 0 ∧ ¬ f.minSupport = 1 by omega,
    minSupport_eq_zero_iff, minSupport_eq_one_iff, not_not]

/-- For `n ≠ 0` and `c ≠ 0`, `single n c` has minimum-support norm `n`. -/
@[simp, grind =] theorem minSupport_single {R : Type*} [Zero R] {n : ℕ} {c : R}
    (hn : n ≠ 0) (hc : c ≠ 0) : (single n c).minSupport = n := by
  rw [minSupport_eq_iff hn]
  exact ⟨by simpa [hn] using hc, fun k hk ↦ single_apply_of_ne hk.ne c⟩

/-- Pointwise negation preserves `minSupport`. -/
@[simp, grind =] theorem minSupport_neg {R : Type*} [SubtractionMonoid R]
    (f : ArithmeticFunction R) : (-f).minSupport = f.minSupport := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [show (-(0 : ArithmeticFunction R)) = 0 from ext fun _ ↦ neg_zero, minSupport_zero]
  rw [minSupport_eq_iff (minSupport_ne_zero_iff.mpr hf)]
  exact ⟨neg_ne_zero.mpr (apply_minSupport_ne_zero hf),
    fun k hk ↦ by simp [apply_eq_zero_of_lt_minSupport hk]⟩

/-- For nonzero `f, g` over a semiring `R`,
`(f * g) (f.minSupport * g.minSupport) = f f.minSupport * g g.minSupport`. -/
theorem apply_mul_minSupport {R : Type*} [Semiring R] {f g : ArithmeticFunction R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g) (f.minSupport * g.minSupport) = f f.minSupport * g g.minSupport := by
  have ha0 : f.minSupport ≠ 0 := minSupport_ne_zero_iff.mpr hf
  have hb0 : g.minSupport ≠ 0 := minSupport_ne_zero_iff.mpr hg
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (f.minSupport, g.minSupport)]
  · rintro ⟨u, v⟩ huv hne
    have huv_eq : u * v = f.minSupport * g.minSupport := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : u < f.minSupport
    · simp [apply_eq_zero_of_lt_minSupport hu]
    by_cases hv : v < g.minSupport
    · simp [apply_eq_zero_of_lt_minSupport hv]
    exfalso; push Not at hu hv
    rcases eq_or_lt_of_le hu with heu | hult
    · exact hne (Prod.ext heu.symm (mul_left_cancel₀ ha0 (heu ▸ huv_eq)))
    · have hbpos : 0 < g.minSupport := Nat.pos_of_ne_zero hb0
      have hge : (f.minSupport + 1) * g.minSupport ≤ u * v := Nat.mul_le_mul hult hv
      nlinarith
  · exact fun hmem ↦ (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero ha0 hb0⟩)).elim

/-- Over a semiring `R` without zero divisors, `minSupport` is multiplicative under Dirichlet
convolution. -/
@[simp, grind =]
theorem minSupport_mul {R : Type*} [Semiring R] [NoZeroDivisors R] (f g : ArithmeticFunction R) :
    (f * g).minSupport = f.minSupport * g.minSupport := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha0 : f.minSupport ≠ 0 := minSupport_ne_zero_iff.mpr hf
  have hb0 : g.minSupport ≠ 0 := minSupport_ne_zero_iff.mpr hg
  rw [minSupport_eq_iff (mul_ne_zero ha0 hb0)]
  refine ⟨by rw [apply_mul_minSupport hf hg]; exact
    mul_ne_zero (apply_minSupport_ne_zero hf) (apply_minSupport_ne_zero hg), fun k hk ↦ ?_⟩
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
  have huv_eq : u * v = k := (Nat.mem_divisorsAntidiagonal.mp huv).1
  by_cases hu : u < f.minSupport
  · simp [apply_eq_zero_of_lt_minSupport hu]
  by_cases hv : v < g.minSupport
  · simp [apply_eq_zero_of_lt_minSupport hv]
  exfalso; push Not at hu hv
  have hle : f.minSupport * g.minSupport ≤ u * v := Nat.mul_le_mul hu hv
  omega

/-- The minimum-support norm bundled as `ArithmeticFunction R →*₀ ℕ`. -/
noncomputable def minSupportHom (R : Type*) [Semiring R] [NoZeroDivisors R] [Nontrivial R] :
    ArithmeticFunction R →*₀ ℕ where
  toFun := minSupport
  map_zero' := minSupport_zero
  map_one' := minSupport_one
  map_mul' := minSupport_mul

/-- Definitional unfolding of `ArithmeticFunction.minSupportHom`. -/
theorem minSupportHom_def (R : Type*) [Semiring R] [NoZeroDivisors R] [Nontrivial R] :
    minSupportHom R =
      { toFun := minSupport, map_zero' := minSupport_zero,
        map_one' := minSupport_one, map_mul' := minSupport_mul } := by rfl

/-- Evaluating `minSupportHom R` on `f` returns `f.minSupport`. -/
@[simp, grind =] theorem minSupportHom_apply {R : Type*} [Semiring R] [NoZeroDivisors R]
    [Nontrivial R] (f : ArithmeticFunction R) : minSupportHom R f = f.minSupport := by rfl

/-- Over a nontrivial zero-divisor-free semiring `R`, `(f ^ k).minSupport = f.minSupport ^ k`. -/
@[simp, grind =] theorem minSupport_pow {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    (f : ArithmeticFunction R) (k : ℕ) : (f ^ k).minSupport = f.minSupport ^ k :=
  _root_.map_pow (minSupportHom R) f k

/-- Over any zero-divisor-free semiring `R`, `ArithmeticFunction R` has no zero divisors. -/
instance instNoZeroDivisors {R : Type*} [Semiring R] [NoZeroDivisors R] :
    NoZeroDivisors (ArithmeticFunction R) where
  eq_zero_or_eq_zero_of_mul_eq_zero hfg := by
    have h := congrArg minSupport hfg
    rwa [minSupport_mul, minSupport_zero, mul_eq_zero, minSupport_eq_zero_iff,
      minSupport_eq_zero_iff] at h

/-- Over any commutative integral domain `R`, `ArithmeticFunction R` is an integral domain. -/
instance instIsDomain {R : Type*} [CommRing R] [IsDomain R] : IsDomain (ArithmeticFunction R) :=
  NoZeroDivisors.to_isDomain (ArithmeticFunction R)
end MinSupport

/-! ### Local ring structure and essential maximal ideal -/

section LocalRingAndEssential
section CommLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]
/-- Over a commutative local ring `R`, `ArithmeticFunction R` is a local ring. -/
instance instIsLocalRing : IsLocalRing (ArithmeticFunction R) :=
  IsLocalRing.of_nonunits_add fun _ _ hf hg ↦ by
    rw [mem_nonunits_iff, isUnit_iff_isUnit_apply_one] at hf hg ⊢
    exact IsLocalRing.nonunits_add hf hg

/-- Over a commutative local ring `R`, `maximalIdeal (ArithmeticFunction R)` is the preimage of
`maximalIdeal R` along `evalOneRingHom R`. -/
theorem maximalIdeal_eq_comap_evalOneRingHom :
    IsLocalRing.maximalIdeal (ArithmeticFunction R) =
      (IsLocalRing.maximalIdeal R).comap (evalOneRingHom R) := by
  ext f; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_apply_one]

/-- Over a commutative local ring `R`, `f` belongs to `maximalIdeal (ArithmeticFunction R)` if and
only if `¬ IsUnit (f 1)`. -/
@[simp high, grind =] theorem mem_maximalIdeal_iff {f : ArithmeticFunction R} :
    f ∈ IsLocalRing.maximalIdeal (ArithmeticFunction R) ↔ ¬ IsUnit (f 1) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_apply_one]
end CommLocalRing

section Field
variable {K : Type*} [Field K]
/-- Over a field `K`, `f : ArithmeticFunction K` is a unit if and only if `f 1 ≠ 0`. -/
theorem isUnit_iff_apply_one_ne_zero {f : ArithmeticFunction K} : IsUnit f ↔ f 1 ≠ 0 := by
  rw [isUnit_iff_isUnit_apply_one, isUnit_iff_ne_zero]

/-- Over a field `K`, `f ∈ maximalIdeal (ArithmeticFunction K)` if and only if `f 1 = 0`. -/
theorem mem_maximalIdeal_iff_apply_one_eq_zero {f : ArithmeticFunction K} :
    f ∈ IsLocalRing.maximalIdeal (ArithmeticFunction K) ↔ f 1 = 0 := by
  rw [mem_maximalIdeal_iff, isUnit_iff_ne_zero, not_not]
end Field

section Essential
/-- Over any commutative integral domain `R`, every nonzero ideal of `ArithmeticFunction R` is an
essential submodule. -/
theorem isEssential_of_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal (ArithmeticFunction R)} (hI : I ≠ ⊥) : TauCeti.IsEssential I := by
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact TauCeti.isEssential_iff_forall_exists_smul.mpr
    fun g hg0 ↦ ⟨f, I.mul_mem_right g hfI, mul_ne_zero hf0 hg0⟩

/-- Over any commutative local ring `R`, `maximalIdeal (ArithmeticFunction R) ≠ ⊥`. -/
theorem maximalIdeal_ne_bot {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalRing.maximalIdeal (ArithmeticFunction R) ≠ ⊥ := fun hbot ↦ by
  have hmem : single 2 (1 : R) ∈ IsLocalRing.maximalIdeal (ArithmeticFunction R) := by
    rw [mem_maximalIdeal_iff, single_apply_of_ne (by decide : (1 : ℕ) ≠ 2)]; exact not_isUnit_zero
  rw [hbot, Submodule.mem_bot] at hmem
  have h2 := DFunLike.congr_fun hmem 2
  rw [single_apply_self (by decide : (2 : ℕ) ≠ 0), zero_apply] at h2
  exact one_ne_zero h2

/-- Over any commutative local integral domain `R`, `maximalIdeal (ArithmeticFunction R)` is
essential. -/
theorem isEssential_maximalIdeal {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] :
    TauCeti.IsEssential (IsLocalRing.maximalIdeal (ArithmeticFunction R)) :=
  isEssential_of_ne_bot maximalIdeal_ne_bot
end Essential
end LocalRingAndEssential

/-! ### Minimum-support norm filtration ideals and non-Artinianity -/

section FiltrationAndArtinian
/-- The `n`-th minimum-support filtration ideal `{f | ∀ k < n, f k = 0}`. -/
def minSupportIdeal (R : Type*) [CommSemiring R] (n : ℕ) : Ideal (ArithmeticFunction R) where
  carrier := {f | ∀ k < n, f k = 0}
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  zero_mem' _ _ := rfl
  smul_mem' g f hf k hk := by
    rw [smul_eq_mul, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have hv_le : v ≤ k := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp huv).2)
      ⟨u, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp huv).1]⟩
    simp [hf v (lt_of_le_of_lt hv_le hk)]

/-- Definitional unfolding of `ArithmeticFunction.minSupportIdeal`. -/
theorem minSupportIdeal_def (R : Type*) [CommSemiring R] (n : ℕ) :
    (minSupportIdeal R n : Set (ArithmeticFunction R)) = {f | ∀ k < n, f k = 0} := by rfl

/-- Membership in `minSupportIdeal R n` holds iff `f k = 0` for all `k < n`. -/
@[simp, grind =] theorem mem_minSupportIdeal_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {f : ArithmeticFunction R} : f ∈ minSupportIdeal R n ↔ ∀ k < n, f k = 0 := by rfl

/-- The carrier of `minSupportIdeal R n` equals `{f | n ≤ f.minSupport} ∪ {0}`. -/
theorem coe_minSupportIdeal_eq {R : Type*} [CommSemiring R] (n : ℕ) :
    (minSupportIdeal R n : Set (ArithmeticFunction R)) = {f | n ≤ f.minSupport} ∪ {0} := by
  ext f
  simp only [SetLike.mem_coe, mem_minSupportIdeal_iff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine ⟨fun h ↦ Or.inl ?_, fun h k hk ↦
    apply_eq_zero_of_lt_minSupport (lt_of_lt_of_le hk (h.resolve_right hf))⟩
  by_contra! hlt; exact apply_minSupport_ne_zero hf (h _ hlt)

/-- The filtration `n ↦ minSupportIdeal R n` is antitone on `ℕ`. -/
theorem minSupportIdeal_antitone {R : Type*} [CommSemiring R] : Antitone (minSupportIdeal R) :=
  fun _ _ hmn _ hf k hk ↦ hf k (lt_of_lt_of_le hk hmn)

/-- Over a nontrivial commutative semiring `R`, `minSupportIdeal R n < minSupportIdeal R m`
whenever `1 ≤ m < n`. -/
theorem minSupportIdeal_lt_of_lt {R : Type*} [CommSemiring R] [Nontrivial R] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) : minSupportIdeal R n < minSupportIdeal R m := by
  refine lt_of_le_of_ne (minSupportIdeal_antitone hmn.le) fun heq ↦ ?_
  have hmem : single m (1 : R) ∈ minSupportIdeal R m := fun k hk ↦ single_apply_of_ne hk.ne 1
  rw [← heq, mem_minSupportIdeal_iff] at hmem
  have hself := hmem m hmn
  rw [single_apply_self (by omega : m ≠ 0)] at hself
  exact one_ne_zero hself

/-- Over any nontrivial commutative ring `R`, `ArithmeticFunction R` is not Artinian. -/
theorem not_isArtinianRing (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsArtinianRing (ArithmeticFunction R) := fun hArt ↦ by
  have hind : ∀ I : Ideal (ArithmeticFunction R), ∀ k : ℕ, I ≠ minSupportIdeal R (k + 1) :=
    @IsArtinian.induction (ArithmeticFunction R) (ArithmeticFunction R) _ _ _ hArt _
      fun I ih k hI ↦ ih (minSupportIdeal R (k + 2))
        (hI ▸ minSupportIdeal_lt_of_lt (Nat.succ_pos k) (Nat.lt_succ_self (k + 1))) (k + 1) rfl
  exact hind (minSupportIdeal R 1) 0 rfl
end FiltrationAndArtinian

/-! ### Atomicity and minimum-support norms of irreducibles over a field -/

section AtomicityAndIrreducibles
variable {K : Type*} [Field K]
/-- Over a field `K`, strict divisibility `DvdNotUnit` on `ArithmeticFunction K` is well-founded. -/
instance instWfDvdMonoid : WfDvdMonoid (ArithmeticFunction K) := by
  have hacc : ∀ n : ℕ, ∀ f : ArithmeticFunction K, f ≠ 0 → f.minSupport = n →
      Acc DvdNotUnit f := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf0 hfn
      refine Acc.intro f fun g ⟨hg0, h, hhu, hfgh⟩ ↦ ?_
      have hh0 : h ≠ 0 := fun hh0 ↦ hf0 (by simp [hfgh, hh0])
      have hh1 : h 1 = 0 := by rwa [isUnit_iff_apply_one_ne_zero, not_not] at hhu
      have hh2 : 2 ≤ h.minSupport := two_le_minSupport_iff.mpr ⟨hh0, hh1⟩
      have hgpos : 0 < g.minSupport := minSupport_pos_iff.mpr hg0
      have hmul : n = g.minSupport * h.minSupport := by rw [← hfn, hfgh, minSupport_mul]
      exact ih g.minSupport (by nlinarith) g hg0 rfl
  refine ⟨fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Acc.intro 0 fun g hg ↦ hacc g.minSupport g hg.1 rfl
  · exact hacc f.minSupport f hf0 rfl

/-- Over a field `K`, every nonzero nonunit `f : ArithmeticFunction K` factors as the product of a
nonempty multiset of irreducible arithmetic functions. -/
theorem exists_irreducible_prod_eq {f : ArithmeticFunction K} (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) :
    ∃ L : Multiset (ArithmeticFunction K), L ≠ 0 ∧ (∀ g ∈ L, Irreducible g) ∧ L.prod = f := by
  obtain ⟨L, hL, hprod, hne⟩ := (WfDvdMonoid.not_isUnit_iff_exists_factors_eq f hf0).mp hfu
  exact ⟨L, by simpa using hne, hL, hprod⟩

/-- Over a field `K`, no `f` with `f.minSupport ≤ 1` is irreducible. -/
theorem not_irreducible_of_minSupport_le_one {f : ArithmeticFunction K} (hf : f.minSupport ≤ 1) :
    ¬ Irreducible f := by
  rcases (by omega : f.minSupport = 0 ∨ f.minSupport = 1) with h0 | h1
  · rw [minSupport_eq_zero_iff.mp h0]; exact not_irreducible_zero
  · exact fun hirr ↦
      hirr.not_isUnit (isUnit_iff_apply_one_ne_zero.mpr (minSupport_eq_one_iff.mp h1))

/-- Over a field `K`, if `p` is prime, `f 1 = 0`, and `f p ≠ 0`, then `f` is irreducible. -/
theorem irreducible_of_prime_apply_ne_zero {f : ArithmeticFunction K} {p : ℕ} (hp : p.Prime)
    (hf1 : f 1 = 0) (hfp : f p ≠ 0) : Irreducible f := by
  refine ⟨mt isUnit_iff_apply_one_ne_zero.mp (not_not.mpr hf1), fun g h hfgh ↦ ?_⟩
  by_contra! hnu; rcases hnu with ⟨hgu, hhu⟩
  rw [isUnit_iff_apply_one_ne_zero, not_not] at hgu hhu
  have hval := DFunLike.congr_fun hfgh p
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ g x * h y,
    hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one, hgu, hhu, mul_zero, zero_mul,
    add_zero] at hval
  exact hfp hval

/-- Over a field `K`, if `2 ≤ c`, `f.minSupport = c`, and `f (c + 1) ≠ 0`, then `f` is
irreducible. -/
theorem irreducible_of_minSupport_and_succ_ne_zero {f : ArithmeticFunction K} {c : ℕ}
    (hc : 2 ≤ c) (hfc : f.minSupport = c) (hsucc : f (c + 1) ≠ 0) : Irreducible f := by
  obtain ⟨hf0, hf1⟩ := two_le_minSupport_iff.mp (hfc ▸ hc)
  refine ⟨mt isUnit_iff_apply_one_ne_zero.mp (not_not.mpr hf1), fun g h hfgh ↦ ?_⟩
  by_contra! hnu; rcases hnu with ⟨hgu, hhu⟩
  have hg0 : g ≠ 0 := fun hg0 ↦ hf0 (by simp [hfgh, hg0])
  have hh0 : h ≠ 0 := fun hh0 ↦ hf0 (by simp [hfgh, hh0])
  rw [isUnit_iff_apply_one_ne_zero, not_not] at hgu hhu
  have ha2 : 2 ≤ g.minSupport := two_le_minSupport_iff.mpr ⟨hg0, hgu⟩
  have hb2 : 2 ≤ h.minSupport := two_le_minSupport_iff.mpr ⟨hh0, hhu⟩
  have hab : g.minSupport * h.minSupport = c := by rw [← hfc, hfgh, minSupport_mul]
  have hval := DFunLike.congr_fun hfgh (c + 1)
  rw [ArithmeticFunction.mul_apply] at hval
  refine hsucc (hval.trans (Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_))
  have huv_eq : u * v = c + 1 := (Nat.mem_divisorsAntidiagonal.mp huv).1
  by_cases hu : u < g.minSupport
  · simp [apply_eq_zero_of_lt_minSupport hu]
  by_cases hv : v < h.minSupport
  · simp [apply_eq_zero_of_lt_minSupport hv]
  exfalso; push Not at hu hv
  rcases eq_or_lt_of_le hu with heu | hult
  · rcases eq_or_lt_of_le hv with hev | hvlt
    · nlinarith
    · have hge : g.minSupport * (h.minSupport + 1) ≤ u * v := Nat.mul_le_mul hu hvlt
      nlinarith
  · have hge : (g.minSupport + 1) * h.minSupport ≤ u * v := Nat.mul_le_mul hult hv
    nlinarith

variable (K) in
/-- Over a field `K`, there exists an irreducible `f : ArithmeticFunction K` with
`f.minSupport = c` if and only if `2 ≤ c`. -/
theorem exists_irreducible_minSupport_eq_iff {c : ℕ} :
    (∃ f : ArithmeticFunction K, Irreducible f ∧ f.minSupport = c) ↔ 2 ≤ c := by
  refine ⟨fun ⟨f, hf, hfc⟩ ↦ ?_, fun hc ↦ ?_⟩
  · by_contra! hlt
    exact not_irreducible_of_minSupport_le_one (by omega : f.minSupport ≤ 1) hf
  · have hmin : (single c (1 : K) + single (c + 1) 1).minSupport = c := by
      rw [minSupport_eq_iff (by omega : c ≠ 0)]
      exact ⟨by rw [add_apply, single_apply_self (by omega), single_apply_of_ne (by omega),
          add_zero]; exact one_ne_zero,
        fun k hk ↦ by rw [add_apply, single_apply_of_ne hk.ne, single_apply_of_ne (by omega),
          add_zero]⟩
    refine ⟨single c 1 + single (c + 1) 1, irreducible_of_minSupport_and_succ_ne_zero hc hmin ?_,
      hmin⟩
    rw [add_apply, single_apply_of_ne (by omega), single_apply_self (by omega), zero_add]
    exact one_ne_zero

/-- Over a field `K`, `(f * g).minSupport` is never prime when `f` and `g` are nonunits. -/
theorem not_prime_minSupport_mul_of_not_isUnit {f g : ArithmeticFunction K}
    (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) : ¬ (f * g).minSupport.Prime := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [Nat.not_prime_zero]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [Nat.not_prime_zero]
  rw [isUnit_iff_apply_one_ne_zero, not_not] at hf hg
  have hf2 : 2 ≤ f.minSupport := two_le_minSupport_iff.mpr ⟨hf0, hf⟩
  have hg2 : 2 ≤ g.minSupport := two_le_minSupport_iff.mpr ⟨hg0, hg⟩
  rw [minSupport_mul]; exact Nat.not_prime_mul (by omega) (by omega)
end AtomicityAndIrreducibles

/-! ### Weierstrass division at a prime generator and linear prime principal ideals -/

section LinearPrimeIdeals
section Helpers
variable {R : Type*} [CommRing R]

private lemma finset_sum_apply {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction R) (m : ℕ) :
    (∑ i ∈ s, F i) m = ∑ i ∈ s, F i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s his ih => rw [Finset.sum_insert his, add_apply, ih, Finset.sum_insert his]

private lemma single_pow_eq (m k : ℕ) : (single m (1 : R)) ^ k = single (m ^ k) 1 := by
  induction k with
  | zero => simp [single_one_one]
  | succ k ih => rw [_root_.pow_succ, ih, single_mul_single, _root_.pow_succ]

private lemma pow_sub_pow_eq_sub_mul_sum (X α : ArithmeticFunction R) (k : ℕ) :
    X ^ k - α ^ k = (X - α) * ∑ r ∈ Finset.range k, X ^ r * α ^ (k - 1 - r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, _root_.pow_zero, one_mul, mul_add]
    have hsum : ∑ r ∈ Finset.range k, X ^ (r + 1) * α ^ (k - (r + 1)) =
        X * ∑ r ∈ Finset.range k, X ^ r * α ^ (k - 1 - r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show k - (r + 1) = k - 1 - r by omega, _root_.pow_succ', mul_assoc]
    rw [show (X - α) * ∑ r ∈ Finset.range k, X ^ (r + 1) * α ^ (k - (r + 1)) =
      X * ((X - α) * ∑ r ∈ Finset.range k, X ^ r * α ^ (k - 1 - r)) by rw [hsum]; ring,
      ← ih, _root_.pow_succ', _root_.pow_succ']
    ring

private lemma mul_mem_minSupportIdeal {a b : ℕ} {u v : ArithmeticFunction R}
    (hu : u ∈ minSupportIdeal R a) (hv : v ∈ minSupportIdeal R b) :
    u * v ∈ minSupportIdeal R (a * b) := fun k hk ↦ by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
  have hxy_eq : x * y = k := (Nat.mem_divisorsAntidiagonal.mp hxy).1
  by_cases hx : x < a
  · simp [hu x hx]
  by_cases hy : y < b
  · simp [hv y hy]
  exfalso; push Not at hx hy
  have hle : a * b ≤ x * y := Nat.mul_le_mul hx hy
  omega

private lemma pow_mem_minSupportIdeal_two_pow {α : ArithmeticFunction R} (hα1 : α 1 = 0) :
    ∀ k : ℕ, α ^ k ∈ minSupportIdeal R (2 ^ k)
  | 0 => fun m hm ↦ by rw [Nat.lt_one_iff.mp hm]; exact (α ^ 0).map_zero
  | k + 1 => by
    rw [_root_.pow_succ, _root_.pow_succ]
    refine mul_mem_minSupportIdeal (pow_mem_minSupportIdeal_two_pow hα1 k) fun d hd ↦ ?_
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> [exact α.map_zero; exact hα1]

private lemma apply_mul_pow_eq_zero_of_lt_two_pow (h : ArithmeticFunction R)
    {α : ArithmeticFunction R} (hα1 : α 1 = 0) {k m : ℕ} (hm : m < 2 ^ k) : (h * α ^ k) m = 0 :=
  (minSupportIdeal R (2 ^ k)).mul_mem_left h (pow_mem_minSupportIdeal_two_pow hα1 k) m hm

private lemma apply_mul_pow_eq_zero_of_lt (h : ArithmeticFunction R)
    {α : ArithmeticFunction R} (hα1 : α 1 = 0) {k m : ℕ} (hmk : m < k) : (h * α ^ k) m = 0 :=
  apply_mul_pow_eq_zero_of_lt_two_pow h hα1 (lt_trans hmk k.lt_two_pow_self)

private def IsPrimeAvoiding (p : ℕ) (h : ArithmeticFunction R) : Prop := ∀ ⦃n : ℕ⦄, p ∣ n → h n = 0

private lemma isPrimeAvoiding_zero (p : ℕ) : IsPrimeAvoiding p (0 : ArithmeticFunction R) :=
  fun _ _ ↦ rfl

private lemma isPrimeAvoiding_one {p : ℕ} (hp : p.Prime) :
    IsPrimeAvoiding p (1 : ArithmeticFunction R) :=
  fun _ hpn ↦ one_apply_ne fun hn1 ↦ hp.not_dvd_one (hn1 ▸ hpn)

private lemma IsPrimeAvoiding.add {p : ℕ} {h₁ h₂ : ArithmeticFunction R}
    (hh₁ : IsPrimeAvoiding p h₁) (hh₂ : IsPrimeAvoiding p h₂) : IsPrimeAvoiding p (h₁ + h₂) :=
  fun _ hpn ↦ by simp [hh₁ hpn, hh₂ hpn]

private lemma IsPrimeAvoiding.neg {p : ℕ} {h : ArithmeticFunction R}
    (hh : IsPrimeAvoiding p h) : IsPrimeAvoiding p (-h) := fun _ hpn ↦ by simp [hh hpn]

private lemma IsPrimeAvoiding.mul {p : ℕ} (hp : p.Prime) {h₁ h₂ : ArithmeticFunction R}
    (hh₁ : IsPrimeAvoiding p h₁) (hh₂ : IsPrimeAvoiding p h₂) : IsPrimeAvoiding p (h₁ * h₂) := by
  intro n hpn; rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
  rcases hp.dvd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ hpn) with hpa | hpb
  · simp [hh₁ hpa]
  · simp [hh₂ hpb]

private lemma IsPrimeAvoiding.pow {p : ℕ} (hp : p.Prime) {h : ArithmeticFunction R}
    (hh : IsPrimeAvoiding p h) (k : ℕ) : IsPrimeAvoiding p (h ^ k) := by
  induction k with
  | zero => exact isPrimeAvoiding_one hp
  | succ k ih => rw [_root_.pow_succ]; exact ih.mul hp hh

private lemma IsPrimeAvoiding.finset_sum {ι : Type*} {p : ℕ} (s : Finset ι)
    {F : ι → ArithmeticFunction R} (hF : ∀ i ∈ s, IsPrimeAvoiding p (F i)) :
    IsPrimeAvoiding p (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPrimeAvoiding_zero p
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma IsPrimeAvoiding.of_mul_eq_one {p : ℕ} (hp : p.Prime) {h v : ArithmeticFunction R}
    (hh : IsPrimeAvoiding p h) (hhv : h * v = 1) : IsPrimeAvoiding p v := by
  have h1 : h 1 * v 1 = 1 := by simpa only [mul_apply_one, one_one] using DFunLike.congr_fun hhv 1
  have hu1 : IsUnit (h 1) := ⟨⟨h 1, v 1, h1, mul_comm (v 1) (h 1) ▸ h1⟩, rfl⟩
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hpn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact v.map_zero
    have h0 : (h * v) n = 0 := by rw [hhv, one_apply_ne fun hn1 ↦ hp.not_dvd_one (hn1 ▸ hpn)]
    rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (1, n)] at h0
    · exact hu1.mul_right_eq_zero.mp h0
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab_eq.symm ▸ hn0)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab_eq.symm ▸ hn0)
      have ha2 : 2 ≤ a := by
        by_contra! hlt; obtain rfl : a = 1 := by omega
        exact hne (Prod.ext rfl (by simpa using hab_eq))
      have hblt : b < n := by
        have hlt := Nat.mul_lt_mul_of_pos_right (by omega : 1 < a) (Nat.pos_of_ne_zero hb0)
        rwa [one_mul, hab_eq] at hlt
      rcases hp.dvd_mul.mp (hab_eq ▸ hpn) with hpa | hpb <;> [simp [hh hpa]; simp [ih b hblt hpb]]
    · exact fun hmem ↦ (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn0⟩)).elim

private def pSlice (p : ℕ) (g : ArithmeticFunction R) (k : ℕ) : ArithmeticFunction R where
  toFun m := if p ∣ m then 0 else g (m * p ^ k)
  map_zero' := ite_eq_left (dvd_zero p)

private lemma pSlice_apply (p : ℕ) (g : ArithmeticFunction R) (k m : ℕ) :
    pSlice p g k m = if p ∣ m then 0 else g (m * p ^ k) := rfl

private lemma isPrimeAvoiding_pSlice (p : ℕ) (g : ArithmeticFunction R) (k : ℕ) :
    IsPrimeAvoiding p (pSlice p g k) := fun _ hpm ↦ ite_eq_left hpm

private lemma pSlice_zero (p k : ℕ) : pSlice p (0 : ArithmeticFunction R) k = 0 := by
  ext m; simp [pSlice_apply]

private lemma pSlice_add (p : ℕ) (g₁ g₂ : ArithmeticFunction R) (k : ℕ) :
    pSlice p (g₁ + g₂) k = pSlice p g₁ k + pSlice p g₂ k := by
  ext m; simp only [pSlice_apply, add_apply]; split_ifs <;> simp

private lemma pSlice_neg (p : ℕ) (g : ArithmeticFunction R) (k : ℕ) :
    pSlice p (-g) k = -pSlice p g k := by
  ext m; simp only [pSlice_apply, neg_apply]; split_ifs <;> simp

private lemma pSlice_of_isPrimeAvoiding {p : ℕ} {h : ArithmeticFunction R}
    (hh : IsPrimeAvoiding p h) (k : ℕ) : pSlice p h k = if k = 0 then h else 0 := by
  ext m; rw [pSlice_apply]
  by_cases hpm : p ∣ m
  · rw [ite_eq_left hpm]; split_ifs with hk <;> [exact (hh hpm).symm; rfl]
  · rw [ite_eq_right hpm]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [ite_eq_right hk, zero_apply]; exact hh (dvd_mul_of_dvd_right (dvd_pow_self p hk) m)

private lemma pSlice_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pSlice p (1 : ArithmeticFunction R) k = if k = 0 then 1 else 0 :=
  pSlice_of_isPrimeAvoiding (isPrimeAvoiding_one hp) k

private lemma pSlice_single_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pSlice p (single p (1 : R)) k = if k = 1 then 1 else 0 := by
  ext m; rw [pSlice_apply]
  by_cases hpm : p ∣ m
  · rw [ite_eq_left hpm]; split_ifs with hk <;> [exact (isPrimeAvoiding_one hp hpm).symm; rfl]
  · rw [ite_eq_right hpm]
    have hm0 : m ≠ 0 := fun hm0 ↦ hpm (hm0 ▸ dvd_zero p)
    rcases k with _ | _ | k
    · rw [ite_eq_right one_ne_zero.symm, zero_apply, _root_.pow_zero, mul_one]
      exact single_apply_of_ne (n := p) (fun hmp ↦ hpm (hmp ▸ dvd_rfl)) 1
    · rw [ite_eq_left rfl, _root_.pow_one]
      by_cases hm1 : m = 1
      · subst hm1; rw [one_mul, single_apply_self hp.ne_zero, one_one]
      · rw [one_apply_ne hm1]
        exact single_apply_of_ne (n := p)
          (fun hmp ↦ hm1 (mul_right_cancel₀ hp.ne_zero (hmp.trans (one_mul p).symm))) 1
    · rw [ite_eq_right (by omega : k + 2 ≠ 1), zero_apply]
      refine single_apply_of_ne (n := p) (fun heq ↦ ?_) 1
      have hp2 : p < p ^ (k + 2) := by
        simpa only [_root_.pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k + 2)
      exact (lt_of_lt_of_le hp2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm0))).ne' heq

private lemma pSlice_mul {p : ℕ} (hp : p.Prime) (g₁ g₂ : ArithmeticFunction R) (k : ℕ) :
    pSlice p (g₁ * g₂) k =
      ∑ ij ∈ Finset.antidiagonal k, pSlice p g₁ ij.1 * pSlice p g₂ ij.2 := by
  ext m; by_cases hpm : p ∣ m
  · rw [isPrimeAvoiding_pSlice p (g₁ * g₂) k hpm]
    exact (IsPrimeAvoiding.finset_sum _ (fun ij _ ↦
      (isPrimeAvoiding_pSlice p g₁ ij.1).mul hp (isPrimeAvoiding_pSlice p g₂ ij.2)) hpm).symm
  have hm0 : m ≠ 0 := fun hm0 ↦ hpm (hm0 ▸ dvd_zero p)
  have hmpk0 : m * p ^ k ≠ 0 := mul_ne_zero hm0 (pow_ne_zero k hp.ne_zero)
  have hfac_pow : ∀ {x : ℕ} (i : ℕ), x ≠ 0 → ¬ p ∣ x → (x * p ^ i).factorization p = i :=
    fun {x} i hx0 hpx ↦ by
      rw [Nat.factorization_mul hx0 (pow_ne_zero i hp.ne_zero), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpx, hp.factorization_pow, Finsupp.single_eq_same,
        zero_add]
  have hsum_apply : (∑ ij ∈ Finset.antidiagonal k, pSlice p g₁ ij.1 * pSlice p g₂ ij.2) m =
      ∑ x ∈ Finset.antidiagonal k ×ˢ m.divisorsAntidiagonal,
        g₁ (x.2.1 * p ^ x.1.1) * g₂ (x.2.2 * p ^ x.1.2) := by
    rw [finset_sum_apply]; simp_rw [ArithmeticFunction.mul_apply]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ ?_
    have hab_eq : a * b = m := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_product.mp hx).2).1
    simp [pSlice_apply, show ¬ p ∣ a from fun hpa ↦ hpm (hab_eq ▸ dvd_mul_of_dvd_left hpa b),
      show ¬ p ∣ b from fun hpb ↦ hpm (hab_eq ▸ dvd_mul_of_dvd_right hpb a)]
  rw [pSlice_apply, ite_eq_right hpm, ArithmeticFunction.mul_apply, hsum_apply]; symm
  refine Finset.sum_nbij' (fun x ↦ (x.2.1 * p ^ x.1.1, x.2.2 * p ^ x.1.2))
    (fun uv ↦ ((uv.1.factorization p, uv.2.factorization p),
      (ordCompl[p] uv.1, ordCompl[p] uv.2))) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_product, Finset.mem_antidiagonal, Nat.mem_divisorsAntidiagonal] at hx ⊢
    rcases hx with ⟨rfl, rfl, hab0⟩
    exact ⟨by rw [_root_.pow_add]; ring, mul_ne_zero hab0 (pow_ne_zero (i + j) hp.ne_zero)⟩
  · rintro ⟨u, v⟩ huv
    rcases Nat.mem_divisorsAntidiagonal.mp huv with ⟨huv_eq, _⟩
    have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv_eq.symm ▸ hmpk0)
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv_eq.symm ▸ hmpk0)
    simp only [Finset.mem_product, Finset.mem_antidiagonal, Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, ?_, hm0⟩
    · have hfac := congrArg (fun n ↦ n.factorization p) huv_eq
      rwa [Nat.factorization_mul hu0 hv0, add_apply, hfac_pow k hm0 hpm] at hfac
    · have hm_c : ordCompl[p] m = m := by simp [Nat.factorization_eq_zero_of_not_dvd hpm]
      have hpk_c : ordCompl[p] (p ^ k) = 1 := by
        rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.div_self (pow_pos hp.pos k)]
      rw [← Nat.ordCompl_mul, huv_eq, Nat.ordCompl_mul, hm_c, hpk_c, mul_one]
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_product, Finset.mem_antidiagonal, Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨_, hab_eq, _⟩
    have hfi := hfac_pow i (left_ne_zero_of_mul (hab_eq.symm ▸ hm0))
      fun hpa ↦ hpm (hab_eq ▸ dvd_mul_of_dvd_left hpa b)
    have hfj := hfac_pow j (right_ne_zero_of_mul (hab_eq.symm ▸ hm0))
      fun hpb ↦ hpm (hab_eq ▸ dvd_mul_of_dvd_right hpb a)
    ext <;> simp [hfi, hfj, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  · rintro ⟨u, v⟩ _; ext <;> dsimp only <;> rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

private lemma pSlice_mul_single_pow_apply {p : ℕ} (hp : p.Prime) (g : ArithmeticFunction R)
    (r n : ℕ) (hn0 : n ≠ 0) :
    (pSlice p g r * (single p (1 : R)) ^ r) n =
      if r = n.factorization p then g n else 0 := by
  rw [single_pow_eq p r, ArithmeticFunction.mul_apply]
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hord : ordCompl[p] n * p ^ (n.factorization p) = n := by
    rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  by_cases hr : r = n.factorization p
  · rw [ite_eq_left hr]; subst hr
    rw [Finset.sum_eq_single (ordCompl[p] n, p ^ (n.factorization p))]
    · rw [pSlice_apply, ite_eq_right (Nat.not_dvd_ordCompl hp hn0), single_apply_self hpr0,
        mul_one, hord]
    · rintro ⟨a, b⟩ hab hne
      by_cases hb : b = p ^ (n.factorization p)
      · subst hb; exact (hne (Prod.ext
          (mul_right_cancel₀ hpr0 ((Nat.mem_divisorsAntidiagonal.mp hab).1.trans hord.symm))
          rfl)).elim
      · simp [single_apply_of_ne hb]
    · exact fun hmem ↦ (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨hord, hn0⟩)).elim
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab_eq : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
    by_cases hb : b = p ^ r
    · subst hb
      have hpa : p ∣ a := by
        by_contra hpa
        have hfac := congrArg (fun x ↦ x.factorization p) hab_eq
        rw [Nat.factorization_mul (left_ne_zero_of_mul (hab_eq.symm ▸ hn0)) hpr0, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpa, hp.factorization_pow, Finsupp.single_eq_same,
          zero_add] at hfac
        exact hr hfac
      simp [isPrimeAvoiding_pSlice p g r hpa]
    · simp [single_apply_of_ne hb]

private lemma sum_pSlice_mul_single_pow {p : ℕ} (hp : p.Prime) (g : ArithmeticFunction R)
    {N m : ℕ} (hmN : m < N) :
    ∑ k ∈ Finset.range N, (pSlice p g k * (single p (1 : R)) ^ k) m = g m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hfac_lt : m.factorization p < N := by
    have hpow_le : p ^ (m.factorization p) ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)
    have h2 : m.factorization p < p ^ (m.factorization p) :=
      lt_of_lt_of_le (m.factorization p).lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
    omega
  rw [Finset.sum_eq_single (m.factorization p)]
  · rw [pSlice_mul_single_pow_apply hp g _ m hm0, ite_eq_left rfl]
  · intro r _ hr; rw [pSlice_mul_single_pow_apply hp g r m hm0, ite_eq_right hr]
  · exact fun hmem ↦ (hmem (Finset.mem_range.mpr hfac_lt)).elim

private def evalPrimeAtFun (p : ℕ) (α g : ArithmeticFunction R) : ArithmeticFunction R where
  toFun m := ∑ k ∈ Finset.range (m + 1), (pSlice p g k * α ^ k) m
  map_zero' := by simp

private lemma evalPrimeAtFun_apply (p : ℕ) (α g : ArithmeticFunction R) (m : ℕ) :
    evalPrimeAtFun p α g m = ∑ k ∈ Finset.range (m + 1), (pSlice p g k * α ^ k) m := rfl

private lemma evalPrimeAtFun_apply_eq_sum_range {p : ℕ} {α : ArithmeticFunction R} (hα1 : α 1 = 0)
    (g : ArithmeticFunction R) {m N : ℕ} (hmN : m < N) :
    evalPrimeAtFun p α g m = ∑ k ∈ Finset.range N, (pSlice p g k * α ^ k) m := by
  rw [evalPrimeAtFun_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact apply_mul_pow_eq_zero_of_lt _ hα1 (by omega : m < k)

private def evalPrimeAt {p : ℕ} (hp : p.Prime) {α : ArithmeticFunction R}
    (hα1 : α 1 = 0) : ArithmeticFunction R →+* ArithmeticFunction R where
  toFun := evalPrimeAtFun p α
  map_zero' := by ext m; simp [evalPrimeAtFun_apply, pSlice_zero]
  map_one' := by
    ext m; rw [evalPrimeAtFun_apply, Finset.sum_eq_single 0]
    · simp [pSlice_one hp]
    · intro k _ hk0; simp [pSlice_one hp, hk0]
    · simp
  map_add' g₁ g₂ := by
    ext m; simp only [evalPrimeAtFun_apply, pSlice_add, add_mul, add_apply, Finset.sum_add_distrib]
  map_mul' g₁ g₂ := by
    ext m; let N := m + 1
    rw [evalPrimeAtFun_apply_eq_sum_range hα1 (g₁ * g₂) (Nat.lt_succ_self m)]
    have hlhs : ∑ k ∈ Finset.range N, (pSlice p (g₁ * g₂) k * α ^ k) m =
        ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
          ((pSlice p g₁ ij.1 * α ^ ij.1) * (pSlice p g₂ ij.2 * α ^ ij.2)) m := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pSlice_mul hp, Finset.sum_mul, finset_sum_apply]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hij, _root_.pow_add]; congr 1; ring
    have hrhs : (evalPrimeAtFun p α g₁ * evalPrimeAtFun p α g₂) m =
        ∑ x ∈ Finset.range N ×ˢ Finset.range N,
          ((pSlice p g₁ x.1 * α ^ x.1) * (pSlice p g₂ x.2 * α ^ x.2)) m := by
      rw [ArithmeticFunction.mul_apply]
      have hcongr :
          ∑ ab ∈ m.divisorsAntidiagonal, evalPrimeAtFun p α g₁ ab.1 * evalPrimeAtFun p α g₂ ab.2 =
            ∑ ab ∈ m.divisorsAntidiagonal,
              (∑ i ∈ Finset.range N, (pSlice p g₁ i * α ^ i) ab.1) *
                (∑ j ∈ Finset.range N, (pSlice p g₂ j * α ^ j) ab.2) := by
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
        have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hab).2
        have ha_le : a ≤ m := Nat.le_of_dvd hm0 ⟨b, (Nat.mem_divisorsAntidiagonal.mp hab).1.symm⟩
        have hb_le : b ≤ m := Nat.le_of_dvd hm0
          ⟨a, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp hab).1]⟩
        rw [evalPrimeAtFun_apply_eq_sum_range hα1 g₁ (by omega : a < N),
          evalPrimeAtFun_apply_eq_sum_range hα1 g₂ (by omega : b < N)]
      rw [hcongr]; simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [← Finset.sum_product']; rfl
    rw [hlhs, hrhs, Finset.sum_sigma']; symm
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ ⟨x.1 + x.2, x⟩) (fun x _ hne ↦ ?_)
      (fun _ _ _ _ _ _ heq ↦ Sigma.mk.inj_iff.mp heq |>.2 |> eq_of_heq) (fun y hy hne ↦ ?_)
      (fun _ _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
      by_contra! hge; apply hne
      have hpow : (pSlice p g₁ x.1 * α ^ x.1) * (pSlice p g₂ x.2 * α ^ x.2) =
          (pSlice p g₁ x.1 * pSlice p g₂ x.2) * α ^ (x.1 + x.2) := by rw [_root_.pow_add]; ring
      rw [hpow]; exact apply_mul_pow_eq_zero_of_lt _ hα1 (by omega : m < x.1 + x.2)
    · rcases y with ⟨k, i, j⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hy
      rcases hy with ⟨hk, rfl⟩
      exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hne, rfl⟩

private lemma evalPrimeAt_apply_of_isPrimeAvoiding {p : ℕ} (hp : p.Prime)
    {α h : ArithmeticFunction R} (hα1 : α 1 = 0) (hh : IsPrimeAvoiding p h) :
    evalPrimeAt hp hα1 h = h := by
  ext m; change evalPrimeAtFun p α h m = h m
  rw [evalPrimeAtFun_apply, Finset.sum_eq_single 0]
  · simp [pSlice_of_isPrimeAvoiding hh]
  · intro k _ hk0; simp [pSlice_of_isPrimeAvoiding hh, hk0]
  · simp

private lemma evalPrimeAt_single_prime {p : ℕ} (hp : p.Prime) {α : ArithmeticFunction R}
    (hα1 : α 1 = 0) : evalPrimeAt hp hα1 (single p 1) = α := by
  ext m; change evalPrimeAtFun p α (single p 1) m = α m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rw [evalPrimeAtFun_apply, Finset.sum_eq_single 1]
  · simp [pSlice_single_prime hp]
  · intro k _ hk1; simp [pSlice_single_prime hp, hk1]
  · exact fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega : 1 < m + 1))).elim

private lemma apply_geom_quotient_eq_zero_of_lt {X α : ArithmeticFunction R}
    (hX1 : X 1 = 0) (hα1 : α 1 = 0) (h : ArithmeticFunction R) {k d : ℕ} (hkd : d + 2 ≤ k) :
    (h * ∑ r ∈ Finset.range k, X ^ r * α ^ (k - 1 - r)) d = 0 := by
  refine ((minSupportIdeal R (2 ^ (k - 1))).mul_mem_left h
    (Submodule.sum_mem _ fun r hr ↦ ?_)) d (lt_trans (by omega : d < k - 1) (k - 1).lt_two_pow_self)
  rw [Finset.mem_range] at hr
  have h2pow : 2 ^ (k - 1) = 2 ^ r * 2 ^ (k - 1 - r) := by
    rw [← _root_.pow_add, show r + (k - 1 - r) = k - 1 by omega]
  rw [h2pow]
  exact mul_mem_minSupportIdeal (pow_mem_minSupportIdeal_two_pow hX1 r)
    (pow_mem_minSupportIdeal_two_pow hα1 (k - 1 - r))

private lemma sub_evalPrimeAt_dvd {p : ℕ} (hp : p.Prime) {α : ArithmeticFunction R}
    (hα1 : α 1 = 0) (g : ArithmeticFunction R) :
    single p 1 - α ∣ g - evalPrimeAt hp hα1 g := by
  let X : ArithmeticFunction R := single p 1
  have hX1 : X 1 = 0 := single_apply_of_ne hp.ne_one.symm 1
  let P : ℕ → ArithmeticFunction R := fun k ↦ ∑ r ∈ Finset.range k, X ^ r * α ^ (k - 1 - r)
  let Q : ArithmeticFunction R :=
    { toFun := fun d ↦ if d = 0 then 0 else ∑ k ∈ Finset.range (d + 2), (pSlice p g k * P k) d
      map_zero' := rfl }
  have hQ_eq : ∀ {d N : ℕ}, d ≠ 0 → d + 2 ≤ N →
      Q d = ∑ k ∈ Finset.range N, (pSlice p g k * P k) d := fun {d N} hd0 hdN ↦ by
    change (if d = 0 then 0 else ∑ k ∈ Finset.range (d + 2), (pSlice p g k * P k) d) = _
    rw [ite_eq_right hd0]
    refine Finset.sum_subset (Finset.range_mono hdN) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact apply_geom_quotient_eq_zero_of_lt hX1 hα1 (pSlice p g k) hk
  refine ⟨Q, ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  let N := n + 2
  have hlhs : (g - evalPrimeAt hp hα1 g) n =
      ∑ k ∈ Finset.range N, (pSlice p g k * (X ^ k - α ^ k)) n := by
    rw [sub_apply, ← sum_pSlice_mul_single_pow hp g (by omega : n < N)]
    change _ - evalPrimeAtFun p α g n = _
    rw [evalPrimeAtFun_apply_eq_sum_range hα1 g (by omega : n < N), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, sub_apply]
  rw [hlhs, ArithmeticFunction.mul_apply]
  have hrhs : ∑ ad ∈ n.divisorsAntidiagonal, (X - α) ad.1 * Q ad.2 =
      ∑ ad ∈ n.divisorsAntidiagonal,
        (X - α) ad.1 * ∑ k ∈ Finset.range N, (pSlice p g k * P k) ad.2 := by
    refine Finset.sum_congr rfl fun ⟨a, d⟩ had ↦ ?_
    have hd0 : d ≠ 0 := right_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp had).1.symm ▸ hn0)
    have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      ⟨a, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp had).1]⟩
    rw [hQ_eq hd0 (by omega : d + 2 ≤ N)]
  rw [hrhs]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : ((X - α) * (pSlice p g k * P k)) n =
      ∑ x ∈ n.divisorsAntidiagonal, (X - α) x.1 * (pSlice p g k * P k) x.2 := rfl
  rw [← hmul]; congr 1
  rw [← mul_assoc, mul_comm (X - α) (pSlice p g k), mul_assoc, ← pow_sub_pow_eq_sub_mul_sum]

private lemma eq_mul_pow_on_le_of_eq_on_le (h : ArithmeticFunction R)
    {β₁ β₂ : ArithmeticFunction R} {M : ℕ} (heq : ∀ d ≤ M, β₁ d = β₂ d) (k : ℕ) {m : ℕ}
    (hm : m ≤ M) : (h * β₁ ^ k) m = (h * β₂ ^ k) m := by
  have hsub : β₁ - β₂ ∈ minSupportIdeal R (M + 1) :=
    fun d hd ↦ sub_eq_zero.mpr (heq d (by omega))
  have hmem : h * β₁ ^ k - h * β₂ ^ k ∈ minSupportIdeal R (M + 1) := by
    rw [← mul_sub, pow_sub_pow_eq_sub_mul_sum, ← mul_assoc, mul_comm h (β₁ - β₂), mul_assoc]
    exact (minSupportIdeal R (M + 1)).mul_mem_right _ hsub
  exact sub_eq_zero.mp (hmem m (by omega))

private lemma eq_mul_pow_on_succ_of_eq_on_le (h : ArithmeticFunction R)
    {β₁ β₂ : ArithmeticFunction R} (hβ₁ : β₁ 1 = 0) (hβ₂ : β₂ 1 = 0) {N k : ℕ} (hk2 : 2 ≤ k)
    (heq : ∀ d ≤ N + 1, β₁ d = β₂ d) {m : ℕ} (hm : m ≤ N + 2) :
    (h * β₁ ^ k) m = (h * β₂ ^ k) m := by
  have hsub : β₁ - β₂ ∈ minSupportIdeal R (N + 2) :=
    fun d hd ↦ sub_eq_zero.mpr (heq d (by omega))
  have hgeom : ∑ r ∈ Finset.range k, β₁ ^ r * β₂ ^ (k - 1 - r) ∈ minSupportIdeal R 2 := by
    refine minSupportIdeal_antitone
      (Nat.le_self_pow (by omega : k - 1 ≠ 0) 2) (Submodule.sum_mem _ fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    have h2pow : 2 ^ (k - 1) = 2 ^ r * 2 ^ (k - 1 - r) := by
      rw [← _root_.pow_add, show r + (k - 1 - r) = k - 1 by omega]
    rw [h2pow]
    exact mul_mem_minSupportIdeal (pow_mem_minSupportIdeal_two_pow hβ₁ r)
      (pow_mem_minSupportIdeal_two_pow hβ₂ (k - 1 - r))
  have hprod : h * β₁ ^ k - h * β₂ ^ k ∈ minSupportIdeal R (N + 3) := by
    rw [← mul_sub, pow_sub_pow_eq_sub_mul_sum]
    exact minSupportIdeal_antitone (by omega : N + 3 ≤ (N + 2) * 2)
      ((minSupportIdeal R ((N + 2) * 2)).mul_mem_left h (mul_mem_minSupportIdeal hsub hgeom))
  exact sub_eq_zero.mp (hprod m (by omega))

private def weierstrassApprox (c : ℕ → ArithmeticFunction R) : ℕ → ArithmeticFunction R
  | 0 => 0
  | N + 1 => c 0 + ∑ k ∈ Finset.Icc 2 (N + 1), c k * (weierstrassApprox c N) ^ k

private lemma exists_fixed_point_of_approx {p : ℕ} (hp : p.Prime)
    (c : ℕ → ArithmeticFunction R) (hc_avoid : ∀ k, IsPrimeAvoiding p (c k)) (hc01 : c 0 1 = 0) :
    ∃ α : ArithmeticFunction R, IsPrimeAvoiding p α ∧ α 1 = 0 ∧
      ∀ m, α m = c 0 m + ∑ k ∈ Finset.Icc 2 m, (c k * α ^ k) m := by
  let approx := weierstrassApprox c
  have happrox_avoid : ∀ N, IsPrimeAvoiding p (approx N) := fun N ↦ by
    induction N with
    | zero => exact isPrimeAvoiding_zero p
    | succ N ih =>
      exact (hc_avoid 0).add (IsPrimeAvoiding.finset_sum _ fun k _ ↦
        (hc_avoid k).mul hp (ih.pow hp k))
  have happrox1 : ∀ N, approx N 1 = 0 := fun N ↦ by
    induction N with
    | zero => rfl
    | succ N ih =>
      change (c 0 + ∑ k ∈ Finset.Icc 2 (N + 1), c k * (approx N) ^ k) 1 = 0
      rw [add_apply, hc01, zero_add, finset_sum_apply]
      exact Finset.sum_eq_zero fun k hk ↦
        apply_mul_pow_eq_zero_of_lt (c k) ih (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hstep : ∀ N, ∀ m ≤ N + 1, approx (N + 1) m = approx N m := fun N ↦ by
    induction N with
    | zero =>
      intro m hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> [simp; rw [happrox1, happrox1]]
    | succ N ih =>
      intro m hm
      change (c 0 + ∑ k ∈ Finset.Icc 2 (N + 2), c k * (approx (N + 1)) ^ k) m =
        (c 0 + ∑ k ∈ Finset.Icc 2 (N + 1), c k * (approx N) ^ k) m
      rw [add_apply, add_apply, finset_sum_apply, finset_sum_apply]; congr 1
      have hdrop : ∑ k ∈ Finset.Icc 2 (N + 2), (c k * (approx (N + 1)) ^ k) m =
          ∑ k ∈ Finset.Icc 2 (N + 1), (c k * (approx (N + 1)) ^ k) m := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ (N + 1)))
          fun k hk₁ hk₂ ↦ ?_
        have hk_eq : k = N + 2 := by
          simp only [Finset.mem_Icc, not_and, not_le] at hk₁ hk₂; have := hk₂ hk₁.1; omega
        subst hk_eq
        exact apply_mul_pow_eq_zero_of_lt_two_pow (c (N + 2)) (happrox1 (N + 1))
          (lt_of_le_of_lt hm (N + 2).lt_two_pow_self)
      rw [hdrop]
      exact Finset.sum_congr rfl fun k hk ↦
        eq_mul_pow_on_succ_of_eq_on_le (c k) (happrox1 (N + 1)) (happrox1 N)
          (Finset.mem_Icc.mp hk).1 ih hm
  have hstab : ∀ m N, m ≤ N → approx N m = approx m m := fun m N hmN ↦ by
    induction N with
    | zero => rw [Nat.eq_zero_of_le_zero hmN]
    | succ N ih =>
      rcases eq_or_lt_of_le hmN with rfl | hlt
      · rfl
      · rw [hstep N m (by omega : m ≤ N + 1), ih (by omega : m ≤ N)]
  let α : ArithmeticFunction R := { toFun := fun m ↦ approx m m, map_zero' := rfl }
  have hα1 : α 1 = 0 := happrox1 1
  refine ⟨α, fun m hpm ↦ happrox_avoid m hpm, hα1, fun m ↦ ?_⟩
  have h1 : α m = approx (m + 1) m := (hstab m (m + 1) (Nat.le_succ m)).symm
  change α m = _; rw [h1]
  change (c 0 + ∑ k ∈ Finset.Icc 2 (m + 1), c k * (approx m) ^ k) m = _
  rw [add_apply, finset_sum_apply]; congr 1
  have hcongr : ∑ k ∈ Finset.Icc 2 (m + 1), (c k * (approx m) ^ k) m =
      ∑ k ∈ Finset.Icc 2 (m + 1), (c k * α ^ k) m :=
    Finset.sum_congr rfl fun k _ ↦
      eq_mul_pow_on_le_of_eq_on_le (c k) (β₂ := α) (fun d hd ↦ hstab d m hd) k le_rfl
  rw [hcongr]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ m)) fun k hk₁ hk₂ ↦ ?_
  have hk_eq : k = m + 1 := by
    simp only [Finset.mem_Icc, not_and, not_le] at hk₁ hk₂; have := hk₂ hk₁.1; omega
  subst hk_eq
  exact apply_mul_pow_eq_zero_of_lt (c (m + 1)) hα1 (Nat.lt_succ_self m)

private lemma exists_weierstrass_root {p : ℕ} (hp : p.Prime) {f : ArithmeticFunction R}
    (hf1 : f 1 = 0) (hfp : IsUnit (f p)) :
    ∃ α : ArithmeticFunction R, IsPrimeAvoiding p α ∧ α 1 = 0 ∧
      ∀ hα1 : α 1 = 0, evalPrimeAt hp hα1 f = 0 := by
  obtain ⟨u₀, hu₀⟩ : IsUnit (pSlice p f 1) := by
    rw [isUnit_iff_isUnit_apply_one, pSlice_apply, ite_eq_right hp.not_dvd_one, _root_.pow_one,
      one_mul]; exact hfp
  let u : ArithmeticFunction R := ↑u₀⁻¹
  have hu_mul : u * pSlice p f 1 = 1 := by rw [← hu₀]; exact Units.inv_mul u₀
  have hp1_mul : pSlice p f 1 * u = 1 := by rw [← hu₀]; exact Units.mul_inv u₀
  have hu_avoid : IsPrimeAvoiding p u := (isPrimeAvoiding_pSlice p f 1).of_mul_eq_one hp hp1_mul
  let c : ℕ → ArithmeticFunction R := fun k ↦ -(u * pSlice p f k)
  have hc_avoid : ∀ k, IsPrimeAvoiding p (c k) :=
    fun k ↦ (hu_avoid.mul hp (isPrimeAvoiding_pSlice p f k)).neg
  have hc01 : c 0 1 = 0 := by simp [c, pSlice_apply, hp.not_dvd_one, hf1]
  have hc1 : c 1 = -1 := by simp [c, hu_mul]
  obtain ⟨α, hα_avoid, hα1, hα_eq⟩ := exists_fixed_point_of_approx hp c hc_avoid hc01
  refine ⟨α, hα_avoid, hα1, fun hα1' ↦ ?_⟩
  have hpSlice_neg_uf : ∀ k, pSlice p (-(u * f)) k = c k := fun k ↦ by
    rw [pSlice_neg, pSlice_mul hp, Finset.sum_eq_single (0, k)]
    · simp [pSlice_of_isPrimeAvoiding hu_avoid, c]
    · rintro ⟨i, j⟩ hij hne
      have hijk : i + j = k := Finset.mem_antidiagonal.mp hij
      have hi0 : i ≠ 0 := fun hi0 ↦ hne (Prod.ext hi0 (by omega))
      simp [pSlice_of_isPrimeAvoiding hu_avoid, hi0]
    · simp
  have heval_neg_uf : evalPrimeAt hp hα1' (-(u * f)) = 0 := by
    ext m; rcases m with _ | m
    · exact (evalPrimeAt hp hα1' (-(u * f))).map_zero
    · change evalPrimeAtFun p α (-(u * f)) (m + 1) = 0
      rw [evalPrimeAtFun_apply]; simp_rw [hpSlice_neg_uf]
      have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [_root_.pow_zero, mul_one, _root_.pow_one, hc1, neg_one_mul, neg_apply]
      rw [hα_eq (m + 1)]; ring
  have hu_eval : u * evalPrimeAt hp hα1' f = 0 := by
    rwa [map_neg, map_mul, evalPrimeAt_apply_of_isPrimeAvoiding hp hα1' hu_avoid,
      neg_eq_zero] at heval_neg_uf
  calc
    evalPrimeAt hp hα1' f = (pSlice p f 1 * u) * evalPrimeAt hp hα1' f := by rw [hp1_mul, one_mul]
    _ = pSlice p f 1 * (u * evalPrimeAt hp hα1' f) := mul_assoc _ _ _
    _ = 0 := by rw [hu_eval, mul_zero]

private lemma ker_evalPrimeAt_eq_span {p : ℕ} (hp : p.Prime) {α : ArithmeticFunction R}
    (hα_avoid : IsPrimeAvoiding p α) (hα1 : α 1 = 0) :
    RingHom.ker (evalPrimeAt hp hα1) = Ideal.span {single p 1 - α} := by
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hg; rw [Ideal.mem_span_singleton]
    simpa [hg] using sub_evalPrimeAt_dvd hp hα1 g
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub,
      evalPrimeAt_single_prime hp hα1, evalPrimeAt_apply_of_isPrimeAvoiding hp hα1 hα_avoid,
      sub_self]
end Helpers

/-- Over any commutative integral domain `R`, if `p` is prime, `f 1 = 0`, and `IsUnit (f p)`, then
the principal ideal `Ideal.span {f}` in `ArithmeticFunction R` is prime. -/
theorem isPrime_span_singleton_of_prime_apply_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {f : ArithmeticFunction R} {p : ℕ} (hp : p.Prime) (hf1 : f 1 = 0) (hfp : IsUnit (f p)) :
    (Ideal.span {f}).IsPrime := by
  obtain ⟨α, hα_avoid, hα1, hroot⟩ := exists_weierstrass_root hp hf1 hfp
  have hf_ker : evalPrimeAt hp hα1 f = 0 := hroot hα1
  obtain ⟨w, hfw⟩ : single p 1 - α ∣ f := by simpa [hf_ker] using sub_evalPrimeAt_dvd hp hα1 f
  have hw1 : w 1 = f p := by
    have hval := DFunLike.congr_fun hfw p
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ (single p (1 : R) - α) x * w y, hp.sum_divisors,
      Nat.div_self hp.pos, Nat.div_one] at hval
    have h1 : (single p (1 : R) - α) 1 = 0 := by
      rw [sub_apply, single_apply_of_ne hp.ne_one.symm, hα1, sub_self]
    have hp_val : (single p (1 : R) - α) p = 1 := by
      rw [sub_apply, single_apply_self hp.ne_zero, hα_avoid dvd_rfl, sub_zero]
    rw [h1, hp_val, one_mul, zero_mul, add_zero] at hval
    exact hval.symm
  have hwu : IsUnit w := isUnit_iff_isUnit_apply_one.mpr (hw1 ▸ hfp)
  have hspan : Ideal.span {f} = Ideal.span {single p 1 - α} := by
    refine Ideal.span_singleton_eq_span_singleton.mpr ?_
    obtain ⟨u, rfl⟩ := hwu
    exact ⟨u⁻¹, by rw [hfw, mul_assoc, Units.mul_inv, mul_one]⟩
  rw [hspan, ← ker_evalPrimeAt_eq_span hp hα_avoid hα1]
  exact RingHom.ker_isPrime (evalPrimeAt hp hα1)

/-- Over a field `K`, if `p` is prime, `f 1 = 0`, and `f p ≠ 0`, then the principal ideal
`Ideal.span {f}` in `ArithmeticFunction K` is prime. -/
theorem isPrime_span_singleton_of_prime_apply_ne_zero {K : Type*} [Field K]
    {f : ArithmeticFunction K} {p : ℕ} (hp : p.Prime) (hf1 : f 1 = 0) (hfp : f p ≠ 0) :
    (Ideal.span {f}).IsPrime :=
  isPrime_span_singleton_of_prime_apply_isUnit hp hf1 hfp.isUnit

/-- Over a field `K`, for any prime `p` and any `f : ArithmeticFunction K` with `f p ≠ 0`, the
principal ideal `Ideal.span {f}` is prime if and only if `f 1 = 0`. -/
theorem isPrime_span_singleton_iff_apply_one_eq_zero_of_prime_apply_ne_zero {K : Type*} [Field K]
    {f : ArithmeticFunction K} {p : ℕ} (hp : p.Prime) (hfp : f p ≠ 0) :
    (Ideal.span {f}).IsPrime ↔ f 1 = 0 := by
  refine ⟨fun hP ↦ ?_, fun hf1 ↦ isPrime_span_singleton_of_prime_apply_ne_zero hp hf1 hfp⟩
  by_contra hf1
  exact hP.ne_top (Ideal.span_singleton_eq_top.mpr (isUnit_iff_apply_one_ne_zero.mpr hf1))
end LinearPrimeIdeals

end ArithmeticFunction
