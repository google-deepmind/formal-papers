module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Data.Int.ChineseRemainder

import Mathlib.Tactic.Ring

/-!
# The Generalized Chinese Remainder Theorem in Commutative Rings and Principal Ideal Domains

This module develops reusable theory for finite systems of simultaneous congruences
`m i ∣ x - a i` (`i ∈ s`) over commutative rings, principal ideal domains, Euclidean domains, and
the integers `ℤ`, covering both the explicit classical pairwise-coprime interpolation formula and
the general non-coprime compatibility criterion.

## Main declarations

- `PaperLib.Ring.IsLcm`, `PaperLib.Ring.isLcm_def`, `PaperLib.Ring.isLcm_iff`,
  `PaperLib.Ring.IsLcm.dvd_of_mem`, `PaperLib.Ring.IsLcm.dvd`, `PaperLib.Ring.IsLcm.dvd_iff`,
  `PaperLib.Ring.isLcm_empty`, `PaperLib.Ring.isLcm_empty_one`,
  `PaperLib.Ring.isLcm_singleton_self`, `PaperLib.Ring.isLcm_singleton`,
  `PaperLib.Ring.IsLcm.associated`, `PaperLib.Ring.IsLcm.of_associated`,
  `PaperLib.Ring.IsLcm.eq_zero_iff`, `PaperLib.Ring.IsLcm.ne_zero_iff`,
  `PaperLib.Finset.isLcm_lcm`, `PaperLib.Ring.isLcm_iff_associated_lcm`:
  universal divisibility predicate for least common multiples of finite families and its relation
  to `Finset.lcm` in normalized GCD monoids.
- `PaperLib.Ideal.span_singleton_eq_iInf_iff_isLcm`, `PaperLib.Ring.IsLcm.span_singleton_eq_iInf`,
  `PaperLib.Ring.IsLcm.span_singleton_eq_span_singleton`, `PaperLib.Ring.finsetLcm`,
  `PaperLib.Ring.finsetLcm_def`, `PaperLib.Ideal.span_singleton_finsetLcm`,
  `PaperLib.Ring.isLcm_finsetLcm`, `PaperLib.Ring.finsetLcm_dvd_iff`,
  `PaperLib.Ring.dvd_finsetLcm`, `PaperLib.Ring.exists_isLcm`,
  `PaperLib.Ring.isLcm_prod_of_pairwise_isCoprime`,
  `PaperLib.Ideal.iInf_span_singleton_eq_span_singleton_prod`,
  `PaperLib.Ring.IsLcm.associated_prod`:
  ideal-intersection characterization of least common multiples, principal-ideal-ring generator
  `PaperLib.Ring.finsetLcm`, and coincidence with the product for pairwise coprime moduli.
- `PaperLib.Ring.crtCofactor`, `PaperLib.Ring.crtCofactor_def`,
  `PaperLib.Ring.crtCofactor_empty`, `PaperLib.Ring.crtCofactor_singleton_self`,
  `PaperLib.Ring.mul_crtCofactor`, `PaperLib.Ring.dvd_crtCofactor_of_mem_of_ne`,
  `PaperLib.Ring.isCoprime_crtCofactor`, `PaperLib.Ring.crtSum`, `PaperLib.Ring.crtSum_def`,
  `PaperLib.Ring.crtSum_empty`, `PaperLib.Ring.crtSum_singleton`,
  `PaperLib.Ring.dvd_crtSum_sub`, `PaperLib.Ring.exists_dvd_mul_crtCofactor_sub_one`,
  `PaperLib.Ring.exists_crtSum_forall_dvd_sub`,
  `PaperLib.Ring.exists_forall_dvd_sub_of_pairwise_isCoprime`,
  `PaperLib.Ring.IsLcm.dvd_sub_of_forall_dvd_sub`,
  `PaperLib.Ring.IsLcm.forall_dvd_sub_iff_dvd_sub`,
  `PaperLib.Ring.prod_dvd_sub_of_forall_dvd_sub`,
  `PaperLib.Ring.forall_dvd_sub_iff_prod_dvd_sub`:
  explicit cofactor-product Chinese Remainder interpolation sum and uniqueness modulo any least
  common multiple or product of pairwise coprime moduli.
- `PaperLib.Ideal.inf_span_singleton_sup_span_singleton`,
  `PaperLib.Ideal.inf_sup_right_of_isPrincipalIdealRing`,
  `PaperLib.Ideal.iInf_sup_of_isPrincipalIdealRing`, `PaperLib.Ideal.exists_forall_sub_mem_iff`,
  `PaperLib.Ring.exists_forall_dvd_sub_iff`,
  `PaperLib.Ring.exists_forall_dvd_sub_iff_isBezoutGcd_dvd`,
  `PaperLib.Ring.exists_forall_dvd_sub_iff_forall_common_divisor`,
  `PaperLib.Ring.exists_forall_dvd_sub_iff_gcd_dvd`,
  `PaperLib.EuclideanDomain.exists_forall_dvd_sub_iff`:
  distributivity of ideal sum over finite intersections in Bézout and principal ideal domains and
  the general non-coprime Chinese Remainder Theorem for finite systems of congruences.
- `PaperLib.Int.modEq_crtSum`, `PaperLib.Int.exists_crtSum_forall_modEq`,
  `PaperLib.Int.forall_modEq_iff_modEq_lcm`,
  `PaperLib.Int.forall_modEq_iff_modEq_of_forall_modEq`,
  `PaperLib.Int.forall_modEq_iff_modEq_prod`, `PaperLib.Int.exists_forall_modEq_iff`,
  `PaperLib.Int.exists_modEq_four_six_and_not_lcm_dvd`:
  specializations to `ℤ` and concrete witness showing that pairwise `\mathrm{gcd}` compatibility
  cannot be replaced by `\mathrm{lcm}` divisibility.

## References

* Diego Munuera-Merayo, *On Mignotte Secret Sharing Schemes over Gaussian Integers*,
  arXiv:2104.06361 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Function

namespace PaperLib

namespace Ring

/-! ### Least common multiples of finite families -/

section CommMonoidWithZero

variable {R ι : Type*} [CommMonoidWithZero R]

/-- An element `L : R` is a least common multiple of a finite family `(m i)_{i ∈ s}` if every
`m i` (`i ∈ s`) divides `L` and `L` divides every common multiple `c` of `(m i)_{i ∈ s}`. -/
@[expose] def IsLcm (s : Finset ι) (m : ι → R) (L : R) : Prop :=
  (∀ i ∈ s, m i ∣ L) ∧ ∀ c : R, (∀ i ∈ s, m i ∣ c) → L ∣ c

/-- Definitional unfolding of `Ring.IsLcm`. -/
theorem isLcm_def (s : Finset ι) (m : ι → R) (L : R) :
    IsLcm s m L ↔ (∀ i ∈ s, m i ∣ L) ∧ ∀ c : R, (∀ i ∈ s, m i ∣ c) → L ∣ c :=
  Iff.rfl

/-- Every member of the family divides a least common multiple. -/
theorem IsLcm.dvd_of_mem {s : Finset ι} {m : ι → R} {L : R} (hL : IsLcm s m L)
    {i : ι} (hi : i ∈ s) : m i ∣ L :=
  hL.1 i hi

/-- A least common multiple divides every common multiple of the family. -/
theorem IsLcm.dvd {s : Finset ι} {m : ι → R} {L c : R} (hL : IsLcm s m L)
    (hc : ∀ i ∈ s, m i ∣ c) : L ∣ c :=
  hL.2 c hc

/-- Universal divisibility characterization of a least common multiple `L`: `L ∣ c` if and only if
`m i ∣ c` for all `i ∈ s`. -/
theorem IsLcm.dvd_iff {s : Finset ι} {m : ι → R} {L c : R} (hL : IsLcm s m L) :
    L ∣ c ↔ ∀ i ∈ s, m i ∣ c :=
  ⟨fun h _ hi ↦ (hL.dvd_of_mem hi).trans h, hL.dvd⟩

/-- An element `L` is a least common multiple of `(m i)_{i ∈ s}` if and only if dividing `c` by `L`
is equivalent to dividing `c` by `m i` for every `i ∈ s`. -/
theorem isLcm_iff {s : Finset ι} {m : ι → R} {L : R} :
    IsLcm s m L ↔ ∀ c : R, L ∣ c ↔ ∀ i ∈ s, m i ∣ c :=
  ⟨fun hL _ ↦ hL.dvd_iff, fun h ↦ ⟨(h L).mp dvd_rfl, fun c hc ↦ (h c).mpr hc⟩⟩

/-- Over the empty index set, `L` is a least common multiple if and only if `L` is a unit. -/
@[simp]
theorem isLcm_empty (m : ι → R) (L : R) :
    IsLcm (∅ : Finset ι) m L ↔ IsUnit L := by
  simp only [IsLcm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, forall_const,
    true_and, isUnit_iff_dvd_one]
  exact ⟨fun h ↦ h 1, fun h c ↦ h.trans (one_dvd c)⟩

/-- `1` is a least common multiple of the empty family. -/
theorem isLcm_empty_one (m : ι → R) :
    IsLcm (∅ : Finset ι) m (1 : R) := by
  rw [isLcm_empty]
  exact isUnit_one

/-- For a singleton index set `{i}`, `m i` is a least common multiple of itself. -/
@[simp]
theorem isLcm_singleton_self (m : ι → R) (i : ι) :
    IsLcm ({i} : Finset ι) m (m i) := by
  simp [IsLcm]

/-- Any two least common multiples of the same finite family divide each other. -/
theorem IsLcm.dvd_of_isLcm {s : Finset ι} {m : ι → R} {L₁ L₂ : R}
    (h₁ : IsLcm s m L₁) (h₂ : IsLcm s m L₂) : L₁ ∣ L₂ :=
  h₁.dvd h₂.1

/-- Being a least common multiple is preserved under association. -/
theorem IsLcm.of_associated {s : Finset ι} {m : ι → R} {L₁ L₂ : R}
    (h₁ : IsLcm s m L₁) (hassoc : Associated L₁ L₂) : IsLcm s m L₂ := by
  rw [isLcm_iff]
  intro c
  rw [← hassoc.dvd_iff_dvd_left, h₁.dvd_iff]

end CommMonoidWithZero

section IsCancelMulZero

variable {R ι : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]

/-- In a cancellative commutative monoid with zero, any two least common multiples of the same
finite family are associated. -/
theorem IsLcm.associated {s : Finset ι} {m : ι → R} {L₁ L₂ : R}
    (h₁ : IsLcm s m L₁) (h₂ : IsLcm s m L₂) : Associated L₁ L₂ :=
  associated_of_dvd_dvd (h₁.dvd_of_isLcm h₂) (h₂.dvd_of_isLcm h₁)

/-- For a singleton `{i}` in a cancellative commutative monoid with zero, `L` is a least common
multiple if and only if `m i` and `L` are associated. -/
@[simp]
theorem isLcm_singleton (m : ι → R) (i : ι) (L : R) :
    IsLcm ({i} : Finset ι) m L ↔ Associated (m i) L :=
  ⟨(isLcm_singleton_self m i).associated, (isLcm_singleton_self m i).of_associated⟩

end IsCancelMulZero

section NoZeroDivisors

variable {R ι : Type*} [CommMonoidWithZero R] [NoZeroDivisors R] [Nontrivial R]

/-- In a nontrivial domain, a least common multiple `L` of `(m i)_{i ∈ s}` equals `0` if and only
if `m i = 0` for some `i ∈ s`. -/
theorem IsLcm.eq_zero_iff {s : Finset ι} {m : ι → R} {L : R} (hL : IsLcm s m L) :
    L = 0 ↔ ∃ i ∈ s, m i = 0 := by
  constructor
  · intro hL0
    have hdvd : L ∣ ∏ i ∈ s, m i := hL.dvd fun i hi ↦ Finset.dvd_prod_of_mem m hi
    rw [hL0, zero_dvd_iff, Finset.prod_eq_zero_iff] at hdvd
    exact hdvd
  · rintro ⟨i, hi, hmi⟩
    have hdvd : m i ∣ L := hL.dvd_of_mem hi
    rwa [hmi, zero_dvd_iff] at hdvd

/-- In a nontrivial domain, a least common multiple `L` of `(m i)_{i ∈ s}` is nonzero if and only
if `m i ≠ 0` for all `i ∈ s`. -/
theorem IsLcm.ne_zero_iff {s : Finset ι} {m : ι → R} {L : R} (hL : IsLcm s m L) :
    L ≠ 0 ↔ ∀ i ∈ s, m i ≠ 0 := by
  rw [ne_eq, hL.eq_zero_iff, not_exists]
  simp only [not_and]

end NoZeroDivisors

end Ring

namespace Finset

variable {R ι : Type*} [CommMonoidWithZero R] [NormalizedGCDMonoid R]

/-- In a normalized GCD monoid, `s.lcm m` satisfies `Ring.IsLcm s m (s.lcm m)`. -/
theorem isLcm_lcm (s : Finset ι) (m : ι → R) : Ring.IsLcm s m (s.lcm m) :=
  ⟨fun _ hi ↦ Finset.dvd_lcm hi, fun _ hc ↦ Finset.lcm_dvd hc⟩

end Finset

namespace Ring

variable {R ι : Type*}

/-- In a normalized GCD monoid, `L` is a least common multiple of `(m i)_{i ∈ s}` if and only if
`s.lcm m` and `L` are associated. -/
theorem isLcm_iff_associated_lcm [CommMonoidWithZero R] [NormalizedGCDMonoid R]
    (s : Finset ι) (m : ι → R) (L : R) :
    IsLcm s m L ↔ Associated (s.lcm m) L :=
  ⟨(Finset.isLcm_lcm s m).associated, (Finset.isLcm_lcm s m).of_associated⟩

end Ring

/-! ### Ideal-intersection characterization of least common multiples -/

namespace Ideal

variable {R ι : Type*} [CommRing R]

/-- The principal ideal `Ideal.span {L}` equals the intersection `⨅ i ∈ s, Ideal.span {m i}` if and
only if `L` is a least common multiple of `(m i)_{i ∈ s}`. -/
theorem span_singleton_eq_iInf_iff_isLcm (s : Finset ι) (m : ι → R) (L : R) :
    Ideal.span ({L} : Set R) = (⨅ i ∈ s, Ideal.span ({m i} : Set R)) ↔ Ring.IsLcm s m L := by
  rw [Ring.isLcm_iff, SetLike.ext_iff]
  refine forall_congr' fun c ↦ ?_
  simp only [Ideal.mem_span_singleton, Ideal.mem_iInf]

end Ideal

namespace Ring

section CommRing

variable {R ι : Type*} [CommRing R]

/-- If `L` is a least common multiple of `(m i)_{i ∈ s}`, then `Ideal.span {L}` equals
`⨅ i ∈ s, Ideal.span {m i}`. -/
theorem IsLcm.span_singleton_eq_iInf {s : Finset ι} {m : ι → R} {L : R}
    (hL : IsLcm s m L) :
    Ideal.span ({L} : Set R) = ⨅ i ∈ s, Ideal.span ({m i} : Set R) :=
  (Ideal.span_singleton_eq_iInf_iff_isLcm s m L).mpr hL

/-- Any two least common multiples of `(m i)_{i ∈ s}` generate the same principal ideal. -/
theorem IsLcm.span_singleton_eq_span_singleton {s : Finset ι} {m : ι → R} {L₁ L₂ : R}
    (h₁ : IsLcm s m L₁) (h₂ : IsLcm s m L₂) :
    Ideal.span ({L₁} : Set R) = Ideal.span ({L₂} : Set R) := by
  rw [h₁.span_singleton_eq_iInf, h₂.span_singleton_eq_iInf]

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, then the product `∏ i ∈ s, m i` is a least
common multiple of `(m i)_{i ∈ s}`. -/
theorem isLcm_prod_of_pairwise_isCoprime {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) :
    IsLcm s m (∏ i ∈ s, m i) :=
  ⟨fun _ hi ↦ Finset.dvd_prod_of_mem m hi, fun _ hc ↦ Finset.prod_dvd_of_coprime hcop hc⟩

/-- In a commutative domain, any least common multiple `L` of a pairwise coprime family
`(m i)_{i ∈ s}` is associated to the product `∏ i ∈ s, m i`. -/
theorem IsLcm.associated_prod [IsDomain R] {s : Finset ι} {m : ι → R} {L : R}
    (hL : IsLcm s m L) (hcop : (s : Set ι).Pairwise (IsCoprime on m)) :
    Associated L (∏ i ∈ s, m i) :=
  hL.associated (isLcm_prod_of_pairwise_isCoprime hcop)

end CommRing

end Ring

namespace Ideal

variable {R ι : Type*} [CommRing R]

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, then the intersection of the principal ideals
`Ideal.span {m i}` equals `Ideal.span {∏ i ∈ s, m i}`. -/
theorem iInf_span_singleton_eq_span_singleton_prod {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) :
    (⨅ i ∈ s, Ideal.span ({m i} : Set R)) = Ideal.span ({∏ i ∈ s, m i} : Set R) :=
  (Ring.isLcm_prod_of_pairwise_isCoprime hcop).span_singleton_eq_iInf.symm

end Ideal

namespace Ring

section IsPrincipalIdealRing

variable {R ι : Type*} [CommRing R] [IsPrincipalIdealRing R]

/-- Canonical choice of a least common multiple of `(m i)_{i ∈ s}` in a commutative principal ideal
ring, defined as the generator of `⨅ i ∈ s, Ideal.span {m i}`. -/
@[expose] noncomputable def finsetLcm (s : Finset ι) (m : ι → R) : R :=
  Submodule.IsPrincipal.generator (⨅ i ∈ s, Ideal.span ({m i} : Set R))

/-- Definitional unfolding of `PaperLib.Ring.finsetLcm`. -/
theorem finsetLcm_def (s : Finset ι) (m : ι → R) :
    finsetLcm s m = Submodule.IsPrincipal.generator (⨅ i ∈ s, Ideal.span ({m i} : Set R)) :=
  rfl

end IsPrincipalIdealRing

end Ring

namespace Ideal

/-- The principal ideal generated by `PaperLib.Ring.finsetLcm s m` is
`⨅ i ∈ s, Ideal.span {m i}`. -/
@[simp]
theorem span_singleton_finsetLcm {R ι : Type*} [CommRing R] [IsPrincipalIdealRing R]
    (s : Finset ι) (m : ι → R) :
    Ideal.span ({Ring.finsetLcm s m} : Set R) = ⨅ i ∈ s, Ideal.span ({m i} : Set R) :=
  Ideal.span_singleton_generator _

end Ideal

namespace Ring

section IsPrincipalIdealRing

variable {R ι : Type*} [CommRing R] [IsPrincipalIdealRing R]

/-- `PaperLib.Ring.finsetLcm s m` satisfies the least-common-multiple predicate
`PaperLib.Ring.IsLcm s m`. -/
theorem isLcm_finsetLcm (s : Finset ι) (m : ι → R) :
    IsLcm s m (finsetLcm s m) :=
  (Ideal.span_singleton_eq_iInf_iff_isLcm s m (finsetLcm s m)).mp
    (Ideal.span_singleton_finsetLcm s m)

/-- Universal divisibility property of `PaperLib.Ring.finsetLcm s m`. -/
theorem finsetLcm_dvd_iff {s : Finset ι} {m : ι → R} {c : R} :
    finsetLcm s m ∣ c ↔ ∀ i ∈ s, m i ∣ c :=
  (isLcm_finsetLcm s m).dvd_iff

/-- Each modulus `m i` (`i ∈ s`) divides `PaperLib.Ring.finsetLcm s m`. -/
theorem dvd_finsetLcm {s : Finset ι} {m : ι → R} {i : ι} (hi : i ∈ s) :
    m i ∣ finsetLcm s m :=
  (isLcm_finsetLcm s m).dvd_of_mem hi

/-- Every finite family of elements in a commutative principal ideal ring has a least common
multiple. -/
theorem exists_isLcm (s : Finset ι) (m : ι → R) : ∃ L : R, IsLcm s m L :=
  ⟨finsetLcm s m, isLcm_finsetLcm s m⟩

end IsPrincipalIdealRing

/-! ### Explicit classical pairwise-coprime Chinese Remainder Theorem -/

section ExplicitCRT

variable {R ι : Type*}

section CommSemiring

variable [CommSemiring R] [DecidableEq ι]

/-- The `i`-th cofactor product `q i = ∏ j ∈ s.erase i, m j` in the explicit Chinese Remainder
interpolation formula. -/
@[expose] def crtCofactor (s : Finset ι) (m : ι → R) (i : ι) : R :=
  ∏ j ∈ s.erase i, m j

/-- Definitional unfolding of `PaperLib.Ring.crtCofactor`. -/
theorem crtCofactor_def (s : Finset ι) (m : ι → R) (i : ι) :
    crtCofactor s m i = ∏ j ∈ s.erase i, m j :=
  rfl

/-- The cofactor product over the empty index set is `1`. -/
@[simp]
theorem crtCofactor_empty (m : ι → R) (i : ι) :
    crtCofactor (∅ : Finset ι) m i = 1 := by
  simp [crtCofactor]

/-- The cofactor product at `i` over the singleton `{i}` is `1`. -/
@[simp]
theorem crtCofactor_singleton_self (m : ι → R) (i : ι) :
    crtCofactor ({i} : Finset ι) m i = 1 := by
  simp [crtCofactor]

/-- Multiplying `m i` by its cofactor product `PaperLib.Ring.crtCofactor s m i` recovers the full
product `∏ j ∈ s, m j` for `i ∈ s`. -/
theorem mul_crtCofactor {s : Finset ι} {m : ι → R} {i : ι} (hi : i ∈ s) :
    m i * crtCofactor s m i = ∏ j ∈ s, m j :=
  Finset.mul_prod_erase s m hi

/-- For `j ∈ s` with `j ≠ i`, the modulus `m j` divides the cofactor product
`PaperLib.Ring.crtCofactor s m i`. -/
theorem dvd_crtCofactor_of_mem_of_ne {s : Finset ι} {m : ι → R} {i j : ι}
    (hj : j ∈ s) (hne : j ≠ i) :
    m j ∣ crtCofactor s m i :=
  Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hne, hj⟩)

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, then `m i` is coprime to its cofactor product
`PaperLib.Ring.crtCofactor s m i` for every `i ∈ s`. -/
theorem isCoprime_crtCofactor {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) {i : ι} (hi : i ∈ s) :
    IsCoprime (m i) (crtCofactor s m i) := by
  refine IsCoprime.prod_right fun j hj ↦ ?_
  obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
  exact hcop hi hjs hne.symm

/-- The explicit Chinese Remainder interpolation sum
`∑ i ∈ s, a i * PaperLib.Ring.crtCofactor s m i * r i`. -/
@[expose] def crtSum (s : Finset ι) (m a r : ι → R) : R :=
  ∑ i ∈ s, a i * crtCofactor s m i * r i

/-- Definitional unfolding of `Ring.crtSum`. -/
theorem crtSum_def (s : Finset ι) (m a r : ι → R) :
    crtSum s m a r = ∑ i ∈ s, a i * crtCofactor s m i * r i :=
  rfl

/-- The Chinese Remainder interpolation sum over the empty index set is `0`. -/
@[simp]
theorem crtSum_empty (m a r : ι → R) :
    crtSum (∅ : Finset ι) m a r = 0 := by
  simp [crtSum]

/-- The Chinese Remainder interpolation sum over a singleton `{i}` is `a i * r i`. -/
@[simp]
theorem crtSum_singleton (m a r : ι → R) (i : ι) :
    crtSum ({i} : Finset ι) m a r = a i * r i := by
  simp [crtSum]

end CommSemiring

section CommRing

variable [CommRing R]

/-- **Explicit Chinese Remainder Formula.** If `r : ι → R` satisfies
`m i ∣ r i * Ring.crtCofactor s m i - 1` for every `i ∈ s`, then `x = Ring.crtSum s m a r`
satisfies `m i ∣ x - a i` for every `i ∈ s`. -/
theorem dvd_crtSum_sub [DecidableEq ι] {s : Finset ι} {m a r : ι → R}
    (hr : ∀ i ∈ s, m i ∣ r i * crtCofactor s m i - 1) {i : ι} (hi : i ∈ s) :
    m i ∣ crtSum s m a r - a i := by
  rw [crtSum_def, ← Finset.add_sum_erase s _ hi]
  have hsplit :
      a i * crtCofactor s m i * r i +
          (∑ j ∈ s.erase i, a j * crtCofactor s m j * r j) - a i =
        a i * (r i * crtCofactor s m i - 1) +
          ∑ j ∈ s.erase i, a j * crtCofactor s m j * r j := by
    ring
  rw [hsplit]
  refine dvd_add ((hr i hi).mul_left (a i)) (Finset.dvd_sum fun j hj ↦ ?_)
  obtain ⟨hne, _⟩ := Finset.mem_erase.mp hj
  have hdvd : m i ∣ crtCofactor s m j := dvd_crtCofactor_of_mem_of_ne hi hne.symm
  exact (hdvd.mul_left (a j)).mul_right (r j)

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, there exist Bézout multipliers `r : ι → R` such
that `m i ∣ r i * Ring.crtCofactor s m i - 1` for every `i ∈ s`. -/
theorem exists_dvd_mul_crtCofactor_sub_one [DecidableEq ι] {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) :
    ∃ r : ι → R, ∀ i ∈ s, m i ∣ r i * crtCofactor s m i - 1 := by
  have hex : ∀ i : ι, ∃ ri : R, i ∈ s → m i ∣ ri * crtCofactor s m i - 1 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨u, v, huv⟩ := isCoprime_crtCofactor hcop hi
      refine ⟨v, fun _ ↦ ⟨-u, ?_⟩⟩
      calc
        v * crtCofactor s m i - 1 = (u * m i + v * crtCofactor s m i) - 1 - u * m i := by ring
        _ = 1 - 1 - u * m i := by rw [huv]
        _ = m i * (-u) := by ring
    · exact ⟨0, fun his ↦ (hi his).elim⟩
  choose r hr using hex
  exact ⟨r, hr⟩

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, then for any target residues `a : ι → R` there
exist multipliers `r : ι → R` such that `Ring.crtSum s m a r` solves the simultaneous congruences
`m i ∣ Ring.crtSum s m a r - a i` (`i ∈ s`). -/
theorem exists_crtSum_forall_dvd_sub [DecidableEq ι] {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) (a : ι → R) :
    ∃ r : ι → R, ∀ i ∈ s, m i ∣ crtSum s m a r - a i := by
  obtain ⟨r, hr⟩ := exists_dvd_mul_crtCofactor_sub_one hcop
  exact ⟨r, fun _ hi ↦ dvd_crtSum_sub hr hi⟩

/-- If `(m i)_{i ∈ s}` is pairwise coprime on `s`, then for any target residues `a : ι → R` there
exists `x : R` such that `m i ∣ x - a i` for all `i ∈ s`. -/
theorem exists_forall_dvd_sub_of_pairwise_isCoprime {s : Finset ι} {m : ι → R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) (a : ι → R) :
    ∃ x : R, ∀ i ∈ s, m i ∣ x - a i := by
  classical
  obtain ⟨r, hr⟩ := exists_crtSum_forall_dvd_sub hcop a
  exact ⟨crtSum s m a r, hr⟩

/-- Any two solutions `x, y : R` to a system of congruences `m i ∣ x - a i` (`i ∈ s`) differ by a
multiple of any least common multiple `L` of `(m i)_{i ∈ s}`. -/
theorem IsLcm.dvd_sub_of_forall_dvd_sub {s : Finset ι} {m a : ι → R} {L x y : R}
    (hL : IsLcm s m L) (hx : ∀ i ∈ s, m i ∣ x - a i) (hy : ∀ i ∈ s, m i ∣ y - a i) :
    L ∣ x - y := by
  refine hL.dvd fun i hi ↦ ?_
  have hsub : x - y = (x - a i) - (y - a i) := by ring
  rw [hsub]
  exact dvd_sub (hx i hi) (hy i hi)

/-- Given a particular solution `x₀` to `m i ∣ x₀ - a i` (`i ∈ s`) and a least common multiple `L`
of `(m i)_{i ∈ s}`, an element `x : R` solves `m i ∣ x - a i` for all `i ∈ s` if and only if
`L ∣ x - x₀`. -/
theorem IsLcm.forall_dvd_sub_iff_dvd_sub {s : Finset ι} {m a : ι → R} {L x₀ x : R}
    (hL : IsLcm s m L) (hx₀ : ∀ i ∈ s, m i ∣ x₀ - a i) :
    (∀ i ∈ s, m i ∣ x - a i) ↔ L ∣ x - x₀ := by
  refine ⟨fun hx ↦ hL.dvd_sub_of_forall_dvd_sub hx hx₀, fun hLx i hi ↦ ?_⟩
  have hadd : x - a i = (x - x₀) + (x₀ - a i) := by ring
  rw [hadd]
  exact dvd_add ((hL.dvd_of_mem hi).trans hLx) (hx₀ i hi)

/-- When `(m i)_{i ∈ s}` is pairwise coprime on `s`, any two solutions `x, y : R` to
`m i ∣ x - a i` (`i ∈ s`) satisfy `(∏ i ∈ s, m i) ∣ x - y`. -/
theorem prod_dvd_sub_of_forall_dvd_sub {s : Finset ι} {m a : ι → R} {x y : R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m))
    (hx : ∀ i ∈ s, m i ∣ x - a i) (hy : ∀ i ∈ s, m i ∣ y - a i) :
    (∏ i ∈ s, m i) ∣ x - y :=
  (isLcm_prod_of_pairwise_isCoprime hcop).dvd_sub_of_forall_dvd_sub hx hy

/-- When `(m i)_{i ∈ s}` is pairwise coprime on `s` and `x₀` is a solution to `m i ∣ x₀ - a i`
(`i ∈ s`), an element `x : R` is a solution if and only if `(∏ i ∈ s, m i) ∣ x - x₀`. -/
theorem forall_dvd_sub_iff_prod_dvd_sub {s : Finset ι} {m a : ι → R} {x₀ x : R}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m))
    (hx₀ : ∀ i ∈ s, m i ∣ x₀ - a i) :
    (∀ i ∈ s, m i ∣ x - a i) ↔ (∏ i ∈ s, m i) ∣ x - x₀ :=
  (isLcm_prod_of_pairwise_isCoprime hcop).forall_dvd_sub_iff_dvd_sub hx₀

end CommRing

end ExplicitCRT

end Ring

/-! ### Ideal distributivity and non-coprime Chinese Remainder Theorem -/

namespace Ideal

variable {R ι : Type*} [CommRing R] [IsDomain R]

/-- **Distributivity of principal ideal sum over intersection in a Bézout domain.** For any elements
`a, b, k` of a commutative Bézout domain `R`,
`(Ideal.span {a} ⊓ Ideal.span {b}) ⊔ Ideal.span {k} =
  (Ideal.span {a} ⊔ Ideal.span {k}) ⊓ (Ideal.span {b} ⊔ Ideal.span {k})`. -/
theorem inf_span_singleton_sup_span_singleton [IsBezout R] (a b k : R) :
    (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)) ⊔ Ideal.span ({k} : Set R) =
      (Ideal.span ({a} : Set R) ⊔ Ideal.span ({k} : Set R)) ⊓
        (Ideal.span ({b} : Set R) ⊔ Ideal.span ({k} : Set R)) := by
  refine le_antisymm
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_
  intro z hz
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simpa using hz
  · let d : R := IsBezout.gcd a b
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply hab
      have ha0 : d ∣ a := IsBezout.gcd_dvd_left a b
      have hb0 : d ∣ b := IsBezout.gcd_dvd_right a b
      rw [hd0, zero_dvd_iff] at ha0 hb0
      exact ⟨ha0, hb0⟩
    obtain ⟨a', ha'⟩ := IsBezout.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := IsBezout.gcd_dvd_right a b
    obtain ⟨u, v, huv_d⟩ := IsBezout.gcd_eq_sum a b
    have huv : u * a' + v * b' = 1 := by
      apply mul_left_cancel₀ hd_ne
      calc
        d * (u * a' + v * b') = u * (d * a') + v * (d * b') := by ring
        _ = u * a + v * b := by rw [← ha', ← hb']
        _ = d := huv_d
        _ = d * 1 := (mul_one d).symm
    rcases Submodule.mem_inf.mp hz with ⟨hz₁, hz₂⟩
    rw [Submodule.mem_sup] at hz₁ hz₂
    rcases hz₁ with ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩
    rcases hz₂ with ⟨p₂, hp₂, q₂, hq₂, hpq₂⟩
    obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton.mp hp₁
    obtain ⟨y₁, rfl⟩ := Ideal.mem_span_singleton.mp hq₁
    obtain ⟨x₂, rfl⟩ := Ideal.mem_span_singleton.mp hp₂
    obtain ⟨y₂, rfl⟩ := Ideal.mem_span_singleton.mp hq₂
    rw [Submodule.mem_sup]
    refine ⟨(u * x₂ + v * x₁) * (d * a' * b'), ?_, (a' * u * y₂ + b' * v * y₁) * k, ?_, ?_⟩
    · refine ⟨Ideal.mem_span_singleton.mpr ⟨b' * (u * x₂ + v * x₁), ?_⟩,
        Ideal.mem_span_singleton.mpr ⟨a' * (u * x₂ + v * x₁), ?_⟩⟩
      · rw [ha']
        ring
      · rw [hb']
        ring
    · exact Ideal.mem_span_singleton.mpr ⟨a' * u * y₂ + b' * v * y₁, by ring⟩
    · calc
        (u * x₂ + v * x₁) * (d * a' * b') + (a' * u * y₂ + b' * v * y₁) * k
          = u * a' * ((d * b') * x₂ + k * y₂) + v * b' * ((d * a') * x₁ + k * y₁) := by ring
        _ = u * a' * (b * x₂ + k * y₂) + v * b' * (a * x₁ + k * y₁) := by rw [← ha', ← hb']
        _ = u * a' * z + v * b' * z := by rw [hpq₂, hpq₁]
        _ = (u * a' + v * b') * z := by ring
        _ = z := by rw [huv, one_mul]

/-- In a commutative principal ideal domain, ideal sum distributes over binary ideal intersection:
`(I ⊓ J) ⊔ K = (I ⊔ K) ⊓ (J ⊔ K)`. -/
theorem inf_sup_right_of_isPrincipalIdealRing [IsPrincipalIdealRing R] (I J K : Ideal R) :
    (I ⊓ J) ⊔ K = (I ⊔ K) ⊓ (J ⊔ K) := by
  rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J,
    ← Ideal.span_singleton_generator K]
  exact inf_span_singleton_sup_span_singleton _ _ _

/-- In a commutative principal ideal domain, ideal sum distributes over any finite intersection of
ideals: `(⨅ i ∈ s, I i) ⊔ K = ⨅ i ∈ s, (I i ⊔ K)`. -/
theorem iInf_sup_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    (s : Finset ι) (I : ι → Ideal R) (K : Ideal R) :
    (⨅ i ∈ s, I i) ⊔ K = ⨅ i ∈ s, (I i ⊔ K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.iInf_insert, inf_sup_right_of_isPrincipalIdealRing, ih]

/-- **Non-Coprime Chinese Remainder Theorem for Ideals in a PID.** Over a commutative principal
ideal domain `R`, a finite system of congruences `x - a i ∈ I i` (`i ∈ s`) has a simultaneous
solution `x : R` if and only if `a i - a j ∈ I i ⊔ I j` for all `i ∈ s` and `j ∈ s`. -/
theorem exists_forall_sub_mem_iff [IsPrincipalIdealRing R]
    {s : Finset ι} {I : ι → Ideal R} {a : ι → R} :
    (∃ x : R, ∀ i ∈ s, x - a i ∈ I i) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ I i ⊔ I j := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    have hsplit : a i - a j = -(x - a i) + (x - a j) := by ring
    rw [hsplit]
    exact Submodule.add_mem_sup ((I i).neg_mem (hx i hi)) (hx j hj)
  · classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp⟩
    | insert k s hk ih =>
      intro hpair
      obtain ⟨x₀, hx₀⟩ := ih fun i hi j hj ↦
        hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      have hmem : x₀ - a k ∈ ⨅ i ∈ s, (I i ⊔ I k) := by
        rw [Ideal.mem_iInf]
        intro i
        rw [Ideal.mem_iInf]
        intro hi
        have hsplit : x₀ - a k = (x₀ - a i) + (a i - a k) := by ring
        rw [hsplit]
        exact (I i ⊔ I k).add_mem (Ideal.mem_sup_left (hx₀ i hi))
          (hpair i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self k s))
      rw [← iInf_sup_of_isPrincipalIdealRing s I (I k), Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, hu, v, hv, huv⟩
      refine ⟨x₀ - u, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have heq : x₀ - u - a j = v := by
          calc
            x₀ - u - a j = (x₀ - a j) - u := by ring
            _ = (u + v) - u := by rw [← huv]
            _ = v := by ring
        rwa [heq]
      · have hsplit : x₀ - u - a j = (x₀ - a j) - u := by ring
        rw [hsplit]
        have hu_mem : u ∈ I j := by
          rw [Ideal.mem_iInf] at hu
          exact Ideal.mem_iInf.mp (hu j) hjs
        exact (I j).sub_mem (hx₀ j hjs) hu_mem

end Ideal

namespace Ring

section NonCoprimeCRT

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Non-Coprime Chinese Remainder Theorem in a PID (Ideal Sum Form).** A finite system of
congruences `m i ∣ x - a i` (`i ∈ s`) in a principal ideal domain `R` has a simultaneous solution
`x : R` if and only if `a i - a j ∈ Ideal.span {m i} ⊔ Ideal.span {m j}` for all `i, j ∈ s`. -/
theorem exists_forall_dvd_sub_iff {s : Finset ι} {m a : ι → R} :
    (∃ x : R, ∀ i ∈ s, m i ∣ x - a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ Ideal.span ({m i} : Set R) ⊔ Ideal.span ({m j} : Set R) := by
  simp_rw [← Ideal.mem_span_singleton]
  exact Ideal.exists_forall_sub_mem_iff

/-- **Non-Coprime Chinese Remainder Theorem in a PID (Bézout GCD Form).** A finite system of
congruences `m i ∣ x - a i` (`i ∈ s`) in a principal ideal domain `R` has a simultaneous solution
`x : R` if and only if `IsBezout.gcd (m i) (m j) ∣ a i - a j` for all `i, j ∈ s`. -/
theorem exists_forall_dvd_sub_iff_isBezoutGcd_dvd {s : Finset ι} {m a : ι → R} :
    (∃ x : R, ∀ i ∈ s, m i ∣ x - a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, IsBezout.gcd (m i) (m j) ∣ a i - a j := by
  rw [exists_forall_dvd_sub_iff]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [← Ideal.span_union, Set.singleton_union, ← IsBezout.span_gcd, Ideal.mem_span_singleton]

/-- **Non-Coprime Chinese Remainder Theorem in a PID (Universal Common-Divisor Form).** A finite
system of congruences `m i ∣ x - a i` (`i ∈ s`) in a principal ideal domain `R` has a simultaneous
solution `x : R` if and only if every common divisor `g` of `m i` and `m j` divides `a i - a j` for
all `i, j ∈ s`. -/
theorem exists_forall_dvd_sub_iff_forall_common_divisor {s : Finset ι} {m a : ι → R} :
    (∃ x : R, ∀ i ∈ s, m i ∣ x - a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, ∀ g : R, g ∣ m i → g ∣ m j → g ∣ a i - a j := by
  rw [exists_forall_dvd_sub_iff_isBezoutGcd_dvd]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  exact ⟨fun h g hgi hgj ↦ (IsBezout.dvd_gcd hgi hgj).trans h,
    fun h ↦ h (IsBezout.gcd (m i) (m j))
      (IsBezout.gcd_dvd_left (m i) (m j)) (IsBezout.gcd_dvd_right (m i) (m j))⟩

/-- **Non-Coprime Chinese Remainder Theorem in a PID with `GCDMonoid`.** A finite system of
congruences `m i ∣ x - a i` (`i ∈ s`) has a simultaneous solution `x : R` if and only if
`GCDMonoid.gcd (m i) (m j) ∣ a i - a j` for all `i, j ∈ s`. -/
theorem exists_forall_dvd_sub_iff_gcd_dvd [GCDMonoid R] {s : Finset ι} {m a : ι → R} :
    (∃ x : R, ∀ i ∈ s, m i ∣ x - a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, GCDMonoid.gcd (m i) (m j) ∣ a i - a j := by
  rw [exists_forall_dvd_sub_iff_forall_common_divisor]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  exact ⟨fun h ↦ h (GCDMonoid.gcd (m i) (m j)) (gcd_dvd_left _ _) (gcd_dvd_right _ _),
    fun h g hgi hgj ↦ (dvd_gcd hgi hgj).trans h⟩

end NonCoprimeCRT

end Ring

namespace EuclideanDomain

variable {R ι : Type*} [EuclideanDomain R] [DecidableEq R]

/-- **Non-Coprime Chinese Remainder Theorem in a Euclidean Domain.** A finite system of congruences
`m i ∣ x - a i` (`i ∈ s`) in a Euclidean domain `R` has a simultaneous solution `x : R` if and only
if `EuclideanDomain.gcd (m i) (m j) ∣ a i - a j` for all `i, j ∈ s`. -/
theorem exists_forall_dvd_sub_iff {s : Finset ι} {m a : ι → R} :
    (∃ x : R, ∀ i ∈ s, m i ∣ x - a i) ↔
      ∀ i ∈ s, ∀ j ∈ s, EuclideanDomain.gcd (m i) (m j) ∣ a i - a j := by
  rw [Ring.exists_forall_dvd_sub_iff_forall_common_divisor]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  exact ⟨fun h ↦ h (EuclideanDomain.gcd (m i) (m j))
      (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _),
    fun h g hgi hgj ↦ (EuclideanDomain.dvd_gcd hgi hgj).trans h⟩

end EuclideanDomain

/-! ### Specialization to integer congruences -/

namespace Int

variable {ι : Type*}

/-- If `r : ι → ℤ` satisfies `r i * Ring.crtCofactor s m i ≡ 1 [ZMOD m i]` for every `i ∈ s`, then
`Ring.crtSum s m a r ≡ a i [ZMOD m i]` for every `i ∈ s`. -/
theorem modEq_crtSum [DecidableEq ι] {s : Finset ι} {m a r : ι → ℤ}
    (hr : ∀ i ∈ s, r i * Ring.crtCofactor s m i ≡ 1 [ZMOD m i]) {i : ι} (hi : i ∈ s) :
    Ring.crtSum s m a r ≡ a i [ZMOD m i] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  refine Ring.dvd_crtSum_sub (fun j hj ↦ ?_) hi
  exact Int.modEq_iff_dvd.mp (hr j hj).symm

/-- For pairwise coprime integer moduli `(m i)_{i ∈ s}` and any target residues `a : ι → ℤ`, there
exist multipliers `r : ι → ℤ` such that `Ring.crtSum s m a r ≡ a i [ZMOD m i]` for all `i ∈ s`. -/
theorem exists_crtSum_forall_modEq [DecidableEq ι] {s : Finset ι} {m : ι → ℤ}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) (a : ι → ℤ) :
    ∃ r : ι → ℤ, ∀ i ∈ s, Ring.crtSum s m a r ≡ a i [ZMOD m i] := by
  obtain ⟨r, hr⟩ := Ring.exists_crtSum_forall_dvd_sub hcop a
  refine ⟨r, fun i hi ↦ ?_⟩
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact hr i hi

/-- Two integers `x, y : ℤ` are congruent modulo `m i` for all `i ∈ s` if and only if they are
congruent modulo `s.lcm m`. -/
theorem forall_modEq_iff_modEq_lcm {s : Finset ι} {m : ι → ℤ} {x y : ℤ} :
    (∀ i ∈ s, x ≡ y [ZMOD m i]) ↔ x ≡ y [ZMOD s.lcm m] := by
  simp only [Int.modEq_iff_dvd, ← Finset.lcm_dvd_iff]

/-- Given a particular solution `x₀ : ℤ` to `x₀ ≡ a i [ZMOD m i]` (`i ∈ s`), an integer `x : ℤ`
solves `x ≡ a i [ZMOD m i]` for all `i ∈ s` if and only if `x ≡ x₀ [ZMOD s.lcm m]`. -/
theorem forall_modEq_iff_modEq_of_forall_modEq {s : Finset ι} {m a : ι → ℤ} {x₀ x : ℤ}
    (hx₀ : ∀ i ∈ s, x₀ ≡ a i [ZMOD m i]) :
    (∀ i ∈ s, x ≡ a i [ZMOD m i]) ↔ x ≡ x₀ [ZMOD s.lcm m] := by
  rw [← forall_modEq_iff_modEq_lcm]
  refine forall₂_congr fun i hi ↦ ?_
  exact ⟨fun hx ↦ hx.trans (hx₀ i hi).symm, fun hx ↦ hx.trans (hx₀ i hi)⟩

/-- When `(m i)_{i ∈ s}` is pairwise coprime on `s`, `x ≡ y [ZMOD m i]` holds for all `i ∈ s` if
and only if `x ≡ y [ZMOD ∏ i ∈ s, m i]`. -/
theorem forall_modEq_iff_modEq_prod {s : Finset ι} {m : ι → ℤ}
    (hcop : (s : Set ι).Pairwise (IsCoprime on m)) {x y : ℤ} :
    (∀ i ∈ s, x ≡ y [ZMOD m i]) ↔ x ≡ y [ZMOD ∏ i ∈ s, m i] := by
  simp only [Int.modEq_iff_dvd, ← (Ring.isLcm_prod_of_pairwise_isCoprime hcop).dvd_iff]

/-- **Non-Coprime Chinese Remainder Theorem for Finite Systems of Integer Congruences.** A finite
system of integer congruences `x ≡ a i [ZMOD m i]` (`i ∈ s`) has a simultaneous solution `x : ℤ` if
and only if `a i ≡ a j [ZMOD ↑(Int.gcd (m i) (m j))]` for all `i, j ∈ s`. -/
theorem exists_forall_modEq_iff {s : Finset ι} {m a : ι → ℤ} :
    (∃ x : ℤ, ∀ i ∈ s, x ≡ a i [ZMOD m i]) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [ZMOD ↑(Int.gcd (m i) (m j))] := by
  have hlhs : (∃ x : ℤ, ∀ i ∈ s, x ≡ a i [ZMOD m i]) ↔ ∃ x : ℤ, ∀ i ∈ s, m i ∣ x - a i := by
    refine exists_congr fun x ↦ forall₂_congr fun i _ ↦ ?_
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  rw [hlhs, Ring.exists_forall_dvd_sub_iff_forall_common_divisor]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ h (Int.gcd (m i) (m j) : ℤ) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _),
    fun h g hgi hgj ↦ (Int.dvd_coe_gcd hgi hgj).trans h⟩

/-- Concrete sharpness witness on `ℤ`: the non-coprime system `x ≡ 0 [ZMOD 4]` and `x ≡ 2 [ZMOD 6]`
has a simultaneous solution (`x = 8`), even though `Int.lcm 4 6 = 12` does not divide `0 - 2`. -/
theorem exists_modEq_four_six_and_not_lcm_dvd :
    (∃ x : ℤ, x ≡ 0 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]) ∧ ¬ ((Int.lcm 4 6 : ℕ) : ℤ) ∣ (0 - 2) := by
  refine ⟨⟨8, by decide, by decide⟩, by decide⟩

end Int

end PaperLib

end
