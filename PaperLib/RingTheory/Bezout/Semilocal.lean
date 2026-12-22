module

public import PaperLib.RingTheory.Bezout.MaximalSpectrum
public import Mathlib.RingTheory.Valuation.ValuationRing

import PaperLib.RingTheory.Bezout.Basic

/-!
# Semilocal Prüfer Domains and Semilocal Bézout Rings

This module proves that every semilocal commutative ring whose localizations at maximal ideals
have total divisibility (`PreValuationRing`) is a Bézout ring in which every $2$-generated ideal
$(a, b)$ admits a single generator of the form $a + c b$. In particular, a semilocal integral
domain (having finite `MaximalSpectrum`) is a Bézout domain if and only if its localization at
every maximal ideal is a valuation domain (`ValuationRing`). Combining this equivalence with
factorization theory in Bézout rings shows that atomic and ACCP (`WfDvdMonoid`) semilocal Prüfer
domains are both unique factorization domains and principal ideal domains, and the localization
$\mathbb{Z}_{(2)}$ provides a concrete non-field semilocal witness.

## Main declarations

- `PaperLib.IsLocalRing.dvd_left_of_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.dvd_right_of_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.span_pair_eq_span_add_mul_of_mem_maximalIdeal`: in a local commutative ring
  $V$, if $a \mid b$ and $c \in \mathfrak{m}_V$, then $a + c b$ divides both $a$ and $b$, so
  $(a, b) = (a + c b)$.
- `PaperLib.ValuationRing.dvd_right_of_not_dvd_of_isUnit`,
  `PaperLib.ValuationRing.dvd_left_of_not_dvd_of_isUnit`: in a local ring with total divisibility
  (`PreValuationRing`, and in particular any valuation domain `ValuationRing`), if $a \nmid b$ and
  $c$ is a unit, then $a + c b$ divides both $b$ and $a$.
- `PaperLib.Localization.AtPrime.dvd_left_of_dvd_iff_mem`,
  `PaperLib.Localization.AtPrime.dvd_right_of_dvd_iff_mem`: at a maximal ideal
  $M \in \mathrm{Max}(D)$ with total divisibility in $D_M$, an element $c \in D$ cutting out local
  divisibility of $b$ by $a$ makes the image of $a + c b$ divide the images of both $a$ and $b$ in
  $D_M$.
- `PaperLib.exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum_of_preValuationRing_atPrime`,
  `PaperLib.exists_span_pair_eq_span_singleton_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_finite_maximalSpectrum`: explicit
  $(a + c b)$ generators and local-global Bézout characterization of semilocal rings and semilocal
  Prüfer domains.
- `PaperLib.uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_exists_factors`,
  `PaperLib.isPrincipalIdealRing_of_finite_maximalSpectrum_of_exists_factors`,
  `PaperLib.uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_wfDvdMonoid`,
  `PaperLib.isPrincipalIdealRing_of_finite_maximalSpectrum_of_wfDvdMonoid`: atomic and ACCP
  semilocal Prüfer domains are unique factorization domains and principal ideal domains.
- `PaperLib.Int.two_ne_zero_localizationAtPrime_two`,
  `PaperLib.Int.not_isUnit_two_localizationAtPrime_two`,
  `PaperLib.Int.not_isField_localizationAtPrime_two`,
  `PaperLib.Int.exists_span_pair_eq_span_add_mul_localizationAtPrime_two`:
  active non-field semilocal domain witness on $\mathbb{Z}_{(2)}$.

## Source correspondence

- Subsection:
  `PaperLib.IsLocalRing.dvd_left_of_mem_maximalIdeal`,
  `PaperLib.ValuationRing.dvd_right_of_not_dvd_of_isUnit`,
  `PaperLib.exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_finite_maximalSpectrum`,
  `PaperLib.uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_exists_factors`,
  `PaperLib.Int.exists_span_pair_eq_span_add_mul_localizationAtPrime_two`.
- Lemma:
  `PaperLib.IsLocalRing.dvd_left_of_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.dvd_right_of_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.span_pair_eq_span_add_mul_of_mem_maximalIdeal`,
  `PaperLib.ValuationRing.dvd_right_of_not_dvd_of_isUnit`,
  `PaperLib.ValuationRing.dvd_left_of_not_dvd_of_isUnit`,
  `PaperLib.Localization.AtPrime.dvd_left_of_dvd_iff_mem`,
  `PaperLib.Localization.AtPrime.dvd_right_of_dvd_iff_mem`.
- Theorem:
  `PaperLib.exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum_of_preValuationRing_atPrime`,
  `PaperLib.exists_span_pair_eq_span_singleton_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_finite_maximalSpectrum`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_finite_maximalSpectrum`.
- Corollary:
  `PaperLib.uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_exists_factors`,
  `PaperLib.isPrincipalIdealRing_of_finite_maximalSpectrum_of_exists_factors`,
  `PaperLib.uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_wfDvdMonoid`,
  `PaperLib.isPrincipalIdealRing_of_finite_maximalSpectrum_of_wfDvdMonoid`.
- Example:
  `PaperLib.Int.two_ne_zero_localizationAtPrime_two`,
  `PaperLib.Int.not_isUnit_two_localizationAtPrime_two`,
  `PaperLib.Int.not_isField_localizationAtPrime_two`,
  `PaperLib.Int.exists_span_pair_eq_span_add_mul_localizationAtPrime_two`.
-/

public section

namespace PaperLib

private theorem span_pair_eq_span_add_mul_of_dvd {R : Type*} [CommRing R] {a b c : R}
    (ha : a + c * b ∣ a) (hb : a + c * b ∣ b) :
    Ideal.span {a, b} = Ideal.span {a + c * b} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr ha, Ideal.mem_span_singleton.mpr hb⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_left _ c (Ideal.subset_span (by simp)))

section LocalLinearCombinations

section IsLocalRing

variable {V : Type*} [CommRing V] [IsLocalRing V]

/-- In a local commutative ring $V$ with maximal ideal $\mathfrak{m}_V$, if $a \mid b$ and
$c \in \mathfrak{m}_V$, then $a + c b \mid a$. -/
theorem IsLocalRing.dvd_left_of_mem_maximalIdeal {a b c : V} (hab : a ∣ b)
    (hc : c ∈ IsLocalRing.maximalIdeal V) : a + c * b ∣ a := by
  obtain ⟨q, rfl⟩ := hab
  have hcq : c * q ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.maximalIdeal V).mul_mem_right q hc
  have hu : IsUnit (1 + c * q) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h1 : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
      simpa using (IsLocalRing.maximalIdeal V).sub_mem hmem hcq
    exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨↑u⁻¹, ?_⟩
  calc a = a * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = a * (1 + c * q) * ↑u⁻¹ := by rw [← hu_eq, mul_assoc]
    _ = (a + c * (a * q)) * ↑u⁻¹ := by ring

/-- In a local commutative ring $V$ with maximal ideal $\mathfrak{m}_V$, if $a \mid b$ and
$c \in \mathfrak{m}_V$, then $a + c b \mid b$. -/
theorem IsLocalRing.dvd_right_of_mem_maximalIdeal {a b c : V} (hab : a ∣ b)
    (hc : c ∈ IsLocalRing.maximalIdeal V) : a + c * b ∣ b :=
  dvd_trans (IsLocalRing.dvd_left_of_mem_maximalIdeal hab hc) hab

/-- In a local commutative ring $V$ with maximal ideal $\mathfrak{m}_V$, if $a \mid b$ and
$c \in \mathfrak{m}_V$, then the $2$-generated ideal $(a, b)$ equals $(a + c b)$. -/
theorem IsLocalRing.span_pair_eq_span_add_mul_of_mem_maximalIdeal {a b c : V} (hab : a ∣ b)
    (hc : c ∈ IsLocalRing.maximalIdeal V) :
    Ideal.span {a, b} = Ideal.span {a + c * b} :=
  span_pair_eq_span_add_mul_of_dvd
    (IsLocalRing.dvd_left_of_mem_maximalIdeal hab hc)
    (IsLocalRing.dvd_right_of_mem_maximalIdeal hab hc)

end IsLocalRing

section PreValuationRing

variable {V : Type*} [CommRing V] [IsLocalRing V] [PreValuationRing V]

/-- In a local commutative ring $V$ with total divisibility (`PreValuationRing`, and in particular
any valuation domain `ValuationRing`), if $a \nmid b$ and $c$ is a unit, then $a + c b \mid b$. -/
theorem ValuationRing.dvd_right_of_not_dvd_of_isUnit {a b c : V} (hab : ¬ (a ∣ b))
    (hc : IsUnit c) : a + c * b ∣ b := by
  have hba : b ∣ a := (ValuationRing.dvd_total a b).resolve_left hab
  obtain ⟨r, rfl⟩ := hba
  have hr_not_unit : ¬ IsUnit r := by
    rintro ⟨u, rfl⟩
    exact hab ⟨↑u⁻¹, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
  have hr_mem : r ∈ IsLocalRing.maximalIdeal V := by
    by_contra hr_notMem
    exact hr_not_unit (IsLocalRing.notMem_maximalIdeal.mp hr_notMem)
  have hrc_unit : IsUnit (r + c) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hc_mem : c ∈ IsLocalRing.maximalIdeal V := by
      simpa using (IsLocalRing.maximalIdeal V).sub_mem hmem hr_mem
    exact IsLocalRing.notMem_maximalIdeal.mpr hc hc_mem
  obtain ⟨u, hu_eq⟩ := hrc_unit
  refine ⟨↑u⁻¹, ?_⟩
  calc b = b * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = b * (r + c) * ↑u⁻¹ := by rw [← hu_eq, mul_assoc]
    _ = (b * r + c * b) * ↑u⁻¹ := by ring

/-- In a local commutative ring $V$ with total divisibility (`PreValuationRing`, and in particular
any valuation domain `ValuationRing`), if $a \nmid b$ and $c$ is a unit, then $a + c b \mid a$. -/
theorem ValuationRing.dvd_left_of_not_dvd_of_isUnit {a b c : V} (hab : ¬ (a ∣ b))
    (hc : IsUnit c) : a + c * b ∣ a :=
  dvd_trans (ValuationRing.dvd_right_of_not_dvd_of_isUnit hab hc)
    ((ValuationRing.dvd_total a b).resolve_left hab)

end PreValuationRing

section LocalizationAtPrime

variable {D : Type*} [CommRing D]

private theorem Localization.AtPrime.dvd_left_and_right_of_dvd_iff_mem {M : MaximalSpectrum D}
    [PreValuationRing (Localization.AtPrime M.asIdeal)] {a b c : D}
    (hc : (algebraMap D (Localization.AtPrime M.asIdeal) a ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b) ↔ c ∈ M.asIdeal) :
    (algebraMap D (Localization.AtPrime M.asIdeal) (a + c * b) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) a) ∧
    (algebraMap D (Localization.AtPrime M.asIdeal) (a + c * b) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b) := by
  have : M.asIdeal.IsPrime := M.isMaximal.isPrime
  rw [map_add, map_mul]
  let f := algebraMap D (Localization.AtPrime M.asIdeal)
  by_cases hab : f a ∣ f b
  · have hc_loc : f c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime M.asIdeal) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem f (hc.mp hab)
    exact ⟨IsLocalRing.dvd_left_of_mem_maximalIdeal hab hc_loc,
      IsLocalRing.dvd_right_of_mem_maximalIdeal hab hc_loc⟩
  · have hc_unit : IsUnit (f c) :=
      IsLocalization.map_units (Localization.AtPrime M.asIdeal)
        (⟨c, mt hc.mpr hab⟩ : M.asIdeal.primeCompl)
    exact ⟨ValuationRing.dvd_left_of_not_dvd_of_isUnit hab hc_unit,
      ValuationRing.dvd_right_of_not_dvd_of_isUnit hab hc_unit⟩

/-- For a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$ whose localization
$D_M$ has total divisibility (`PreValuationRing`), if $c \in D$ satisfies
$c \in M \iff \text{the image of } a \text{ divides the image of } b \text{ in } D_M$, then the
image of $a + c b$ divides the image of $a$ in $D_M$. -/
theorem Localization.AtPrime.dvd_left_of_dvd_iff_mem {M : MaximalSpectrum D}
    [PreValuationRing (Localization.AtPrime M.asIdeal)] {a b c : D}
    (hc : (algebraMap D (Localization.AtPrime M.asIdeal) a ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b) ↔ c ∈ M.asIdeal) :
    algebraMap D (Localization.AtPrime M.asIdeal) (a + c * b) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) a :=
  (Localization.AtPrime.dvd_left_and_right_of_dvd_iff_mem hc).1

/-- For a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$ whose localization
$D_M$ has total divisibility (`PreValuationRing`), if $c \in D$ satisfies
$c \in M \iff \text{the image of } a \text{ divides the image of } b \text{ in } D_M$, then the
image of $a + c b$ divides the image of $b$ in $D_M$. -/
theorem Localization.AtPrime.dvd_right_of_dvd_iff_mem {M : MaximalSpectrum D}
    [PreValuationRing (Localization.AtPrime M.asIdeal)] {a b c : D}
    (hc : (algebraMap D (Localization.AtPrime M.asIdeal) a ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b) ↔ c ∈ M.asIdeal) :
    algebraMap D (Localization.AtPrime M.asIdeal) (a + c * b) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b :=
  (Localization.AtPrime.dvd_left_and_right_of_dvd_iff_mem hc).2

end LocalizationAtPrime

end LocalLinearCombinations

section SemilocalBezout

section CommRing

variable {D : Type*} [CommRing D] [Finite (MaximalSpectrum D)]

/-- In a commutative ring $D$ with finite maximal spectrum whose localization at every maximal
ideal has total divisibility (`PreValuationRing`), for every $a, b \in D$ there exists $c \in D$
such that $(a, b) = (a + c b)$. -/
theorem exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, PreValuationRing (Localization.AtPrime M.asIdeal))
    (a b : D) : ∃ c : D, Ideal.span {a, b} = Ideal.span {a + c * b} := by
  obtain ⟨c, hc⟩ := MaximalSpectrum.exists_mem_iff_of_finite fun M : MaximalSpectrum D ↦
    algebraMap D (Localization.AtPrime M.asIdeal) a ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b
  have hdvd_a : a + c * b ∣ a := by
    rw [MaximalSpectrum.dvd_iff_forall_localization_dvd]
    intro M
    have : PreValuationRing (Localization.AtPrime M.asIdeal) := hval M
    exact Localization.AtPrime.dvd_left_of_dvd_iff_mem (hc M).symm
  have hdvd_b : a + c * b ∣ b := by
    rw [MaximalSpectrum.dvd_iff_forall_localization_dvd]
    intro M
    have : PreValuationRing (Localization.AtPrime M.asIdeal) := hval M
    exact Localization.AtPrime.dvd_right_of_dvd_iff_mem (hc M).symm
  exact ⟨c, span_pair_eq_span_add_mul_of_dvd hdvd_a hdvd_b⟩

/-- Every commutative ring $D$ with finite maximal spectrum whose localization at every maximal
ideal has total divisibility (`PreValuationRing`) is a Bézout ring (`IsBezout`). -/
theorem IsBezout.of_finite_maximalSpectrum_of_preValuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, PreValuationRing (Localization.AtPrime M.asIdeal)) :
    IsBezout D := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨c, hc⟩ := exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime hval a b
  exact ⟨a + c * b, hc⟩

end CommRing

section Domain

variable {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]

/-- In a semilocal integral domain $D$ (with finite `MaximalSpectrum`) whose localization at every
maximal ideal is a valuation domain (`ValuationRing`), for every $a, b \in D$ there exists
$c \in D$ such that $(a, b) = (a + c b)$. -/
theorem exists_span_pair_eq_span_singleton_of_valuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (a b : D) : ∃ c : D, Ideal.span {a, b} = Ideal.span {a + c * b} :=
  exists_span_pair_eq_span_singleton_of_preValuationRing_atPrime
    (fun M ↦ (hval M).toPreValuationRing) a b

namespace IsBezout

/-- Every semilocal integral domain $D$ (with finite `MaximalSpectrum`) whose localization at
every maximal ideal $M \in \mathrm{Max}(D)$ is a valuation domain (`ValuationRing`) is a Bézout
domain (`IsBezout`). -/
theorem of_finite_maximalSpectrum_of_valuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal)) :
    IsBezout D :=
  of_finite_maximalSpectrum_of_preValuationRing_atPrime fun M ↦ (hval M).toPreValuationRing

/-- Every semilocal integral domain $D$ (with finite `MaximalSpectrum`) whose localization at
every maximal ideal `M` (`[M.IsMaximal]`) is a valuation domain (`ValuationRing`) is a Bézout
domain (`IsBezout`). -/
theorem of_finite_maximalSpectrum
    (hval : ∀ (M : Ideal D) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) :
    IsBezout D :=
  of_finite_maximalSpectrum_of_valuationRing_atPrime fun M ↦ hval M.asIdeal

/-- A semilocal integral domain $D$ (with finite `MaximalSpectrum`) is a Bézout domain if and only
if its localization at every maximal ideal $M \in \mathrm{Max}(D)$ is a valuation domain
(`ValuationRing`). -/
theorem iff_forall_valuationRing_atPrime_of_finite_maximalSpectrum :
    IsBezout D ↔ ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal) :=
  ⟨fun h M ↦ @IsBezout.valuationRing_atMaximalSpectrum D _ h _ M,
    of_finite_maximalSpectrum_of_valuationRing_atPrime⟩

end IsBezout

end Domain

end SemilocalBezout

section AtomicSemilocalPrufer

variable {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]

/-- Every atomic semilocal Prüfer domain (an integral domain with finite `MaximalSpectrum` and
valuation localizations at all maximal ideals in which every nonzero nonunit factors into
irreducibles) is a unique factorization domain (`UniqueFactorizationMonoid`). -/
theorem uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_exists_factors
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    UniqueFactorizationMonoid D := by
  have : IsBezout D := IsBezout.of_finite_maximalSpectrum_of_valuationRing_atPrime hval
  exact IsBezout.uniqueFactorizationMonoid_of_exists_factors hatom

/-- Every atomic semilocal Prüfer domain (an integral domain with finite `MaximalSpectrum` and
valuation localizations at all maximal ideals in which every nonzero nonunit factors into
irreducibles) is a principal ideal domain (`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_finite_maximalSpectrum_of_exists_factors
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    IsPrincipalIdealRing D := by
  have : IsBezout D := IsBezout.of_finite_maximalSpectrum_of_valuationRing_atPrime hval
  exact IsBezout.isPrincipalIdealRing_of_exists_factors hatom

/-- Every semilocal Prüfer domain satisfying ACCP (`WfDvdMonoid`) is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_wfDvdMonoid [WfDvdMonoid D]
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal)) :
    UniqueFactorizationMonoid D :=
  uniqueFactorizationMonoid_of_finite_maximalSpectrum_of_exists_factors hval
    fun a ha0 _ ↦ WfDvdMonoid.exists_factors a ha0

/-- Every semilocal Prüfer domain satisfying ACCP (`WfDvdMonoid`) is a principal ideal domain
(`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_finite_maximalSpectrum_of_wfDvdMonoid [WfDvdMonoid D]
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal)) :
    IsPrincipalIdealRing D := by
  have : IsBezout D := IsBezout.of_finite_maximalSpectrum_of_valuationRing_atPrime hval
  exact IsBezout.isPrincipalIdealRing_of_wfDvdMonoid

end AtomicSemilocalPrufer

section SemilocalWitness

/-- In the localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at $(2)$, the image of $2$ is
nonzero. -/
theorem Int.two_ne_zero_localizationAtPrime_two :
    algebraMap ℤ (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) 2 ≠
      0 := by
  have : (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.IsPrime :=
    (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  have hinj := IsLocalization.injective
    (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal)
    (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.primeCompl_le_nonZeroDivisors
  intro h0
  rw [← map_zero (algebraMap ℤ _)] at h0
  have h20 : (2 : ℤ) = 0 := hinj h0
  omega

/-- In the localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at $(2)$, the image of $2$ is not a
unit. -/
theorem Int.not_isUnit_two_localizationAtPrime_two :
    ¬ IsUnit
      (algebraMap ℤ
        (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) 2) := by
  have : (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.IsPrime :=
    (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  have hmem :
      algebraMap ℤ (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) 2 ∈
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (by simp)
  exact fun hu ↦ IsLocalRing.notMem_maximalIdeal.mpr hu hmem

/-- The localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at $(2)$ is not a field. -/
theorem Int.not_isField_localizationAtPrime_two :
    ¬ IsField (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) := by
  intro hf
  obtain ⟨inv2, hinv⟩ := hf.mul_inv_cancel Int.two_ne_zero_localizationAtPrime_two
  exact Int.not_isUnit_two_localizationAtPrime_two (IsUnit.of_mul_eq_one inv2 hinv)

/-- Active non-field semilocal domain witness: for every pair of elements $a, b$ in the
localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at $(2)$, there exists $c \in \mathbb{Z}_{(2)}$
such that $(a, b) = (a + c b)$. -/
theorem Int.exists_span_pair_eq_span_add_mul_localizationAtPrime_two
    (a b : Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) :
    ∃ c : Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal,
      Ideal.span {a, b} = Ideal.span {a + c * b} := by
  have : (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.IsPrime :=
    (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  have : IsBezout (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) :=
    IsBezout.of_isLocalization
      (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.primeCompl _
  exact exists_span_pair_eq_span_singleton_of_valuationRing_atPrime
    IsBezout.valuationRing_atMaximalSpectrum a b

end SemilocalWitness

end PaperLib
