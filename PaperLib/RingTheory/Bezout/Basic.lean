module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Localization, Divisibility Colon Ideals, and Factorization in Bézout Rings

This module develops foundational properties of Bézout rings and divisibility colon ideals:
preservation of the Bézout property under localization and induced valuation domain structure at
prime and maximal ideals of Bézout domains; divisibility colon ideals
$(a: b) = \{u \mid a \mid u b\}$ over commutative semirings; local-to-global ideal membership,
divisibility across the maximal spectrum, and comaximality of opposite divisibility colon ideals
under local pre-valuation or valuation hypotheses; primality of irreducibles, the implication from
well-founded proper nonunit divisibility (`WfDvdMonoid`) to the ascending chain condition on
principal ideals (`{I: Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)`), the implications from
ACCP and `WfDvdMonoid` to principal ideal and Noetherian rings, and unique factorization in atomic
Bézout domains; and concrete non-vacuity and non-principality witnesses over $\mathbb{Z}$ and
$\mathbb{Z}[X]$.

## Main declarations

- `PaperLib.IsBezout.of_isLocalization`, `PaperLib.Localization.instIsBezout`: any localization of
  a Bézout commutative ring is a Bézout ring.
- `PaperLib.IsBezout.valuationRing_of_isLocalization_atPrime`,
  `PaperLib.IsBezout.valuationRing_atPrime`,
  `PaperLib.IsBezout.valuationRing_atMaximalSpectrum`: localizations of a Bézout integral domain
  at prime and maximal ideals are valuation domains (`ValuationRing`).
- `PaperLib.Ideal.divColon`: divisibility colon ideal $(a: b) = ((a): \{b\})$ in a commutative
  semiring, with `PaperLib.Ideal.divColon_def`, `PaperLib.Ideal.mem_divColon_iff`,
  `PaperLib.Ideal.divColon_eq_top_iff`, `PaperLib.Ideal.divColon_self`,
  `PaperLib.Ideal.divColon_one_right`, `PaperLib.Ideal.divColon_zero_right`,
  `PaperLib.Ideal.one_divColon`, `PaperLib.Ideal.divColon_mono_left`, and
  `PaperLib.Ideal.divColon_mono_right`.
- `PaperLib.Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem`,
  `PaperLib.Ideal.mem_iff_forall_maximalSpectrum_exists_notMem_mul_mem`: local-global ideal
  membership across `MaximalSpectrum`.
- `PaperLib.IsLocalization.AtPrime.dvd_of_mul_eq_mul_of_notMem`,
  `PaperLib.Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem`,
  `PaperLib.IsLocalization.AtPrime.exists_notMem_mem_divColon_of_dvd`,
  `PaperLib.Localization.AtPrime.exists_notMem_mem_divColon_of_dvd`,
  `PaperLib.MaximalSpectrum.dvd_iff_forall_localization_dvd`: prime-localization divisibility
  transfer and local-global divisibility across `MaximalSpectrum`.
- `PaperLib.Ideal.divColon_sup_divColon_eq_top_of_preValuationRing_atPrime`,
  `PaperLib.exists_add_eq_one_and_dvd_mul_of_preValuationRing_atPrime`,
  `PaperLib.exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime`: comaximality
  $(b: a) \sqcup (a: b) = \top$ and partition of unity $e_0 + f_0 = 1$ with $b \mid e_0 a$ and
  $a \mid f_0 b$ when maximal localizations are pre-valuation or valuation rings.
- `PaperLib.Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid`,
  `PaperLib.IsBezout.prime_of_irreducible`, `PaperLib.IsBezout.irreducible_iff_prime`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt`,
  `PaperLib.IsBezout.isNoetherianRing_of_setOfPred_isPrincipal_wellFoundedOn_gt`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_wfDvdMonoid`,
  `PaperLib.IsBezout.isNoetherianRing_of_wfDvdMonoid`,
  `PaperLib.IsBezout.uniqueFactorizationMonoid_of_exists_factors`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_exists_factors`: well-founded proper nonunit
  divisibility (`WfDvdMonoid`) implies ACCP
  (`{I: Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)`), primality of irreducibles, ACCP-to-PIR/
  Noetherian and `WfDvdMonoid`-to-PIR/Noetherian implications, and atomic-to-UFD/PID theorems for
  Bézout rings and domains.
- `PaperLib.Ideal.int_divColon_six_four`, `PaperLib.Ideal.three_mem_int_divColon_six_four`,
  `PaperLib.Ideal.one_notMem_int_divColon_six_four`,
  `PaperLib.Polynomial.not_span_two_X_isPrincipal_int`, `PaperLib.Polynomial.not_isBezout_int`:
  concrete witnesses over $\mathbb{Z}$ and $\mathbb{Z}[X]$.

## Source correspondence

- Subsection:
  `PaperLib.IsBezout.of_isLocalization`, `PaperLib.Ideal.divColon`,
  `PaperLib.MaximalSpectrum.dvd_iff_forall_localization_dvd`,
  `PaperLib.IsBezout.prime_of_irreducible`,
  `PaperLib.Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_wfDvdMonoid`,
  `PaperLib.Polynomial.not_isBezout_int`.
- Proposition:
  `PaperLib.IsBezout.of_isLocalization`, `PaperLib.Localization.instIsBezout`,
  `PaperLib.IsBezout.valuationRing_of_isLocalization_atPrime`,
  `PaperLib.IsBezout.valuationRing_atPrime`,
  `PaperLib.IsBezout.valuationRing_atMaximalSpectrum`.
- Definition:
  `PaperLib.Ideal.divColon`, `PaperLib.Ideal.divColon_def`.
- Lemma:
  `PaperLib.Ideal.mem_divColon_iff`, `PaperLib.Ideal.divColon_eq_top_iff`,
  `PaperLib.Ideal.divColon_self`, `PaperLib.Ideal.divColon_one_right`,
  `PaperLib.Ideal.divColon_zero_right`, `PaperLib.Ideal.one_divColon`,
  `PaperLib.Ideal.divColon_mono_left`, `PaperLib.Ideal.divColon_mono_right`.
- Proposition:
  `PaperLib.Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem`,
  `PaperLib.Ideal.mem_iff_forall_maximalSpectrum_exists_notMem_mul_mem`,
  `PaperLib.IsLocalization.AtPrime.dvd_of_mul_eq_mul_of_notMem`,
  `PaperLib.Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem`,
  `PaperLib.IsLocalization.AtPrime.exists_notMem_mem_divColon_of_dvd`,
  `PaperLib.Localization.AtPrime.exists_notMem_mem_divColon_of_dvd`,
  `PaperLib.MaximalSpectrum.dvd_iff_forall_localization_dvd`,
  `PaperLib.Ideal.divColon_sup_divColon_eq_top_of_preValuationRing_atPrime`,
  `PaperLib.exists_add_eq_one_and_dvd_mul_of_preValuationRing_atPrime`,
  `PaperLib.exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime`.
- Theorem:
  `PaperLib.IsBezout.prime_of_irreducible`, `PaperLib.IsBezout.irreducible_iff_prime`,
  `PaperLib.Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt`,
  `PaperLib.IsBezout.isNoetherianRing_of_setOfPred_isPrincipal_wellFoundedOn_gt`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_wfDvdMonoid`,
  `PaperLib.IsBezout.isNoetherianRing_of_wfDvdMonoid`,
  `PaperLib.IsBezout.uniqueFactorizationMonoid_of_exists_factors`,
  `PaperLib.IsBezout.isPrincipalIdealRing_of_exists_factors`.
- Example:
  `PaperLib.Ideal.int_divColon_six_four`, `PaperLib.Ideal.three_mem_int_divColon_six_four`,
  `PaperLib.Ideal.one_notMem_int_divColon_six_four`,
  `PaperLib.Polynomial.not_span_two_X_isPrincipal_int`,
  `PaperLib.Polynomial.not_isBezout_int`.
-/

public section

namespace PaperLib

section BezoutLocalization

section CommRing

variable {R : Type*} [CommRing R] [IsBezout R]

/-- Any localization $S$ of a Bézout commutative ring $R$ at a submonoid $M \subseteq R$ is a
Bézout ring (`IsBezout`). -/
theorem IsBezout.of_isLocalization (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] : IsBezout S := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.surj M y
  let s : M := s₁ * s₂
  let a : R := a₁ * s₂.val
  let b : R := a₂ * s₁.val
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a b
  have hspan : Ideal.span {a, b} = Ideal.span {g} := hg
  obtain ⟨u, hu⟩ := IsLocalization.map_units S s
  have hxs : x * ↑u = algebraMap R S a := by
    rw [hu]
    calc x * algebraMap R S s.val
        = (x * algebraMap R S s₁.val) * algebraMap R S s₂.val := by
          simp only [s, Submonoid.coe_mul, map_mul, mul_assoc]
      _ = algebraMap R S a := by rw [hx, ← map_mul]
  have hys : y * ↑u = algebraMap R S b := by
    rw [hu]
    calc y * algebraMap R S s.val
        = (y * algebraMap R S s₂.val) * algebraMap R S s₁.val := by
          simp only [s, Submonoid.coe_mul, map_mul]
          ring
      _ = algebraMap R S b := by rw [hy, ← map_mul]
  suffices Ideal.span {x, y} = Ideal.span {algebraMap R S g * ↑u⁻¹} by
    rw [this]
    infer_instance
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have ha_mem : a ∈ Ideal.span {g} := hspan ▸ Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span {g} := hspan ▸ Ideal.subset_span (by simp)
    obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp hb_mem
    refine ⟨Ideal.mem_span_singleton.mpr ⟨algebraMap R S c₁, ?_⟩,
      Ideal.mem_span_singleton.mpr ⟨algebraMap R S c₂, ?_⟩⟩
    · calc x = (x * ↑u) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = algebraMap R S (g * c₁) * ↑u⁻¹ := by rw [hxs, hc₁]
        _ = (algebraMap R S g * ↑u⁻¹) * algebraMap R S c₁ := by rw [map_mul]; ring
    · calc y = (y * ↑u) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = algebraMap R S (g * c₂) * ↑u⁻¹ := by rw [hys, hc₂]
        _ = (algebraMap R S g * ↑u⁻¹) * algebraMap R S c₂ := by rw [map_mul]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have hg_mem : g ∈ Ideal.span {a, b} := hspan ▸ Ideal.mem_span_singleton_self g
    obtain ⟨r₁, r₂, hgr⟩ := Ideal.mem_span_pair.mp hg_mem
    have hmap : algebraMap R S g * ↑u⁻¹ = algebraMap R S r₁ * x + algebraMap R S r₂ * y := by
      calc algebraMap R S g * ↑u⁻¹
          = (algebraMap R S r₁ * algebraMap R S a +
              algebraMap R S r₂ * algebraMap R S b) * ↑u⁻¹ := by
            rw [← hgr, map_add, map_mul (algebraMap R S) r₁ a, map_mul (algebraMap R S) r₂ b]
        _ = algebraMap R S r₁ * ((x * ↑u) * ↑u⁻¹) +
              algebraMap R S r₂ * ((y * ↑u) * ↑u⁻¹) := by
            rw [← hxs, ← hys]; ring
        _ = algebraMap R S r₁ * x + algebraMap R S r₂ * y := by
            rw [mul_assoc x, mul_assoc y, Units.mul_inv, mul_one, mul_one]
    rw [hmap]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

namespace Localization

/-- The localization `Localization M` of a Bézout commutative ring $R$ at any submonoid $M$ is a
Bézout ring. -/
scoped instance instIsBezout (M : Submonoid R) : IsBezout (Localization M) :=
  IsBezout.of_isLocalization M (Localization M)

end Localization

end CommRing

section Domain

variable {D : Type*} [CommRing D] [IsBezout D]

/-- Any integral domain localization $S$ of a Bézout commutative ring $D$ at a prime ideal $P$ is a
valuation ring (`ValuationRing`). -/
theorem IsBezout.valuationRing_of_isLocalization_atPrime (P : Ideal D) [P.IsPrime]
    (S : Type*) [CommRing S] [IsDomain S] [Algebra D S] [IsLocalization.AtPrime S P] :
    ValuationRing S := by
  have : IsBezout S := IsBezout.of_isLocalization P.primeCompl S
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S P
  infer_instance

variable [IsDomain D]

/-- The localization `Localization.AtPrime P` of a Bézout domain $D$ at any prime ideal $P$ is a
valuation ring (`ValuationRing`). -/
theorem IsBezout.valuationRing_atPrime (P : Ideal D) [P.IsPrime] :
    ValuationRing (Localization.AtPrime P) :=
  IsBezout.valuationRing_of_isLocalization_atPrime P (Localization.AtPrime P)

/-- The localization `Localization.AtPrime M.asIdeal` of a Bézout domain $D$ at any maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`). -/
theorem IsBezout.valuationRing_atMaximalSpectrum (M : MaximalSpectrum D) :
    ValuationRing (Localization.AtPrime M.asIdeal) :=
  have : M.asIdeal.IsPrime := M.isMaximal.isPrime
  IsBezout.valuationRing_atPrime M.asIdeal

end Domain

end BezoutLocalization

namespace Ideal

section DivColon

variable {D : Type*} [CommSemiring D]

/-- For elements $a, b$ of a commutative semiring $D$, `PaperLib.Ideal.divColon a b` is the
divisibility colon ideal $(a : b) = \{u \in D \mid a \mid u b\}$, defined as
`(Ideal.span {a}).colon {b}`. -/
@[expose]
def divColon (a b : D) : _root_.Ideal D :=
  (_root_.Ideal.span {a}).colon {b}

/-- Definitional unfolding of `PaperLib.Ideal.divColon` as `(Ideal.span {a}).colon {b}`. -/
theorem divColon_def (a b : D) : Ideal.divColon a b = (_root_.Ideal.span {a}).colon {b} :=
  rfl

/-- An element $u \in D$ belongs to `PaperLib.Ideal.divColon a b` if and only if $a \mid u b$. -/
@[simp, grind =]
theorem mem_divColon_iff {a b u : D} : u ∈ Ideal.divColon a b ↔ a ∣ u * b := by
  rw [divColon_def, Submodule.mem_colon_singleton, smul_eq_mul, _root_.Ideal.mem_span_singleton]

/-- The divisibility colon ideal `PaperLib.Ideal.divColon a b` equals $\top$ if and only if
$a \mid b$. -/
@[simp, grind =]
theorem divColon_eq_top_iff {a b : D} : Ideal.divColon a b = ⊤ ↔ a ∣ b := by
  rw [_root_.Ideal.eq_top_iff_one, mem_divColon_iff, one_mul]

/-- For every $a \in D$, the divisibility colon ideal `(a : a)` equals $\top$. -/
@[simp, grind =]
theorem divColon_self (a : D) : Ideal.divColon a a = ⊤ :=
  divColon_eq_top_iff.mpr dvd_rfl

/-- For every $a \in D$, `PaperLib.Ideal.divColon a 1` equals the principal ideal `(a)`. -/
@[simp, grind =]
theorem divColon_one_right (a : D) : Ideal.divColon a 1 = _root_.Ideal.span {a} := by
  ext u
  rw [mem_divColon_iff, mul_one, _root_.Ideal.mem_span_singleton]

/-- For every $a \in D$, `PaperLib.Ideal.divColon a 0` equals $\top$. -/
@[simp, grind =]
theorem divColon_zero_right (a : D) : Ideal.divColon a 0 = ⊤ :=
  divColon_eq_top_iff.mpr (dvd_zero a)

/-- For every $b \in D$, `PaperLib.Ideal.divColon 1 b` equals $\top$. -/
@[simp, grind =]
theorem one_divColon (b : D) : Ideal.divColon 1 b = ⊤ :=
  divColon_eq_top_iff.mpr (one_dvd b)

/-- Antitonicity of `PaperLib.Ideal.divColon` in the first argument with respect to divisibility:
if $a_1 \mid a_2$, then $(a_2 : b) \le (a_1 : b)$. -/
theorem divColon_mono_left {a₁ a₂ b : D} (h : a₁ ∣ a₂) :
    Ideal.divColon a₂ b ≤ Ideal.divColon a₁ b := fun _ hu ↦
  mem_divColon_iff.mpr (dvd_trans h (mem_divColon_iff.mp hu))

/-- Monotonicity of `PaperLib.Ideal.divColon` in the second argument with respect to divisibility:
if $b_1 \mid b_2$, then $(a : b_1) \le (a : b_2)$. -/
theorem divColon_mono_right {a b₁ b₂ : D} (h : b₁ ∣ b₂) :
    Ideal.divColon a b₁ ≤ Ideal.divColon a b₂ := fun u hu ↦
  mem_divColon_iff.mpr (dvd_trans (mem_divColon_iff.mp hu) (mul_dvd_mul_left u h))

end DivColon

end Ideal

section LocalGlobalDvdColon

variable {D : Type*} [CommRing D]

/-- Local-to-global ideal membership across the maximal spectrum: if for every maximal ideal
$M \in \mathrm{Max}(D)$ there exists $s \notin M$ with $s c \in I$, then $c \in I$. -/
theorem Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem (I : _root_.Ideal D) {c : D}
    (h : ∀ M : MaximalSpectrum D, ∃ s ∉ M.asIdeal, s * c ∈ I) : c ∈ I := by
  have htop : I.colon {c} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := (I.colon {c}).exists_le_maximal hne
    obtain ⟨s, hsM, hsc⟩ := h ⟨M, hM⟩
    exact hsM (hle (Submodule.mem_colon_singleton.mpr hsc))
  have h1 : (1 : D) ∈ I.colon {c} := htop ▸ Submodule.mem_top
  simpa [Submodule.mem_colon_singleton] using h1

/-- Local-to-global characterization of ideal membership across `MaximalSpectrum`: $c \in I$ if
and only if for every $M \in \mathrm{Max}(D)$ there exists $s \notin M$ such that $s c \in I$. -/
theorem Ideal.mem_iff_forall_maximalSpectrum_exists_notMem_mul_mem (I : _root_.Ideal D) {c : D} :
    c ∈ I ↔ ∀ M : MaximalSpectrum D, ∃ s ∉ M.asIdeal, s * c ∈ I :=
  ⟨fun hc M ↦
    ⟨1, fun h1 ↦ M.isMaximal.ne_top ((_root_.Ideal.eq_top_iff_one _).mpr h1), by simpa using hc⟩,
    Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem I⟩

/-- If $u \notin P$ for a prime ideal $P$ of $D$ and $u b = a z$ in $D$, then the image of $a$
divides the image of $b$ in any localization $S$ of $D$ at $P$. -/
theorem IsLocalization.AtPrime.dvd_of_mul_eq_mul_of_notMem (S : Type*) [CommRing S] [Algebra D S]
    (P : _root_.Ideal D) [P.IsPrime] [_root_.IsLocalization.AtPrime S P] {u a b z : D}
    (huP : u ∉ P) (heq : u * b = a * z) : algebraMap D S a ∣ algebraMap D S b := by
  obtain ⟨w, hw⟩ := _root_.IsLocalization.map_units S (⟨u, huP⟩ : P.primeCompl)
  refine ⟨↑w⁻¹ * algebraMap D S z, ?_⟩
  have hmap := congrArg (algebraMap D S) heq
  rw [map_mul, map_mul, ← hw] at hmap
  calc algebraMap D S b
      = ↑w⁻¹ * (↑w * algebraMap D S b) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑w⁻¹ * (algebraMap D S a * algebraMap D S z) := by rw [hmap]
    _ = algebraMap D S a * (↑w⁻¹ * algebraMap D S z) := by ring

/-- If $u \notin P$ for a prime ideal $P$ of $D$ and $u b = a z$ in $D$, then the image of $a$
divides the image of $b$ in `Localization.AtPrime P`. -/
theorem Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem (P : _root_.Ideal D) [P.IsPrime]
    {u a b z : D} (huP : u ∉ P) (heq : u * b = a * z) :
    algebraMap D (_root_.Localization.AtPrime P) a ∣
      algebraMap D (_root_.Localization.AtPrime P) b :=
  IsLocalization.AtPrime.dvd_of_mul_eq_mul_of_notMem
    (_root_.Localization.AtPrime P) P huP heq

/-- For a prime ideal $P$ of a commutative ring $D$ and any localization $S$ of $D$ at $P$, if the
image of $x$ divides the image of $y$ in $S$, then there exists $s \notin P$ with
$s \in \mathrm{divColon}(x, y)$ (that is, $x \mid s y$ in $D$). -/
theorem IsLocalization.AtPrime.exists_notMem_mem_divColon_of_dvd (S : Type*) [CommRing S]
    [Algebra D S] (P : _root_.Ideal D) [P.IsPrime] [_root_.IsLocalization.AtPrime S P] {x y : D}
    (h : algebraMap D S x ∣ algebraMap D S y) : ∃ s ∉ P, s ∈ Ideal.divColon x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨⟨d, s⟩, hcs⟩ := _root_.IsLocalization.surj P.primeCompl c
  have heq : algebraMap D S (y * s.val) = algebraMap D S (x * d) := by
    rw [map_mul, map_mul, hc, mul_assoc, hcs]
  obtain ⟨u, hu⟩ := (_root_.IsLocalization.eq_iff_exists P.primeCompl S).mp heq
  refine ⟨u.val * s.val, (P.primeCompl.mul_mem u.property s.property),
    Ideal.mem_divColon_iff.mpr ⟨u.val * d, ?_⟩⟩
  calc u.val * s.val * y = u.val * (y * s.val) := by ring
    _ = u.val * (x * d) := hu
    _ = x * (u.val * d) := by ring

/-- For a prime ideal $P$ of a commutative ring $D$, if the image of $x$ divides the image of $y$
in `Localization.AtPrime P`, then there exists $s \notin P$ with $s \in \mathrm{divColon}(x, y)$. -/
theorem Localization.AtPrime.exists_notMem_mem_divColon_of_dvd (P : _root_.Ideal D) [P.IsPrime]
    {x y : D}
    (h : algebraMap D (_root_.Localization.AtPrime P) x ∣
      algebraMap D (_root_.Localization.AtPrime P) y) :
    ∃ s ∉ P, s ∈ Ideal.divColon x y :=
  IsLocalization.AtPrime.exists_notMem_mem_divColon_of_dvd
    (_root_.Localization.AtPrime P) P h

/-- Local-to-global divisibility across `MaximalSpectrum`: in any commutative ring $D$, $a \mid b$
if and only if the image of $a$ divides the image of $b$ in `Localization.AtPrime M.asIdeal` for
every maximal ideal $M \in \mathrm{Max}(D)$. -/
theorem MaximalSpectrum.dvd_iff_forall_localization_dvd {a b : D} :
    a ∣ b ↔ ∀ M : _root_.MaximalSpectrum D,
      algebraMap D (_root_.Localization.AtPrime M.asIdeal) a ∣
        algebraMap D (_root_.Localization.AtPrime M.asIdeal) b := by
  refine ⟨fun h M ↦ map_dvd (algebraMap D _) h, fun h ↦ ?_⟩
  rw [← Ideal.divColon_eq_top_iff, _root_.Ideal.eq_top_iff_one]
  refine Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem _ fun M ↦ ?_
  have : M.asIdeal.IsPrime := M.isMaximal.isPrime
  obtain ⟨s, hsM, hs⟩ := Localization.AtPrime.exists_notMem_mem_divColon_of_dvd M.asIdeal (h M)
  exact ⟨s, hsM, by simpa using hs⟩

/-- In a commutative ring $D$ whose localization at every maximal ideal is a `PreValuationRing`,
the opposite divisibility colon ideals $(b : a)$ and $(a : b)$ are comaximal for all $a, b \in D$:
$(b : a) \sqcup (a : b) = \top$. -/
theorem Ideal.divColon_sup_divColon_eq_top_of_preValuationRing_atPrime
    (hval : ∀ M : _root_.MaximalSpectrum D,
      PreValuationRing (_root_.Localization.AtPrime M.asIdeal))
    (a b : D) : Ideal.divColon b a ⊔ Ideal.divColon a b = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := (Ideal.divColon b a ⊔ Ideal.divColon a b).exists_le_maximal hne
  have hMprime : M.IsPrime := hM.isPrime
  rcases @ValuationRing.dvd_total (_root_.Localization.AtPrime M) _ (hval ⟨M, hM⟩)
    (algebraMap D (_root_.Localization.AtPrime M) b)
    (algebraMap D (_root_.Localization.AtPrime M) a) with hba | hab
  · obtain ⟨s, hsM, hs⟩ := Localization.AtPrime.exists_notMem_mem_divColon_of_dvd M hba
    exact hsM (hle (Submodule.mem_sup_left hs))
  · obtain ⟨s, hsM, hs⟩ := Localization.AtPrime.exists_notMem_mem_divColon_of_dvd M hab
    exact hsM (hle (Submodule.mem_sup_right hs))

/-- In a commutative ring $D$ whose localization at every maximal ideal is a `PreValuationRing`,
for any $a, b \in D$ there exist $e_0, f_0 \in D$ with $e_0 + f_0 = 1$, $b \mid e_0 a$, and
$a \mid f_0 b$. -/
theorem exists_add_eq_one_and_dvd_mul_of_preValuationRing_atPrime
    (hval : ∀ M : _root_.MaximalSpectrum D,
      PreValuationRing (_root_.Localization.AtPrime M.asIdeal))
    (a b : D) : ∃ e₀ f₀ : D, e₀ + f₀ = 1 ∧ b ∣ e₀ * a ∧ a ∣ f₀ * b := by
  have h1 : (1 : D) ∈ Ideal.divColon b a ⊔ Ideal.divColon a b :=
    Ideal.divColon_sup_divColon_eq_top_of_preValuationRing_atPrime hval a b ▸ Submodule.mem_top
  obtain ⟨e₀, he₀, f₀, hf₀, hef⟩ := Submodule.mem_sup.mp h1
  exact ⟨e₀, f₀, hef, Ideal.mem_divColon_iff.mp he₀, Ideal.mem_divColon_iff.mp hf₀⟩

/-- In an integral domain $D$ whose localization at every maximal ideal is a `ValuationRing`,
for any $a, b \in D$ there exist $e_0, f_0 \in D$ with $e_0 + f_0 = 1$, $b \mid e_0 a$, and
$a \mid f_0 b$. -/
theorem exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime [IsDomain D]
    (hval : ∀ M : _root_.MaximalSpectrum D,
      ValuationRing (_root_.Localization.AtPrime M.asIdeal))
    (a b : D) : ∃ e₀ f₀ : D, e₀ + f₀ = 1 ∧ b ∣ e₀ * a ∧ a ∣ f₀ * b :=
  exists_add_eq_one_and_dvd_mul_of_preValuationRing_atPrime
    (fun M ↦ (hval M).toPreValuationRing) a b

end LocalGlobalDvdColon

section PrincipalACCP

variable {D : Type*} [CommSemiring D] [WfDvdMonoid D]

/-- In any commutative semiring $D$ in which proper nonunit divisibility on nonzero elements is
well-founded (`WfDvdMonoid`), the collection of principal ideals satisfies the ascending chain
condition (`{I : Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)`). -/
theorem Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid :
    {I : _root_.Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·) := by
  let gen : {I : _root_.Ideal D | I.IsPrincipal} → D := fun I ↦ I.property.principal.choose
  have hgen (I : {I : _root_.Ideal D | I.IsPrincipal}) : _root_.Ideal.span {gen I} = I.val :=
    I.property.principal.choose_spec.symm
  refine Subrelation.wf (fun {I J} (h : (J : _root_.Ideal D) < (I : _root_.Ideal D)) ↦ ?_)
    (InvImage.wf gen wellFounded_dvdNotUnit)
  have hne : gen I ≠ 0 := by
    rintro h0
    have hIbot : (I : _root_.Ideal D) = ⊥ := by simp [← hgen I, h0]
    exact not_lt_bot (hIbot ▸ h)
  have hmem : gen J ∈ _root_.Ideal.span {gen I} := by
    rw [hgen I]
    exact h.le (hgen J ▸ _root_.Ideal.mem_span_singleton_self (gen J))
  obtain ⟨c, hc⟩ := _root_.Ideal.mem_span_singleton.mp hmem
  refine ⟨hne, c, fun hcu ↦ h.not_ge ?_, hc⟩
  obtain ⟨u, rfl⟩ := hcu
  rw [← hgen I, _root_.Ideal.span_singleton_le_iff_mem, ← hgen J,
    _root_.Ideal.mem_span_singleton]
  exact ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩

end PrincipalACCP

namespace IsBezout

section PrimeAndACCP

variable {D : Type*} [CommRing D] [IsBezout D]

/-- In a Bézout commutative ring $D$, every irreducible element is prime. -/
theorem prime_of_irreducible {p : D} (hp : Irreducible p) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab ↦ ?_⟩
  obtain ⟨g, hg⟩ := _root_.IsBezout.span_pair_isPrincipal p a
  have hgg : _root_.Ideal.span {p, a} = _root_.Ideal.span {g} := hg
  have hp_mem : p ∈ _root_.Ideal.span {g} := hgg ▸ _root_.Ideal.subset_span (by simp)
  have ha_mem : a ∈ _root_.Ideal.span {g} := hgg ▸ _root_.Ideal.subset_span (by simp)
  obtain ⟨c, hpc⟩ := _root_.Ideal.mem_span_singleton.mp hp_mem
  obtain ⟨d, had⟩ := _root_.Ideal.mem_span_singleton.mp ha_mem
  rcases hp.isUnit_or_isUnit hpc with hug | huc
  · right
    have h1 : (1 : D) ∈ _root_.Ideal.span {p, a} := by
      rw [hgg, _root_.Ideal.span_singleton_eq_top.mpr hug]
      exact Submodule.mem_top
    obtain ⟨x, y, hxy⟩ := _root_.Ideal.mem_span_pair.mp h1
    obtain ⟨k, habk⟩ := hab
    refine ⟨x * b + y * k, ?_⟩
    calc b = (x * p + y * a) * b := by rw [hxy, one_mul]
      _ = p * (x * b) + y * (a * b) := by ring
      _ = p * (x * b + y * k) := by rw [habk]; ring
  · left
    obtain ⟨u, rfl⟩ := huc
    refine ⟨↑u⁻¹ * d, ?_⟩
    calc a = g * d := had
      _ = g * (↑u * ↑u⁻¹) * d := by rw [Units.mul_inv, mul_one]
      _ = (g * ↑u) * (↑u⁻¹ * d) := by ring
      _ = p * (↑u⁻¹ * d) := by rw [← hpc]

/-- In a cancellative Bézout commutative ring $D$ (in particular, any Bézout domain), an element
is irreducible if and only if it is prime. -/
theorem irreducible_iff_prime [IsCancelMulZero D] {p : D} : Irreducible p ↔ Prime p :=
  ⟨prime_of_irreducible, Prime.irreducible⟩

/-- Every Bézout commutative ring $D$ satisfying the ascending chain condition on principal ideals
(`{I : Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)`) is a principal ideal ring
(`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt
    (haccp : {I : _root_.Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)) :
    IsPrincipalIdealRing D where
  principal I := by
    let T : Set {J : _root_.Ideal D | J.IsPrincipal} := {J | (J : _root_.Ideal D) ≤ I}
    have hbot : (⟨⊥, inferInstance⟩ : {J : _root_.Ideal D | J.IsPrincipal}) ∈ T :=
      (bot_le : (⊥ : _root_.Ideal D) ≤ I)
    obtain ⟨⟨J₀, hJ₀⟩, hJ₀I, hmax⟩ := haccp.has_min T ⟨_, hbot⟩
    obtain ⟨a₀, rfl⟩ := hJ₀
    refine ⟨a₀, le_antisymm ?_ hJ₀I⟩
    intro b hbI
    have ha₀I : a₀ ∈ I := hJ₀I (_root_.Ideal.mem_span_singleton_self a₀)
    have hprin : (_root_.Ideal.span {a₀, b}).IsPrincipal :=
      _root_.IsBezout.span_pair_isPrincipal a₀ b
    have hleI : _root_.Ideal.span {a₀, b} ≤ I :=
      _root_.Ideal.span_le.mpr (by simp [Set.insert_subset_iff, ha₀I, hbI])
    have hleJ : _root_.Ideal.span {a₀} ≤ _root_.Ideal.span {a₀, b} :=
      _root_.Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
    have heq : _root_.Ideal.span {a₀, b} = _root_.Ideal.span {a₀} :=
      (hleJ.eq_of_not_lt (hmax ⟨_root_.Ideal.span {a₀, b}, hprin⟩ hleI)).symm
    exact (heq ▸ _root_.Ideal.subset_span (by simp) : b ∈ _root_.Ideal.span {a₀})

/-- Every Bézout commutative ring $D$ satisfying the ascending chain condition on principal ideals
(`{I : Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)`) is a Noetherian ring
(`IsNoetherianRing`). -/
theorem isNoetherianRing_of_setOfPred_isPrincipal_wellFoundedOn_gt
    (haccp : {I : _root_.Ideal D | I.IsPrincipal}.WellFoundedOn (· > ·)) :
    IsNoetherianRing D := by
  have : IsPrincipalIdealRing D :=
    isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt haccp
  infer_instance

/-- Every Bézout commutative ring $D$ in which proper nonunit divisibility on nonzero elements is
well-founded (`WfDvdMonoid`) is a principal ideal ring (`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_wfDvdMonoid [WfDvdMonoid D] : IsPrincipalIdealRing D :=
  isPrincipalIdealRing_of_setOfPred_isPrincipal_wellFoundedOn_gt
    Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid

/-- Every Bézout commutative ring $D$ in which proper nonunit divisibility on nonzero elements is
well-founded (`WfDvdMonoid`) is a Noetherian ring (`IsNoetherianRing`). -/
theorem isNoetherianRing_of_wfDvdMonoid [WfDvdMonoid D] : IsNoetherianRing D :=
  isNoetherianRing_of_setOfPred_isPrincipal_wellFoundedOn_gt
    Ideal.setOfPred_isPrincipal_wellFoundedOn_gt_of_wfDvdMonoid

end PrimeAndACCP

section AtomicDomain

variable {D : Type*} [CommRing D] [IsDomain D] [IsBezout D]

/-- Every atomic Bézout domain is a unique factorization domain (`UniqueFactorizationMonoid`). -/
theorem uniqueFactorizationMonoid_of_exists_factors
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    UniqueFactorizationMonoid D := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun x hx ↦ ?_
  by_cases hux : IsUnit x
  · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.mpr hux).symm⟩
  · obtain ⟨L, hL_irr, hL_prod⟩ := hatom x hx hux
    exact ⟨L, fun p hp ↦ prime_of_irreducible (hL_irr p hp), hL_prod⟩

/-- Every atomic Bézout domain is a principal ideal domain (`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_exists_factors
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    IsPrincipalIdealRing D := by
  have : UniqueFactorizationMonoid D := uniqueFactorizationMonoid_of_exists_factors hatom
  exact isPrincipalIdealRing_of_wfDvdMonoid

end AtomicDomain

end IsBezout

section Witnesses

/-- In $\mathbb{Z}$, the divisibility colon ideal $(6 : 4) = \{u \in \mathbb{Z} \mid 6 \mid 4 u\}$
equals the principal ideal $(3)$. -/
theorem Ideal.int_divColon_six_four :
    Ideal.divColon (6 : ℤ) 4 = _root_.Ideal.span {(3 : ℤ)} := by
  ext u
  rw [Ideal.mem_divColon_iff, _root_.Ideal.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨2 * k - u, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨2 * m, by omega⟩⟩

/-- Positive membership witness: $3 \in (6 : 4)$ in $\mathbb{Z}$. -/
theorem Ideal.three_mem_int_divColon_six_four :
    (3 : ℤ) ∈ Ideal.divColon (6 : ℤ) 4 :=
  Ideal.mem_divColon_iff.mpr ⟨2, by norm_num⟩

/-- Negative membership witness: $1 \notin (6 : 4)$ in $\mathbb{Z}$. -/
theorem Ideal.one_notMem_int_divColon_six_four :
    (1 : ℤ) ∉ Ideal.divColon (6 : ℤ) 4 := by
  rw [Ideal.mem_divColon_iff]
  rintro ⟨k, hk⟩
  omega

/-- Over $\mathbb{Z}[X]$, the $2$-generated ideal $(2, X)$ is not principal. -/
theorem Polynomial.not_span_two_X_isPrincipal_int :
    ¬ (_root_.Ideal.span {(2 : Polynomial ℤ), Polynomial.X} :
      _root_.Ideal (Polynomial ℤ)).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hgg :
      _root_.Ideal.span {(2 : Polynomial ℤ), Polynomial.X} = _root_.Ideal.span {g} := hg
  have h2_mem : (2 : Polynomial ℤ) ∈ _root_.Ideal.span {g} :=
    hgg ▸ _root_.Ideal.subset_span (by simp)
  have hX_mem : (Polynomial.X : Polynomial ℤ) ∈ _root_.Ideal.span {g} :=
    hgg ▸ _root_.Ideal.subset_span (by simp)
  have hg2 : g ∣ (2 : Polynomial ℤ) := _root_.Ideal.mem_span_singleton.mp h2_mem
  have hgX : g ∣ (Polynomial.X : Polynomial ℤ) := _root_.Ideal.mem_span_singleton.mp hX_mem
  have h2_ne : (2 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  have hdeg : g.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hg2 h2_ne
    have hdeg2 : (2 : Polynomial ℤ).natDegree = 0 := by simp
    omega
  have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨q, hXq⟩ := hgX
  have hcoeff1 : g.coeff 0 * q.coeff 1 = 1 := by
    have hXq' : (Polynomial.X : Polynomial ℤ) = Polynomial.C (g.coeff 0) * q := by
      rw [← hgC]
      exact hXq
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hXq'
    simpa [Polynomial.coeff_C_mul] using hc.symm
  have hug0 : IsUnit (g.coeff 0) := IsUnit.of_mul_eq_one (q.coeff 1) hcoeff1
  have hug : IsUnit g := hgC ▸ hug0.map Polynomial.C
  have h1_mem : (1 : Polynomial ℤ) ∈ _root_.Ideal.span {(2 : Polynomial ℤ), Polynomial.X} := by
    rw [hgg, _root_.Ideal.span_singleton_eq_top.mpr hug]
    exact Submodule.mem_top
  obtain ⟨a, b, hab⟩ := _root_.Ideal.mem_span_pair.mp h1_mem
  have heval := congrArg (Polynomial.eval 0) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_one] at heval
  omega

/-- Negative Bézout witness: the polynomial ring $\mathbb{Z}[X]$ is not a Bézout ring. -/
theorem Polynomial.not_isBezout_int : ¬ IsBezout (Polynomial ℤ) := fun h ↦
  Polynomial.not_span_two_X_isPrincipal_int
    ((IsBezout.iff_span_pair_isPrincipal.mp h) 2 Polynomial.X)

end Witnesses

end PaperLib
