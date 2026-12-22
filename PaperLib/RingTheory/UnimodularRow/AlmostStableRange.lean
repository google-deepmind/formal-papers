module

public import PaperLib.RingTheory.UnimodularRow.BassStableRange
public import Mathlib.RingTheory.Bezout

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Almost Stable Range One, Stable Range $1.5$, and Quotient Generating Solutions

Over a commutative ring $R$, Bass stable range $1.5$ — equivalently McGovern's **almost stable
range $1$** (`Ring.HasStableRangeOneHalf R`) — requires that whenever $a, b, c \in R$ with
$c \ne 0$ generate the unit ideal, there exists $r \in R$ such that $a + b r$ and $c$ generate the
unit ideal. Equivalently, every proper nontrivial cyclic quotient $R / c R$ ($c \ne 0$), and every
quotient $R / I$ by a nonzero ideal $I \ne 0$, has Bass stable range one.

This module develops four connected topics inside `namespace Ring`:

1. **Stable range $1.5$ and quotient permanence**:
   the class `Ring.HasStableRangeOneHalf R` and its characterizations by Bass stable range one of
   nonzero principal quotients `R ⧸ Ideal.span {c}` and nonzero-ideal quotients `R ⧸ I`; the
   sandwich `HasStableRangeOne R → HasStableRangeOneHalf R → HasStableRange 2 R`; preservation
   under surjective ring homomorphisms and ring equivalences; and the theorem that every principal
   ideal domain (`ℤ`, `K[X]`) satisfies `HasStableRangeOneHalf`.
2. **Separating Bézout domain `ℤ + Xℚ[X]`**:
   the subring `Ring.intAddXRatPoly ⊆ ℚ[X]` of rational polynomials with integer constant term, its
   constant-term homomorphism `Ring.intAddXRatPolyConstZero`, a direct proof that `intAddXRatPoly`
   is a Bézout integral domain (hence has Bass stable range at most $2$), and a proof via
   $(2, 5, X)$ that it fails stable range $1.5$, strictly separating Bézout domains of stable
   range $2$ from Bézout domains of stable range $1.5$.
3. **Generating solutions in rings and cyclic quotients of stable-range-$1.5$ Bézout domains**:
   the predicate `Ring.IsGeneratingSolution a b s` ($a s = b$ and $s \mid x$ for every solution
   $x$ of $a x = b$); lifting products modulo $m$; the characterization of associates modulo
   $m \ne 0$ by equality of ideals $(a, m) = (b, m)$; unit-factorization modulo $m$; closure of
   mutual divisibility under associates; annihilator generation; and existence and uniqueness up to
   associates of generating solutions in quotients `D ⧸ Ideal.span {m}` of Bézout domains of
   stable range $1.5$.

## Main declarations

- `Ring.HasStableRangeOneHalf`, `Ring.hasStableRangeOneHalf_iff`,
  `Ring.HasStableRangeOneHalf.of_hasStableRangeOne`, `Ring.HasStableRangeOneHalf.of_subsingleton`,
  `Ring.HasStableRangeOneHalf.hasStableRangeOne_quotient_span`,
  `Ring.HasStableRangeOneHalf.hasStableRangeOne_quotient_of_ne_bot`,
  `Ring.hasStableRangeOneHalf_iff_forall_quotient_span`,
  `Ring.hasStableRangeOneHalf_iff_forall_quotient_ne_bot`,
  `Ring.HasStableRangeOneHalf.hasStableRange_two`, `Ring.HasStableRangeOneHalf.of_surjective`,
  `Ring.HasStableRangeOneHalf.of_ringEquiv`, `Ring.hasStableRangeOneHalf_congr`,
  `Ring.HasStableRangeOneHalf.of_isPrincipalIdealRing_isDomain`, `Ring.hasStableRangeOneHalf_int`,
  `Ring.hasStableRangeOneHalf_and_not_one_int`, `Ring.hasStableRangeOneHalf_polynomial_field`.
- `Ring.intAddXRatPoly`, `Ring.mem_intAddXRatPoly_iff`, `Ring.intAddXRatPolyConstZero`,
  `Ring.intAddXRatPolyConstZero_apply`, `Ring.X_mem_intAddXRatPoly`, `Ring.isBezout_intAddXRatPoly`,
  `Ring.not_hasStableRangeOneHalf_intAddXRatPoly`,
  `Ring.intAddXRatPoly_bezout_sr2_not_sr15`.
- `Ring.IsGeneratingSolution`, `Ring.isGeneratingSolution_iff`,
  `Ring.IsGeneratingSolution.eq`, `Ring.IsGeneratingSolution.dvd`,
  `Ring.exists_mul_eq_and_mk_eq_ideal_span`, `Ring.associated_quotient_iff_ideal_span_eq`,
  `Ring.exists_ideal_span_eq_and_isUnit_quotient_mul`,
  `Ring.associated_of_dvd_of_dvd_quotient_span`, `Ring.annihilator_quotient_span_eq_of_span_eq`,
  `Ring.exists_annihilator_quotient_span_eq`,
  `Ring.exists_isGeneratingSolution_quotient_span`,
  `Ring.associated_of_isGeneratingSolution_quotient_span`.

## References

* V. A. Bovdi, V. P. Shchedryk, *Generating solutions of a linear equation and structure of
  elements of the Zelisko group*, arXiv:2104.11439 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Ring

/-! ### Stable range 1.5 (almost stable range 1) -/

section AlmostStableRangeDef

/-- A commutative ring $R$ has **stable range $1.5$** (equivalently **almost stable range $1$**)
if for all $a, b \in R$ and every nonzero $c \in R$ satisfying $(a, b, c) = R$, there exists
$r \in R$ such that $(a + b r, c) = R$. -/
class HasStableRangeOneHalf (R : Type u) [CommRing R] : Prop where
  /-- Any unimodular triple $(a, b, c)$ with $c \ne 0$ can be shortened to $(a + b r, c) = R$. -/
  exists_ideal_span_pair_eq_top :
    ∀ ⦃a b c : R⦄, c ≠ 0 → Ideal.span {a, b, c} = ⊤ → ∃ r : R, Ideal.span {a + b * r, c} = ⊤

/-- Characterization of `Ring.HasStableRangeOneHalf`: a commutative ring $R$ has stable range $1.5$
if and only if every triple $(a, b, c)$ generating $R$ with $c \ne 0$ admits $r \in R$ with
$(a + b r, c) = R$. -/
@[simp, grind =]
theorem hasStableRangeOneHalf_iff {R : Type u} [CommRing R] :
    HasStableRangeOneHalf R ↔
      ∀ ⦃a b c : R⦄, c ≠ 0 → Ideal.span {a, b, c} = ⊤ → ∃ r : R, Ideal.span {a + b * r, c} = ⊤ :=
  ⟨fun h ↦ h.exists_ideal_span_pair_eq_top, fun h ↦ ⟨h⟩⟩

/-- Every trivial (`Subsingleton`) commutative ring has stable range $1.5$. -/
instance HasStableRangeOneHalf.of_subsingleton {R : Type u} [CommRing R] [Subsingleton R] :
    HasStableRangeOneHalf R where
  exists_ideal_span_pair_eq_top _ _ _ hc _ := absurd (Subsingleton.elim _ _) hc

end AlmostStableRangeDef

section AlmostStableRangeQuotients

/-- Helper translating `Ideal.span {a, b, c} = ⊤` into an explicit Bézout linear combination. -/
private lemma ideal_span_triple_eq_top_iff {R : Type u} [CommRing R] {a b c : R} :
    Ideal.span {a, b, c} = ⊤ ↔ ∃ x y z : R, x * a + y * b + z * c = 1 := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
  constructor
  · rintro ⟨x, t, ht, hx⟩
    obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp ht
    refine ⟨x, y, z, ?_⟩
    calc x * a + y * b + z * c = x • a + t := by rw [← hyz, smul_eq_mul, add_assoc]
      _ = 1 := hx.symm
  · rintro ⟨x, y, z, h⟩
    refine ⟨x, y * b + z * c, Ideal.mem_span_pair.mpr ⟨y, z, rfl⟩, ?_⟩
    linear_combination -h

/-- Helper translating `Ideal.span {a, c} = ⊤` into `IsCoprime a c`. -/
private lemma ideal_span_pair_eq_top_iff_isCoprime {R : Type u} [CommRing R] {a c : R} :
    Ideal.span {a, c} = ⊤ ↔ IsCoprime a c := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair, IsCoprime]

/-- Every commutative ring with Bass stable range one has stable range $1.5$. -/
instance HasStableRangeOneHalf.of_hasStableRangeOne {R : Type u} [CommRing R]
    [HasStableRangeOne R] : HasStableRangeOneHalf R where
  exists_ideal_span_pair_eq_top a b c _ habc := by
    let q := Ideal.Quotient.mk (Ideal.span {c})
    have hqsr : HasStableRangeOne (R ⧸ Ideal.span {c}) :=
      hasStableRange_one_iff.mp
        (HasStableRange.of_surjective (d := 1) q Ideal.Quotient.mk_surjective)
    obtain ⟨x, y, z, hxyz⟩ := ideal_span_triple_eq_top_iff.mp habc
    have hq1 : q x * q a + q (y * b) = 1 := by
      have hmap : q (x * a + y * b + z * c) = 1 := hxyz.symm ▸ map_one q
      have hzc : q (z * c) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_left _ z (Ideal.subset_span (Set.mem_singleton c))
      simpa only [map_add, map_mul, hzc, add_zero] using hmap
    obtain ⟨r', hr'⟩ := hqsr.exists_isUnit_add_mul hq1
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    obtain ⟨u', hu'⟩ := hr'.exists_left_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
    have hsub : u * (a + b * (r * y)) - 1 ∈ Ideal.span {c} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,
        show u * (a + b * (r * y)) - 1 = u * (a + r * (y * b)) - 1 by ring,
        map_sub, map_one, map_mul, map_add, map_mul]
      exact sub_eq_zero.mpr hu'
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hsub
    refine ⟨r * y, ideal_span_pair_eq_top_iff_isCoprime.mpr ⟨u, -v, ?_⟩⟩
    linear_combination hv

/-- If a commutative ring $R$ has stable range $1.5$, then for every nonzero $c \in R$, the
quotient ring $R / c R$ has Bass stable range one. -/
theorem HasStableRangeOneHalf.hasStableRangeOne_quotient_span {R : Type u} [CommRing R]
    [HasStableRangeOneHalf R] {c : R} (hc : c ≠ 0) :
    HasStableRangeOne (R ⧸ Ideal.span {c}) := by
  rw [hasStableRangeOne_iff]
  intro a' b' x' hab'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
  have hmem : 1 - (x * a + b) ∈ Ideal.span {c} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_add, map_mul, hab', sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
  have hspan : Ideal.span {a, b, c} = ⊤ :=
    ideal_span_triple_eq_top_iff.mpr ⟨x, 1, z, by linear_combination -hz⟩
  obtain ⟨r, hr⟩ := HasStableRangeOneHalf.exists_ideal_span_pair_eq_top hc hspan
  obtain ⟨u, v, huv⟩ := ideal_span_pair_eq_top_iff_isCoprime.mp hr
  let q := Ideal.Quotient.mk (Ideal.span {c})
  refine ⟨q r, isUnit_iff_exists_inv'.mpr ⟨q u, ?_⟩⟩
  have hvc : q (v * c) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_singleton c))
  calc q u * (q a + q r * q b)
      = q (u * (a + b * r) + v * c) := by simp only [map_add, map_mul, hvc, add_zero]; ring
    _ = 1 := by rw [huv, map_one]

/-- Quotient characterization of stable range $1.5$: a commutative ring $R$ has stable range $1.5$
if and only if every cyclic quotient $R / c R$ with $c \ne 0$ has Bass stable range one. -/
theorem hasStableRangeOneHalf_iff_forall_quotient_span {R : Type u} [CommRing R] :
    HasStableRangeOneHalf R ↔ ∀ c : R, c ≠ 0 → HasStableRangeOne (R ⧸ Ideal.span {c}) := by
  refine ⟨fun h c hc ↦ HasStableRangeOneHalf.hasStableRangeOne_quotient_span hc, fun h ↦ ⟨?_⟩⟩
  intro a b c hc habc
  obtain ⟨x, y, z, hxyz⟩ := ideal_span_triple_eq_top_iff.mp habc
  let q := Ideal.Quotient.mk (Ideal.span {c})
  have hq : HasStableRangeOne (R ⧸ Ideal.span {c}) := h c hc
  have hq1 : q x * q a + q (y * b) = 1 := by
    have hzc : q (z * c) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ z (Ideal.subset_span (Set.mem_singleton c))
    have hmap : q (x * a + y * b + z * c) = 1 := hxyz.symm ▸ map_one q
    simpa only [map_add, map_mul, hzc, add_zero] using hmap
  obtain ⟨r', hr'⟩ := hq.exists_isUnit_add_mul hq1
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
  obtain ⟨u', hu'⟩ := hr'.exists_left_inv
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
  have hmem : u * (a + b * (r * y)) - 1 ∈ Ideal.span {c} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      show u * (a + b * (r * y)) - 1 = u * (a + r * (y * b)) - 1 by ring,
      map_sub, map_one, map_mul, map_add, map_mul]
    exact sub_eq_zero.mpr hu'
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨r * y, ideal_span_pair_eq_top_iff_isCoprime.mpr ⟨u, -v, by linear_combination hv⟩⟩

/-- Every quotient `R ⧸ I` of a commutative ring of stable range $1.5$ by a nonzero ideal $I \ne 0$
has Bass stable range one. -/
theorem HasStableRangeOneHalf.hasStableRangeOne_quotient_of_ne_bot {R : Type u} [CommRing R]
    [HasStableRangeOneHalf R] {I : Ideal R} (hI : I ≠ ⊥) :
    HasStableRangeOne (R ⧸ I) := by
  obtain ⟨c, hcI, hc0⟩ := (Submodule.ne_bot_iff I).mp hI
  have hle : Ideal.span {c} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcI)
  have : HasStableRangeOne (R ⧸ Ideal.span {c}) :=
    HasStableRangeOneHalf.hasStableRangeOne_quotient_span hc0
  have : HasStableRange 1 (R ⧸ Ideal.span {c}) :=
    HasStableRange.of_hasStableRangeOne (R := R ⧸ Ideal.span {c})
  exact hasStableRange_one_iff.mp
    (HasStableRange.of_surjective (d := 1) (Ideal.quotientMap I (RingHom.id R) fun x hx ↦
      by simpa using hle hx) (Ideal.quotientMap_surjective Function.surjective_id))

/-- Ideal-quotient characterization (McGovern): a commutative ring $R$ has stable range $1.5$ if and
only if $R / I$ has Bass stable range one for every nonzero ideal $I \ne 0$. -/
theorem hasStableRangeOneHalf_iff_forall_quotient_ne_bot {R : Type u} [CommRing R] :
    HasStableRangeOneHalf R ↔ ∀ I : Ideal R, I ≠ ⊥ → HasStableRangeOne (R ⧸ I) := by
  refine ⟨fun h I hI ↦ HasStableRangeOneHalf.hasStableRangeOne_quotient_of_ne_bot hI, fun h ↦ ?_⟩
  rw [hasStableRangeOneHalf_iff_forall_quotient_span]
  intro c hc
  refine h (Ideal.span {c}) fun hbot ↦ hc ?_
  have hc0 : c ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span (Set.mem_singleton c)
  simpa using hc0

/-- Every commutative ring of stable range $1.5$ has Bass stable range at most $2$. -/
theorem HasStableRangeOneHalf.hasStableRange_two {R : Type u} [CommRing R]
    [HasStableRangeOneHalf R] : HasStableRange 2 R := by
  rw [hasStableRange_iff_normalized]
  intro a x b hab
  have hab' : x 0 * a 0 + x 1 * a 1 + b = 1 := by
    simpa only [dotProduct, Fin.sum_univ_two] using hab
  by_cases ha1 : a 1 = 0
  · refine ⟨![0, 1], ![x 0, 1], ?_⟩
    have hab0 : x 0 * a 0 + b = 1 := by
      simpa only [ha1, mul_zero, add_zero] using hab'
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ha1, zero_mul, add_zero, zero_add, one_mul]
    exact hab0
  · have hspan : Ideal.span {a 0, b, a 1} = ⊤ :=
      ideal_span_triple_eq_top_iff.mpr ⟨x 0, 1, x 1, by linear_combination hab'⟩
    obtain ⟨r, hr⟩ := HasStableRangeOneHalf.exists_ideal_span_pair_eq_top ha1 hspan
    obtain ⟨u₀, u₁, hu⟩ := ideal_span_pair_eq_top_iff_isCoprime.mp hr
    refine ⟨![r, 0], ![u₀, u₁], ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    linear_combination hu

/-- Surjective ring homomorphisms preserve stable range $1.5$. -/
theorem HasStableRangeOneHalf.of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [HasStableRangeOneHalf R] (f : R →+* S) (hf : Function.Surjective f) :
    HasStableRangeOneHalf S := by
  rw [hasStableRangeOneHalf_iff_forall_quotient_span]
  intro c' hc'
  obtain ⟨c, rfl⟩ := hf c'
  have hc : c ≠ 0 := fun h ↦ hc' (by rw [h, map_zero])
  have : HasStableRangeOne (R ⧸ Ideal.span {c}) :=
    HasStableRangeOneHalf.hasStableRangeOne_quotient_span hc
  have : HasStableRange 1 (R ⧸ Ideal.span {c}) := HasStableRange.of_hasStableRangeOne
  have hle : Ideal.span {c} ≤ Ideal.comap f (Ideal.span {f c}) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton (f c)))
  exact hasStableRange_one_iff.mp
    (HasStableRange.of_surjective (d := 1) (Ideal.quotientMap (Ideal.span {f c}) f hle)
      (Ideal.quotientMap_surjective hf))

/-- Ring isomorphisms transfer stable range $1.5$. -/
theorem HasStableRangeOneHalf.of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [HasStableRangeOneHalf R] (e : R ≃+* S) : HasStableRangeOneHalf S :=
  HasStableRangeOneHalf.of_surjective e.toRingHom e.surjective

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail stable range $1.5$. -/
theorem hasStableRangeOneHalf_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : HasStableRangeOneHalf R ↔ HasStableRangeOneHalf S :=
  ⟨fun _ ↦ HasStableRangeOneHalf.of_ringEquiv e, fun _ ↦ HasStableRangeOneHalf.of_ringEquiv e.symm⟩

/-- Every principal ideal domain has stable range $1.5$: for a nonzero element $c$, choosing $r$ to
be the product of a set of irreducible representatives of the prime factors of $c$ that do not
divide $a$ guarantees that no prime factor of $c$ divides $a + b r$. -/
instance HasStableRangeOneHalf.of_isPrincipalIdealRing_isDomain {D : Type u} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] : HasStableRangeOneHalf D where
  exists_ideal_span_pair_eq_top a b c hc habc := by
    classical
    obtain ⟨F, hF_irr, hFc⟩ := UniqueFactorizationMonoid.exists_prime_factors c hc
    let P2 : Finset D := F.toFinset.filter fun q ↦ ¬ q ∣ a
    let r : D := ∏ q ∈ P2, q
    refine ⟨r, ?_⟩
    obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal (a + b * r) c
    have hspan : Ideal.span {a + b * r, c} = Ideal.span {g} := hg
    by_contra hne
    have hg_nunit : ¬ IsUnit g := fun hgu ↦ hne (by
      rw [hspan, Ideal.span_singleton_eq_top.mpr hgu])
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hc_mem : c ∈ Ideal.span {(0 : D)} := hspan ▸ Ideal.subset_span (by simp)
      exact hc (by simpa using Ideal.mem_span_singleton.mp hc_mem)
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nunit hg0
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hpa : p ∣ a + b * r :=
      dvd_trans hp_dvd (Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (by simp)))
    have hpc : p ∣ c :=
      dvd_trans hp_dvd (Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (by simp)))
    obtain ⟨q, hqF, hqp_assoc⟩ :=
      exists_associated_mem_of_dvd_prod hp_prime hF_irr (hFc.dvd_iff_dvd_right.mpr hpc)
    have hpq : p ∣ q := hqp_assoc.dvd
    by_cases hpa_div : p ∣ a
    · have hp_ndvd_r : ¬ p ∣ r := by
        intro hpr
        obtain ⟨q', hq'P2, hpq'⟩ := hp_prime.exists_mem_finset_dvd hpr
        have hq'F : q' ∈ F := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq'P2).1
        have hq'n : ¬ q' ∣ a := (Finset.mem_filter.mp hq'P2).2
        have hassoc' : Associated p q' := hp_prime.associated_of_dvd (hF_irr q' hq'F) hpq'
        exact hq'n (hassoc'.dvd_iff_dvd_left.mp hpa_div)
      have hpbr : p ∣ b * r := (dvd_add_right hpa_div).mp hpa
      have hpb : p ∣ b := (hp_prime.dvd_or_dvd hpbr).resolve_right hp_ndvd_r
      obtain ⟨x, y, z, hxyz⟩ := ideal_span_triple_eq_top_iff.mp habc
      have hp1 : p ∣ 1 := hxyz ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hpa_div x)
        (dvd_mul_of_dvd_right hpb y)) (dvd_mul_of_dvd_right hpc z)
      exact hp_prime.not_isUnit (isUnit_of_dvd_one hp1)
    · have hqa_ndvd : ¬ q ∣ a := fun hqa ↦ hpa_div (hqp_assoc.dvd_iff_dvd_left.mpr hqa)
      have hqP2 : q ∈ P2 := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hqF, hqa_ndvd⟩
      have hqr : q ∣ r := Finset.dvd_prod_of_mem _ hqP2
      have hpr : p ∣ r := dvd_trans hpq hqr
      have hpa_contra : p ∣ a := (dvd_add_left (dvd_mul_of_dvd_right hpr b)).mp hpa
      exact hpa_div hpa_contra

/-- The ring of integers $\mathbb{Z}$ has stable range $1.5$. -/
theorem hasStableRangeOneHalf_int : HasStableRangeOneHalf ℤ :=
  inferInstance

/-- Concrete `[Nontrivial]` separation witness: $\mathbb{Z}$ satisfies stable range $1.5$ while
failing Bass stable range one. -/
theorem hasStableRangeOneHalf_and_not_one_int :
    HasStableRangeOneHalf ℤ ∧ ¬ HasStableRangeOne ℤ :=
  ⟨hasStableRangeOneHalf_int, not_hasStableRangeOne_int⟩

/-- For every field $K$, the univariate polynomial ring $K[X]$ has stable range $1.5$. -/
theorem hasStableRangeOneHalf_polynomial_field {K : Type u} [Field K] :
    HasStableRangeOneHalf (Polynomial K) :=
  inferInstance

end AlmostStableRangeQuotients

/-! ### The Bézout domain $\mathbb{Z} + X\mathbb{Q}[X]$ failing stable range $1.5$ -/

section IntAddXRatPoly

open Polynomial

/-- The subring $\mathbb{Z} + X \mathbb{Q}[X] \subseteq \mathbb{Q}[X]$ of rational polynomials
whose constant term lies in $\mathbb{Z}$. -/
def intAddXRatPoly : Subring (Polynomial ℚ) where
  carrier := {p : Polynomial ℚ | ∃ z : ℤ, p.coeff 0 = (z : ℚ)}
  mul_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [Polynomial.mul_coeff_zero, ha, hb, Int.cast_mul]
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [Polynomial.coeff_add, ha, hb, Int.cast_add]
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro p ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rw [Polynomial.coeff_neg, ha, Int.cast_neg]

/-- A polynomial in $\mathbb{Q}[X]$ belongs to `Ring.intAddXRatPoly` if and only if its constant
term is an integer. -/
@[simp, grind =]
theorem mem_intAddXRatPoly_iff {p : Polynomial ℚ} :
    p ∈ intAddXRatPoly ↔ ∃ z : ℤ, p.coeff 0 = (z : ℚ) :=
  Iff.rfl

/-- The canonical surjective ring homomorphism $\mathbb{Z} + X \mathbb{Q}[X] \to \mathbb{Z}$
reading off the integer constant term. -/
noncomputable def intAddXRatPolyConstZero : intAddXRatPoly →+* ℤ where
  toFun p := Classical.choose p.property
  map_one' := by
    apply Int.cast_injective (α := ℚ)
    rw [← (Classical.choose_spec (1 : intAddXRatPoly).property)]
    simp
  map_mul' p q := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, ← Classical.choose_spec p.property, ← Classical.choose_spec q.property,
      ← Classical.choose_spec (p * q).property, Subring.coe_mul, Polynomial.mul_coeff_zero]
  map_zero' := by
    apply Int.cast_injective (α := ℚ)
    rw [← Classical.choose_spec (0 : intAddXRatPoly).property]
    simp
  map_add' p q := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, ← Classical.choose_spec p.property, ← Classical.choose_spec q.property,
      ← Classical.choose_spec (p + q).property, Subring.coe_add, Polynomial.coeff_add]

/-- The rational cast of `Ring.intAddXRatPolyConstZero p` equals `p.1.coeff 0`. -/
@[simp, grind =]
theorem intAddXRatPolyConstZero_apply (p : intAddXRatPoly) :
    (intAddXRatPolyConstZero p : ℚ) = p.val.coeff 0 :=
  (Classical.choose_spec p.property).symm

/-- Every rational multiple of $X^k$ ($k \ge 1$) lies in `Ring.intAddXRatPoly`. -/
theorem C_mul_X_pow_mem_intAddXRatPoly (q : ℚ) {k : ℕ} (hk : 0 < k) :
    Polynomial.C q * Polynomial.X ^ k ∈ intAddXRatPoly := by
  refine mem_intAddXRatPoly_iff.mpr ⟨0, ?_⟩
  simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, hk.ne]

/-- The indeterminate $X$ belongs to `Ring.intAddXRatPoly`. -/
theorem X_mem_intAddXRatPoly : (Polynomial.X : Polynomial ℚ) ∈ intAddXRatPoly :=
  ⟨0, by simp⟩

/-- Helper for `isBezout_intAddXRatPoly`: normalizing a rational GCD by integer gcds at a common
denominator yields an explicit Bézout generator inside `Ring.intAddXRatPoly`. -/
private lemma exists_gcd_intAddXRatPoly {f g : intAddXRatPoly} (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    ∃ h : intAddXRatPoly, Ideal.span {f, g} = Ideal.span {h} := by
  classical
  have hfval : f.val ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  have hgval : g.val ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  let k : ℕ := min f.val.natTrailingDegree g.val.natTrailingDegree
  have hkf : Polynomial.X ^ k ∣ f.val :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd (min_le_left _ _))
  have hkg : Polynomial.X ^ k ∣ g.val :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd (min_le_right _ _))
  obtain ⟨f₁, hf₁⟩ := hkf
  obtain ⟨g₁, hg₁⟩ := hkg
  have hk_ne : f₁.coeff 0 ≠ 0 ∨ g₁.coeff 0 ≠ 0 := by
    have hcoeff : ∀ (p q : Polynomial ℚ), p = Polynomial.X ^ k * q → p ≠ 0 →
        p.natTrailingDegree = k → q.coeff 0 ≠ 0 := by
      intro p q hp hp0 hdeg
      have hpc : p.coeff k = q.coeff 0 := by
        rw [hp]
        simpa only [zero_add] using Polynomial.coeff_X_pow_mul q k 0
      rw [← hpc, ← hdeg]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
    rcases le_total f.val.natTrailingDegree g.val.natTrailingDegree with hfg | hgf
    · exact Or.inl (hcoeff f.val f₁ hf₁ hfval (min_eq_left hfg).symm)
    · exact Or.inr (hcoeff g.val g₁ hg₁ hgval (min_eq_right hgf).symm)
  let q1 : ℚ := f₁.coeff 0
  let q2 : ℚ := g₁.coeff 0
  let D : ℚ := (q1.den * q2.den : ℕ)
  have hD_pos : (0 : ℚ) < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let n1 : ℤ := q1.num * (q2.den : ℤ)
  let n2 : ℤ := q2.num * (q1.den : ℤ)
  have hq1_eq : q1 = (n1 : ℚ) / D := by
    rw [← Rat.num_div_den q1]
    simp only [n1, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have h1 : (q1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q1.den_nz
    have h2 : (q2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q2.den_nz
    field_simp [h1, h2]
  have hq2_eq : q2 = (n2 : ℚ) / D := by
    rw [← Rat.num_div_den q2]
    simp only [n2, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have h1 : (q1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q1.den_nz
    have h2 : (q2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q2.den_nz
    field_simp [h1, h2]
  have hn_ne : n1 ≠ 0 ∨ n2 ≠ 0 := by
    rcases hk_ne with h1 | h2
    · left; intro hn; apply h1; simp [q1, hq1_eq, hn]
    · right; intro hn; apply h2; simp [q2, hq2_eq, hn]
  let d : ℤ := Int.gcd n1 n2
  have hd_ne : d ≠ 0 := by
    have : Int.gcd n1 n2 ≠ 0 := by
      rcases hn_ne with h1 | h2
      · exact fun h ↦ h1 (Int.gcd_eq_zero_iff.mp h).1
      · exact fun h ↦ h2 (Int.gcd_eq_zero_iff.mp h).2
    exact Int.ofNat_ne_zero.mpr this
  let c0 : ℚ := (d : ℚ) / D
  have hc0_ne : c0 ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hd_ne) hD_ne
  let g0 : Polynomial ℚ := EuclideanDomain.gcd f₁ g₁
  have hg0_dvd_f1 : g0 ∣ f₁ := EuclideanDomain.gcd_dvd_left f₁ g₁
  have hg0_dvd_g1 : g0 ∣ g₁ := EuclideanDomain.gcd_dvd_right f₁ g₁
  have hg0_c0_ne : g0.coeff 0 ≠ 0 := by
    intro hc0
    rcases hg0_dvd_f1 with ⟨u, hu⟩
    rcases hg0_dvd_g1 with ⟨v, hv⟩
    have hf1c : f₁.coeff 0 = 0 := by rw [hu, Polynomial.mul_coeff_zero, hc0, zero_mul]
    have hg1c : g₁.coeff 0 = 0 := by rw [hv, Polynomial.mul_coeff_zero, hc0, zero_mul]
    rcases hk_ne with h1 | h2 <;> contradiction
  let scale : ℚ := c0 / g0.coeff 0
  have hscale_ne : scale ≠ 0 := div_ne_zero hc0_ne hg0_c0_ne
  let H₁ : Polynomial ℚ := Polynomial.C scale * g0
  have hH1_c0 : H₁.coeff 0 = c0 := by
    simp only [H₁, Polynomial.coeff_C_mul, scale]
    exact div_mul_cancel₀ c0 hg0_c0_ne
  have hH1_dvd_f1 : H₁ ∣ f₁ := (Polynomial.C_mul_dvd hscale_ne).mpr hg0_dvd_f1
  have hH1_dvd_g1 : H₁ ∣ g₁ := (Polynomial.C_mul_dvd hscale_ne).mpr hg0_dvd_g1
  have ⟨u, hu⟩ := hH1_dvd_f1
  have ⟨v, hv⟩ := hH1_dvd_g1
  have hu_mem : u ∈ intAddXRatPoly := by
    obtain ⟨m1, hm1⟩ := Int.gcd_dvd_left n1 n2
    refine ⟨m1, ?_⟩
    have hq1u : q1 = c0 * u.coeff 0 := by
      simp only [q1, hu, Polynomial.mul_coeff_zero, hH1_c0]
    have hmul : (d : ℚ) / D * (m1 : ℚ) = (d : ℚ) / D * u.coeff 0 := by
      calc (d : ℚ) / D * (m1 : ℚ) = ((d * m1 : ℤ) : ℚ) / D := by rw [Int.cast_mul]; ring
        _ = (n1 : ℚ) / D := by rw [← hm1]
        _ = q1 := hq1_eq.symm
        _ = (d : ℚ) / D * u.coeff 0 := hq1u
    exact (mul_left_cancel₀ hc0_ne hmul).symm
  have hv_mem : v ∈ intAddXRatPoly := by
    obtain ⟨m2, hm2⟩ := Int.gcd_dvd_right n1 n2
    refine ⟨m2, ?_⟩
    have hq2v : q2 = c0 * v.coeff 0 := by
      simp only [q2, hv, Polynomial.mul_coeff_zero, hH1_c0]
    have hmul : (d : ℚ) / D * (m2 : ℚ) = (d : ℚ) / D * v.coeff 0 := by
      calc (d : ℚ) / D * (m2 : ℚ) = ((d * m2 : ℤ) : ℚ) / D := by rw [Int.cast_mul]; ring
        _ = (n2 : ℚ) / D := by rw [← hm2]
        _ = q2 := hq2_eq.symm
        _ = (d : ℚ) / D * v.coeff 0 := hq2v
    exact (mul_left_cancel₀ hc0_ne hmul).symm
  let H : Polynomial ℚ := Polynomial.X ^ k * H₁
  have hH_mem : H ∈ intAddXRatPoly := by
    by_cases hk0 : k = 0
    · refine ⟨d, ?_⟩
      have hD1 : D = 1 := by
        obtain ⟨zf, hzf⟩ := f.property
        obtain ⟨zg, hzg⟩ := g.property
        have hfc : f.val = f₁ := by simpa [hk0] using hf₁
        have hgc : g.val = g₁ := by simpa [hk0] using hg₁
        have hq1z : q1 = (zf : ℚ) := by simp [q1, ← hfc, hzf]
        have hq2z : q2 = (zg : ℚ) := by simp [q2, ← hgc, hzg]
        simp [D, hq1z, hq2z, Rat.den_intCast]
      simp [H, hk0, hH1_c0, c0, hD1]
    · refine ⟨0, ?_⟩
      simp [H, Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, Ne.symm hk0]
  let h : intAddXRatPoly := ⟨H, hH_mem⟩
  refine ⟨h, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.mem_span_singleton.mpr ⟨⟨u, hu_mem⟩, Subtype.ext ?_⟩,
      Ideal.mem_span_singleton.mpr ⟨⟨v, hv_mem⟩, Subtype.ext ?_⟩⟩
    · simp only [Subring.coe_mul, h, H, hf₁, hu, mul_assoc]
    · simp only [Subring.coe_mul, h, H, hg₁, hv, mul_assoc]
  · rw [Ideal.span_singleton_le_iff_mem]
    let x0 : ℤ := Int.gcdA n1 n2
    let y0 : ℤ := Int.gcdB n1 n2
    have hbez0 : (d : ℤ) = n1 * x0 + n2 * y0 := Int.gcd_eq_gcd_ab n1 n2
    let Δ₁ : Polynomial ℚ := Polynomial.C (x0 : ℚ) * f₁ + Polynomial.C (y0 : ℚ) * g₁ - H₁
    have hH1_dvd_delta : H₁ ∣ Δ₁ :=
      dvd_sub (dvd_add (dvd_mul_of_dvd_right hH1_dvd_f1 _) (dvd_mul_of_dvd_right hH1_dvd_g1 _))
        dvd_rfl
    obtain ⟨t, ht⟩ := hH1_dvd_delta
    have ht0 : t.coeff 0 = 0 := by
      have hdc : Δ₁.coeff 0 = 0 := by
        simp only [Δ₁, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          ← show q1 = f₁.coeff 0 from rfl, ← show q2 = g₁.coeff 0 from rfl, hq1_eq, hq2_eq,
          hH1_c0, c0]
        have hbezQ : (d : ℚ) = (n1 : ℚ) * (x0 : ℚ) + (n2 : ℚ) * (y0 : ℚ) := by
          exact_mod_cast hbez0
        rw [hbezQ]
        ring
      have hprod : c0 * t.coeff 0 = 0 := by
        rw [← hH1_c0, ← Polynomial.mul_coeff_zero, ← ht, hdc]
      exact (mul_eq_zero.mp hprod).resolve_left hc0_ne
    let p₀ : Polynomial ℚ := Polynomial.C scale * EuclideanDomain.gcdA f₁ g₁
    let q₀ : Polynomial ℚ := Polynomial.C scale * EuclideanDomain.gcdB f₁ g₁
    have hH1_comb : H₁ = p₀ * f₁ + q₀ * g₁ := by
      rw [show H₁ = Polynomial.C scale * EuclideanDomain.gcd f₁ g₁ from rfl,
        EuclideanDomain.gcd_eq_gcd_ab f₁ g₁]
      simp only [p₀, q₀]
      ring
    let A : Polynomial ℚ := Polynomial.C (x0 : ℚ) - t * p₀
    let B : Polynomial ℚ := Polynomial.C (y0 : ℚ) - t * q₀
    have hA_mem : A ∈ intAddXRatPoly := ⟨x0, by simp [A, ht0]⟩
    have hB_mem : B ∈ intAddXRatPoly := ⟨y0, by simp [B, ht0]⟩
    have hH_comb : H = A * f.val + B * g.val := by
      have hH1_eq : H₁ = A * f₁ + B * g₁ := by
        calc H₁ = Polynomial.C (x0 : ℚ) * f₁ + Polynomial.C (y0 : ℚ) * g₁ - Δ₁ := by
              simp [Δ₁]
          _ = Polynomial.C (x0 : ℚ) * f₁ + Polynomial.C (y0 : ℚ) * g₁ -
                t * (p₀ * f₁ + q₀ * g₁) := by
              rw [ht, mul_comm H₁ t, hH1_comb]
          _ = A * f₁ + B * g₁ := by simp only [A, B]; ring
      calc H = Polynomial.X ^ k * (A * f₁ + B * g₁) := by rw [← hH1_eq]
        _ = A * (Polynomial.X ^ k * f₁) + B * (Polynomial.X ^ k * g₁) := by ring
        _ = A * f.val + B * g.val := by rw [← hf₁, ← hg₁]
    have hsub : h = ⟨A, hA_mem⟩ * f + ⟨B, hB_mem⟩ * g := Subtype.ext hH_comb
    rw [hsub]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The integral domain `Ring.intAddXRatPoly` ($\mathbb{Z} + X \mathbb{Q}[X]$) is a Bézout
domain (`IsBezout`). -/
instance isBezout_intAddXRatPoly : IsBezout intAddXRatPoly := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro f g
  by_cases hf : f = 0
  · subst hf
    rw [Ideal.span_insert_zero]
    infer_instance
  by_cases hg : g = 0
  · subst hg
    have : Ideal.span ({f, (0 : intAddXRatPoly)} : Set intAddXRatPoly) = Ideal.span {f} := by
      rw [Set.pair_comm, Ideal.span_insert_zero]
    rw [this]
    infer_instance
  obtain ⟨h, hh⟩ := exists_gcd_intAddXRatPoly hf hg
  rw [hh]
  infer_instance

/-- The Bézout domain $\mathbb{Z} + X \mathbb{Q}[X]$ does not have stable range $1.5$, as
witnessed by the unimodular triple $(2, 5, X)$ modulo $X$. -/
theorem not_hasStableRangeOneHalf_intAddXRatPoly :
    ¬ HasStableRangeOneHalf intAddXRatPoly := by
  intro hsr
  let a : intAddXRatPoly := 2
  let b : intAddXRatPoly := 5
  let c : intAddXRatPoly := ⟨Polynomial.X, X_mem_intAddXRatPoly⟩
  have hc : c ≠ 0 := fun h ↦ Polynomial.X_ne_zero (congrArg Subtype.val h)
  have htop : Ideal.span {a, b, c} = ⊤ := by
    refine ideal_span_triple_eq_top_iff.mpr ⟨-2, 1, 0, ?_⟩
    simp only [a, b, c, zero_mul, add_zero]
    ring
  obtain ⟨r, hr⟩ := HasStableRangeOneHalf.exists_ideal_span_pair_eq_top hc htop
  obtain ⟨u, v, huv⟩ := ideal_span_pair_eq_top_iff_isCoprime.mp hr
  have hcz : intAddXRatPolyConstZero c = 0 := by
    apply Int.cast_injective (α := ℚ)
    simp [c]
  have heval := congrArg intAddXRatPolyConstZero huv
  rw [map_add, map_mul, map_mul, map_add, map_mul, map_one, hcz, mul_zero, add_zero] at heval
  have ha0 : intAddXRatPolyConstZero a = 2 := by
    simpa [a] using map_ofNat intAddXRatPolyConstZero 2
  have hb0 : intAddXRatPolyConstZero b = 5 := by
    simpa [b] using map_ofNat intAddXRatPolyConstZero 5
  rw [ha0, hb0] at heval
  have hunit : (2 + 5 * intAddXRatPolyConstZero r) = 1 ∨
      (2 + 5 * intAddXRatPolyConstZero r) = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_exists_inv'.mpr ⟨intAddXRatPolyConstZero u, heval⟩)
  omega

/-- Concrete separating witness: `Ring.intAddXRatPoly` ($\mathbb{Z} + X \mathbb{Q}[X]$) is a
Bézout integral domain (hence has Bass stable range at most $2$) that fails stable range $1.5$. -/
theorem intAddXRatPoly_bezout_sr2_not_sr15 :
    IsBezout intAddXRatPoly ∧ IsDomain intAddXRatPoly ∧
      HasStableRange 2 intAddXRatPoly ∧ ¬ HasStableRangeOneHalf intAddXRatPoly :=
  ⟨inferInstance, inferInstance, inferInstance, not_hasStableRangeOneHalf_intAddXRatPoly⟩

end IntAddXRatPoly

/-! ### Generating solutions of linear equations in cyclic quotients -/

section GeneratingSolution

/-- In any semiring $R$, an element $s \in R$ is a **generating solution** of the linear equation
$a x = b$ if $a s = b$ and $s \mid x$ for every solution $x \in R$ of $a x = b$. -/
def IsGeneratingSolution {R : Type u} [Semiring R] (a b s : R) : Prop :=
  a * s = b ∧ ∀ x : R, a * x = b → s ∣ x

/-- Unfolding characterization of `Ring.IsGeneratingSolution`. -/
@[simp, grind =]
theorem isGeneratingSolution_iff {R : Type u} [Semiring R] {a b s : R} :
    IsGeneratingSolution a b s ↔ a * s = b ∧ ∀ x : R, a * x = b → s ∣ x :=
  Iff.rfl

/-- A generating solution of $a x = b$ solves the equation. -/
theorem IsGeneratingSolution.eq {R : Type u} [Semiring R] {a b s : R}
    (hs : IsGeneratingSolution a b s) : a * s = b :=
  hs.1

/-- A generating solution of $a x = b$ divides every solution of $a x = b$. -/
theorem IsGeneratingSolution.dvd {R : Type u} [Semiring R] {a b s x : R}
    (hs : IsGeneratingSolution a b s) (hx : a * x = b) : s ∣ x :=
  hs.2 x hx

/-- Lifting a multiplicative relation modulo $m$ back to preimages in $D$. -/
theorem exists_mul_eq_and_mk_eq_ideal_span {D : Type u} [CommRing D] (m α β σ : D)
    (h : Ideal.Quotient.mk (Ideal.span {m}) α =
      Ideal.Quotient.mk (Ideal.span {m}) β * Ideal.Quotient.mk (Ideal.span {m}) σ) :
    ∃ a b c : D, a = b * c ∧
      Ideal.Quotient.mk (Ideal.span {m}) a = Ideal.Quotient.mk (Ideal.span {m}) α ∧
      Ideal.Quotient.mk (Ideal.span {m}) b = Ideal.Quotient.mk (Ideal.span {m}) β ∧
      Ideal.Quotient.mk (Ideal.span {m}) c = Ideal.Quotient.mk (Ideal.span {m}) σ :=
  ⟨β * σ, β, σ, rfl, by rw [map_mul, ← h], rfl, rfl⟩

/-- Helper: in a Bézout domain $D$ of stable range $1.5$ with $m \ne 0$, every element $\bar{a}$ of
$D / m D$ is associated to the image $\bar{g}$ of a Bézout generator $g$ of $(a, m)$. -/
theorem exists_ideal_span_eq_and_isUnit_quotient_mul {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] [HasStableRangeOneHalf D] {m : D} (hm : m ≠ 0) (a : D) :
    ∃ g e : D, Ideal.span {a, m} = Ideal.span {g} ∧
      IsUnit (Ideal.Quotient.mk (Ideal.span {m}) e) ∧
      Ideal.Quotient.mk (Ideal.span {m}) a =
        Ideal.Quotient.mk (Ideal.span {m}) g * Ideal.Quotient.mk (Ideal.span {m}) e := by
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a m
  have hspan : Ideal.span {a, m} = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : D)} := hspan ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  have ha_mem : a ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
  have hm_mem : m ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
  obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp ha_mem
  obtain ⟨m₁, hm₁⟩ := Ideal.mem_span_singleton.mp hm_mem
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hspan ▸ Ideal.mem_span_singleton_self g)
  have hcop : u * a₁ + v * m₁ = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (u * a₁ + v * m₁) = u * (g * a₁) + v * (g * m₁) := by ring
      _ = u * a + v * m := by rw [← ha₁, ← hm₁]
      _ = g * 1 := by rw [huv, mul_one]
  have htriple : Ideal.span {u, m₁, m} = ⊤ :=
    ideal_span_triple_eq_top_iff.mpr ⟨a₁, v, 0, by linear_combination hcop⟩
  obtain ⟨r, hr⟩ := HasStableRangeOneHalf.exists_ideal_span_pair_eq_top hm htriple
  let w : D := u + m₁ * r
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hqw_unit : IsUnit (q w) := by
    obtain ⟨s, t, hst⟩ := ideal_span_pair_eq_top_iff_isCoprime.mp hr
    refine isUnit_iff_exists_inv'.mpr ⟨q s, ?_⟩
    have htm : q (t * m) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ t (Ideal.subset_span (Set.mem_singleton m))
    calc q s * q w = q (s * w + t * m) := by simp only [map_add, map_mul, htm, add_zero]
      _ = 1 := by rw [hst, map_one]
  obtain ⟨e', he'⟩ := hqw_unit.exists_left_inv
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e'
  have haw : a * w + m * (v - a₁ * r) = g := by
    calc a * w + m * (v - a₁ * r)
        = g * (a₁ * (u + m₁ * r) + m₁ * (v - a₁ * r)) := by rw [ha₁, hm₁]; ring
      _ = g * (u * a₁ + v * m₁) := by ring
      _ = g := by rw [hcop, mul_one]
  have hqa : q a * q w = q g := by
    have hmv : q (m * (v - a₁ * r)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton m))
    calc q a * q w = q (a * w + m * (v - a₁ * r)) := by
          simp only [map_add, map_mul, hmv, add_zero]
      _ = q g := by rw [haw]
  refine ⟨g, e, hspan, isUnit_iff_exists_inv.mpr ⟨q w, he'⟩, ?_⟩
  calc q a = q a * (q w * q e) := by rw [mul_comm (q w) (q e), he', mul_one]
    _ = (q a * q w) * q e := by ring
    _ = q g * q e := by rw [hqa]

/-- In the quotient $D / m D$ ($m \ne 0$) of a Bézout domain $D$ of stable range $1.5$, elements
$\bar{a}$ and $\bar{b}$ are associates if and only if $(a, m) = (b, m)$ in $D$. -/
theorem associated_quotient_iff_ideal_span_eq {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    [HasStableRangeOneHalf D] {m : D} (hm : m ≠ 0) (a b : D) :
    Associated (Ideal.Quotient.mk (Ideal.span {m}) a) (Ideal.Quotient.mk (Ideal.span {m}) b) ↔
      Ideal.span {a, m} = Ideal.span {b, m} := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  change Associated (q a) (q b) ↔ Ideal.span {a, m} = Ideal.span {b, m}
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (u : D ⧸ Ideal.span {m})
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (D ⧸ Ideal.span {m})ˣ) :
      D ⧸ Ideal.span {m})
    have hba : q b = q a * q e := by simpa only [← he] using hu.symm
    have hae_sub : b - a * e ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hba, sub_self]
    have hef_sub : e * f - 1 ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, he, hf, Units.mul_inv,
        sub_self]
    obtain ⟨t₁, ht₁⟩ := Ideal.mem_span_singleton.mp hae_sub
    obtain ⟨t₂, ht₂⟩ := Ideal.mem_span_singleton.mp hef_sub
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (by simp)⟩
      have ha_eq : a = f * b - m * (f * t₁ + a * t₂) := by linear_combination -f * ht₁ - a * ht₂
      rw [ha_eq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ f (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (by simp)⟩
      have hb_eq : b = e * a + m * t₁ := by linear_combination ht₁
      rw [hb_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ e (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · intro hspan
    obtain ⟨ga, ea, ha_span, hea_unit, hqa⟩ := exists_ideal_span_eq_and_isUnit_quotient_mul hm a
    obtain ⟨gb, eb, hb_span, heb_unit, hqb⟩ := exists_ideal_span_eq_and_isUnit_quotient_mul hm b
    have hgab : Ideal.span {ga} = Ideal.span {gb} := ha_span.symm.trans (hspan.trans hb_span)
    have hassoc_g : Associated ga gb := Ideal.span_singleton_eq_span_singleton.mp hgab
    obtain ⟨ug, hug⟩ := hassoc_g
    have hqg : Associated (q ga) (q gb) :=
      ⟨Units.map q.toMonoidHom ug, by
        change q ga * q ↑ug = q gb
        rw [← map_mul, hug]⟩
    have hqa_g : Associated (q ga) (q a) :=
      ⟨hea_unit.unit, by simpa only [IsUnit.unit_spec] using hqa.symm⟩
    have hqb_g : Associated (q gb) (q b) :=
      ⟨heb_unit.unit, by simpa only [IsUnit.unit_spec] using hqb.symm⟩
    exact hqa_g.symm.trans (hqg.trans hqb_g)

/-- Mutually divisible elements in $D / m D$ ($m \ne 0$) over a Bézout domain $D$ of stable
range $1.5$ are associates. -/
theorem associated_of_dvd_of_dvd_quotient_span {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    [HasStableRangeOneHalf D] {m : D} (hm : m ≠ 0) {x y : D ⧸ Ideal.span {m}}
    (hxy : x ∣ y) (hyx : y ∣ x) : Associated x y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [associated_quotient_iff_ideal_span_eq hm]
  rcases hxy with ⟨c', hc'⟩
  rcases hyx with ⟨d', hd'⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
  have hb_mem : b ∈ Ideal.span {a, m} := by
    have hsub : b - a * c ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have hbt : b = c * a + m * t := by linear_combination ht
    rw [hbt]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ c (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have ha_mem : a ∈ Ideal.span {b, m} := by
    have hsub : a - b * d ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hd', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have hat : a = d * b + m * t := by linear_combination ht
    rw [hat]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ d (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha_mem, Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hb_mem, Ideal.subset_span (by simp)⟩

/-- In the quotient $D / m D$ ($m \ne 0$) of an integral domain $D$, if $(b, m) = (g)$ and
$m = g \alpha$, then the annihilator of $\bar{b}$ in $D / m D$ is generated by $\bar{\alpha}$. -/
theorem annihilator_quotient_span_eq_of_span_eq {D : Type u} [CommRing D] [IsDomain D]
    {m : D} (hm : m ≠ 0) {b g α : D}
    (hspan : Ideal.span {b, m} = Ideal.span {g}) (hα : m = g * α) :
    (⊥ : Ideal (D ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) b} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : D)} := hspan ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  have hb_mem : b ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
  obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hb_mem
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hspan ▸ Ideal.mem_span_singleton_self g)
  have hcop : u * b₁ + v * α = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (u * b₁ + v * α) = u * (g * b₁) + v * (g * α) := by ring
      _ = u * b + v * m := by rw [← hb₁, ← hα]
      _ = g * 1 := by rw [huv, mul_one]
  refine le_antisymm ?_ ?_
  · intro s' hs'
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
    rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, mul_comm,
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hs'
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hs'
    have hmul : b₁ * s = α * p := by
      apply mul_left_cancel₀ hg0
      calc g * (b₁ * s) = b * s := by rw [← mul_assoc, ← hb₁]
        _ = m * p := hp
        _ = g * (α * p) := by rw [← mul_assoc, ← hα]
    have hs_eq : s = α * (u * p + v * s) := by
      calc s = (u * b₁ + v * α) * s := by rw [hcop, one_mul]
        _ = u * (b₁ * s) + v * α * s := by ring
        _ = u * (α * p) + v * α * s := by rw [hmul]
        _ = α * (u * p + v * s) := by ring
    rw [hs_eq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, Ideal.mem_bot,
      smul_eq_mul, mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hba : b * α = m * b₁ := by
      calc b * α = g * b₁ * α := by rw [hb₁]
        _ = (g * α) * b₁ := by ring
        _ = m * b₁ := by rw [← hα]
    rw [hba]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton m))

/-- In $D / m D$ ($m \ne 0$) over a Bézout domain $D$, the annihilator of $\bar{b}$ is principal,
generated by $\bar{\alpha}_b$ where $g \alpha_b = m$ and $(g) = (b, m)$. -/
theorem exists_annihilator_quotient_span_eq {D : Type u} [CommRing D] [IsDomain D] [IsBezout D]
    {m : D} (hm : m ≠ 0) (b : D) :
    ∃ g α : D, Ideal.span {b, m} = Ideal.span {g} ∧ m = g * α ∧
      (⊥ : Ideal (D ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) b} =
        Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} := by
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal b m
  have hspan : Ideal.span {b, m} = Ideal.span {g} := hg
  have hm_mem : m ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton.mp hm_mem
  exact ⟨g, α, hspan, hα, annihilator_quotient_span_eq_of_span_eq hm hspan hα⟩

/-- Every solvable linear equation $b x = a$ in the quotient $D / m D$ ($m \ne 0$) of a Bézout
domain $D$ of stable range $1.5$ admits a generating solution. -/
theorem exists_isGeneratingSolution_quotient_span {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] [HasStableRangeOneHalf D] {m : D} (hm : m ≠ 0)
    (b a : D ⧸ Ideal.span {m}) (hsol : ∃ x, b * x = a) :
    ∃ s, IsGeneratingSolution b a s := by
  obtain ⟨c', hc'⟩ := hsol
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective c'
  subst ha₀ hb₀ hc₀
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hsub : q (b₀ * c₀) = q a₀ := by simpa only [map_mul] using hc'
  have ha₁ : b₀ * c₀ - a₀ ∈ Ideal.span {m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hsub, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha₁
  let a₁ : D := b₀ * c₀
  have hqa₁ : q a₁ = q a₀ := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact ha₁
  obtain ⟨μa, ea, hspan_a, hea_unit, hq_a⟩ := exists_ideal_span_eq_and_isUnit_quotient_mul hm a₁
  obtain ⟨μb, eb, hspan_b, heb_unit, hq_b⟩ := exists_ideal_span_eq_and_isUnit_quotient_mul hm b₀
  have hμb_ne : μb ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : D)} := hspan_b ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  have hμa_mem : μa ∈ Ideal.span {μb} := by
    have ha1_mem : a₁ ∈ Ideal.span {b₀} := Ideal.mem_span_singleton.mpr ⟨c₀, rfl⟩
    have hm_mem : m ∈ Ideal.span {μb} := hspan_b ▸ Ideal.subset_span (by simp)
    have hb0_mem : b₀ ∈ Ideal.span {μb} := hspan_b ▸ Ideal.subset_span (by simp)
    have hle : Ideal.span {a₁, m} ≤ Ideal.span {μb} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mul_mem_right _ _ hb0_mem, hm_mem⟩
    exact hle (hspan_a ▸ Ideal.mem_span_singleton_self μa)
  obtain ⟨σ, hσ⟩ := Ideal.mem_span_singleton.mp hμa_mem
  have hm_mem_a : m ∈ Ideal.span {μa} := hspan_a ▸ Ideal.subset_span (by simp)
  obtain ⟨αa, hαa⟩ := Ideal.mem_span_singleton.mp hm_mem_a
  obtain ⟨g_ann, αb, hspan_ann, hαb, hann⟩ := exists_annihilator_quotient_span_eq hm b₀
  have hαb_assoc : Associated (μb * αb) m := by
    have hgab : Ideal.span {μb} = Ideal.span {g_ann} := hspan_b.symm.trans hspan_ann
    obtain ⟨ug, hug⟩ := Ideal.span_singleton_eq_span_singleton.mp hgab
    exact ⟨ug, by calc (μb * αb) * (ug : D) = (μb * ug) * αb := by ring
      _ = g_ann * αb := by rw [hug]
      _ = m := hαb.symm⟩
  obtain ⟨u_ab, hu_ab⟩ := hαb_assoc
  have hσ_dvd_αb : q σ ∣ q αb := by
    have hm_eq : μb * (σ * αa) = μb * (αb * (u_ab : D)) := by
      calc μb * (σ * αa) = (μb * σ) * αa := by ring
        _ = μa * αa := by rw [← hσ]
        _ = m := hαa.symm
        _ = μb * αb * (u_ab : D) := hu_ab.symm
        _ = μb * (αb * (u_ab : D)) := by ring
    have hmul : σ * αa = αb * (u_ab : D) := mul_left_cancel₀ hμb_ne hm_eq
    have hdvd : q σ ∣ q (αb * (u_ab : D)) := ⟨q αa, by rw [← map_mul, ← hmul, map_mul]⟩
    have hu_inv : q αb = q (αb * (u_ab : D) * (u_ab⁻¹ : Dˣ)) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    exact dvd_trans hdvd ⟨q ((u_ab⁻¹ : Dˣ) : D), by rw [map_mul] at hu_inv; exact hu_inv⟩
  obtain ⟨eb_inv, heb_inv⟩ := heb_unit.exists_left_inv
  let s : D ⧸ Ideal.span {m} := q σ * eb_inv * q ea
  have hbs : q b₀ * s = q a₀ := by
    calc q b₀ * s = (q μb * q eb) * (q σ * eb_inv * q ea) := by rw [hq_b]
      _ = (q μb * q σ) * (eb_inv * q eb) * q ea := by ring
      _ = q (μb * σ) * 1 * q ea := by rw [← map_mul, heb_inv]
      _ = q μa * q ea := by rw [← hσ, mul_one]
      _ = q a₁ := hq_a.symm
      _ = q a₀ := hqa₁
  refine ⟨s, hbs, fun x hx ↦ ?_⟩
  have hdiff : x - s ∈ (⊥ : Ideal (D ⧸ Ideal.span {m})).colon {q b₀} := by
    rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, sub_mul, mul_comm x (q b₀),
      mul_comm s (q b₀), hx, hbs, sub_self]
  rw [hann, Ideal.mem_span_singleton] at hdiff
  have hs_dvd_αb : s ∣ q αb := by
    have hea_unit_q : IsUnit (q ea) := hea_unit
    have hinv_unit : IsUnit eb_inv := isUnit_iff_exists_inv.mpr ⟨q eb, heb_inv⟩
    have hprod_unit : IsUnit (eb_inv * q ea) := hinv_unit.mul hea_unit_q
    obtain ⟨u, hu⟩ := hprod_unit
    refine dvd_trans ?_ hσ_dvd_αb
    exact ⟨((u⁻¹ : (D ⧸ Ideal.span {m})ˣ) : D ⧸ Ideal.span {m}), by
      simp only [s, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
  have hs_dvd_diff : s ∣ x - s := dvd_trans hs_dvd_αb hdiff
  simpa using dvd_add hs_dvd_diff dvd_rfl

/-- Any two generating solutions of the same solvable equation $b x = a$ in $D / m D$ ($m \ne 0$)
over a Bézout domain $D$ of stable range $1.5$ are associates. -/
theorem associated_of_isGeneratingSolution_quotient_span {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] [HasStableRangeOneHalf D] {m : D} (hm : m ≠ 0)
    {b a s₁ s₂ : D ⧸ Ideal.span {m}}
    (h₁ : IsGeneratingSolution b a s₁) (h₂ : IsGeneratingSolution b a s₂) :
    Associated s₁ s₂ :=
  associated_of_dvd_of_dvd_quotient_span hm (h₁.dvd h₂.eq) (h₂.dvd h₁.eq)

end GeneratingSolution

end Ring
