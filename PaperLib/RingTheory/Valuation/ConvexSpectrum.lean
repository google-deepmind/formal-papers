module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.Coarsen

import Mathlib.Data.Nat.Prime.Int

/-!
# Divided Ideals, Valuation Overrings, Prime Spectra, and Convex Subgroups

This module develops the theory of divided ideals in commutative semirings and commutative rings,
characterizes pre-valuation rings via divided ideals, and establishes mutually inverse order
isomorphisms between valuation overrings `S ≥ A` of a valuation subring `A ⊆ K` of a field `K`,
the opposite prime spectrum `(PrimeSpectrum A)ᵒᵈ`, and the chain of convex subgroups
`TauCeti.ConvexSubgroup (A.ValueGroup)ˣ` of the canonical value group `(A.ValueGroup)ˣ`:

1. **Divided ideals (`Ideal.IsDivided`)**: inside any commutative semiring `R`, an ideal `I` is
   *divided* when every element outside `I` divides every element of `I`
   (`∀ ⦃x : R⦄, x ∈ I → ∀ ⦃r : R⦄, r ∉ I → r ∣ x`). Being divided is equivalent (`isDivided_tfae`)
   to comparability of `I` with every principal ideal `Ideal.span {r}`, and to comparability of `I`
   with every ideal `J : Ideal R`. Divided ideals include `⊥` and `⊤`, form a chain under inclusion,
   are closed under arbitrary infima (`isDivided_iInf`), arbitrary suprema (`isDivided_iSup`),
   binary meets/joins, and images along surjective ring homomorphisms (`IsDivided.map`), include the
   maximal ideal of any local commutative semiring (`IsLocalRing.isDivided_maximalIdeal`), and admit
   prime quotients `∃ q ∈ I, x = s * q` (`IsDivided.exists_mul_mem_of_isPrime`). Moreover,
   `PreValuationRing R` holds if and only if every ideal (or every principal ideal) of `R` is
   divided (`preValuationRing_iff_forall_isDivided`,
   `preValuationRing_iff_forall_isDivided_span_singleton`), whereas in `ℤ` the prime ideal `(2)` is
   not divided (`not_isDivided_span_two_int`).
2. **Kernel convex subgroups and coarsening valuation subrings**: for a valuation subring `A` of a
   field `K`, `A.convexSubgroupOfLE S h` is the kernel convex subgroup of `(A.ValueGroup)ˣ` induced
   by `A.mapOfLE S h` for an overring `A ≤ S`, and `A.ofConvexSubgroup H` is the coarsening
   valuation subring `(A.valuation.coarsenByUnits H).valuationSubring` associated to a convex
   subgroup `H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ`. These constructions are mutually inverse
   and order-preserving, yielding bundled order isomorphisms `A.overringOrderIsoConvexSubgroup` and
   `A.primeSpectrumOrderIsoConvexSubgroup`.
3. **Krull dimension and Archimedean rank-one criterion**: transporting order Krull dimension across
   `A.primeSpectrumOrderIsoConvexSubgroup` identifies `ringKrullDim A` with
   `Order.krullDim (TauCeti.ConvexSubgroup (A.ValueGroup)ˣ)`
   (`ringKrullDim_eq_orderKrullDim_convexSubgroup`), characterizes `Ring.KrullDimLE 1 A` by
   `MulArchimedean (A.ValueGroup)ˣ` (`krullDimLE_one_iff_mulArchimedean_units`), and characterizes
   `A = ⊤` by `Subsingleton (A.ValueGroup)ˣ` (`eq_top_iff_subsingleton_units`).

## Main declarations

* `Ideal.IsDivided`, `Ideal.isDivided_iff`,
  `Ideal.isDivided_iff_forall_le_span_or_span_le`, `Ideal.isDivided_iff_forall_ideal_le_or_le`,
  `Ideal.isDivided_tfae`: definition and three-way equivalence for divided ideals.
* `Ideal.isDivided_bot`, `Ideal.isDivided_top`, `Ideal.IsDivided.le_or_le`,
  `Ideal.isDivided_iInf`, `Ideal.isDivided_iSup`, `Ideal.IsDivided.inf`, `Ideal.IsDivided.sup`,
  `Ideal.IsDivided.map`: lattice closure, comparability, and surjective pushforward of divided
  ideals.
* `IsLocalRing.isDivided_maximalIdeal`, `Ideal.IsDivided.exists_mul_mem_of_isPrime`,
  `PreValuationRing.isDivided`, `preValuationRing_iff_forall_isDivided`,
  `preValuationRing_iff_forall_isDivided_span_singleton`, `Ideal.not_isDivided_span_two_int`,
  `Ideal.exists_isPrime_and_not_isDivided_int`, `Ideal.exists_isDivided_and_ne_top_int`: local
  maximal ideals, divided prime quotients, pre-valuation ring characterizations, and `ℤ`
  separation witnesses.
* `ValuationSubring.convexSubgroupOfLE`, `ValuationSubring.ofConvexSubgroup`,
  `ValuationSubring.ofConvexSubgroup_convexSubgroupOfLE`,
  `ValuationSubring.convexSubgroupOfLE_ofConvexSubgroup`: kernel convex subgroups and coarsening
  valuation subrings with round-trip identities.
* `ValuationSubring.overringOrderIsoConvexSubgroup`,
  `ValuationSubring.primeSpectrumOrderIsoConvexSubgroup`,
  `ValuationSubring.mem_primeSpectrumOrderIsoConvexSubgroup_symm_iff`: order isomorphisms between
  valuation overrings, `(PrimeSpectrum A)ᵒᵈ`, and `TauCeti.ConvexSubgroup (A.ValueGroup)ˣ`, together
  with the explicit prime-ideal membership formula.
* `ValuationSubring.ringKrullDim_eq_orderKrullDim_convexSubgroup`,
  `ValuationSubring.krullDimLE_one_iff_mulArchimedean_units`,
  `ValuationSubring.eq_top_iff_top_eq_bot_convexSubgroup`,
  `ValuationSubring.eq_top_iff_subsingleton_units`: Krull dimension, rank-at-most-one Archimedean
  criterion, and triviality criterion.
-/

public section

/-! ### Divided ideals in commutative semirings and commutative rings -/

namespace Ideal

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- An ideal `I` of a commutative semiring `R` is *divided* if every element `r ∉ I` divides every
element `x ∈ I` in `R`. -/
def IsDivided (I : Ideal R) : Prop :=
  ∀ ⦃x : R⦄, x ∈ I → ∀ ⦃r : R⦄, r ∉ I → r ∣ x

/-- Explicit elementwise divisibility criterion for `Ideal.IsDivided`. -/
@[grind =]
theorem isDivided_iff {I : Ideal R} :
    I.IsDivided ↔ ∀ x ∈ I, ∀ r ∉ I, r ∣ x := by
  rfl

/-- An ideal `I` of a commutative semiring `R` is divided if and only if `I` is comparable under
inclusion to every principal ideal `Ideal.span {r}` (`r : R`). -/
theorem isDivided_iff_forall_le_span_or_span_le {I : Ideal R} :
    I.IsDivided ↔ ∀ r : R, I ≤ Ideal.span {r} ∨ Ideal.span {r} ≤ I := by
  constructor
  · intro h r
    by_cases hr : r ∈ I
    · exact Or.inr ((Ideal.span_singleton_le_iff_mem I).mpr hr)
    · exact Or.inl fun x hx ↦ Ideal.mem_span_singleton.mpr (h hx hr)
  · intro h x hx r hr
    rcases h r with hle | hle
    · exact Ideal.mem_span_singleton.mp (hle hx)
    · exact (hr ((Ideal.span_singleton_le_iff_mem I).mp hle)).elim

/-- An ideal `I` of a commutative semiring `R` is divided if and only if `I` is comparable under
inclusion to every ideal `J` of `R`. -/
theorem isDivided_iff_forall_ideal_le_or_le {I : Ideal R} :
    I.IsDivided ↔ ∀ J : Ideal R, I ≤ J ∨ J ≤ I := by
  rw [isDivided_iff_forall_le_span_or_span_le]
  constructor
  · intro h J
    by_cases hJI : J ≤ I
    · exact Or.inr hJI
    · obtain ⟨r, hrJ, hrI⟩ : ∃ r ∈ J, r ∉ I := by
        by_contra! hsub
        exact hJI hsub
      rcases h r with hIr | hrI'
      · exact Or.inl (hIr.trans ((Ideal.span_singleton_le_iff_mem J).mpr hrJ))
      · exact (hrI ((Ideal.span_singleton_le_iff_mem I).mp hrI')).elim
  · exact fun h r ↦ h (Ideal.span {r})

/-- For any ideal `I` of a commutative semiring `R`, the following are equivalent:
1. `I` is divided;
2. `I` is comparable to every principal ideal `Ideal.span {r}`;
3. `I` is comparable to every ideal `J : Ideal R`. -/
theorem isDivided_tfae (I : Ideal R) :
    List.TFAE
      [I.IsDivided,
       ∀ r : R, I ≤ Ideal.span {r} ∨ Ideal.span {r} ≤ I,
       ∀ J : Ideal R, I ≤ J ∨ J ≤ I] := by
  tfae_have 1 ↔ 2 := isDivided_iff_forall_le_span_or_span_le
  tfae_have 1 ↔ 3 := isDivided_iff_forall_ideal_le_or_le
  tfae_finish

/-- The zero ideal `⊥` is divided in any commutative semiring. -/
@[simp]
theorem isDivided_bot : (⊥ : Ideal R).IsDivided :=
  isDivided_iff_forall_ideal_le_or_le.mpr fun _ ↦ Or.inl bot_le

/-- The unit ideal `⊤` is divided in any commutative semiring. -/
@[simp]
theorem isDivided_top : (⊤ : Ideal R).IsDivided :=
  isDivided_iff_forall_ideal_le_or_le.mpr fun _ ↦ Or.inr le_top

/-- A divided ideal is comparable under inclusion to every ideal of `R` (and in particular any two
divided ideals are comparable). -/
theorem IsDivided.le_or_le {I : Ideal R} (hI : I.IsDivided) (J : Ideal R) :
    I ≤ J ∨ J ≤ I :=
  isDivided_iff_forall_ideal_le_or_le.mp hI J

/-- Arbitrary intersections (`iInf`) of divided ideals are divided. -/
theorem isDivided_iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsDivided) :
    (⨅ i, I i).IsDivided := by
  rw [isDivided_iff_forall_ideal_le_or_le]
  intro J
  by_cases hJ : ∀ i, J ≤ I i
  · exact Or.inr (le_iInf hJ)
  · push Not at hJ
    obtain ⟨i, hi⟩ := hJ
    rcases (hI i).le_or_le J with hle | hle
    · exact Or.inl ((iInf_le I i).trans hle)
    · exact (hi hle).elim

/-- Arbitrary ideal sums (`iSup`) of divided ideals are divided. -/
theorem isDivided_iSup {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsDivided) :
    (⨆ i, I i).IsDivided := by
  rw [isDivided_iff_forall_ideal_le_or_le]
  intro J
  by_cases hJ : ∀ i, I i ≤ J
  · exact Or.inl (iSup_le hJ)
  · push Not at hJ
    obtain ⟨i, hi⟩ := hJ
    rcases (hI i).le_or_le J with hle | hle
    · exact (hi hle).elim
    · exact Or.inr (hle.trans (le_iSup I i))

/-- Binary intersection (`⊓`) of divided ideals is divided. -/
theorem IsDivided.inf {I J : Ideal R} (hI : I.IsDivided) (hJ : J.IsDivided) :
    (I ⊓ J).IsDivided := by
  rw [inf_eq_iInf]
  exact isDivided_iInf fun b ↦ by cases b <;> assumption

/-- Binary sum (`⊔`) of divided ideals is divided. -/
theorem IsDivided.sup {I J : Ideal R} (hI : I.IsDivided) (hJ : J.IsDivided) :
    (I ⊔ J).IsDivided := by
  rw [sup_eq_iSup]
  exact isDivided_iSup fun b ↦ by cases b <;> assumption

/-- The pushforward of a divided ideal along a surjective ring homomorphism `f : R →+* S` is
divided in `S`. -/
theorem IsDivided.map {I : Ideal R} (hI : I.IsDivided) {f : R →+* S}
    (hf : Function.Surjective f) : (I.map f).IsDivided := by
  rw [isDivided_iff_forall_ideal_le_or_le]
  intro K
  rcases hI.le_or_le (K.comap f) with hle | hle
  · exact Or.inl (Ideal.map_le_iff_le_comap.mpr hle)
  · refine Or.inr ?_
    calc
      K = (K.comap f).map f := (Ideal.map_comap_of_surjective f hf K).symm
      _ ≤ I.map f := Ideal.map_mono hle

/-- In any local commutative semiring `R`, the unique maximal ideal `IsLocalRing.maximalIdeal R` is
divided. -/
theorem _root_.IsLocalRing.isDivided_maximalIdeal [IsLocalRing R] :
    (IsLocalRing.maximalIdeal R).IsDivided := by
  rw [isDivided_iff_forall_ideal_le_or_le]
  intro J
  by_cases hJ : J = ⊤
  · exact Or.inl (hJ ▸ le_top)
  · exact Or.inr (IsLocalRing.le_maximalIdeal hJ)

/-- If `I` is a divided prime ideal of a commutative semiring `R`, then for every `x ∈ I` and every
`s ∉ I` there exists `q ∈ I` such that `x = s * q`. -/
theorem IsDivided.exists_mul_mem_of_isPrime {I : Ideal R} (hI : I.IsDivided)
    (hp : I.IsPrime) {x s : R} (hx : x ∈ I) (hs : s ∉ I) :
    ∃ q ∈ I, x = s * q := by
  obtain ⟨q, rfl⟩ := hI hx hs
  exact ⟨q, (hp.mem_or_mem hx).resolve_left hs, rfl⟩

/-- Every ideal of a commutative semiring satisfying `PreValuationRing R` is divided. -/
theorem _root_.PreValuationRing.isDivided [PreValuationRing R] (I : Ideal R) :
    I.IsDivided := by
  intro x hx r hr
  rcases ValuationRing.dvd_total r x with hrx | hxr
  · exact hrx
  · obtain ⟨c, rfl⟩ := hxr
    exact (hr (I.mul_mem_right c hx)).elim

/-- A commutative semiring `R` is a pre-valuation ring if and only if every ideal of `R` is
divided. -/
theorem _root_.preValuationRing_iff_forall_isDivided :
    PreValuationRing R ↔ ∀ I : Ideal R, I.IsDivided := by
  constructor
  · exact fun _ ↦ PreValuationRing.isDivided
  · intro h
    rw [PreValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    rcases isDivided_iff_forall_le_span_or_span_le.mp (h (Ideal.span {a})) b with hab | hba
    · exact Or.inr (Ideal.span_singleton_le_span_singleton.mp hab)
    · exact Or.inl (Ideal.span_singleton_le_span_singleton.mp hba)

/-- A commutative semiring `R` is a pre-valuation ring if and only if every principal ideal
`Ideal.span {r}` of `R` is divided. -/
theorem _root_.preValuationRing_iff_forall_isDivided_span_singleton :
    PreValuationRing R ↔ ∀ r : R, (Ideal.span {r}).IsDivided := by
  constructor
  · exact fun _ r ↦ PreValuationRing.isDivided (Ideal.span {r})
  · intro h
    rw [PreValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    rcases isDivided_iff_forall_le_span_or_span_le.mp (h a) b with hab | hba
    · exact Or.inr (Ideal.span_singleton_le_span_singleton.mp hab)
    · exact Or.inl (Ideal.span_singleton_le_span_singleton.mp hba)

end CommSemiring

/-! ### Separation witnesses for divided ideals in `ℤ` -/

section IntWitnesses

/-- In `ℤ`, the zero ideal `⊥` is divided. -/
theorem isDivided_bot_int : (⊥ : Ideal ℤ).IsDivided :=
  isDivided_bot

/-- In `ℤ`, the unit ideal `⊤` is divided. -/
theorem isDivided_top_int : (⊤ : Ideal ℤ).IsDivided :=
  isDivided_top

/-- In `ℤ`, the prime ideal `(2) = Ideal.span {2}` is not divided because `2 ∈ (2)` and `3 ∉ (2)`
satisfy `¬ (3 ∣ 2)`. -/
theorem not_isDivided_span_two_int : ¬ (Ideal.span {(2 : ℤ)}).IsDivided := by
  intro h
  have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
  have h3 : (3 : ℤ) ∉ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.mem_span_singleton]
    omega
  have hdvd : (3 : ℤ) ∣ 2 := h h2 h3
  omega

/-- There exists a prime ideal of `ℤ` that is not divided. -/
theorem exists_isPrime_and_not_isDivided_int :
    ∃ I : Ideal ℤ, I.IsPrime ∧ ¬ I.IsDivided :=
  ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two,
    not_isDivided_span_two_int⟩

/-- There exists a proper divided ideal of `ℤ` (`⊥ ≠ ⊤`). -/
theorem exists_isDivided_and_ne_top_int :
    ∃ I : Ideal ℤ, I.IsDivided ∧ I ≠ ⊤ :=
  ⟨⊥, isDivided_bot, bot_ne_top⟩

end IntWitnesses

end Ideal

/-! ### Valuation overrings, prime spectra, and convex subgroups -/

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

private theorem exists_units_valuation_eq (γ : (A.ValueGroup)ˣ) :
    ∃ u : Kˣ, Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) = γ := by
  obtain ⟨x, hx⟩ := A.valuation_surjective (γ : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by simpa using hx.symm)
  refine ⟨Units.mk0 x hx0, ?_⟩
  ext
  exact hx

private theorem mem_unitGroup_iff_mem_and_inv_mem {B : ValuationSubring K} (u : Kˣ) :
    u ∈ B.unitGroup ↔ (u : K) ∈ B ∧ ((u⁻¹ : Kˣ) : K) ∈ B := by
  rw [mem_unitGroup_iff]
  constructor
  · intro hu
    refine ⟨(B.valuation_le_one_iff u).mp hu.le, (B.valuation_le_one_iff _).mp ?_⟩
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  · rintro ⟨hu1, hu2⟩
    have h1 : B.valuation u ≤ 1 := (B.valuation_le_one_iff u).mpr hu1
    have h2 : B.valuation ((u⁻¹ : Kˣ) : K) ≤ 1 := (B.valuation_le_one_iff _).mpr hu2
    refine le_antisymm h1 ?_
    have hmul : B.valuation (u : K) * B.valuation ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simpa [hmul] using mul_le_mul_right h2 (B.valuation u)

/-- The kernel convex subgroup `H_{A, S} ⊆ (A.ValueGroup)ˣ` associated to a valuation overring
`S ≥ A` of `A` in `K`, consisting of those value-group units mapped to `1` by `A.mapOfLE S h`. -/
noncomputable def convexSubgroupOfLE (S : ValuationSubring K) (h : A ≤ S) :
    TauCeti.ConvexSubgroup (A.ValueGroup)ˣ where
  toSubgroup := (Units.map (A.mapOfLE S h).toMonoidHom).ker
  ordConnected' := by
    constructor
    intro γ₁ h₁ γ₂ h₂ γ hγ
    have h₁' : A.mapOfLE S h γ₁ = 1 := congr_arg Units.val (MonoidHom.mem_ker.mp h₁)
    have h₂' : A.mapOfLE S h γ₂ = 1 := congr_arg Units.val (MonoidHom.mem_ker.mp h₂)
    rw [Subgroup.mem_carrier, MonoidHom.mem_ker, Units.ext_iff]
    change A.mapOfLE S h γ = 1
    refine le_antisymm ?_ ?_
    · rw [← h₂']
      exact A.monotone_mapOfLE S h (Units.val_le_val.mpr hγ.2)
    · rw [← h₁']
      exact A.monotone_mapOfLE S h (Units.val_le_val.mpr hγ.1)

/-- The underlying subgroup of `A.convexSubgroupOfLE S h` is the kernel of the unit-group map
induced by `A.mapOfLE S h`. -/
theorem convexSubgroupOfLE_def (S : ValuationSubring K) (h : A ≤ S) :
    (A.convexSubgroupOfLE S h).toSubgroup = (Units.map (A.mapOfLE S h).toMonoidHom).ker := by
  rfl

/-- A value-group unit `γ` belongs to `A.convexSubgroupOfLE S h` iff `A.mapOfLE S h γ = 1`. -/
@[simp, grind =]
theorem mem_convexSubgroupOfLE_iff {S : ValuationSubring K} {h : A ≤ S} {γ : (A.ValueGroup)ˣ} :
    γ ∈ A.convexSubgroupOfLE S h ↔ A.mapOfLE S h γ = 1 := by
  change γ ∈ (Units.map (A.mapOfLE S h).toMonoidHom).ker ↔ _
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- For any field unit `u : Kˣ` and valuation overring `A ≤ S`, the value `v_A(u)` lies in
`A.convexSubgroupOfLE S h` if and only if `S.valuation u = 1`. -/
theorem unitsMk0_valuation_mem_convexSubgroupOfLE_iff {S : ValuationSubring K} {h : A ≤ S}
    (u : Kˣ) :
    Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) ∈
      A.convexSubgroupOfLE S h ↔ S.valuation u = 1 := by
  rw [mem_convexSubgroupOfLE_iff, Units.val_mk0, mapOfLE_valuation_apply]

/-- For any field unit `u : Kˣ` and valuation overring `A ≤ S`, the value `v_A(u)` lies in
`A.convexSubgroupOfLE S h` if and only if `u ∈ S.unitGroup`. -/
theorem unitsMk0_valuation_mem_convexSubgroupOfLE_iff_mem_unitGroup
    {S : ValuationSubring K} {h : A ≤ S} (u : Kˣ) :
    Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) ∈
      A.convexSubgroupOfLE S h ↔ u ∈ S.unitGroup :=
  (A.unitsMk0_valuation_mem_convexSubgroupOfLE_iff u).trans (S.mem_unitGroup_iff u).symm

/-- The kernel convex subgroup associated to `A ≤ A` is the trivial subgroup `⊥`. -/
@[simp]
theorem convexSubgroupOfLE_self : A.convexSubgroupOfLE A le_rfl = ⊥ := by
  ext γ
  obtain ⟨u, rfl⟩ := A.exists_units_valuation_eq γ
  rw [unitsMk0_valuation_mem_convexSubgroupOfLE_iff, TauCeti.ConvexSubgroup.mem_bot,
    Units.ext_iff]
  simp

/-- The kernel convex subgroup associated to `A ≤ ⊤` (`K` itself) is the full value group `⊤`. -/
@[simp]
theorem convexSubgroupOfLE_top : A.convexSubgroupOfLE ⊤ A.le_top = ⊤ := by
  ext γ
  obtain ⟨u, rfl⟩ := A.exists_units_valuation_eq γ
  simp only [TauCeti.ConvexSubgroup.mem_top, iff_true,
    unitsMk0_valuation_mem_convexSubgroupOfLE_iff_mem_unitGroup]
  exact (mem_unitGroup_iff_mem_and_inv_mem u).mpr ⟨mem_top _, mem_top _⟩

/-- Inclusion of valuation overrings `S₁ ≤ S₂` above `A` induces inclusion of kernel convex
subgroups. -/
theorem convexSubgroupOfLE_mono {S₁ S₂ : ValuationSubring K} {h₁ : A ≤ S₁} {h₂ : A ≤ S₂}
    (h : S₁ ≤ S₂) : A.convexSubgroupOfLE S₁ h₁ ≤ A.convexSubgroupOfLE S₂ h₂ := by
  intro γ hγ
  obtain ⟨u, rfl⟩ := A.exists_units_valuation_eq γ
  rw [unitsMk0_valuation_mem_convexSubgroupOfLE_iff_mem_unitGroup] at hγ ⊢
  exact unitGroup_le_unitGroup.mpr h hγ

/-- The coarsening valuation subring `A_H ⊆ K` associated to a convex subgroup
`H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ`, defined as the valuation subring of the coarsened
valuation `A.valuation.coarsenByUnits H`. -/
noncomputable def ofConvexSubgroup (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    ValuationSubring K :=
  (A.valuation.coarsenByUnits H).valuationSubring

/-- Unfolded defining equation for `ValuationSubring.ofConvexSubgroup`. -/
theorem ofConvexSubgroup_def (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    A.ofConvexSubgroup H = (A.valuation.coarsenByUnits H).valuationSubring := by
  rfl

/-- Every coarsening valuation subring `A.ofConvexSubgroup H` contains `A`. -/
theorem le_ofConvexSubgroup (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    A ≤ A.ofConvexSubgroup H := by
  intro x hx
  rw [ofConvexSubgroup_def, Valuation.mem_valuationSubring_iff, Valuation.coarsenByUnits_apply]
  have hx' : A.valuation x ≤ 1 := (A.valuation_le_one_iff x).mpr hx
  simpa only [map_one] using TauCeti.coarsenMapOfValueGroup_monotone H hx'

/-- An element `x : K` lies in the coarsening valuation subring `A.ofConvexSubgroup H` if and only
if either `x ∈ A` or `A.valuation x` is a nonzero value whose unit lies in `H`. -/
@[simp, grind =]
theorem mem_ofConvexSubgroup_iff {H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ} {x : K} :
    x ∈ A.ofConvexSubgroup H ↔
      x ∈ A ∨ ∃ hx : A.valuation x ≠ 0, Units.mk0 (A.valuation x) hx ∈ H := by
  constructor
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      have hx_ne : x ≠ 0 := fun h0 ↦ hxA (h0 ▸ A.zero_mem)
      have hx0 : A.valuation x ≠ 0 := A.valuation.ne_zero_iff.mpr hx_ne
      refine ⟨hx0, ?_⟩
      by_contra hnot
      have h1lt : 1 < A.valuation x := lt_of_not_ge ((A.valuation_le_one_iff x).not.mpr hxA)
      have hinv_le : A.valuation x⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h1lt.le
      have hinv_ne : A.valuation x⁻¹ ≠ 0 := by
        rw [map_inv₀]
        exact inv_ne_zero hx0
      have hinv_not : Units.mk0 (A.valuation x⁻¹) hinv_ne ∉ H := by
        have hinv_eq : Units.mk0 (A.valuation x⁻¹) hinv_ne = (Units.mk0 (A.valuation x) hx0)⁻¹ := by
          ext
          simp
        rw [hinv_eq, inv_mem_iff]
        exact hnot
      have hlt : A.valuation.coarsenByUnits H x⁻¹ < 1 :=
        A.valuation.coarsenByUnits_lt_one_of_notMem H hinv_ne hinv_le hinv_not
      rw [ofConvexSubgroup_def, Valuation.mem_valuationSubring_iff] at hx
      have hmul_le : A.valuation.coarsenByUnits H x⁻¹ * A.valuation.coarsenByUnits H x ≤
          A.valuation.coarsenByUnits H x⁻¹ * 1 :=
        mul_le_mul_right hx _
      rw [← map_mul, inv_mul_cancel₀ hx_ne, map_one, mul_one] at hmul_le
      exact (not_le_of_gt hlt) hmul_le
  · rintro (hxA | ⟨hx0, hmem⟩)
    · exact A.le_ofConvexSubgroup H hxA
    · rw [ofConvexSubgroup_def, Valuation.mem_valuationSubring_iff, Valuation.coarsenByUnits_apply,
        ← Units.val_mk0 hx0, TauCeti.coarsenMapOfValueGroup_apply_coe]
      have hq : QuotientGroup.mk' H.toSubgroup (Units.mk0 (A.valuation x) hx0) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [hq]
      exact le_rfl

/-- A field unit `u : Kˣ` belongs to the unit group `(A.ofConvexSubgroup H).unitGroup` if and only
if its canonical value `v_A(u)` belongs to `H`. -/
theorem mem_unitGroup_ofConvexSubgroup_iff {H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ}
    (u : Kˣ) :
    u ∈ (A.ofConvexSubgroup H).unitGroup ↔
      Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) ∈ H := by
  rw [mem_unitGroup_iff_mem_and_inv_mem, mem_ofConvexSubgroup_iff, mem_ofConvexSubgroup_iff]
  constructor
  · rintro ⟨huA | ⟨_, hmem⟩, huinvA | ⟨huinv0, hmeminv⟩⟩
    · have hu_unit : u ∈ A.unitGroup :=
        (mem_unitGroup_iff_mem_and_inv_mem u).mpr ⟨huA, huinvA⟩
      have hmk1 : Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) = 1 := by
        ext
        exact (A.mem_unitGroup_iff u).mp hu_unit
      rw [hmk1]
      exact OneMemClass.one_mem H
    · have heq : Units.mk0 (A.valuation (u⁻¹ : Kˣ)) huinv0 =
          (Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero))⁻¹ := by
        ext
        simp
      rw [heq, inv_mem_iff] at hmeminv
      exact hmeminv
    · exact hmem
    · exact hmem
  · intro hmem
    refine ⟨Or.inr ⟨_, hmem⟩, Or.inr ⟨A.valuation.ne_zero_iff.mpr (u⁻¹).ne_zero, ?_⟩⟩
    have heq : Units.mk0 (A.valuation (u⁻¹ : Kˣ)) (A.valuation.ne_zero_iff.mpr (u⁻¹).ne_zero) =
        (Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero))⁻¹ := by
      ext
      simp
    rw [heq]
    exact inv_mem hmem

/-- Reconstructing the coarsening valuation subring from the kernel convex subgroup of an overring
`S ≥ A` recovers `S`. -/
@[simp]
theorem ofConvexSubgroup_convexSubgroupOfLE (S : ValuationSubring K) (h : A ≤ S) :
    A.ofConvexSubgroup (A.convexSubgroupOfLE S h) = S := by
  rw [eq_iff_unitGroup]
  ext u
  rw [mem_unitGroup_ofConvexSubgroup_iff,
    unitsMk0_valuation_mem_convexSubgroupOfLE_iff_mem_unitGroup]

/-- Taking the kernel convex subgroup of `A.ofConvexSubgroup H` recovers `H`. -/
@[simp]
theorem convexSubgroupOfLE_ofConvexSubgroup (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    A.convexSubgroupOfLE (A.ofConvexSubgroup H) (A.le_ofConvexSubgroup H) = H := by
  ext γ
  obtain ⟨u, rfl⟩ := A.exists_units_valuation_eq γ
  rw [unitsMk0_valuation_mem_convexSubgroupOfLE_iff_mem_unitGroup,
    mem_unitGroup_ofConvexSubgroup_iff]

/-- Coarsening `A` by the trivial convex subgroup `⊥` yields `A` itself. -/
@[simp]
theorem ofConvexSubgroup_bot : A.ofConvexSubgroup ⊥ = A := by
  simpa using A.ofConvexSubgroup_convexSubgroupOfLE A le_rfl

/-- Coarsening `A` by the full convex subgroup `⊤` yields `⊤` (`K` itself). -/
@[simp]
theorem ofConvexSubgroup_top : A.ofConvexSubgroup ⊤ = ⊤ := by
  simpa using A.ofConvexSubgroup_convexSubgroupOfLE ⊤ A.le_top

/-- Inclusion of convex subgroups `H₁ ≤ H₂` induces inclusion of coarsening valuation subrings. -/
theorem ofConvexSubgroup_mono {H₁ H₂ : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ} (h : H₁ ≤ H₂) :
    A.ofConvexSubgroup H₁ ≤ A.ofConvexSubgroup H₂ := by
  rw [← unitGroup_le_unitGroup]
  intro u hu
  rw [mem_unitGroup_ofConvexSubgroup_iff] at hu ⊢
  exact h hu

/-- Canonical order isomorphism between valuation overrings `{S : ValuationSubring K // A ≤ S}`
(ordered by inclusion) and convex subgroups `TauCeti.ConvexSubgroup (A.ValueGroup)ˣ` (ordered by
inclusion). -/
noncomputable def overringOrderIsoConvexSubgroup :
    {S : ValuationSubring K // A ≤ S} ≃o TauCeti.ConvexSubgroup (A.ValueGroup)ˣ where
  toFun S := A.convexSubgroupOfLE S.val S.property
  invFun H := ⟨A.ofConvexSubgroup H, A.le_ofConvexSubgroup H⟩
  left_inv S := Subtype.ext (A.ofConvexSubgroup_convexSubgroupOfLE S.val S.property)
  right_inv H := A.convexSubgroupOfLE_ofConvexSubgroup H
  map_rel_iff' {S₁ S₂} := by
    constructor
    · intro h
      have hle : A.ofConvexSubgroup (A.convexSubgroupOfLE S₁.val S₁.property) ≤
          A.ofConvexSubgroup (A.convexSubgroupOfLE S₂.val S₂.property) :=
        A.ofConvexSubgroup_mono h
      rwa [A.ofConvexSubgroup_convexSubgroupOfLE, A.ofConvexSubgroup_convexSubgroupOfLE] at hle
    · exact fun h ↦ A.convexSubgroupOfLE_mono h

/-- Evaluation of `A.overringOrderIsoConvexSubgroup` on a valuation overring `S ≥ A`. -/
@[simp]
theorem overringOrderIsoConvexSubgroup_apply (S : {S : ValuationSubring K // A ≤ S}) :
    A.overringOrderIsoConvexSubgroup S = A.convexSubgroupOfLE S.val S.property := by
  rfl

/-- Evaluation of the inverse of `A.overringOrderIsoConvexSubgroup` on a convex subgroup `H`. -/
@[simp]
theorem overringOrderIsoConvexSubgroup_symm_apply (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    A.overringOrderIsoConvexSubgroup.symm H = ⟨A.ofConvexSubgroup H, A.le_ofConvexSubgroup H⟩ := by
  rfl

/-- Canonical order isomorphism between `(PrimeSpectrum A)ᵒᵈ` (prime ideals of `A` ordered by
reverse inclusion) and `TauCeti.ConvexSubgroup (A.ValueGroup)ˣ` (ordered by inclusion), obtained by
composing `A.primeSpectrumOrderEquiv` with `A.overringOrderIsoConvexSubgroup`. -/
noncomputable def primeSpectrumOrderIsoConvexSubgroup :
    (PrimeSpectrum A)ᵒᵈ ≃o TauCeti.ConvexSubgroup (A.ValueGroup)ˣ :=
  (A.primeSpectrumOrderEquiv).trans A.overringOrderIsoConvexSubgroup

/-- Evaluation of `A.primeSpectrumOrderIsoConvexSubgroup` on a prime ideal `P`. -/
@[simp]
theorem primeSpectrumOrderIsoConvexSubgroup_apply (P : (PrimeSpectrum A)ᵒᵈ) :
    A.primeSpectrumOrderIsoConvexSubgroup P =
      A.convexSubgroupOfLE (A.ofPrime (OrderDual.ofDual P).asIdeal)
        (A.le_ofPrime (OrderDual.ofDual P).asIdeal) := by
  rfl

/-- Evaluation of the inverse of `A.primeSpectrumOrderIsoConvexSubgroup` on a convex subgroup
`H`. -/
@[simp]
theorem primeSpectrumOrderIsoConvexSubgroup_symm_apply
    (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    A.primeSpectrumOrderIsoConvexSubgroup.symm H =
      OrderDual.toDual ⟨A.idealOfLE (A.ofConvexSubgroup H) (A.le_ofConvexSubgroup H),
        inferInstance⟩ := by
  rfl

/-- Under `A.primeSpectrumOrderIsoConvexSubgroup`, the maximal ideal `IsLocalRing.maximalIdeal A`
(the bottom element of `(PrimeSpectrum A)ᵒᵈ`) maps to the trivial convex subgroup `⊥`. -/
theorem primeSpectrumOrderIsoConvexSubgroup_toDual_maximalIdeal :
    A.primeSpectrumOrderIsoConvexSubgroup
        (OrderDual.toDual ⟨IsLocalRing.maximalIdeal A,
          (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩) =
      ⊥ :=
  map_bot A.primeSpectrumOrderIsoConvexSubgroup

/-- Under `A.primeSpectrumOrderIsoConvexSubgroup`, the zero prime ideal `⊥ : PrimeSpectrum A`
(the top element of `(PrimeSpectrum A)ᵒᵈ`) maps to the full convex subgroup `⊤`. -/
theorem primeSpectrumOrderIsoConvexSubgroup_toDual_bot :
    A.primeSpectrumOrderIsoConvexSubgroup (OrderDual.toDual (⊥ : PrimeSpectrum A)) = ⊤ :=
  map_top A.primeSpectrumOrderIsoConvexSubgroup

/-- Explicit membership criterion for the prime ideal of `A` corresponding to a convex subgroup
`H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ`: an element `a : A` lies in that prime ideal if and
only if either `a = 0` or the canonical value unit of `a` lies outside `H`. -/
theorem mem_primeSpectrumOrderIsoConvexSubgroup_symm_iff
    (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) (a : A) :
    a ∈ (OrderDual.ofDual (A.primeSpectrumOrderIsoConvexSubgroup.symm H)).asIdeal ↔
      a = 0 ∨ ∀ ha : A.valuation (a : K) ≠ 0, Units.mk0 (A.valuation (a : K)) ha ∉ H := by
  change (A.inclusion (A.ofConvexSubgroup H) (A.le_ofConvexSubgroup H) a) ∈
    IsLocalRing.maximalIdeal (A.ofConvexSubgroup H) ↔ _
  rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, valuation_eq_one_iff]
  change (A.ofConvexSubgroup H).valuation (a : K) ≠ 1 ↔ _
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · simp only [ha0, false_or]
    have haK : (a : K) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
    have hva0 : A.valuation (a : K) ≠ 0 := A.valuation.ne_zero_iff.mpr haK
    let u : Kˣ := Units.mk0 (a : K) haK
    have hu : (A.ofConvexSubgroup H).valuation (a : K) = 1 ↔ u ∈ (A.ofConvexSubgroup H).unitGroup :=
      ((A.ofConvexSubgroup H).mem_unitGroup_iff u).symm
    rw [ne_eq, hu, mem_unitGroup_ofConvexSubgroup_iff]
    exact ⟨fun h _ ↦ h, fun h ↦ h hva0⟩

/-- Forward-form prime-ideal membership criterion: if `P : PrimeSpectrum A` corresponds to `H` under
`A.primeSpectrumOrderIsoConvexSubgroup`, then `a ∈ P.asIdeal` iff `a = 0` or `v_A(a) ∉ H`. -/
theorem mem_asIdeal_iff_of_primeSpectrumOrderIsoConvexSubgroup_eq
    {P : PrimeSpectrum A} {H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ}
    (hPH : A.primeSpectrumOrderIsoConvexSubgroup (OrderDual.toDual P) = H) (a : A) :
    a ∈ P.asIdeal ↔
      a = 0 ∨ ∀ ha : A.valuation (a : K) ≠ 0, Units.mk0 (A.valuation (a : K)) ha ∉ H := by
  have hsymm : OrderDual.ofDual (A.primeSpectrumOrderIsoConvexSubgroup.symm H) = P := by
    have := A.primeSpectrumOrderIsoConvexSubgroup.symm_apply_eq.mpr hPH.symm
    exact congr_arg OrderDual.ofDual this
  rw [← hsymm]
  exact A.mem_primeSpectrumOrderIsoConvexSubgroup_symm_iff H a

/-! ### Krull dimension and Archimedean rank-one criterion -/

/-- The ring Krull dimension of a valuation subring `A` equals the order Krull dimension of the
poset of convex subgroups of `(A.ValueGroup)ˣ`. -/
theorem ringKrullDim_eq_orderKrullDim_convexSubgroup :
    ringKrullDim A = Order.krullDim (TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) := by
  rw [ringKrullDim, ← Order.krullDim_orderDual,
    Order.krullDim_eq_of_orderIso A.primeSpectrumOrderIsoConvexSubgroup]

/-- A valuation subring `A` has Krull dimension at most `1` (`Ring.KrullDimLE 1 A`) if and only if
its canonical value group `(A.ValueGroup)ˣ` is multiplicatively Archimedean. -/
theorem krullDimLE_one_iff_mulArchimedean_units :
    Ring.KrullDimLE 1 A ↔ MulArchimedean (A.ValueGroup)ˣ := by
  rw [TauCeti.ConvexSubgroup.mulArchimedean_iff_forall_eq_bot_or_eq_top]
  constructor
  · intro h H
    rcases IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top
        (OrderDual.ofDual (A.primeSpectrumOrderIsoConvexSubgroup.symm H)) with hbot | htop
    · right
      have h1 : A.primeSpectrumOrderIsoConvexSubgroup.symm H = OrderDual.toDual ⊥ := by
        simpa using congr_arg OrderDual.toDual hbot
      have h2 := A.primeSpectrumOrderIsoConvexSubgroup.symm_apply_eq.mp h1
      simpa using h2
    · left
      have h1 : A.primeSpectrumOrderIsoConvexSubgroup.symm H = OrderDual.toDual ⊤ := by
        simpa using congr_arg OrderDual.toDual htop
      have h2 := A.primeSpectrumOrderIsoConvexSubgroup.symm_apply_eq.mp h1
      simpa using h2
  · intro h
    refine Ring.KrullDimLE.mk₁' fun I hI hIprime ↦ ?_
    let P : PrimeSpectrum A := ⟨I, hIprime⟩
    rcases h (A.primeSpectrumOrderIsoConvexSubgroup (OrderDual.toDual P)) with hbot | htop
    · have hP : OrderDual.toDual P = ⊥ :=
        (map_eq_bot_iff A.primeSpectrumOrderIsoConvexSubgroup).mp hbot
      have hI_eq : I = IsLocalRing.maximalIdeal A :=
        congr_arg (fun x : PrimeSpectrum A ↦ x.asIdeal) (congr_arg OrderDual.ofDual hP)
      rw [hI_eq]
      exact IsLocalRing.maximalIdeal.isMaximal A
    · have hP : OrderDual.toDual P = ⊤ :=
        (map_eq_top_iff A.primeSpectrumOrderIsoConvexSubgroup).mp htop
      have hI_eq : I = ⊥ :=
        congr_arg (fun x : PrimeSpectrum A ↦ x.asIdeal) (congr_arg OrderDual.ofDual hP)
      exact (hI hI_eq).elim

/-- A valuation subring `A ⊆ K` equals `⊤` (`K` itself) if and only if the full convex subgroup `⊤`
of `(A.ValueGroup)ˣ` equals `⊥`. -/
theorem eq_top_iff_top_eq_bot_convexSubgroup :
    A = ⊤ ↔ (⊤ : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) = ⊥ := by
  constructor
  · intro hA
    have heq : (⟨⊤, A.le_top⟩ : {S : ValuationSubring K // A ≤ S}) = ⟨A, le_rfl⟩ :=
      Subtype.ext hA.symm
    have := congr_arg A.overringOrderIsoConvexSubgroup heq
    simpa using this
  · intro htop
    have heq : A.overringOrderIsoConvexSubgroup ⟨⊤, A.le_top⟩ =
        A.overringOrderIsoConvexSubgroup ⟨A, le_rfl⟩ := by
      simpa using htop
    exact (congr_arg Subtype.val (A.overringOrderIsoConvexSubgroup.injective heq)).symm

/-- A valuation subring `A ⊆ K` equals `⊤` (`K` itself) if and only if `(A.ValueGroup)ˣ` is a
subsingleton (`Γ_A^× = {1}`). -/
theorem eq_top_iff_subsingleton_units :
    A = ⊤ ↔ Subsingleton (A.ValueGroup)ˣ := by
  rw [eq_top_iff_top_eq_bot_convexSubgroup]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = 1 := TauCeti.ConvexSubgroup.mem_bot.mp (h ▸ TauCeti.ConvexSubgroup.mem_top)
    have hb : b = 1 := TauCeti.ConvexSubgroup.mem_bot.mp (h ▸ TauCeti.ConvexSubgroup.mem_top)
    exact ha.trans hb.symm
  · intro h
    ext γ
    simp [Subsingleton.elim γ 1]

end ValuationSubring
