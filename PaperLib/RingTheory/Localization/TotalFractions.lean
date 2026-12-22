module

public import PaperLib.RingTheory.Localization.OneAdd
public import TauCeti.RingTheory.Localization.Reduced

import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Radical-Power Krull Dimension Invariance and Total Rings of Fractions

For any ideal `I` of a commutative ring `R` and any nonzero exponent `l ≠ 0`, the closed subsets
`V(I ^ l)` and `V(I)` of `Spec R` coincide, giving `ringKrullDim (R ⧸ I ^ l) = ringKrullDim (R ⧸ I)`
(`Ideal.ringKrullDim_quotient_pow`) and its principal-ideal specialization
`Ideal.ringKrullDim_quotient_span_singleton_pow` (complementing nilradical invariance
`TauCeti.ringKrullDim_quotient_nilradical` from `TauCeti.RingTheory.KrullDimension.Quotient`).
Whenever an element `s : R` avoids every minimal prime ideal of `R`, quotienting by `(s)` or
`(s ^ l)` (`l ≠ 0`) lowers Krull dimension by at least `1`
(`Ideal.ringKrullDim_quotient_span_singleton_add_one_le_of_forall_minimalPrimes_notMem`,
`Ideal.ringKrullDim_quotient_span_singleton_pow_add_one_le_of_forall_minimalPrimes_notMem`), giving
a strict drop `ringKrullDim (R ⧸ Ideal.span {s ^ l}) < ringKrullDim R` whenever
`0 < ringKrullDim R < ⊤`
(`Ideal.ringKrullDim_quotient_span_singleton_pow_lt_of_forall_minimalPrimes_notMem`).

Over a reduced commutative ring `R`, an element belongs to `nonZeroDivisors R` if and only if it
avoids every minimal prime ideal of `R`
(`Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem`).
Building on `TauCeti.RingTheory.Localization.Reduced` (`IsFractionRing.isArtinianRing_of_isReduced`
and `Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors`), when `R` is reduced and Noetherian,
every prime ideal of `R` disjoint from `nonZeroDivisors R` is minimal, and any localization `K` of
`R` at `nonZeroDivisors R` (`IsFractionRing R K`, `FractionRing R`, or
`Localization (nonZeroDivisors R)`) is Artinian of Krull dimension at most `0`, with every prime
ideal simultaneously minimal and maximal. Over an arbitrary commutative ring `R`, the canonical
`R`-algebra map from a principal localization `R_s` (`s ∈ nonZeroDivisors R`) into `K` is injective
(`IsLocalization.awayToNonZeroDivisors_injective`), and finite families in `K` clear denominators
simultaneously at a single `s : nonZeroDivisors R` and lift to any localization `R_s` away from `s`
(`IsLocalization.exists_nonZeroDivisors_clear_denominators_of_finite`,
`IsLocalization.exists_nonZeroDivisors_clear_denominators_of_finite_of_isReduced`,
`IsLocalization.exists_nonZeroDivisors_away_lift_of_finite`,
`Localization.exists_nonZeroDivisors_clear_denominators_of_finite`,
`Localization.exists_nonZeroDivisors_away_lift_of_finite`). Concrete witnesses on the non-domain
reduced Noetherian product ring `ℤ × ℤ` verify nontriviality, Artinianity, exact Krull dimension `0`
of `Localization (nonZeroDivisors (ℤ × ℤ))`, and radical-power dimension pinching modulo
`(2, 3) ^ 2`.

## Main declarations
- `Ideal.ringKrullDim_quotient_pow`, `Ideal.ringKrullDim_quotient_span_singleton_pow`,
  `Ideal.ringKrullDim_quotient_span_singleton_add_one_le_of_forall_minimalPrimes_notMem`,
  `Ideal.ringKrullDim_quotient_span_singleton_pow_add_one_le_of_forall_minimalPrimes_notMem`,
  `Ideal.ringKrullDim_quotient_span_singleton_pow_lt_of_forall_minimalPrimes_notMem`: radical-power
  Krull dimension invariance and minimal-prime quotient dimension pinching.
- `Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem`,
  `Ideal.mem_minimalPrimes_of_isPrime_disjoint_nonZeroDivisors`: minimal-prime characterizations of
  `nonZeroDivisors` over reduced and reduced Noetherian rings.
- `IsFractionRing.krullDimLE_zero_of_isReduced`, `IsFractionRing.ringKrullDim_le_zero_of_isReduced`,
  `IsFractionRing.isMaximal_of_isPrime_of_isReduced`,
  `IsFractionRing.mem_minimalPrimes_of_isPrime_of_isReduced`,
  `FractionRing.isArtinianRing_of_isReduced`, `FractionRing.krullDimLE_zero_of_isReduced`,
  `FractionRing.ringKrullDim_le_zero_of_isReduced`,
  `FractionRing.isMaximal_of_isPrime_of_isReduced`,
  `FractionRing.mem_minimalPrimes_of_isPrime_of_isReduced`,
  `Localization.isArtinianRing_nonZeroDivisors`, `Localization.krullDimLE_zero_nonZeroDivisors`,
  `Localization.ringKrullDim_nonZeroDivisors_le_zero`,
  `Localization.isMaximal_of_isPrime_nonZeroDivisors`,
  `Localization.mem_minimalPrimes_of_isPrime_nonZeroDivisors`: zero-dimensional Artinian structure
  of total rings of fractions over reduced Noetherian commutative rings.
- `IsLocalization.awayToNonZeroDivisors_injective`,
  `IsLocalization.exists_nonZeroDivisors_clear_denominators_of_finite`,
  `IsLocalization.exists_nonZeroDivisors_clear_denominators_of_finite_of_isReduced`,
  `IsLocalization.exists_nonZeroDivisors_away_lift_of_finite`,
  `Localization.exists_nonZeroDivisors_clear_denominators_of_finite`,
  `Localization.exists_nonZeroDivisors_away_lift_of_finite`: injectivity of `R_s → K` for
  `s ∈ nonZeroDivisors R` and simultaneous finite-family denominator clearing and lifting.
- `Int.not_isDomain_prod_self`, `Localization.nontrivial_nonZeroDivisors_int_prod`,
  `Localization.isArtinianRing_nonZeroDivisors_int_prod`,
  `Localization.ringKrullDim_nonZeroDivisors_int_prod`, `Int.two_three_mem_nonZeroDivisors_prod`,
  `Localization.ringKrullDim_quotient_two_three_sq_add_one_le_int_prod`: concrete nontriviality,
  zero-dimensional Artinian, and radical-power dimension-pinching witnesses on `ℤ × ℤ`.
-/

@[expose] public section

/-! ### Radical-power Krull dimension invariance and minimal-prime quotient pinching -/

namespace Ideal

variable {R : Type*} [CommRing R]

/-- Radical-power Krull dimension invariance: for any ideal `I` of a commutative ring `R` and any
nonzero exponent `l ≠ 0`, `ringKrullDim (R ⧸ I ^ l) = ringKrullDim (R ⧸ I)`. -/
@[simp]
theorem ringKrullDim_quotient_pow (I : Ideal R) {l : ℕ} (hl : l ≠ 0) :
    ringKrullDim (R ⧸ I ^ l) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_pow I hl]

/-- Principal-power quotient Krull dimension invariance: for any element `s` of a commutative ring
`R` and any nonzero exponent `l ≠ 0`,
`ringKrullDim (R ⧸ Ideal.span {s ^ l}) = ringKrullDim (R ⧸ Ideal.span {s})`. -/
@[simp]
theorem ringKrullDim_quotient_span_singleton_pow (s : R) {l : ℕ} (hl : l ≠ 0) :
    ringKrullDim (R ⧸ Ideal.span ({s ^ l} : Set R)) =
      ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) := by
  rw [← Ideal.span_singleton_pow, ringKrullDim_quotient_pow _ hl]

/-- Minimal-prime quotient Krull dimension pinching: in any commutative ring `R`, if `s : R` avoids
every minimal prime ideal of `R`, then `ringKrullDim (R ⧸ Ideal.span {s}) + 1 ≤ ringKrullDim R`. -/
theorem ringKrullDim_quotient_span_singleton_add_one_le_of_forall_minimalPrimes_notMem
    {s : R} (hs : ∀ p ∈ minimalPrimes R, s ∉ p) :
    ringKrullDim (R ⧸ Ideal.span ({s} : Set R)) + 1 ≤ ringKrullDim R := by
  rcases isEmpty_or_nonempty (PrimeSpectrum (R ⧸ Ideal.span ({s} : Set R))) with h | h
  · rw [ringKrullDim, Order.krullDim_eq_bot]
    simp
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight, ← WithBot.coe_iSup (OrderTop.bddAbove _),
    ← WithBot.coe_one, ← WithBot.coe_add, ENat.iSup_add,
    WithBot.coe_iSup (OrderTop.bddAbove _), iSup_le_iff]
  intro Q
  let q : PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span ({s} : Set R))) Q
  have hs_q : s ∈ q.asIdeal := by
    have hle : Ideal.span ({s} : Set R) ≤ q.asIdeal := by
      have hk := Ideal.ker_le_comap (Ideal.Quotient.mk (Ideal.span ({s} : Set R))) (K := Q.asIdeal)
      rwa [Ideal.mk_ker] at hk
    exact hle (Ideal.subset_span (Set.mem_singleton s))
  obtain ⟨p, hp, hp_le⟩ := Ideal.exists_minimalPrimes_le (J := q.asIdeal) bot_le
  have hp_lt : p < q.asIdeal := lt_of_le_of_ne hp_le fun h_eq ↦ hs p hp (h_eq ▸ hs_q)
  have h1 : (Order.coheight Q : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ q.asIdeal) := by
    rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient]
    exact WithBot.coe_le_coe.mpr (Order.coheight_le_coheight_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) Q)
  have : p.IsPrime := hp.1.1
  calc ((Order.coheight Q + 1 : ℕ∞) : WithBot ℕ∞)
      = (Order.coheight Q : WithBot ℕ∞) + 1 := rfl
    _ ≤ ringKrullDim (R ⧸ q.asIdeal) + 1 := add_le_add_left h1 1
    _ ≤ ringKrullDim (R ⧸ p) := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hp_lt
    _ ≤ ringKrullDim R := ringKrullDim_quotient_le p

/-- Minimal-prime principal-power quotient Krull dimension pinching: in any commutative ring `R`,
if `l ≠ 0` and `s : R` avoids every minimal prime ideal of `R`, then
`ringKrullDim (R ⧸ Ideal.span {s ^ l}) + 1 ≤ ringKrullDim R`. -/
theorem ringKrullDim_quotient_span_singleton_pow_add_one_le_of_forall_minimalPrimes_notMem
    {s : R} {l : ℕ} (hl : l ≠ 0) (hs : ∀ p ∈ minimalPrimes R, s ∉ p) :
    ringKrullDim (R ⧸ Ideal.span ({s ^ l} : Set R)) + 1 ≤ ringKrullDim R := by
  rw [ringKrullDim_quotient_span_singleton_pow s hl]
  exact ringKrullDim_quotient_span_singleton_add_one_le_of_forall_minimalPrimes_notMem hs

/-- Strict Krull dimension drop modulo `(s ^ l)`: in any commutative ring `R` satisfying
`0 < ringKrullDim R` and `ringKrullDim R < ⊤`, if `l ≠ 0` and `s : R` avoids every minimal prime
ideal of `R`, then `ringKrullDim (R ⧸ Ideal.span {s ^ l}) < ringKrullDim R`. -/
theorem ringKrullDim_quotient_span_singleton_pow_lt_of_forall_minimalPrimes_notMem
    {s : R} {l : ℕ} (hpos : 0 < ringKrullDim R) (htop : ringKrullDim R < ⊤) (hl : l ≠ 0)
    (hs : ∀ p ∈ minimalPrimes R, s ∉ p) :
    ringKrullDim (R ⧸ Ideal.span ({s ^ l} : Set R)) < ringKrullDim R := by
  have hle :=
    ringKrullDim_quotient_span_singleton_pow_add_one_le_of_forall_minimalPrimes_notMem hl hs
  cases hq : ringKrullDim (R ⧸ Ideal.span ({s ^ l} : Set R)) with
  | bot => exact lt_trans (WithBot.bot_lt_coe (0 : ℕ∞)) hpos
  | coe a =>
    cases hR : ringKrullDim R with
    | bot =>
      rw [hR] at hpos
      exact absurd hpos (not_lt_of_ge bot_le)
    | coe b =>
      rw [hR] at htop hle
      rw [hq] at hle
      cases b with
      | top => exact absurd htop (lt_irrefl _)
      | coe d =>
        cases a with
        | top =>
          exact absurd hle (not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)))
        | coe k =>
          norm_cast at hle ⊢

/-! ### Non-zero-divisors and minimal primes in reduced rings -/

/-- Over a reduced commutative ring `R`, an element `s : R` belongs to `nonZeroDivisors R` if and
only if `s` avoids every minimal prime ideal of `R`. -/
theorem mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem [IsReduced R] {s : R} :
    s ∈ nonZeroDivisors R ↔ ∀ p ∈ minimalPrimes R, s ∉ p := by
  refine ⟨fun hs p hp hsp ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hsp hp hs, fun hs ↦ ?_⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro y hsy
  have hy_mem : y ∈ sInf (minimalPrimes R) := by
    rw [Submodule.mem_sInf]
    intro p hp
    exact (hp.1.1.mem_or_mem (hsy.symm ▸ p.zero_mem)).resolve_left (hs p hp)
  rwa [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced,
    Submodule.mem_bot] at hy_mem

/-- Over a reduced Noetherian commutative ring `R`, every prime ideal `P` of `R` disjoint from
`nonZeroDivisors R` is a minimal prime ideal of `R`. -/
theorem mem_minimalPrimes_of_isPrime_disjoint_nonZeroDivisors [IsReduced R] [IsNoetherianRing R]
    (P : Ideal R) [P.IsPrime] (hdisj : Disjoint (nonZeroDivisors R : Set R) (P : Set R)) :
    P ∈ minimalPrimes R :=
  (Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors
    (minimalPrimes.finite_of_isNoetherianRing R)).mpr hdisj.symm

end Ideal

/-! ### Zero-dimensional Artinian structure of total rings of fractions -/

namespace IsFractionRing

section IsReducedNoetherian

variable (R : Type*) [CommRing R] [IsReduced R] [IsNoetherianRing R]
variable (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]

include R in
/-- Over a reduced Noetherian commutative ring `R`, any total ring of fractions `K`
(`IsFractionRing R K`) has `Ring.KrullDimLE 0 K`. -/
theorem krullDimLE_zero_of_isReduced : Ring.KrullDimLE 0 K := by
  have : IsArtinianRing K := isArtinianRing_of_isReduced R K
  infer_instance

include R in
/-- Over a reduced Noetherian commutative ring `R`, any total ring of fractions `K`
(`IsFractionRing R K`) satisfies `ringKrullDim K ≤ 0`. -/
theorem ringKrullDim_le_zero_of_isReduced : ringKrullDim K ≤ 0 := by
  have h0 : Ring.KrullDimLE 0 K := krullDimLE_zero_of_isReduced R K
  rwa [Ring.KrullDimLE, Order.krullDimLE_iff, Nat.cast_zero] at h0

include R in
/-- Over a reduced Noetherian commutative ring `R`, every prime ideal `Q` of any total ring of
fractions `K` (`IsFractionRing R K`) is maximal. -/
theorem isMaximal_of_isPrime_of_isReduced (Q : Ideal K) [Q.IsPrime] : Q.IsMaximal := by
  have : Ring.KrullDimLE 0 K := krullDimLE_zero_of_isReduced R K
  exact Ideal.IsPrime.isMaximal' ‹_›

include R in
/-- Over a reduced Noetherian commutative ring `R`, every prime ideal `Q` of any total ring of
fractions `K` (`IsFractionRing R K`) is a minimal prime ideal of `K`. -/
theorem mem_minimalPrimes_of_isPrime_of_isReduced (Q : Ideal K) [Q.IsPrime] :
    Q ∈ minimalPrimes K := by
  have : Ring.KrullDimLE 0 K := krullDimLE_zero_of_isReduced R K
  exact Ideal.mem_minimalPrimes_of_krullDimLE_zero Q

end IsReducedNoetherian

end IsFractionRing

namespace FractionRing

variable (R : Type*) [CommRing R] [IsReduced R] [IsNoetherianRing R]

/-- Over a reduced Noetherian commutative ring `R`, the total ring of fractions `FractionRing R` is
an Artinian ring. -/
theorem isArtinianRing_of_isReduced : IsArtinianRing (FractionRing R) :=
  IsFractionRing.isArtinianRing_of_isReduced R (FractionRing R)

/-- Over a reduced Noetherian commutative ring `R`, `FractionRing R` satisfies
`Ring.KrullDimLE 0 (FractionRing R)`. -/
theorem krullDimLE_zero_of_isReduced : Ring.KrullDimLE 0 (FractionRing R) :=
  IsFractionRing.krullDimLE_zero_of_isReduced R (FractionRing R)

/-- Over a reduced Noetherian commutative ring `R`, `FractionRing R` has Krull dimension at most
`0`. -/
theorem ringKrullDim_le_zero_of_isReduced : ringKrullDim (FractionRing R) ≤ 0 :=
  IsFractionRing.ringKrullDim_le_zero_of_isReduced R (FractionRing R)

variable {R} in
/-- Over a reduced Noetherian commutative ring `R`, every prime ideal of `FractionRing R` is
maximal. -/
theorem isMaximal_of_isPrime_of_isReduced (Q : Ideal (FractionRing R)) [Q.IsPrime] :
    Q.IsMaximal :=
  IsFractionRing.isMaximal_of_isPrime_of_isReduced R (FractionRing R) Q

variable {R} in
/-- Over a reduced Noetherian commutative ring `R`, every prime ideal of `FractionRing R` is a
minimal prime ideal. -/
theorem mem_minimalPrimes_of_isPrime_of_isReduced (Q : Ideal (FractionRing R)) [Q.IsPrime] :
    Q ∈ minimalPrimes (FractionRing R) :=
  IsFractionRing.mem_minimalPrimes_of_isPrime_of_isReduced R (FractionRing R) Q

end FractionRing

/-! ### Principal-to-total-fractions injectivity and simultaneous denominator clearing -/

namespace IsLocalization

variable {R : Type*} [CommRing R]

/-- For any non-zero-divisor `s : nonZeroDivisors R` of a commutative ring `R`, the canonical
`R`-algebra homomorphism `submonoidLeAlgHom` from a localization `R_s` away from `s` into a
localization `K` at `nonZeroDivisors R` is injective. -/
theorem awayToNonZeroDivisors_injective {s : nonZeroDivisors R}
    (R_s K : Type*) [CommRing R_s] [Algebra R R_s] [IsLocalization.Away (s : R) R_s]
    [CommRing K] [Algebra R K] [IsLocalization (nonZeroDivisors R) K] :
    Function.Injective (submonoidLeAlgHom (Submonoid.powers_le.mpr s.property) R_s K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s : R)) x
  rw [submonoidLeAlgHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
  rcases hx with ⟨c, hca⟩
  have ha0 : a = 0 := (mul_left_coe_nonZeroDivisors_eq_zero_iff (c := c)).mp hca
  simp [ha0]

/-- Simultaneous denominator clearing in any localization `K` of a commutative ring `R` at
`nonZeroDivisors R`: for any finite family `f : ι → K`, there exist a common denominator
`s : nonZeroDivisors R` and numerators `g : ι → R` such that `f i = IsLocalization.mk' K (g i) s`
for every `i : ι`. -/
theorem exists_nonZeroDivisors_clear_denominators_of_finite {ι : Type*} [Finite ι]
    (K : Type*) [CommRing K] [Algebra R K] [IsLocalization (nonZeroDivisors R) K]
    (f : ι → K) :
    ∃ (s : nonZeroDivisors R) (g : ι → R), ∀ i : ι, f i = IsLocalization.mk' K (g i) s := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  choose g hg using hs
  refine ⟨s, g, fun i ↦ ?_⟩
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_comm, ← Algebra.smul_def]
  exact hg i

/-- Over a reduced commutative ring `R`, every finite family `f : ι → K` in any localization `K`
of `R` at `nonZeroDivisors R` clears denominators simultaneously at a single `s : nonZeroDivisors R`
avoiding all minimal prime ideals of `R`. -/
theorem exists_nonZeroDivisors_clear_denominators_of_finite_of_isReduced [IsReduced R]
    {ι : Type*} [Finite ι] (K : Type*) [CommRing K] [Algebra R K]
    [IsLocalization (nonZeroDivisors R) K] (f : ι → K) :
    ∃ (s : nonZeroDivisors R) (g : ι → R),
      (∀ p ∈ minimalPrimes R, (s : R) ∉ p) ∧
        ∀ i : ι, f i = IsLocalization.mk' K (g i) s := by
  obtain ⟨s, g, hg⟩ := exists_nonZeroDivisors_clear_denominators_of_finite (R := R) K f
  exact ⟨s, g, Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem.mp s.property, hg⟩

/-- Over a reduced commutative ring `R`, every finite family `f : ι → K` in any localization `K`
of `R` at `nonZeroDivisors R` lifts simultaneously along `IsLocalization.submonoidLeAlgHom` to any
localization `R_s` away from a single `s : nonZeroDivisors R` avoiding all minimal prime ideals of
`R`. -/
theorem exists_nonZeroDivisors_away_lift_of_finite [IsReduced R] {ι : Type*} [Finite ι]
    (K : Type*) [CommRing K] [Algebra R K] [IsLocalization (nonZeroDivisors R) K]
    (f : ι → K) :
    ∃ (s : nonZeroDivisors R),
      (∀ p ∈ minimalPrimes R, (s : R) ∉ p) ∧
        ∀ (R_s : Type*) [CommRing R_s] [Algebra R R_s] [IsLocalization.Away (s : R) R_s],
          ∃ g : ι → R_s,
            ∀ i : ι, IsLocalization.submonoidLeAlgHom (Submonoid.powers_le.mpr s.property) R_s K
                (g i) =
              f i := by
  obtain ⟨s, g₀, hs_min, hg₀⟩ :=
    exists_nonZeroDivisors_clear_denominators_of_finite_of_isReduced (R := R) K f
  let s_pow : Submonoid.powers (s : R) := ⟨(s : R), 1, pow_one _⟩
  refine ⟨s, hs_min, fun R_s _ _ _ ↦ ⟨fun i ↦ IsLocalization.mk' R_s (g₀ i) s_pow, fun i ↦ ?_⟩⟩
  rw [IsLocalization.submonoidLeAlgHom_mk', ← hg₀ i]

end IsLocalization

namespace Localization

variable {R : Type*} [CommRing R]

/-- Over a reduced Noetherian commutative ring `R`, every prime ideal of
`Localization (nonZeroDivisors R)` is maximal. -/
theorem isMaximal_of_isPrime_nonZeroDivisors [IsReduced R] [IsNoetherianRing R]
    (Q : Ideal (Localization (nonZeroDivisors R))) [Q.IsPrime] : Q.IsMaximal :=
  IsFractionRing.isMaximal_of_isPrime_of_isReduced R (Localization (nonZeroDivisors R)) Q

/-- Over a reduced Noetherian commutative ring `R`, every prime ideal of
`Localization (nonZeroDivisors R)` is a minimal prime ideal. -/
theorem mem_minimalPrimes_of_isPrime_nonZeroDivisors [IsReduced R] [IsNoetherianRing R]
    (Q : Ideal (Localization (nonZeroDivisors R))) [Q.IsPrime] :
    Q ∈ minimalPrimes (Localization (nonZeroDivisors R)) :=
  IsFractionRing.mem_minimalPrimes_of_isPrime_of_isReduced R
    (Localization (nonZeroDivisors R)) Q

variable (R) in
/-- Over a reduced Noetherian commutative ring `R`, `Localization (nonZeroDivisors R)` satisfies
`Ring.KrullDimLE 0 (Localization (nonZeroDivisors R))`. -/
theorem krullDimLE_zero_nonZeroDivisors [IsReduced R] [IsNoetherianRing R] :
    Ring.KrullDimLE 0 (Localization (nonZeroDivisors R)) :=
  IsFractionRing.krullDimLE_zero_of_isReduced R (Localization (nonZeroDivisors R))

variable (R) in
/-- Over a reduced Noetherian commutative ring `R`, `Localization (nonZeroDivisors R)` has Krull
dimension at most `0`. -/
theorem ringKrullDim_nonZeroDivisors_le_zero [IsReduced R] [IsNoetherianRing R] :
    ringKrullDim (Localization (nonZeroDivisors R)) ≤ 0 :=
  IsFractionRing.ringKrullDim_le_zero_of_isReduced R (Localization (nonZeroDivisors R))

variable (R) in
/-- Over a reduced Noetherian commutative ring `R`, `Localization (nonZeroDivisors R)` is an
Artinian ring. -/
theorem isArtinianRing_nonZeroDivisors [IsReduced R] [IsNoetherianRing R] :
    IsArtinianRing (Localization (nonZeroDivisors R)) :=
  IsFractionRing.isArtinianRing_of_isReduced R (Localization (nonZeroDivisors R))

/-- Over a reduced commutative ring `R`, every finite family in `Localization (nonZeroDivisors R)`
clears denominators at a single `s : nonZeroDivisors R` avoiding all minimal primes of `R`. -/
theorem exists_nonZeroDivisors_clear_denominators_of_finite [IsReduced R] {ι : Type*} [Finite ι]
    (f : ι → Localization (nonZeroDivisors R)) :
    ∃ (s : nonZeroDivisors R) (g : ι → R),
      (∀ p ∈ minimalPrimes R, (s : R) ∉ p) ∧
        ∀ i : ι, f i = Localization.mk (g i) s := by
  obtain ⟨s, g, hg⟩ := IsLocalization.exists_nonZeroDivisors_clear_denominators_of_finite (R := R)
    (Localization (nonZeroDivisors R)) f
  refine ⟨s, g, Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem.mp s.property, fun i ↦ ?_⟩
  rw [hg i, Localization.mk_eq_mk']

/-- Over a reduced commutative ring `R`, every finite family in `Localization (nonZeroDivisors R)`
lifts simultaneously to `Localization.Away (s : R)` along `IsLocalization.submonoidLeAlgHom` for a
single `s : nonZeroDivisors R` avoiding all minimal primes of `R`. -/
theorem exists_nonZeroDivisors_away_lift_of_finite [IsReduced R] {ι : Type*} [Finite ι]
    (f : ι → Localization (nonZeroDivisors R)) :
    ∃ (s : nonZeroDivisors R) (g : ι → Localization.Away (s : R)),
      (∀ p ∈ minimalPrimes R, (s : R) ∉ p) ∧
        ∀ i : ι, IsLocalization.submonoidLeAlgHom (Submonoid.powers_le.mpr s.property)
          (Localization.Away (s : R)) (Localization (nonZeroDivisors R)) (g i) = f i := by
  obtain ⟨s, g₀, hs_min, hg₀⟩ := exists_nonZeroDivisors_clear_denominators_of_finite f
  let s_pow : Submonoid.powers (s : R) := ⟨(s : R), 1, pow_one _⟩
  refine ⟨s, fun i ↦ IsLocalization.mk' (Localization.Away (s : R)) (g₀ i) s_pow,
    hs_min, fun i ↦ ?_⟩
  rw [IsLocalization.submonoidLeAlgHom_mk', hg₀ i, Localization.mk_eq_mk']

end Localization

/-! ### Concrete witnesses on the non-domain reduced Noetherian ring `ℤ × ℤ` -/

/-- The product ring `ℤ × ℤ` is a reduced Noetherian commutative ring that is not an integral
domain (`¬ IsDomain (ℤ × ℤ)`). -/
theorem Int.not_isDomain_prod_self : ¬ IsDomain (ℤ × ℤ) := by
  intro hdom
  have hmul : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := rfl
  rcases mul_eq_zero.mp hmul with h10 | h01
  · exact one_ne_zero (congrArg Prod.fst h10)
  · exact one_ne_zero (congrArg Prod.snd h01)

/-- Concrete `Nontrivial` witness: the total ring of fractions
`Localization (nonZeroDivisors (ℤ × ℤ))` of the non-domain reduced Noetherian ring `ℤ × ℤ` is
nontrivial. -/
theorem Localization.nontrivial_nonZeroDivisors_int_prod :
    Nontrivial (Localization (nonZeroDivisors (ℤ × ℤ))) :=
  IsFractionRing.nontrivial (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ)))

/-- Concrete Artinian witness: `Localization (nonZeroDivisors (ℤ × ℤ))` is an Artinian ring. -/
theorem Localization.isArtinianRing_nonZeroDivisors_int_prod :
    IsArtinianRing (Localization (nonZeroDivisors (ℤ × ℤ))) :=
  Localization.isArtinianRing_nonZeroDivisors (ℤ × ℤ)

/-- Concrete Krull dimension witness: `Localization (nonZeroDivisors (ℤ × ℤ))` has exact Krull
dimension `0`. -/
theorem Localization.ringKrullDim_nonZeroDivisors_int_prod :
    ringKrullDim (Localization (nonZeroDivisors (ℤ × ℤ))) = 0 := by
  have := Localization.nontrivial_nonZeroDivisors_int_prod
  exact le_antisymm (Localization.ringKrullDim_nonZeroDivisors_le_zero (ℤ × ℤ))
    ringKrullDim_nonneg_of_nontrivial

/-- Concrete non-zero-divisor witness in `ℤ × ℤ`: `(2, 3)` belongs to `nonZeroDivisors (ℤ × ℤ)`
and therefore avoids all minimal prime ideals of `ℤ × ℤ`. -/
theorem Int.two_three_mem_nonZeroDivisors_prod : ((2, 3) : ℤ × ℤ) ∈ nonZeroDivisors (ℤ × ℤ) := by
  rw [mem_nonZeroDivisors_iff_right]
  rintro ⟨x, y⟩ hxy
  have hx : x * 2 = 0 := congrArg Prod.fst hxy
  have hy : y * 3 = 0 := congrArg Prod.snd hxy
  exact Prod.ext (by simp at hx ⊢; omega) (by simp at hy ⊢; omega)

/-- Concrete radical-power Krull dimension pinching witness on `ℤ × ℤ`:
`ringKrullDim ((ℤ × ℤ) ⧸ Ideal.span {(2, 3) ^ 2}) + 1 ≤ ringKrullDim (ℤ × ℤ)`. -/
theorem Localization.ringKrullDim_quotient_two_three_sq_add_one_le_int_prod :
    ringKrullDim ((ℤ × ℤ) ⧸ Ideal.span ({((2, 3) : ℤ × ℤ) ^ 2} : Set (ℤ × ℤ))) + 1 ≤
      ringKrullDim (ℤ × ℤ) :=
  Ideal.ringKrullDim_quotient_span_singleton_pow_add_one_le_of_forall_minimalPrimes_notMem
    two_ne_zero
    (Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem.mp
      Int.two_three_mem_nonZeroDivisors_prod)
