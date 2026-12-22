module

public import PaperLib.RingTheory.Spectrum.Maximal
public import PaperLib.Topology.Separation.PSpace

import Mathlib.RingTheory.Ideal.Int

/-!
# $z^\circ$-Ideals, Gelfand Rings, Two-Sided Chain Conditions, and Finite-Product Ideals

This module develops four algebraic foundations for commutative and possibly non-unital rings:

1. **Maximal-ideal / minimal-prime intersections and $z^\circ$-ideals**: extends `Ideal.IsZIdeal`
   (`PaperLib.Topology.Separation.PSpace`) with $M_a := \bigcap \{\mathfrak{m} \text{ max} \mid
   a \in \mathfrak{m}\}$, $P_a := \bigcap \{\mathfrak{p} \in \mathrm{Min}(R) \mid a \in
   \mathfrak{p}\}$, and `Ideal.IsZZeroIdeal`, lattice closures, ring-isomorphism invariance, and
   the reduced-ring annihilator theorem $P_a = \mathrm{Ann}(\mathrm{Ann}(a))$ showing that every
   element of a proper $z^\circ$-ideal is a zero divisor.
2. **Gelfand rings and Hausdorff maximal spectra**: defines `Ring.IsGelfandRing`, proves
   zero-product separation of distinct maximal ideals, and deduces
   `MaximalSpectrum.t2Space_of_isGelfandRing`.
3. **Two-sided chain conditions on possibly non-unital rings**: defines
   `Ring.IsTwoSidedNoetherian` and `Ring.IsTwoSidedArtinian` on `TwoSidedIdeal R`, proving
   chain-stabilization characterizations, ring-isomorphism invariance, finite-lattice sufficiency,
   and commutative bridges to `IsNoetherianRing` and `IsArtinianRing`.
4. **Finite products of division semirings and fields**: establishes finiteness, exact ideal count
   $2^{|\iota|}$, and Noetherian/Artinian properties of finite direct products.

## Main declarations

- `Ideal.maximalIdealInter`, `Ideal.isZIdeal_iff_maximalIdealInter_le`,
  `Ideal.maximalIdealInter_eq_jacobson_span`, `Ideal.maximalIdealInter_isZIdeal`,
  `Ideal.IsZIdeal.top`, `Ideal.IsZIdeal.sInf`, `Ideal.IsZIdeal.iInf`, `Ideal.IsZIdeal.inf`,
  `RingEquiv.isZIdeal_map_iff`.
- `Ideal.minimalPrimeInter`, `Ideal.IsZZeroIdeal`, `Ideal.isZZeroIdeal_iff_minimalPrimeInter_le`,
  `Ideal.IsZZeroIdeal.isRadical`, `Ideal.IsZZeroIdeal.of_mem_minimalPrimes`,
  `Ideal.IsZZeroIdeal.top`, `Ideal.IsZZeroIdeal.sInf`, `Ideal.IsZZeroIdeal.iInf`,
  `Ideal.IsZZeroIdeal.inf`, `Ideal.minimalPrimeInter_isZZeroIdeal`,
  `RingEquiv.isZZeroIdeal_map_iff`.
- `Ideal.mem_minimalPrime_iff_exists_notMem_mul_eq_zero`,
  `Ideal.mem_minimalPrimeInter_iff_annihilator_le`,
  `Ideal.mem_minimalPrimeInter_iff_colon_bot_le`,
  `Ideal.minimalPrimeInter_eq_colon_bot_colon_bot`, `Ideal.isZZeroIdeal_iff_annihilator_le`,
  `Ideal.IsZZeroIdeal.subset_zeroDivisors_of_ne_top`,
  `Ideal.IsZZeroIdeal.notMem_nonZeroDivisors_of_ne_top`.
- `Ring.IsGelfandRing`, `Ring.IsGelfandRing.existsUnique_maximal_of_isPrime`,
  `Ring.isGelfandRing_iff_existsUnique_maximal`, `RingEquiv.isGelfandRing_iff`,
  `Ring.IsGelfandRing.of_isLocalRing`, `Ring.IsGelfandRing.of_krullDimLE_zero`,
  `Ring.IsGelfandRing.of_field`, `Ring.IsGelfandRing.exists_mul_eq_zero_of_ne_maximal`,
  `MaximalSpectrum.t2Space_of_isGelfandRing`.
- `Ring.IsTwoSidedNoetherian`, `Ring.isTwoSidedNoetherian_iff_monotone_stabilizes`,
  `Ring.IsTwoSidedArtinian`, `Ring.isTwoSidedArtinian_iff_antitone_stabilizes`,
  `Ring.IsTwoSidedNoetherian.of_finite_twoSidedIdeal`,
  `Ring.IsTwoSidedArtinian.of_finite_twoSidedIdeal`,
  `Ring.isTwoSidedNoetherian_iff_isNoetherianRing`,
  `Ring.isTwoSidedArtinian_iff_isArtinianRing`,
  `RingEquiv.isTwoSidedNoetherian_iff`, `RingEquiv.isTwoSidedArtinian_iff`.
- `Ideal.finite_pi_of_finite`, `Ideal.piEquivPiFinTwo`, `Ideal.natCard_pi_divisionSemiring`,
  `Ideal.card_pi_field`, `Finite.isNoetherianRing_pi_field`, `Finite.isArtinianRing_pi_field`,
  `Ring.isTwoSidedNoetherian_pi_field`, `Ring.isTwoSidedArtinian_pi_field`.

## References

* Sagarmoy Bag, Sudip Kumar Acharyya, Dhananjoy Mandal, *$z^\circ$-ideals in intermediate rings
  of ordered field valued continuous functions*, arXiv:1712.08312 (2017) (source licensed under
  CC0 1.0).
-/

@[expose] public section

/-! ### 1. Maximal-Ideal Intersections, Minimal-Prime Intersections, and $z^\circ$-Ideals -/

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The intersection $M_a := \bigcap \{\mathfrak{m} \text{ maximal} \mid a \in \mathfrak{m}\}$ of
all maximal ideals of `R` containing `a`. -/
def maximalIdealInter (a : R) : Ideal R :=
  sInf {𝔪 : Ideal R | 𝔪.IsMaximal ∧ a ∈ 𝔪}

lemma maximalIdealInter_def (a : R) :
    maximalIdealInter a = sInf {𝔪 : Ideal R | 𝔪.IsMaximal ∧ a ∈ 𝔪} := rfl

/-- Membership characterization for `Ideal.maximalIdealInter`. -/
@[simp, grind =]
theorem mem_maximalIdealInter_iff {a b : R} :
    b ∈ maximalIdealInter a ↔ ∀ ⦃𝔪 : Ideal R⦄, 𝔪.IsMaximal → a ∈ 𝔪 → b ∈ 𝔪 := by
  simp only [maximalIdealInter_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every element `a : R` belongs to `maximalIdealInter a`. -/
theorem mem_maximalIdealInter_self (a : R) : a ∈ maximalIdealInter a :=
  mem_maximalIdealInter_iff.mpr fun _ _ ha ↦ ha

/-- An ideal `I` is a ring $z$-ideal iff `maximalIdealInter a ≤ I` for every `a ∈ I`. -/
theorem isZIdeal_iff_maximalIdealInter_le {I : Ideal R} :
    I.IsZIdeal ↔ ∀ a ∈ I, maximalIdealInter a ≤ I := by
  rw [Ideal.isZIdeal_iff]
  exact ⟨fun h a ha b hb ↦ h ha (mem_maximalIdealInter_iff.mp hb),
    fun h a b ha hmax ↦ h a ha (mem_maximalIdealInter_iff.mpr hmax)⟩

/-- The top ideal `⊤` is a ring $z$-ideal. -/
theorem IsZIdeal.top : (⊤ : Ideal R).IsZIdeal := fun _ _ _ _ ↦ Submodule.mem_top

/-- An arbitrary intersection of ring $z$-ideals is a ring $z$-ideal. -/
theorem IsZIdeal.sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, I.IsZIdeal) : (sInf S).IsZIdeal :=
  fun _ _ ha hmax ↦ Submodule.mem_sInf.mpr fun I hI ↦ hS I hI (Submodule.mem_sInf.mp ha I hI) hmax

/-- An indexed intersection of ring $z$-ideals is a ring $z$-ideal. -/
theorem IsZIdeal.iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsZIdeal) :
    (⨅ i, I i).IsZIdeal :=
  IsZIdeal.sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- The binary intersection of two ring $z$-ideals is a ring $z$-ideal. -/
theorem IsZIdeal.inf {I J : Ideal R} (hI : I.IsZIdeal) (hJ : J.IsZIdeal) : (I ⊓ J).IsZIdeal :=
  fun _ _ ha hmax ↦ ⟨hI ha.1 hmax, hJ ha.2 hmax⟩

/-- For every `a : R`, `maximalIdealInter a` is a ring $z$-ideal. -/
theorem maximalIdealInter_isZIdeal (a : R) : (maximalIdealInter a).IsZIdeal :=
  IsZIdeal.sInf fun _ h𝔪 ↦ h𝔪.1.isZIdeal

/-- The intersection $P_a := \bigcap \{\mathfrak{p} \in \mathrm{Min}(R) \mid a \in \mathfrak{p}\}$
of all minimal prime ideals of `R` containing `a`. -/
def minimalPrimeInter (a : R) : Ideal R :=
  sInf {𝔭 : Ideal R | 𝔭 ∈ minimalPrimes R ∧ a ∈ 𝔭}

lemma minimalPrimeInter_def (a : R) :
    minimalPrimeInter a = sInf {𝔭 : Ideal R | 𝔭 ∈ minimalPrimes R ∧ a ∈ 𝔭} := rfl

/-- Membership characterization for `Ideal.minimalPrimeInter`. -/
@[simp, grind =]
theorem mem_minimalPrimeInter_iff {a b : R} :
    b ∈ minimalPrimeInter a ↔ ∀ ⦃𝔭 : Ideal R⦄, 𝔭 ∈ minimalPrimes R → a ∈ 𝔭 → b ∈ 𝔭 := by
  simp only [minimalPrimeInter_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every element `a : R` belongs to `minimalPrimeInter a`. -/
theorem mem_minimalPrimeInter_self (a : R) : a ∈ minimalPrimeInter a :=
  mem_minimalPrimeInter_iff.mpr fun _ _ ha ↦ ha

/-- An ideal `I` of a commutative semiring `R` is a *$z^\circ$-ideal* if whenever `a ∈ I` and
every minimal prime ideal of `R` containing `a` also contains `b`, one has `b ∈ I`. -/
def IsZZeroIdeal (I : Ideal R) : Prop :=
  ∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔭 : Ideal R⦄, 𝔭 ∈ minimalPrimes R → a ∈ 𝔭 → b ∈ 𝔭) → b ∈ I

lemma isZZeroIdeal_def (I : Ideal R) :
    I.IsZZeroIdeal =
      (∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔭 : Ideal R⦄, 𝔭 ∈ minimalPrimes R → a ∈ 𝔭 → b ∈ 𝔭) → b ∈ I) :=
  rfl

@[grind =]
theorem isZZeroIdeal_iff {I : Ideal R} :
    I.IsZZeroIdeal ↔
      ∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔭 : Ideal R⦄, 𝔭 ∈ minimalPrimes R → a ∈ 𝔭 → b ∈ 𝔭) → b ∈ I :=
  Iff.rfl

/-- An ideal `I` is a $z^\circ$-ideal iff `minimalPrimeInter a ≤ I` for every `a ∈ I`. -/
theorem isZZeroIdeal_iff_minimalPrimeInter_le {I : Ideal R} :
    I.IsZZeroIdeal ↔ ∀ a ∈ I, minimalPrimeInter a ≤ I := by
  rw [isZZeroIdeal_iff]
  exact ⟨fun h a ha b hb ↦ h ha (mem_minimalPrimeInter_iff.mp hb),
    fun h a b ha hmin ↦ h a ha (mem_minimalPrimeInter_iff.mpr hmin)⟩

/-- Every $z^\circ$-ideal of a commutative semiring is radical. -/
theorem IsZZeroIdeal.isRadical {I : Ideal R} (hI : I.IsZZeroIdeal) : I.IsRadical :=
  fun _ ⟨n, hbn⟩ ↦ hI hbn fun _ h𝔭 hb𝔭 ↦ h𝔭.isPrime.mem_of_pow_mem n hb𝔭

/-- Every minimal prime ideal of a commutative semiring is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.of_mem_minimalPrimes {𝔭 : Ideal R} (h𝔭 : 𝔭 ∈ minimalPrimes R) :
    𝔭.IsZZeroIdeal := fun _ _ ha hmin ↦ hmin h𝔭 ha

/-- The top ideal `⊤` is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.top : (⊤ : Ideal R).IsZZeroIdeal := fun _ _ _ _ ↦ Submodule.mem_top

/-- An arbitrary intersection of $z^\circ$-ideals is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, I.IsZZeroIdeal) :
    (sInf S).IsZZeroIdeal :=
  fun _ _ ha hmin ↦ Submodule.mem_sInf.mpr fun I hI ↦ hS I hI (Submodule.mem_sInf.mp ha I hI) hmin

/-- An indexed intersection of $z^\circ$-ideals is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsZZeroIdeal) :
    (⨅ i, I i).IsZZeroIdeal :=
  IsZZeroIdeal.sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- The binary intersection of two $z^\circ$-ideals is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.inf {I J : Ideal R} (hI : I.IsZZeroIdeal) (hJ : J.IsZZeroIdeal) :
    (I ⊓ J).IsZZeroIdeal := fun _ _ ha hmin ↦ ⟨hI ha.1 hmin, hJ ha.2 hmin⟩

/-- For every `a : R`, `minimalPrimeInter a` is a $z^\circ$-ideal. -/
theorem minimalPrimeInter_isZZeroIdeal (a : R) : (minimalPrimeInter a).IsZZeroIdeal :=
  IsZZeroIdeal.sInf fun _ h𝔭 ↦ IsZZeroIdeal.of_mem_minimalPrimes h𝔭.1

end CommSemiring

section CommRingReduced

variable {R : Type*} [CommRing R]

/-- In a commutative ring, `maximalIdealInter a` coincides with `(Ideal.span {a}).jacobson`. -/
theorem maximalIdealInter_eq_jacobson_span (a : R) :
    maximalIdealInter a = (Ideal.span {a}).jacobson := by
  ext b
  rw [mem_maximalIdealInter_iff, Ideal.jacobson, Submodule.mem_sInf]
  exact ⟨fun h 𝔪 ⟨hspan, h𝔪⟩ ↦ h h𝔪 (hspan (Ideal.subset_span rfl)),
    fun h 𝔪 h𝔪 ha ↦ h 𝔪 ⟨Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha), h𝔪⟩⟩

variable [IsReduced R]

/-- In a reduced commutative ring `R`, an element `a : R` belongs to a minimal prime ideal `𝔭`
if and only if there exists `s ∉ 𝔭` with `s * a = 0`. -/
theorem mem_minimalPrime_iff_exists_notMem_mul_eq_zero {𝔭 : Ideal R}
    (h𝔭 : 𝔭 ∈ minimalPrimes R) {a : R} :
    a ∈ 𝔭 ↔ ∃ s ∉ 𝔭, s * a = 0 := by
  refine ⟨fun ha ↦ ?_, fun ⟨s, hs, hsa⟩ ↦
    (h𝔭.isPrime.mem_or_mem (hsa ▸ 𝔭.zero_mem)).resolve_left hs⟩
  have h1 : (1 : R) ∉ 𝔭 := 𝔭.ne_top_iff_one.mp h𝔭.isPrime.ne_top
  let S : Submonoid R :=
    { carrier := {x : R | ∃ s ∉ 𝔭, ∃ n : ℕ, x = s * a ^ n}
      one_mem' := ⟨1, h1, 0, by simp⟩
      mul_mem' := fun ⟨s₁, hs₁, n₁, hx₁⟩ ⟨s₂, hs₂, n₂, hx₂⟩ ↦
        ⟨s₁ * s₂, fun hmul ↦ (h𝔭.isPrime.mem_or_mem hmul).elim hs₁ hs₂, n₁ + n₂, by
          rw [hx₁, hx₂]; ring⟩ }
  have hzero : (0 : R) ∈ S := by
    by_contra h0
    have hdisj : Disjoint ((⊥ : Ideal R) : Set R) S :=
      Set.disjoint_left.mpr fun x hx hxS ↦ h0 (Ideal.mem_bot.mp hx ▸ hxS)
    obtain ⟨𝔮, h𝔮_prime, _, h𝔮S⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdisj
    have h𝔮𝔭 : 𝔮 ≤ 𝔭 := fun x hx𝔮 ↦ by
      by_contra hx𝔭; exact Set.disjoint_left.mp h𝔮S hx𝔮 ⟨x, hx𝔭, 0, by simp⟩
    exact Set.disjoint_left.mp h𝔮S (h𝔭.2 ⟨h𝔮_prime, bot_le⟩ h𝔮𝔭 ha) ⟨1, h1, 1, by simp⟩
  obtain ⟨s, hs, n, hsn⟩ := hzero
  cases n with
  | zero => simp only [pow_zero, mul_one] at hsn; exact False.elim (hs (hsn ▸ 𝔭.zero_mem))
  | succ k =>
    refine ⟨s, hs, eq_zero_of_pow_eq_zero (n := k + 1) ?_⟩
    calc (s * a) ^ (k + 1) = s ^ k * (s * a ^ (k + 1)) := by ring
      _ = 0 := by rw [← hsn, mul_zero]

/-- Annihilator characterization of `minimalPrimeInter` in a reduced commutative ring:
`b ∈ minimalPrimeInter a` iff every annihilator of `a` also annihilates `b`. -/
theorem mem_minimalPrimeInter_iff_annihilator_le {a b : R} :
    b ∈ minimalPrimeInter a ↔ ∀ r : R, r * a = 0 → r * b = 0 := by
  rw [mem_minimalPrimeInter_iff]
  refine ⟨fun h r hra ↦ ?_, fun h 𝔭 h𝔭 ha ↦ ?_⟩
  · have hmem : r * b ∈ sInf (minimalPrimes R) :=
      Submodule.mem_sInf.mpr fun 𝔭 h𝔭 ↦
        (h𝔭.isPrime.mem_or_mem (hra ▸ 𝔭.zero_mem)).elim
          (fun hr ↦ Ideal.mul_mem_right b 𝔭 hr) (fun ha ↦ Ideal.mul_mem_left 𝔭 r (h h𝔭 ha))
    rw [Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact eq_zero_of_pow_eq_zero (Ideal.mem_bot.mp hn)
  · obtain ⟨r, hr𝔭, hra⟩ := (mem_minimalPrime_iff_exists_notMem_mul_eq_zero h𝔭).mp ha
    exact (h𝔭.isPrime.mem_or_mem (h r hra ▸ 𝔭.zero_mem)).resolve_left hr𝔭

/-- Colon-ideal formulation of `mem_minimalPrimeInter_iff_annihilator_le`: in a reduced
commutative ring, `b ∈ minimalPrimeInter a` iff `(0 : a) ≤ (0 : b)`. -/
theorem mem_minimalPrimeInter_iff_colon_bot_le {a b : R} :
    b ∈ minimalPrimeInter a ↔ (⊥ : Ideal R).colon {a} ≤ (⊥ : Ideal R).colon {b} := by
  rw [mem_minimalPrimeInter_iff_annihilator_le]
  simp only [le_iff_mem_imp_mem, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]

/-- Double-annihilator identity in a reduced commutative ring:
`minimalPrimeInter a = (0 : (0 : a))`. -/
theorem minimalPrimeInter_eq_colon_bot_colon_bot (a : R) :
    minimalPrimeInter a = (⊥ : Ideal R).colon ((⊥ : Ideal R).colon {a} : Set R) := by
  ext b
  rw [mem_minimalPrimeInter_iff_annihilator_le, Submodule.mem_colon]
  refine ⟨fun h r hr ↦ ?_, fun h r hra ↦ ?_⟩
  · rw [Submodule.mem_bot, smul_eq_mul, mul_comm]
    exact h r (by simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hr)
  · have hmem := h r (by simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hra)
    simpa [Submodule.mem_bot, smul_eq_mul, mul_comm] using hmem

/-- Annihilator characterization of $z^\circ$-ideals in a reduced commutative ring: `I` is a
$z^\circ$-ideal iff `a ∈ I` and `Ann(a) ⊆ Ann(b)` imply `b ∈ I`. -/
theorem isZZeroIdeal_iff_annihilator_le {I : Ideal R} :
    I.IsZZeroIdeal ↔ ∀ ⦃a b : R⦄, a ∈ I → (∀ r : R, r * a = 0 → r * b = 0) → b ∈ I := by
  rw [isZZeroIdeal_iff_minimalPrimeInter_le]
  exact ⟨fun h a b ha hann ↦ h a ha (mem_minimalPrimeInter_iff_annihilator_le.mpr hann),
    fun h a ha b hb ↦ h ha (mem_minimalPrimeInter_iff_annihilator_le.mp hb)⟩

/-- Every element of a proper $z^\circ$-ideal in a reduced commutative ring is a zero divisor. -/
theorem IsZZeroIdeal.subset_zeroDivisors_of_ne_top {I : Ideal R}
    (hI : I.IsZZeroIdeal) (hne : I ≠ ⊤) {a : R} (ha : a ∈ I) :
    ∃ r : R, r ≠ 0 ∧ r * a = 0 := by
  by_contra h
  push Not at h
  have h1 : (1 : R) ∈ I :=
    isZZeroIdeal_iff_annihilator_le.mp hI ha fun r hra ↦ by
      rw [mul_one]; by_contra hr0; exact h r hr0 hra
  exact hne (I.eq_top_of_isUnit_mem h1 isUnit_one)

/-- No element of a proper $z^\circ$-ideal in a reduced commutative ring belongs to
`nonZeroDivisors R`. -/
theorem IsZZeroIdeal.notMem_nonZeroDivisors_of_ne_top {I : Ideal R}
    (hI : I.IsZZeroIdeal) (hne : I ≠ ⊤) {a : R} (ha : a ∈ I) :
    a ∉ nonZeroDivisors R := by
  intro ha_nzd
  obtain ⟨r, hr0, hra⟩ := hI.subset_zeroDivisors_of_ne_top hne ha
  exact hr0 (mem_nonZeroDivisors_iff_right.mp ha_nzd r hra)

end CommRingReduced

end Ideal

section RingEquivTransfer

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private def orderIsoIdealOfRingEquiv (e : R ≃+* S) : Ideal R ≃o Ideal S where
  toFun := Ideal.map (e : R →+* S)
  invFun := Ideal.map (e.symm : S →+* R)
  left_inv _ := Ideal.map_of_equiv e
  right_inv _ := by
    rw [← RingEquiv.toRingHom_eq_coe, ← RingEquiv.toRingHom_eq_coe, Ideal.map_map,
      RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.map_id]
  map_rel_iff' {I J} :=
    ⟨fun h ↦ by
      have h' : I.map (e : R →+* S) ≤ J.map (e : R →+* S) := h
      simpa only [Ideal.map_of_equiv e] using Ideal.map_mono (f := (e.symm : S →+* R)) h',
      Ideal.map_mono⟩

private lemma mem_map_ringEquiv_iff (e : R ≃+* S) (I : Ideal R) (x : R) :
    e x ∈ I.map (e : R →+* S) ↔ x ∈ I := by
  rw [Ideal.map_comap_of_equiv e, Ideal.mem_comap]; simp

private lemma isMaximal_map_ringEquiv_iff (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsMaximal ↔ I.IsMaximal := by
  simp only [Ideal.isMaximal_def]; exact (orderIsoIdealOfRingEquiv e).isCoatom_iff I

private lemma isPrime_map_ringEquiv_iff (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsPrime ↔ I.IsPrime := by
  simp only [Ideal.isPrime_iff]
  refine ⟨fun ⟨hne, hmul⟩ ↦ ⟨fun htop ↦ hne (htop ▸ Ideal.map_top _), fun {x y} hxy ↦ ?_⟩,
    fun ⟨hne, hmul⟩ ↦ ⟨fun htop ↦ hne ((orderIsoIdealOfRingEquiv e).injective
      (htop.trans (Ideal.map_top _).symm)), fun {x y} hxy ↦ ?_⟩⟩
  · have h : e x * e y ∈ I.map (e : R →+* S) := by
      rw [← map_mul, mem_map_ringEquiv_iff]; exact hxy
    exact (hmul h).imp (mem_map_ringEquiv_iff e I x).mp (mem_map_ringEquiv_iff e I y).mp
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, mem_map_ringEquiv_iff] at hxy
    exact (hmul hxy).imp
      (fun hx ↦ e.apply_symm_apply x ▸ (mem_map_ringEquiv_iff e I _).mpr hx)
      (fun hy ↦ e.apply_symm_apply y ▸ (mem_map_ringEquiv_iff e I _).mpr hy)

private lemma mem_minimalPrimes_map_ringEquiv_iff (e : R ≃+* S) {𝔭 : Ideal R} :
    𝔭.map (e : R →+* S) ∈ minimalPrimes S ↔ 𝔭 ∈ minimalPrimes R := by
  let φ : Ideal R ≃o Ideal S := orderIsoIdealOfRingEquiv e
  simp only [minimalPrimes_eq_minimals, Set.mem_ofPred_eq, Minimal]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨(isPrime_map_ringEquiv_iff e).mp hp, fun q hq hqp ↦ ?_⟩,
    fun ⟨hp, hmin⟩ ↦ ⟨(isPrime_map_ringEquiv_iff e).mpr hp, fun q hq hqp ↦ ?_⟩⟩
  · exact φ.map_rel_iff.mp (hmin ((isPrime_map_ringEquiv_iff e).mpr hq) (φ.monotone hqp))
  · have hqp' : φ.symm q ≤ 𝔭 := by
      simpa only [φ.symm_apply_apply] using φ.symm.monotone (show q ≤ φ 𝔭 from hqp)
    have hle : 𝔭 ≤ φ.symm q := hmin ((isPrime_map_ringEquiv_iff e.symm).mpr hq) hqp'
    change φ 𝔭 ≤ q
    simpa only [φ.apply_symm_apply] using φ.monotone hle

private lemma idealClosure_map_ringEquiv_iff (e : R ≃+* S) {P : Ideal R → Prop}
    {Q : Ideal S → Prop} (hPQ : ∀ J : Ideal R, Q (J.map (e : R →+* S)) ↔ P J)
    (hQP : ∀ J : Ideal S, P (J.map (e.symm : S →+* R)) ↔ Q J) {I : Ideal R} :
    (∀ ⦃a b : S⦄, a ∈ I.map (e : R →+* S) → (∀ ⦃J : Ideal S⦄, Q J → a ∈ J → b ∈ J) →
      b ∈ I.map (e : R →+* S)) ↔
      (∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃J : Ideal R⦄, P J → a ∈ J → b ∈ J) → b ∈ I) := by
  refine ⟨fun h a b ha hP ↦ ?_, fun h a b ha hQ ↦ ?_⟩
  · rw [← mem_map_ringEquiv_iff e I b]
    refine h ((mem_map_ringEquiv_iff e I a).mpr ha) fun J hJ hea ↦ ?_
    have ha' : a ∈ J.map (e.symm : S →+* R) := by
      simpa only [e.symm_apply_apply] using (mem_map_ringEquiv_iff e.symm J (e a)).mpr hea
    have hb' : b ∈ J.map (e.symm : S →+* R) := hP ((hQP J).mpr hJ) ha'
    simpa only [e.symm_apply_apply] using (mem_map_ringEquiv_iff e.symm J (e b)).mp
      (by simpa only [e.symm_apply_apply] using hb')
  · rw [← e.apply_symm_apply b, mem_map_ringEquiv_iff e I]
    refine h (by rwa [← e.apply_symm_apply a, mem_map_ringEquiv_iff e I] at ha) fun J hJ hea ↦ ?_
    have ha' : a ∈ J.map (e : R →+* S) := by rwa [← e.apply_symm_apply a, mem_map_ringEquiv_iff e J]
    have hb' : b ∈ J.map (e : R →+* S) := hQ ((hPQ J).mpr hJ) ha'
    rwa [← e.apply_symm_apply b, mem_map_ringEquiv_iff e J] at hb'

/-- Ring isomorphisms preserve ring $z$-ideals. -/
theorem RingEquiv.isZIdeal_map_iff (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsZIdeal ↔ I.IsZIdeal :=
  idealClosure_map_ringEquiv_iff e (fun _ ↦ isMaximal_map_ringEquiv_iff e)
    (fun _ ↦ isMaximal_map_ringEquiv_iff e.symm)

/-- Ring isomorphisms preserve $z^\circ$-ideals. -/
theorem RingEquiv.isZZeroIdeal_map_iff (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsZZeroIdeal ↔ I.IsZZeroIdeal :=
  idealClosure_map_ringEquiv_iff e (fun _ ↦ mem_minimalPrimes_map_ringEquiv_iff e)
    (fun _ ↦ mem_minimalPrimes_map_ringEquiv_iff e.symm)

end RingEquivTransfer

section ZZeroWitnesses

/-- In $\mathbb{Z}$, the zero ideal `(⊥ : Ideal ℤ)` is a $z^\circ$-ideal. -/
theorem Int.isZZeroIdeal_bot : (⊥ : Ideal ℤ).IsZZeroIdeal :=
  Ideal.IsZZeroIdeal.of_mem_minimalPrimes
    ((IsDomain.minimalPrimes_eq_singleton_bot ℤ).symm ▸ Set.mem_singleton ⊥)

/-- In $\mathbb{Z}$, the principal maximal ideal `(2)` is not a $z^\circ$-ideal, since `2` is a
non-zero-divisor. -/
theorem Int.not_isZZeroIdeal_span_two : ¬ (Ideal.span {(2 : ℤ)}).IsZZeroIdeal := by
  intro hZ
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ := fun htop ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  obtain ⟨r, hr0, hr2⟩ :=
    hZ.subset_zeroDivisors_of_ne_top hne (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  omega

/-- In $\mathbb{Z}$, the principal ideal `(2)` is a ring $z$-ideal (witnessing strict separation
from `Ideal.IsZZeroIdeal`). -/
theorem Int.isZIdeal_span_two : (Ideal.span {(2 : ℤ)}).IsZIdeal :=
  (PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ))).isZIdeal

end ZZeroWitnesses

/-! ### 2. Gelfand Rings and Hausdorffness of `MaximalSpectrum` -/

section GelfandRings

namespace Ring

/-- A commutative ring `R` is a *Gelfand ring* (also called a *pm-ring*) if every prime ideal of
`R` is contained in a unique maximal ideal of `R`. -/
class IsGelfandRing (R : Type*) [CommRing R] : Prop where
  /-- Any two maximal ideals containing the same prime ideal coincide. -/
  unique_maximal_of_isPrime :
    ∀ ⦃P M₁ M₂ : Ideal R⦄, P.IsPrime → M₁.IsMaximal → M₂.IsMaximal → P ≤ M₁ → P ≤ M₂ → M₁ = M₂

variable {R : Type*} [CommRing R]

/-- Equivalence characterization of `Ring.IsGelfandRing`. -/
@[grind =]
theorem isGelfandRing_iff :
    IsGelfandRing R ↔
      ∀ ⦃P M₁ M₂ : Ideal R⦄,
        P.IsPrime → M₁.IsMaximal → M₂.IsMaximal → P ≤ M₁ → P ≤ M₂ → M₁ = M₂ :=
  ⟨fun h ↦ h.unique_maximal_of_isPrime, fun h ↦ ⟨h⟩⟩

/-- In a Gelfand ring, every prime ideal is contained in a unique maximal ideal. -/
theorem IsGelfandRing.existsUnique_maximal_of_isPrime [IsGelfandRing R] {P : Ideal R}
    (hP : P.IsPrime) : ∃! M : Ideal R, M.IsMaximal ∧ P ≤ M := by
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  exact ⟨M, ⟨hM, hPM⟩, fun _ ⟨hM', hPM'⟩ ↦
    IsGelfandRing.unique_maximal_of_isPrime hP hM' hM hPM' hPM⟩

/-- A commutative ring `R` is a Gelfand ring iff every prime ideal is contained in a unique
maximal ideal. -/
theorem isGelfandRing_iff_existsUnique_maximal :
    IsGelfandRing R ↔ ∀ ⦃P : Ideal R⦄, P.IsPrime → ∃! M : Ideal R, M.IsMaximal ∧ P ≤ M :=
  ⟨fun _ _ hP ↦ IsGelfandRing.existsUnique_maximal_of_isPrime hP,
    fun h ↦ ⟨fun _ M₁ M₂ hP hM₁ hM₂ h₁ h₂ ↦ by
      obtain ⟨_, _, huniq⟩ := h hP
      exact (huniq M₁ ⟨hM₁, h₁⟩).trans (huniq M₂ ⟨hM₂, h₂⟩).symm⟩⟩

variable (R) in
/-- Every local commutative ring is a Gelfand ring. -/
theorem IsGelfandRing.of_isLocalRing [IsLocalRing R] : IsGelfandRing R :=
  ⟨fun _ _ _ _ hM₁ hM₂ _ _ ↦
    (IsLocalRing.eq_maximalIdeal hM₁).trans (IsLocalRing.eq_maximalIdeal hM₂).symm⟩

variable (R) in
/-- Every commutative ring of Krull dimension at most `0` is a Gelfand ring. -/
theorem IsGelfandRing.of_krullDimLE_zero [KrullDimLE 0 R] : IsGelfandRing R :=
  ⟨fun _ _ _ hP hM₁ hM₂ h₁ h₂ ↦
    (hP.isMaximal'.eq_of_le hM₁.ne_top h₁).symm.trans (hP.isMaximal'.eq_of_le hM₂.ne_top h₂)⟩

/-- Every field is a Gelfand ring. -/
instance IsGelfandRing.of_field (K : Type*) [Field K] : IsGelfandRing K :=
  IsGelfandRing.of_isLocalRing K

/-- In a Gelfand ring `R`, any two distinct maximal ideals `M₁ ≠ M₂` are separated by elements
`a ∉ M₁` and `b ∉ M₂` with `a * b = 0`. -/
theorem IsGelfandRing.exists_mul_eq_zero_of_ne_maximal [IsGelfandRing R] {M₁ M₂ : Ideal R}
    (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (hne : M₁ ≠ M₂) :
    ∃ a b : R, a ∉ M₁ ∧ b ∉ M₂ ∧ a * b = 0 := by
  have h1₁ : (1 : R) ∉ M₁ := M₁.ne_top_iff_one.mp hM₁.ne_top
  have h1₂ : (1 : R) ∉ M₂ := M₂.ne_top_iff_one.mp hM₂.ne_top
  let S : Submonoid R :=
    { carrier := {x : R | ∃ a ∉ M₁, ∃ b ∉ M₂, x = a * b}
      one_mem' := ⟨1, h1₁, 1, h1₂, (one_mul 1).symm⟩
      mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, hx⟩ ⟨a₂, ha₂, b₂, hb₂, hy⟩ ↦
        ⟨a₁ * a₂, fun h ↦ (hM₁.isPrime.mem_or_mem h).elim ha₁ ha₂,
          b₁ * b₂, fun h ↦ (hM₂.isPrime.mem_or_mem h).elim hb₁ hb₂,
          by rw [hx, hy]; ring⟩ }
  have hzero : (0 : R) ∈ S := by
    by_contra h0
    have hdisj : Disjoint ((⊥ : Ideal R) : Set R) S :=
      Set.disjoint_left.mpr fun x hx hxS ↦ h0 (Ideal.mem_bot.mp hx ▸ hxS)
    obtain ⟨P, hP_prime, _, hPS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdisj
    have hPM₁ : P ≤ M₁ := fun x hxP ↦ by
      by_contra hxM₁; exact Set.disjoint_left.mp hPS hxP ⟨x, hxM₁, 1, h1₂, (mul_one x).symm⟩
    have hPM₂ : P ≤ M₂ := fun x hxP ↦ by
      by_contra hxM₂; exact Set.disjoint_left.mp hPS hxP ⟨1, h1₁, x, hxM₂, (one_mul x).symm⟩
    exact hne (IsGelfandRing.unique_maximal_of_isPrime hP_prime hM₁ hM₂ hPM₁ hPM₂)
  obtain ⟨a, ha, b, hb, hab⟩ := hzero
  exact ⟨a, b, ha, hb, hab.symm⟩

end Ring

private lemma isGelfandRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (hA : Ring.IsGelfandRing A) : Ring.IsGelfandRing B :=
  ⟨fun _ _ _ hP hM₁ hM₂ h₁ h₂ ↦ (orderIsoIdealOfRingEquiv φ).symm.injective <|
    hA.unique_maximal_of_isPrime ((isPrime_map_ringEquiv_iff φ.symm).mpr hP)
      ((isMaximal_map_ringEquiv_iff φ.symm).mpr hM₁)
      ((isMaximal_map_ringEquiv_iff φ.symm).mpr hM₂)
      (Ideal.map_mono h₁) (Ideal.map_mono h₂)⟩

/-- Ring isomorphisms preserve the Gelfand ring property. -/
theorem RingEquiv.isGelfandRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsGelfandRing R ↔ Ring.IsGelfandRing S :=
  ⟨isGelfandRing_of_ringEquiv e, isGelfandRing_of_ringEquiv e.symm⟩

/-- The maximal spectrum `MaximalSpectrum R` of any commutative Gelfand ring `R` is Hausdorff
(`T2Space`). -/
theorem MaximalSpectrum.t2Space_of_isGelfandRing (R : Type*) [CommRing R]
    [Ring.IsGelfandRing R] : T2Space (MaximalSpectrum R) := by
  refine ⟨fun m₁ m₂ hne ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Ring.IsGelfandRing.exists_mul_eq_zero_of_ne_maximal
    m₁.isMaximal m₂.isMaximal fun h ↦ hne (MaximalSpectrum.ext h)
  refine ⟨(MaximalSpectrum.basicOpen a : Set (MaximalSpectrum R)),
    (MaximalSpectrum.basicOpen b : Set (MaximalSpectrum R)),
    (MaximalSpectrum.basicOpen a).isOpen, (MaximalSpectrum.basicOpen b).isOpen,
    (MaximalSpectrum.mem_basicOpen a m₁).mpr ha, (MaximalSpectrum.mem_basicOpen b m₂).mpr hb,
    Set.disjoint_left.mpr fun m hma hmb ↦ ?_⟩
  have hmem : m ∈ MaximalSpectrum.basicOpen (a * b) := by
    rw [MaximalSpectrum.basicOpen_mul]; exact ⟨hma, hmb⟩
  rw [hab, MaximalSpectrum.basicOpen_zero] at hmem
  exact hmem

/-- The ring of integers $\mathbb{Z}$ is not a Gelfand ring, because `(0)` is prime and contained
in both `(2)` and `(3)`. -/
theorem Int.not_isGelfandRing : ¬ Ring.IsGelfandRing ℤ := by
  intro hG
  have h2 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ))
  have h3 : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (3 : ℤ))
  have heq : Ideal.span {(2 : ℤ)} = Ideal.span {(3 : ℤ)} :=
    hG.unique_maximal_of_isPrime inferInstance h2 h3 bot_le bot_le
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (heq ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ)) : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)})
  omega

end GelfandRings

/-! ### 3. Two-Sided Noetherian and Artinian Conditions on Possibly Non-Unital Rings -/

section TwoSidedChainConditions

namespace Ring

section NonUnital

variable {R : Type*} [NonUnitalNonAssocRing R]

variable (R) in
/-- A possibly non-unital, possibly non-associative ring `R` is *two-sided Noetherian* if its
lattice `TwoSidedIdeal R` satisfies the ascending chain condition (`WellFoundedGT`). -/
class IsTwoSidedNoetherian : Prop where
  /-- The ascending chain condition on `TwoSidedIdeal R`. -/
  wellFoundedGT : WellFoundedGT (TwoSidedIdeal R)

/-- Equivalence characterization of `Ring.IsTwoSidedNoetherian`. -/
@[grind =]
theorem isTwoSidedNoetherian_iff : IsTwoSidedNoetherian R ↔ WellFoundedGT (TwoSidedIdeal R) :=
  ⟨fun h ↦ h.wellFoundedGT, fun h ↦ ⟨h⟩⟩

/-- Ascending-chain stabilization characterization of `Ring.IsTwoSidedNoetherian`. -/
theorem isTwoSidedNoetherian_iff_monotone_stabilizes :
    IsTwoSidedNoetherian R ↔
      ∀ f : ℕ → TwoSidedIdeal R, Monotone f → ∃ n : ℕ, ∀ m : ℕ, n ≤ m → f n = f m := by
  rw [isTwoSidedNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h f ↦ h f f.monotone⟩

variable (R) in
/-- A possibly non-unital, possibly non-associative ring `R` is *two-sided Artinian* if its
lattice `TwoSidedIdeal R` satisfies the descending chain condition (`WellFoundedLT`). -/
class IsTwoSidedArtinian : Prop where
  /-- The descending chain condition on `TwoSidedIdeal R`. -/
  wellFoundedLT : WellFoundedLT (TwoSidedIdeal R)

/-- Equivalence characterization of `Ring.IsTwoSidedArtinian`. -/
@[grind =]
theorem isTwoSidedArtinian_iff : IsTwoSidedArtinian R ↔ WellFoundedLT (TwoSidedIdeal R) :=
  ⟨fun h ↦ h.wellFoundedLT, fun h ↦ ⟨h⟩⟩

/-- Descending-chain stabilization characterization of `Ring.IsTwoSidedArtinian`. -/
theorem isTwoSidedArtinian_iff_antitone_stabilizes :
    IsTwoSidedArtinian R ↔
      ∀ f : ℕ → TwoSidedIdeal R, Antitone f → ∃ n : ℕ, ∀ m : ℕ, n ≤ m → f n = f m := by
  rw [isTwoSidedArtinian_iff]
  have hdual : WellFoundedLT (TwoSidedIdeal R) ↔ WellFoundedGT (TwoSidedIdeal R)ᵒᵈ :=
    ⟨fun _ ↦ inferInstance, fun _ ↦
      StrictAnti.wellFoundedLT (f := (OrderDual.toDual : TwoSidedIdeal R → _)) fun _ _ h ↦ h⟩
  rw [hdual, wellFoundedGT_iff_monotone_chain_condition]
  refine ⟨fun h f hf ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h ⟨OrderDual.toDual ∘ f, fun _ _ hab ↦ hf hab⟩
    exact ⟨n, fun m hnm ↦ congrArg OrderDual.ofDual (hn m hnm)⟩
  · obtain ⟨n, hn⟩ := h (OrderDual.ofDual ∘ f) (fun _ _ hab ↦ f.monotone hab)
    exact ⟨n, fun m hnm ↦ congrArg OrderDual.toDual (hn m hnm)⟩

/-- Any ring with finitely many two-sided ideals is two-sided Noetherian. -/
theorem IsTwoSidedNoetherian.of_finite_twoSidedIdeal [Finite (TwoSidedIdeal R)] :
    IsTwoSidedNoetherian R := ⟨inferInstance⟩

/-- Any ring with finitely many two-sided ideals is two-sided Artinian. -/
theorem IsTwoSidedArtinian.of_finite_twoSidedIdeal [Finite (TwoSidedIdeal R)] :
    IsTwoSidedArtinian R := ⟨inferInstance⟩

end NonUnital

/-- A commutative ring is two-sided Noetherian if and only if it is `IsNoetherianRing`. -/
theorem isTwoSidedNoetherian_iff_isNoetherianRing {R : Type*} [CommRing R] :
    IsTwoSidedNoetherian R ↔ IsNoetherianRing R := by
  rw [isTwoSidedNoetherian_iff, isNoetherianRing_iff, isNoetherian_iff]
  exact ⟨fun _ ↦ (TwoSidedIdeal.orderIsoIdeal (R := R)).symm.strictMono.wellFoundedGT,
    fun _ ↦ (TwoSidedIdeal.orderIsoIdeal (R := R)).strictMono.wellFoundedGT⟩

/-- A commutative ring is two-sided Artinian if and only if it is `IsArtinianRing`. -/
theorem isTwoSidedArtinian_iff_isArtinianRing {R : Type*} [CommRing R] :
    IsTwoSidedArtinian R ↔ IsArtinianRing R := by
  rw [isTwoSidedArtinian_iff, isArtinianRing_iff]
  exact ⟨fun _ ↦ (TwoSidedIdeal.orderIsoIdeal (R := R)).symm.strictMono.wellFoundedLT,
    fun _ ↦ (TwoSidedIdeal.orderIsoIdeal (R := R)).strictMono.wellFoundedLT⟩

end Ring

/-- Non-unital ring isomorphisms preserve `Ring.IsTwoSidedNoetherian`. -/
theorem RingEquiv.isTwoSidedNoetherian_iff {R S : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] (e : R ≃+* S) :
    Ring.IsTwoSidedNoetherian R ↔ Ring.IsTwoSidedNoetherian S := by
  rw [Ring.isTwoSidedNoetherian_iff, Ring.isTwoSidedNoetherian_iff]
  exact ⟨fun _ ↦ e.mapTwoSidedIdeal.symm.strictMono.wellFoundedGT,
    fun _ ↦ e.mapTwoSidedIdeal.strictMono.wellFoundedGT⟩

/-- Non-unital ring isomorphisms preserve `Ring.IsTwoSidedArtinian`. -/
theorem RingEquiv.isTwoSidedArtinian_iff {R S : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] (e : R ≃+* S) :
    Ring.IsTwoSidedArtinian R ↔ Ring.IsTwoSidedArtinian S := by
  rw [Ring.isTwoSidedArtinian_iff, Ring.isTwoSidedArtinian_iff]
  exact ⟨fun _ ↦ e.mapTwoSidedIdeal.symm.strictMono.wellFoundedLT,
    fun _ ↦ e.mapTwoSidedIdeal.strictMono.wellFoundedLT⟩

/-- The ring of integers $\mathbb{Z}$ is two-sided Noetherian. -/
theorem Int.isTwoSidedNoetherian : Ring.IsTwoSidedNoetherian ℤ :=
  Ring.isTwoSidedNoetherian_iff_isNoetherianRing.mpr inferInstance

/-- The ring of integers $\mathbb{Z}$ is not two-sided Artinian. -/
theorem Int.not_isTwoSidedArtinian : ¬ Ring.IsTwoSidedArtinian ℤ := by
  rw [Ring.isTwoSidedArtinian_iff_antitone_stabilizes]
  push Not
  refine ⟨fun n ↦ TwoSidedIdeal.fromIdeal (Ideal.span {(2 : ℤ) ^ n}), fun _ _ hmn ↦
    TwoSidedIdeal.fromIdeal.monotone
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (2 : ℤ) hmn)),
    fun n ↦ ⟨n + 1, Nat.le_succ n, fun heq ↦ ?_⟩⟩
  dsimp only at heq
  have hmem : (2 : ℤ) ^ n ∈ Ideal.span {(2 : ℤ) ^ (n + 1)} := by
    have h1 : (2 : ℤ) ^ n ∈ TwoSidedIdeal.fromIdeal (Ideal.span {(2 : ℤ) ^ n}) :=
      TwoSidedIdeal.gc.le_u_l _ (Ideal.subset_span (Set.mem_singleton _))
    rw [heq] at h1
    exact TwoSidedIdeal.orderIsoIdeal.right_inv (Ideal.span {(2 : ℤ) ^ (n + 1)}) ▸
      (TwoSidedIdeal.mem_asIdeal (I := TwoSidedIdeal.fromIdeal _)).mpr h1
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 : (1 : ℤ) = 2 * k := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0) <| by
    calc (2 : ℤ) ^ n * 1 = (2 : ℤ) ^ n := mul_one _
      _ = (2 : ℤ) ^ (n + 1) * k := hk
      _ = (2 : ℤ) ^ n * (2 * k) := by rw [pow_succ]; ring
  omega

/-- The field of rational numbers $\mathbb{Q}$ is two-sided Artinian. -/
theorem Rat.isTwoSidedArtinian : Ring.IsTwoSidedArtinian ℚ :=
  Ring.isTwoSidedArtinian_iff_isArtinianRing.mpr inferInstance

/-- The infinite product $\mathbb{N} \to \mathbb{Q}$ is not two-sided Noetherian. -/
theorem Ring.not_isTwoSidedNoetherian_nat_fun_rat : ¬ Ring.IsTwoSidedNoetherian (ℕ → ℚ) := by
  rw [Ring.isTwoSidedNoetherian_iff_monotone_stabilizes]
  push Not
  let J : ℕ → Ideal (ℕ → ℚ) := fun n ↦
    { carrier := {f : ℕ → ℚ | ∀ k, n ≤ k → f k = 0}
      add_mem' := fun {f g} hf hg k hk ↦ by simp [hf k hk, hg k hk]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {f} hf k hk ↦ by simp [hf k hk] }
  refine ⟨fun n ↦ TwoSidedIdeal.fromIdeal (J n), fun _ _ hmn ↦
    TwoSidedIdeal.fromIdeal.monotone fun f hf k hk ↦ hf k (hmn.trans hk),
    fun n ↦ ⟨n + 1, Nat.le_succ n, fun heq ↦ ?_⟩⟩
  dsimp only at heq
  let δ : ℕ → ℚ := fun k ↦ if k = n then 1 else 0
  have hδ_ts : δ ∈ TwoSidedIdeal.fromIdeal (J (n + 1)) :=
    TwoSidedIdeal.gc.le_u_l _ fun k hk ↦ by simp [δ, show k ≠ n by omega]
  rw [← heq] at hδ_ts
  have hδ_n : δ ∈ J n :=
    TwoSidedIdeal.orderIsoIdeal.right_inv (J n) ▸
      (TwoSidedIdeal.mem_asIdeal (I := TwoSidedIdeal.fromIdeal (J n))).mpr hδ_ts
  have h0 : δ n = 0 := hδ_n n le_rfl
  simp [δ] at h0

end TwoSidedChainConditions

/-! ### 4. Ideal Cardinality and Chain Conditions on Finite Products -/

section FiniteProducts

/-- A finite direct product of semirings each having finitely many ideals has finitely many
ideals. -/
theorem Ideal.finite_pi_of_finite {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, Finite (Ideal (R i))] : Finite (Ideal (∀ i, R i)) :=
  Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv

section DivisionSemiringPi

variable {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, DivisionSemiring (K i)]

/-- Explicit bijection between ideals of a finite product of division semirings and functions
`ι → Fin 2`, sending each coordinate ideal `⊥` to `0` and `⊤` to `1`. -/
noncomputable def Ideal.piEquivPiFinTwo : Ideal (∀ i, K i) ≃ (ι → Fin 2) :=
  Ideal.piOrderIso.toEquiv.trans (Equiv.piCongrRight fun i ↦ Ideal.equivFinTwo (K i))

lemma Ideal.piEquivPiFinTwo_def :
    Ideal.piEquivPiFinTwo (ι := ι) (K := K) =
      Ideal.piOrderIso.toEquiv.trans (Equiv.piCongrRight fun i ↦ Ideal.equivFinTwo (K i)) := rfl

@[simp, grind =]
theorem Ideal.piEquivPiFinTwo_apply (I : Ideal (∀ i, K i)) (i : ι) :
    Ideal.piEquivPiFinTwo I i = Ideal.equivFinTwo (K i) (Ideal.piOrderIso I i) := rfl

@[simp, grind =]
theorem Ideal.piEquivPiFinTwo_symm_apply (f : ι → Fin 2) :
    (Ideal.piEquivPiFinTwo (ι := ι) (K := K)).symm f =
      Ideal.pi (fun i ↦ (Ideal.equivFinTwo (K i)).symm (f i)) := rfl

/-- The number of ideals in a finite direct product `∀ i, K i` of division semirings is
$2^{|\iota|}$. -/
theorem Ideal.natCard_pi_divisionSemiring :
    Nat.card (Ideal (∀ i, K i)) = 2 ^ Nat.card ι := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_congr (Ideal.piEquivPiFinTwo (ι := ι) (K := K)), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end DivisionSemiringPi

/-- Hungerford's ideal-count formula: for a finite index type `ι` and division semiring `K`
(in particular, a field), `ι → K` has exactly $2^{|\iota|}$ ideals. -/
theorem Ideal.card_pi_field {ι K : Type*} [Fintype ι] [DivisionSemiring K]
    [Fintype (Ideal (ι → K))] : Fintype.card (Ideal (ι → K)) = 2 ^ Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Ideal.natCard_pi_divisionSemiring (ι := ι) (K := fun _ ↦ K)

/-- Any finite direct product `ι → K` of copies of a division semiring (in particular, a field)
is a Noetherian ring. -/
theorem Finite.isNoetherianRing_pi_field {ι K : Type*} [Finite ι] [DivisionSemiring K] :
    IsNoetherianRing (ι → K) := by
  have : Finite (Ideal (ι → K)) := Ideal.finite_pi_of_finite
  exact isNoetherianRing_iff.mpr (isNoetherian_iff.mpr inferInstance)

/-- Any finite direct product `ι → K` of copies of a division semiring (in particular, a field)
is an Artinian ring. -/
theorem Finite.isArtinianRing_pi_field {ι K : Type*} [Finite ι] [DivisionSemiring K] :
    IsArtinianRing (ι → K) := by
  have : Finite (Ideal (ι → K)) := Ideal.finite_pi_of_finite
  exact isArtinianRing_iff.mpr inferInstance

/-- Any finite direct product `ι → K` of copies of a field is two-sided Noetherian. -/
theorem Ring.isTwoSidedNoetherian_pi_field {ι K : Type*} [Finite ι] [Field K] :
    Ring.IsTwoSidedNoetherian (ι → K) :=
  Ring.isTwoSidedNoetherian_iff_isNoetherianRing.mpr Finite.isNoetherianRing_pi_field

/-- Any finite direct product `ι → K` of copies of a field is two-sided Artinian. -/
theorem Ring.isTwoSidedArtinian_pi_field {ι K : Type*} [Finite ι] [Field K] :
    Ring.IsTwoSidedArtinian (ι → K) :=
  Ring.isTwoSidedArtinian_iff_isArtinianRing.mpr Finite.isArtinianRing_pi_field

end FiniteProducts
