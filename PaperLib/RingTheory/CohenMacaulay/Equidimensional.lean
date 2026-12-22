module

public import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions

import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Equidimensionality and Product Decomposition of Cohen–Macaulay Affine Algebras

This file defines equidimensionality of commutative rings (`Ring.IsEquidimensional`), connects it
to `TauCeti.IsPureDimensional` on `PrimeSpectrum`, proves that every connected Cohen–Macaulay
finitely generated algebra over a field is equidimensional with constant maximal-ideal height, and
establishes the finite product decomposition of every Cohen–Macaulay affine `k`-algebra into
nontrivial equidimensional connected Cohen–Macaulay affine `k`-algebras.

## Main declarations

* `Ring.IsEquidimensional`: a commutative ring `R` is equidimensional if every minimal prime
  `p ∈ minimalPrimes R` satisfies `ringKrullDim (R ⧸ p) = ringKrullDim R`.
* `Ring.isEquidimensional_def`, `Ring.isEquidimensional_iff`,
  `RingEquiv.isEquidimensional_iff`, `Ring.isEquidimensional_of_isDomain`,
  `Ring.isPureDimensional_primeSpectrum_iff_isEquidimensional`.
* `Ring.isEquidimensional_of_isCohenMacaulay_of_isLocalRing`: every Cohen–Macaulay local ring is
  equidimensional.
* `Ring.exists_dim_of_isCohenMacaulay_of_connectedSpace`,
  `Ring.isEquidimensional_of_isCohenMacaulay_of_connectedSpace`: a connected Cohen–Macaulay
  finitely generated `k`-algebra is equidimensional, pure-dimensional of some finite dimension
  `d : ℕ`, and all its maximal ideals have height `d`.
* `Ring.exists_equidimensional_quotient_prod_algEquiv_of_isCohenMacaulay`,
  `Ring.exists_equidimensional_prod_algEquiv_of_isCohenMacaulay`,
  `Ring.cohenMacaulay_prod_and_affine_decomposition`: binary product permanence and finite
  equidimensional product decomposition for Cohen–Macaulay affine `k`-algebras.
* `Ring.isCohenMacaulay_and_isEquidimensional_polynomial_rat`,
  `Ring.isCohenMacaulay_and_not_isEquidimensional_polynomial_rat_prod_rat`: nontrivial positive and
  negative witnesses.
-/

public section

universe u v

namespace Ring

/-! ### Equidimensional commutative rings -/

/-- A commutative ring `R` is *equidimensional* if every minimal prime `p` of `R` satisfies
`ringKrullDim (R ⧸ p) = ringKrullDim R`. -/
@[expose]
def IsEquidimensional (R : Type*) [CommRing R] : Prop :=
  ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = ringKrullDim R

/-- Definitional unfolding of `Ring.IsEquidimensional`. -/
theorem isEquidimensional_def (R : Type*) [CommRing R] :
    IsEquidimensional R ↔ ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = ringKrullDim R :=
  Iff.rfl

/-- Characterization of `Ring.IsEquidimensional` via the Krull dimension of quotients by minimal
primes. -/
@[grind =]
theorem isEquidimensional_iff {R : Type*} [CommRing R] :
    IsEquidimensional R ↔ ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = ringKrullDim R :=
  Iff.rfl

/-- Every integral domain is equidimensional. -/
theorem isEquidimensional_of_isDomain (R : Type*) [CommRing R] [IsDomain R] :
    IsEquidimensional R := by
  intro p hp
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
  subst hp
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)

/-- Equidimensionality is preserved by ring isomorphisms. -/
theorem isEquidimensional_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsEquidimensional R) : IsEquidimensional S := by
  intro q hq
  let p : Ideal R := q.comap e.toRingHom
  have hqp : p.map e.toRingHom = q := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨e.symm x, by change e (e.symm x) ∈ q; simpa using hx, e.apply_symm_apply x⟩
  have hp : p ∈ minimalPrimes R := by
    refine ⟨⟨hq.1.1.comap e.toRingHom, bot_le⟩, fun r ⟨hr, _⟩ hrp ↦ ?_⟩
    have hr_map : (r.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
    have hle : r.map e.toRingHom ≤ q := hqp ▸ Ideal.map_mono hrp
    have hqle : q ≤ r.map e.toRingHom := hq.2 ⟨hr_map, bot_le⟩ hle
    intro x hx
    have hx' : e x ∈ r.map e.toRingHom := hqle hx
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    exact e.injective hyx ▸ hy
  have eQuot : R ⧸ p ≃+* S ⧸ q := Ideal.quotientEquiv p q e hqp.symm
  rw [← ringKrullDim_eq_of_ringEquiv eQuot, hR p hp, ringKrullDim_eq_of_ringEquiv e]

/-- Equidimensionality is invariant under ring isomorphisms. -/
theorem _root_.RingEquiv.isEquidimensional_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsEquidimensional R ↔ IsEquidimensional S :=
  ⟨isEquidimensional_of_ringEquiv e, isEquidimensional_of_ringEquiv e.symm⟩

/-- For a nontrivial ring `R` and `d : ℕ`, `PrimeSpectrum R` is pure-dimensional of dimension `d`
if and only if `R` is equidimensional and `ringKrullDim R = d`. -/
theorem isPureDimensional_primeSpectrum_iff_isEquidimensional {R : Type*} [CommRing R]
    [Nontrivial R] {d : ℕ} :
    TauCeti.IsPureDimensional d (PrimeSpectrum R) ↔
      IsEquidimensional R ∧ ringKrullDim R = d := by
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]
  constructor
  · intro h
    obtain ⟨p₀, hp₀⟩ : (minimalPrimes R).Nonempty := by
      obtain ⟨m, _⟩ := Ideal.exists_maximal R
      obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
      exact ⟨p, hp⟩
    have hdim : ringKrullDim R = d := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun l ↦ ?_
        obtain ⟨p, hp, hpl⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
        let l' : LTSeries (PrimeSpectrum.zeroLocus (p : Set R)) :=
          ⟨l.length,
            fun i ↦ ⟨l i, hpl.trans (LTSeries.head_le l i)⟩,
            fun i ↦ l.step i⟩
        calc
          (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := rfl
          _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) :=
            Order.LTSeries.length_le_krullDim l'
          _ = ringKrullDim (R ⧸ p) := (ringKrullDim_quotient p).symm
          _ = d := h p hp
      · rw [← h p₀ hp₀]
        exact ringKrullDim_quotient_le p₀
    exact ⟨fun p hp ↦ (h p hp).trans hdim.symm, hdim⟩
  · rintro ⟨heq, hdim⟩ p hp
    exact (heq p hp).trans hdim

/-! ### Cohen–Macaulay local rings and connected affine algebras are equidimensional -/

/-- Every Cohen–Macaulay local ring is equidimensional. -/
theorem isEquidimensional_of_isCohenMacaulay_of_isLocalRing (R : Type*) [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] : IsEquidimensional R := by
  intro p hp
  have : p.IsPrime := hp.1.1
  have hcm : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have h := hcm.height_add_ringKrullDim_quotient p
  have hht : p.height = 0 := Ideal.height_eq_zero_iff.2 hp
  rw [hht] at h
  simpa using h

section ConnectedAffineCM

private lemma isLocalization_quotient_localization_atPrime {R : Type*} [CommRing R]
    (p m : Ideal R) [m.IsPrime] (hpm : p ≤ m) :
    let Rₘ := Localization.AtPrime m
    let Q := p.map (algebraMap R Rₘ)
    let M := m.map (Ideal.Quotient.mk p)
    have : M.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpm
    let f : R ⧸ p →+* Rₘ ⧸ Q :=
      Ideal.quotientMap Q (algebraMap R Rₘ) Ideal.le_comap_map
    let _ : Algebra (R ⧸ p) (Rₘ ⧸ Q) := f.toAlgebra
    IsLocalization.AtPrime (Rₘ ⧸ Q) M := by
  intro Rₘ Q M hM f _
  have hcomapM : M.comap (Ideal.Quotient.mk p) = m := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hpm]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have ha : a ∈ m.primeCompl := fun ham ↦ hu (Ideal.mem_map_of_mem _ ham)
    have hunit : IsUnit (algebraMap R Rₘ a) := IsLocalization.map_units Rₘ ⟨a, ha⟩
    change IsUnit (Ideal.Quotient.mk Q (algebraMap R Rₘ a))
    exact hunit.map (Ideal.Quotient.mk Q)
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hy⟩ := IsLocalization.surj m.primeCompl y
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p a, ⟨Ideal.Quotient.mk p s, hsM⟩⟩, ?_⟩
    change Ideal.Quotient.mk Q y * Ideal.Quotient.mk Q (algebraMap R Rₘ s) =
      Ideal.Quotient.mk Q (algebraMap R Rₘ a)
    rw [← map_mul, hy]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk Q (algebraMap R Rₘ a) = Ideal.Quotient.mk Q (algebraMap R Rₘ b) at hxy
    rw [Ideal.Quotient.eq, ← map_sub,
      IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Rₘ] at hxy
    obtain ⟨s, hs, hsa⟩ := hxy
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p s, hsM⟩, ?_⟩
    change Ideal.Quotient.mk p s * Ideal.Quotient.mk p a =
      Ideal.Quotient.mk p s * Ideal.Quotient.mk p b
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
    exact hsa

private lemma ringKrullDim_quotient_eq_height_of_le_maximal (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (m : Ideal R) [m.IsMaximal] (hpm : p ≤ m) :
    ringKrullDim (R ⧸ p) = (m.height : WithBot ℕ∞) := by
  have : p.IsPrime := hp.1.1
  let Rₘ := Localization.AtPrime m
  let Q : Ideal Rₘ := p.map (algebraMap R Rₘ)
  have hdisj : Disjoint (m.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hpm hxp)
  have hQprime : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rₘ p inferInstance hdisj
  have hQmin : Q ∈ minimalPrimes Rₘ := by
    refine ⟨⟨hQprime, bot_le⟩, fun P ⟨hP, _⟩ hPQ ↦ ?_⟩
    let P₀ : Ideal R := P.comap (algebraMap R Rₘ)
    have hP₀ : P₀.IsPrime := hP.comap (algebraMap R Rₘ)
    have hP₀p : P₀ ≤ p := by
      calc P₀ ≤ Q.comap (algebraMap R Rₘ) := Ideal.comap_mono hPQ
        _ = p := by
          rw [← Ideal.under_def]
          exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ inferInstance hdisj
    have hpP₀ : p ≤ P₀ := hp.2 ⟨hP₀, bot_le⟩ hP₀p
    calc Q = p.map (algebraMap R Rₘ) := rfl
      _ ≤ P₀.map (algebraMap R Rₘ) := Ideal.map_mono hpP₀
      _ = P := IsLocalization.map_under m.primeCompl Rₘ P
  have hcmₘ : Module.IsCohenMacaulay Rₘ Rₘ :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization m
  have hdim_cm : ringKrullDim (Rₘ ⧸ Q) = (m.height : WithBot ℕ∞) := by
    have h := hcmₘ.height_add_ringKrullDim_quotient Q
    rw [Ideal.height_eq_zero_iff.2 hQmin, WithBot.coe_zero, zero_add,
      IsLocalization.AtPrime.ringKrullDim_eq_height m Rₘ] at h
    exact h
  let M : Ideal (R ⧸ p) := m.map (Ideal.Quotient.mk p)
  have hMmax : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := DoubleQuot.quotQuotEquivQuotOfLE hpm
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    exact e.toMulEquiv.isField (Field.toIsField (R ⧸ m))
  have hloc := isLocalization_quotient_localization_atPrime p m hpm
  let f : R ⧸ p →+* Rₘ ⧸ Q := Ideal.quotientMap Q (algebraMap R Rₘ) Ideal.le_comap_map
  let _ : Algebra (R ⧸ p) (Rₘ ⧸ Q) := f.toAlgebra
  have hdim_loc : ringKrullDim (Rₘ ⧸ Q) = (M.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Rₘ ⧸ Q)
  have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
  have : IrreducibleSpace (PrimeSpectrum (R ⧸ p)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hdim_ft : (M.height : WithBot ℕ∞) = ringKrullDim (R ⧸ p) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal k M
  rw [← hdim_ft, ← hdim_loc, hdim_cm]

/-- A connected Cohen–Macaulay finitely generated algebra over a field `k` has a finite constant
dimension `d : ℕ` equal to `dim R`, `dim (R ⧸ p)` for every minimal prime `p`, and `ht m` for every
maximal ideal `m`; in particular `Spec R` is pure-dimensional of dimension `d`. -/
theorem exists_dim_of_isCohenMacaulay_of_connectedSpace (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R]
    [ConnectedSpace (PrimeSpectrum R)] :
    ∃ d : ℕ,
      ringKrullDim R = d ∧
      (∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = d) ∧
      (∀ (m : Ideal R) [m.IsMaximal], (m.height : WithBot ℕ∞) = d) ∧
      TauCeti.IsPureDimensional d (PrimeSpectrum R) := by
  have hnt : Nontrivial R := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exfalso
      exact P.isPrime.ne_top (Subsingleton.elim _ _)
    · exact hnt
  have hidemp : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
    TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp inferInstance
  obtain ⟨m₀, _⟩ := Ideal.exists_maximal R
  obtain ⟨p₀, hp₀, _⟩ := Ideal.exists_minimalPrimes_le (J := m₀) bot_le
  have h_all_eq : ∀ q ∈ minimalPrimes R, ringKrullDim (R ⧸ q) = ringKrullDim (R ⧸ p₀) := by
    let A : Set (Ideal R) := { p ∈ minimalPrimes R | ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ p₀) }
    let B : Set (Ideal R) := { p ∈ minimalPrimes R | ringKrullDim (R ⧸ p) ≠ ringKrullDim (R ⧸ p₀) }
    let U : Set (PrimeSpectrum R) := ⋃ p ∈ A, PrimeSpectrum.zeroLocus (p : Set R)
    let V : Set (PrimeSpectrum R) := ⋃ p ∈ B, PrimeSpectrum.zeroLocus (p : Set R)
    have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hU_closed : IsClosed U :=
      (hfin.subset fun _ (h : _ ∈ A) ↦ h.1).isClosed_biUnion fun _ _ ↦
        PrimeSpectrum.isClosed_zeroLocus _
    have hV_closed : IsClosed V :=
      (hfin.subset fun _ (h : _ ∈ B) ↦ h.1).isClosed_biUnion fun _ _ ↦
        PrimeSpectrum.isClosed_zeroLocus _
    have hcov : U ∪ V = Set.univ := by
      ext P
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨p, hp_min, hpP⟩ := Ideal.exists_minimalPrimes_le (J := P.asIdeal) bot_le
      by_cases hdim : ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ p₀)
      · exact Or.inl (Set.mem_biUnion ⟨hp_min, hdim⟩ hpP)
      · exact Or.inr (Set.mem_biUnion ⟨hp_min, hdim⟩ hpP)
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro P hPU hPV
      obtain ⟨p, ⟨hp_min, hp_eq⟩, hpP⟩ := Set.mem_iUnion₂.mp hPU
      obtain ⟨q, ⟨hq_min, hq_ne⟩, hqP⟩ := Set.mem_iUnion₂.mp hPV
      obtain ⟨m, hm_max, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      have hp_dim := ringKrullDim_quotient_eq_height_of_le_maximal k R p hp_min m (hpP.trans hPm)
      have hq_dim := ringKrullDim_quotient_eq_height_of_le_maximal k R q hq_min m (hqP.trans hPm)
      exact hq_ne (hq_dim.trans (hp_dim.symm.trans hp_eq))
    have hU_open : IsOpen U := by
      have hcompl : Uᶜ = V := by
        ext P
        constructor
        · intro hnotU
          exact (show P ∈ U ∪ V by rw [hcov]; trivial).resolve_left hnotU
        · intro hPV hPU
          exact Set.disjoint_left.mp hdisj hPU hPV
      rw [← isClosed_compl_iff, hcompl]
      exact hV_closed
    obtain ⟨e, he_idemp, he_eq⟩ := PrimeSpectrum.isClopen_iff.mp ⟨hU_closed, hU_open⟩
    have hp₀_mem : (⟨p₀, hp₀.1.1⟩ : PrimeSpectrum R) ∈ U :=
      Set.mem_biUnion ⟨hp₀, rfl⟩ (show (p₀ : Set R) ⊆ p₀ from subset_rfl)
    have he1 : e = 1 := by
      rcases hidemp e he_idemp with rfl | rfl
      · rw [he_eq, PrimeSpectrum.basicOpen_zero] at hp₀_mem
        exact (Set.notMem_empty _ hp₀_mem).elim
      · rfl
    rw [he1, PrimeSpectrum.basicOpen_one] at he_eq
    intro q hq
    by_contra hne
    have hqV : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ V :=
      Set.mem_biUnion ⟨hq, hne⟩ (show (q : Set R) ⊆ q from subset_rfl)
    have hqU : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ U := by rw [he_eq]; trivial
    exact Set.disjoint_left.mp hdisj hqU hqV
  have : p₀.IsPrime := hp₀.1.1
  have : IsDomain (R ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr inferInstance
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ p₀) = d :=
    ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg k (R ⧸ p₀)⟩
  have hmin : ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = d :=
    fun p hp ↦ (h_all_eq p hp).trans hd
  have hmax : ∀ (m : Ideal R) [m.IsMaximal], (m.height : WithBot ℕ∞) = d := by
    intro m _
    obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
    rw [← ringKrullDim_quotient_eq_height_of_le_maximal k R q hq m hqm, hmin q hq]
  have hdimR : ringKrullDim R = d := by
    refine le_antisymm ?_ ?_
    · rw [ringKrullDim_le_iff_isMaximal_height_le]
      intro m _
      exact (hmax m).le
    · rw [← hd]
      exact ringKrullDim_quotient_le p₀
  exact ⟨d, hdimR, hmin, hmax, TauCeti.isPureDimensional_primeSpectrum_iff.mpr hmin⟩

/-- Every connected Cohen–Macaulay finitely generated algebra over a field is equidimensional. -/
theorem isEquidimensional_of_isCohenMacaulay_of_connectedSpace (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R]
    [ConnectedSpace (PrimeSpectrum R)] :
    IsEquidimensional R := by
  obtain ⟨d, hdimR, hmin, -, -⟩ := exists_dim_of_isCohenMacaulay_of_connectedSpace k R
  intro p hp
  rw [hmin p hp, hdimR]

end ConnectedAffineCM

/-! ### Finite equidimensional product decomposition of Cohen–Macaulay affine algebras -/

section AffineDecomposition

private noncomputable def algEquivQuotientComapQuotient (k : Type*) {R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (I : Ideal R) (K : Ideal (R ⧸ I)) :
    (R ⧸ K.comap (Ideal.Quotient.mk I)) ≃ₐ[k] ((R ⧸ I) ⧸ K) :=
  let f : R →ₐ[k] (R ⧸ I) ⧸ K := (Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (f : R →+* (R ⧸ I) ⧸ K) = K.comap (Ideal.Quotient.mk I) := by
    ext x
    simp only [RingHom.mem_ker, RingHom.coe_coe, AlgHom.coe_comp,
      Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_comap, f]
  (Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)

private def algEquivProdPiSum {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {α β : Type*} (I₁ : α → Ideal R) (I₂ : β → Ideal R) :
    (((i : α) → R ⧸ I₁ i) × ((j : β) → R ⧸ I₂ j)) ≃ₐ[k]
      ((s : α ⊕ β) → R ⧸ Sum.elim I₁ I₂ s) where
  toFun p s := match s with | .inl i => p.1 i | .inr j => p.2 j
  invFun f := (fun i ↦ f (.inl i), fun j ↦ f (.inr j))
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := funext fun s ↦ by cases s <;> rfl
  map_mul' _ _ := funext fun s ↦ by cases s <;> rfl
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun s ↦ by cases s <;> rfl

private lemma quotEquivOfEq_pi_apply {R : Type*} [CommRing R] {α : Type*}
    (T : α → Ideal R) (f : (a : α) → R ⧸ T a) {a b : α} (h : a = b) :
    Ideal.quotEquivOfEq (congrArg T h) (f a) = f b := by
  subst h
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f a)
  rw [← hr]
  rfl

private def algEquivPiEquiv {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {α β : Type*} (T : α → Ideal R) (e : α ≃ β) :
    ((a : α) → R ⧸ T a) ≃ₐ[k] ((b : β) → R ⧸ T (e.symm b)) where
  toFun f b := f (e.symm b)
  invFun g a := Ideal.quotEquivOfEq (congrArg T (e.symm_apply_apply a)) (g (e a))
  left_inv f := funext fun a ↦ quotEquivOfEq_pi_apply T f (e.symm_apply_apply a)
  right_inv g := funext fun b ↦
    quotEquivOfEq_pi_apply (fun x ↦ T (e.symm x)) g (e.apply_symm_apply b)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def algEquivPiFinOne {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] :
    A ≃ₐ[k] (Fin 1 → A) where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by rw [Fin.eq_zero i]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def algEquivQuotientBot (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    R ≃ₐ[k] (R ⧸ (⊥ : Ideal R)) :=
  AlgEquiv.ofCommutes (e := (RingEquiv.quotientBot R).symm) fun _ ↦ rfl

private theorem affine_quotient_decomposition (k : Type v) (R : Type u) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [IsNoetherianRing R] (I : Ideal R) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ I) →
      ∃ (n : ℕ) (J : Fin n → Ideal R),
        Nonempty ((R ⧸ I) ≃ₐ[k] ((i : Fin n) → R ⧸ J i)) ∧
        ∀ i, Nontrivial (R ⧸ J i) ∧
          TauCeti.Ring.IsCohenMacaulay (R ⧸ J i) ∧
          ConnectedSpace (PrimeSpectrum (R ⧸ J i)) ∧
          IsEquidimensional (R ⧸ J i) := by
  have hwf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
  refine hwf.induction
    (C := fun I ↦ TauCeti.Ring.IsCohenMacaulay (R ⧸ I) →
      ∃ (n : ℕ) (J : Fin n → Ideal R),
        Nonempty ((R ⧸ I) ≃ₐ[k] ((i : Fin n) → R ⧸ J i)) ∧
        ∀ i, Nontrivial (R ⧸ J i) ∧
          TauCeti.Ring.IsCohenMacaulay (R ⧸ J i) ∧
          ConnectedSpace (PrimeSpectrum (R ⧸ J i)) ∧
          IsEquidimensional (R ⧸ J i))
    I fun I ih hCM ↦ ?_
  rcases subsingleton_or_nontrivial (R ⧸ I) with _ | hnt
  · refine ⟨0, Fin.elim0, ⟨{
      toFun := fun _ i ↦ i.elim0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun i ↦ i.elim0
      map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0
      map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
      map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0 }⟩, fun i ↦ i.elim0⟩
  · by_cases hidemp : ∀ e : R ⧸ I, IsIdempotentElem e → e = 0 ∨ e = 1
    · have hconn : ConnectedSpace (PrimeSpectrum (R ⧸ I)) :=
        TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr hidemp
      have heq : IsEquidimensional (R ⧸ I) :=
        isEquidimensional_of_isCohenMacaulay_of_connectedSpace k (R ⧸ I)
      refine ⟨1, fun _ ↦ I, ⟨algEquivPiFinOne⟩, fun _ ↦ ⟨hnt, hCM, hconn, heq⟩⟩
    · push Not at hidemp
      obtain ⟨e₀, he₀, he₀_ne0, he₀_ne1⟩ := hidemp
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective e₀
      let K₁ : Ideal (R ⧸ I) := Ideal.span {e₀}
      let K₂ : Ideal (R ⧸ I) := Ideal.span {1 - e₀}
      let J₁ : Ideal R := K₁.comap (Ideal.Quotient.mk I)
      let J₂ : Ideal R := K₂.comap (Ideal.Quotient.mk I)
      have hIJ₁ : I < J₁ := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          rw [show J₁ = K₁.comap (Ideal.Quotient.mk I) from rfl, Ideal.mem_comap,
            Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact Ideal.zero_mem _
        · intro heq
          have hrJ₁ : r ∈ J₁ := by
            rw [show J₁ = K₁.comap (Ideal.Quotient.mk I) from rfl, Ideal.mem_comap, hr]
            exact Ideal.subset_span rfl
          rw [← heq, ← Ideal.Quotient.eq_zero_iff_mem, hr] at hrJ₁
          exact he₀_ne0 hrJ₁
      have hIJ₂ : I < J₂ := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          rw [show J₂ = K₂.comap (Ideal.Quotient.mk I) from rfl, Ideal.mem_comap,
            Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact Ideal.zero_mem _
        · intro heq
          have hrJ₂ : 1 - r ∈ J₂ := by
            rw [show J₂ = K₂.comap (Ideal.Quotient.mk I) from rfl, Ideal.mem_comap,
              map_sub, map_one, hr]
            exact Ideal.subset_span rfl
          rw [← heq, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hr,
            sub_eq_zero] at hrJ₂
          exact he₀_ne1 hrJ₂.symm
      have e_split : (R ⧸ I) ≃ₐ[k] ((R ⧸ I) ⧸ K₁) × ((R ⧸ I) ⧸ K₂) :=
        AlgEquiv.prodQuotientOfIsIdempotentElem k he₀ he₀.one_sub (add_sub_cancel e₀ 1)
          (by rw [mul_sub, mul_one, he₀.eq, sub_self])
      have hCM_prod : TauCeti.Ring.IsCohenMacaulay (((R ⧸ I) ⧸ K₁) × ((R ⧸ I) ⧸ K₂)) :=
        e_split.toRingEquiv.isCohenMacaulay
      obtain ⟨hCM_K₁, hCM_K₂⟩ := TauCeti.Ring.isCohenMacaulay_prod_iff.mp hCM_prod
      let e₁ : (R ⧸ J₁) ≃ₐ[k] ((R ⧸ I) ⧸ K₁) := algEquivQuotientComapQuotient k I K₁
      let e₂ : (R ⧸ J₂) ≃ₐ[k] ((R ⧸ I) ⧸ K₂) := algEquivQuotientComapQuotient k I K₂
      have hCM_J₁ : TauCeti.Ring.IsCohenMacaulay (R ⧸ J₁) := e₁.symm.toRingEquiv.isCohenMacaulay
      have hCM_J₂ : TauCeti.Ring.IsCohenMacaulay (R ⧸ J₂) := e₂.symm.toRingEquiv.isCohenMacaulay
      obtain ⟨n₁, F₁, ⟨eF₁⟩, hF₁⟩ := ih J₁ hIJ₁ hCM_J₁
      obtain ⟨n₂, F₂, ⟨eF₂⟩, hF₂⟩ := ih J₂ hIJ₂ hCM_J₂
      let T : Fin n₁ ⊕ Fin n₂ → Ideal R := Sum.elim F₁ F₂
      refine ⟨n₁ + n₂, fun t ↦ T (finSumFinEquiv.symm t), ?_, ?_⟩
      · exact ⟨e_split.trans <|
          ((e₁.symm.trans eF₁).prodCongr (e₂.symm.trans eF₂)).trans <|
          (algEquivProdPiSum F₁ F₂).trans <|
          algEquivPiEquiv T finSumFinEquiv⟩
      · intro t
        have hT : ∀ x : Fin n₁ ⊕ Fin n₂,
            Nontrivial (R ⧸ T x) ∧ TauCeti.Ring.IsCohenMacaulay (R ⧸ T x) ∧
              ConnectedSpace (PrimeSpectrum (R ⧸ T x)) ∧ IsEquidimensional (R ⧸ T x) := by
          rintro (i | j)
          · exact hF₁ i
          · exact hF₂ j
        exact hT (finSumFinEquiv.symm t)

/-- Every Cohen–Macaulay finitely generated `k`-algebra decomposes as a finite product of quotients
`R ⧸ J i`, each nontrivial, Cohen–Macaulay, equidimensional, and with connected spectrum. -/
theorem exists_equidimensional_quotient_prod_algEquiv_of_isCohenMacaulay
    (k : Type v) (R : Type u) [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R] :
    ∃ (n : ℕ) (J : Fin n → Ideal R),
      Nonempty (R ≃ₐ[k] ((i : Fin n) → R ⧸ J i)) ∧
      ∀ i, Nontrivial (R ⧸ J i) ∧
        TauCeti.Ring.IsCohenMacaulay (R ⧸ J i) ∧
        ConnectedSpace (PrimeSpectrum (R ⧸ J i)) ∧
        IsEquidimensional (R ⧸ J i) ∧
        ∃ d : ℕ, TauCeti.IsPureDimensional d (PrimeSpectrum (R ⧸ J i)) := by
  let e_bot : R ≃ₐ[k] (R ⧸ (⊥ : Ideal R)) := algEquivQuotientBot k R
  have hCM_bot : TauCeti.Ring.IsCohenMacaulay (R ⧸ (⊥ : Ideal R)) :=
    e_bot.toRingEquiv.isCohenMacaulay
  obtain ⟨n, J, ⟨eJ⟩, hJ⟩ := affine_quotient_decomposition k R ⊥ hCM_bot
  refine ⟨n, J, ⟨e_bot.trans eJ⟩, fun i ↦ ?_⟩
  obtain ⟨hnt, hcm, hconn, heq⟩ := hJ i
  obtain ⟨d, -, -, -, hpure⟩ := exists_dim_of_isCohenMacaulay_of_connectedSpace k (R ⧸ J i)
  exact ⟨hnt, hcm, hconn, heq, d, hpure⟩

/-- Every Cohen–Macaulay finitely generated `k`-algebra admits a finite `k`-algebra isomorphism to
a product of nontrivial equidimensional connected Cohen–Macaulay finitely generated `k`-algebras. -/
theorem exists_equidimensional_prod_algEquiv_of_isCohenMacaulay
    (k : Type v) (R : Type u) [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R] :
    ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)) (_ : ∀ i, Algebra k (S i)),
      Nonempty (R ≃ₐ[k] ((i : Fin n) → S i)) ∧
      ∀ i, Nontrivial (S i) ∧
        Algebra.FiniteType k (S i) ∧
        TauCeti.Ring.IsCohenMacaulay (S i) ∧
        ConnectedSpace (PrimeSpectrum (S i)) ∧
        IsEquidimensional (S i) ∧
        ∃ d : ℕ, TauCeti.IsPureDimensional d (PrimeSpectrum (S i)) := by
  obtain ⟨n, J, ⟨e⟩, hJ⟩ := exists_equidimensional_quotient_prod_algEquiv_of_isCohenMacaulay k R
  refine ⟨n, fun i ↦ R ⧸ J i, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ⟨e⟩, fun i ↦ ?_⟩
  obtain ⟨hnt, hcm, hconn, heq, d, hpure⟩ := hJ i
  exact ⟨hnt, inferInstance, hcm, hconn, heq, d, hpure⟩

/-- **Product permanence and equidimensional affine decomposition for Cohen–Macaulay rings.**
1. A binary product `R₁ × R₂` is Cohen–Macaulay iff both `R₁` and `R₂` are Cohen–Macaulay.
2. Every Cohen–Macaulay finitely generated `k`-algebra decomposes as a finite product of
   nontrivial equidimensional connected Cohen–Macaulay finitely generated `k`-algebras. -/
theorem cohenMacaulay_prod_and_affine_decomposition :
    (∀ (R₁ R₂ : Type u) [CommRing R₁] [CommRing R₂],
      TauCeti.Ring.IsCohenMacaulay (R₁ × R₂) ↔
        TauCeti.Ring.IsCohenMacaulay R₁ ∧ TauCeti.Ring.IsCohenMacaulay R₂) ∧
    (∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R]
      [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R],
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)) (_ : ∀ i, Algebra k (S i)),
        Nonempty (R ≃ₐ[k] ((i : Fin n) → S i)) ∧
        ∀ i, Nontrivial (S i) ∧
          Algebra.FiniteType k (S i) ∧
          TauCeti.Ring.IsCohenMacaulay (S i) ∧
          ConnectedSpace (PrimeSpectrum (S i)) ∧
          IsEquidimensional (S i) ∧
          ∃ d : ℕ, TauCeti.IsPureDimensional d (PrimeSpectrum (S i))) :=
  ⟨fun _ _ _ _ ↦ TauCeti.Ring.isCohenMacaulay_prod_iff,
    fun k R _ _ _ _ _ ↦ exists_equidimensional_prod_algEquiv_of_isCohenMacaulay k R⟩

end AffineDecomposition

/-! ### Positive and negative witnesses -/

/-- Positive witness: `ℚ[X]` is a nontrivial Cohen–Macaulay equidimensional `ℚ`-algebra. -/
theorem isCohenMacaulay_and_isEquidimensional_polynomial_rat :
    Nontrivial (Polynomial ℚ) ∧
      TauCeti.Ring.IsCohenMacaulay (Polynomial ℚ) ∧
      IsEquidimensional (Polynomial ℚ) :=
  ⟨inferInstance, inferInstance, isEquidimensional_of_isDomain (Polynomial ℚ)⟩

/-- Negative witness for equidimensionality: `ℚ[X] × ℚ` is a nontrivial Cohen–Macaulay affine
`ℚ`-algebra that is *not* equidimensional (its minimal primes have quotient dimensions `1` and
`0`). -/
theorem isCohenMacaulay_and_not_isEquidimensional_polynomial_rat_prod_rat :
    Nontrivial (Polynomial ℚ × ℚ) ∧
      TauCeti.Ring.IsCohenMacaulay (Polynomial ℚ × ℚ) ∧
      ¬ IsEquidimensional (Polynomial ℚ × ℚ) := by
  refine ⟨inferInstance, inferInstance, fun heq ↦ ?_⟩
  let p₁ : Ideal (Polynomial ℚ × ℚ) := (⊥ : Ideal (Polynomial ℚ)).prod ⊤
  let p₂ : Ideal (Polynomial ℚ × ℚ) := (⊤ : Ideal (Polynomial ℚ)).prod ⊥
  have hp₁_prime : p₁.IsPrime := by
    rw [Ideal.ideal_prod_prime]
    exact Or.inl ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have hp₂_prime : p₂.IsPrime := by
    rw [Ideal.ideal_prod_prime]
    exact Or.inr ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have hp₁_min : p₁ ∈ minimalPrimes (Polynomial ℚ × ℚ) := by
    refine ⟨⟨hp₁_prime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    rcases (Ideal.ideal_prod_prime q).mp hq with ⟨I, _, rfl⟩ | ⟨J, _, rfl⟩
    · exact Ideal.prod_mono bot_le le_rfl
    · exfalso
      have h10 : ((1 : Polynomial ℚ), (0 : ℚ)) ∈ p₁ := hqp ⟨trivial, zero_mem J⟩
      exact one_ne_zero (Ideal.mem_bot.mp h10.1)
  have hp₂_min : p₂ ∈ minimalPrimes (Polynomial ℚ × ℚ) := by
    refine ⟨⟨hp₂_prime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    rcases (Ideal.ideal_prod_prime q).mp hq with ⟨I, _, rfl⟩ | ⟨J, _, rfl⟩
    · exfalso
      have h01 : ((0 : Polynomial ℚ), (1 : ℚ)) ∈ p₂ := hqp ⟨zero_mem I, trivial⟩
      exact one_ne_zero (Ideal.mem_bot.mp h01.2)
    · exact Ideal.prod_mono le_rfl bot_le
  have hq₁ : (Polynomial ℚ × ℚ) ⧸ p₁ ≃+* Polynomial ℚ := by
    refine (Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective
      (f := RingHom.fst (Polynomial ℚ) ℚ) fun a ↦ ⟨(a, 0), rfl⟩)
    ext ⟨a, b⟩
    simp [p₁, Ideal.mem_prod]
  have hq₂ : (Polynomial ℚ × ℚ) ⧸ p₂ ≃+* ℚ := by
    refine (Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective
      (f := RingHom.snd (Polynomial ℚ) ℚ) fun b ↦ ⟨(0, b), rfl⟩)
    ext ⟨a, b⟩
    simp [p₂, Ideal.mem_prod]
  have hdim_eq : ringKrullDim (Polynomial ℚ) = ringKrullDim ℚ := by
    rw [← ringKrullDim_eq_of_ringEquiv hq₁, ← ringKrullDim_eq_of_ringEquiv hq₂,
      heq p₁ hp₁_min, heq p₂ hp₂_min]
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at hdim_eq
  simp at hdim_eq

end Ring
