module

public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

import Mathlib.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Prime-Splitting and Local-Degree Criteria for the Northcott Property

This module establishes the Bombieri–Zannier prime-splitting and bounded-local-degree criteria for
the Northcott property of the absolute logarithmic Weil height `NumberField.absLogHeight₁` on
infinite algebraic extensions of `ℚ`.

Given a number field $M$ of degree $D = [M : \mathbb{Q}]$ and a finite subset $A \subseteq M$ of
cardinality $N$ whose elements satisfy $h(\alpha) \le B$, applying the product formula on $M$ to
every distinct ordered pair $(x, y)$ in $A$ together with ultrametric residue-bucket pigeonholing
into $(\mathcal{O}_M / \mathfrak{P}) \sqcup \{\infty\}$ at finite places $\mathfrak{P} \mid \ell$
and the Cauchy–Schwarz inequality on fiber cardinalities bounds the weighted prime sum
$\sum_{\ell \in T} \frac{\log \ell}{e_\ell (\ell^{f_\ell} + 1)}$ solely in terms of $B$,
independently of the ambient degree $D = [M : \mathbb{Q}]$. Consequently, whenever an algebraic
extension $F / \mathbb{Q}$ admits a set $S$ of rational primes with uniformly bounded ramification
indices $e_\ell$ and inertia degrees $f_\ell$ across all finite subextensions $M \subseteq F$ such
that $\sum_{\ell \in S} \frac{\log \ell}{e_\ell (\ell^{f_\ell} + 1)} = \infty$, the field $F$ has
the Northcott property `Northcott (NumberField.absLogHeight₁ (K := F))`.

In particular, when every prime $\ell \in S$ splits completely in every finite subextension of $F$
($e_\ell = f_\ell = 1$) and $\sum_{\ell \in S} \frac{\log \ell}{\ell + 1} = \infty$, the field $F$
satisfies the Northcott property. Because complete splitting passes to subextensions and finite
composita, it suffices for a compositum $\bigsqcup_i E_i$ of number fields that every $\ell \in S$
splits completely in each constituent $E_i$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `NumberField.IsTotallySplitPrime`: predicate stating that a natural prime `p` splits completely
  in a finite extension `K / ℚ`, i.e., `p` is prime and `𝓞 K` has `[K : ℚ]` prime ideals above
  `(p)`.
* `NumberField.isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg` and
  `NumberField.isTotallySplitPrime_iff_forall_absNorm`: characterizations via trivial ramification
  index and inertia degree (or prime absolute norm) at all height-one primes above `p`.
* `NumberField.IsTotallySplitPrime.of_algebra`, `NumberField.IsTotallySplitPrime.sup`, and
  `NumberField.isTotallySplitPrime_of_le_iSup`: persistence of complete splitting along
  subextensions, binary composita, and finite subextensions of arbitrary joins.
* `NumberField.sum_log_div_ramification_inertia_le_of_absLogHeight₁_le`: quantitative
  degree-independent Bombieri–Zannier upper bound on
  `∑ ℓ ∈ T, Real.log ℓ / (e ℓ * (ℓ ^ f ℓ + 1))` from a finite set of bounded-height elements.
* `NumberField.northcott_absLogHeight₁_of_not_summable_local_degree`: Bombieri–Zannier bounded
  local-degree criterion for `Northcott (NumberField.absLogHeight₁ (K := F))`.
* `NumberField.northcott_absLogHeight₁_of_not_summable_totallySplit` and
  `NumberField.northcott_absLogHeight₁_iSup_of_not_summable_totallySplit`: specializations to
  completely split primes in an algebraic extension or a compositum of number fields.
* `NumberField.exists_not_summable_totallySplit_rat` and
  `NumberField.not_northcott_absLogHeight₁_algebraicClosure`: concrete positive witness on `ℚ` and
  sharpness counterexample on `AlgebraicClosure ℚ`.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Height Ideal IntermediateField IsDedekindDomain Module
open scoped NumberField

namespace NumberField

/-! ### Complete prime splitting and composita -/

/-- A natural number `p` is a **totally split prime** in an extension `K / ℚ` if `K / ℚ` is
finite-dimensional, `p` is prime, and there are `[K : ℚ]` prime ideals of `𝓞 K` lying over
`(p) ⊆ ℤ`. -/
def IsTotallySplitPrime (K : Type*) [Field K] [CharZero K] (p : ℕ) : Prop :=
  FiniteDimensional ℚ K ∧ p.Prime ∧
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K

/-- Unfolded characterization of `NumberField.IsTotallySplitPrime` on a finite extension of
`ℚ`. -/
theorem isTotallySplitPrime_def (K : Type*) [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (p : ℕ) :
    IsTotallySplitPrime K p ↔
      p.Prime ∧ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K :=
  ⟨fun ⟨_, hp, hc⟩ ↦ ⟨hp, hc⟩, fun ⟨hp, hc⟩ ↦ ⟨inferInstance, hp, hc⟩⟩

/-- Every totally split prime in an extension of `ℚ` is a prime natural number. -/
theorem IsTotallySplitPrime.prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (h : IsTotallySplitPrime K p) : p.Prime :=
  h.2.1

private lemma liesOver_span_int_iff_mem {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsPrime] :
    P.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ P := by
  constructor
  · intro h
    have hp_mem : (p : ℤ) ∈ P.under ℤ := by
      rw [(Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})).symm]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa only [Ideal.mem_comap, map_natCast] using hp_mem
  · intro hp_mem
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ P.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact hp_mem
    exact ⟨hmax.eq_of_le Ideal.IsPrime.ne_top' hle⟩

private lemma primesOver_span_rat_eq_span_int (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    (Ideal.span {(p : 𝓞 ℚ)}).primesOver (𝓞 K) = (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  ext Q
  simp only [Ideal.primesOver, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hcomp : (algebraMap (𝓞 ℚ) (𝓞 K)).comp e.symm.toRingHom = algebraMap ℤ (𝓞 K) :=
    Subsingleton.elim _ _
  have hcomp' : (algebraMap ℤ (𝓞 K)).comp e.toRingHom = algebraMap (𝓞 ℚ) (𝓞 K) := by
    apply RingHom.ext
    intro x
    change (algebraMap ℤ (𝓞 K)) (e x) = (algebraMap (𝓞 ℚ) (𝓞 K)) x
    have h1 : (algebraMap ℤ (𝓞 K)) (e x) = (algebraMap (𝓞 ℚ) (𝓞 K)) (e.symm (e x)) :=
      (RingHom.congr_fun hcomp (e x)).symm
    rw [h1, e.symm_apply_apply]
  have hspan₁ : (Ideal.span {(p : 𝓞 ℚ)}).comap e.symm.toRingHom = Ideal.span {(p : ℤ)} := by
    ext z
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
    change (p : 𝓞 ℚ) ∣ e.symm z ↔ (p : ℤ) ∣ z
    rw [← map_natCast e.symm p]
    exact map_dvd_iff e.symm
  have hspan₂ : (Ideal.span {(p : ℤ)}).comap e.toRingHom = Ideal.span {(p : 𝓞 ℚ)} := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
    change (p : ℤ) ∣ e x ↔ (p : 𝓞 ℚ) ∣ x
    rw [← map_natCast e p]
    exact map_dvd_iff e
  constructor <;> intro ⟨hover⟩ <;> refine ⟨?_⟩
  · rw [← hspan₁, hover, Ideal.under, Ideal.comap_comap, hcomp]
  · rw [← hspan₂, hover, Ideal.under, Ideal.comap_comap, hcomp']

/-- A natural number `p` splits completely in `K` if and only if `p` is prime and every height-one
prime ideal of `𝓞 K` containing `p` has ramification index `1` and inertia degree `1` over `ℤ`. -/
theorem isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg
    (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    IsTotallySplitPrime K p ↔
      p.Prime ∧ ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal →
        P.asIdeal.ramificationIdx ℤ = 1 ∧ P.asIdeal.inertiaDeg ℤ = 1 := by
  rw [isTotallySplitPrime_def]
  refine and_congr_right fun hp ↦ ?_
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hp_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  rw [← NumberField.RingOfIntegers.rank K,
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  constructor
  · intro h P hP
    have hover : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_int_iff_mem hp P.asIdeal).mpr hP
    exact h P.asIdeal ⟨P.isPrime, hover⟩
  · intro h Q ⟨hQp, hover⟩
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne Q
    exact h ⟨Q, hQp, hQne⟩ ((liesOver_span_int_iff_mem hp Q).mp hover)

/-- A natural number `p` splits completely in `K` if and only if `p` is prime and every height-one
prime ideal `P` of `𝓞 K` containing `p` is unramified over `ℤ` (`ramificationIdx ℤ = 1`) and has
absolute norm `absNorm P.asIdeal = p`. -/
theorem isTotallySplitPrime_iff_forall_absNorm
    (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    IsTotallySplitPrime K p ↔
      p.Prime ∧ ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal →
        P.asIdeal.ramificationIdx ℤ = 1 ∧ Ideal.absNorm P.asIdeal = p := by
  rw [isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg]
  refine and_congr_right fun hp ↦ forall_congr' fun P ↦ imp_congr_right fun hP ↦ ?_
  have hover : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_int_iff_mem hp P.asIdeal).mpr hP
  rw [← Ideal.pow_inertiaDeg p P.asIdeal]
  refine and_congr_right fun _ ↦ ⟨fun hf ↦ by rw [hf, pow_one], fun hf ↦ ?_⟩
  exact Nat.pow_right_injective hp.two_le (hf.trans (pow_one p).symm)

/-- Complete splitting of a rational prime is invariant under `ℚ`-algebra isomorphisms of finite
extensions of `ℚ`. -/
theorem IsTotallySplitPrime.of_algEquiv {K K' : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field K'] [CharZero K'] [FiniteDimensional ℚ K']
    (e : K ≃ₐ[ℚ] K') {p : ℕ} (h : IsTotallySplitPrime K p) :
    IsTotallySplitPrime K' p := by
  rw [isTotallySplitPrime_def] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq, ← h.2]
  let φ : 𝓞 K ≃+* 𝓞 K' := (NumberField.RingOfIntegers.mapAlgEquiv e).toRingEquiv
  refine Set.ncard_congr (fun Q _ ↦ Q.comap φ.toRingHom) ?_ ?_ ?_
  · intro Q ⟨hQp, hover⟩
    have : Q.IsPrime := hQp
    refine ⟨Ideal.comap_isPrime Q φ.toRingHom, ⟨?_⟩⟩
    have hcomp : φ.toRingHom.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 K') :=
      Subsingleton.elim _ _
    rw [Ideal.under, Ideal.comap_comap, hcomp]
    exact hover.over
  · intro Q₁ Q₂ _ _ hEq
    apply_fun Ideal.comap φ.symm.toRingHom at hEq
    have h1 : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id (𝓞 K') := φ.comp_symm
    simpa only [Ideal.comap_comap, h1, Ideal.comap_id] using hEq
  · intro Q' ⟨hQ'p, hover'⟩
    have : Q'.IsPrime := hQ'p
    refine ⟨Q'.comap φ.symm.toRingHom, ⟨Ideal.comap_isPrime Q' φ.symm.toRingHom, ⟨?_⟩⟩, ?_⟩
    · have hcomp : φ.symm.toRingHom.comp (algebraMap ℤ (𝓞 K')) = algebraMap ℤ (𝓞 K) :=
        Subsingleton.elim _ _
      rw [Ideal.under, Ideal.comap_comap, hcomp]
      exact hover'.over
    · have h1 : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id (𝓞 K) := φ.symm_comp
      simp only [Ideal.comap_comap, h1, Ideal.comap_id]

/-- In `ℚ`, a natural number splits completely if and only if it is prime. -/
@[simp]
theorem isTotallySplitPrime_rat (p : ℕ) : IsTotallySplitPrime ℚ p ↔ p.Prime := by
  rw [isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun P hP ↦ ?_⟩⟩
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hover : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_int_iff_mem hp P.asIdeal).mpr hP
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 ℚ) (Ideal.span {(p : ℤ)})).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 ℚ) (Ideal.span {(p : ℤ)})
  rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self] at hsum
  have hle : P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ) ↦
        q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨P.asIdeal, P.isPrime, hover⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ)))
  have he : 0 < P.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ P.asIdeal
  have hf : 0 < P.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos P.asIdeal ℤ
  exact mul_eq_one.mp (Nat.le_antisymm hle (Nat.mul_pos he hf))

/-- If a rational prime `p` splits completely in a finite extension `L / ℚ`, then `p` splits
completely in every subextension `K` of `L`. -/
theorem IsTotallySplitPrime.of_algebra (K L : Type*) [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field L] [CharZero L] [FiniteDimensional ℚ L] [Algebra K L]
    {p : ℕ} (h : IsTotallySplitPrime L p) : IsTotallySplitPrime K p := by
  have : NumberField K := ⟨⟩
  have : NumberField L := ⟨⟩
  rw [isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg] at h ⊢
  refine ⟨h.1, fun P hP ↦ ?_⟩
  have : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨⟨Q, hQp, hover⟩⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
  have : Q.IsPrime := hQp
  have : Q.LiesOver P.asIdeal := hover
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have hp_mem : algebraMap (𝓞 K) (𝓞 L) (p : 𝓞 K) ∈ Q := by
      rw [← Ideal.mem_comap, ← Ideal.under, ← hover.over]
      exact hP
    simpa only [map_natCast] using hp_mem
  obtain ⟨heQ, hfQ⟩ := h.2 ⟨Q, hQp, hQne⟩ hpQ
  rw [Ideal.ramificationIdx_tower (R := ℤ) P.asIdeal Q] at heQ
  rw [Ideal.inertiaDeg_tower (R := ℤ) P.asIdeal Q] at hfQ
  exact ⟨(mul_eq_one.mp heQ).1, (mul_eq_one.mp hfQ).1⟩

/-- In a common ambient field, if a rational prime `p` splits completely in two finite-dimensional
subextensions `E₁` and `E₂` over `ℚ`, then `p` splits completely in their compositum `E₁ ⊔ E₂`. -/
theorem IsTotallySplitPrime.sup {Ω : Type*} [Field Ω] [CharZero Ω]
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    {p : ℕ} (h₁ : IsTotallySplitPrime E₁ p) (h₂ : IsTotallySplitPrime E₂ p) :
    IsTotallySplitPrime ↥(E₁ ⊔ E₂) p := by
  have hp := h₁.prime
  let N := ↥(E₁ ⊔ E₂)
  let _ : NumberField N := ⟨⟩
  let A := AlgebraicClosure ℚ
  let ι : N →ₐ[ℚ] A := IsAlgClosed.lift
  let M : IntermediateField ℚ A := normalClosure ℚ ι.fieldRange A
  have : FiniteDimensional ℚ ι.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι).toLinearEquiv
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ ι.fieldRange A
  have : NumberField M := ⟨⟩
  have : Normal ℚ M := normalClosure.normal ℚ ι.fieldRange A
  have : IsGalois ℚ M := IsGalois.mk
  have hNM : ι.fieldRange ≤ M := le_normalClosure ι.fieldRange
  let fN : N →ₐ[ℚ] M :=
    { toRingHom := ι.toRingHom.codRestrict M.toSubring fun x ↦ hNM ⟨x, rfl⟩
      commutes' := fun q ↦ Subtype.ext (ι.commutes q) }
  let hle₁ : E₁ ≤ E₁ ⊔ E₂ := le_sup_left
  let hle₂ : E₂ ≤ E₁ ⊔ E₂ := le_sup_right
  let i₁ : E₁ →ₐ[ℚ] M := fN.comp (IntermediateField.inclusion hle₁)
  let i₂ : E₂ →ₐ[ℚ] M := fN.comp (IntermediateField.inclusion hle₂)
  have hfN_eq : fN.fieldRange = i₁.fieldRange ⊔ i₂.fieldRange := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hsub : E₁ ⊔ E₂ ≤
          ((i₁.fieldRange ⊔ i₂.fieldRange).comap fN).map (E₁ ⊔ E₂).val := by
        rw [sup_le_iff]
        constructor
        · intro a ha
          refine ⟨⟨a, hle₁ ha⟩, ?_, rfl⟩
          exact (le_sup_left : i₁.fieldRange ≤ i₁.fieldRange ⊔ i₂.fieldRange) ⟨⟨a, ha⟩, rfl⟩
        · intro b hb
          refine ⟨⟨b, hle₂ hb⟩, ?_, rfl⟩
          exact (le_sup_right : i₂.fieldRange ≤ i₁.fieldRange ⊔ i₂.fieldRange) ⟨⟨b, hb⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hsub x.property
      have hzx' : z = x := Subtype.ext hzx
      subst hzx'
      exact hz
    · rw [sup_le_iff]
      constructor
      · intro y hy
        obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.mp hy
        exact AlgHom.mem_fieldRange.mpr ⟨IntermediateField.inclusion hle₁ a, rfl⟩
      · intro y hy
        obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.mp hy
        exact AlgHom.mem_fieldRange.mpr ⟨IntermediateField.inclusion hle₂ b, rfl⟩
  have h₁' : IsTotallySplitPrime i₁.fieldRange p := h₁.of_algEquiv (AlgEquiv.ofInjectiveField i₁)
  have h₂' : IsTotallySplitPrime i₂.fieldRange p := h₂.of_algEquiv (AlgEquiv.ofInjectiveField i₂)
  have hp_prime_rat : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
    have hp_int : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    have hspan : Ideal.span {(p : 𝓞 ℚ)} =
        (Ideal.span {(p : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      change (p : 𝓞 ℚ) ∣ x ↔ (p : ℤ) ∣ Rat.ringOfIntegersEquiv x
      rw [← map_natCast Rat.ringOfIntegersEquiv p]
      exact (map_dvd_iff Rat.ringOfIntegersEquiv).symm
    rw [hspan]
    exact Ideal.comap_isPrime _ _
  have hsup' : IsTotallySplitPrime ↥(i₁.fieldRange ⊔ i₂.fieldRange) p := by
    rw [isTotallySplitPrime_def]
    refine ⟨hp, ?_⟩
    rw [← primesOver_span_rat_eq_span_int,
      Ideal.ncard_primesOver_sup_eq_finrank_iff (Ideal.span {(p : 𝓞 ℚ)})
        i₁.fieldRange i₂.fieldRange,
      primesOver_span_rat_eq_span_int, primesOver_span_rat_eq_span_int]
    exact ⟨((isTotallySplitPrime_def _ p).mp h₁').2, ((isTotallySplitPrime_def _ p).mp h₂').2⟩
  have hfN_split : IsTotallySplitPrime fN.fieldRange p :=
    hsup'.of_algEquiv (IntermediateField.equivOfEq hfN_eq.symm)
  exact hfN_split.of_algEquiv (AlgEquiv.ofInjectiveField fN).symm

private lemma isTotallySplitPrime_iSup_finset {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*}
    (E : ι → IntermediateField ℚ Ω) [∀ i, FiniteDimensional ℚ (E i)] (s : Finset ι)
    {p : ℕ} (hp : p.Prime) (hE : ∀ i ∈ s, IsTotallySplitPrime (E i) p) :
    IsTotallySplitPrime ↥(⨆ i : s, E i.val) p := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hbot : (⨆ i : (∅ : Finset ι), E i.val) = ⊥ := by simp
    exact (((isTotallySplitPrime_rat p).mpr hp).of_algEquiv
      (Algebra.botEquiv ℚ Ω).symm).of_algEquiv (IntermediateField.equivOfEq hbot.symm)
  | @insert a s ha ih =>
    have h_eq : (⨆ i : ↥(insert a s), E i.val) = E a ⊔ ⨆ i : s, E i.val := by
      apply le_antisymm
      · refine iSup_le fun ⟨i, hi⟩ ↦ ?_
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup (fun j : s ↦ E j.val) ⟨i, his⟩)
      · exact sup_le (le_iSup (fun j : ↥(insert a s) ↦ E j.val) ⟨a, Finset.mem_insert_self a s⟩)
          (iSup_le fun ⟨i, his⟩ ↦
            le_iSup (fun j : ↥(insert a s) ↦ E j.val) ⟨i, Finset.mem_insert_of_mem his⟩)
    have hsup := IsTotallySplitPrime.sup (E a) (⨆ i : s, E i.val)
      (hE a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))
    exact hsup.of_algEquiv (IntermediateField.equivOfEq h_eq.symm)

/-- If a rational prime `p` splits completely in every member `E i` of a family of
finite-dimensional extensions of `ℚ` inside a common ambient field `Ω`, then `p` splits completely
in every finite-dimensional subextension `M ≤ ⨆ i, E i`. -/
theorem isTotallySplitPrime_of_le_iSup {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*}
    (E : ι → IntermediateField ℚ Ω) [∀ i, FiniteDimensional ℚ (E i)]
    (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] (hM : M ≤ ⨆ i, E i)
    {p : ℕ} (hp : p.Prime) (hE : ∀ i, IsTotallySplitPrime (E i) p) :
    IsTotallySplitPrime M p := by
  classical
  have hmono : ∀ (s₁ s₂ : Finset ι), s₁ ⊆ s₂ → (⨆ i : s₁, E i.val) ≤ ⨆ i : s₂, E i.val :=
    fun s₁ s₂ hsub ↦ iSup_le fun ⟨i, hi⟩ ↦ le_iSup (fun j : s₂ ↦ E j.val) ⟨i, hsub hi⟩
  have hdir : Directed (· ≤ ·) (fun s : Finset ι ↦ ⨆ i : s, E i.val) :=
    fun s₁ s₂ ↦ ⟨s₁ ∪ s₂, hmono _ _ Finset.subset_union_left,
      hmono _ _ Finset.subset_union_right⟩
  have hiSup_eq : (⨆ i, E i) = ⨆ s : Finset ι, ⨆ i : s, E i.val := by
    apply le_antisymm
    · exact iSup_le fun i ↦
        le_iSup_of_le {i} (le_iSup (fun j : ({i} : Finset ι) ↦ E j.val) ⟨i, mem_singleton_self i⟩)
    · exact iSup_le fun s ↦ iSup_le fun j ↦ le_iSup E j.val
  let B := Module.finBasis ℚ M
  have hmem : ∀ j, ∃ s : Finset ι, (B j : Ω) ∈ ⨆ i : s, E i.val := by
    intro j
    have hj : (B j : Ω) ∈ (↑(⨆ s : Finset ι, ⨆ i : s, E i.val) : Set Ω) :=
      hiSup_eq ▸ hM (B j).property
    rw [IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hj
    exact hj
  choose s_of hs_of using hmem
  let S : Finset ι := Finset.univ.biUnion s_of
  have hMS : M ≤ ⨆ i : S, E i.val := by
    intro x hx
    have hxB : (⟨x, hx⟩ : M) = ∑ j, B.repr ⟨x, hx⟩ j • B j := (B.sum_repr ⟨x, hx⟩).symm
    have hxΩ : x = ∑ j, B.repr ⟨x, hx⟩ j • (B j : Ω) := by
      have h := congrArg (M.val : M →ₐ[ℚ] Ω) hxB
      simp only [map_sum, IntermediateField.coe_val] at h
      exact h
    rw [hxΩ]
    refine sum_mem fun j _ ↦ Subalgebra.smul_mem _ ?_ _
    exact hmono _ _ (fun i hi ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩) (hs_of j)
  let _ : Algebra M ↥(⨆ i : S, E i.val) := (IntermediateField.inclusion hMS).toAlgebra
  exact IsTotallySplitPrime.of_algebra M ↥(⨆ i : S, E i.val)
    (isTotallySplitPrime_iSup_finset E S hp fun i _ ↦ hE i)

/-! ### Ultrametric residue buckets and Bombieri–Zannier finite-set bound -/

private lemma finitePlace_eq_toNNReal_valuation {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) (x : M) :
    w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation M x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']

private lemma finitePlace_le_one_iff_valuation_le_one {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) (x : M) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation M x ≤ 1 := by
  rw [finitePlace_eq_toNNReal_valuation, ← NNReal.coe_one, NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)]

private lemma finitePlace_lt_one_iff_valuation_lt_one {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) (x : M) :
    w x < 1 ↔ w.maximalIdeal.valuation M x < 1 := by
  rw [finitePlace_eq_toNNReal_valuation, ← NNReal.coe_one, NNReal.coe_lt_coe,
    WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)]

private lemma finitePlace_le_inv_absNorm_of_valuation_lt_one {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {z : M} (hz : w.maximalIdeal.valuation M z < 1) :
    w z ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [map_zero]
    positivity
  have hv0 : w.maximalIdeal.valuation M z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
  have hlog : WithZero.log (w.maximalIdeal.valuation M z) ≤ -1 := by
    have hlt :
        WithZero.exp (WithZero.log (w.maximalIdeal.valuation M z)) < WithZero.exp (0 : ℤ) := by
      rwa [WithZero.exp_log hv0, WithZero.exp_zero]
    have hlt' : WithZero.log (w.maximalIdeal.valuation M z) < 0 := WithZero.exp_lt_exp.mp hlt
    omega
  have hb1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
    mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  rw [finitePlace_eq_toNNReal_valuation,
    WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal) hv0]
  push_cast
  calc (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ WithZero.log (w.maximalIdeal.valuation M z)
      ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hb1 hlog
    _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := zpow_neg_one _

private noncomputable def residueBucket {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) (x : M) : Option (𝓞 M ⧸ w.maximalIdeal.asIdeal) := by
  classical
  exact if hx : w x ≤ 1 then
    let hv : w.maximalIdeal.valuation M x ≤ 1 :=
      (finitePlace_le_one_iff_valuation_le_one w x).mp hx
    some (Ideal.Quotient.mk w.maximalIdeal.asIdeal
      (Classical.choose (w.maximalIdeal.exists_valuation_sub_lt_of_integer hv 1)))
  else
    none

private lemma finitePlace_sub_le_of_residueBucket_eq {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {x y : M} (hb : residueBucket w x = residueBucket w y) :
    w (x - y) ≤ max (w x) 1 * max (w y) 1 * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  classical
  dsimp only [residueBucket] at hb
  by_cases hx : w x ≤ 1 <;> by_cases hy : w y ≤ 1 <;>
    simp only [hx, hy, ↓reduceDIte] at hb
  · have hvx : w.maximalIdeal.valuation M x ≤ 1 :=
      (finitePlace_le_one_iff_valuation_le_one w x).mp hx
    have hvy : w.maximalIdeal.valuation M y ≤ 1 :=
      (finitePlace_le_one_iff_valuation_le_one w y).mp hy
    set ax : 𝓞 M := Classical.choose (w.maximalIdeal.exists_valuation_sub_lt_of_integer hvx 1)
    set ay : 𝓞 M := Classical.choose (w.maximalIdeal.exists_valuation_sub_lt_of_integer hvy 1)
    have hax : w.maximalIdeal.valuation M ((ax : M) - x) < 1 := by
      simpa using Classical.choose_spec (w.maximalIdeal.exists_valuation_sub_lt_of_integer hvx 1)
    have hay : w.maximalIdeal.valuation M ((ay : M) - y) < 1 := by
      simpa using Classical.choose_spec (w.maximalIdeal.exists_valuation_sub_lt_of_integer hvy 1)
    have hquot : Ideal.Quotient.mk w.maximalIdeal.asIdeal ax =
        Ideal.Quotient.mk w.maximalIdeal.asIdeal ay := Option.some.inj hb
    have hmem : ax - ay ∈ w.maximalIdeal.asIdeal := Ideal.Quotient.eq.mp hquot
    have haxy : w.maximalIdeal.valuation M ((ax : M) - (ay : M)) < 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_sub]
      exact (w.maximalIdeal.valuation_lt_one_iff_mem (ax - ay)).mpr hmem
    have hxy_val : w.maximalIdeal.valuation M (x - y) < 1 := by
      have hid : x - y = -((ax : M) - x) + (((ax : M) - (ay : M)) + ((ay : M) - y)) := by ring
      rw [hid]
      refine lt_of_le_of_lt ((w.maximalIdeal.valuation M).map_add _ _) (max_lt ?_ ?_)
      · rwa [Valuation.map_neg]
      · exact lt_of_le_of_lt ((w.maximalIdeal.valuation M).map_add _ _) (max_lt haxy hay)
    rw [max_eq_right hx, max_eq_right hy, one_mul, one_mul]
    exact finitePlace_le_inv_absNorm_of_valuation_lt_one w hxy_val
  · cases hb
  · cases hb
  · have hx1 : 1 < w x := lt_of_not_ge hx
    have hy1 : 1 < w y := lt_of_not_ge hy
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx1
      linarith
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy1
      linarith
    have hxinv : w.maximalIdeal.valuation M x⁻¹ < 1 := by
      rw [← finitePlace_lt_one_iff_valuation_lt_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hx1
    have hyinv : w.maximalIdeal.valuation M y⁻¹ < 1 := by
      rw [← finitePlace_lt_one_iff_valuation_lt_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hy1
    have hdiff_inv : w (y⁻¹ - x⁻¹) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      have hv_diff : w.maximalIdeal.valuation M (y⁻¹ - x⁻¹) < 1 :=
        lt_of_le_of_lt ((w.maximalIdeal.valuation M).map_sub _ _) (max_lt hyinv hxinv)
      exact finitePlace_le_inv_absNorm_of_valuation_lt_one w hv_diff
    have hid : x - y = x * y * (y⁻¹ - x⁻¹) := by field_simp [hx0, hy0]
    rw [max_eq_left hx1.le, max_eq_left hy1.le, hid, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hdiff_inv (by positivity)

private lemma hasFiniteMulSupport_max_one {M : Type*} [Field M] [NumberField M] (x : M) :
    (fun w : FinitePlace M ↦ max (w x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine Set.Finite.subset Set.finite_empty fun w hw ↦ ?_
    simp at hw
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private lemma pair_sum_log_absNorm_le {M : Type*} [Field M] [NumberField M]
    [∀ w : FinitePlace M, DecidableEq (Option (𝓞 M ⧸ w.maximalIdeal.asIdeal))]
    (W : Finset (FinitePlace M)) {x y : M} (hxy : x ≠ y) :
    (∑ w ∈ W, if residueBucket w x = residueBucket w y then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) ≤
      (finrank ℚ M : ℝ) * (Real.log 2 + absLogHeight₁ x + absLogHeight₁ y) := by
  classical
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpf := NumberField.prod_abs_eq_one hsub
  have harch : (∏ v : InfinitePlace M, v (x - y) ^ v.mult) ≤
      2 ^ finrank ℚ M * (∏ v : InfinitePlace M, max (v x) 1 ^ v.mult) *
        ∏ v : InfinitePlace M, max (v y) 1 ^ v.mult := by
    have hstep : (∏ v : InfinitePlace M, v (x - y) ^ v.mult) ≤
        ∏ v : InfinitePlace M, (2 * max (v x) 1 * max (v y) 1) ^ v.mult := by
      refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
      refine pow_le_pow_left₀ (by positivity) ?_ v.mult
      have htri : v (x - y) ≤ v x + v y := by
        simpa only [sub_eq_add_neg, InfinitePlace.coe_apply, AbsoluteValue.map_neg] using
          v.val.add_le x (-y)
      have hx1 : 1 ≤ max (v x) 1 := le_max_right _ _
      have hy1 : 1 ≤ max (v y) 1 := le_max_right _ _
      have hxm : v x ≤ max (v x) 1 := le_max_left _ _
      have hym : v y ≤ max (v y) 1 := le_max_left _ _
      nlinarith
    calc (∏ v : InfinitePlace M, v (x - y) ^ v.mult)
        ≤ ∏ v : InfinitePlace M, (2 * max (v x) 1 * max (v y) 1) ^ v.mult := hstep
      _ = (∏ v : InfinitePlace M, (2 : ℝ) ^ v.mult) *
            (∏ v : InfinitePlace M, max (v x) 1 ^ v.mult) *
            ∏ v : InfinitePlace M, max (v y) 1 ^ v.mult := by
          simp only [mul_pow, Finset.prod_mul_distrib]
      _ = 2 ^ finrank ℚ M * (∏ v : InfinitePlace M, max (v x) 1 ^ v.mult) *
            ∏ v : InfinitePlace M, max (v y) 1 ^ v.mult := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  let f : FinitePlace M → ℝ := fun w ↦ w (x - y)
  let gx : FinitePlace M → ℝ := fun w ↦ max (w x) 1
  let gy : FinitePlace M → ℝ := fun w ↦ max (w y) 1
  let hW : FinitePlace M → ℝ := fun w ↦
    if w ∈ W ∧ residueBucket w x = residueBucket w y then
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹
    else 1
  have hf_fin : f.HasFiniteMulSupport := FinitePlace.hasFiniteMulSupport hsub
  have hgx_fin : gx.HasFiniteMulSupport := hasFiniteMulSupport_max_one x
  have hgy_fin : gy.HasFiniteMulSupport := hasFiniteMulSupport_max_one y
  let U : Finset (FinitePlace M) :=
    hf_fin.toFinset ∪ hgx_fin.toFinset ∪ hgy_fin.toFinset ∪ W
  have hnonarch : (∏ᶠ w : FinitePlace M, w (x - y)) ≤
      (∏ᶠ w : FinitePlace M, max (w x) 1) * (∏ᶠ w : FinitePlace M, max (w y) 1) *
        ∏ w ∈ W, (if residueBucket w x = residueBucket w y then
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1) := by
    have hU_f : ∏ᶠ w, f w = ∏ w ∈ U, f w :=
      finprod_eq_prod_of_mulSupport_subset f fun w hw ↦ by
        simp only [U, Finset.coe_union, Set.mem_union]
        exact Or.inl (Or.inl (Or.inl ((Set.Finite.mem_toFinset hf_fin).mpr hw)))
    have hU_gx : ∏ᶠ w, gx w = ∏ w ∈ U, gx w :=
      finprod_eq_prod_of_mulSupport_subset gx fun w hw ↦ by
        simp only [U, Finset.coe_union, Set.mem_union]
        exact Or.inl (Or.inl (Or.inr ((Set.Finite.mem_toFinset hgx_fin).mpr hw)))
    have hU_gy : ∏ᶠ w, gy w = ∏ w ∈ U, gy w :=
      finprod_eq_prod_of_mulSupport_subset gy fun w hw ↦ by
        simp only [U, Finset.coe_union, Set.mem_union]
        exact Or.inl (Or.inr ((Set.Finite.mem_toFinset hgy_fin).mpr hw))
    have hU_hW : (∏ w ∈ U, hW w) =
        ∏ w ∈ W, (if residueBucket w x = residueBucket w y then
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1) := by
      have hsubW : W ⊆ U := Finset.subset_union_right
      rw [← Finset.prod_subset hsubW]
      · refine Finset.prod_congr rfl fun w hw ↦ ?_
        simp only [hW, hw, true_and]
      · intro w _ hwW
        simp only [hW, hwW, false_and, ↓reduceIte]
    rw [hU_f, hU_gx, hU_gy, ← hU_hW, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_
    dsimp only [f, gx, gy, hW]
    split_ifs with hw
    · exact finitePlace_sub_le_of_residueBucket_eq w hw.2
    · rw [mul_one]
      have hultra : w (x - y) ≤ max (w x) (w y) := by
        simpa only [sub_eq_add_neg, map_neg_eq_map] using FinitePlace.add_le w x (-y)
      have hx1 : 1 ≤ max (w x) 1 := le_max_right _ _
      have hy1 : 1 ≤ max (w y) 1 := le_max_right _ _
      have hxm : w x ≤ max (w x) 1 := le_max_left _ _
      have hym : w y ≤ max (w y) 1 := le_max_left _ _
      exact hultra.trans (max_le (by nlinarith) (by nlinarith))
  have hprod_le : 1 ≤ 2 ^ finrank ℚ M * mulHeight₁ x * mulHeight₁ y *
      ∏ w ∈ W, (if residueBucket w x = residueBucket w y then
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1) := by
    calc (1 : ℝ)
        = (∏ v : InfinitePlace M, v (x - y) ^ v.mult) * ∏ᶠ w : FinitePlace M, w (x - y) :=
          hpf.symm
      _ ≤ (2 ^ finrank ℚ M * (∏ v : InfinitePlace M, max (v x) 1 ^ v.mult) *
            ∏ v : InfinitePlace M, max (v y) 1 ^ v.mult) *
          ((∏ᶠ w : FinitePlace M, max (w x) 1) * (∏ᶠ w : FinitePlace M, max (w y) 1) *
            ∏ w ∈ W, (if residueBucket w x = residueBucket w y then
              (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1)) :=
          mul_le_mul harch hnonarch (finprod_nonneg fun w ↦ apply_nonneg w _) (by positivity)
      _ = 2 ^ finrank ℚ M * mulHeight₁ x * mulHeight₁ y *
            ∏ w ∈ W, (if residueBucket w x = residueBucket w y then
              (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1) := by
          rw [NumberField.mulHeight₁_eq x, NumberField.mulHeight₁_eq y]
          ring
  let Ppos : ℝ := ∏ w ∈ W, if residueBucket w x = residueBucket w y then
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 1
  have hPpos : 0 < Ppos := Finset.prod_pos fun w _ ↦ by
    split_ifs
    · exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    · exact zero_lt_one
  have hP_cancel : (∏ w ∈ W, (if residueBucket w x = residueBucket w y then
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ else 1)) * Ppos = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    split_ifs
    · have hne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)).ne'
      exact inv_mul_cancel₀ hne
    · exact one_mul 1
  have hP_le : Ppos ≤ 2 ^ finrank ℚ M * mulHeight₁ x * mulHeight₁ y := by
    have hmul := mul_le_mul_of_nonneg_right hprod_le hPpos.le
    rwa [one_mul, mul_assoc (_ * _ * _), hP_cancel, mul_one] at hmul
  have hHx : 0 < mulHeight₁ x := zero_lt_one.trans_le (Height.one_le_mulHeight₁ x)
  have hHy : 0 < mulHeight₁ y := zero_lt_one.trans_le (Height.one_le_mulHeight₁ y)
  have hlog := Real.log_le_log hPpos hP_le
  have hlog_lhs : Real.log Ppos = ∑ w ∈ W, if residueBucket w x = residueBucket w y then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0 := by
    rw [Real.log_prod (fun w _ ↦ by
      split_ifs
      · exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)).ne'
      · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  have hD_ne : (finrank ℚ M : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := M)).ne'
  have hlog_rhs : Real.log (2 ^ finrank ℚ M * mulHeight₁ x * mulHeight₁ y) =
      (finrank ℚ M : ℝ) * (Real.log 2 + absLogHeight₁ x + absLogHeight₁ y) := by
    rw [Real.log_mul (by positivity) hHy.ne', Real.log_mul (by positivity) hHx.ne',
      Real.log_pow, ← Height.logHeight₁_eq_log_mulHeight₁, ← Height.logHeight₁_eq_log_mulHeight₁,
      NumberField.absLogHeight₁_eq_div x, NumberField.absLogHeight₁_eq_div y]
    field_simp [hD_ne]
  rwa [hlog_lhs, hlog_rhs] at hlog

private lemma sum_pairs_residueBucket_eq_ge {M : Type*} [Field M] [NumberField M] [DecidableEq M]
    (A : Finset M) (w : FinitePlace M)
    [DecidableEq (Option (𝓞 M ⧸ w.maximalIdeal.asIdeal))]
    (hcard : 2 * (Ideal.absNorm w.maximalIdeal.asIdeal + 1) ≤ A.card) :
    ((A.card : ℝ) * ((A.card : ℝ) - 1)) ≤
      2 * ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) + 1) *
        ∑ x ∈ A, ∑ y ∈ A.erase x,
          (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
  by
  let _ : Finite (𝓞 M ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  let _ : Fintype (𝓞 M ⧸ w.maximalIdeal.asIdeal) := Fintype.ofFinite _
  let B := Option (𝓞 M ⧸ w.maximalIdeal.asIdeal)
  have hB_card : Fintype.card B = Ideal.absNorm w.maximalIdeal.asIdeal + 1 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, Ideal.absNorm_eq_natCard]
  let cnt : B → ℕ := fun b ↦ (A.filter (fun a ↦ residueBucket w a = b)).card
  have hsum_cnt : ∑ b : B, cnt b = A.card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hcs : ((A.card : ℝ)) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b : B, (cnt b : ℝ) ^ 2 := by
    have h1 : (∑ b : B, (1 : ℝ) * (cnt b : ℝ)) ^ 2 ≤
        (∑ _ : B, (1 : ℝ) ^ 2) * ∑ b : B, (cnt b : ℝ) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsum_r : ∑ b : B, (1 : ℝ) * (cnt b : ℝ) = (A.card : ℝ) := by
      simpa only [one_mul, ← Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hsum_cnt
    have hones : ∑ _ : B, (1 : ℝ) ^ 2 = (Fintype.card B : ℝ) := by simp
    rwa [hsum_r, hones] at h1
  have hsq_eq : ∑ b : B, (cnt b : ℝ) ^ 2 =
      (A.card : ℝ) +
        ∑ x ∈ A, ∑ y ∈ A.erase x,
          (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
    have hprod : ∑ b : B, (cnt b : ℝ) ^ 2 =
        ∑ x ∈ A, ∑ y ∈ A, (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
      have hcnt_b : ∀ b : B, (cnt b : ℝ) =
          ∑ x ∈ A, (if residueBucket w x = b then (1 : ℝ) else 0) := by
        intro b
        simp [cnt]
      calc ∑ b : B, (cnt b : ℝ) ^ 2
          = ∑ b : B, (∑ x ∈ A, if residueBucket w x = b then (1 : ℝ) else 0) *
              (∑ y ∈ A, if residueBucket w y = b then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [sq, hcnt_b b]
        _ = ∑ b : B, ∑ x ∈ A, ∑ y ∈ A,
              (if residueBucket w x = b then (1 : ℝ) else 0) *
                (if residueBucket w y = b then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
        _ = ∑ x ∈ A, ∑ y ∈ A, ∑ b : B,
              (if residueBucket w x = b then (1 : ℝ) else 0) *
                (if residueBucket w y = b then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ x ∈ A, ∑ y ∈ A,
              (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single (residueBucket w x)]
            · simp [eq_comm]
            · intro b _ hb
              rw [ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim, zero_mul]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
    rw [hprod]
    have hsplit : ∀ x ∈ A,
        (∑ y ∈ A, if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) =
          1 + ∑ y ∈ A.erase x,
            (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
      intro x hx
      have h := (Finset.add_sum_erase A
        (fun y ↦ if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) hx).symm
      simpa using h
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have hcard_r : 2 * ((Fintype.card B : ℝ)) ≤ (A.card : ℝ) := by
    rw [hB_card]
    exact_mod_cast hcard
  have hB_cast : (Fintype.card B : ℝ) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) + 1 := by
    exact_mod_cast hB_card
  rw [← hB_cast]
  nlinarith

/-- **Quantitative Bombieri–Zannier local-degree height inequality.**
Let `M` be a number field, `T` a finite set of rational primes, and `e, f : ℕ → ℕ` functions such
that every height-one prime `P` of `𝓞 M` containing `ℓ ∈ T` satisfies
`P.asIdeal.ramificationIdx ℤ ≤ e ℓ` (`1 ≤ e ℓ`) and `P.asIdeal.inertiaDeg ℤ ≤ f ℓ` (`1 ≤ f ℓ`). If
`A : Finset M` satisfies `∀ x ∈ A, absLogHeight₁ x ≤ B` (`0 ≤ B`) and
`∀ ℓ ∈ T, 2 * (ℓ ^ f ℓ + 1) ≤ A.card`, then
`∑ ℓ ∈ T, Real.log ℓ / (e ℓ * (ℓ ^ f ℓ + 1)) ≤ 2 * Real.log 2 + 4 * B`
independently of `[M : ℚ]`. -/
theorem sum_log_div_ramification_inertia_le_of_absLogHeight₁_le
    {M : Type*} [Field M] [NumberField M] (T : Finset ℕ) (e f : ℕ → ℕ)
    (hprime : ∀ ℓ ∈ T, ℓ.Prime ∧ 1 ≤ e ℓ ∧ 1 ≤ f ℓ)
    (hlocal : ∀ ℓ ∈ T, ∀ P : HeightOneSpectrum (𝓞 M), (ℓ : 𝓞 M) ∈ P.asIdeal →
      P.asIdeal.ramificationIdx ℤ ≤ e ℓ ∧ P.asIdeal.inertiaDeg ℤ ≤ f ℓ)
    (A : Finset M) {B : ℝ} (hB : 0 ≤ B) (hA_ht : ∀ x ∈ A, absLogHeight₁ x ≤ B)
    (hA_card : ∀ ℓ ∈ T, 2 * (ℓ ^ f ℓ + 1) ≤ A.card) :
    ∑ ℓ ∈ T, Real.log (ℓ : ℝ) / ((e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)) ≤
      2 * Real.log 2 + 4 * B := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ℓ₀, hℓ₀⟩
  · simp only [Finset.sum_empty]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hℓ₀_p := (hprime ℓ₀ hℓ₀).1
  have hf₀ := (hprime ℓ₀ hℓ₀).2.2
  have hN_ge : 6 ≤ A.card := by
    have h2 : 2 ≤ ℓ₀ ^ f ℓ₀ := le_trans hℓ₀_p.two_le (Nat.le_self_pow (by omega) ℓ₀)
    have h3 := hA_card ℓ₀ hℓ₀
    omega
  let placesAbove : ℕ → Finset (FinitePlace M) := fun ℓ ↦
    if hℓ : ℓ.Prime then
      let pI : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
      have hp_ne : pI ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast hℓ.ne_zero
      let _ : Fintype (pI.primesOver (𝓞 M)) :=
        (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 M) pI).fintype
      Finset.univ.image fun q : pI.primesOver (𝓞 M) ↦
        FinitePlace.mk ⟨q.val, q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne q.val⟩
    else ∅
  have hmem_placesAbove : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ {w : FinitePlace M},
      w ∈ placesAbove ℓ ↔ w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
    intro ℓ hℓ w
    simp only [placesAbove, hℓ, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      rw [FinitePlace.maximalIdeal_mk]
      exact q.property.2
    · intro hover
      refine ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, hover⟩, ?_⟩
      exact FinitePlace.mk_maximalIdeal w
  have hdisj : (T : Set ℕ).PairwiseDisjoint placesAbove := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    change Disjoint (placesAbove ℓ₁) (placesAbove ℓ₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hp₁ := (hprime ℓ₁ hℓ₁).1
    have hp₂ := (hprime ℓ₂ hℓ₂).1
    have ho₁ := (hmem_placesAbove hp₁).mp hw₁
    have ho₂ := (hmem_placesAbove hp₂).mp hw₂
    have hspan_eq : Ideal.span {(ℓ₁ : ℤ)} = Ideal.span {(ℓ₂ : ℤ)} := ho₁.over.trans ho₂.over.symm
    have hdvd₁ : (ℓ₁ : ℤ) ∣ (ℓ₂ : ℤ) := by
      rw [← Ideal.mem_span_singleton, hspan_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hdvd_nat : ℓ₁ ∣ ℓ₂ := Int.natCast_dvd_natCast.mp hdvd₁
    exact hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd_nat)
  let W : Finset (FinitePlace M) := T.biUnion placesAbove
  let N := A.card
  let D := finrank ℚ M
  have hD_pos : 0 < (D : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := M))
  have hNN1_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
    have hN_r : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    nlinarith
  have hsum_upper : (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ w ∈ W,
      if residueBucket w x = residueBucket w y then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) ≤
      (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) * (Real.log 2 + 2 * B) := by
    have hpair : ∀ x ∈ A, ∀ y ∈ A.erase x,
        (∑ w ∈ W, if residueBucket w x = residueBucket w y then
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) ≤
          (D : ℝ) * (Real.log 2 + 2 * B) := by
      intro x hx y hy
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
      have h1 := pair_sum_log_absNorm_le W hne
      have h2 : Real.log 2 + absLogHeight₁ x + absLogHeight₁ y ≤ Real.log 2 + 2 * B := by
        linarith [hA_ht x hx, hA_ht y hyA]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hD_pos.le)
    calc (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ w ∈ W,
            if residueBucket w x = residueBucket w y then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0)
        ≤ ∑ x ∈ A, ∑ _y ∈ A.erase x, (D : ℝ) * (Real.log 2 + 2 * B) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair x hx y hy
      _ = ∑ x ∈ A, ((A.erase x).card : ℝ) * ((D : ℝ) * (Real.log 2 + 2 * B)) := by
          simp
      _ = ∑ _x ∈ A, ((N : ℝ) - 1) * ((D : ℝ) * (Real.log 2 + 2 * B)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hc : (A.erase x).card = N - 1 := Finset.card_erase_of_mem hx
          have hN1 : 1 ≤ N := by omega
          rw [hc, Nat.cast_sub hN1, Nat.cast_one]
      _ = (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) * (Real.log 2 + 2 * B) := by
          simp [N]
          ring
  have hswap : (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ w ∈ W,
      if residueBucket w x = residueBucket w y then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) =
      ∑ w ∈ W, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
        ∑ x ∈ A, ∑ y ∈ A.erase x,
          (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
    calc (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ w ∈ W,
            if residueBucket w x = residueBucket w y then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0)
        = ∑ x ∈ A, ∑ w ∈ W, ∑ y ∈ A.erase x,
            (if residueBucket w x = residueBucket w y then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ w ∈ W, ∑ x ∈ A, ∑ y ∈ A.erase x,
            (if residueBucket w x = residueBucket w y then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) := Finset.sum_comm
      _ = ∑ w ∈ W, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
            ∑ x ∈ A, ∑ y ∈ A.erase x,
              (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
  have hprime_lower : ∀ ℓ ∈ T,
      (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) *
        (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1))) ≤
      ∑ w ∈ placesAbove ℓ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
        ∑ x ∈ A, ∑ y ∈ A.erase x,
          (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
    intro ℓ hℓT
    obtain ⟨hℓ, heℓ, hfℓ⟩ := hprime ℓ hℓT
    have hw_term : ∀ w ∈ placesAbove ℓ,
        (N : ℝ) * ((N : ℝ) - 1) *
          ((w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (ℓ : ℝ) /
            (2 * ((ℓ : ℝ) ^ f ℓ + 1))) ≤
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
          ∑ x ∈ A, ∑ y ∈ A.erase x,
            (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
      intro w hw
      have hover : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
        (hmem_placesAbove hℓ).mp hw
      have hℓ_mem : (ℓ : 𝓞 M) ∈ w.maximalIdeal.asIdeal :=
        (liesOver_span_int_iff_mem hℓ w.maximalIdeal.asIdeal).mp hover
      obtain ⟨he_le, hf_le⟩ := hlocal ℓ hℓT w.maximalIdeal hℓ_mem
      have habs :
          Ideal.absNorm w.maximalIdeal.asIdeal = ℓ ^ w.maximalIdeal.asIdeal.inertiaDeg ℤ :=
        (Ideal.pow_inertiaDeg ℓ w.maximalIdeal.asIdeal).symm
      have habs_le : Ideal.absNorm w.maximalIdeal.asIdeal ≤ ℓ ^ f ℓ :=
        habs ▸ Nat.pow_le_pow_right hℓ.pos hf_le
      have hcard_w : 2 * (Ideal.absNorm w.maximalIdeal.asIdeal + 1) ≤ A.card :=
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right habs_le 1)).trans (hA_card ℓ hℓT)
      have hcs_w := sum_pairs_residueBucket_eq_ge A w hcard_w
      have hdenom_w : 0 < 2 * ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) + 1) := by positivity
      have hdenom_f : 2 * ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) + 1) ≤
          2 * ((ℓ : ℝ) ^ f ℓ + 1) := by
        have : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ (ℓ : ℝ) ^ f ℓ := by
          exact_mod_cast habs_le
        linarith
      have hlog_eq : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) =
          (w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (ℓ : ℝ) := by
        rw [habs, Nat.cast_pow, Real.log_pow]
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
      have hdiv_w : ((N : ℝ) * ((N : ℝ) - 1)) /
            (2 * ((ℓ : ℝ) ^ f ℓ + 1)) ≤
          ∑ x ∈ A, ∑ y ∈ A.erase x,
            (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) := by
        calc ((N : ℝ) * ((N : ℝ) - 1)) / (2 * ((ℓ : ℝ) ^ f ℓ + 1))
            ≤ ((N : ℝ) * ((N : ℝ) - 1)) /
                (2 * ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) + 1)) :=
              div_le_div_of_nonneg_left hNN1_pos.le hdenom_w hdenom_f
          _ ≤ ∑ x ∈ A, ∑ y ∈ A.erase x,
                (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
              (div_le_iff₀ hdenom_w).mpr (by linarith [hcs_w])
      calc (N : ℝ) * ((N : ℝ) - 1) *
              ((w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (ℓ : ℝ) /
                (2 * ((ℓ : ℝ) ^ f ℓ + 1)))
          = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
              (((N : ℝ) * ((N : ℝ) - 1)) / (2 * ((ℓ : ℝ) ^ f ℓ + 1))) := by
            rw [hlog_eq]
            ring
        _ ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
              ∑ x ∈ A, ∑ y ∈ A.erase x,
                (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hdiv_w hlog_nn
    let pI : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
    have hp_prime : pI.IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hℓ)
    have hp_ne : pI ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hℓ.ne_zero
    let _ : Fintype (pI.primesOver (𝓞 M)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 M) pI).fintype
    have hsum_inertia : (D : ℝ) ≤
        (e ℓ : ℝ) * ∑ w ∈ placesAbove ℓ, (w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) := by
      have hfund := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 M) pI
      rw [NumberField.RingOfIntegers.rank M] at hfund
      have hsum_eq : ∑ w ∈ placesAbove ℓ, w.maximalIdeal.asIdeal.inertiaDeg ℤ =
          ∑ q : pI.primesOver (𝓞 M), q.val.inertiaDeg ℤ := by
        simp only [placesAbove, hℓ, ↓reduceDIte]
        rw [Finset.sum_image fun q₁ _ q₂ _ hEq ↦ by
          have h1 := FinitePlace.mk_eq_iff.mp hEq
          exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h1)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [FinitePlace.maximalIdeal_mk]
      have hnat : D ≤ e ℓ * ∑ q : pI.primesOver (𝓞 M), q.val.inertiaDeg ℤ := by
        calc D = ∑ q : pI.primesOver (𝓞 M), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ :=
              hfund.symm
          _ ≤ ∑ q : pI.primesOver (𝓞 M), e ℓ * q.val.inertiaDeg ℤ := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              have hover : q.val.LiesOver pI := q.property.2
              have : q.val.IsPrime := q.property.1
              have hmem_q : (ℓ : 𝓞 M) ∈ q.val := (liesOver_span_int_iff_mem hℓ q.val).mp hover
              have hne_q : q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne q.val
              exact Nat.mul_le_mul_right _ (hlocal ℓ hℓT ⟨q.val, q.property.1, hne_q⟩ hmem_q).1
          _ = e ℓ * ∑ q : pI.primesOver (𝓞 M), q.val.inertiaDeg ℤ := (Finset.mul_sum _ _ _).symm
      rw [← Nat.cast_sum, hsum_eq]
      exact_mod_cast hnat
    have he_pos : (0 : ℝ) < e ℓ := by exact_mod_cast heℓ
    have hlog_pos : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ.one_lt.le)
    have hfactor_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) *
        (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1))) := by positivity
    calc (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) *
            (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)))
        = (D : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) *
            (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)))) := by ring
      _ ≤ ((e ℓ : ℝ) * ∑ w ∈ placesAbove ℓ, (w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ)) *
            ((N : ℝ) * ((N : ℝ) - 1) *
              (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)))) :=
          mul_le_mul_of_nonneg_right hsum_inertia hfactor_nn
      _ = (∑ w ∈ placesAbove ℓ, (w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ)) *
            ((N : ℝ) * ((N : ℝ) - 1) *
              (Real.log (ℓ : ℝ) / (2 * ((ℓ : ℝ) ^ f ℓ + 1)))) := by
          have : (e ℓ : ℝ) ≠ 0 := he_pos.ne'
          field_simp [this]
      _ = ∑ w ∈ placesAbove ℓ,
            (N : ℝ) * ((N : ℝ) - 1) *
              ((w.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (ℓ : ℝ) /
                (2 * ((ℓ : ℝ) ^ f ℓ + 1))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          ring
      _ ≤ ∑ w ∈ placesAbove ℓ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
            ∑ x ∈ A, ∑ y ∈ A.erase x,
              (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hw_term
  have htotal : ((N : ℝ) * ((N : ℝ) - 1) * (D : ℝ)) *
      (∑ ℓ ∈ T, Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1))) ≤
      ((N : ℝ) * ((N : ℝ) - 1) * (D : ℝ)) * (Real.log 2 + 2 * B) := by
    calc ((N : ℝ) * ((N : ℝ) - 1) * (D : ℝ)) *
            (∑ ℓ ∈ T, Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)))
        = ∑ ℓ ∈ T, (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) *
            (Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1))) := Finset.mul_sum _ _ _
      _ ≤ ∑ ℓ ∈ T, ∑ w ∈ placesAbove ℓ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
            ∑ x ∈ A, ∑ y ∈ A.erase x,
              (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hprime_lower
      _ = ∑ w ∈ W, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
            ∑ x ∈ A, ∑ y ∈ A.erase x,
              (if residueBucket w x = residueBucket w y then (1 : ℝ) else 0) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) * (Real.log 2 + 2 * B) := by
          rwa [← hswap]
  have hND_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) * (D : ℝ) := mul_pos hNN1_pos hD_pos
  have half_le : (∑ ℓ ∈ T, Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1))) ≤
      Real.log 2 + 2 * B := le_of_mul_le_mul_left htotal hND_pos
  have h2sum : ∑ ℓ ∈ T, Real.log (ℓ : ℝ) / ((e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)) =
      2 * ∑ ℓ ∈ T, Real.log (ℓ : ℝ) / (2 * (e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓT ↦ ?_
    have hden : ((e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)) ≠ 0 := by
      have heℓ := (hprime ℓ hℓT).2.1
      have hℓp := (hprime ℓ hℓT).1
      have : (0 : ℝ) < e ℓ := by exact_mod_cast heℓ
      have : (0 : ℝ) < (ℓ : ℝ) ^ f ℓ + 1 := by positivity
      positivity
    field_simp [hden]
  linarith

/-! ### Bombieri–Zannier Northcott criteria -/

/-- **Bombieri–Zannier bounded-local-degree criterion for the Northcott property.**
Let `F` be an algebraic extension of `ℚ`, `S : Set ℕ` a set of primes, and `e, f : ℕ → ℕ`
positive local bounds such that for every finite-dimensional subextension `M` of `F / ℚ`, every
`ℓ ∈ S`, and every height-one prime `P` of `𝓞 M` containing `ℓ`, one has
`P.asIdeal.ramificationIdx ℤ ≤ e ℓ` and `P.asIdeal.inertiaDeg ℤ ≤ f ℓ`. If the series
`∑_{ℓ ∈ S} log ℓ / (e ℓ * (ℓ ^ f ℓ + 1))` diverges, then `F` has the Northcott property for the
absolute logarithmic Weil height `NumberField.absLogHeight₁`. -/
theorem northcott_absLogHeight₁_of_not_summable_local_degree
    {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (S : Set ℕ) (e f : ℕ → ℕ)
    (hprime : ∀ ℓ ∈ S, ℓ.Prime ∧ 1 ≤ e ℓ ∧ 1 ≤ f ℓ)
    (hlocal : ∀ (M : IntermediateField ℚ F) [FiniteDimensional ℚ M],
      have : NumberField M := ⟨⟩
      ∀ ℓ ∈ S, ∀ P : HeightOneSpectrum (𝓞 M), (ℓ : 𝓞 M) ∈ P.asIdeal →
        P.asIdeal.ramificationIdx ℤ ≤ e ℓ ∧ P.asIdeal.inertiaDeg ℤ ≤ f ℓ)
    (hdiv : ¬ Summable (fun ℓ : S ↦
      Real.log (ℓ.val : ℝ) / ((e ℓ.val : ℝ) * ((ℓ.val : ℝ) ^ f ℓ.val + 1)))) :
    Northcott (absLogHeight₁ (K := F)) := by
  classical
  rw [northcott_iff]
  intro B
  by_contra hinf
  rw [Set.not_finite] at hinf
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hnn : 0 ≤ (fun ℓ : S ↦
      Real.log (ℓ.val : ℝ) / ((e ℓ.val : ℝ) * ((ℓ.val : ℝ) ^ f ℓ.val + 1))) := by
    intro ⟨ℓ, hℓS⟩
    have hℓ := (hprime ℓ hℓS).1
    have hlog : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ.one_lt.le)
    positivity
  have hex_T : ∃ u : Finset S,
      2 * Real.log 2 + 4 * B₀ <
        ∑ x ∈ u, Real.log (x.val : ℝ) / ((e x.val : ℝ) * ((x.val : ℝ) ^ f x.val + 1)) := by
    by_contra! hle
    exact hdiv (summable_of_sum_le hnn hle)
  obtain ⟨u, hu⟩ := hex_T
  let T : Finset ℕ := u.image Subtype.val
  have hT_sub : (T : Set ℕ) ⊆ S := by
    rintro ℓ hℓ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hℓ
    exact x.property
  have hsum_T : ∑ ℓ ∈ T, Real.log (ℓ : ℝ) / ((e ℓ : ℝ) * ((ℓ : ℝ) ^ f ℓ + 1)) =
      ∑ x ∈ u, Real.log (x.val : ℝ) / ((e x.val : ℝ) * ((x.val : ℝ) ^ f x.val + 1)) :=
    Finset.sum_image fun _ _ _ _ hEq ↦ Subtype.ext hEq
  let Kmax : ℕ := T.sup fun ℓ ↦ 2 * (ℓ ^ f ℓ + 1)
  obtain ⟨A, hA_sub, hA_card⟩ := hinf.exists_subset_card_eq Kmax
  let M : IntermediateField ℚ F := IntermediateField.adjoin ℚ (A : Set F)
  have : FiniteDimensional ℚ M :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let _ : NumberField M := ⟨⟩
  let lift : {x : F // x ∈ A} → M := fun x ↦
    ⟨x.val, IntermediateField.subset_adjoin ℚ (A : Set F) x.property⟩
  have hlift_inj : Function.Injective lift := by
    intro x₁ x₂ hEq
    exact Subtype.ext (congrArg (Subtype.val : M → F) hEq)
  let A' : Finset M := A.attach.image lift
  have hA'_card : A'.card = Kmax := by
    rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach, hA_card]
  have hA'_ht : ∀ y ∈ A', absLogHeight₁ y ≤ B₀ := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hxB : absLogHeight₁ x.val ≤ B := hA_sub x.property
    have hmap : absLogHeight₁ (lift x) = absLogHeight₁ x.val := by
      simpa using (NumberField.absLogHeight₁_map M.val.toRingHom (lift x)).symm
    exact (hmap.trans_le hxB).trans (le_max_left B 0)
  have hA'_bound : ∀ ℓ ∈ T, 2 * (ℓ ^ f ℓ + 1) ≤ A'.card := by
    intro ℓ hℓ
    rw [hA'_card]
    exact Finset.le_sup (f := fun m ↦ 2 * (m ^ f m + 1)) hℓ
  have hle_bound := sum_log_div_ramification_inertia_le_of_absLogHeight₁_le T e f
    (fun ℓ hℓ ↦ hprime ℓ (hT_sub hℓ))
    (fun ℓ hℓ ↦ hlocal M ℓ (hT_sub hℓ))
    A' hB₀ hA'_ht hA'_bound
  linarith [hu, hsum_T, hle_bound]

/-- **Bombieri–Zannier prime-splitting criterion for the Northcott property.**
Let `F` be an algebraic extension of `ℚ` and `S : Set ℕ` a set of rational primes that split
completely in every finite-dimensional subextension `M` of `F / ℚ`. If
`∑_{ℓ ∈ S} log ℓ / (ℓ + 1)` diverges, then `F` has the Northcott property for
`NumberField.absLogHeight₁`. -/
theorem northcott_absLogHeight₁_of_not_summable_totallySplit
    {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (S : Set ℕ)
    (hsplit : ∀ ℓ ∈ S, ∀ (M : IntermediateField ℚ F) [FiniteDimensional ℚ M],
      IsTotallySplitPrime M ℓ)
    (hdiv : ¬ Summable (fun ℓ : S ↦ Real.log (ℓ.val : ℝ) / ((ℓ.val : ℝ) + 1))) :
    Northcott (absLogHeight₁ (K := F)) := by
  refine northcott_absLogHeight₁_of_not_summable_local_degree S (fun _ ↦ 1) (fun _ ↦ 1)
    (fun ℓ hℓ ↦ ⟨(hsplit ℓ hℓ (⊥ : IntermediateField ℚ F)).prime, le_rfl, le_rfl⟩)
    (fun M _ ℓ hℓ P hP ↦ ?_)
    ?_
  · let _ : NumberField M := ⟨⟩
    have hM := (isTotallySplitPrime_iff_forall_ramificationIdx_and_inertiaDeg M ℓ).mp
      (hsplit ℓ hℓ M)
    obtain ⟨he, hf⟩ := hM.2 P hP
    exact ⟨he.le, hf.le⟩
  · simpa only [Nat.cast_one, one_mul, pow_one] using hdiv

/-- **Prime-splitting Northcott criterion for a compositum of number fields.**
Let `(E i)` be a family of finite-dimensional extensions of `ℚ` inside a common ambient field `Ω`,
and let `S : Set ℕ` be a set of primes `ℓ` splitting completely in `E i` for every `i` such that
`∑_{ℓ ∈ S} log ℓ / (ℓ + 1)` diverges. Then the compositum `⨆ i, E i` has the Northcott property
for `NumberField.absLogHeight₁`. -/
theorem northcott_absLogHeight₁_iSup_of_not_summable_totallySplit
    {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*}
    (E : ι → IntermediateField ℚ Ω) [∀ i, FiniteDimensional ℚ (E i)]
    (S : Set ℕ) (hprime : ∀ ℓ ∈ S, ℓ.Prime)
    (hsplit : ∀ ℓ ∈ S, ∀ i, IsTotallySplitPrime (E i) ℓ)
    (hdiv : ¬ Summable (fun ℓ : S ↦ Real.log (ℓ.val : ℝ) / ((ℓ.val : ℝ) + 1))) :
    Northcott (absLogHeight₁ (K := ↥(⨆ i, E i))) := by
  classical
  let L := ⨆ i, E i
  have : Algebra.IsAlgebraic ℚ L := by
    constructor
    intro x
    have hmono : ∀ (s₁ s₂ : Finset ι), s₁ ⊆ s₂ → (⨆ i : s₁, E i.val) ≤ ⨆ i : s₂, E i.val :=
      fun s₁ s₂ hsub ↦ iSup_le fun ⟨i, hi⟩ ↦ le_iSup (fun j : s₂ ↦ E j.val) ⟨i, hsub hi⟩
    have hdir : Directed (· ≤ ·) (fun s : Finset ι ↦ ⨆ i : s, E i.val) :=
      fun s₁ s₂ ↦ ⟨s₁ ∪ s₂, hmono _ _ Finset.subset_union_left,
        hmono _ _ Finset.subset_union_right⟩
    have hiSup_eq : (⨆ i, E i) = ⨆ s : Finset ι, ⨆ i : s, E i.val := by
      apply le_antisymm
      · exact iSup_le fun i ↦
          le_iSup_of_le {i} (le_iSup (fun j : ({i} : Finset ι) ↦ E j.val) ⟨i, mem_singleton_self i⟩)
      · exact iSup_le fun s ↦ iSup_le fun j ↦ le_iSup E j.val
    have hx : (x : Ω) ∈ (↑(⨆ s : Finset ι, ⨆ i : s, E i.val) : Set Ω) := hiSup_eq ▸ x.property
    rw [IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hx
    obtain ⟨s, hxs⟩ := hx
    have halg_s : IsAlgebraic ℚ (⟨x.val, hxs⟩ : ↥(⨆ i : s, E i.val)) :=
      Algebra.IsAlgebraic.isAlgebraic _
    have halg_Ω : IsAlgebraic ℚ (x : Ω) := by
      simpa using IsAlgebraic.algebraMap (S := ↥(⨆ i : s, E i.val)) (A := Ω) halg_s
    exact (isAlgebraic_algebraMap_iff (algebraMap L Ω).injective).mp halg_Ω
  refine northcott_absLogHeight₁_of_not_summable_totallySplit S (fun ℓ hℓ M _ ↦ ?_) hdiv
  let M' : IntermediateField ℚ Ω := M.map L.val
  have eM : M ≃ₐ[ℚ] M' := IntermediateField.equivMap M L.val
  have : FiniteDimensional ℚ M' := LinearEquiv.finiteDimensional eM.toLinearEquiv
  have hM'_le : M' ≤ L := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hM'_split : IsTotallySplitPrime M' ℓ :=
    isTotallySplitPrime_of_le_iSup E M' hM'_le (hprime ℓ hℓ) (hsplit ℓ hℓ)
  exact hM'_split.of_algEquiv eM.symm

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness on `ℚ`: the set of all rational primes splits completely in every
finite subextension of `ℚ` and satisfies `¬ Summable (fun ℓ : S ↦ Real.log ℓ / (ℓ + 1))`, yielding
`Northcott (absLogHeight₁ (K := ℚ))` directly from
`northcott_absLogHeight₁_of_not_summable_totallySplit`. -/
theorem exists_not_summable_totallySplit_rat :
    ∃ S : Set ℕ,
      (∀ ℓ ∈ S, ∀ (M : IntermediateField ℚ ℚ) [FiniteDimensional ℚ M],
        IsTotallySplitPrime M ℓ) ∧
      ¬ Summable (fun ℓ : S ↦ Real.log (ℓ.val : ℝ) / ((ℓ.val : ℝ) + 1)) ∧
      Northcott (absLogHeight₁ (K := ℚ)) := by
  let S : Set ℕ := {p : ℕ | p.Prime}
  have hsplit : ∀ ℓ ∈ S, ∀ (M : IntermediateField ℚ ℚ) [FiniteDimensional ℚ M],
      IsTotallySplitPrime M ℓ := by
    intro ℓ hℓ M _
    exact IsTotallySplitPrime.of_algebra M ℚ ((isTotallySplitPrime_rat ℓ).mpr hℓ)
  have hdiv : ¬ Summable (fun ℓ : S ↦ Real.log (ℓ.val : ℝ) / ((ℓ.val : ℝ) + 1)) := by
    intro hsum
    have hcomp : Summable (fun ℓ : S ↦ Real.log 2 / 2 * (ℓ.val : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun ⟨ℓ, hℓ⟩ ↦ by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity) (fun ⟨ℓ, hℓ⟩ ↦ ?_) hsum
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
      have hlog_le : Real.log 2 ≤ Real.log (ℓ : ℝ) := Real.log_le_log (by norm_num) hℓ2
      have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by linarith)
      calc Real.log 2 / 2 * (ℓ : ℝ)⁻¹
          = Real.log 2 / (2 * (ℓ : ℝ)) := by ring
        _ ≤ Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) :=
            div_le_div₀ hlog_nn hlog_le (by linarith) (by linarith)
    have hc_ne : Real.log 2 / 2 ≠ 0 := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hinv_sum : Summable (fun ℓ : S ↦ (ℓ.val : ℝ)⁻¹) := by
      have hmul := hcomp.mul_left (Real.log 2 / 2)⁻¹
      refine hmul.congr fun x ↦ ?_
      field_simp [hc_ne]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop ∅).eventually_gt_atTop
        (∑' ℓ : S, (ℓ.val : ℝ)⁻¹))
    have hgt := hN N le_rfl
    classical
    let liftP : {p : ℕ // p ∈ Nat.primesLE N} → S :=
      fun p ↦ ⟨p.val, Nat.prime_of_mem_primesLE p.property⟩
    have hliftP_inj : Function.Injective liftP := by
      intro p₁ p₂ h
      exact Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
    let u' : Finset S := (Nat.primesLE N).attach.map ⟨liftP, hliftP_inj⟩
    have hle_tsum : ∑ x ∈ u', (x.val : ℝ)⁻¹ ≤ ∑' ℓ : S, (ℓ.val : ℝ)⁻¹ :=
      hinv_sum.sum_le_tsum u' fun _ _ ↦ by positivity
    have hsum_eq :
        ∑ x ∈ u', (x.val : ℝ)⁻¹ = ∑ p ∈ Nat.primesLE N with p ∉ (∅ : Finset ℕ), (p : ℝ)⁻¹ := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, liftP]
      rw [Finset.sum_attach (Nat.primesLE N) (fun p ↦ (p : ℝ)⁻¹)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp
    linarith
  exact ⟨S, hsplit, hdiv, northcott_absLogHeight₁_of_not_summable_totallySplit S hsplit hdiv⟩

/-- Sharpness counterexample: no algebraically closed field of characteristic zero satisfies the
Northcott property for `NumberField.absLogHeight₁`, since iterative square roots of `-1` produce
infinitely many distinct `2`-power roots of unity of height `0`. -/
theorem not_northcott_absLogHeight₁_of_isAlgClosed
    (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] :
    ¬ Northcott (absLogHeight₁ (K := F)) := by
  have hex_sq : ∀ a : F, ∃ b : F, b ^ 2 = a := fun a ↦ by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).degree = 2 :=
      Polynomial.degree_X_pow_sub_C (by norm_num) a
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F) (by rw [hdeg]; norm_num)
    refine ⟨b, ?_⟩
    simpa [sub_eq_zero] using hb
  choose sqRoot hsqRoot using hex_sq
  let ζ : ℕ → F := fun n ↦ Nat.rec (-1 : F) (fun _ prev ↦ sqRoot prev) n
  have hζ_pow_neg_one : ∀ n : ℕ, ζ n ^ (2 ^ n) = -1 := by
    intro n
    induction n with
    | zero => simp [ζ]
    | succ k ih =>
      have hstep : ζ (k + 1) ^ 2 = ζ k := hsqRoot (ζ k)
      rw [pow_succ', pow_mul, hstep, ih]
  have hζ_pow_one : ∀ n : ℕ, ζ n ^ (2 ^ (n + 1)) = 1 := fun n ↦ by
    rw [pow_succ, pow_mul, hζ_pow_neg_one n]
    norm_num
  have hζ_ht : ∀ n : ℕ, absLogHeight₁ (ζ n) = 0 := fun n ↦ by
    have hmul : ((2 ^ (n + 1) : ℕ) : ℝ) * absLogHeight₁ (ζ n) = 0 := by
      rw [← NumberField.absLogHeight₁_pow (ζ n) (2 ^ (n + 1)), hζ_pow_one n,
        NumberField.absLogHeight₁_one]
    have h2ne : ((2 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left h2ne
  have hζ_inj : Function.Injective ζ := by
    have hlt : ∀ {i j : ℕ}, i < j → ζ i ≠ ζ j := by
      intro i j hij hEq
      have hexp : 2 ^ j = 2 ^ (i + 1) * 2 ^ (j - (i + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      have h1 : ζ j ^ (2 ^ j) = 1 := by
        rw [← hEq, hexp, pow_mul, hζ_pow_one i, one_pow]
      rw [hζ_pow_neg_one j] at h1
      have hne1 : (-1 : F) ≠ 1 := by norm_num
      exact hne1 h1
    intro i j hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlt hij hEq).elim
    · rfl
    · exact (hlt hji hEq.symm).elim
  rw [northcott_iff]
  intro hN
  have hfin : {x : F | absLogHeight₁ x ≤ 0}.Finite := hN 0
  have hrange : Set.range ζ ⊆ {x : F | absLogHeight₁ x ≤ 0} := by
    rintro _ ⟨n, rfl⟩
    simp [hζ_ht n]
  exact (Set.infinite_range_of_injective hζ_inj) (hfin.subset hrange)

/-- In particular, `AlgebraicClosure ℚ` does not satisfy the Northcott property for
`NumberField.absLogHeight₁` (every set of primes splitting completely in all finite subextensions
of `AlgebraicClosure ℚ` is empty). -/
theorem not_northcott_absLogHeight₁_algebraicClosure :
    ¬ Northcott (absLogHeight₁ (K := AlgebraicClosure ℚ)) :=
  not_northcott_absLogHeight₁_of_isAlgClosed (AlgebraicClosure ℚ)

end NumberField
