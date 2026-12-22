module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Almost Dedekind Domains, Critical Ideals, and Higher Criticality

Foundational theory of almost Dedekind domains, extended local ideal valuations in
$\mathbb{N} \cup \{\infty\}$, SP-domains, critical and radical-critical maximal ideals, and
higher $n$-critical and $\omega$-critical maximal spectra
(— see ).

## Main declarations

- `Ideal.maxSpectrum`, `Ideal.maxSpectrum.equivMaximalSpectrum`, `IsAlmostDedekindDomain`,
  `isDiscreteValuationRing_of_maximalIdeal_eq_span_of_iInf_eq_bot`: nonzero maximal spectrum,
  almost Dedekind domains, and a local discrete valuation ring criterion.
- `Ideal.localVal`, `Ideal.idealValFunc`, `IsDedekindDomain.HeightOneSpectrum.localVal_eq_count`:
  extended local ideal valuations in `ℕ∞`, ideal valuation functions on $\mathrm{Max}(D)$, and
  agreement with prime factorization multiplicity in Dedekind domains.
- `IsSPDomain`, `Ideal.IsCriticalMaximal`, `Ideal.IsCriticalMaximalRad`, `Ideal.critSpectrum`,
  `Ideal.IsNCriticalMaximal`, `Ideal.nCritSpectrum`, `Ideal.IsOmegaCriticalMaximal`,
  `Ideal.omegaCritSpectrum`, `exists_valuationRing_criticalMaximalRad_and_omegaCritical`:
  SP-domains, critical/$n$-critical/$\omega$-critical maximal ideals and spectra, and witnesses.
-/

@[expose] public section

section AlmostDedekind
open Ideal IsLocalRing

/-- The maximal spectrum $\mathrm{Max}(D)$ of nonzero maximal ideals of a commutative ring $D$. -/
def Ideal.maxSpectrum (D : Type*) [CommRing D] : Set (Ideal D) := {M | M.IsMaximal ∧ M ≠ ⊥}

/-- Definitional characterization of the nonzero maximal spectrum $\mathrm{Max}(D)$. -/
lemma Ideal.maxSpectrum_def (D : Type*) [CommRing D] :
    maxSpectrum D = {M : Ideal D | M.IsMaximal ∧ M ≠ ⊥} := rfl
variable {D : Type*} [CommRing D]
/-- An ideal $M$ of $D$ belongs to $\mathrm{Max}(D)$ iff $M$ is maximal and nonzero. -/
@[simp, grind =] lemma Ideal.mem_maxSpectrum_iff {M : Ideal D} :
    M ∈ maxSpectrum D ↔ M.IsMaximal ∧ M ≠ ⊥ := Iff.rfl

namespace Ideal

/-- An element of the nonzero maximal spectrum $\mathrm{Max}(D)$ is a maximal ideal. -/
instance instIsMaximalCoeMaxSpectrum (M : maxSpectrum D) : M.val.IsMaximal := M.property.1

/-- An element of the nonzero maximal spectrum $\mathrm{Max}(D)$ is a prime ideal. -/
instance instIsPrimeCoeMaxSpectrum (M : maxSpectrum D) : M.val.IsPrime := M.property.1.isPrime

end Ideal

/-- The canonical inclusion from $\mathrm{Max}(D)$ into `MaximalSpectrum` of $D$. -/
def Ideal.maxSpectrum.toMaximalSpectrum (M : maxSpectrum D) : MaximalSpectrum D :=
    ⟨M.val, M.property.1⟩

/-- Definitional characterization of `Ideal.maxSpectrum.toMaximalSpectrum`. -/
lemma Ideal.maxSpectrum.toMaximalSpectrum_def (M : maxSpectrum D) :
    maxSpectrum.toMaximalSpectrum M = ⟨M.val, M.property.1⟩ := rfl

/-- The underlying ideal of `Ideal.maxSpectrum.toMaximalSpectrum M` is `M.1`. -/
@[simp, grind =] lemma Ideal.maxSpectrum.asIdeal_toMaximalSpectrum (M : maxSpectrum D) :
    (maxSpectrum.toMaximalSpectrum M).asIdeal = M.val := rfl

/-- The canonical inclusion from $\mathrm{Max}(D)$ into `MaximalSpectrum` of $D$ is injective. -/
theorem Ideal.maxSpectrum.toMaximalSpectrum_injective :
    Function.Injective (maxSpectrum.toMaximalSpectrum (D := D)) :=
  fun _ _ h ↦ Subtype.ext (congr_arg MaximalSpectrum.asIdeal h)

/-- $\mathrm{Max}(D)$ is the image of nonzero points of `MaximalSpectrum` under `asIdeal`. -/
theorem Ideal.maxSpectrum_eq_image_maximalSpectrum :
    maxSpectrum D = MaximalSpectrum.asIdeal '' {M : MaximalSpectrum D | M.asIdeal ≠ ⊥} := by
  ext I; exact ⟨fun h ↦ ⟨⟨I, h.1⟩, h.2, rfl⟩, fun ⟨M, hM, hMI⟩ ↦ hMI ▸ ⟨M.isMaximal, hM⟩⟩

/-- In a commutative ring $D$ that is not a field, every maximal ideal is nonzero. -/
theorem Ideal.ne_bot_of_isMaximal_of_not_isField (hD : ¬ IsField D) (M : Ideal D)
    [hM : M.IsMaximal] : M ≠ ⊥ :=
  have : Nontrivial D := ⟨⟨0, 1, fun h ↦ hM.ne_top ((eq_top_iff_one M).mpr (h ▸ M.zero_mem))⟩⟩
  Ring.ne_bot_of_isMaximal_of_not_isField hM hD

/-- When $D$ is not a field, $\mathrm{Max}(D)$ is in bijection with `MaximalSpectrum` of $D$. -/
def Ideal.maxSpectrum.equivMaximalSpectrum (hD : ¬ IsField D) :
    maxSpectrum D ≃ MaximalSpectrum D where
  toFun := maxSpectrum.toMaximalSpectrum
  invFun M := ⟨M.asIdeal, M.isMaximal,
    have := M.isMaximal; ne_bot_of_isMaximal_of_not_isField hD M.asIdeal⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Ideal.maxSpectrum.equivMaximalSpectrum` on $M \in \mathrm{Max}(D)$. -/
@[simp, grind =] lemma Ideal.maxSpectrum.equivMaximalSpectrum_apply (hD : ¬ IsField D)
    (M : maxSpectrum D) : maxSpectrum.equivMaximalSpectrum hD M = maxSpectrum.toMaximalSpectrum M :=
  rfl

/-- The underlying ideal of the inverse of `Ideal.maxSpectrum.equivMaximalSpectrum` at $M$ is
`M.asIdeal`. -/
@[simp, grind =] lemma Ideal.maxSpectrum.coe_equivMaximalSpectrum_symm_apply (hD : ¬ IsField D)
    (M : MaximalSpectrum D) :
    ((maxSpectrum.equivMaximalSpectrum hD).symm M : Ideal D) = M.asIdeal := rfl

/-- If $D$ is a field, then $\mathrm{Max}(D)$ is empty. -/
@[simp] lemma Ideal.maxSpectrum_eq_empty_of_isField (hD : IsField D) : maxSpectrum D = ∅ := by
  ext M; simp only [mem_maxSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; let : Field D := hD.toField; exact not_not.mpr (eq_bot_of_prime M)

/-- For a nontrivial commutative ring $D$, $\mathrm{Max}(D) = \emptyset$ iff $D$ is a field. -/
theorem Ideal.maxSpectrum_eq_empty_iff_isField [Nontrivial D] : maxSpectrum D = ∅ ↔ IsField D := by
  refine ⟨fun h ↦ ?_, maxSpectrum_eq_empty_of_isField⟩; by_contra hD
  obtain ⟨I, hI0, hI1⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hD
  obtain ⟨M, hM_max, hIM⟩ := exists_le_maximal I (ne_of_lt hI1)
  exact Set.eq_empty_iff_forall_notMem.mp h M ⟨hM_max, ne_of_gt (lt_of_lt_of_le hI0 hIM)⟩

section ExplicitRing
variable (D)
/-- For a nontrivial commutative ring $D$, $\mathrm{Max}(D)$ is nonempty iff $D$ is not a field. -/
theorem Ideal.maxSpectrum_nonempty_iff_not_isField [Nontrivial D] :
    (maxSpectrum D).Nonempty ↔ ¬ IsField D :=
  Set.ne_empty_iff_nonempty.symm.trans (not_congr maxSpectrum_eq_empty_iff_isField)

/-- An integral domain $D$ is *almost Dedekind* if $D_M$ is a DVR for all maximal $M \neq (0)$. -/
def IsAlmostDedekindDomain [IsDomain D] : Prop :=
  ∀ (M : Ideal D) [M.IsMaximal], M ≠ ⊥ → IsDiscreteValuationRing (Localization.AtPrime M)

/-- An integral domain $D$ is almost Dedekind iff $D_M$ is a DVR for every nonzero maximal ideal
$M$ of $D$. -/
@[grind =] lemma isAlmostDedekindDomain_iff [IsDomain D] : IsAlmostDedekindDomain D ↔
    ∀ (M : Ideal D) [M.IsMaximal], M ≠ ⊥ →
      IsDiscreteValuationRing (Localization.AtPrime M) := Iff.rfl

/-- An integral domain $D$ is almost Dedekind iff $D_M$ is a DVR for all $M \in \mathrm{Max}(D)$. -/
theorem isAlmostDedekindDomain_iff_maxSpectrum [IsDomain D] : IsAlmostDedekindDomain D ↔
    ∀ M : maxSpectrum D, IsDiscreteValuationRing (Localization.AtPrime M.val) :=
  ⟨fun h M ↦ h M.val M.property.2, fun h M _ hM0 ↦ h ⟨M, ⟨‹_›, hM0⟩⟩⟩

/-- Every Dedekind domain is an almost Dedekind domain. -/
theorem IsAlmostDedekindDomain.of_isDedekindDomain [IsDedekindDomain D] :
    IsAlmostDedekindDomain D := fun M _ hM0 ↦
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hM0 (Localization.AtPrime M)
end ExplicitRing

/-- Every field (represented as an integral domain satisfying `IsField`) is almost Dedekind. -/
theorem IsAlmostDedekindDomain.of_isField [IsDomain D] (hD : IsField D) :
    IsAlmostDedekindDomain D := fun M hM hM0 ↦
  False.elim (Set.eq_empty_iff_forall_notMem.mp (maxSpectrum_eq_empty_of_isField hD) M ⟨hM, hM0⟩)

/-- In an almost Dedekind domain $D$, every nonzero prime ideal is maximal. -/
theorem IsAlmostDedekindDomain.isMaximal_of_isPrime [IsDomain D] (hD : IsAlmostDedekindDomain D)
    {P : Ideal D} [hP : P.IsPrime] (hP0 : P ≠ ⊥) : P.IsMaximal := by
  obtain ⟨M, hM, hPM⟩ := exists_le_maximal P hP.ne_top
  have := hD M fun h ↦ hP0 (le_bot_iff.mp (h ▸ hPM))
  have hdisj : Disjoint (M.primeCompl : Set D) P :=
    Set.disjoint_left.mpr fun _ hx hxP ↦ hx (hPM hxP)
  have hp_max := (Ring.DimensionLEOne.principal_ideal_ring (Localization.AtPrime M)).maximalOfPrime
    ((Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors)).not.mpr hP0)
    (IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) P hP hdisj)
  have heq : P.map (algebraMap D (Localization.AtPrime M)) =
      M.map (algebraMap D (Localization.AtPrime M)) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M)]
    exact hp_max.eq_of_le (maximalIdeal.isMaximal _).ne_top (le_maximalIdeal hp_max.ne_top)
  exact (show P = M by
    rw [← IsLocalization.under_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hP
        hdisj, heq, IsLocalization.under_map_of_isPrime_disjoint M.primeCompl
        (Localization.AtPrime M) hM.isPrime (Set.disjoint_left.mpr fun _ hx hxM ↦ hx hxM)]) ▸ hM

/-- Every almost Dedekind domain has Krull dimension at most $1$. -/
theorem IsAlmostDedekindDomain.dimensionLEOne [IsDomain D] (hD : IsAlmostDedekindDomain D) :
    Ring.DimensionLEOne D := ⟨by intro _ hp0 _; exact hD.isMaximal_of_isPrime hp0⟩

open Polynomial in
/-- The polynomial ring $\mathbb{Z}[X]$ is not an almost Dedekind domain. -/
theorem Polynomial.not_isAlmostDedekindDomain_int : ¬ IsAlmostDedekindDomain ℤ[X] := by
  intro hD; let P : Ideal ℤ[X] := RingHom.ker constantCoeff
  have hP_prime : P.IsPrime := RingHom.ker_isPrime constantCoeff
  have hmax : P.IsMaximal := hD.isMaximal_of_isPrime
    fun hbot ↦ X_ne_zero (Ideal.mem_bot.mp (hbot ▸ (by simp [P] : (X : ℤ[X]) ∈ P)))
  let I : Ideal ℤ[X] := comap constantCoeff (span {(2 : ℤ)})
  have hlt : P < I := lt_of_le_of_ne (comap_mono bot_le) fun h ↦ by
    have h2 : (C 2 : ℤ[X]) ∈ I := by simp [I]
    rw [← h, RingHom.mem_ker, constantCoeff_apply, coeff_C_zero] at h2; omega
  refine hlt.ne (hmax.eq_of_le (fun htop ↦ ?_) hlt.le)
  rcases mem_span_singleton.mp (by simpa [I] using (htop.symm ▸ Submodule.mem_top : (1 : ℤ[X]) ∈ I)
    : (1 : ℤ) ∈ span {(2 : ℤ)}) with ⟨c, hc⟩; omega

/-- There exists an integral domain that is an almost Dedekind domain. -/
theorem exists_nontrivial_isAlmostDedekindDomain :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), IsAlmostDedekindDomain R :=
  ⟨ℤ, inferInstance, inferInstance, IsAlmostDedekindDomain.of_isDedekindDomain ℤ⟩

/-- There exists an integral domain that is not an almost Dedekind domain. -/
theorem exists_nontrivial_not_isAlmostDedekindDomain :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), ¬ IsAlmostDedekindDomain R :=
  ⟨Polynomial ℤ, inferInstance, inferInstance, Polynomial.not_isAlmostDedekindDomain_int⟩
end AlmostDedekind

section DVRCriterion
open Ideal IsLocalRing

/-- In a local commutative ring with maximal ideal $(\varpi)$, every element not divisible by
$\varpi^n$ has the form $u \varpi^j$ for a unit $u$ and $j < n$. -/
theorem exists_isUnit_mul_pow_of_not_pow_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {ϖ : R} (hmax : maximalIdeal R = span {ϖ}) :
    ∀ (n : ℕ) {a : R}, ¬ (ϖ ^ n ∣ a) → ∃ j < n, ∃ u : R, IsUnit u ∧ a = u * ϖ ^ j
  | 0, a, hndvd => False.elim (hndvd ⟨a, (one_mul a).symm.trans (by rw [pow_zero])⟩)
  | n + 1, a, hndvd => by
    by_cases ha : a ∈ maximalIdeal R
    · rcases mem_span_singleton.mp (hmax ▸ ha) with ⟨b, rfl⟩
      have hndvd_b : ¬ (ϖ ^ n ∣ b) := fun ⟨c, hc⟩ ↦ hndvd ⟨c, by rw [hc, pow_succ', mul_assoc]⟩
      obtain ⟨j, hj, u, hu, rfl⟩ := exists_isUnit_mul_pow_of_not_pow_dvd hmax n hndvd_b
      exact ⟨j + 1, Nat.succ_lt_succ hj, u, hu,
        by rw [pow_succ', ← mul_assoc, mul_comm ϖ u, mul_assoc]⟩
    · exact ⟨0, Nat.succ_pos n, a, notMem_maximalIdeal.mp ha, by rw [pow_zero, mul_one]⟩

/-- In a local domain with maximal ideal $(\varpi)$ and $\varpi \neq 0$, $\bigcap_n (\varpi^n)$
is prime. -/
theorem isPrime_iInf_span_pow {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {ϖ : R} (hmax : maximalIdeal R = span {ϖ}) (hϖ0 : ϖ ≠ 0) :
    (⨅ n : ℕ, span ({ϖ ^ n} : Set R)).IsPrime := by
  have hϖu : ¬ IsUnit ϖ := fun hu ↦ notMem_maximalIdeal.mpr hu (hmax ▸ subset_span rfl)
  refine isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := mem_iInf.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _) 1
    rw [pow_one, mem_span_singleton] at h1; exact hϖu (isUnit_of_dvd_one h1)
  · by_contra! hnot; rcases hnot with ⟨ha, hb⟩
    rw [mem_iInf] at ha hb hab; push Not at ha hb; rcases ha, hb with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    obtain ⟨j, _, u, hu, rfl⟩ :=
      exists_isUnit_mul_pow_of_not_pow_dvd hmax m (mem_span_singleton.not.mp hm)
    obtain ⟨k, _, v, hv, rfl⟩ :=
      exists_isUnit_mul_pow_of_not_pow_dvd hmax n (mem_span_singleton.not.mp hn)
    have hdvd := mem_span_singleton.mp (hab (j + k + 1))
    have h2 : u * ϖ ^ j * (v * ϖ ^ k) = ϖ ^ (j + k) * (u * v) := by rw [pow_add]; ring
    rw [pow_succ ϖ (j + k), h2, mul_dvd_mul_iff_left (pow_ne_zero (j + k) hϖ0)] at hdvd
    exact hϖu (isUnit_of_dvd_unit hdvd (hu.mul hv))

/-- A local domain with maximal ideal $(\varpi)$, $\varpi \neq 0$, and $\bigcap_n (\varpi^n) = (0)$
is a DVR. -/
theorem isDiscreteValuationRing_of_maximalIdeal_eq_span_of_iInf_eq_bot
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] {ϖ : R}
    (hmax : maximalIdeal R = span {ϖ}) (hϖ0 : ϖ ≠ 0)
    (hiInf : (⨅ n : ℕ, span ({ϖ ^ n} : Set R)) = ⊥) : IsDiscreteValuationRing R := by
  have hex {a : R} (ha0 : a ≠ 0) : ∃ j : ℕ, ∃ u : R, IsUnit u ∧ a = u * ϖ ^ j := by
    have ha_not : a ∉ (⨅ n : ℕ, span ({ϖ ^ n} : Set R)) := by rw [hiInf, mem_bot]; exact ha0
    rw [mem_iInf] at ha_not; push Not at ha_not; rcases ha_not with ⟨n, hn⟩
    let ⟨j, _, u, hu, ha⟩ :=
      exists_isUnit_mul_pow_of_not_pow_dvd hmax n (mem_span_singleton.not.mp hn)
    exact ⟨j, u, hu, ha⟩
  have : IsPrincipalIdealRing R := ⟨fun I ↦ by
    classical
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact ⟨0, by simp⟩
    · obtain ⟨a₀, ha₀I, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have hne : ∃ j : ℕ, ∃ a ∈ I, ∃ u : R, IsUnit u ∧ a = u * ϖ ^ j :=
        let ⟨j, u, hu, ha₀⟩ := hex ha₀0; ⟨j, a₀, ha₀I, u, hu, ha₀⟩
      obtain ⟨a₁, ha₁I, u₁, ⟨u₁, rfl⟩, ha₁_eq⟩ := Nat.find_spec hne
      have hpow_mem : ϖ ^ Nat.find hne ∈ I :=
        (by rw [ha₁_eq, ← mul_assoc, Units.inv_mul, one_mul] : ϖ ^ Nat.find hne = ↑u₁⁻¹ * a₁) ▸
          I.mul_mem_left (↑u₁⁻¹) ha₁I
      refine ⟨ϖ ^ Nat.find hne, le_antisymm (fun y hyI ↦ mem_span_singleton.mpr ?_)
        ((span_singleton_le_iff_mem I).mpr hpow_mem)⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · exact dvd_zero _
      · obtain ⟨k, v, hv, rfl⟩ := hex hy0
        exact dvd_mul_of_dvd_right
          (pow_dvd_pow ϖ (Nat.find_min' hne ⟨v * ϖ ^ k, hyI, v, hv, rfl⟩)) v⟩
  exact { not_a_field' := by rw [hmax, ne_eq, span_singleton_eq_bot]; exact hϖ0 }
end DVRCriterion

section LocalVal
open Ideal IsDiscreteValuationRing IsLocalRing

/-- The extended local valuation $v_M(I) = \sup \{k \in \mathbb{N} \mid I \subseteq M^k\}$. -/
noncomputable def Ideal.localVal (D : Type*) [CommRing D] (M I : Ideal D) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | I ≤ M ^ k})

/-- Definitional characterization of the extended local valuation `Ideal.localVal`. -/
lemma Ideal.localVal_def (D : Type*) [CommRing D] (M I : Ideal D) :
    localVal D M I = sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | I ≤ M ^ k}) := rfl

/-- The ideal valuation function $\nu_I : \mathrm{Max}(D) \to \mathbb{N} \cup \{\infty\}$. -/
noncomputable def Ideal.idealValFunc (D : Type*) [CommRing D] (I : Ideal D) : maxSpectrum D → ℕ∞ :=
  fun M ↦ localVal D M.val I

/-- Definitional characterization of the ideal valuation function `Ideal.idealValFunc`. -/
lemma Ideal.idealValFunc_def (D : Type*) [CommRing D] (I : Ideal D) :
    idealValFunc D I = fun M ↦ localVal D M.val I := rfl
variable {D : Type*} [CommRing D]
/-- Evaluation of `Ideal.idealValFunc D I` at $M \in \mathrm{Max}(D)$ gives $v_M(I)$. -/
@[simp, grind =] lemma Ideal.idealValFunc_apply (I : Ideal D) (M : maxSpectrum D) :
    idealValFunc D I M = localVal D M.val I := rfl

/-- For ideals $M, I \subseteq D$ and $k \in \mathbb{N}$, $k \le v_M(I) \iff I \subseteq M^k$. -/
@[simp, grind =] theorem Ideal.coe_le_localVal_iff {M I : Ideal D} {k : ℕ} :
    (k : ℕ∞) ≤ localVal D M I ↔ I ≤ M ^ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup ⟨k, h, rfl⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [one_eq_top]
  · by_contra hnot
    refine absurd (Nat.cast_le.mp (le_trans h (sSup_le ?_ : localVal D M I ≤ ↑(k - 1)))) (by omega)
    rintro _ ⟨m, hm, rfl⟩; rw [Nat.cast_le]; by_contra! hlt
    exact hnot (le_trans hm (pow_le_pow_right (by omega)))

private lemma Ideal.localVal_eq_top_of_forall_le_pow {M I : Ideal D} (h : ∀ k : ℕ, I ≤ M ^ k) :
    localVal D M I = ⊤ := by
  by_contra hne; lift localVal D M I to ℕ using hne with k hk
  exact Nat.not_succ_le_self k (Nat.cast_le.mp (hk ▸ coe_le_localVal_iff.mpr (h (k + 1))))

/-- The extended local valuation of the zero ideal at any ideal $M$ is $\infty$. -/
@[simp, grind =] theorem Ideal.localVal_bot (M : Ideal D) : localVal D M ⊥ = ⊤ :=
  localVal_eq_top_of_forall_le_pow fun _ ↦ bot_le

/-- The extended local valuation of any ideal at the unit ideal $\top$ is $\infty$. -/
@[simp, grind =] theorem Ideal.localVal_top_left (I : Ideal D) : localVal D ⊤ I = ⊤ :=
  localVal_eq_top_of_forall_le_pow fun _ ↦ by rw [← one_eq_top, one_pow, one_eq_top]; exact le_top

/-- A bijective ring homomorphism preserves extended local ideal valuations. -/
theorem Ideal.localVal_map_of_bijective {T : Type*} [CommRing T] {f : D →+* T}
    (hf : Function.Bijective f) (M I : Ideal D) :
    localVal T (M.map f) (I.map f) = localVal D M I := by
  have hle (k : ℕ) : I.map f ≤ (M.map f) ^ k ↔ I ≤ M ^ k := by
    rw [← Ideal.map_pow, map_le_iff_le_comap, comap_map_of_bijective f hf]
  simp only [localVal_def, hle]

/-- For ideals $M, I \subseteq D$ and $k \in \mathbb{N}$, $k < v_M(I) \iff I \subseteq M^{k+1}$. -/
@[simp, grind =] theorem Ideal.coe_lt_localVal_iff {M I : Ideal D} {k : ℕ} :
    (k : ℕ∞) < localVal D M I ↔ I ≤ M ^ (k + 1) := by
  rw [← coe_le_localVal_iff, Nat.cast_add, Nat.cast_one,
    ENat.add_one_le_iff (ENat.natCast_ne_top k)]

/-- For ideals $M, I \subseteq D$, $v_M(I) < \infty$ iff $\{k \mid I \subseteq M^k\}$ is bounded. -/
theorem Ideal.localVal_lt_top_iff {M I : Ideal D} :
    localVal D M I < ⊤ ↔ BddAbove {k : ℕ | I ≤ M ^ k} := by
  refine ⟨fun hlt ↦ ?_, fun ⟨B, hB⟩ ↦ lt_of_le_of_lt (sSup_le ?_) (ENat.natCast_lt_top B)⟩
  · lift localVal D M I to ℕ using hlt.ne with n hn
    exact ⟨n, fun k hk ↦ Nat.cast_le.mp (hn ▸ coe_le_localVal_iff.mpr hk)⟩
  · rintro _ ⟨k, hk, rfl⟩; exact Nat.cast_le.mpr (hB hk)

/-- If $\{k \mid I \subseteq M^k\}$ is bounded above, $I \subseteq M^{\mathrm{toNat}(v_M(I))}$. -/
theorem Ideal.le_pow_toNat_localVal {M I : Ideal D} (hbdd : BddAbove {k : ℕ | I ≤ M ^ k}) :
    I ≤ M ^ (localVal D M I).toNat := by
  rw [← coe_le_localVal_iff, ENat.natCast_toNat (localVal_lt_top_iff.mpr hbdd).ne]

/-- For a maximal ideal $M$ of $D$ and $k \in \mathbb{N}$, $(M^k D_M) \cap D = M^k$. -/
theorem Ideal.under_map_pow_of_isMaximal (M : Ideal D) [M.IsMaximal] (k : ℕ) :
    ((M ^ k).map (algebraMap D (Localization.AtPrime M))).under D = M ^ k := by
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M),
    IsLocalization.AtPrime.under_maximalIdeal_pow M]

/-- For a maximal ideal $M$ of $D$, $I \subseteq M^k$ iff $I D_M \subseteq (M D_M)^k$. -/
theorem Ideal.le_pow_iff_map_le_maximalIdeal_pow (M I : Ideal D) [hM : M.IsMaximal] (k : ℕ) :
    I ≤ M ^ k ↔ I.map (algebraMap D (Localization.AtPrime M)) ≤
      (maximalIdeal (Localization.AtPrime M)) ^ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow]
    exact map_mono h
  · rw [← under_map_pow_of_isMaximal M k]; refine le_trans le_comap_map (comap_mono ?_)
    rwa [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M)]

private lemma Ideal.le_pow_of_le_sq {M : Ideal D} (hle2 : M ≤ M ^ 2) : ∀ k : ℕ, M ≤ M ^ k
  | 0 => by simp
  | k + 1 => pow_succ M k ▸ le_trans hle2 (sq M ▸ mul_mono_left (le_pow_of_le_sq hle2 k))

/-- For maximal ideals $M, N$ with $\{k \mid M \subseteq N^k\}$ bounded above, $v_N(M) \le 1$. -/
theorem Ideal.localVal_le_one_of_isMaximal {M N : Ideal D}
    (hM : M.IsMaximal) (hN : N.IsMaximal) (hbdd : BddAbove {k : ℕ | M ≤ N ^ k}) :
    localVal D N M ≤ 1 := by
  by_contra! hlt; have hle2 : M ≤ N ^ 2 := coe_lt_localVal_iff.mp (by exact_mod_cast hlt)
  obtain rfl : M = N := hM.eq_of_le hN.ne_top (le_trans hle2 (pow_le_self two_ne_zero))
  rcases hbdd with ⟨B, hB⟩; exact Nat.not_succ_le_self B (hB (le_pow_of_le_sq hle2 (B + 1)))

/-- In a domain, no nonzero finitely generated maximal ideal satisfies $M \subseteq M^2$. -/
theorem Ideal.not_le_sq_of_isMaximal_of_fg [IsDomain D] {M : Ideal D} (hM : M.IsMaximal)
    (hM0 : M ≠ ⊥) (hFG : M.FG) : ¬ M ≤ M ^ 2 := fun hle ↦ by
  obtain ⟨r, hrM, hrann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M M hFG
    (by rwa [smul_eq_mul, ← sq])
  obtain ⟨x, hxM, hx0⟩ := M.ne_bot_iff.mp hM0
  rw [(mul_eq_zero.mp (hrann x hxM)).resolve_right hx0, zero_sub, neg_mem_iff] at hrM
  exact hM.ne_top ((eq_top_iff_one M).mpr hrM)

/-- For maximal ideals $M, N$ of a domain with $M \neq (0)$ finitely generated, $v_N(M) \le 1$. -/
theorem Ideal.localVal_le_one_of_isMaximal_of_fg [IsDomain D] {M N : Ideal D} (hM : M.IsMaximal)
    (hM0 : M ≠ ⊥) (hFG : M.FG) (hN : N.IsMaximal) : localVal D N M ≤ 1 := by
  refine localVal_le_one_of_isMaximal hM hN ⟨1, fun k hk ↦ ?_⟩; by_contra! hlt
  have hle2 : M ≤ N ^ 2 := le_trans hk (pow_le_pow_right hlt)
  have hMN : M = N := hM.eq_of_le hN.ne_top (le_trans hle2 (pow_le_self two_ne_zero))
  exact not_le_sq_of_isMaximal_of_fg hM hM0 hFG (hMN ▸ hle2)

/-- In a domain $D$, for maximal $M$ with $D_M$ a DVR and $I \neq (0)$, $\{k \mid I \subseteq M^k\}$
is bounded above. -/
theorem Ideal.bddAbove_pow_le_of_dvr [IsDomain D] (M I : Ideal D) [M.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime M)] (hI : I ≠ ⊥) :
    BddAbove {k : ℕ | I ≤ M ^ k} := by
  obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hI
  let x := algebraMap D (Localization.AtPrime M) a
  have hx0 : x ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors)).mpr ha0
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible (Localization.AtPrime M)
  obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hx0 hϖ; refine ⟨n, fun k hk ↦ ?_⟩
  have hmem : x ∈ (maximalIdeal (Localization.AtPrime M)) ^ k := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow]
    exact mem_map_of_mem _ (hk haI)
  rw [hϖ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton,
    ← addVal_le_iff_dvd, hϖ.addVal_pow, addVal_def x u hϖ n hu] at hmem
  exact WithTop.coe_le_coe.mp hmem

/-- In a domain $D$, for maximal $M$ with $D_M$ a DVR and $I \neq (0)$, $v_M(I) < \infty$. -/
theorem Ideal.localVal_lt_top_of_dvr [IsDomain D] (M I : Ideal D) [M.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime M)] (hI : I ≠ ⊥) : localVal D M I < ⊤ :=
  localVal_lt_top_iff.mpr (bddAbove_pow_le_of_dvr M I hI)

/-- In an almost Dedekind domain, $v_M(I) < \infty$ for $M \in \mathrm{Max}(D)$ and $I \neq (0)$. -/
theorem IsAlmostDedekindDomain.localVal_lt_top [IsDomain D] (hD : IsAlmostDedekindDomain D)
    {M I : Ideal D} (hM : M ∈ maxSpectrum D) (hI : I ≠ ⊥) : localVal D M I < ⊤ := by
  have : M.IsMaximal := hM.1; have := hD M hM.2; exact localVal_lt_top_of_dvr M I hI

/-- If $D_M$ is a DVR at maximal $M$ and $I \neq (0)$,
$I D_M = \mathfrak{m}_M^{\mathrm{toNat}(v_M(I))}$. -/
theorem Ideal.map_eq_maximalIdeal_pow_toNat_localVal [IsDomain D] (M I : Ideal D) [M.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime M)] (hI : I ≠ ⊥) :
    I.map (algebraMap D (Localization.AtPrime M)) =
      (maximalIdeal (Localization.AtPrime M)) ^ (localVal D M I).toNat := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible (Localization.AtPrime M)
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible
    ((Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors)).not.mpr hI) hϖ
  have hn' : I.map (algebraMap D (Localization.AtPrime M)) =
      (maximalIdeal (Localization.AtPrime M)) ^ n := by
    rw [hn, hϖ.maximalIdeal_eq, span_singleton_pow]
  have hbdd := bddAbove_pow_le_of_dvr M I hI
  have h1 := (le_pow_iff_map_le_maximalIdeal_pow M I _).mp (le_pow_toNat_localVal hbdd)
  rw [hn', ← idealOrderIsoENat_symm_apply_coe, ← idealOrderIsoENat_symm_apply_coe,
    (idealOrderIsoENat (Localization.AtPrime M)).symm.le_iff_le] at h1
  have h2 : n ≤ (localVal D M I).toNat := (Nat.cast_le (α := ℕ∞)).mp <| by
    rw [ENat.natCast_toNat (localVal_lt_top_iff.mpr hbdd).ne, coe_le_localVal_iff,
      le_pow_iff_map_le_maximalIdeal_pow, hn']
  rw [hn', le_antisymm (WithTop.coe_le_coe.mp h1) h2]

/-- If $D_M$ is a DVR at maximal $M$ and $I \neq 0$, $I D_M = \mathfrak{m}_M^k \iff v_M(I) = k$. -/
theorem Ideal.map_eq_maximalIdeal_pow_iff_localVal_eq [IsDomain D] (M I : Ideal D) [M.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime M)] (hI : I ≠ ⊥) (k : ℕ) :
    I.map (algebraMap D (Localization.AtPrime M)) =
      (maximalIdeal (Localization.AtPrime M)) ^ k ↔ localVal D M I = k := by
  have hlt : localVal D M I < ⊤ := localVal_lt_top_of_dvr M I hI
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hiso := congr_arg (idealOrderIsoENat (Localization.AtPrime M))
      ((map_eq_maximalIdeal_pow_toNat_localVal M I hI).symm.trans hk)
    rw [← idealOrderIsoENat_symm_apply_coe, ← idealOrderIsoENat_symm_apply_coe,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hiso
    rw [← ENat.natCast_toNat hlt.ne, WithTop.coe_inj.mp hiso]
  · rw [← (by rw [hk, ENat.toNat_natCast] : (localVal D M I).toNat = k),
      map_eq_maximalIdeal_pow_toNat_localVal M I hI]

/-- In an almost Dedekind domain, for maximal $M \neq (0)$ and $I \neq (0)$,
$I D_M = (M D_M)^{\mathrm{toNat}(v_M(I))}$. -/
theorem IsAlmostDedekindDomain.map_eq_maximalIdeal_pow_toNat_localVal [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M I : Ideal D) [M.IsMaximal] (hM0 : M ≠ ⊥) (hI : I ≠ ⊥) :
    I.map (algebraMap D (Localization.AtPrime M)) =
      (maximalIdeal (Localization.AtPrime M)) ^ (localVal D M I).toNat := by
  have := hD M hM0; exact Ideal.map_eq_maximalIdeal_pow_toNat_localVal M I hI

/-- In an almost Dedekind domain, for maximal $M \neq (0)$ and $I \neq (0)$,
$I D_M = (M D_M)^k \iff v_M(I) = k$. -/
theorem IsAlmostDedekindDomain.map_eq_maximalIdeal_pow_iff_localVal_eq [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M I : Ideal D) [M.IsMaximal] (hM0 : M ≠ ⊥) (hI : I ≠ ⊥)
    (k : ℕ) :
    I.map (algebraMap D (Localization.AtPrime M)) =
      (maximalIdeal (Localization.AtPrime M)) ^ k ↔ localVal D M I = k := by
  have := hD M hM0; exact Ideal.map_eq_maximalIdeal_pow_iff_localVal_eq M I hI k

/-- In a Dedekind domain $D$, the extended local valuation of a nonzero ideal $I$ at a height-one
prime $v$ equals the multiplicity of $v$ in the prime factorization of $I$. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.localVal_eq_count [IsDedekindDomain D]
    (v : _root_.IsDedekindDomain.HeightOneSpectrum D) {I : Ideal D} (hI : I ≠ ⊥) :
    Ideal.localVal D v.asIdeal I =
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℕ∞) :=
  le_antisymm (not_lt.mp fun hlt ↦ Nat.not_succ_le_self _
      ((v.le_count_associates_iff_le_pow hI _).mpr (Ideal.coe_lt_localVal_iff.mp hlt)))
    (Ideal.coe_le_localVal_iff.mpr ((v.le_count_associates_iff_le_pow hI _).mp le_rfl))
end LocalVal

section CriticalMaximal
open Ideal IsDiscreteValuationRing IsLocalRing
variable {D : Type*} [CommRing D]

/-- In an almost Dedekind domain, $I \neq (0)$ is radical iff $I \not\subseteq N^2$ for all
$N \in \mathrm{Max}(D)$. -/
theorem IsAlmostDedekindDomain.radical_eq_self_iff [IsDomain D] (hD : IsAlmostDedekindDomain D)
    {I : Ideal D} (hI : I ≠ ⊥) : I.radical = I ↔ ∀ N ∈ maxSpectrum D, ¬ I ≤ N ^ 2 := by
  refine ⟨fun hrad N hN hIN ↦ ?_, fun hnot ↦ le_antisymm (fun x hx ↦ ?_) le_radical⟩
  · have : N.IsMaximal := hN.1; have := hD N hN.2
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible (Localization.AtPrime N)
    obtain ⟨a, s, hϖ_eq⟩ := IsLocalization.exists_mk'_eq N.primeCompl ϖ
    let m := (localVal D N I).toNat
    have hm : IsLocalization.mk' (Localization.AtPrime N) (a ^ m) (s ^ m) ∈
        I.map (algebraMap D (Localization.AtPrime N)) := by
      rw [IsLocalization.mk'_pow, hϖ_eq, Ideal.map_eq_maximalIdeal_pow_toNat_localVal N I hI,
        hϖ.maximalIdeal_eq, span_singleton_pow]; exact mem_span_singleton_self _
    rcases (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mp hm with ⟨t, ht, hta⟩
    have h3 : ϖ ∈ (I.radical).map (algebraMap D (Localization.AtPrime N)) := hϖ_eq ▸
      (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mpr
        ⟨t, ht, m + 1, (by ring : (t * a) ^ (m + 1) = t ^ m * a * (t * a ^ m)) ▸
          I.mul_mem_left _ hta⟩
    have hmem2 := (le_pow_iff_map_le_maximalIdeal_pow N I 2).mp hIN (hrad ▸ h3)
    rw [hϖ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton,
      ← addVal_le_iff_dvd, hϖ.addVal_pow, addVal_uniformizer hϖ] at hmem2
    exact absurd (WithTop.coe_le_coe.mp hmem2) (by decide)
  · suffices hJ : I.colon {x} = ⊤ by
      simpa using Submodule.mem_colon_singleton.mp (hJ ▸ Submodule.mem_top : (1 : D) ∈ I.colon {x})
    by_contra hJ_ne
    obtain ⟨N, hN_max, hJN⟩ := exists_le_maximal (I.colon {x}) hJ_ne
    have hN0 : N ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.mp (hbot ▸ le_trans
      (fun y hy ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hy)) hJN))
    have := hD N hN0; have hlt_top : localVal D N I < ⊤ := localVal_lt_top_of_dvr N I hI
    have hval_le : (localVal D N I).toNat ≤ 1 := not_lt.mp fun hlt ↦ hnot N ⟨hN_max, hN0⟩
      (coe_le_localVal_iff.mp (le_trans (Nat.cast_le.mpr hlt) (ENat.natCast_toNat hlt_top.ne).le))
    have hrad_map : (I.map (algebraMap D (Localization.AtPrime N))).radical =
        I.map (algebraMap D (Localization.AtPrime N)) := by
      rw [Ideal.map_eq_maximalIdeal_pow_toNat_localVal N I hI]
      interval_cases (localVal D N I).toNat
      · simp [one_eq_top]
      · rw [pow_one]; exact (maximalIdeal.isMaximal _).isPrime.radical
    obtain ⟨m, hxm⟩ := hx
    rcases (IsLocalization.algebraMap_mem_map_algebraMap_iff N.primeCompl
        (Localization.AtPrime N) I x).mp
      (hrad_map ▸ ⟨m, map_pow (algebraMap D (Localization.AtPrime N)) x m ▸
        mem_map_of_mem _ hxm⟩) with ⟨s, hs, hsx⟩
    exact hs (hJN (Submodule.mem_colon_singleton.mpr (by simpa [mul_comm] using hsx)))

/-- An ideal $M$ of $D$ is a *critical maximal ideal* if $M \in \mathrm{Max}(D)$ and every finitely
generated ideal $I \subseteq M$ lies in $N^2$ for some $N \in \mathrm{Max}(D)$. -/
def Ideal.IsCriticalMaximal (M : Ideal D) : Prop :=
  M ∈ maxSpectrum D ∧ ∀ I : Ideal D, I.FG → I ≤ M → ∃ N ∈ maxSpectrum D, I ≤ N ^ 2

/-- Characterization of a critical maximal ideal $M$ of $D$. -/
@[grind =] lemma Ideal.isCriticalMaximal_iff {M : Ideal D} : IsCriticalMaximal M ↔
    M ∈ maxSpectrum D ∧ ∀ I : Ideal D, I.FG → I ≤ M → ∃ N ∈ maxSpectrum D, I ≤ N ^ 2 := Iff.rfl

/-- An ideal $M$ of $D$ is a *radical-critical maximal ideal* if $M \in \mathrm{Max}(D)$ and $M$
contains no nonzero finitely generated radical ideal of $D$. -/
def Ideal.IsCriticalMaximalRad (M : Ideal D) : Prop :=
  M ∈ maxSpectrum D ∧ ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → I.radical ≠ I

/-- Characterization of a radical-critical maximal ideal $M$ of $D$. -/
@[grind =] lemma Ideal.isCriticalMaximalRad_iff {M : Ideal D} : IsCriticalMaximalRad M ↔
    M ∈ maxSpectrum D ∧ ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → I.radical ≠ I := Iff.rfl

variable (D) in
/-- The *critical spectrum* $\mathrm{Crit}(D)$ of critical maximal ideals of $D$. -/
def Ideal.critSpectrum : Set (Ideal D) := {M | IsCriticalMaximal M}

variable (D) in
/-- Definitional characterization of the critical spectrum $\mathrm{Crit}(D)$. -/
lemma Ideal.critSpectrum_def : critSpectrum D = {M : Ideal D | IsCriticalMaximal M} := rfl

/-- An ideal $M$ of $D$ belongs to $\mathrm{Crit}(D)$ iff $M$ is a critical maximal ideal. -/
@[simp, grind =] lemma Ideal.mem_critSpectrum_iff {M : Ideal D} :
    M ∈ critSpectrum D ↔ IsCriticalMaximal M := Iff.rfl

/-- In an almost Dedekind domain, criticality and radical-criticality coincide. -/
theorem IsAlmostDedekindDomain.isCriticalMaximal_iff_isCriticalMaximalRad [IsDomain D]
    (hD : IsAlmostDedekindDomain D) {M : Ideal D} :
    IsCriticalMaximal M ↔ IsCriticalMaximalRad M := by
  refine and_congr_right fun hM ↦ ⟨fun h I hFG hI0 hIM ↦ ?_, fun h I hFG hIM ↦ ?_⟩
  · rw [Ne, hD.radical_eq_self_iff hI0]; push Not; exact h I hFG hIM
  · rcases eq_or_ne I ⊥ with rfl | hI0
    · exact ⟨M, hM, bot_le⟩
    · have hrad := h I hFG hI0 hIM; rw [Ne, hD.radical_eq_self_iff hI0] at hrad
      push Not at hrad; exact hrad

/-- In an integral domain $D$, no principal ideal is a critical maximal ideal. -/
theorem Ideal.not_isCriticalMaximal_of_isPrincipal [IsDomain D] {M : Ideal D} [hP : M.IsPrincipal] :
    ¬ IsCriticalMaximal M := by
  rintro ⟨⟨hM_max, hM_ne_bot⟩, hcrit⟩; obtain ⟨x, hxM⟩ := hP.principal
  obtain ⟨N, ⟨hN_max, _⟩, hMN2⟩ := hcrit M ⟨{x}, by simpa using hxM.symm⟩ le_rfl
  obtain rfl : M = N := hM_max.eq_of_le hN_max.ne_top (le_trans hMN2 (pow_le_self two_ne_zero))
  have hx0 : x ≠ 0 := fun h ↦ hM_ne_bot (by simp [hxM, h])
  have hx_mem : x ∈ M ^ 2 := hMN2 (hxM ▸ mem_span_singleton_self x)
  rw [hxM, span_singleton_pow, mem_span_singleton] at hx_mem; rcases hx_mem with ⟨y, hy⟩
  have h1 : x * 1 = x * (x * y) := by rw [mul_one, ← mul_assoc, ← sq, ← hy]
  exact hM_max.ne_top (hxM ▸ span_singleton_eq_top.mpr
    (isUnit_iff_exists_inv.mpr ⟨y, (mul_left_cancel₀ hx0 h1).symm⟩))

/-- In a commutative ring $D$, no finitely generated ideal is a radical-critical maximal ideal. -/
theorem Ideal.not_isCriticalMaximalRad_of_fg {M : Ideal D} (hFG : M.FG) :
    ¬ IsCriticalMaximalRad M :=
  fun ⟨⟨hM_max, hM_ne_bot⟩, hrad⟩ ↦ hrad M hFG hM_ne_bot le_rfl hM_max.isPrime.radical

/-- In an almost Dedekind domain $D$, no finitely generated ideal is a critical maximal ideal. -/
theorem IsAlmostDedekindDomain.not_isCriticalMaximal_of_fg [IsDomain D]
    (hD : IsAlmostDedekindDomain D) {M : Ideal D} (hFG : M.FG) : ¬ IsCriticalMaximal M :=
  (hD.isCriticalMaximal_iff_isCriticalMaximalRad).not.mpr (not_isCriticalMaximalRad_of_fg hFG)

variable (D) in
/-- In any principal ideal domain $D$, the critical spectrum $\mathrm{Crit}(D)$ is empty. -/
@[simp] theorem Ideal.critSpectrum_eq_empty_of_isPrincipalIdealRing
    [IsDomain D] [IsPrincipalIdealRing D] : critSpectrum D = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ not_isCriticalMaximal_of_isPrincipal

section ExplicitSP
variable (D)
/-- A commutative ring $D$ is an *SP-domain* if every nonzero ideal factors into radical ideals. -/
def IsSPDomain : Prop :=
  ∀ I : Ideal D, I ≠ ⊥ → ∃ L : Multiset (Ideal D), (∀ J ∈ L, J.radical = J) ∧ L.prod = I

/-- A commutative ring $D$ is an SP-domain iff every nonzero ideal factors into radical ideals. -/
@[grind =] lemma isSPDomain_iff : IsSPDomain D ↔
    ∀ I : Ideal D, I ≠ ⊥ → ∃ L : Multiset (Ideal D), (∀ J ∈ L, J.radical = J) ∧ L.prod = I :=
  Iff.rfl

/-- Every Dedekind domain is an SP-domain. -/
theorem IsSPDomain.of_isDedekindDomain [IsDedekindDomain D] : IsSPDomain D := by
  classical
  refine fun I hI ↦ ⟨UniqueFactorizationMonoid.factors I, fun P hP ↦ ?_,
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hI)⟩
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor P hP
  exact Ideal.IsMaximal.isPrime ⟨⟨mt Ideal.isUnit_iff.mpr hirr.not_isUnit, fun J hJ ↦ by
    obtain ⟨_, _, hunit, P_eq⟩ := Ideal.dvdNotUnit_iff_lt.mpr hJ
    exact Ideal.isUnit_iff.mp ((hirr.isUnit_or_isUnit P_eq).resolve_right hunit)⟩⟩ |>.radical

/-- Every principal ideal domain is an SP-domain. -/
theorem IsSPDomain.of_isPrincipalIdealRing [IsDomain D] [IsPrincipalIdealRing D] : IsSPDomain D :=
  IsSPDomain.of_isDedekindDomain D
end ExplicitSP

/-- Every field (represented as a commutative ring satisfying `IsField`) is an SP-domain. -/
theorem IsSPDomain.of_isField (hF : IsField D) : IsSPDomain D := by
  let : Field D := hF.toField
  exact fun I hI ↦ (eq_bot_or_eq_top I).resolve_left hI ▸ ⟨0, by simp, by simp [one_eq_top]⟩

/-- In an integral domain $D$ that is an SP-domain, no ideal is a radical-critical maximal ideal. -/
theorem IsSPDomain.not_isCriticalMaximalRad [IsDomain D] (hSP : IsSPDomain D) (M : Ideal D) :
    ¬ IsCriticalMaximalRad M := by
  rintro ⟨⟨hM_max, hM_ne_bot⟩, hrad⟩; obtain ⟨x, hxM, hx0⟩ := M.ne_bot_iff.mp hM_ne_bot
  have hspan_ne : span {x} ≠ (⊥ : Ideal D) := mt span_singleton_eq_bot.mp hx0
  obtain ⟨L, hL_rad, hL_prod⟩ := hSP (span {x}) hspan_ne
  obtain ⟨J, hJL, hJM⟩ := (IsPrime.multiset_prod_le hM_max.isPrime).mp
    (hL_prod.symm ▸ (span_singleton_le_iff_mem M).mpr hxM)
  classical
  have hmul : J * (L.erase J).prod = span {x} := by rw [Multiset.prod_erase hJL, hL_prod]
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ hspan_ne (by rw [← hmul, hbot, Submodule.bot_mul])
  have hex {w : D} (hw : w ∈ J * (L.erase J).prod) :
      ∃ I' : Ideal D, I'.FG ∧ I' ≤ J ∧ w ∈ I' * (L.erase J).prod :=
    Submodule.mul_induction_on hw
      (fun a ha b hb ↦ ⟨span {a}, ⟨{a}, by simp⟩, (span_singleton_le_iff_mem J).mpr ha,
        Submodule.mul_mem_mul (mem_span_singleton_self a) hb⟩)
      (fun _ _ ⟨I₁, ⟨s₁, hs₁⟩, hle₁, hx₁⟩ ⟨I₂, ⟨s₂, hs₂⟩, hle₂, hx₂⟩ ↦
        ⟨I₁ ⊔ I₂, ⟨s₁ ∪ s₂, by rw [Finset.coe_union, span_union, hs₁, hs₂]⟩, sup_le hle₁ hle₂,
          add_mem (mul_mono_left le_sup_left hx₁) (mul_mono_left le_sup_right hx₂)⟩)
  obtain ⟨I', hfg, hle, hxI'⟩ := hex (hmul.symm ▸ mem_span_singleton_self x)
  have hJI' : J = I' := le_antisymm (fun y hy ↦ by
    have hyx : y * x ∈ I' * span {x} := hmul ▸ (by
      rw [← mul_assoc, mul_comm (span {y}) I', mul_assoc]
      exact mul_mono_right (mul_mono_left ((span_singleton_le_iff_mem J).mpr hy)) :
      span {y} * (I' * (L.erase J).prod) ≤ I' * (J * (L.erase J).prod))
        (Submodule.mul_mem_mul (mem_span_singleton_self y) hxI')
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ I', y * x = z * x := Submodule.mul_induction_on hyx
      (fun a ha b hb ↦ let ⟨c, hc⟩ := mem_span_singleton.mp hb
        ⟨a * c, I'.mul_mem_right c ha, by rw [hc]; ring⟩)
      (fun _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦ ⟨z₁ + z₂, I'.add_mem hz₁ hz₂, by rw [h₁, h₂]; ring⟩)
    exact (mul_right_cancel₀ hx0 hyz) ▸ hz) hle
  exact hrad J (hJI' ▸ hfg) hJ_ne hJM (hL_rad J hJL)

/-- In an almost Dedekind SP-domain, the critical spectrum $\mathrm{Crit}(D)$ is empty. -/
theorem IsSPDomain.critSpectrum_eq_empty [IsDomain D] (hD : IsAlmostDedekindDomain D)
    (hSP : IsSPDomain D) : critSpectrum D = ∅ := by
  ext M; simp only [mem_critSpectrum_iff, hD.isCriticalMaximal_iff_isCriticalMaximalRad,
    Set.mem_empty_iff_false, iff_false]; exact hSP.not_isCriticalMaximalRad M

open Polynomial in
/-- In $\mathbb{Z}[X]$, the ideal $(2, X)$ is a maximal ideal. -/
theorem Polynomial.isMaximal_span_two_X : (span {(2 : ℤ[X]), X}).IsMaximal := by
  refine isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J p hMJ hpM hpJ ↦ ?_⟩
  · have hle : span {(2 : ℤ[X]), X} ≤ comap constantCoeff (span {(2 : ℤ)}) := by
      rw [span_le]; rintro _ (rfl | rfl) <;> simp
    rcases mem_span_singleton.mp (by simpa using hle h1 : (1 : ℤ) ∈ span {(2 : ℤ)}) with ⟨c, hc⟩
    omega
  · have hsub : p - C (p.coeff 0) ∈ span {(2 : ℤ[X]), X} :=
      let ⟨q, hq⟩ := X_dvd_sub_C (p := p); hq ▸ Ideal.mul_mem_right q _ (subset_span (by simp))
    have hcJ : C (p.coeff 0) ∈ J := by simpa using sub_mem hpJ (hMJ hsub)
    let n : ℤ := p.coeff 0; rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · have hcM : C (p.coeff 0) ∈ span {(2 : ℤ[X]), X} := by
        rw [(by omega : p.coeff 0 = 2 * (n / 2)), map_mul, map_ofNat]
        exact Ideal.mul_mem_right (C (n / 2)) _ (subset_span (by simp))
      exact False.elim (hpM (by simpa using add_mem hsub hcM))
    · have h1_eq : (1 : ℤ[X]) = C (p.coeff 0) - 2 * C (n / 2) := by
        rw [← map_ofNat C 2, ← map_mul, ← map_sub, (by omega : p.coeff 0 - 2 * (n / 2) = 1), C_1]
      exact h1_eq ▸ sub_mem hcJ (J.mul_mem_right (C (n / 2)) (hMJ (subset_span (by simp))))

open Polynomial in
/-- The polynomial ring $\mathbb{Z}[X]$ is not an SP-domain. -/
theorem Polynomial.not_isSPDomain_int : ¬ IsSPDomain ℤ[X] := by
  classical
  intro hSP; let I : Ideal ℤ[X] := span {(4 : ℤ[X]), X}
  let M : Ideal ℤ[X] := span {(2 : ℤ[X]), X}; have hX : (X : ℤ[X]) ∈ I := subset_span (by simp)
  obtain ⟨L, hL_rad, hL_prod⟩ := hSP I fun hbot ↦ X_ne_zero (Ideal.mem_bot.mp (hbot ▸ hX))
  have hL_le (J : Ideal ℤ[X]) (hJL : J ∈ L) : M ≤ J := by
    have hIJ : I ≤ J :=
      hL_prod ▸ (Multiset.prod_erase hJL ▸ Ideal.mul_le_left (I := J) (J := (L.erase J).prod))
    rw [span_le]; rintro _ (rfl | rfl)
    · rw [← hL_rad J hJL]
      exact ⟨2, (by norm_num : (2 : ℤ[X]) ^ 2 = 4).symm ▸ hIJ (subset_span (by simp))⟩
    · exact hIJ hX
  have hpow (s : Multiset (Ideal ℤ[X])) (hs : ∀ J ∈ s, M ≤ J) : ∃ k : ℕ, s.prod = M ^ k := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons J s ih =>
      obtain ⟨k, hk⟩ := ih fun K hK ↦ hs K (Multiset.mem_cons_of_mem hK)
      by_cases hJ : J = ⊤
      · exact ⟨k, by rw [Multiset.prod_cons, hJ, hk, top_mul]⟩
      · exact ⟨k + 1, by rw [Multiset.prod_cons,
          ← isMaximal_span_two_X.eq_of_le hJ (hs J (Multiset.mem_cons_self J s)), hk, pow_succ']⟩
  obtain ⟨k, hk⟩ := hpow L hL_le
  have hI_le : I ≤ comap constantCoeff (span {(4 : ℤ)}) :=
    span_le.mpr (by rintro _ (rfl | rfl) <;> simp)
  rcases k with _ | _ | k
  · have h1 : (1 : ℤ[X]) ∈ I := by rw [← hL_prod, hk, pow_zero, one_eq_top]; trivial
    rcases mem_span_singleton.mp (by simpa using hI_le h1 : (1 : ℤ) ∈ span {(4 : ℤ)}) with ⟨c, hc⟩
    omega
  · have h2 : (2 : ℤ[X]) ∈ I := by rw [← hL_prod, hk, pow_one]; exact subset_span (by simp)
    rcases mem_span_singleton.mp (by simpa using hI_le h2 : (2 : ℤ) ∈ span {(4 : ℤ)}) with ⟨c, hc⟩
    omega
  · have hM_ev : M ≤ comap (evalRingHom 2) (span {(2 : ℤ)}) :=
      span_le.mpr (by rintro _ (rfl | rfl) <;> simp)
    have hM2_ev : M ^ 2 ≤ comap (evalRingHom 2) (span {(4 : ℤ)}) := by
      rw [← Ideal.map_le_iff_le_comap] at hM_ev ⊢
      exact le_trans (Ideal.map_pow (evalRingHom 2) M 2).le
        (le_trans (pow_le_pow_left hM_ev 2) (by rw [span_singleton_pow]; norm_num))
    have hIM2 : I ≤ M ^ 2 := by rw [← hL_prod, hk]; exact pow_le_pow_right (by omega)
    rcases mem_span_singleton.mp (by simpa using hM2_ev (hIM2 hX) : (2 : ℤ) ∈ span {(4 : ℤ)}) with
      ⟨c, hc⟩; omega

/-- There exists an integral domain that is an SP-domain. -/
theorem exists_nontrivial_isSPDomain :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), IsSPDomain R :=
  ⟨ℤ, inferInstance, inferInstance, IsSPDomain.of_isPrincipalIdealRing ℤ⟩

/-- There exists an integral domain that is not an SP-domain. -/
theorem exists_nontrivial_not_isSPDomain :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), ¬ IsSPDomain R :=
  ⟨Polynomial ℤ, inferInstance, inferInstance, Polynomial.not_isSPDomain_int⟩
end CriticalMaximal

section HigherCriticality
open Ideal IsLocalRing
variable {D : Type*} [CommRing D]

/-- An ideal $M$ of $D$ is *$n$-critical* if $M \in \mathrm{Max}(D)$ and every nonzero finitely
generated ideal $I \subseteq M$ satisfies $v_N(I) > n$ for some $N \in \mathrm{Max}(D)$. -/
def Ideal.IsNCriticalMaximal (n : ℕ) (M : Ideal D) : Prop :=
  M ∈ maxSpectrum D ∧
    ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → ∃ N ∈ maxSpectrum D, (n : ℕ∞) < localVal D N I

/-- Characterization of an $n$-critical maximal ideal $M$ of $D$. -/
@[grind =] lemma Ideal.isNCriticalMaximal_iff (n : ℕ) (M : Ideal D) :
    IsNCriticalMaximal n M ↔ M ∈ maxSpectrum D ∧
      ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → ∃ N ∈ maxSpectrum D, (n : ℕ∞) < localVal D N I :=
  Iff.rfl

variable (D) in
/-- The *$n$-critical spectrum* ${}^n\mathrm{Crit}(D)$ of $n$-critical maximal ideals of $D$. -/
def Ideal.nCritSpectrum (n : ℕ) : Set (Ideal D) := {M | IsNCriticalMaximal n M}

variable (D) in
/-- Definitional characterization of the $n$-critical spectrum ${}^n\mathrm{Crit}(D)$. -/
lemma Ideal.nCritSpectrum_def (n : ℕ) : nCritSpectrum D n = {M | IsNCriticalMaximal n M} := rfl

/-- An ideal $M$ of $D$ belongs to ${}^n\mathrm{Crit}(D)$ iff $M$ is $n$-critical. -/
@[simp, grind =] lemma Ideal.mem_nCritSpectrum_iff {n : ℕ} {M : Ideal D} :
    M ∈ nCritSpectrum D n ↔ IsNCriticalMaximal n M := Iff.rfl

/-- An ideal $M$ of $D$ is *$\omega$-critical* if $M \in \mathrm{Max}(D)$ and
$\sup_{N \in \mathrm{Max}(D)} v_N(I) = \infty$ for every nonzero finitely generated
$I \subseteq M$. -/
def Ideal.IsOmegaCriticalMaximal (M : Ideal D) : Prop :=
  M ∈ maxSpectrum D ∧
    ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → sSup (Set.range (idealValFunc D I)) = ⊤

/-- Characterization of an $\omega$-critical maximal ideal $M$ of $D$. -/
@[grind =] lemma Ideal.isOmegaCriticalMaximal_iff (M : Ideal D) :
    IsOmegaCriticalMaximal M ↔ M ∈ maxSpectrum D ∧
      ∀ I : Ideal D, I.FG → I ≠ ⊥ → I ≤ M → sSup (Set.range (idealValFunc D I)) = ⊤ := Iff.rfl

variable (D) in
/-- The *$\omega$-critical spectrum* ${}^\omega\mathrm{Crit}(D)$ of $D$. -/
def Ideal.omegaCritSpectrum : Set (Ideal D) := {M | IsOmegaCriticalMaximal M}

variable (D) in
/-- Definitional characterization of the $\omega$-critical spectrum ${}^\omega\mathrm{Crit}(D)$. -/
lemma Ideal.omegaCritSpectrum_def : omegaCritSpectrum D = {M | IsOmegaCriticalMaximal M} := rfl

/-- An ideal $M$ of $D$ belongs to ${}^\omega\mathrm{Crit}(D)$ iff $M$ is $\omega$-critical. -/
@[simp, grind =] lemma Ideal.mem_omegaCritSpectrum_iff {M : Ideal D} :
    M ∈ omegaCritSpectrum D ↔ IsOmegaCriticalMaximal M := Iff.rfl

/-- An ideal $M$ of $D$ is $n$-critical iff $M \in \mathrm{Max}(D)$ and every finitely generated
ideal $I \subseteq M$ satisfies $I \subseteq N^{n+1}$ for some $N \in \mathrm{Max}(D)$. -/
theorem Ideal.isNCriticalMaximal_iff_pow (n : ℕ) (M : Ideal D) : IsNCriticalMaximal n M ↔
    M ∈ maxSpectrum D ∧ ∀ I : Ideal D, I.FG → I ≤ M → ∃ N ∈ maxSpectrum D, I ≤ N ^ (n + 1) := by
  refine and_congr_right fun hM ↦ ⟨fun h I hFG hIM ↦ ?_, fun h I hFG _ hIM ↦ ?_⟩
  · rcases eq_or_ne I ⊥ with rfl | hI0
    · exact ⟨M, hM, bot_le⟩
    · obtain ⟨N, hN, hlt⟩ := h I hFG hI0 hIM; exact ⟨N, hN, coe_lt_localVal_iff.mp hlt⟩
  · obtain ⟨N, hN, hle⟩ := h I hFG hIM; exact ⟨N, hN, coe_lt_localVal_iff.mpr hle⟩

variable (D) in
/-- For any commutative ring $D$, ${}^0\mathrm{Crit}(D) = \mathrm{Max}(D)$. -/
@[simp] theorem Ideal.nCritSpectrum_zero_eq_maxSpectrum : nCritSpectrum D 0 = maxSpectrum D := by
  ext M; rw [mem_nCritSpectrum_iff, isNCriticalMaximal_iff_pow 0 M, and_iff_left_iff_imp]
  exact fun hM I _ hIM ↦ ⟨M, hM, by simpa using hIM⟩

variable (D) in
/-- For any commutative ring $D$, ${}^1\mathrm{Crit}(D) = \mathrm{Crit}(D)$. -/
@[simp] theorem Ideal.nCritSpectrum_one_eq_critSpectrum : nCritSpectrum D 1 = critSpectrum D := by
  ext M; exact isNCriticalMaximal_iff_pow 1 M

/-- An ideal $M$ of $D$ is $n$-critical iff $M \in \mathrm{Max}(D)$ and no nonzero finitely
generated ideal $I \subseteq M$ has $\sup_{N \in \mathrm{Max}(D)} v_N(I) \le n$. -/
theorem Ideal.isNCriticalMaximal_iff_not_exists_sSup_idealValFunc_le (n : ℕ) (M : Ideal D) :
    IsNCriticalMaximal n M ↔ M ∈ maxSpectrum D ∧ ¬ ∃ I : Ideal D, I.FG ∧ I ≠ ⊥ ∧ I ≤ M ∧
      sSup (Set.range (idealValFunc D I)) ≤ n := by
  rw [isNCriticalMaximal_iff]
  refine and_congr_right fun _ ↦ (forall_congr' fun I ↦ ?_).trans not_exists.symm
  have hsup : sSup (Set.range (idealValFunc D I)) ≤ (n : ℕ∞) ↔
      ∀ N ∈ maxSpectrum D, localVal D N I ≤ n := sSup_le_iff.trans
    ⟨fun h N hN ↦ h _ ⟨⟨N, hN⟩, rfl⟩, by rintro h _ ⟨N, rfl⟩; exact h N.val N.property⟩
  simp only [not_and, hsup]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_; push Not; rfl

/-- An ideal $M$ of $D$ is $\omega$-critical iff $M \in \mathrm{Max}(D)$ and no nonzero finitely
generated ideal $I \subseteq M$ has $\sup_{N \in \mathrm{Max}(D)} v_N(I) < \infty$. -/
theorem Ideal.isOmegaCriticalMaximal_iff_not_exists_sSup_idealValFunc_lt_top (M : Ideal D) :
    IsOmegaCriticalMaximal M ↔ M ∈ maxSpectrum D ∧ ¬ ∃ I : Ideal D, I.FG ∧ I ≠ ⊥ ∧ I ≤ M ∧
      sSup (Set.range (idealValFunc D I)) < ⊤ := by
  rw [isOmegaCriticalMaximal_iff]; refine and_congr_right fun _ ↦ ?_
  rw [not_exists]; exact forall_congr' fun _ ↦ by simp only [not_and, lt_top_iff_ne_top, not_not]

/-- An ideal $M$ of $D$ is critical iff $M \in \mathrm{Max}(D)$ and no nonzero finitely generated
ideal $I \subseteq M$ has $\sup_{N \in \mathrm{Max}(D)} v_N(I) = 1$. -/
theorem Ideal.isCriticalMaximal_iff_not_exists_sSup_idealValFunc_eq_one (M : Ideal D) :
    IsCriticalMaximal M ↔ M ∈ maxSpectrum D ∧ ¬ ∃ I : Ideal D, I.FG ∧ I ≠ ⊥ ∧ I ≤ M ∧
      sSup (Set.range (idealValFunc D I)) = 1 := by
  rw [← mem_critSpectrum_iff, ← nCritSpectrum_one_eq_critSpectrum,
    mem_nCritSpectrum_iff, isNCriticalMaximal_iff_not_exists_sSup_idealValFunc_le]
  refine and_congr_right fun hM ↦ not_congr <| exists_congr fun I ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hIM ↦ ?_
  have h1 : (1 : ℕ∞) ≤ sSup (Set.range (idealValFunc D I)) :=
    le_trans (coe_le_localVal_iff (k := 1).mpr (by simpa using hIM)) (le_sSup ⟨⟨M, hM⟩, rfl⟩)
  exact ⟨fun hle ↦ le_antisymm hle h1, fun heq ↦ heq.le⟩

/-- For $m \le n$, ${}^n\mathrm{Crit}(D) \subseteq {}^m\mathrm{Crit}(D)$. -/
theorem Ideal.nCritSpectrum_antitone {m n : ℕ} (hmn : m ≤ n) :
    nCritSpectrum D n ⊆ nCritSpectrum D m := fun _ ⟨hM, hcrit⟩ ↦
  ⟨hM, fun I hFG hI0 hIM ↦ let ⟨N, hN, hlt⟩ := hcrit I hFG hI0 hIM
    ⟨N, hN, lt_of_le_of_lt (Nat.cast_le.mpr hmn) hlt⟩⟩

/-- For every $n \in \mathbb{N}$, ${}^\omega\mathrm{Crit}(D) \subseteq {}^n\mathrm{Crit}(D)$. -/
theorem Ideal.omegaCritSpectrum_subset_nCritSpectrum (n : ℕ) :
    omegaCritSpectrum D ⊆ nCritSpectrum D n := by
  rintro M ⟨hM, homega⟩; refine ⟨hM, fun I hFG hI0 hIM ↦ ?_⟩; by_contra! hle
  exact ENat.natCast_ne_top n (top_unique (homega I hFG hI0 hIM ▸
    sSup_le (by rintro _ ⟨N, rfl⟩; exact hle N.val N.property)))

variable (D) in
/-- The $\omega$-critical spectrum equals $\bigcap_{n \in \mathbb{N}} {}^n\mathrm{Crit}(D)$. -/
theorem Ideal.omegaCritSpectrum_eq_iInter : omegaCritSpectrum D = ⋂ n : ℕ, nCritSpectrum D n := by
  ext M; simp only [mem_omegaCritSpectrum_iff, Set.mem_iInter, mem_nCritSpectrum_iff]
  refine ⟨fun h n ↦ omegaCritSpectrum_subset_nCritSpectrum n h,
    fun h ↦ ⟨(h 0).1, fun I hFG hI0 hIM ↦ ?_⟩⟩
  by_contra hne; lift sSup (Set.range (idealValFunc D I)) to ℕ using hne with k hk
  obtain ⟨N, hN, hlt⟩ := (h k).2 I hFG hI0 hIM; exact not_lt_of_ge (hk ▸ le_sSup ⟨⟨N, hN⟩, rfl⟩) hlt

/-- In an integral domain $D$, for $n \ge 1$, no finitely generated ideal $M$ is $n$-critical. -/
theorem Ideal.not_isNCriticalMaximal_of_fg [IsDomain D] {n : ℕ} (hn : 1 ≤ n) {M : Ideal D}
    (hFG : M.FG) : ¬ IsNCriticalMaximal n M := fun ⟨⟨hM_max, hM0⟩, hcrit⟩ ↦ by
  obtain ⟨N, ⟨hN_max, _⟩, hlt⟩ := hcrit M hFG hM0 le_rfl
  exact absurd (Nat.cast_lt.mp (lt_of_lt_of_le hlt
    (localVal_le_one_of_isMaximal_of_fg hM_max hM0 hFG hN_max) : (n : ℕ∞) < (1 : ℕ))) (by omega)

/-- In an integral domain $D$, no finitely generated ideal $M$ is $\omega$-critical. -/
theorem Ideal.not_isOmegaCriticalMaximal_of_fg [IsDomain D] {M : Ideal D} (hFG : M.FG) :
    ¬ IsOmegaCriticalMaximal M :=
  fun h ↦ not_isNCriticalMaximal_of_fg le_rfl hFG (omegaCritSpectrum_subset_nCritSpectrum 1 h)

/-- Any nonzero maximal ideal $M$ satisfying $M \le M^2$ is $\omega$-critical. -/
theorem Ideal.isOmegaCriticalMaximal_of_le_sq {M : Ideal D} (hM : M ∈ maxSpectrum D)
    (hle2 : M ≤ M ^ 2) : IsOmegaCriticalMaximal M :=
  ⟨hM, fun _ _ _ hIM ↦ top_unique ((localVal_eq_top_of_forall_le_pow fun k ↦
    hIM.trans (le_pow_of_le_sq hle2 k)) ▸ le_sSup ⟨⟨M, hM⟩, rfl⟩)⟩

open HahnSeries in
private lemma exists_domain_maximal_forall_exists_sq :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R),
      maximalIdeal R ∈ maxSpectrum R ∧ maximalIdeal R ≤ maximalIdeal R ^ 2 ∧
        ∀ a ∈ maximalIdeal R, a ≠ 0 → ∃ e ∈ maximalIdeal R,
          (∃ b : R, a = e ^ 2 * b) ∧ (∃ w : R, e ^ 2 = a * w) := by
  let v := (addVal ℚ ℚ).toValuation; let m := maximalIdeal ↥v.valuationSubring
  have hR (x : HahnSeries ℚ ℚ) : x ∈ v.valuationSubring ↔ 0 ≤ x.orderTop := by
    rw [Valuation.mem_valuationSubring_iff, AddValuation.toValuation_apply, ← ofAdd_zero,
      Multiplicative.ofAdd_le]; exact addVal_apply (Γ := ℚ) (R := ℚ) (x := x) ▸ Iff.rfl
  have hM (a : ↥v.valuationSubring) : a ∈ m ↔ 0 < a.val.orderTop := by
    rw [Valuation.mem_maximalIdeal_iff, AddValuation.toValuation_apply, ← ofAdd_zero,
      Multiplicative.ofAdd_lt]; exact addVal_apply (Γ := ℚ) (R := ℚ) (x := a.val) ▸ Iff.rfl
  have h10 : (1 : ℚ) ≠ (0 : ℚ) := one_ne_zero
  have hsR {q : ℚ} (hq : (0 : ℚ) ≤ q) : single q (1 : ℚ) ∈ v.valuationSubring := by
    rw [hR, orderTop_single h10]; exact WithTop.coe_nonneg.mpr hq
  have hsM {q : ℚ} (hq : (0 : ℚ) < q) :
      (⟨single q (1 : ℚ), hsR hq.le⟩ : ↥v.valuationSubring) ∈ m := by
    rw [hM, orderTop_single h10]; exact WithTop.coe_pos.mpr hq
  have hdec (a : ↥v.valuationSubring) (ha : a ∈ m) (ha0 : a ≠ 0) :
      ∃ e ∈ m, (∃ b : ↥v.valuationSubring, a = e ^ 2 * b) ∧
        (∃ w : ↥v.valuationSubring, e ^ 2 = a * w) := by
    have ha1 : a.val ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
    have hq := WithTop.coe_pos.mp (order_eq_orderTop_of_ne_zero ha1 ▸ (hM a).mp ha)
    have hb_mem : a.val * single (-a.val.order) (1 : ℚ) ∈ v.valuationSubring := by
      rw [hR, ← addVal_apply, AddValuation.map_mul, addVal_apply_of_ne ha1, addVal_apply,
        orderTop_single h10, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    have hw1 := mul_ne_zero (inv_ne_zero ha1) (single_ne_zero (a := a.val.order) h10)
    have hord := congr_arg order (by rw [← mul_assoc, mul_inv_cancel₀ ha1, one_mul] :
      a.val * (a.val⁻¹ * single a.val.order (1 : ℚ)) = single a.val.order (1 : ℚ))
    rw [order_mul ha1 hw1, order_single h10] at hord
    have hw_mem : a.val⁻¹ * single a.val.order (1 : ℚ) ∈ v.valuationSubring := by
      rw [hR, ← order_eq_orderTop_of_ne_zero hw1,
        (by linarith : (a.val⁻¹ * single a.val.order (1 : ℚ)).order = 0), WithTop.coe_zero]
    refine ⟨⟨single (a.val.order / 2) (1 : ℚ), hsR (by positivity)⟩, hsM (by positivity),
      ⟨⟨a.val * single (-a.val.order) (1 : ℚ), hb_mem⟩, ?_⟩,
      ⟨⟨a.val⁻¹ * single a.val.order (1 : ℚ), hw_mem⟩, ?_⟩⟩
    · ext1; rw [MulMemClass.coe_mul, sq, MulMemClass.coe_mul, single_mul_single, one_mul,
        add_halves, mul_comm _ (a.val * _), mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        single_zero_one, mul_one]
    · ext1; rw [sq, MulMemClass.coe_mul, MulMemClass.coe_mul, single_mul_single, one_mul,
        add_halves, ← mul_assoc, mul_inv_cancel₀ ha1, one_mul]
  have hm_ne : m ≠ ⊥ := fun hbot ↦ by
    have h := hsM (zero_lt_one : (0 : ℚ) < 1)
    rw [hbot, Submodule.mem_bot] at h; exact single_ne_zero h10 (congr_arg Subtype.val h)
  refine ⟨↥v.valuationSubring, inferInstance, inferInstance, inferInstance,
    ⟨maximalIdeal.isMaximal _, hm_ne⟩, fun a ha ↦ ?_, hdec⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Submodule.zero_mem _
  · obtain ⟨e, heM, ⟨b, rfl⟩, _⟩ := hdec a ha ha0; rw [sq, sq]
    exact Ideal.mul_mem_right b _ (Submodule.mul_mem_mul heM heM)

/-- There exists a non-Noetherian valuation domain whose maximal ideal is simultaneously
radical-critical, $n$-critical for every $n \in \mathbb{N}$, and $\omega$-critical. -/
theorem exists_valuationRing_criticalMaximalRad_and_omegaCritical :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R),
      ¬ IsNoetherianRing R ∧ IsCriticalMaximalRad (maximalIdeal R) ∧
        (∀ n, IsNCriticalMaximal n (maximalIdeal R)) ∧
          IsOmegaCriticalMaximal (maximalIdeal R) := by
  obtain ⟨R, _, _, _, hM, hle2, hdecomp⟩ := exists_domain_maximal_forall_exists_sq
  have hrad_crit : IsCriticalMaximalRad (maximalIdeal R) := by
    refine ⟨hM, fun I hFG hI0 hIM hrad ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (IsBezout.isPrincipal_of_FG I hFG).principal
    have hx0 : x ≠ 0 := fun h ↦ hI0 (by simp [h])
    obtain ⟨e, heM, ⟨b, hxb⟩, ⟨w, hew⟩⟩ := hdecomp x (hIM (mem_span_singleton_self x)) hx0
    have he0 : e ≠ 0 := fun h ↦ hx0 (by simp [hxb, h])
    have he_mem : e ∈ radical (Submodule.span R {x}) := ⟨2, mem_span_singleton.mpr ⟨w, hew⟩⟩
    rw [hrad, mem_span_singleton] at he_mem; rcases he_mem with ⟨c, hc⟩
    have h1 : e * 1 = e * (e * (b * c)) := (mul_one e).trans (hc.trans (by rw [hxb]; ring))
    exact hM.1.ne_top ((eq_top_iff_one _).mpr
      ((mul_left_cancel₀ he0 h1) ▸ (maximalIdeal R).mul_mem_right (b * c) heM))
  have homega := isOmegaCriticalMaximal_of_le_sq hM hle2
  exact ⟨R, inferInstance, inferInstance, inferInstance, fun hn ↦
    not_isCriticalMaximalRad_of_fg ((isNoetherianRing_iff_ideal_fg R).mp hn _) hrad_crit,
    hrad_crit, fun n ↦ omegaCritSpectrum_subset_nCritSpectrum n homega, homega⟩

/-- There exists an integral domain with a radical-critical maximal ideal. -/
theorem exists_nontrivial_isCriticalMaximalRad :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), IsCriticalMaximalRad M :=
  let ⟨R, _, _, _, _, hrad, _, _⟩ := exists_valuationRing_criticalMaximalRad_and_omegaCritical
  ⟨R, inferInstance, inferInstance, maximalIdeal R, hrad⟩

/-- There exists an integral domain with an ideal that is not radical-critical. -/
theorem exists_nontrivial_not_isCriticalMaximalRad :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), ¬ IsCriticalMaximalRad M :=
  ⟨ℤ, inferInstance, inferInstance, span {2}, not_isCriticalMaximalRad_of_fg ⟨{2}, by simp⟩⟩

/-- There exists an integral domain with an $\omega$-critical maximal ideal. -/
theorem exists_nontrivial_isOmegaCriticalMaximal :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), IsOmegaCriticalMaximal M :=
  let ⟨R, _, _, _, hM, hle2, _⟩ := exists_domain_maximal_forall_exists_sq
  ⟨R, inferInstance, inferInstance, maximalIdeal R, isOmegaCriticalMaximal_of_le_sq hM hle2⟩

/-- There exists an integral domain with an ideal that is not $\omega$-critical. -/
theorem exists_nontrivial_not_isOmegaCriticalMaximal :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), ¬ IsOmegaCriticalMaximal M :=
  ⟨ℤ, inferInstance, inferInstance, span {2}, not_isOmegaCriticalMaximal_of_fg ⟨{2}, by simp⟩⟩

/-- For every $n \in \mathbb{N}$, there is an integral domain with an $n$-critical maximal ideal. -/
theorem exists_nontrivial_isNCriticalMaximal (n : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), IsNCriticalMaximal n M :=
  let ⟨R, _, _, _, _, _, hn, _⟩ := exists_valuationRing_criticalMaximalRad_and_omegaCritical
  ⟨R, inferInstance, inferInstance, maximalIdeal R, hn n⟩

/-- For $n \ge 1$, there exists an integral domain with an ideal that is not $n$-critical. -/
theorem exists_nontrivial_not_isNCriticalMaximal {n : ℕ} (hn : 1 ≤ n) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), ¬ IsNCriticalMaximal n M :=
  ⟨ℤ, inferInstance, inferInstance, span {2}, not_isNCriticalMaximal_of_fg hn ⟨{2}, by simp⟩⟩

/-- There exists an integral domain with a critical maximal ideal. -/
theorem exists_nontrivial_isCriticalMaximal :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), IsCriticalMaximal M :=
  let ⟨R, _, _, M, hM⟩ := exists_nontrivial_isNCriticalMaximal 1
  ⟨R, inferInstance, inferInstance, M, (nCritSpectrum_one_eq_critSpectrum R).subset hM⟩

/-- There exists an integral domain with an ideal that is not critical. -/
theorem exists_nontrivial_not_isCriticalMaximal :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Ideal R), ¬ IsCriticalMaximal M :=
  ⟨ℤ, inferInstance, inferInstance, span {(2 : ℤ)}, not_isCriticalMaximal_of_isPrincipal⟩
end HigherCriticality
