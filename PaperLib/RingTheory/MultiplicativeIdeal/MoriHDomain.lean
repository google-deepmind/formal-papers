module

public import PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
public import PaperLib.RingTheory.MultiplicativeIdeal.FiniteConductor
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.HahnSeries.Valuation

import PaperLib.RingTheory.Bezout.MaximalSpectrum
import PaperLib.RingTheory.Ideal.FractionalIdeal.Divisorial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Mori Domains, H-Domains, $v$-Domains, and DW-Domains

This module develops four classes of integral domains governed by the $v$- and $t$-star
operations, together with dimension-one coherence criteria and separation witnesses:

1. **H-domains (`Ring.IsHDomain`)**: every nonzero ideal $I \subseteq R$ with $I^{-1} = R$
   contains a finitely generated ideal $L \subseteq I$ with $L^{-1} = R$ (`Ring.isHDomain_iff`).
2. **Mori domains (`Ring.IsMoriDomain`)**: integral domains satisfying the ascending chain
   condition on integral divisorial ideals (`Ring.isMoriDomain_iff_monotone`,
   `Ring.isMoriDomain_iff`), implying `Ring.IsHDomain` (`Ring.IsMoriDomain.toIsHDomain`).
3. **$v$-domains (`Ring.IsVDomain`)**: integral domains in which every nonzero finitely generated
   ideal is $v$-invertible (`Ring.isVDomain_iff`), implying `IsIntegrallyClosed`
   (`Ring.IsVDomain.toIsIntegrallyClosed`).
4. **DW-domains (`Ring.IsDWDomain`) and polynomial $t$-closure**: integral domains in which every
   maximal ideal is $t$-closed (`Ring.isDWDomain_iff`,
   `Ideal.isTClosed_of_isMaximal_of_ringKrullDim_le_one`, `Ring.IsDWDomain.of_ringKrullDim_le_one`),
   and polynomial extension `FractionalIdeal.isTClosed_map_polynomial`.
5. **Dimension-one coherence criteria and witnesses**: in Krull dimension $\le 1$, coherent
   H-domains and Mori domains are Noetherian
   (`Ring.isNoetherianRing_of_isCoherentRing_of_isHDomain`,
   `Ring.isNoetherianRing_of_isCoherentRing_of_isMoriDomain`), and coherent $v$-domains are Prüfer
   (`Ring.isPruferDomain_of_isCoherentRing_of_isVDomain`). Witnesses on $\mathbb{Z}$ and
   `(HahnSeries.valuation ℚ ℚ).integer` separate all classes.

## References

* Viet-Hoang Tran, Thieu N. Vo, Tan M. Nguyen, *A one-dimensional coherent domain with
  non-Prüfer integral closure*, arXiv:2609.21013 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial nonZeroDivisors

/-! ### Private canonical-equivalence and dimension-one helpers -/

section Helpers

private lemma canonicalEquiv_eq_map {A K K' : Type*} [CommRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [IsFractionRing A K'] (J : FractionalIdeal A⁰ K) :
    FractionalIdeal.canonicalEquiv A⁰ K K' J =
      J.map (IsLocalization.algEquiv A⁰ K K' : K →ₐ[A] K') :=
  FractionalIdeal.ext fun _ ↦ by
    rw [FractionalIdeal.mem_canonicalEquiv_apply, FractionalIdeal.mem_map]; rfl

private lemma coeIdeal_canonicalEquiv_inv {R K K' : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field K'] [Algebra R K'] [IsFractionRing R K'] (I : Ideal R) :
    FractionalIdeal.canonicalEquiv R⁰ K K' ((I : FractionalIdeal R⁰ K)⁻¹) =
      (I : FractionalIdeal R⁰ K')⁻¹ := by
  rw [canonicalEquiv_eq_map, FractionalIdeal.map_inv K _ (IsLocalization.algEquiv R⁰ K K'),
    ← canonicalEquiv_eq_map, FractionalIdeal.canonicalEquiv_coeIdeal]

private lemma isDivisorial_canonicalEquiv_iff {R K K' : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field K'] [Algebra R K'] [IsFractionRing R K'] (I : FractionalIdeal R⁰ K) :
    FractionalIdeal.IsDivisorial (FractionalIdeal.canonicalEquiv R⁰ K K' I) ↔
      FractionalIdeal.IsDivisorial I := by
  let φ : K ≃ₐ[R] K' := IsLocalization.algEquiv R⁰ K K'
  simp only [FractionalIdeal.isDivisorial_iff]
  rw [canonicalEquiv_eq_map I, ← FractionalIdeal.map_inv K I φ, ← FractionalIdeal.map_inv K I⁻¹ φ,
    ← canonicalEquiv_eq_map (I⁻¹)⁻¹, ← canonicalEquiv_eq_map I]
  exact (FractionalIdeal.canonicalEquiv R⁰ K K').injective.eq_iff

private lemma tStarOperation_canonicalEquiv_le {A K K' : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [IsFractionRing A K'] (I : FractionalIdeal A⁰ K) :
    FractionalIdeal.canonicalEquiv A⁰ K K' (FractionalIdeal.tStarOperation A K I) ≤
      FractionalIdeal.tStarOperation A K' (FractionalIdeal.canonicalEquiv A⁰ K K' I) := by
  let e := FractionalIdeal.canonicalEquiv A⁰ K K'
  let φ : K ≃ₐ[A] K' := IsLocalization.algEquiv A⁰ K K'
  intro x hx
  rw [canonicalEquiv_eq_map, FractionalIdeal.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [FractionalIdeal.tStarOperation_def, FractionalIdeal.StarOperation.mem_finitary_iff] at hy ⊢
  obtain ⟨J, hJI, hJfg, hyJ⟩ := hy
  refine ⟨e J, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [canonicalEquiv_eq_map, FractionalIdeal.mem_map] at hz ⊢
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hJI hw, rfl⟩
  · rw [canonicalEquiv_eq_map, FractionalIdeal.coe_map]
    exact hJfg.map (φ : K →ₐ[A] K').toLinearMap
  · simp only [FractionalIdeal.vStarOperation_apply] at hyJ ⊢
    rw [canonicalEquiv_eq_map, ← FractionalIdeal.map_inv K J φ, ← FractionalIdeal.map_inv K J⁻¹ φ,
      FractionalIdeal.mem_map]
    exact ⟨y, hyJ, rfl⟩

private lemma isTClosed_canonicalEquiv_iff {A K K' : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [IsFractionRing A K'] (I : FractionalIdeal A⁰ K) :
    FractionalIdeal.IsTClosed (FractionalIdeal.canonicalEquiv A⁰ K K' I) ↔
      FractionalIdeal.IsTClosed I := by
  let e := FractionalIdeal.canonicalEquiv A⁰ K K'
  let e' := FractionalIdeal.canonicalEquiv A⁰ K' K
  let φ : K ≃ₐ[A] K' := IsLocalization.algEquiv A⁰ K K'
  let φ' : K' ≃ₐ[A] K := IsLocalization.algEquiv A⁰ K' K
  have hcancel : ∀ J : FractionalIdeal A⁰ K, e' (e J) = J := fun J ↦ FractionalIdeal.ext fun y ↦ by
    simp [e, e']
  have ht : FractionalIdeal.tStarOperation A K' (e I) =
    e (FractionalIdeal.tStarOperation A K I) := by
    refine le_antisymm ?_ (tStarOperation_canonicalEquiv_le I)
    have hback := tStarOperation_canonicalEquiv_le (A := A) (K := K') (K' := K) (e I)
    rw [hcancel] at hback
    intro x hx
    have hx' : φ' x ∈ FractionalIdeal.tStarOperation A K I := by
      apply hback
      rw [canonicalEquiv_eq_map, FractionalIdeal.mem_map]
      exact ⟨x, hx, rfl⟩
    rw [canonicalEquiv_eq_map, FractionalIdeal.mem_map]
    refine ⟨φ' x, hx', ?_⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj A⁰ x
    have hs0 : (algebraMap A K' (s : A)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
    apply mul_right_cancel₀ hs0
    have hcomm : φ (φ' (algebraMap A K' (s : A))) = algebraMap A K' (s : A) := by
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    calc φ (φ' x) * algebraMap A K' (s : A)
        = φ (φ' x) * φ (φ' (algebraMap A K' (s : A))) := by rw [hcomm]
      _ = φ (φ' (x * algebraMap A K' (s : A))) := by rw [← map_mul, ← map_mul]
      _ = φ (φ' (algebraMap A K' a)) := by rw [has]
      _ = algebraMap A K' a := by rw [AlgEquiv.commutes, AlgEquiv.commutes]
      _ = x * algebraMap A K' (s : A) := has.symm
  rw [FractionalIdeal.isTClosed_iff, FractionalIdeal.isTClosed_iff, ht]
  exact e.injective.eq_iff

private lemma coeIdeal_eq_of_le_one {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] {J : FractionalIdeal R⁰ K} (hJ : J ≤ 1) :
    ∃ I : Ideal R, (I : FractionalIdeal R⁰ K) = J := by
  refine ⟨{ carrier := { r : R | algebraMap R K r ∈ J }
            zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact (J : Submodule R K).zero_mem
            add_mem' := fun {a b} ha hb ↦ by
              rw [Set.mem_ofPred_eq, map_add]; exact (J : Submodule R K).add_mem ha hb
            smul_mem' := fun c {a} ha ↦ by
              rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, ← Algebra.smul_def]
              exact (J : Submodule R K).smul_mem c ha }, ?_⟩
  ext x
  rw [FractionalIdeal.mem_coeIdeal]
  refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hJ hx)
  exact ⟨r, hx, rfl⟩

private lemma span_pow_le_of_forall_pow_mem {A : Type*} [CommRing A] (s : Finset A)
    (J : Ideal A) (N : ℕ) (hN : ∀ g ∈ s, g ^ N ∈ J) :
    (Ideal.span (s : Set A)) ^ (s.card * N + 1) ≤ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haJ : a ^ N ∈ J := hN a (Finset.mem_insert_self a s)
    have hih := ih fun g hg ↦ hN g (Finset.mem_insert_of_mem hg)
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_right_comm,
      Nat.add_comm (s.card * N + 1) N, Finset.coe_insert, Ideal.span_insert,
      ← Ideal.add_eq_sup, add_pow]
    refine Finset.sum_induction _ (fun K ↦ K ≤ J) (fun _ _ h₁ h₂ ↦ sup_le h₁ h₂) bot_le
      fun i _ ↦ Ideal.mul_le_left.trans ?_
    by_cases hi : N ≤ i
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add, mul_assoc]
      exact Ideal.mul_le_left.trans
        (Ideal.span_singleton_pow a N ▸ (Ideal.span_singleton_le_iff_mem J).mpr haJ)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        (show s.card * N + 1 ≤ N + (s.card * N + 1) - i by omega)
      rw [hd, pow_add, mul_comm (Ideal.span (s : Set A) ^ (s.card * N + 1)), ← mul_assoc]
      exact Ideal.mul_le_right.trans hih

private lemma exists_pow_le_of_fg_le_radical {A : Type*} [CommRing A] {J I : Ideal A}
    (hJfg : J.FG) (hJrad : J ≤ I.radical) : ∃ m : ℕ, J ^ m ≤ I := by
  classical
  obtain ⟨T, rfl⟩ := hJfg
  have hgen : ∀ t : T, ∃ n : ℕ, t.val ^ n ∈ I := fun t ↦
    Ideal.mem_radical_iff.mp (hJrad (Ideal.subset_span t.property))
  choose n hn using hgen
  let N : ℕ := T.attach.sup n + 1
  refine ⟨T.card * N + 1, span_pow_le_of_forall_pow_mem T I N fun t ht ↦ ?_⟩
  have hle : n ⟨t, ht⟩ ≤ N :=
    Nat.le_add_right_of_le (Finset.le_sup (Finset.mem_attach T ⟨t, ht⟩))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add]
  exact I.mul_mem_right _ (hn ⟨t, ht⟩)

private lemma inv_coeIdeal_ne_one_of_fg_of_le_maximal_of_ringKrullDim_le_one
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hdim : ringKrullDim R ≤ 1) (M : Ideal R) [M.IsMaximal] {L : Ideal R}
    (hLfg : L.FG) (hLne : L ≠ ⊥) (hLM : L ≤ M) :
    (L : FractionalIdeal R⁰ K)⁻¹ ≠ 1 := by
  classical
  intro hLinv
  have hdim1 : Ring.DimensionLEOne R :=
    ⟨fun {P} hPne hP ↦
      (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp
        (Ring.krullDimLE_iff.mpr hdim) P hPne hP⟩
  obtain ⟨a, haL, ha0⟩ := (Submodule.ne_bot_iff L).mp hLne
  have haM : Ideal.span {a} ≤ M := ((Ideal.span_singleton_le_iff_mem L).mpr haL).trans hLM
  let RM := Localization.AtPrime M
  obtain ⟨s, hs⟩ := hLfg
  have hgen_dvd : ∀ g : s, ∃ n : ℕ, algebraMap R RM a ∣ algebraMap R RM (g.val ^ n) :=
    fun g ↦ PaperLib.Ring.DimensionLEOne.exists_localization_dvd_pow_of_mem M
      (hLM (hs ▸ Ideal.subset_span g.property)) ha0
  choose n hn using hgen_dvd
  let N : ℕ := s.attach.sup n + 1
  have hN_pow : ∀ g ∈ s.image (algebraMap R RM), g ^ N ∈ Ideal.span {algebraMap R RM a} := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    have hle : n ⟨g, hg⟩ ≤ N :=
      Nat.le_add_right_of_le (Finset.le_sup (Finset.mem_attach s ⟨g, hg⟩))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, ← map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (hn ⟨g, hg⟩))
  let m : ℕ := (s.image (algebraMap R RM)).card * N + 1
  have hLm_RM : (L ^ m).map (algebraMap R RM) ≤ Ideal.span {algebraMap R RM a} := by
    rw [Ideal.map_pow, ← hs, Ideal.map_span, ← Finset.coe_image]
    exact span_pow_le_of_forall_pow_mem _ _ N hN_pow
  obtain ⟨t, ht⟩ := Submodule.FG.pow ⟨s, hs⟩ m
  have ht_elem : ∀ y : t, ∃ b : R, ∃ u : M.primeCompl, (u : R) * y.val = b * a := by
    intro y
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
      (hLm_RM (Ideal.mem_map_of_mem _ (ht ▸ Submodule.subset_span y.property)))
    obtain ⟨⟨b, u⟩, hru⟩ := IsLocalization.surj M.primeCompl r
    dsimp only at hru
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists M.primeCompl RM).mp
      (by rw [map_mul, map_mul, hr, mul_assoc, hru] :
        algebraMap R RM (y.val * (u : R)) = algebraMap R RM (a * b))
    refine ⟨(w : R) * b, w * u, ?_⟩
    calc ((w * u : M.primeCompl) : R) * y.val = (w : R) * (y.val * (u : R)) := by
          rw [Submonoid.coe_mul]; ring
      _ = (w : R) * (a * b) := hw
      _ = (w : R) * b * a := by ring
  choose b u hbu using ht_elem
  let U : R := ∏ y ∈ t.attach, (u y : R)
  have hP_exists : ∃ k : ℕ, ∃ v : R, v ∉ M ∧ ∀ z ∈ L ^ k, v * z ∈ Ideal.span {a} := by
    refine ⟨m, U, Submonoid.prod_mem M.primeCompl fun y _ ↦ (u y).property, fun z hz ↦ ?_⟩
    rw [← ht] at hz
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact (Ideal.span {a}).zero_mem)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact (Ideal.span {a}).add_mem hx hy)
      (fun r x _ hx ↦ by
        rw [smul_eq_mul, mul_left_comm]; exact (Ideal.span {a}).mul_mem_left r hx) hz
    intro y hy
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem (fun x : t ↦ (u x : R)) (Finset.mem_attach t ⟨y, hy⟩)
    dsimp only [U]
    rw [hw, mul_right_comm, hbu ⟨y, hy⟩, Ideal.mem_span_singleton]
    exact ⟨w * b ⟨y, hy⟩, by ring⟩
  obtain ⟨v, hvM, hvk⟩ := Nat.find_spec hP_exists
  have hk_ne : Nat.find hP_exists ≠ 0 := fun hk0 ↦ by
    have h1 : v * 1 ∈ Ideal.span {a} := hvk 1 (by rw [hk0, pow_zero, Ideal.one_eq_top]; trivial)
    rw [mul_one] at h1
    exact hvM (haM h1)
  obtain ⟨r, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hnot_r : ¬ ∀ z ∈ L ^ r, v * z ∈ Ideal.span {a} := fun hr ↦
    Nat.find_min hP_exists (hk_eq ▸ Nat.lt_succ_self r) ⟨v, hvM, hr⟩
  push Not at hnot_r
  obtain ⟨w, hwLr, hvw⟩ := hnot_r
  have haK0 : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  let c : K := algebraMap R K (v * w) / algebraMap R K a
  have hc_mem : c ∈ (L : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hLne)]
    intro y hy
    obtain ⟨z, hzL, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    have hwz : w * z ∈ L ^ Nat.find hP_exists := by
      rw [hk_eq, pow_succ]; exact Ideal.mul_mem_mul hwLr hzL
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hvk (w * z) hwz)
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨q, ?_⟩
    dsimp only [c]
    rw [div_mul_eq_mul_div, eq_div_iff haK0, ← map_mul, ← map_mul, mul_comm q a, ← hq]
    ring_nf
  have hc_not_one : c ∉ (1 : FractionalIdeal R⁰ K) := by
    intro hc1
    obtain ⟨q, hq⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hc1
    dsimp only [c] at hq
    rw [eq_div_iff haK0, ← map_mul] at hq
    exact hvw (Ideal.mem_span_singleton.mpr ⟨q, by rw [← IsFractionRing.injective R K hq,
      mul_comm]⟩)
  rw [hLinv] at hc_mem
  exact hc_not_one hc_mem

end Helpers

/-! ### H-domains -/

namespace Ring

section HDomain

/-- An integral domain $R$ is an *H-domain* if every nonzero ideal $I \subseteq R$ with
$I^{-1} = R$ contains a finitely generated ideal $L \subseteq I$ with $L^{-1} = R$. -/
class IsHDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every nonzero ideal with trivial dual contains a finitely generated ideal with trivial
  dual. -/
  exists_fg_le_inv_eq_one :
    ∀ ⦃I : Ideal R⦄, I ≠ ⊥ →
      (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 →
      ∃ L : Ideal R, L ≤ I ∧ L.FG ∧ (L : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1

/-- Definitional characterization of `Ring.IsHDomain R` in `FractionRing R`. -/
theorem isHDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsHDomain R ↔
      ∀ ⦃I : Ideal R⦄, I ≠ ⊥ →
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 →
        ∃ L : Ideal R, L ≤ I ∧ L.FG ∧ (L : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 :=
  ⟨fun h ↦ h.exists_fg_le_inv_eq_one, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Ring.IsHDomain R` in `FractionRing R`. -/
theorem isHDomain_iff_fractionRing {R : Type*} [CommRing R] [IsDomain R] :
    IsHDomain R ↔
      ∀ ⦃I : Ideal R⦄, I ≠ ⊥ →
        (I : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 →
        ∃ L : Ideal R, L ≤ I ∧ L.FG ∧ (L : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 :=
  isHDomain_def R

/-- Fraction-field-independent characterization of H-domains. -/
theorem isHDomain_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsHDomain R ↔
      ∀ ⦃I : Ideal R⦄, I ≠ ⊥ →
        (I : FractionalIdeal R⁰ K)⁻¹ = 1 →
        ∃ L : Ideal R, L ≤ I ∧ L.FG ∧ (L : FractionalIdeal R⁰ K)⁻¹ = 1 := by
  rw [isHDomain_def]
  let e := FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K
  have hinv_iff : ∀ J : Ideal R,
      (J : FractionalIdeal R⁰ (FractionRing R))⁻¹ = 1 ↔ (J : FractionalIdeal R⁰ K)⁻¹ = 1 := by
    intro J
    rw [← coeIdeal_canonicalEquiv_inv (K := FractionRing R) (K' := K) J]
    exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ e.injective (h.trans (map_one e).symm)⟩
  refine ⟨fun h I hI hIinv ↦ ?_, fun h I hI hIinv ↦ ?_⟩
  · obtain ⟨L, hLI, hLfg, hLinv⟩ := h hI ((hinv_iff I).mpr hIinv)
    exact ⟨L, hLI, hLfg, (hinv_iff L).mp hLinv⟩
  · obtain ⟨L, hLI, hLfg, hLinv⟩ := h hI ((hinv_iff I).mp hIinv)
    exact ⟨L, hLI, hLfg, (hinv_iff L).mpr hLinv⟩

end HDomain

/-! ### Mori domains and `IsMoriDomain → IsHDomain` -/

section MoriDomain

/-- An integral domain $R$ is a *Mori domain* if strict reverse inclusion on integral divisorial
ideals is well-founded. -/
class IsMoriDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Strict reverse inclusion on integral divisorial ideals is well-founded. -/
  wf_divisorial :
    WellFounded
      (fun I J : {I : Ideal R //
        FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ (FractionRing R))} ↦ J.val < I.val)

/-- Definitional characterization of `Ring.IsMoriDomain R` in `FractionRing R`. -/
theorem isMoriDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsMoriDomain R ↔
      WellFounded
        (fun I J : {I : Ideal R //
          FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰
              (FractionRing R))} ↦ J.val < I.val) :=
  ⟨fun h ↦ h.wf_divisorial, fun h ↦ ⟨h⟩⟩

/-- Every monotone sequence of integral divisorial ideals in a Mori domain stabilizes, and
conversely. -/
theorem isMoriDomain_iff_monotone {R : Type*} [CommRing R] [IsDomain R] :
    IsMoriDomain R ↔
      ∀ f : ℕ →o Ideal R,
        (∀ n : ℕ, FractionalIdeal.IsDivisorial (f n : FractionalIdeal R⁰ (FractionRing R))) →
        ∃ n : ℕ, ∀ m : ℕ, n ≤ m → f m = f n := by
  rw [isMoriDomain_def]
  let Div := {I : Ideal R //
    FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ (FractionRing R))}
  refine ⟨fun hwf f hf ↦ ?_, fun hstab ↦ ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨xmin, ⟨n, hn_eq⟩, hmin⟩ :=
      hwf.has_min (Set.range fun n ↦ (⟨f n, hf n⟩ : Div)) ⟨⟨f 0, hf 0⟩, 0, rfl⟩
    refine ⟨n, fun m hnm ↦ le_antisymm ?_ (f.monotone hnm)⟩
    by_contra hlt
    have hlt' : xmin.val < f m := by
      have hn' : f n = xmin.val := congrArg Subtype.val hn_eq
      exact hn' ▸ lt_of_le_of_ne (f.monotone hnm) fun heq ↦ hlt heq.symm.le
    exact hmin ⟨f m, hf m⟩ ⟨m, rfl⟩ hlt'
  · by_contra hnot_acc
    have hstep : ∀ y : Div, ¬ Acc (fun I J : Div ↦ J.val < I.val) y →
        ∃ z : Div, y.val < z.val ∧ ¬ Acc (fun I J : Div ↦ J.val < I.val) z := by
      intro y hy
      by_contra! hall
      exact hy ⟨y, hall⟩
    let P := { y : Div // ¬ Acc (fun I J : Div ↦ J.val < I.val) y }
    choose next hnext_lt hnext_acc using fun p : P ↦ hstep p.val p.property
    let seq : ℕ → P := Nat.rec ⟨x, hnot_acc⟩ fun _ p ↦ ⟨next p, hnext_acc p⟩
    have hseq_lt : ∀ n : ℕ, (seq n).val.val < (seq (n + 1)).val.val := fun n ↦ hnext_lt (seq n)
    obtain ⟨n, hn⟩ := hstab
      ⟨fun n ↦ (seq n).val.val, monotone_nat_of_le_succ fun n ↦ (hseq_lt n).le⟩
      (fun n ↦ (seq n).val.property)
    exact (hseq_lt n).ne (hn (n + 1) (Nat.le_succ n)).symm

private lemma wf_transport {α β : Type*} (f : α ≃ β) (r : α → α → Prop) (s : β → β → Prop)
    (hrs : ∀ a b, s (f a) (f b) ↔ r a b) (hwf : WellFounded r) : WellFounded s := by
  refine ⟨fun b ↦ ?_⟩
  have hacc : Acc r (f.symm b) := hwf.apply (f.symm b)
  have hacc' : ∀ a : α, Acc r a → Acc s (f a) := fun a ha ↦ by
    induction ha with
    | intro y _ ih =>
      refine ⟨f y, fun z hz ↦ ?_⟩
      have hz' : r (f.symm z) y := (hrs (f.symm z) y).mp (by simpa using hz)
      simpa using ih (f.symm z) hz'
  simpa using hacc' (f.symm b) hacc

/-- Fraction-field-independent characterization of Mori domains. -/
theorem isMoriDomain_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsMoriDomain R ↔
      WellFounded
        (fun I J : {I : Ideal R // FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ K)} ↦
          J.val < I.val) := by
  rw [isMoriDomain_def]
  have hdiv_iff : ∀ I : Ideal R,
      FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ (FractionRing R)) ↔
        FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ K) := fun I ↦ by
    rw [← FractionalIdeal.canonicalEquiv_coeIdeal R⁰ (FractionRing R) K I]
    exact (isDivisorial_canonicalEquiv_iff _).symm
  let e :
      {I : Ideal R // FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ (FractionRing R))} ≃
        {I : Ideal R // FractionalIdeal.IsDivisorial (I : FractionalIdeal R⁰ K)} :=
    { toFun := fun I ↦ ⟨I.val, (hdiv_iff I.val).mp I.property⟩
      invFun := fun I ↦ ⟨I.val, (hdiv_iff I.val).mpr I.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  constructor
  · intro hwf
    exact wf_transport e _ _ (fun _ _ ↦ Iff.rfl) hwf
  · intro hwf
    exact wf_transport e.symm _ _ (fun _ _ ↦ Iff.rfl) hwf

end MoriDomain

end Ring

namespace IsNoetherianRing

/-- Every Noetherian integral domain is a Mori domain. -/
instance (priority := 100) toIsMoriDomain {R : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] : Ring.IsMoriDomain R where
  wf_divisorial := InvImage.wf Subtype.val (inferInstance : IsNoetherian R R).wf

end IsNoetherianRing

namespace Ring

section MoriDomainExtension

/-- Every Mori domain is an H-domain. -/
instance (priority := 100) IsMoriDomain.toIsHDomain {R : Type*} [CommRing R] [IsDomain R]
    [IsMoriDomain R] : IsHDomain R where
  exists_fg_le_inv_eq_one I hI hIinv := by
    let K := FractionRing R
    let Div := {J : Ideal R // FractionalIdeal.IsDivisorial (J : FractionalIdeal R⁰ K)}
    let S : Set Div :=
      { J | ∃ L : Ideal R, L ≤ I ∧ L.FG ∧ L ≠ ⊥ ∧
        (J.val : FractionalIdeal R⁰ K) = FractionalIdeal.vClosure R K (L : FractionalIdeal R⁰ K) }
    have hv_div : ∀ L : Ideal R,
        ∃ J : Div,
          (J.val : FractionalIdeal R⁰ K) =
            FractionalIdeal.vClosure R K (L : FractionalIdeal R⁰ K) := by
      intro L
      have hle : FractionalIdeal.vClosure R K (L : FractionalIdeal R⁰ K) ≤ 1 :=
        ((FractionalIdeal.vClosure R K).mono
          (FractionalIdeal.coeIdeal_le_one (I := L) (S := R⁰) (P := K))).trans_eq
          FractionalIdeal.vClosure_one
      obtain ⟨J₀, hJ₀⟩ := coeIdeal_eq_of_le_one hle
      exact ⟨⟨J₀, by
        rw [FractionalIdeal.isDivisorial_iff, hJ₀, FractionalIdeal.vClosure_apply,
          FractionalIdeal.inv_inv_inv]⟩, hJ₀⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
      obtain ⟨J₀, hJ₀⟩ := hv_div (Ideal.span {a})
      exact ⟨J₀, Ideal.span {a}, (Ideal.span_singleton_le_iff_mem I).mpr haI,
        Submodule.fg_span_singleton a,
        (Submodule.ne_bot_iff _).mpr ⟨a, Ideal.mem_span_singleton_self a, ha0⟩, hJ₀⟩
    obtain ⟨Jmax, ⟨L, hLI, hLfg, hLne, hJmax⟩, hmax⟩ :=
      (isMoriDomain_def R).mp ‹_› |>.has_min S hS_ne
    have hJmax_top : Jmax.val = ⊤ := by
      by_contra hne_top
      have hnot_le : ¬ I ≤ Jmax.val := by
        intro hIJ
        have hvv : ((I : FractionalIdeal R⁰ K)⁻¹)⁻¹ ≤
            ((Jmax.val : FractionalIdeal R⁰ K)⁻¹)⁻¹ :=
          FractionalIdeal.inv_inv_mono ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hIJ)
        rw [hIinv, inv_one, FractionalIdeal.isDivisorial_iff.mp Jmax.property] at hvv
        obtain ⟨r, hr, hr_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
          (hvv (FractionalIdeal.one_mem_one R⁰))
        have hr1 : r = 1 := IsFractionRing.injective R K (hr_eq.trans (map_one _).symm)
        exact hne_top ((Ideal.eq_top_iff_one Jmax.val).mpr (hr1 ▸ hr))
      obtain ⟨x, hxI, hxJ⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
      let L' : Ideal R := L ⊔ Ideal.span {x}
      obtain ⟨J', hJ'⟩ := hv_div L'
      have hJmax_le : Jmax.val ≤ J'.val := by
        rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hJmax, hJ']
        exact (FractionalIdeal.vClosure R K).mono
          ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr le_sup_left)
      have hx_J' : x ∈ J'.val := by
        have hxv := (FractionalIdeal.vClosure R K).le_closure (L' : FractionalIdeal R⁰ K)
          (FractionalIdeal.mem_coeIdeal_of_mem R⁰
            (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))
        rw [← hJ'] at hxv
        obtain ⟨r, hr, hr_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hxv
        exact (IsFractionRing.injective R K hr_eq) ▸ hr
      exact hmax J' ⟨L', sup_le hLI ((Ideal.span_singleton_le_iff_mem I).mpr hxI),
        Submodule.FG.sup hLfg (Submodule.fg_span_singleton x),
        fun hbot ↦ hLne (le_bot_iff.mp (le_sup_left.trans_eq hbot)), hJ'⟩
        (lt_of_le_of_ne hJmax_le fun heq ↦ hxJ (heq ▸ hx_J'))
    refine ⟨L, hLI, hLfg, ?_⟩
    have hv1 : FractionalIdeal.vClosure R K (L : FractionalIdeal R⁰ K) = 1 := by
      rw [← hJmax, hJmax_top, FractionalIdeal.coeIdeal_top]
    have hinv := congrArg Inv.inv hv1
    rwa [FractionalIdeal.vClosure_apply, FractionalIdeal.inv_inv_inv, inv_one] at hinv

end MoriDomainExtension

/-! ### $v$-domains and integral closure -/

section VDomain

/-- An integral domain $R$ is a *$v$-domain* if every nonzero finitely generated ideal $I$ of $R$
is $v$-invertible. -/
class IsVDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every nonzero finitely generated ideal is $v$-invertible in `FractionRing R`. -/
  isStarInvertible_vStarOperation :
    ∀ ⦃I : Ideal R⦄, I.FG → I ≠ ⊥ →
      (FractionalIdeal.vStarOperation R (FractionRing R)).IsStarInvertible
        (I : FractionalIdeal R⁰ (FractionRing R))

/-- Definitional characterization of `Ring.IsVDomain R` in `FractionRing R`. -/
theorem isVDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsVDomain R ↔
      ∀ ⦃I : Ideal R⦄, I.FG → I ≠ ⊥ →
        (FractionalIdeal.vStarOperation R (FractionRing R)).IsStarInvertible
          (I : FractionalIdeal R⁰ (FractionRing R)) :=
  ⟨fun h ↦ h.isStarInvertible_vStarOperation, fun h ↦ ⟨h⟩⟩

/-- Fraction-field-independent characterization of $v$-domains. -/
theorem isVDomain_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsVDomain R ↔
      ∀ ⦃I : Ideal R⦄, I.FG → I ≠ ⊥ →
        (FractionalIdeal.vStarOperation R K).IsStarInvertible (I : FractionalIdeal R⁰ K) := by
  rw [isVDomain_def]
  let e := FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K
  let φ : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv R⁰ (FractionRing R) K
  have hinv_iff : ∀ J : Ideal R,
      (FractionalIdeal.vStarOperation R (FractionRing R)).IsStarInvertible
        (J : FractionalIdeal R⁰ (FractionRing R)) ↔
      (FractionalIdeal.vStarOperation R K).IsStarInvertible (J : FractionalIdeal R⁰ K) := by
    intro J
    simp only [← FractionalIdeal.StarOperation.top_eq_vStarOperation,
      FractionalIdeal.StarOperation.isStarInvertible_top_iff]
    have heq : e (((J : FractionalIdeal R⁰ (FractionRing R)) *
          (J : FractionalIdeal R⁰ (FractionRing R))⁻¹)⁻¹) =
        ((J : FractionalIdeal R⁰ K) * (J : FractionalIdeal R⁰ K)⁻¹)⁻¹ := by
      rw [canonicalEquiv_eq_map, FractionalIdeal.map_inv (FractionRing R) _ φ,
        FractionalIdeal.map_mul, FractionalIdeal.map_inv (FractionRing R) _ φ,
        ← canonicalEquiv_eq_map, FractionalIdeal.canonicalEquiv_coeIdeal]
    rw [← heq]
    exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ e.injective (h.trans (map_one e).symm)⟩
  exact ⟨fun h I hfg hne ↦ (hinv_iff I).mp (h hfg hne),
    fun h I hfg hne ↦ (hinv_iff I).mpr (h hfg hne)⟩

end VDomain

end Ring

namespace IsPruferDomain

/-- Every Prüfer domain is a $v$-domain. -/
instance (priority := 100) toIsVDomain {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] : Ring.IsVDomain R where
  isStarInvertible_vStarOperation _I hfg hne :=
    FractionalIdeal.StarOperation.IsStarInvertible.mono bot_le
      (FractionalIdeal.StarOperation.isStarInvertible_bot_iff.mpr
        (IsPruferDomain.isUnit_coeIdeal hfg hne))

end IsPruferDomain

namespace Ring

section VDomainExtension

/-- Every $v$-domain is integrally closed (`IsIntegrallyClosed`). -/
instance (priority := 100) IsVDomain.toIsIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsVDomain R] : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} hx ↦ ?_
  let K := FractionRing R
  let J : FractionalIdeal R⁰ K := FractionalIdeal.adjoinIntegral R⁰ x hx
  have hJfg : (J : Submodule R K).FG := by
    rw [FractionalIdeal.coeToSubmodule_adjoinIntegral]; exact hx.fg_adjoin_singleton
  have hJne : J ≠ 0 := fun h0 ↦ one_ne_zero ((FractionalIdeal.eq_zero_iff.mp h0) 1 (by
    change (1 : K) ∈ (J : Submodule R K)
    rw [FractionalIdeal.coeToSubmodule_adjoinIntegral]; exact (Algebra.adjoin R {x}).one_mem))
  obtain ⟨a, I, ha0, hJI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haK0 : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  have hIne : I ≠ ⊥ := fun hbot ↦ hJne (by simp [hJI, hbot])
  have hIfg : I.FG := by
    have hIeq : (I : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ (algebraMap R K a) * J := by
      rw [hJI, ← mul_assoc, ← map_mul, mul_inv_cancel₀ haK0, map_one, one_mul]
    have hmap : ((I : FractionalIdeal R⁰ K) : Submodule R K).FG := by
      rw [hIeq, FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton]
      exact Submodule.FG.mul (Submodule.fg_span_singleton _) hJfg
    rw [FractionalIdeal.coeToSubmodule_coeIdeal] at hmap
    exact Submodule.fg_of_fg_map_injective (Algebra.linearMap R K)
      (IsFractionRing.injective R K) hmap
  let s := FractionalIdeal.vStarOperation R K
  have hsI : s.IsStarInvertible (I : FractionalIdeal R⁰ K) :=
    (isVDomain_def R).mp ‹_› hIfg hIne
  have hsa : s.IsStarInvertible (FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)⁻¹) :=
    FractionalIdeal.StarOperation.IsStarInvertible.mono bot_le
      (FractionalIdeal.StarOperation.isStarInvertible_bot_iff.mpr
        (IsUnit.map (FractionalIdeal.spanSingleton R⁰)
          (Units.mk0 (algebraMap R K a)⁻¹ (inv_ne_zero haK0)).isUnit))
  have hsJ : s.IsStarInvertible J := hJI ▸ hsa.mul hsI
  have hJJ : J * J = J := by
    refine le_antisymm ?_ ?_
    · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_adjoinIntegral,
        Submodule.mul_le]
      exact fun _ hu _ hv ↦ (Algebra.adjoin R {x}).mul_mem hu hv
    · intro y hy
      rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul, ← one_mul y]
      have h1 : (1 : K) ∈ (J : Submodule R K) := by
        rw [FractionalIdeal.coeToSubmodule_adjoinIntegral]
        exact (Algebra.adjoin R {x}).one_mem
      exact Submodule.mul_mem_mul h1 hy
  have hsJ1 : s J = 1 := by
    calc s J = s (J * s (J * J⁻¹)) := by
          rw [FractionalIdeal.StarOperation.isStarInvertible_iff.mp hsJ, mul_one]
      _ = s (J * (J * J⁻¹)) := s.map_mul_right J (J * J⁻¹)
      _ = s ((J * J) * J⁻¹) := by rw [mul_assoc]
      _ = s (J * J⁻¹) := by rw [hJJ]
      _ = 1 := FractionalIdeal.StarOperation.isStarInvertible_iff.mp hsJ
  exact (FractionalIdeal.mem_one_iff R⁰).mp
    (hsJ1 ▸ s.le_self J (FractionalIdeal.mem_adjoinIntegral_self R⁰ x hx))

end VDomainExtension

/-! ### DW-domains and Krull dimension $\le 1$ -/

section DWDomain

/-- An integral domain $R$ is a *DW-domain* if every maximal ideal $M$ of $R$ is $t$-closed. -/
class IsDWDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- Every maximal ideal of $R$ is $t$-closed in `FractionRing R`. -/
  isTClosed_maximal :
    ∀ ⦃M : Ideal R⦄, M.IsMaximal →
      FractionalIdeal.IsTClosed (M : FractionalIdeal R⁰ (FractionRing R))

/-- Definitional characterization of `Ring.IsDWDomain R` in `FractionRing R`. -/
theorem isDWDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsDWDomain R ↔
      ∀ ⦃M : Ideal R⦄, M.IsMaximal →
        FractionalIdeal.IsTClosed (M : FractionalIdeal R⁰ (FractionRing R)) :=
  ⟨fun h ↦ h.isTClosed_maximal, fun h ↦ ⟨h⟩⟩

/-- Fraction-field-independent characterization of DW-domains. -/
theorem isDWDomain_iff {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsDWDomain R ↔
      ∀ ⦃M : Ideal R⦄, M.IsMaximal → FractionalIdeal.IsTClosed (M : FractionalIdeal R⁰ K) := by
  rw [isDWDomain_def]
  have hcanon : ∀ M : Ideal R,
      FractionalIdeal.canonicalEquiv R⁰ (FractionRing R) K
        (M : FractionalIdeal R⁰ (FractionRing R)) = (M : FractionalIdeal R⁰ K) :=
    fun M ↦ FractionalIdeal.canonicalEquiv_coeIdeal R⁰ (FractionRing R) K M
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · rw [← hcanon M]; exact (isTClosed_canonicalEquiv_iff _).mpr (h hM)
  · exact (isTClosed_canonicalEquiv_iff _).mp (by rw [hcanon M]; exact h hM)

end DWDomain

end Ring

/-- In any integral domain $R$ of Krull dimension $\le 1$, every maximal ideal $M$ is $t$-closed
in any fraction field $K$ of $R$. -/
theorem Ideal.isTClosed_of_isMaximal_of_ringKrullDim_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (hdim : ringKrullDim R ≤ 1)
    (M : Ideal R) [M.IsMaximal] :
    FractionalIdeal.IsTClosed (M : FractionalIdeal R⁰ K) := by
  rw [FractionalIdeal.isTClosed_iff]
  refine le_antisymm ?_ ((FractionalIdeal.tStarOperation R K).le_self _)
  obtain ⟨T, hT⟩ := coeIdeal_eq_of_le_one
    (((FractionalIdeal.tStarOperation R K).mono
      (FractionalIdeal.coeIdeal_le_one (I := M) (S := R⁰) (P := K))).trans_eq
      (FractionalIdeal.tStarOperation R K).map_one)
  have hMT : M ≤ T := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hT]
    exact (FractionalIdeal.tStarOperation R K).le_self _
  by_cases hTtop : T = ⊤
  · exfalso
    have h1_mem : (1 : K) ∈ FractionalIdeal.tStarOperation R K (M : FractionalIdeal R⁰ K) := by
      rw [← hT, hTtop, FractionalIdeal.coeIdeal_top]; exact FractionalIdeal.one_mem_one R⁰
    rw [FractionalIdeal.tStarOperation_def,
      FractionalIdeal.StarOperation.mem_finitary_iff] at h1_mem
    obtain ⟨J, hJM, hJfg, h1J⟩ := h1_mem
    have hJ_le_one : J ≤ 1 := hJM.trans
      (FractionalIdeal.coeIdeal_le_one (I := M) (S := R⁰) (P := K))
    obtain ⟨L, hLJ⟩ := coeIdeal_eq_of_le_one hJ_le_one
    have hLM : L ≤ M := by rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hLJ]; exact hJM
    have hLfg : L.FG := by
      have hmap : ((L : FractionalIdeal R⁰ K) : Submodule R K).FG := hLJ.symm ▸ hJfg
      rw [FractionalIdeal.coeToSubmodule_coeIdeal] at hmap
      exact Submodule.fg_of_fg_map_injective (Algebra.linearMap R K)
        (IsFractionRing.injective R K) hmap
    have h1L : (1 : K) ∈ FractionalIdeal.vStarOperation R K (L : FractionalIdeal R⁰ K) :=
      hLJ.symm ▸ h1J
    have hLne : L ≠ ⊥ := fun hbot ↦ by
      rw [hbot, FractionalIdeal.coeIdeal_bot, FractionalIdeal.vStarOperation_apply,
        PaperLib.FractionalIdeal.inv_zero, PaperLib.FractionalIdeal.inv_zero] at h1L
      exact one_ne_zero ((FractionalIdeal.mem_zero_iff (S := R⁰) (P := K)).mp h1L)
    have hv1 : FractionalIdeal.vStarOperation R K (L : FractionalIdeal R⁰ K) = 1 :=
      le_antisymm
        (hLJ ▸ ((FractionalIdeal.vStarOperation R K).mono hJ_le_one).trans_eq
          (FractionalIdeal.vStarOperation R K).map_one)
        (FractionalIdeal.one_le.mpr h1L)
    have hLinv : (L : FractionalIdeal R⁰ K)⁻¹ = 1 := by
      have hinv := congrArg Inv.inv hv1
      rwa [FractionalIdeal.vStarOperation_apply, FractionalIdeal.inv_inv_inv, inv_one] at hinv
    exact inv_coeIdeal_ne_one_of_fg_of_le_maximal_of_ringKrullDim_le_one hdim M hLfg hLne hLM hLinv
  · rw [← hT, (inferInstance : M.IsMaximal).eq_of_le hTtop hMT]

/-- Every integral domain of Krull dimension $\le 1$ is a DW-domain. -/
theorem Ring.IsDWDomain.of_ringKrullDim_le_one {R : Type*} [CommRing R] [IsDomain R]
    (hdim : ringKrullDim R ≤ 1) : Ring.IsDWDomain R where
  isTClosed_maximal M _ := Ideal.isTClosed_of_isMaximal_of_ringKrullDim_le_one hdim M

/-! ### Polynomial extension of $t$-closed integral ideals -/

/-- If $I \subseteq R$ is a $t$-closed integral ideal, then its polynomial extension
$I[X] = I.\mathrm{map}\; C \subseteq R[X]$ is $t$-closed in any fraction field $L$ of $R[X]$. -/
theorem FractionalIdeal.isTClosed_map_polynomial {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {I : Ideal R}
    (hI : FractionalIdeal.IsTClosed (I : FractionalIdeal R⁰ K))
    (L : Type*) [Field L] [Algebra R[X] L] [IsFractionRing R[X] L] :
    FractionalIdeal.IsTClosed
      ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) : FractionalIdeal R[X]⁰ L) := by
  classical
  have hcanon :
      FractionalIdeal.canonicalEquiv R[X]⁰ (FractionRing R[X]) L
        ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) :
          FractionalIdeal R[X]⁰ (FractionRing R[X])) =
      ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) : FractionalIdeal R[X]⁰ L) :=
    FractionalIdeal.canonicalEquiv_coeIdeal R[X]⁰ (FractionRing R[X]) L _
  rw [← hcanon, isTClosed_canonicalEquiv_iff]
  let M := FractionRing R[X]
  let IX : FractionalIdeal R[X]⁰ M :=
    ((I.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) : FractionalIdeal R[X]⁰ M)
  rw [FractionalIdeal.isTClosed_iff]
  refine le_antisymm ?_ ((FractionalIdeal.tStarOperation R[X] M).le_self IX)
  intro y hy
  rw [FractionalIdeal.tStarOperation_def, FractionalIdeal.StarOperation.mem_finitary_iff] at hy
  obtain ⟨J, hJIX, hJfg, hyJ⟩ := hy
  obtain ⟨G, hGJ⟩ := coeIdeal_eq_of_le_one (hJIX.trans
    (FractionalIdeal.coeIdeal_le_one (I := I.map Polynomial.C) (S := R[X]⁰) (P := M)))
  have hG_le : G ≤ I.map (Polynomial.C : R →+* R[X]) := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal M, hGJ]; exact hJIX
  have hGfg : G.FG := by
    have hmap : ((G : FractionalIdeal R[X]⁰ M) : Submodule R[X] M).FG := hGJ.symm ▸ hJfg
    rw [FractionalIdeal.coeToSubmodule_coeIdeal] at hmap
    exact Submodule.fg_of_fg_map_injective (Algebra.linearMap R[X] M)
      (IsFractionRing.injective R[X] M) hmap
  obtain ⟨S, hS⟩ := hGfg
  let Scoeff : Finset R := S.biUnion fun p ↦ p.support.image p.coeff
  let I₀ : Ideal R := Ideal.span (Scoeff : Set R)
  have hI₀_fg : I₀.FG := Submodule.fg_span (Finset.finite_toSet Scoeff)
  have hI₀_le : I₀ ≤ I := Ideal.span_le.mpr fun c hc ↦ by
    obtain ⟨p, hpS, hcp⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hc)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hcp
    exact Ideal.mem_map_C_iff.mp (hG_le (hS ▸ Ideal.subset_span hpS)) k
  have hvI₀_le_one : FractionalIdeal.vClosure R K (I₀ : FractionalIdeal R⁰ K) ≤ 1 :=
    ((FractionalIdeal.vClosure R K).mono
      (FractionalIdeal.coeIdeal_le_one (I := I₀) (S := R⁰) (P := K))).trans_eq
      FractionalIdeal.vClosure_one
  obtain ⟨I₀', hI₀'⟩ := coeIdeal_eq_of_le_one hvI₀_le_one
  have hI₀'_div : FractionalIdeal.IsDivisorial (I₀' : FractionalIdeal R⁰ K) := by
    rw [FractionalIdeal.isDivisorial_iff, hI₀', FractionalIdeal.vClosure_apply,
      FractionalIdeal.inv_inv_inv]
  have hI₀'_le : I₀' ≤ I := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hI₀',
      ← FractionalIdeal.isTClosed_iff.mp hI, FractionalIdeal.tStarOperation_def]
    intro z hz
    rw [FractionalIdeal.StarOperation.mem_finitary_iff]
    refine ⟨(I₀ : FractionalIdeal R⁰ K), (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hI₀_le, ?_,
      hz⟩
    rw [FractionalIdeal.coeToSubmodule_coeIdeal]
    exact Submodule.FG.map (Algebra.linearMap R K) hI₀_fg
  have hG_le_I₀'X : G ≤ I₀'.map (Polynomial.C : R →+* R[X]) := by
    rw [← hS]
    refine Ideal.span_le.mpr fun p hpS ↦ Ideal.mem_map_C_iff.mpr fun k ↦ ?_
    by_cases hk : p.coeff k = 0
    · rw [hk]; exact I₀'.zero_mem
    · have hcI₀ : p.coeff k ∈ I₀ := Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨p, hpS,
          Finset.mem_image.mpr ⟨k, Polynomial.mem_support_iff.mpr hk, rfl⟩⟩))
      have hcK : algebraMap R K (p.coeff k) ∈
          FractionalIdeal.vClosure R K (I₀ : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.vClosure R K).le_closure (I₀ : FractionalIdeal R⁰ K)
          (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hcI₀)
      rw [← hI₀'] at hcK
      obtain ⟨r, hr, hr_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hcK
      exact (IsFractionRing.injective R K hr_eq) ▸ hr
  have hy_div : y ∈ FractionalIdeal.vClosure R[X] M
      ((I₀'.map (Polynomial.C : R →+* R[X]) : Ideal R[X]) : FractionalIdeal R[X]⁰ M) :=
    (FractionalIdeal.vStarOperation R[X] M).mono
      ((FractionalIdeal.coeIdeal_le_coeIdeal M).mpr hG_le_I₀'X) (hGJ.symm ▸ hyJ)
  rw [FractionalIdeal.isDivisorial_iff_vClosure_eq.mp
    (FractionalIdeal.isDivisorial_map_polynomial hI₀'_div)] at hy_div
  exact (FractionalIdeal.coeIdeal_le_coeIdeal M).mpr (Ideal.map_mono hI₀'_le) hy_div

/-! ### Dimension-one coherence criteria and separation witnesses -/

namespace Ring

section DimensionOneCoherence

/-- Any coherent H-domain of Krull dimension $\le 1$ is Noetherian. -/
theorem isNoetherianRing_of_isCoherentRing_of_isHDomain {R : Type*} [CommRing R] [IsDomain R]
    (hdim : ringKrullDim R ≤ 1) [TauCeti.IsCoherentRing R] [IsHDomain R] :
    IsNoetherianRing R := by
  refine IsNoetherianRing.of_prime_ne_bot fun P hPprime hPne ↦ ?_
  have hPmax : P.IsMaximal :=
    (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp
      (Ring.krullDimLE_iff.mpr hdim) P hPne hPprime
  let K := FractionRing R
  by_cases hPinv : (P : FractionalIdeal R⁰ K)⁻¹ = 1
  · obtain ⟨L, hLP, hLfg, hLinv⟩ := (isHDomain_def R).mp ‹_› hPne hPinv
    have hLne : L ≠ ⊥ := fun hbot ↦ by
      rw [hbot, FractionalIdeal.coeIdeal_bot, PaperLib.FractionalIdeal.inv_zero] at hLinv
      exact zero_ne_one hLinv
    exact False.elim
      (inv_coeIdeal_ne_one_of_fg_of_le_maximal_of_ringKrullDim_le_one hdim P hLfg hLne hLP hLinv)
  · have h1_le : (1 : FractionalIdeal R⁰ K) ≤ (P : FractionalIdeal R⁰ K)⁻¹ := by
      rw [← inv_one]
      exact PaperLib.FractionalIdeal.div_antitone_right (1 : FractionalIdeal R⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hPne)
        (FractionalIdeal.coeIdeal_le_one (I := P) (S := R⁰) (P := K))
    obtain ⟨x, hxP, hx1⟩ := not_le_iff_exists_mem_notMem.mp
      (fun hle ↦ hPinv (le_antisymm hle h1_le))
    obtain ⟨a, b, hb_mem, hcab⟩ := IsFractionRing.div_surjective R x
    have hbK : algebraMap R K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
    have hnot_dvd : ¬ b ∣ a := by
      rintro ⟨q, rfl⟩
      exact hx1 ((FractionalIdeal.mem_one_iff R⁰).mpr
        ⟨q, by rw [← hcab, map_mul, mul_div_cancel_left₀ _ hbK]⟩)
    let C : Ideal R := PaperLib.Ideal.divColon b a
    have hPC : P ≤ C := by
      intro p hp
      rw [PaperLib.Ideal.mem_divColon_iff]
      obtain ⟨q, hq⟩ := (FractionalIdeal.mem_one_iff R⁰).mp
        ((FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hPne)).mp hxP
          (algebraMap R K p) (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hp))
      rw [← hcab, div_mul_eq_mul_div, eq_div_iff hbK, ← map_mul, ← map_mul] at hq
      exact ⟨q, by rw [mul_comm b q, IsFractionRing.injective R K hq, mul_comm]⟩
    have hC_ne_top : C ≠ ⊤ := by
      rw [ne_eq, Ideal.eq_top_iff_one, PaperLib.Ideal.mem_divColon_iff, one_mul]; exact hnot_dvd
    rw [hPmax.eq_of_le hC_ne_top hPC]
    exact (isFiniteConductorDomain_iff_colon_fg.mp inferInstance) b a

/-- Any coherent Mori domain of Krull dimension $\le 1$ is Noetherian. -/
theorem isNoetherianRing_of_isCoherentRing_of_isMoriDomain {R : Type*} [CommRing R] [IsDomain R]
    (hdim : ringKrullDim R ≤ 1) [TauCeti.IsCoherentRing R] [IsMoriDomain R] :
    IsNoetherianRing R :=
  isNoetherianRing_of_isCoherentRing_of_isHDomain hdim

private lemma valuationRing_of_isLocalRing_of_isCoherentRing_of_isIntegrallyClosed_of_dimLEOne
    {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [TauCeti.IsCoherentRing A]
    [IsIntegrallyClosed A] [Ring.DimensionLEOne A] :
    ValuationRing A := by
  classical
  let K := FractionRing A
  rw [ValuationRing.iff_isInteger_or_isInteger (R := A) (K := K)]
  intro x
  by_cases hx1 : x ∈ (1 : FractionalIdeal A⁰ K)
  · exact Or.inl ((FractionalIdeal.mem_one_iff A⁰).mp hx1)
  · obtain ⟨a, b, hb_mem, hcab⟩ := IsFractionRing.div_surjective A x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    have hbK : algebraMap A K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
    let Ix : Ideal A := PaperLib.Ideal.divColon b a
    have hIx_mem_iff : ∀ r : A, r ∈ Ix ↔ algebraMap A K r * x ∈ (1 : FractionalIdeal A⁰ K) := by
      intro r
      rw [PaperLib.Ideal.mem_divColon_iff, FractionalIdeal.mem_one_iff A⁰]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
      · rw [← hcab, mul_div_assoc', eq_div_iff hbK, ← map_mul, ← map_mul,
          mul_comm q b, ← hq, mul_comm r a]
      · rw [← hcab, mul_div_assoc', eq_div_iff hbK, ← map_mul, ← map_mul] at hq
        exact ⟨q, by rw [mul_comm b q, ← IsFractionRing.injective A K hq]⟩
    have hIx_fg : Ix.FG := (isFiniteConductorDomain_iff_colon_fg.mp inferInstance) b a
    have hIx_ne_bot : Ix ≠ ⊥ := (Submodule.ne_bot_iff Ix).mpr
      ⟨b, (hIx_mem_iff b).mpr ((FractionalIdeal.mem_one_iff A⁰).mpr
        ⟨a, by rw [← hcab, mul_div_cancel₀ _ hbK]⟩), hb0⟩
    have hIx_ne_top : Ix ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : A) ∈ Ix := (Ideal.eq_top_iff_one Ix).mp htop
      rw [hIx_mem_iff, map_one, one_mul] at h1
      exact hx1 h1
    let Jx : Ideal A :=
      { carrier := { s : A | ∃ r ∈ Ix, algebraMap A K r * x = algebraMap A K s }
        zero_mem' := by
          rw [Set.mem_ofPred_eq]; exact ⟨0, Ix.zero_mem, by rw [map_zero, zero_mul]⟩
        add_mem' := fun {s₁ s₂} hs₁ hs₂ ↦ by
          rw [Set.mem_ofPred_eq] at hs₁ hs₂ ⊢
          obtain ⟨r₁, hr₁, h₁⟩ := hs₁
          obtain ⟨r₂, hr₂, h₂⟩ := hs₂
          exact ⟨r₁ + r₂, Ix.add_mem hr₁ hr₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
        smul_mem' := fun c {s} hs ↦ by
          rw [Set.mem_ofPred_eq] at hs ⊢
          obtain ⟨r, hr, h₁⟩ := hs
          exact ⟨c * r, Ix.mul_mem_left c hr, by
            rw [smul_eq_mul, map_mul, mul_assoc, h₁, ← map_mul]⟩ }
    have hJx_mem : ∀ s : A, s ∈ Jx ↔ ∃ r ∈ Ix, algebraMap A K r * x = algebraMap A K s :=
      fun _ ↦ Iff.rfl
    have hJx_fg : Jx.FG := by
      have hmap : Submodule.map (Algebra.linearMap A K) Jx =
          Submodule.map (LinearMap.mulRight A x) (Submodule.map (Algebra.linearMap A K) Ix) := by
        ext z
        simp only [Submodule.mem_map, Algebra.linearMap_apply, LinearMap.mulRight_apply]
        refine ⟨fun ⟨s, hsJx, hsz⟩ ↦ ?_, fun ⟨_, ⟨r, hrIx, rfl⟩, hwx⟩ ↦ ?_⟩
        · obtain ⟨r, hrIx, hrx⟩ := (hJx_mem s).mp hsJx
          exact ⟨algebraMap A K r, ⟨r, hrIx, rfl⟩, hrx.trans hsz⟩
        · obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff A⁰).mp ((hIx_mem_iff r).mp hrIx)
          exact ⟨s, (hJx_mem s).mpr ⟨r, hrIx, hs.symm⟩, hs.trans hwx⟩
      refine Submodule.fg_of_fg_map_injective (Algebra.linearMap A K)
        (IsFractionRing.injective A K) ?_
      rw [hmap]
      exact Submodule.FG.map (LinearMap.mulRight A x)
        (Submodule.FG.map (Algebra.linearMap A K) hIx_fg)
    by_cases hJx_top : Jx = ⊤
    · obtain ⟨r, _, hr⟩ := (Ideal.eq_top_iff_one Jx).mp hJx_top
      rw [map_one] at hr
      refine Or.inr ⟨r, ?_⟩
      have hx0 : x ≠ 0 := fun hx0 ↦ hx1 (hx0 ▸ (FractionalIdeal.zero_mem _))
      exact mul_left_cancel₀ hx0 (by rw [mul_inv_cancel₀ hx0, ← hr, mul_comm])
    · have hrad : IsLocalRing.maximalIdeal A ≤ Ix.radical := by
        rw [Ideal.radical_eq_sInf]
        refine le_sInf fun Q ⟨hIxQ, hQprime⟩ ↦ ?_
        have hQne : Q ≠ ⊥ := fun hbot ↦ hIx_ne_bot (le_bot_iff.mp (hIxQ.trans_eq hbot))
        exact (IsLocalRing.eq_maximalIdeal (hQprime.isMaximal hQne)).ge
      have hP_exists : ∃ k : ℕ, Jx ^ k ≤ Ix :=
        exists_pow_le_of_fg_le_radical hJx_fg ((IsLocalRing.le_maximalIdeal hJx_top).trans hrad)
      let k := Nat.find hP_exists
      have hJxk : Jx ^ k ≤ Ix := Nat.find_spec hP_exists
      have hk_ne : k ≠ 0 := fun hk0 ↦
        hx1 (by
          have h1 : (1 : A) ∈ Ix := hJxk (by simp [hk0])
          simpa [hIx_mem_iff] using h1)
      obtain ⟨r, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      obtain ⟨y, hyJr, hyIx⟩ := not_le_iff_exists_mem_notMem.mp
        (Nat.find_min hP_exists (hk_eq ▸ Nat.lt_succ_self r))
      let M_Ix : Submodule A K := Submodule.map (Algebra.linearMap A K) Ix
      have hMIx_ne : M_Ix ≠ ⊥ := (Submodule.ne_bot_iff M_Ix).mpr
        ⟨algebraMap A K b, Submodule.mem_map_of_mem ((hIx_mem_iff b).mpr
          ((FractionalIdeal.mem_one_iff A⁰).mpr
            ⟨a, by rw [← hcab, mul_div_cancel₀ _ hbK]⟩)), hbK⟩
      have hsmul_mem : ∀ z ∈ M_Ix, (algebraMap A K y * x) • z ∈ M_Ix := by
        rintro _ ⟨u, huIx, rfl⟩
        obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff A⁰).mp ((hIx_mem_iff u).mp huIx)
        have hsJx : s ∈ Jx := (hJx_mem s).mpr ⟨u, huIx, hs.symm⟩
        refine ⟨y * s, hJxk (hk_eq ▸ by
          rw [pow_succ]; exact Ideal.mul_mem_mul hyJr hsJx), ?_⟩
        simp only [Algebra.linearMap_apply, smul_eq_mul, map_mul]
        rw [hs]
        ring
      have hint : IsIntegral A (algebraMap A K y * x) :=
        isIntegral_of_smul_mem_submodule M_Ix hMIx_ne
          (Submodule.FG.map (Algebra.linearMap A K) hIx_fg) (algebraMap A K y * x) hsmul_mem
      exact False.elim (hyIx ((hIx_mem_iff y).mpr
        ((FractionalIdeal.mem_one_iff A⁰).mpr ((isIntegrallyClosed_iff K).mp ‹_› hint))))

/-- Any coherent $v$-domain of Krull dimension $\le 1$ is a Prüfer domain. -/
theorem isPruferDomain_of_isCoherentRing_of_isVDomain {R : Type*} [CommRing R] [IsDomain R]
    (hdim : ringKrullDim R ≤ 1) [TauCeti.IsCoherentRing R] [IsVDomain R] :
    IsPruferDomain R := by
  have hdim1 : Ring.DimensionLEOne R :=
    ⟨fun {P} hPne hP ↦
      (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp
        (Ring.krullDimLE_iff.mpr hdim) P hPne hP⟩
  rw [isPruferDomain_iff_forall_maximalSpectrum_valuationRing]
  intro M
  have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
  have : Ring.DimensionLEOne (Localization.AtPrime M.asIdeal) :=
    Ring.DimensionLEOne.localization (Localization.AtPrime M.asIdeal)
      M.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed (Localization.AtPrime M.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (M := M.asIdeal.primeCompl)
      (S := Localization.AtPrime M.asIdeal) M.asIdeal.primeCompl_le_nonZeroDivisors
  exact valuationRing_of_isLocalRing_of_isCoherentRing_of_isIntegrallyClosed_of_dimLEOne

end DimensionOneCoherence

/-! ### Concrete positive and negative separation witnesses -/

section Witnesses

/-- Positive witness: $\mathbb{Z}$ is a Mori domain. -/
theorem isMoriDomain_int : IsMoriDomain ℤ := inferInstance

/-- Positive witness: $\mathbb{Z}$ is an H-domain. -/
theorem isHDomain_int : IsHDomain ℤ := inferInstance

/-- Positive witness: $\mathbb{Z}$ is a $v$-domain. -/
theorem isVDomain_int : IsVDomain ℤ := inferInstance

/-- Positive witness: $\mathbb{Z}$ is a DW-domain. -/
theorem isDWDomain_int : IsDWDomain ℤ :=
  IsDWDomain.of_ringKrullDim_le_one
    (Ring.krullDimLE_iff.mp ((Ring.krullDimLE_one_iff_of_noZeroDivisors (R := ℤ)).mpr
      fun _ hPne hP ↦ hP.isMaximal hPne))

end Witnesses

end Ring

private lemma ringKrullDim_hahnSeries_valuation_integer_rat_le_one :
    ringKrullDim (HahnSeries.valuation ℚ ℚ).integer ≤ 1 := by
  let V := (HahnSeries.valuation ℚ ℚ).integer
  refine Ring.krullDimLE_iff.mp
    ((Ring.krullDimLE_one_iff_of_noZeroDivisors (R := V)).mpr fun P hPne hP ↦ ?_)
  rw [Ideal.isMaximal_def]
  refine ⟨hP.ne_top, fun Q hPQ ↦ ?_⟩
  obtain ⟨y, hyQ, hyP⟩ := not_le_iff_exists_mem_notMem.mp (not_le_of_gt hPQ)
  by_cases hy_unit : IsUnit y
  · exact Ideal.eq_top_of_isUnit_mem Q hyQ hy_unit
  · exfalso
    have hy0 : y ≠ 0 := fun hy0 ↦ hyP (hy0 ▸ P.zero_mem)
    have hyH0 : (y : HahnSeries ℚ ℚ) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
    have hy_val_lt : HahnSeries.valuation ℚ ℚ (y : HahnSeries ℚ ℚ) < 1 := by
      refine lt_of_le_of_ne y.property fun heq ↦ hy_unit ?_
      have hinv_mem : (y : HahnSeries ℚ ℚ)⁻¹ ∈ V := by
        rw [Valuation.mem_integer_iff, map_inv₀, heq, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(y : HahnSeries ℚ ℚ)⁻¹, hinv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hyH0)⟩
    rw [HahnSeries.valuation_eq_exp_neg_order hyH0, ← WithZero.exp_zero, WithZero.exp_lt_exp,
      neg_lt_zero] at hy_val_lt
    obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hPne
    have hxH0 : (x : HahnSeries ℚ ℚ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := exists_nat_gt ((x : HahnSeries ℚ ℚ).order / (y : HahnSeries ℚ ℚ).order)
    have hord_lt : (x : HahnSeries ℚ ℚ).order < (n : ℚ) * (y : HahnSeries ℚ ℚ).order :=
      (div_lt_iff₀ hy_val_lt).mp hn
    have hval_le : HahnSeries.valuation ℚ ℚ ((y ^ n : V) : HahnSeries ℚ ℚ) ≤
        HahnSeries.valuation ℚ ℚ (x : HahnSeries ℚ ℚ) := by
      change HahnSeries.valuation ℚ ℚ ((y : HahnSeries ℚ ℚ) ^ n) ≤ _
      rw [map_pow, HahnSeries.valuation_eq_exp_neg_order hyH0,
        HahnSeries.valuation_eq_exp_neg_order hxH0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
        nsmul_eq_mul, mul_neg, neg_le_neg_iff]
      exact hord_lt.le
    have hquot_mem : (y : HahnSeries ℚ ℚ) ^ n * (x : HahnSeries ℚ ℚ)⁻¹ ∈ V := by
      rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ hval_le (zero_le : (0 : WithZero (Multiplicative ℚ)) ≤ _)
    obtain ⟨z, hz⟩ : x ∣ y ^ n :=
      ⟨⟨(y : HahnSeries ℚ ℚ) ^ n * (x : HahnSeries ℚ ℚ)⁻¹, hquot_mem⟩, Subtype.ext (by
        change (y : HahnSeries ℚ ℚ) ^ n =
          (x : HahnSeries ℚ ℚ) * ((y : HahnSeries ℚ ℚ) ^ n * (x : HahnSeries ℚ ℚ)⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ hxH0, mul_one])⟩
    exact hyP (hP.mem_of_pow_mem n (hz ▸ P.mul_mem_right z hxP))

namespace HahnSeries

/-- Negative separation witness: the valuation subring `(HahnSeries.valuation ℚ ℚ).integer` of
rational Hahn series is a $1$-dimensional coherent Prüfer domain that is not Noetherian; hence it
is a DW-domain and a $v$-domain, yet fails to be an H-domain or a Mori domain. -/
theorem isDWDomain_and_not_isHDomain_valuation_integer_rat :
    Ring.IsDWDomain (HahnSeries.valuation ℚ ℚ).integer ∧
      Ring.IsVDomain (HahnSeries.valuation ℚ ℚ).integer ∧
      ¬ Ring.IsHDomain (HahnSeries.valuation ℚ ℚ).integer ∧
      ¬ Ring.IsMoriDomain (HahnSeries.valuation ℚ ℚ).integer := by
  have hPrufer : IsPruferDomain (HahnSeries.valuation ℚ ℚ).integer :=
    HahnSeries.isPruferDomain_valuation_integer_rat
  have hCoh : TauCeti.IsCoherentRing (HahnSeries.valuation ℚ ℚ).integer :=
    IsPruferDomain.isCoherentRing
  have hdim : ringKrullDim (HahnSeries.valuation ℚ ℚ).integer ≤ 1 :=
    ringKrullDim_hahnSeries_valuation_integer_rat_le_one
  have hDW : Ring.IsDWDomain (HahnSeries.valuation ℚ ℚ).integer :=
    Ring.IsDWDomain.of_ringKrullDim_le_one hdim
  have hV : Ring.IsVDomain (HahnSeries.valuation ℚ ℚ).integer := inferInstance
  have hnotH : ¬ Ring.IsHDomain (HahnSeries.valuation ℚ ℚ).integer := fun _ ↦
    HahnSeries.not_isNoetherianRing_valuation_integer_rat
      (Ring.isNoetherianRing_of_isCoherentRing_of_isHDomain hdim)
  have hnotMori : ¬ Ring.IsMoriDomain (HahnSeries.valuation ℚ ℚ).integer := fun _ ↦
    hnotH (Ring.IsMoriDomain.toIsHDomain (R := (HahnSeries.valuation ℚ ℚ).integer))
  exact ⟨hDW, hV, hnotH, hnotMori⟩

end HahnSeries
