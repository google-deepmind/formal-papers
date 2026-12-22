module

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Concrete Unmixed and Embedded-Component Polynomial Witnesses

This module constructs concrete positive and negative polynomial witnesses for Macaulay's
unmixedness theorem over `ℚ[X₀, X₁]` — height-unmixed `(X₀, X₁)` of height `2`, height-unmixed
`(X₀ X₁)` of height `1`, and non-unmixed `(X₀², X₀ X₁)` with embedded associated prime `(X₀, X₁)` —
and exhibits the nontrivial `2`-dimensional non-Cohen–Macaulay quotient ring
`ℚ[X₀, X₁, X₂] ⧸ (X₀², X₀ X₁)` whose principal height-`1` ideal `(X̄₂)` fails to be unmixed.

## Main declarations

- `MvPolynomial.isHeightUnmixed_ofList_X_zero_X_one_rat`,
  `MvPolynomial.ofList_X_zero_X_one_unmixed_witness_rat`: height-`2` unmixed witness `(X₀, X₁)`.
- `MvPolynomial.isHeightUnmixed_span_X_zero_mul_X_one_rat`,
  `MvPolynomial.span_X_zero_mul_X_one_unmixed_witness_rat`: height-`1` unmixed witness `(X₀ X₁)`.
- `MvPolynomial.span_X_zero_sq_mul_witness_rat`,
  `MvPolynomial.span_X_zero_sq_mul_embedded_and_not_isUnmixed_rat`: embedded-component negative
  witness `(X₀², X₀ X₁)` in `ℚ[X₀, X₁]`.
- `MvPolynomial.not_isCohenMacaulay_and_principal_not_isUnmixed_quotient_three_rat`: failure of
  Macaulay's unmixedness for a principal height-`1` ideal in `ℚ[X₀, X₁, X₂] ⧸ (X₀², X₀ X₁)`.
-/
@[expose] public section

open RingTheory.Sequence

private lemma associatedPrimes_quotient_comap_of_surjective {R S : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} (hφ : Function.Surjective φ) (J : Ideal S) :
    associatedPrimes R (R ⧸ J.comap φ) = Ideal.comap φ '' associatedPrimes S (S ⧸ J) := by
  have hker : RingHom.ker ((Ideal.Quotient.mk J).comp φ) = J.comap φ := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  let qEquiv : R ⧸ J.comap φ ≃+* S ⧸ J := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hφ))
  have hcolon (x : R ⧸ J.comap φ) : (⊥ : Submodule R (R ⧸ J.comap φ)).colon {x} =
      ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).comap φ := by
    ext r; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.mem_comap,
      Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk (J.comap φ) (r * a) = 0 ↔ Ideal.Quotient.mk J (φ r * φ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_mul]
  ext p; simp only [AssociatedPrimes.mem_iff, Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    refine ⟨((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical, ⟨?_, qEquiv x, rfl⟩,
      by rw [Ideal.comap_radical, hcolon x]⟩
    have hmap := Ideal.map_comap_of_surjective φ hφ
      ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical
    have hker_le : RingHom.ker φ ≤ ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical.comap φ :=
      Ideal.ker_le_comap φ
    rw [Ideal.comap_radical, ← hcolon x] at hmap hker_le
    exact hmap ▸ Ideal.map_isPrime_of_surjective hφ hker_le
  · rintro ⟨_, ⟨hprime, y, rfl⟩, rfl⟩
    exact ⟨Ideal.IsPrime.comap φ (hK := hprime), qEquiv.symm y,
      by rw [hcolon (qEquiv.symm y), qEquiv.apply_symm_apply, Ideal.comap_radical]⟩

/-! ### Concrete unmixed and embedded-component polynomial witnesses -/

namespace MvPolynomial

section PolynomialWitnesses

private lemma isPrime_span_X_rat {n : ℕ} (i : Fin n) :
    (Ideal.span ({X i} : Set (MvPolynomial (Fin n) ℚ))).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero i)).mpr prime_X

private lemma height_span_X_rat {n : ℕ} (i : Fin n) :
    (Ideal.span ({X i} : Set (MvPolynomial (Fin n) ℚ))).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero i))
    fun hu ↦ (isPrime_span_X_rat i).ne_top (Ideal.span_singleton_eq_top.mpr hu)

private lemma radical_span_X_sq_mul_rat {n : ℕ} (i j : Fin n) :
    (Ideal.span ({X i ^ 2, X i * X j} : Set (MvPolynomial (Fin n) ℚ))).radical =
      Ideal.span ({X i} : Set (MvPolynomial (Fin n) ℚ)) := by
  refine le_antisymm ((isPrime_span_X_rat i).radical_le_iff.mpr (Ideal.span_le.mpr ?_)) ?_
  · rintro z (rfl | rfl)
    · exact sq (X i : MvPolynomial (Fin n) ℚ) ▸
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_radical_iff]
    exact ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩

private lemma isMaximal_span_X_zero_X_one_rat :
    (Ideal.span ({X (0 : Fin 2), X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).IsMaximal := by
  have heq : Ideal.span ({X (0 : Fin 2), X 1} : Set (MvPolynomial (Fin 2) ℚ)) =
      idealOfVars (Fin 2) ℚ := by congr 1; ext f; simp [Fin.exists_fin_two, eq_comm]
  exact heq ▸ inferInstance

private lemma mem_span_X_zero_X_one_iff_mul_X_zero_mem (f : MvPolynomial (Fin 2) ℚ) :
    f ∈ Ideal.span ({X (0 : Fin 2), X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) ↔
      f * X 0 ∈
        Ideal.span ({X (0 : Fin 2) ^ 2, X (0 : Fin 2) * X (1 : Fin 2)} :
          Set (MvPolynomial (Fin 2) ℚ)) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf
    exact hab ▸ Ideal.mem_span_pair.mpr ⟨a, b, by ring⟩
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf
    have hmul : X (0 : Fin 2) * f = X (0 : Fin 2) * (a * X 0 + b * X 1) := by
      linear_combination -hab
    exact (mul_left_cancel₀ (X_ne_zero 0) hmul) ▸ Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩

private lemma X_notMem_span_X_of_ne_rat {i j : Fin 2} (hij : i ≠ j) :
    X i ∉ Ideal.span ({X j} : Set (MvPolynomial (Fin 2) ℚ)) := fun hmem ↦ by
  classical
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hev := congrArg (eval (fun k : Fin 2 ↦ if k = i then (1 : ℚ) else 0)) hg
  simp [hij.symm] at hev

/-- Over `ℚ[X₀, X₁]`, `(X₀, X₁) = Ideal.ofList [X 0, X 1]` is height-unmixed of height `2`. -/
theorem isHeightUnmixed_ofList_X_zero_X_one_rat :
    (Ideal.ofList
      [(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X (1 : Fin 2)]).IsHeightUnmixed 2 := by
  have hreg : IsRegular (MvPolynomial (Fin 2) ℚ)
      [(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), X (1 : Fin 2)] := by
    simpa using isRegular_map_X (R := ℚ) ([0, 1] : List (Fin 2)) (by decide)
  exact TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isRegular hreg

/-- Over `R = ℚ[X₀, X₁]`, the maximal ideal `m₀ = Ideal.ofList [X 0, X 1] = Ideal.span {X 0, X 1}`
is proper and height-unmixed of height `2`, with
`associatedPrimes R (R ⧸ m₀) = m₀.minimalPrimes = {Ideal.span {X 0, X 1}}`. -/
theorem ofList_X_zero_X_one_unmixed_witness_rat :
    let R := MvPolynomial (Fin 2) ℚ
    let m₀ : Ideal R := Ideal.ofList [X 0, X 1]
    m₀ = Ideal.span {X 0, X 1} ∧ m₀ ≠ ⊤ ∧ m₀.IsHeightUnmixed 2 ∧
      m₀.minimalPrimes = {Ideal.span {X 0, X 1}} ∧
      associatedPrimes R (R ⧸ m₀) = {Ideal.span {X 0, X 1}} := by
  intro R m₀
  have hm0_eq : m₀ = Ideal.span ({X (0 : Fin 2), X 1} : Set R) := by
    rw [show m₀ = Ideal.ofList [X 0, X 1] from rfl, Ideal.ofList_cons, Ideal.ofList_singleton,
      ← Ideal.span_union, Set.singleton_union]
  have hm0_max : m₀.IsMaximal := hm0_eq ▸ isMaximal_span_X_zero_X_one_rat
  have hm0_prime : m₀.IsPrime := hm0_max.isPrime
  have hunmix : m₀.IsHeightUnmixed 2 := isHeightUnmixed_ofList_X_zero_X_one_rat
  have hmin : m₀.minimalPrimes = {Ideal.span ({X (0 : Fin 2), X 1} : Set R)} :=
    hm0_eq ▸ Ideal.minimalPrimes_eq_subsingleton_self
  exact ⟨hm0_eq, hm0_max.ne_top, hunmix, hmin, hunmix.isUnmixed.associatedPrimes_eq.trans hmin⟩

/-- Over `ℚ[X₀, X₁]`, the principal monomial ideal `(X₀ * X₁)` is height-unmixed of height `1`. -/
theorem isHeightUnmixed_span_X_zero_mul_X_one_rat :
    (Ideal.span ({X (0 : Fin 2) * X (1 : Fin 2)} :
      Set (MvPolynomial (Fin 2) ℚ))).IsHeightUnmixed 1 := by
  let x : MvPolynomial (Fin 2) ℚ := X 0 * X 1
  have hweak : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x] :=
    (isWeaklyRegular_singleton_iff (MvPolynomial (Fin 2) ℚ) x).mpr
      (IsSMulRegular.of_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)))
  have hle : Ideal.span ({x} : Set (MvPolynomial (Fin 2) ℚ)) ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_mul, constantCoeff_X, zero_mul]
  have hne_top : Ideal.ofList [x] ≠ ⊤ :=
    Ideal.ofList_singleton x ▸ ne_top_of_le_ne_top (RingHom.ker_ne_top constantCoeff) hle
  simpa [x, Ideal.ofList_singleton] using
    TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isWeaklyRegular hweak hne_top

/-- Over `R = ℚ[X₀, X₁]`, the principal monomial ideal `I₁ = Ideal.span {X 0 * X 1}` is proper and
height-unmixed of height `1`, with
`associatedPrimes R (R ⧸ I₁) = I₁.minimalPrimes = {Ideal.span {X 0}, Ideal.span {X 1}}`. -/
theorem span_X_zero_mul_X_one_unmixed_witness_rat :
    let R := MvPolynomial (Fin 2) ℚ
    let I₁ : Ideal R := Ideal.span {X 0 * X 1}
    I₁ ≠ ⊤ ∧ I₁.IsHeightUnmixed 1 ∧
      I₁.minimalPrimes = {Ideal.span {X 0}, Ideal.span {X 1}} ∧
      associatedPrimes R (R ⧸ I₁) = {Ideal.span {X 0}, Ideal.span {X 1}} := by
  intro R I₁
  let p₀ : Ideal R := Ideal.span {X 0}
  let p₁ : Ideal R := Ideal.span {X 1}
  have hp₀ : p₀.IsPrime := isPrime_span_X_rat 0
  have hp₁ : p₁.IsPrime := isPrime_span_X_rat 1
  have hI₁_p₀ : I₁ ≤ p₀ := p₀.span_singleton_le_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hI₁_p₁ : I₁ ≤ p₁ := p₁.span_singleton_le_iff_mem.mpr
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hsub_prime : ∀ {q : Ideal R}, q.IsPrime → I₁ ≤ q → p₀ ≤ q ∨ p₁ ≤ q := fun {q} hq hIq ↦
    (hq.mem_or_mem (hIq (Ideal.mem_span_singleton_self _))).imp
      q.span_singleton_le_iff_mem.mpr q.span_singleton_le_iff_mem.mpr
  have hmin : I₁.minimalPrimes = {p₀, p₁} := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ (hsub_prime hq.isPrime hq.le).imp
      (fun h0 ↦ le_antisymm (hq.2 ⟨hp₀, hI₁_p₀⟩ h0) h0)
      (fun h1 ↦ le_antisymm (hq.2 ⟨hp₁, hI₁_p₁⟩ h1) h1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨hp₀, hI₁_p₀⟩, fun q ⟨hq, hIq⟩ hqp₀ ↦ (hsub_prime hq hIq).resolve_right fun hp₁q ↦
        X_notMem_span_X_of_ne_rat (by decide) (hqp₀ (hp₁q (Ideal.mem_span_singleton_self _)))⟩
    · exact ⟨⟨hp₁, hI₁_p₁⟩, fun q ⟨hq, hIq⟩ hqp₁ ↦ (hsub_prime hq hIq).resolve_left fun hp₀q ↦
        X_notMem_span_X_of_ne_rat (by decide) (hqp₁ (hp₀q (Ideal.mem_span_singleton_self _)))⟩
  have hunmix : I₁.IsHeightUnmixed 1 := isHeightUnmixed_span_X_zero_mul_X_one_rat
  exact ⟨ne_top_of_le_ne_top hp₀.ne_top hI₁_p₀, hunmix, hmin,
    hunmix.isUnmixed.associatedPrimes_eq.trans hmin⟩

private lemma span_X_zero_sq_mul_eq_inf_rat :
    (Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ))) =
      Ideal.span {X 0} ⊓ Ideal.span {X 0 ^ 2, X 1} := by
  refine le_antisymm (le_inf (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) fun f ⟨hf0, hf2⟩ ↦ ?_
  · rintro z (rfl | rfl)
    · exact sq (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ▸
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf0
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf2
    have hdvd : X (0 : Fin 2) ∣ b * X 1 := ⟨q - a * X 0, by linear_combination hab⟩
    obtain ⟨c, rfl⟩ := (prime_X.dvd_or_dvd hdvd).resolve_right fun h01 ↦
      X_notMem_span_X_of_ne_rat (by decide) (Ideal.mem_span_singleton.mpr h01)
    exact Ideal.mem_span_pair.mpr ⟨a, c, by linear_combination hab⟩

/-- Over `R = ℚ[X₀, X₁]`, the `2`-generated ideal `J = Ideal.span {X 0 ^ 2, X 0 * X 1}` is proper
with `J.radical = Ideal.span {X 0}`, `J.minimalPrimes = {Ideal.span {X 0}}`, `J.height = 1`, and
`associatedPrimes R (R ⧸ J) = {Ideal.span {X 0}, Ideal.span {X 0, X 1}}`, so `(X₀, X₁)` is an
embedded associated prime of `R ⧸ J` and `J` is not unmixed. -/
theorem span_X_zero_sq_mul_witness_rat :
    let R := MvPolynomial (Fin 2) ℚ
    let J : Ideal R := Ideal.span {X 0 ^ 2, X 0 * X 1}
    let p₀ : Ideal R := Ideal.span {X 0}
    let m₀ : Ideal R := Ideal.span {X 0, X 1}
    J ≠ ⊤ ∧ J.radical = p₀ ∧ J.minimalPrimes = {p₀} ∧ J.height = 1 ∧
      associatedPrimes R (R ⧸ J) = {p₀, m₀} ∧
      m₀ ∈ associatedPrimes R (R ⧸ J) \ J.minimalPrimes ∧
      ¬ J.IsUnmixed := by
  intro R J p₀ m₀
  have hp0_prime : p₀.IsPrime := isPrime_span_X_rat 0
  have hrad : J.radical = p₀ := radical_span_X_sq_mul_rat 0 1
  have hmin : J.minimalPrimes = {p₀} := by
    rw [← Ideal.radical_minimalPrimes, hrad]; exact Ideal.minimalPrimes_eq_subsingleton_self
  have hJ_ne_top : J ≠ ⊤ := ne_top_of_le_ne_top hp0_prime.ne_top (hrad ▸ Ideal.le_radical)
  have hJ_ht : J.height = 1 := by
    rw [Ideal.height_eq_inf_minimalPrimes, hmin, iInf_singleton, height_span_X_rat]
  have hp0_ass : p₀ ∈ associatedPrimes R (R ⧸ J) := by
    have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ J)
    rw [Ideal.annihilator_quotient, hmin] at hsub; exact hsub (Set.mem_singleton p₀)
  have hm0_max : m₀.IsMaximal := isMaximal_span_X_zero_X_one_rat
  have hm0_prime : m₀.IsPrime := hm0_max.isPrime
  have hm0_colon : m₀ = (⊥ : Submodule R (R ⧸ J)).colon {Ideal.Quotient.mk J (X 0)} := by
    ext f; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change f ∈ m₀ ↔ Ideal.Quotient.mk J (f * X 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact mem_span_X_zero_X_one_iff_mul_X_zero_mem f
  have hm0_ass : m₀ ∈ associatedPrimes R (R ⧸ J) :=
    ⟨hm0_prime, Ideal.Quotient.mk J (X 0), by rw [← hm0_colon, hm0_prime.radical]⟩
  have hass : associatedPrimes R (R ⧸ J) = {p₀, m₀} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, by rintro (rfl | rfl); exacts [hp0_ass, hm0_ass]⟩
    obtain ⟨hp_prime, x, hcolon⟩ := isAssociatedPrime_iff.mp hp
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcolon_mem : ∀ f : R, f ∈ p ↔ f * g ∈ J := fun f ↦ by
      rw [hcolon, Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk J (f * g) = 0 ↔ f * g ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem
    have hp0_le_p : p₀ ≤ p := hrad ▸ hp_prime.radical_le_iff.mpr fun f hf ↦
      (hcolon_mem f).mpr (Ideal.mul_mem_right _ _ hf)
    by_cases hg0 : g ∈ p₀
    · right
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hg0
      refine (hm0_max.eq_of_le hp_prime.ne_top (Ideal.span_le.mpr ?_)).symm
      rintro z (rfl | rfl)
      · exact (hcolon_mem (X 0)).mpr <| (show X 0 * (X 0 * h) = X 0 ^ 2 * h by ring) ▸
          Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact (hcolon_mem (X 1)).mpr <| (show X 1 * (X 0 * h) = (X 0 * X 1) * h by ring) ▸
          Ideal.mul_mem_right _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · left
      refine le_antisymm (fun f hf ↦ ?_) hp0_le_p
      have hfg : f * g ∈ Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set R) :=
        (hcolon_mem f).mp hf
      rw [span_X_zero_sq_mul_eq_inf_rat] at hfg
      exact (hp0_prime.mem_or_mem hfg.1).resolve_right hg0
  have hm0_not_min : m₀ ∉ J.minimalPrimes := fun hm ↦ by
    have hm_eq : m₀ = p₀ := Set.mem_singleton_iff.mp (hmin ▸ hm)
    have hX1 : X (1 : Fin 2) ∈ p₀ :=
      hm_eq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact X_notMem_span_X_of_ne_rat (by decide) hX1
  exact ⟨hJ_ne_top, hrad, hmin, hJ_ht, hass, ⟨hm0_ass, hm0_not_min⟩,
    fun hunmix ↦ hm0_not_min (hunmix.associatedPrimes_eq ▸ hm0_ass)⟩

/-- Over `ℚ[X₀, X₁]`, `J = (X₀², X₀ X₁)` is proper of height `1`, admits `(X₀, X₁)` as an embedded
associated prime in `associatedPrimes _ _ \ J.minimalPrimes`, and is not unmixed. -/
theorem span_X_zero_sq_mul_embedded_and_not_isUnmixed_rat :
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    let m₀ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1}
    J ≠ ⊤ ∧ J.height = 1 ∧
      m₀ ∈ associatedPrimes (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J) \
        J.minimalPrimes ∧
      ¬ J.IsUnmixed :=
  let ⟨h1, _, _, h4, _, h6, h7⟩ := span_X_zero_sq_mul_witness_rat
  ⟨h1, h4, h6, h7⟩

private noncomputable def quotThreeToPolyTwoEquiv :
    (MvPolynomial (Fin 3) ℚ ⧸
      Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ))) ≃+* MvPolynomial (Fin 2) ℚ :=
  let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval (![0, X 0, X 1])
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := aeval (![X 1, X 2])
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span ({X (0 : Fin 3)} : Set _)
  have hle : ∀ a ∈ I, φ.toRingHom a = 0 := fun a ha ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [φ]
  RingEquiv.ofRingHom (Ideal.Quotient.lift I φ.toRingHom hle)
    ((Ideal.Quotient.mk I).comp ψ.toRingHom)
    (by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ, ψ]
      · intro i; fin_cases i <;> simp [φ, ψ])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        change Ideal.Quotient.mk I (ψ (Ideal.Quotient.lift I φ.toRingHom hle
          (Ideal.Quotient.mk I (C c)))) = Ideal.Quotient.mk I (C c)
        rw [Ideal.Quotient.lift_mk]
        simp [φ, ψ]
      · intro i
        change Ideal.Quotient.mk I (ψ (Ideal.Quotient.lift I φ.toRingHom hle
          (Ideal.Quotient.mk I (X i)))) = Ideal.Quotient.mk I (X i)
        rw [Ideal.Quotient.lift_mk]
        fin_cases i
        · change Ideal.Quotient.mk I (ψ (φ (X 0))) = Ideal.Quotient.mk I (X 0)
          simp only [φ, aeval_X, Matrix.cons_val_zero, map_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
        · change Ideal.Quotient.mk I (ψ (φ (X 1))) = Ideal.Quotient.mk I (X 1)
          simp [φ, ψ]
        · change Ideal.Quotient.mk I (ψ (φ (X 2))) = Ideal.Quotient.mk I (X 2)
          simp [φ, ψ])

private lemma quotThreeToPolyTwoEquiv_mk_X_two :
    quotThreeToPolyTwoEquiv
      (Ideal.Quotient.mk (Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ))) (X 2)) =
      X (1 : Fin 2) := by
  change (aeval (![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ)) (X 2) = X 1; simp

private lemma mod_span_X_two_rat (p : MvPolynomial (Fin 3) ℚ) :
    let α : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval (![X 0, X 1, 0])
    let β : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := aeval (![X 0, X 1])
    p - β (α p) ∈ Ideal.span ({X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro α β
  induction p using MvPolynomial.induction_on with
  | C c => simp [α, β]
  | add p₁ p₂ hp₁ hp₂ => convert add_mem hp₁ hp₂ using 1; simp only [map_add]; ring
  | mul_X p₁ i hp₁ =>
    fin_cases i
    · change p₁ * X 0 - β (α (p₁ * X 0)) ∈ _
      exact (show β (α (p₁ * X 0)) = β (α p₁) * X 0 by simp [α, β]) ▸
        sub_mul p₁ (β (α p₁)) (X 0) ▸ Ideal.mul_mem_right _ _ hp₁
    · change p₁ * X 1 - β (α (p₁ * X 1)) ∈ _
      exact (show β (α (p₁ * X 1)) = β (α p₁) * X 1 by simp [α, β]) ▸
        sub_mul p₁ (β (α p₁)) (X 1) ▸ Ideal.mul_mem_right _ _ hp₁
    · change p₁ * X 2 - β (α (p₁ * X 2)) ∈ _
      rw [show β (α (p₁ * X 2)) = 0 by simp [α], sub_zero]
      exact Ideal.mul_mem_left _ p₁ (Ideal.mem_span_singleton_self (X (2 : Fin 3)))

private lemma ker_quotientLift_eval_X_two_eq_span :
    let I₃ : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    let α : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval (![X 0, X 1, 0])
    ∃ hle : I₃ ≤ RingHom.ker ((Ideal.Quotient.mk J).comp α.toRingHom),
      Function.Surjective (Ideal.Quotient.lift I₃ ((Ideal.Quotient.mk J).comp α.toRingHom) hle) ∧
      RingHom.ker (Ideal.Quotient.lift I₃ ((Ideal.Quotient.mk J).comp α.toRingHom) hle) =
        Ideal.span {Ideal.Quotient.mk I₃ (X 2)} := by
  intro I₃ J α
  let β : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := aeval (![X 0, X 1])
  have hαβ : α.comp β = AlgHom.id ℚ _ := by apply algHom_ext; intro i; fin_cases i <;> simp [α, β]
  have hI3_le_ker : I₃ ≤ RingHom.ker ((Ideal.Quotient.mk J).comp α.toRingHom) := by
    rw [Ideal.span_le]; rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (show α.toRingHom (X 0 ^ 2) = X 0 ^ 2 by simp [α]) ▸
        Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (show α.toRingHom (X 0 * X 1) = X 0 * X 1 by simp [α]) ▸
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨hI3_le_ker, fun y ↦ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I₃ (β f),
      congrArg (Ideal.Quotient.mk J) (by simpa using AlgHom.congr_fun hαβ f)⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (mod_span_X_two_rat f)
    have hfJ : α f ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hz)
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hfJ
    have hβα : β (α f) ∈ I₃ := by
      rw [← hab]
      exact (show β (a * X 0 ^ 2 + b * (X 0 * X 1)) = β a * X 0 ^ 2 + β b * (X 0 * X 1) by
        simp [β]) ▸ Ideal.mem_span_pair.mpr ⟨β a, β b, rfl⟩
    have hmk_eq : Ideal.Quotient.mk I₃ f =
        Ideal.Quotient.mk I₃ (X 2) * Ideal.Quotient.mk I₃ q := by
      rw [← map_mul, Ideal.Quotient.eq]
      exact (show f - X 2 * q = β (α f) by linear_combination hq) ▸ hβα
    exact hmk_eq ▸ Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk I₃ q, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk J (α (X 2)) = 0; simp [α]

/-- **Failure of Macaulay's unmixedness over a non-Cohen–Macaulay Noetherian ring.** Over
`S = ℚ[X₀, X₁, X₂] ⧸ (X₀², X₀ X₁)`, `S` is a nontrivial `2`-dimensional Noetherian ring that is
not Cohen–Macaulay, and the principal proper ideal `K = (X̄₂)` of height `1` satisfies
`K.minimalPrimes = {(X̄₀, X̄₂)}` and `associatedPrimes S (S ⧸ K) = {(X̄₀, X̄₂), (X̄₀, X̄₁, X̄₂)}`,
so `K` fails to be unmixed (`¬ K.IsUnmixed`). -/
theorem not_isCohenMacaulay_and_principal_not_isUnmixed_quotient_three_rat :
    let I₃ : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    let S := MvPolynomial (Fin 3) ℚ ⧸ I₃
    let K : Ideal S := Ideal.span {Ideal.Quotient.mk I₃ (X 2)}
    let P₀₂ : Ideal S := Ideal.span {Ideal.Quotient.mk I₃ (X 0), Ideal.Quotient.mk I₃ (X 2)}
    let M₀₁₂ : Ideal S := Ideal.span
      {Ideal.Quotient.mk I₃ (X 0), Ideal.Quotient.mk I₃ (X 1), Ideal.Quotient.mk I₃ (X 2)}
    Nontrivial S ∧ ringKrullDim S = 2 ∧ ¬ TauCeti.Ring.IsCohenMacaulay S ∧
      K ≠ ⊤ ∧ K.height = 1 ∧ K.minimalPrimes = {P₀₂} ∧
      associatedPrimes S (S ⧸ K) = {P₀₂, M₀₁₂} ∧ ¬ K.IsUnmixed := by
  intro I₃ S K P₀₂ M₀₁₂
  have hI3_rad : I₃.radical = Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) :=
    radical_span_X_sq_mul_rat 0 1
  have hI3_le : I₃ ≤ Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) :=
    hI3_rad ▸ Ideal.le_radical
  have hS_nontriv : Nontrivial S :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (isPrime_span_X_rat 0).ne_top hI3_le)
  have hnilS : nilradical S =
      (Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ))).map
        (Ideal.Quotient.mk I₃) := by
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨n, hn⟩ := mem_nilradical.mp hz
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
      exact Ideal.mem_map_of_mem _ (hI3_rad ▸ Ideal.mem_radical_iff.mpr ⟨n, hn⟩)
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
        mem_nilradical]
      exact ⟨2, by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_insert _ _)⟩
  let π_red : MvPolynomial (Fin 3) ℚ →+* S ⧸ nilradical S :=
    (Ideal.Quotient.mk (nilradical S)).comp (Ideal.Quotient.mk I₃)
  have hπ_red_surj : Function.Surjective π_red :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hπ_red_ker : RingHom.ker π_red =
      Ideal.span ({X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, hnilS,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI3_le]
  let e_red : S ⧸ nilradical S ≃+* MvPolynomial (Fin 2) ℚ :=
    (RingHom.quotientKerEquivOfSurjective hπ_red_surj).symm.trans
      ((Ideal.quotientEquivAlgOfEq ℚ hπ_red_ker).toRingEquiv.trans quotThreeToPolyTwoEquiv)
  have hdim_S : ringKrullDim S = 2 := by
    rw [← TauCeti.ringKrullDim_quotient_nilradical S, ringKrullDim_eq_of_ringEquiv e_red,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]; rfl
  let R₂ := MvPolynomial (Fin 2) ℚ
  let J : Ideal R₂ := Ideal.span {X 0 ^ 2, X 0 * X 1}
  let p₀ : Ideal R₂ := Ideal.span {X 0}
  let m₀ : Ideal R₂ := Ideal.span {X 0, X 1}
  obtain ⟨hJ_ne_top, hJ_rad, hJ_min, _, hJ_ass, _, _⟩ := span_X_zero_sq_mul_witness_rat
  let α : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] R₂ := aeval (![X 0, X 1, 0])
  let β : R₂ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := aeval (![X 0, X 1])
  obtain ⟨hI3_le_ker, hψS_surj, hker_ψS'⟩ := ker_quotientLift_eval_X_two_eq_span
  let ψS : S →+* R₂ ⧸ J :=
    Ideal.Quotient.lift I₃ ((Ideal.Quotient.mk J).comp α.toRingHom) hI3_le_ker
  have hker_ψS : RingHom.ker ψS = K := hker_ψS'
  let eSK : S ⧸ K ≃+* R₂ ⧸ J :=
    (Ideal.quotientEquivAlgOfEq ℤ hker_ψS.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hψS_surj)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have : Subsingleton (S ⧸ K) := Submodule.Quotient.subsingleton_iff.mpr htop
    have : Nontrivial (R₂ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
    exact not_subsingleton _ eSK.symm.toEquiv.subsingleton
  have hK_ht : K.height = 1 := by
    rw [← Ideal.height_map_quotientMk_nilradical K, ← e_red.height_map]
    have hmap_K : (K.map (Ideal.Quotient.mk (nilradical S))).map e_red =
        Ideal.span ({X (1 : Fin 2)} : Set R₂) := by
      change Ideal.map e_red.toRingHom (Ideal.map (Ideal.Quotient.mk (nilradical S)) K) = _
      rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
      have hsymm : (RingHom.quotientKerEquivOfSurjective hπ_red_surj).symm (π_red (X 2)) =
          Ideal.Quotient.mk (RingHom.ker π_red) (X 2) :=
        (RingHom.quotientKerEquivOfSurjective hπ_red_surj).injective (by simp)
      have hval : e_red.toRingHom (π_red (X 2)) = X (1 : Fin 2) := by
        change quotThreeToPolyTwoEquiv (Ideal.quotientEquivAlgOfEq ℚ hπ_red_ker
          ((RingHom.quotientKerEquivOfSurjective hπ_red_surj).symm (π_red (X 2)))) = X 1
        rw [hsymm]; exact quotThreeToPolyTwoEquiv_mk_X_two
      exact congrArg (fun u ↦ Ideal.span ({u} : Set _)) hval
    rw [hmap_K, height_span_X_rat]
  have hJ_le_p0 : J ≤ p₀ := by change J ≤ Ideal.span {X 0}; rw [← hJ_rad]; exact Ideal.le_radical
  have hJ_le_m0 : J ≤ m₀ := Ideal.span_le.mpr fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact sq (X (0 : Fin 2) : R₂) ▸
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hβ_X0 : β (X 0) = X 0 := by
    change (aeval (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 3) ℚ)) (X 0) = X 0; simp
  have hβ_X1 : β (X 1) = X 1 := by
    change (aeval (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 3) ℚ)) (X 1) = X 1; simp
  have hcomap_p0 : (p₀.map (Ideal.Quotient.mk J)).comap ψS = P₀₂ := by
    refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hf0 : α f ∈ p₀ := by
        have hz' : Ideal.Quotient.mk J (α f) ∈ p₀.map (Ideal.Quotient.mk J) := hz
        rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJ_le_p0] at hz'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hf0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (mod_span_X_two_rat f)
      have hf_eq : f = X 0 * β c + X 2 * q := by
        have hβα : β (α f) = X 0 * β c := by rw [hc, map_mul, hβ_X0]
        linear_combination hq + hβα
      rw [hf_eq, map_add, map_mul, map_mul]
      exact add_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rintro z (rfl | rfl)
      · change Ideal.Quotient.mk J (α (X 0)) ∈ p₀.map (Ideal.Quotient.mk J)
        simp only [α, aeval_X, Matrix.cons_val_zero]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      · change Ideal.Quotient.mk J (α (X 2)) ∈ p₀.map (Ideal.Quotient.mk J)
        simp [α]
  have hcomap_m0 : (m₀.map (Ideal.Quotient.mk J)).comap ψS = M₀₁₂ := by
    refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfm : α f ∈ m₀ := by
        have hz' : Ideal.Quotient.mk J (α f) ∈ m₀.map (Ideal.Quotient.mk J) := hz
        rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJ_le_m0] at hz'
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hfm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (mod_span_X_two_rat f)
      have hf_eq : f = β a * X 0 + β b * X 1 + X 2 * q := by
        have hβα : β (α f) = β a * X 0 + β b * X 1 := by
          rw [← hab, map_add, map_mul, map_mul, hβ_X0, hβ_X1]
        linear_combination hq + hβα
      rw [hf_eq, map_add, map_add, map_mul, map_mul, map_mul]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rintro z (rfl | rfl | rfl)
      · change Ideal.Quotient.mk J (α (X 0)) ∈ m₀.map (Ideal.Quotient.mk J)
        simp only [α, aeval_X, Matrix.cons_val_zero]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      · change Ideal.Quotient.mk J (α (X 1)) ∈ m₀.map (Ideal.Quotient.mk J)
        simp only [α, aeval_X, Matrix.cons_val_one]
        exact Ideal.mem_map_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · change Ideal.Quotient.mk J (α (X 2)) ∈ m₀.map (Ideal.Quotient.mk J)
        simp [α]
  have hK_comap : K = (⊥ : Ideal (R₂ ⧸ J)).comap ψS := by
    rw [← RingHom.ker_eq_comap_bot, hker_ψS]
  have hJ_min_quot : (⊥ : Ideal (R₂ ⧸ J)).minimalPrimes = {p₀.map (Ideal.Quotient.mk J)} := by
    rw [← Ideal.map_bot (f := Ideal.Quotient.mk J),
      Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
      bot_sup_eq, Ideal.mk_ker, hJ_min, Set.image_singleton]
  have hK_min : K.minimalPrimes = {P₀₂} := by
    rw [hK_comap, Ideal.comap_minimalPrimes_eq_of_surjective hψS_surj,
      hJ_min_quot, Set.image_singleton, hcomap_p0]
  have hJ_ass_quot : associatedPrimes (R₂ ⧸ J) ((R₂ ⧸ J) ⧸ (⊥ : Ideal (R₂ ⧸ J))) =
      {p₀.map (Ideal.Quotient.mk J), m₀.map (Ideal.Quotient.mk J)} := by
    apply Set.image_injective.mpr
      (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
    have hpull := associatedPrimes_quotient_comap_of_surjective
      (Ideal.Quotient.mk_surjective (I := J)) ⊥
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hpull
    rw [← hpull, hJ_ass, Set.image_pair,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hJ_le_p0, sup_eq_left.mpr hJ_le_m0]
  have hK_ass : associatedPrimes S (S ⧸ K) = {P₀₂, M₀₁₂} := by
    rw [hK_comap, associatedPrimes_quotient_comap_of_surjective hψS_surj ⊥, hJ_ass_quot,
      Set.image_pair, hcomap_p0, hcomap_m0]
  have hX1_M₀₁₂ : Ideal.Quotient.mk I₃ (X 1) ∈ M₀₁₂ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hX1_not_P₀₂ : Ideal.Quotient.mk I₃ (X 1) ∉ P₀₂ := by
    rw [← hcomap_p0]
    change Ideal.Quotient.mk J (α (X 1)) ∉ p₀.map (Ideal.Quotient.mk J)
    simp only [α, aeval_X, Matrix.cons_val_one,
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJ_le_p0]
    exact X_notMem_span_X_of_ne_rat (by decide)
  have hK_not_unmix : ¬ K.IsUnmixed := fun hunmix ↦ by
    have heq := hunmix.associatedPrimes_eq
    rw [hK_ass, hK_min] at heq
    have hmem : M₀₁₂ ∈ ({P₀₂} : Set (Ideal S)) :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact hX1_not_P₀₂ ((Set.mem_singleton_iff.mp hmem) ▸ hX1_M₀₁₂)
  have hS_not_cm : ¬ TauCeti.Ring.IsCohenMacaulay S := fun hcm ↦ by
    have hK_ofList : K = Ideal.ofList [Ideal.Quotient.mk I₃ (X 2)] :=
      (Ideal.ofList_singleton _).symm
    have hle_K : (([Ideal.Quotient.mk I₃ (X 2)] : List S).length : ℕ∞) ≤
        (Ideal.ofList [Ideal.Quotient.mk I₃ (X 2)]).height := by
      rw [← hK_ofList, hK_ht, List.length_singleton, Nat.cast_one]
    have hunmix := @TauCeti.Ring.IsCohenMacaulay.isUnmixed_ofList_of_le_height S _ hcm
      [Ideal.Quotient.mk I₃ (X 2)] (hK_ofList ▸ hK_ne_top) hle_K
    exact hK_not_unmix (hK_ofList.symm ▸ hunmix)
  exact ⟨hS_nontriv, hdim_S, hS_not_cm, hK_ne_top, hK_ht, hK_min, hK_ass, hK_not_unmix⟩

end PolynomialWitnesses

end MvPolynomial

end
