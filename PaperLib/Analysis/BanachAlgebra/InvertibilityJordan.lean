/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.SocleTrace

import PaperLib.Analysis.BanachAlgebra.SpectralRankDensity
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Invertibility-Preserving Linear Maps and the Brešar–Fošner–Šemrl Jordan Isomorphism Theorem

This module proves the Brešar–Fošner–Šemrl theorem (2003, *Proc. Amer. Math. Soc.* 131,
3833–3837): every unital bijective `ℂ`-linear map `J : A ≃ₗ[ℂ] B` between Jacobson-semisimple
complex unital Banach algebras preserving invertibility in both directions
(`∀ x, IsUnit x ↔ IsUnit (J x)`) is a Jordan isomorphism whenever `TauCeti.socle A A` is an
essential left ideal of `A`.

## Main declarations

* `BanachAlgebra.spectrum_eq_of_isUnit_iff`, `BanachAlgebra.spectralRank_map_eq_of_isUnit_iff`,
  `BanachAlgebra.mem_socle_map_iff_of_isUnit_iff`: spectrum, spectral-rank, and socle preservation.
* `BanachAlgebra.sq_eq_socleTrace_smul_of_spectralRank_eq_one`,
  `BanachAlgebra.map_sq_of_spectralRank_eq_one`, `BanachAlgebra.isMinimalIdempotent_map`: rank-one
  squares and minimal idempotents.
* `BanachAlgebra.map_mul_eq_zero_of_orthogonal_isMinimalIdempotent`: orthogonality preservation.
* `BanachAlgebra.map_mul_add_mul_of_mem_socle`, `BanachAlgebra.map_sq_of_mem_socle`: Jordan
  homomorphism on `TauCeti.socle A A`.
* `BanachAlgebra.map_mul_add_mul_of_mem_socle_left`,
  `BanachAlgebra.isEssential_socle_target_of_isUnit_iff`: Schur-complement Peirce orthogonality and
  socle essentiality transfer.
* `BanachAlgebra.map_sq_of_isUnit_iff_of_isEssential_socle`,
  `BanachAlgebra.map_mul_add_mul_of_isUnit_iff_of_isEssential_socle`: Brešar–Fošner–Šemrl Jordan
  isomorphism theorem.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BanachAlgebra

/-! ## Section 1: Spectrum and spectral-rank preservation -/

section SpectrumAndRank

/-- A unital linear map preserving invertibility in both directions preserves spectra. -/
theorem spectrum_eq_of_isUnit_iff {𝕜 A B : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] {J : A →ₗ[𝕜] B} (h1 : J 1 = 1)
    (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (x : A) :
    spectrum 𝕜 (J x) = spectrum 𝕜 x := by
  ext c; simp only [spectrum.mem_iff]
  have hmap : J (algebraMap 𝕜 A c - x) = algebraMap 𝕜 B c - J x := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1]
  rw [← hmap]; exact not_congr (hunit _).symm

private lemma idem_mul_one_sub {R : Type*} [Ring R] {p : R} (hp : p * p = p) :
    p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]

private lemma one_sub_mul_idem {R : Type*} [Ring R] {p : R} (hp : p * p = p) :
    (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]

private def unitOneSubOfSqZero {R : Type*} [Ring R] {a : R} (ha : a * a = 0) : Rˣ :=
  ⟨1 - a, 1 + a,
    by rw [sub_mul, one_mul, mul_add, mul_one, ha, add_zero, add_sub_cancel_right],
    by rw [add_mul, one_mul, mul_sub, mul_one, ha, sub_zero, sub_add_cancel]⟩

private lemma smul_mem_socle {R : Type*} [Ring R] [Algebra ℂ R] {a : R}
    (ha : a ∈ TauCeti.socle R R) (c : ℂ) : c • a ∈ TauCeti.socle R R := by
  rw [Algebra.smul_def]; exact (TauCeti.socle R R).smul_mem (algebraMap ℂ R c) ha

private lemma symm_map_one {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) : J.symm 1 = 1 :=
  J.injective (by rw [J.apply_symm_apply, h1])

private lemma symm_isUnit_iff {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {J : A ≃ₗ[ℂ] B} (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (y : B) :
    IsUnit y ↔ IsUnit (J.symm y) := by
  simpa only [J.apply_symm_apply] using (hunit (J.symm y)).symm

private lemma spectrum_map_equiv {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (x : A) :
    spectrum ℂ (J x) = spectrum ℂ x :=
  spectrum_eq_of_isUnit_iff (J := J.toLinearMap) h1 hunit x

private lemma mem_spectrum_of_sub_mul_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {x v : A} (hv : v ≠ 0) {c : ℂ} (h : (algebraMap ℂ A c - x) * v = 0) :
    c ∈ spectrum ℂ x := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩; apply hv
  calc v = (u⁻¹ : Aˣ) * ((u : A) * v) := by simp only [← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hu, h, mul_zero]

private lemma map_jordan_of_map_sq_triple {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (J : A ≃ₗ[ℂ] B) {a b : A} (ha : J (a ^ 2) = J a ^ 2)
    (hb : J (b ^ 2) = J b ^ 2) (hab : J ((a + b) ^ 2) = J (a + b) ^ 2) :
    J (a * b + b * a) = J a * J b + J b * J a := by
  have hL : J ((a + b) ^ 2) = J a ^ 2 + J (a * b + b * a) + J b ^ 2 := by
    rw [show (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 by
      simp only [sq, add_mul, mul_add]; abel, map_add, map_add, ha, hb]
  have hR : J (a + b) ^ 2 = J a ^ 2 + (J a * J b + J b * J a) + J b ^ 2 := by
    rw [map_add]; simp only [sq, add_mul, mul_add]; abel
  exact add_left_cancel (add_right_cancel (hL.symm.trans (hab.trans hR)))

private lemma jordan_span_induction {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (J : A ≃ₗ[ℂ] B) {S : Set A} {a : A} (ha : a ∈ Submodule.span ℂ S) (x : A)
    (hgen : ∀ p ∈ S, J (p * x + x * p) = J p * J x + J x * J p) :
    J (a * x + x * a) = J a * J x + J x * J a := by
  refine Submodule.span_induction (p := fun b _ ↦ J (b * x + x * b) = J b * J x + J x * J b)
    hgen (by simp) (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) ha
  · rw [show (u + v) * x + x * (u + v) = (u * x + x * u) + (v * x + x * v) by
          simp only [mul_add, add_mul]; abel, map_add, hu, hv, map_add]
    simp only [mul_add, add_mul]; abel
  · rw [show (c • u) * x + x * (c • u) = c • (u * x + x * u) by
          simp only [mul_smul_comm, smul_mul_assoc, smul_add], map_smul, hu, map_smul]
    simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma iSup_not_isUnit_add_le {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (J : A ≃ₗ[ℂ] B) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (a : A) :
    (⨆ y : Aˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : A) + t • a)}.encard) ≤
      (⨆ y : Bˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : B) + t • J a)}.encard) := by
  refine iSup_le fun y ↦ ?_
  obtain ⟨v, hv⟩ := (hunit y).mp y.isUnit
  have hset : {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : A) + t • a)} =
      {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((v : B) + t • J a)} := by
    ext t
    have hmap : J ((y : A) + t • a) = (v : B) + t • J a := by rw [map_add, map_smul, hv]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, ← hmap]; exact not_congr (hunit _)
  rw [hset]
  exact le_iSup (fun z : Bˣ ↦ {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((z : B) + t • J a)}.encard) v

private lemma iSup_not_isUnit_add_eq {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (J : A ≃ₗ[ℂ] B) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (a : A) :
    (⨆ y : Bˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : B) + t • J a)}.encard) =
      (⨆ y : Aˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : A) + t • a)}.encard) :=
  le_antisymm
    (by simpa only [J.symm_apply_apply] using
      iSup_not_isUnit_add_le J.symm (symm_isUnit_iff hunit) (J a))
    (iSup_not_isUnit_add_le J hunit a)

section BanachPair

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- A bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple complex
unital Banach algebras preserves `spectralRank`. -/
theorem spectralRank_map_eq_of_isUnit_iff (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (a : A) :
    spectralRank (J a) = spectralRank a := by
  have hK : ∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ ((Set.univ : Set ℂ) \ {0}).encard := fun m ↦ by
    rw [(Set.infinite_univ.sdiff (Set.finite_singleton 0)).encard_eq]; exact le_top
  have hfin_iff : ∀ m : ℕ, spectralRank (J a) = (m : ℕ∞) ↔ spectralRank a = (m : ℕ∞) := fun m ↦ by
    rw [spectralRank_eq_iff_iSup_isUnit_add hJB (J a) m (hK m),
      spectralRank_eq_iff_iSup_isUnit_add hJA a m (hK m), iSup_not_isUnit_add_eq J hunit a]
  cases ha : spectralRank a with
  | coe m => exact (hfin_iff m).mpr ha
  | top =>
    cases hJa : spectralRank (J a) with
    | top => rfl
    | coe m => exact absurd (ha ▸ (hfin_iff m).mp hJa) (ENat.top_ne_natCast m)

/-- A bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple complex
unital Banach algebras maps `TauCeti.socle A A` onto `TauCeti.socle B B`. -/
theorem mem_socle_map_iff_of_isUnit_iff (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {a : A} :
    J a ∈ TauCeti.socle B B ↔ a ∈ TauCeti.socle A A := by
  rw [mem_socle_iff_spectralRank_ne_top hJB, mem_socle_iff_spectralRank_ne_top hJA,
    spectralRank_map_eq_of_isUnit_iff hJA hJB hunit a]

end BanachPair

end SpectrumAndRank

/-! ## Section 2: Rank-one elements and minimal idempotents -/

section RankOne

private lemma corner_mul_eq_socleTrace_smul {A : Type*} [Ring A] [Algebra ℂ A]
    (hJA : Ring.jacobson A = ⊥) {p : A} (hp : IsMinimalIdempotent p) (x : A) :
    p * x * p = socleTrace (p * x * p) • p := by
  obtain ⟨c, hc⟩ := hp.2.2 x
  have htr : socleTrace (p * x * p) = c :=
    socleTrace_of_mul_right_isMinimalIdempotent hJA hp (by rw [mul_assoc, hp.1])
      (by calc p * (p * x * p) * p = (p * p) * x * (p * p) := by simp only [mul_assoc]
            _ = c • p := by rw [hp.1, hc])
  rw [htr, hc]

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma mem_socle_of_isMinimalIdempotent (hJA : Ring.jacobson A = ⊥) {p : A}
    (hp : IsMinimalIdempotent p) : p ∈ TauCeti.socle A A :=
  (mem_socle_iff_spectralRank_ne_top hJA).mpr
    (by rw [spectralRank_eq_one_of_isMinimalIdempotent hp]; exact ENat.natCast_ne_top 1)

/-- Every rank-one element in a Jacobson-semisimple complex unital Banach algebra satisfies
`a ^ 2 = socleTrace a • a`. -/
theorem sq_eq_socleTrace_smul_of_spectralRank_eq_one (hJA : Ring.jacobson A = ⊥) {a : A}
    (ha : spectralRank a = 1) : a ^ 2 = socleTrace a • a := by
  obtain ⟨c, hc⟩ := exists_sq_eq_smul_of_spectralRank_eq_one hJA ha
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, spectralRank_zero] at ha; exact zero_ne_one ha
  have htr : socleTrace a = c := by
    by_cases hc0 : c = 0
    · subst hc0; rw [zero_smul] at hc
      have hsp : spectrum ℂ a \ {0} = ∅ := by
        ext μ
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and, not_not]
        intro hμ; by_contra hμ0; rw [spectrum.mem_iff] at hμ; apply hμ
        refine ⟨⟨algebraMap ℂ A μ - a, μ⁻¹ • 1 + (μ ^ 2)⁻¹ • a, ?_, ?_⟩, rfl⟩
        · rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq, hc, smul_zero, add_zero]
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
            show (μ ^ 2)⁻¹ * μ = μ⁻¹ by field_simp [hμ0], add_sub_cancel_right]
        · rw [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_sub]
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq, hc, smul_zero, sub_zero]
          rw [smul_smul, smul_smul, mul_inv_cancel₀ hμ0, one_smul,
            show μ * (μ ^ 2)⁻¹ = μ⁻¹ by field_simp [hμ0], sub_add_cancel]
      exact socleTrace_eq_zero_of_spectralRank_eq_one hJA ha hsp
    · have hcmem : c ∈ spectrum ℂ a \ {0} :=
        ⟨mem_spectrum_of_mul_sub_eq_zero ha0 (by
          rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← sq, hc, sub_self]),
          hc0⟩
      have hsub : (spectrum ℂ a \ {0}).Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp
          (by simpa [ha] using encard_spectrum_self_sdiff_zero_le_spectralRank a)
      exact socleTrace_eq_of_spectralRank_eq_one hJA ha
        (Set.Subset.antisymm (fun x hx ↦ hsub hx hcmem) (Set.singleton_subset_iff.mpr hcmem))
  rw [htr, hc]

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras preserves squares of rank-one elements. -/
theorem map_sq_of_spectralRank_eq_one (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {a : A}
    (ha : spectralRank a = 1) : J (a ^ 2) = J a ^ 2 := by
  have hJa : spectralRank (J a) = 1 := by
    rw [spectralRank_map_eq_of_isUnit_iff hJA hJB hunit a, ha]
  have hsp : spectrum ℂ (J a) \ {0} = spectrum ℂ a \ {0} := by rw [spectrum_map_equiv h1 hunit a]
  have htr : socleTrace (J a) = socleTrace a := by
    rcases (spectrum ℂ a \ {0}).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
    · rw [socleTrace_eq_zero_of_spectralRank_eq_one hJA ha hemp,
        socleTrace_eq_zero_of_spectralRank_eq_one hJB hJa (hsp.trans hemp)]
    · have hsub : (spectrum ℂ a \ {0}).Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp
          (by simpa [ha] using encard_spectrum_self_sdiff_zero_le_spectralRank a)
      have hsing : spectrum ℂ a \ {0} = {c} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx hc) (Set.singleton_subset_iff.mpr hc)
      rw [socleTrace_eq_of_spectralRank_eq_one hJA ha hsing,
        socleTrace_eq_of_spectralRank_eq_one hJB hJa (hsp.trans hsing)]
  calc J (a ^ 2) = J (socleTrace a • a) := by
        rw [sq_eq_socleTrace_smul_of_spectralRank_eq_one hJA ha]
    _ = socleTrace (J a) • J a := by rw [map_smul, htr]
    _ = J a ^ 2 := (sq_eq_socleTrace_smul_of_spectralRank_eq_one hJB hJa).symm

private lemma map_sq_of_spectralRank_le_one (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {a : A}
    (ha : spectralRank a ≤ 1) : J (a ^ 2) = J a ^ 2 := by
  by_cases ha0 : spectralRank a = 0
  · simp [(spectralRank_eq_zero_iff hJA).mp ha0]
  · exact map_sq_of_spectralRank_eq_one hJA hJB h1 hunit
      (le_antisymm ha (Order.one_le_iff_ne_zero.mpr ha0))

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras maps minimal idempotents to minimal idempotents. -/
theorem isMinimalIdempotent_map (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {p : A}
    (hp : IsMinimalIdempotent p) : IsMinimalIdempotent (J p) := by
  have hrp : spectralRank p = 1 := spectralRank_eq_one_of_isMinimalIdempotent hp
  have hrJp : spectralRank (J p) = 1 := by
    rw [spectralRank_map_eq_of_isUnit_iff hJA hJB hunit p, hrp]
  have hidem : J p * J p = J p := by
    rw [← sq, ← map_sq_of_spectralRank_eq_one hJA hJB h1 hunit hrp, sq, hp.1]
  obtain ⟨hne, hcomp⟩ := (spectralRank_eq_one_iff_forall_mul_mul_eq_smul hJB).mp hrJp
  exact ⟨hidem, hne, hcomp⟩

end RankOne

/-! ## Section 3: Orthogonality of minimal idempotents -/

section OrthogonalMinimalIdempotents

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma pow_sum_orth_idempotents {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (f : Fin n → ℂ) (e : Fin n → R) (hidem : ∀ i, e i * e i = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ∀ k : ℕ, (∑ i, f i • e i) ^ (k + 1) = ∑ i, (f i ^ (k + 1)) • e i
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_sum_orth_idempotents f e hidem horth k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hidem i, ← pow_succ]
    · intro j _ hji; rw [smul_mul_smul_comm, horth i j hji.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma cubic_eval_sum_orth_idempotents {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (f : Fin n → ℂ) (e : Fin n → R) (hidem : ∀ i, e i * e i = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) {t : ℂ} (hval : ∀ i, f i = 1 ∨ f i = t) :
    let c := ∑ i, f i • e i
    c ^ 3 - (1 + t) • c ^ 2 + t • c = 0 := by
  intro c
  rw [pow_sum_orth_idempotents f e hidem horth 2, pow_sum_orth_idempotents f e hidem horth 1,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul, ← add_smul,
    show f i ^ 3 - (1 + t) * f i ^ 2 + t * f i = 0 by rcases hval i with h | h <;> rw [h] <;> ring,
    zero_smul]

private lemma cubic_expand_two_idempotents {R : Type*} [Ring R] [Algebra ℂ R] {q₁ q₂ : R}
    (hq₁ : q₁ * q₁ = q₁) (hq₂ : q₂ * q₂ = q₂) (t : ℂ) :
    (q₁ + t • q₂) ^ 3 - (1 + t) • (q₁ + t • q₂) ^ 2 + t • (q₁ + t • q₂) =
      t • (q₁ * q₂ * q₁) + t ^ 2 • (q₂ * q₁ * q₂) := by
  have hsq : (q₁ + t • q₂) ^ 2 = q₁ + t • (q₁ * q₂) + t • (q₂ * q₁) + t ^ 2 • q₂ := by
    simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hq₁, hq₂]; module
  have hcube : (q₁ + t • q₂) ^ 3 =
      q₁ + t • (q₁ * q₂) + t • (q₁ * q₂ * q₁) + t • (q₂ * q₁) +
        t ^ 2 • (q₁ * q₂) + t ^ 2 • (q₂ * q₁ * q₂) + t ^ 2 • (q₂ * q₁) + t ^ 3 • q₂ := by
    rw [pow_succ, hsq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hq₁, hq₂]
    rw [← mul_assoc q₁ q₂ q₁, ← mul_assoc q₂ q₁ q₂]; module
  rw [hcube, hsq]; module

private lemma map_mul_mul_eq_zero_of_orthogonal_isMinimalIdempotent
    (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {p₁ p₂ : A} (hp₁ : IsMinimalIdempotent p₁) (hp₂ : IsMinimalIdempotent p₂)
    (h12 : p₁ * p₂ = 0) (h21 : p₂ * p₁ = 0) :
    J p₁ * J p₂ * J p₁ = 0 ∧ J p₂ * J p₁ * J p₂ = 0 := by
  have hq₁ := isMinimalIdempotent_map hJA hJB h1 hunit hp₁
  have hq₂ := isMinimalIdempotent_map hJA hJB h1 hunit hp₂
  have hcubic : ∀ t : ℂ, t ≠ 0 → t ≠ 1 →
      t • (J p₁ * J p₂ * J p₁) + t ^ 2 • (J p₂ * J p₁ * J p₂) = 0 := fun t ht0 ht1 ↦ by
    set a := p₁ + t • p₂; set c := J p₁ + t • J p₂
    have hJa : J a = c := by simp only [a, c, map_add, map_smul]
    have hle : spectralRank a ≤ 2 :=
      (spectralRank_add_le hJA p₁ (t • p₂)).trans (by
        rw [spectralRank_smul_of_ne_zero ht0, spectralRank_eq_one_of_isMinimalIdempotent hp₁,
          spectralRank_eq_one_of_isMinimalIdempotent hp₂]; rfl)
    have hsub : ({1, t} : Set ℂ) ⊆ spectrum ℂ a \ {0} := by
      rintro z (rfl | rfl)
      · exact ⟨mem_spectrum_of_mul_sub_eq_zero hp₁.2.1 (by
          rw [map_one, mul_sub, mul_one, mul_add, hp₁.1, mul_smul_comm, h12, smul_zero, add_zero,
            sub_self]), one_ne_zero⟩
      · exact ⟨mem_spectrum_of_mul_sub_eq_zero hp₂.2.1 (by
          rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, mul_add, h21,
            zero_add, mul_smul_comm, hp₂.1, sub_self]), ht0⟩
    have hpair_card : ({1, t} : Set ℂ).encard = 2 := Set.encard_pair ht1.symm
    have hcard_ge : (2 : ℕ∞) ≤ (spectrum ℂ a \ {0}).encard :=
      hpair_card ▸ Set.encard_le_encard hsub
    have hrank_a : spectralRank a = 2 :=
      le_antisymm hle (hcard_ge.trans (encard_spectrum_self_sdiff_zero_le_spectralRank a))
    have hcard_a : (spectrum ℂ a \ {0}).encard = 2 :=
      le_antisymm ((encard_spectrum_self_sdiff_zero_le_spectralRank a).trans hle) hcard_ge
    have hsp_eq : spectrum ℂ a \ {0} = {1, t} := by
      refine Set.Subset.antisymm (fun z hz ↦ ?_) hsub; by_contra hnot
      have h3 : (3 : ℕ∞) ≤ (spectrum ℂ a \ {0}).encard :=
        (by rw [Set.encard_insert_of_notMem hnot, hpair_card]; rfl :
          (3 : ℕ∞) = (insert z ({1, t} : Set ℂ)).encard).trans_le
          (Set.encard_le_encard (Set.insert_subset hz hsub))
      rw [hcard_a] at h3; exact absurd (ENat.natCast_le_natCast.mp h3) (by decide)
    have hrank_c : spectralRank c = 2 := by
      rw [← hJa, spectralRank_map_eq_of_isUnit_iff hJA hJB hunit a, hrank_a]
    have hsp_c : spectrum ℂ c \ {0} = {1, t} := by rw [← hJa, spectrum_map_equiv h1 hunit a, hsp_eq]
    have hmax_c : (1 : B) ∈ maximalRankSet c := by
      rw [mem_maximalRankSet_iff, one_mul, hsp_c, hpair_card, hrank_c]
    obtain ⟨n, f, e, _, _, he_min, he_orth, hc_eq, hf_range, _⟩ :=
      maximalRank_decomp hJB (by rw [hrank_c]; exact ENat.natCast_ne_top 2) hmax_c
    have h0 := cubic_eval_sum_orth_idempotents f e (fun i ↦ (he_min i).1) he_orth fun i ↦ by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (show f i ∈ ({1, t} : Set ℂ) by rw [← hsp_c, hf_range]; exact Set.mem_range_self i)
    dsimp only at h0; rw [← hc_eq] at h0; rwa [← cubic_expand_two_idempotents hq₁.1 hq₂.1 t]
  have hm1 := hcubic (-1) (by norm_num) (by norm_num)
  have h2 := hcubic 2 (by norm_num) (by norm_num)
  norm_num at hm1 h2
  have heq : J p₂ * J p₁ * J p₂ = J p₁ * J p₂ * J p₁ :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hm1)
  rw [heq, ← add_smul] at h2
  have h10 : J p₁ * J p₂ * J p₁ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨h10, heq.trans h10⟩

private lemma exists_socle_mul_eq_left_of_ne_zero (hJB : Ring.jacobson B = ⊥) {q₁ q₂ : B}
    (hq₁ : IsMinimalIdempotent q₁) (hq₂ : IsMinimalIdempotent q₂) (h12 : q₁ * q₂ ≠ 0) :
    ∃ y₀ : B, q₁ * y₀ = q₁ ∧ y₀ * q₁ = y₀ ∧ q₂ * y₀ = y₀ ∧ y₀ * q₂ = q₂ ∧ y₀ * y₀ = y₀ := by
  have h12_soc : q₁ * q₂ ∈ TauCeti.socle B B :=
    mul_right_mem_socle (mem_socle_of_isMinimalIdempotent hJB hq₁) q₂
  have hex : ∃ y ∈ TauCeti.socle B B, socleTrace (q₁ * q₂ * y) ≠ 0 := by
    by_contra hall; push Not at hall
    exact h12 (eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero hJB h12_soc hall)
  obtain ⟨y, _, hα⟩ := hex
  set α := socleTrace (q₁ * q₂ * y); set y₀ := α⁻¹ • (q₂ * y * q₁)
  have hq₁y₀ : q₁ * y₀ = q₁ := by
    have htr_eq : socleTrace (q₁ * (q₂ * y) * q₁) = α := by
      simpa only [α, mul_assoc, ← mul_assoc q₁ q₁, hq₁.1] using
        socleTrace_mul_comm hJB (mul_right_mem_socle h12_soc y) q₁
    calc q₁ * y₀ = α⁻¹ • (q₁ * (q₂ * y) * q₁) := by simp only [y₀, mul_smul_comm, mul_assoc]
      _ = q₁ := by rw [corner_mul_eq_socleTrace_smul hJB hq₁, htr_eq, smul_smul,
            inv_mul_cancel₀ hα, one_smul]
  have hy₀q₁ : y₀ * q₁ = y₀ := by simp only [y₀, smul_mul_assoc, mul_assoc, hq₁.1]
  have hy₀q₂ : y₀ * q₂ = q₂ := by
    have htr_eq : socleTrace (q₂ * (y * q₁) * q₂) = α := by
      calc socleTrace (q₂ * (y * q₁) * q₂) = socleTrace (q₂ * (q₂ * (y * q₁))) :=
            socleTrace_mul_comm hJB
              (mul_right_mem_socle (mem_socle_of_isMinimalIdempotent hJB hq₂) _) q₂
        _ = socleTrace ((y * q₁) * q₂) := by
            rw [← mul_assoc, hq₂.1, socleTrace_mul_comm hJB
              (mem_socle_of_isMinimalIdempotent hJB hq₂)]
        _ = α := by simpa only [α, mul_assoc] using (socleTrace_mul_comm hJB h12_soc y).symm
    calc y₀ * q₂ = α⁻¹ • (q₂ * (y * q₁) * q₂) := by simp only [y₀, smul_mul_assoc, mul_assoc]
      _ = q₂ := by rw [corner_mul_eq_socleTrace_smul hJB hq₂, htr_eq, smul_smul,
            inv_mul_cancel₀ hα, one_smul]
  exact ⟨y₀, hq₁y₀, hy₀q₁, by simp only [y₀, mul_smul_comm, ← mul_assoc, hq₂.1], hy₀q₂,
    by rw [show y₀ * y₀ = y₀ * (q₁ * y₀) by rw [← mul_assoc, hy₀q₁], hq₁y₀, hy₀q₁]⟩

private lemma map_mul_left_eq_zero_of_orthogonal_isMinimalIdempotent
    (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {p₁ p₂ : A} (hp₁ : IsMinimalIdempotent p₁) (hp₂ : IsMinimalIdempotent p₂)
    (h12 : p₁ * p₂ = 0) (h21 : p₂ * p₁ = 0) : J p₁ * J p₂ = 0 := by
  by_contra hq12
  set q₁ := J p₁; set q₂ := J p₂
  have hq₁ := isMinimalIdempotent_map hJA hJB h1 hunit hp₁
  have hq₂ := isMinimalIdempotent_map hJA hJB h1 hunit hp₂
  obtain ⟨h121, _⟩ := map_mul_mul_eq_zero_of_orthogonal_isMinimalIdempotent hJA hJB h1 hunit
    hp₁ hp₂ h12 h21
  obtain ⟨y₀, hq₁y₀, hy₀q₁, hq₂y₀, hy₀q₂, hy₀sq⟩ :=
    exists_socle_mul_eq_left_of_ne_zero hJB hq₁ hq₂ hq12
  set p := p₁ + p₂; set q := q₁ + q₂; set w := y₀ - q₁
  have hp_idem : p * p = p := by
    simp only [p, add_mul, mul_add, hp₁.1, hp₂.1, h12, h21, add_zero, zero_add]
  have hq₁w : q₁ * w = 0 := by rw [mul_sub, hq₁y₀, hq₁.1, sub_self]
  have hwq₁ : w * q₁ = w := by rw [sub_mul, hy₀q₁, hq₁.1]
  have hww : w * w = 0 := by rw [sub_mul, mul_sub, mul_sub, hy₀sq, hy₀q₁, hq₁y₀, hq₁.1]; abel
  have hq₂w : q₂ * w = q₁ + w - q₂ * q₁ := by rw [mul_sub, hq₂y₀]; simp only [w]; abel
  have hwq₂q₁ : w * (q₂ * q₁) = q₂ * q₁ := by
    rw [sub_mul, ← mul_assoc, hy₀q₂, ← mul_assoc q₁ q₂ q₁, h121, sub_zero]
  have hspec_q : ∀ s : ℂ, s ≠ 0 → 1 + s ∈ spectrum ℂ (q + s ^ 2 • w) := fun s hs0 ↦ by
    set v := s • q₁ + q₂ * q₁ + s ^ 2 • w
    have hv0 : v ≠ 0 := fun hv ↦ by
      have hqv : q₁ * v = s • q₁ := by
        rw [show v = s • q₁ + q₂ * q₁ + s ^ 2 • w from rfl, mul_add, mul_add, mul_smul_comm,
          hq₁.1, ← mul_assoc, h121, mul_smul_comm, hq₁w, smul_zero, add_zero, add_zero]
      rw [hv, mul_zero] at hqv
      exact hp₁.2.1 (J.map_eq_zero_iff.mp ((smul_eq_zero.mp hqv.symm).resolve_left hs0))
    refine mem_spectrum_of_sub_mul_eq_zero hv0 ?_
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hqq₁ : q * q₁ = q₁ + q₂ * q₁ := by rw [add_mul, hq₁.1]
    have hqq₂q₁ : q * (q₂ * q₁) = q₂ * q₁ := by
      rw [add_mul, ← mul_assoc q₁ q₂ q₁, h121, zero_add, ← mul_assoc, hq₂.1]
    have hqw : q * w = q₁ - q₂ * q₁ + w := by rw [add_mul, hq₁w, zero_add, hq₂w]; abel
    have hmul : (q + s ^ 2 • w) * v = (1 + s) • v := by
      simp only [v, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hqq₁, hqq₂q₁, hqw, hwq₁,
        hwq₂q₁, hww, smul_zero, add_zero]; module
    rw [hmul, sub_self]
  set x := J.symm w; set M : ℝ := (‖(1 : A) - p‖ + ‖p‖) * ‖x‖ + 1
  have hM : 0 < M := by positivity
  set s : ℝ := (2 * M)⁻¹; have hs : 0 < s := by positivity
  set lam : ℂ := 1 + (s : ℂ)
  have hlam_real : lam = ((1 + s : ℝ) : ℂ) := by push_cast [lam]; rfl
  have hlam0 : lam ≠ 0 := by rw [hlam_real]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  set r : A := lam⁻¹ • (1 - p) + (s : ℂ)⁻¹ • p
  have hlam1 : lam - 1 = (s : ℂ) := by simp only [lam]; ring
  have hrl : (algebraMap ℂ A lam - p) * r = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_smul_comm,
      show (lam • (1 : A) - p) * (1 - p) = lam • (1 - p) by
        rw [sub_mul, smul_mul_assoc, one_mul, idem_mul_one_sub hp_idem, sub_zero],
      show (lam • (1 : A) - p) * p = (s : ℂ) • p by
        rw [sub_mul, smul_mul_assoc, one_mul, hp_idem, ← hlam1, sub_smul, one_smul],
      smul_smul, smul_smul, inv_mul_cancel₀ hlam0, inv_mul_cancel₀ hs_ne, one_smul, one_smul,
      sub_add_cancel]
  have hrr : r * (algebraMap ℂ A lam - p) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc, smul_mul_assoc,
      show (1 - p) * (lam • (1 : A) - p) = lam • (1 - p) by
        rw [mul_sub, mul_smul_comm, mul_one, one_sub_mul_idem hp_idem, sub_zero],
      show p * (lam • (1 : A) - p) = (s : ℂ) • p by
        rw [mul_sub, mul_smul_comm, mul_one, hp_idem, ← hlam1, sub_smul, one_smul],
      smul_smul, smul_smul, inv_mul_cancel₀ hlam0, inv_mul_cancel₀ hs_ne, one_smul, one_smul,
      sub_add_cancel]
  have hnorm_r : ‖r‖ ≤ s⁻¹ * (‖(1 : A) - p‖ + ‖p‖) := by
    have h1 : ‖lam⁻¹‖ ≤ s⁻¹ := by
      rw [norm_inv]; refine inv_anti₀ hs ?_
      rw [hlam_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have h2 : ‖(s : ℂ)⁻¹‖ = s⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc ‖r‖ ≤ ‖lam⁻¹‖ * ‖(1 : A) - p‖ + s⁻¹ * ‖p‖ := by
          simpa only [norm_smul, h2] using norm_add_le (lam⁻¹ • ((1 : A) - p)) ((s : ℂ)⁻¹ • p)
      _ ≤ s⁻¹ * ‖(1 : A) - p‖ + s⁻¹ * ‖p‖ := by gcongr
      _ = s⁻¹ * (‖(1 : A) - p‖ + ‖p‖) := by ring
  have hpert : ‖r * ((s : ℂ) ^ 2 • x)‖ < 1 := by
    have hns : ‖(s : ℂ) ^ 2‖ = s ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc ‖r * ((s : ℂ) ^ 2 • x)‖ ≤ ‖r‖ * (s ^ 2 * ‖x‖) := by
          rw [← hns, ← norm_smul]; exact norm_mul_le _ _
      _ ≤ (s⁻¹ * (‖(1 : A) - p‖ + ‖p‖)) * (s ^ 2 * ‖x‖) := by gcongr
      _ = s * ((‖(1 : A) - p‖ + ‖p‖) * ‖x‖) := by field_simp [hs.ne']
      _ ≤ s * M := by gcongr; linarith
      _ = 1 / 2 := by simp only [s]; field_simp [hM.ne']
      _ < 1 := by norm_num
  have hunit_pert : IsUnit (algebraMap ℂ A lam - (p + (s : ℂ) ^ 2 • x)) := by
    rw [show algebraMap ℂ A lam - (p + (s : ℂ) ^ 2 • x) =
        (algebraMap ℂ A lam - p) * (1 - r * ((s : ℂ) ^ 2 • x)) by
      rw [mul_sub, mul_one, ← mul_assoc, hrl, one_mul, sub_add_eq_sub_sub]]
    exact IsUnit.mul ⟨⟨_, r, hrl, hrr⟩, rfl⟩ (isUnit_one_sub_of_norm_lt_one hpert)
  have hspec_p : lam ∈ spectrum ℂ (p + (s : ℂ) ^ 2 • x) := by
    have hmap : J (p + (s : ℂ) ^ 2 • x) = q + (s : ℂ) ^ 2 • w := by
      simp only [p, q, q₁, q₂, x, map_add, map_smul, J.apply_symm_apply]
    rw [← spectrum_map_equiv h1 hunit, hmap]; exact hspec_q (s : ℂ) hs_ne
  exact (spectrum.mem_iff.mp hspec_p) hunit_pert

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras maps orthogonal minimal idempotents to orthogonal minimal
idempotents. -/
theorem map_mul_eq_zero_of_orthogonal_isMinimalIdempotent
    (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {p₁ p₂ : A} (hp₁ : IsMinimalIdempotent p₁) (hp₂ : IsMinimalIdempotent p₂)
    (h12 : p₁ * p₂ = 0) (h21 : p₂ * p₁ = 0) :
    J p₁ * J p₂ = 0 ∧ J p₂ * J p₁ = 0 :=
  ⟨map_mul_left_eq_zero_of_orthogonal_isMinimalIdempotent hJA hJB h1 hunit hp₁ hp₂ h12 h21,
   map_mul_left_eq_zero_of_orthogonal_isMinimalIdempotent hJA hJB h1 hunit hp₂ hp₁ h21 h12⟩

end OrthogonalMinimalIdempotents

/-! ## Section 4: Jordan isomorphism on the socle -/

section SocleJordan

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma mem_complexSpan_isMinimalIdempotent_of_mem_socle (hJA : Ring.jacobson A = ⊥)
    {x : A} (hx : x ∈ TauCeti.socle A A) :
    x ∈ Submodule.span ℂ {p : A | IsMinimalIdempotent p} := by
  refine Submodule.span_induction (p := fun y _ ↦
    y ∈ Submodule.span ℂ {p : A | IsMinimalIdempotent p}) ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun c _ _ hu ↦ Submodule.smul_mem _ c hu)
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJA).mp hx)
  rintro a ⟨p, hp, hap⟩
  by_cases ha0 : a = 0
  · rw [ha0]; exact Submodule.zero_mem _
  · rcases exists_smul_or_sub_isMinimalIdempotent_of_spectralRank_eq_one hJA
      ((spectralRank_eq_one_iff hJA).mpr ⟨ha0, p, hp, hap⟩) with
      ⟨c, q, _, hq, rfl⟩ | ⟨p', q', hp', hq', rfl⟩
    · exact Submodule.smul_mem _ c (Submodule.subset_span hq)
    · exact Submodule.sub_mem _ (Submodule.subset_span hq') (Submodule.subset_span hp')

private lemma map_jordan_pair_of_isMinimalIdempotent (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1)
    (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {p q : A}
    (hp : IsMinimalIdempotent p) (hq : IsMinimalIdempotent q) :
    J (p * q + q * p) = J p * J q + J q * J p := by
  set r := p * q; set z₁ := (1 - p) * q * p; set z₂ := (1 - p) * q * (1 - p)
  have hq_decomp : r + z₁ + z₂ = q := by
    simp only [r, z₁, z₂, mul_sub, sub_mul, one_mul, mul_one]; abel
  have hrp : spectralRank p ≤ 1 := (spectralRank_eq_one_of_isMinimalIdempotent hp).le
  have hsq_p := map_sq_of_spectralRank_le_one hJA hJB h1 hunit hrp
  have hj_r : J (p * r + r * p) = J p * J r + J r * J p := by
    have hrr : spectralRank (-r) ≤ 1 := by
      rw [show -r = (-1 : ℂ) • (p * q) by simp [r], spectralRank_smul_of_ne_zero (by norm_num)]
      exact (spectralRank_mul_right_le p q).trans hrp
    have hpr : spectralRank (p + (-r)) ≤ 1 := by
      rw [show p + (-r) = p * (1 - q) by rw [mul_sub, mul_one, sub_eq_add_neg]]
      exact (spectralRank_mul_right_le p (1 - q)).trans hrp
    have hneg := map_jordan_of_map_sq_triple J hsq_p
      (map_sq_of_spectralRank_le_one hJA hJB h1 hunit hrr)
      (map_sq_of_spectralRank_le_one hJA hJB h1 hunit hpr)
    simp only [mul_neg, neg_mul, ← neg_add, map_neg] at hneg; exact neg_inj.mp hneg
  have hj_z₁ : J (p * z₁ + z₁ * p) = J p * J z₁ + J z₁ * J p :=
    map_jordan_of_map_sq_triple J hsq_p
      (map_sq_of_spectralRank_le_one hJA hJB h1 hunit
        ((spectralRank_mul_left_le ((1 - p) * q) p).trans hrp))
      (map_sq_of_spectralRank_le_one hJA hJB h1 hunit (by
        rw [show p + z₁ = (p + (1 - p) * q) * p by simp only [z₁, add_mul, hp.1]]
        exact (spectralRank_mul_left_le _ p).trans hrp))
  have hj_z₂ : J (p * z₂ + z₂ * p) = J p * J z₂ + J z₂ * J p := by
    rw [show p * z₂ = 0 by simp only [z₂, ← mul_assoc, idem_mul_one_sub hp.1, zero_mul],
      show z₂ * p = 0 by simp only [z₂, mul_assoc, one_sub_mul_idem hp.1, mul_zero],
      add_zero, map_zero]
    by_cases hz₂0 : z₂ = 0
    · simp [hz₂0]
    · have hp₀ : IsIdempotentElem p := hp.1
      set hp' : IsIdempotentElem (1 - p) := hp₀.one_sub
      set z₂' : hp'.Corner := hp'.compress q
      have hz₂'_val : z₂'.val = z₂ := IsIdempotentElem.val_compress hp' q
      have hz₂'_ne : z₂' ≠ 0 := fun h ↦ hz₂0 (by
        rw [← hz₂'_val, h, IsIdempotentElem.Corner.val_zero])
      have hrank_le : spectralRank z₂' ≤ 1 := by
        rw [spectralRank_def]; refine iSup_le fun u ↦ ?_
        rw [spectrum_corner_sdiff_zero, IsIdempotentElem.Corner.val_mul, hz₂'_val]
        exact (encard_spectrum_sdiff_zero_le_spectralRank u.val z₂).trans
          ((spectralRank_mul_right_le ((1 - p) * q) (1 - p)).trans
            ((spectralRank_mul_left_le (1 - p) q).trans
              (spectralRank_eq_one_of_isMinimalIdempotent hq).le))
      have hJ_corner : Ring.jacobson hp'.Corner = ⊥ := jacobson_corner_eq_bot hp' hJA
      have hrank_eq : spectralRank z₂' = 1 :=
        le_antisymm hrank_le (Order.one_le_iff_ne_zero.mpr fun h0 ↦
          hz₂'_ne ((spectralRank_eq_zero_iff hJ_corner).mp h0))
      have hcorner_orth : ∀ e : hp'.Corner, IsMinimalIdempotent e →
          J p * J e.val = 0 ∧ J e.val * J p = 0 := fun e he ↦ by
        have he_min : IsMinimalIdempotent e.val := by
          refine ⟨by rw [← IsIdempotentElem.Corner.val_mul, he.1],
            fun h0 ↦ he.2.1 (Subtype.ext (h0.trans IsIdempotentElem.Corner.val_zero.symm)),
            fun x ↦ ?_⟩
          obtain ⟨c, hc⟩ := he.2.2 (hp'.compress x)
          have hval := congr_arg Subtype.val hc
          simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
            IsIdempotentElem.Corner.val_smul] at hval
          refine ⟨c, ?_⟩
          calc e.val * x * e.val
              = (e.val * (1 - p)) * x * ((1 - p) * e.val) := by
                rw [hp'.corner_val_mul e, hp'.mul_corner_val e]
            _ = c • e.val := by simpa only [mul_assoc] using hval
        exact map_mul_eq_zero_of_orthogonal_isMinimalIdempotent hJA hJB h1 hunit hp he_min
          (by rw [← hp'.mul_corner_val e, ← mul_assoc, idem_mul_one_sub hp.1, zero_mul])
          (by rw [← hp'.corner_val_mul e, mul_assoc, one_sub_mul_idem hp.1, mul_zero])
      rcases exists_smul_or_sub_isMinimalIdempotent_of_spectralRank_eq_one hJ_corner hrank_eq with
        ⟨c, e, _, he, hz_eq⟩ | ⟨e₁, e₂, he₁, he₂, hz_eq⟩
      · obtain ⟨hl, hr⟩ := hcorner_orth e he
        rw [show z₂ = c • e.val by rw [← hz₂'_val, hz_eq, IsIdempotentElem.Corner.val_smul],
          map_smul, mul_smul_comm, smul_mul_assoc, hl, hr, smul_zero, add_zero]
      · obtain ⟨hl₁, hr₁⟩ := hcorner_orth e₁ he₁; obtain ⟨hl₂, hr₂⟩ := hcorner_orth e₂ he₂
        rw [show z₂ = e₂.val - e₁.val by rw [← hz₂'_val, hz_eq, IsIdempotentElem.Corner.val_sub],
          map_sub, mul_sub, sub_mul, hl₂, hl₁, hr₂, hr₁, sub_self, add_zero]
  calc J (p * q + q * p) = J ((p * r + r * p) + (p * z₁ + z₁ * p) + (p * z₂ + z₂ * p)) := by
        congr 1; rw [← hq_decomp]; simp only [mul_add, add_mul]; abel
    _ = (J p * J r + J r * J p) + (J p * J z₁ + J z₁ * J p) + (J p * J z₂ + J z₂ * J p) := by
        rw [map_add, map_add, hj_r, hj_z₁, hj_z₂]
    _ = J p * J q + J q * J p := by
        rw [← hq_decomp, map_add, map_add]; simp only [mul_add, add_mul]; abel

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras preserves Jordan products on `TauCeti.socle A A`. -/
theorem map_mul_add_mul_of_mem_socle (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {a b : A} (ha : a ∈ TauCeti.socle A A) (hb : b ∈ TauCeti.socle A A) :
    J (a * b + b * a) = J a * J b + J b * J a := by
  refine jordan_span_induction J (mem_complexSpan_isMinimalIdempotent_of_mem_socle hJA ha) b ?_
  intro p hp
  have h := jordan_span_induction J (mem_complexSpan_isMinimalIdempotent_of_mem_socle hJA hb) p
    fun q hq ↦ by
      rw [add_comm (q * p), add_comm (J q * J p)]
      exact map_jordan_pair_of_isMinimalIdempotent hJA hJB h1 hunit hp hq
  rwa [add_comm (b * p), add_comm (J b * J p)] at h

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras preserves squares on `TauCeti.socle A A`. -/
theorem map_sq_of_mem_socle (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {a : A} (ha : a ∈ TauCeti.socle A A) : J (a ^ 2) = J a ^ 2 := by
  have h := map_mul_add_mul_of_mem_socle hJA hJB h1 hunit ha ha
  rw [← sq, ← two_smul ℂ (a ^ 2), map_smul, ← sq, ← two_smul ℂ (J a ^ 2)] at h
  exact smul_right_injective B (by norm_num : (2 : ℂ) ≠ 0) h

end SocleJordan

/-! ## Section 5: Schur complement, Peirce orthogonality, and socle-general Jordan products -/

section SchurAlgebra

private lemma norm_socleTrace_mul3_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (hJA : Ring.jacobson A = ⊥) {q : A} (hq : IsMinimalIdempotent q) {u v : A}
    (hqu : q * u = u) (hvq : v * q = v) (r : A) :
    ‖socleTrace (u * r * v)‖ ≤ ‖q‖⁻¹ * ‖u‖ * ‖r‖ * ‖v‖ := by
  have h1 : u * r * v = q * (u * r * v) * q := by
    simp only [← mul_assoc, hqu]; simp only [mul_assoc, hvq]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq.2.1
  have htr_norm : ‖socleTrace (q * (u * r * v) * q)‖ = ‖q‖⁻¹ * ‖q * (u * r * v) * q‖ := by
    calc ‖socleTrace (q * (u * r * v) * q)‖
        = ‖q‖⁻¹ * (‖socleTrace (q * (u * r * v) * q)‖ * ‖q‖) := by field_simp [hq0.ne']
      _ = ‖q‖⁻¹ * ‖q * (u * r * v) * q‖ := by
            rw [← norm_smul, ← corner_mul_eq_socleTrace_smul hJA hq]
  calc ‖socleTrace (u * r * v)‖ = ‖q‖⁻¹ * ‖u * r * v‖ := by rw [h1, htr_norm, ← h1]
    _ ≤ ‖q‖⁻¹ * (‖u‖ * ‖r‖ * ‖v‖) := by
      gcongr; exact (norm_mul_le (u * r) v).trans (by gcongr; exact norm_mul_le u r)
    _ = ‖q‖⁻¹ * ‖u‖ * ‖r‖ * ‖v‖ := by ring

private lemma norm_socleTrace_mul3_resolvent_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (hJA : Ring.jacobson A = ⊥) {q : A} (hq : IsMinimalIdempotent q)
    {hq' : IsIdempotentElem (1 - q)} {u v : A} (hqu : q * u = u) (hvq : v * q = v)
    (d r : hq'.Corner) (hr : ‖r‖ ≤ 2 * ‖(1 : hq'.Corner)‖) :
    ‖socleTrace (u * (d.val * r.val) * v)‖ ≤
      2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u‖ * ‖d.val‖ * ‖v‖) := by
  have hrn : ‖r.val‖ ≤ 2 * ‖1 - q‖ := by
    simpa only [norm_corner, IsIdempotentElem.Corner.val_one] using hr
  have hdn : ‖d.val * r.val‖ ≤ ‖d.val‖ * (2 * ‖1 - q‖) :=
    (norm_mul_le d.val r.val).trans (by gcongr)
  calc ‖socleTrace (u * (d.val * r.val) * v)‖
      ≤ ‖q‖⁻¹ * ‖u‖ * ‖d.val * r.val‖ * ‖v‖ := norm_socleTrace_mul3_le hJA hq hqu hvq _
    _ ≤ ‖q‖⁻¹ * ‖u‖ * (‖d.val‖ * (2 * ‖1 - q‖)) * ‖v‖ := by gcongr
    _ = 2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u‖ * ‖d.val‖ * ‖v‖) := by ring

private lemma eq_zero_of_norm_le_linear {z : ℂ} {s₀ C : ℝ} (hs₀ : 0 < s₀) (hC : 0 < C)
    (h : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖z‖ ≤ s * C) : z = 0 := by
  by_contra hz
  set s := min s₀ (‖z‖ / (2 * C))
  have hs : 0 < s := lt_min hs₀ (div_pos (norm_pos_iff.mpr hz) (by positivity))
  have hle : ‖z‖ ≤ ‖z‖ / 2 := (h s hs (min_le_left _ _)).trans
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne']))
  linarith [norm_pos_iff.mpr hz]

private lemma disk_norm_ge_one {t : ℝ} {lam : ℂ}
    (hlam : lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2)) : 1 ≤ ‖lam‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hlam
  have hlc : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
    rw [show (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri := norm_sub_norm_le ((1 : ℂ) + (t : ℂ) ^ 2) lam
  rw [norm_sub_rev, hlc] at htri; nlinarith [sq_nonneg t]

private lemma isUnit_iff_schur_ne_zero {A : Type*} [Ring A] [Algebra ℂ A]
    (hJA : Ring.jacobson A = ⊥) {q : A} (hq : IsMinimalIdempotent q)
    {hq' : IsIdempotentElem (1 - q)} {x : A} (hd : IsUnit (hq'.compress x)) :
    IsUnit x ↔
      socleTrace (q * x * q) -
        socleTrace (q * x * (1 - q) * (Ring.inverse (hq'.compress x)).val *
          ((1 - q) * x * q)) ≠ 0 := by
  set hq₀ : IsIdempotentElem q := hq.1
  set d := hq'.compress x; set r := Ring.inverse d
  have hdr_val : d.val * r.val = 1 - q := by
    rw [← IsIdempotentElem.Corner.val_mul, Ring.mul_inverse_cancel d hd,
      IsIdempotentElem.Corner.val_one]
  have hrd_val : r.val * d.val = 1 - q := by
    rw [← IsIdempotentElem.Corner.val_mul, Ring.inverse_mul_cancel d hd,
      IsIdempotentElem.Corner.val_one]
  have hrq : r.val * q = 0 := by
    rw [← hq'.corner_val_mul r, mul_assoc, one_sub_mul_idem hq.1, mul_zero]
  have hqr : q * r.val = 0 := by
    rw [← hq'.mul_corner_val r, ← mul_assoc, idem_mul_one_sub hq.1, zero_mul]
  set u := q * x * (1 - q); set v := (1 - q) * x * q
  have hqu : q * u = u := by simp only [u, ← mul_assoc, hq.1]
  have hu1q : u * (1 - q) = u := by simp only [u, mul_assoc, hq'.eq]
  have h1qv : (1 - q) * v = v := by simp only [v, ← mul_assoc, hq'.eq]
  have hvq : v * q = v := by simp only [v, mul_assoc, hq.1]
  have hru : r.val * u = 0 := by rw [← hqu, ← mul_assoc, hrq, zero_mul]
  have hvr : v * r.val = 0 := by rw [← hvq, mul_assoc, hqr, mul_zero]
  set α := socleTrace (q * x * q); set β := socleTrace (u * r.val * v)
  have hqxq : q * x * q = α • q := corner_mul_eq_socleTrace_smul hJA hq x
  have hurv : u * r.val * v = β • q := by
    have h1 : u * r.val * v = q * (u * r.val * v) * q := by
      simp only [← mul_assoc, hqu]; simp only [mul_assoc, hvq]
    rw [h1, corner_mul_eq_socleTrace_smul hJA hq (u * r.val * v), ← h1]
  let uL : Aˣ := unitOneSubOfSqZero (a := u * r.val)
    (by rw [mul_assoc, ← mul_assoc r.val u, hru, zero_mul, mul_zero])
  let uR : Aˣ := unitOneSubOfSqZero (a := r.val * v)
    (by rw [mul_assoc, ← mul_assoc v r.val, hvr, zero_mul, mul_zero])
  have hx_peirce : x = α • q + u + v + d.val := by
    rw [← hqxq]
    simp only [u, v, d, IsIdempotentElem.val_compress, mul_sub, sub_mul, one_mul, mul_one]; abel
  have hLxR : (uL : A) * x * (uR : A) = (α - β) • q + d.val := by
    have hLx : (uL : A) * x = (α - β) • q + v + d.val := by
      rw [hx_peirce]; change (1 - u * r.val) * _ = _
      simp only [sub_mul, one_mul, mul_add, hurv, sub_smul,
        show u * r.val * (α • q) = 0 by rw [mul_smul_comm, mul_assoc, hrq, mul_zero, smul_zero],
        show u * r.val * u = 0 by rw [mul_assoc, hru, mul_zero],
        show u * r.val * d.val = u by rw [mul_assoc, hrd_val, hu1q]]; abel
    rw [hLx]; change _ * (1 - r.val * v) = _
    simp only [mul_sub, mul_one, add_mul,
      show (α - β) • q * (r.val * v) = 0 by
        rw [smul_mul_assoc, ← mul_assoc, hqr, zero_mul, smul_zero],
      show v * (r.val * v) = 0 by rw [← mul_assoc, hvr, zero_mul],
      show d.val * (r.val * v) = v by rw [← mul_assoc, hdr_val, h1qv]]; abel
  have hqd : q * d.val = 0 := by
    rw [← hq'.mul_corner_val d, ← mul_assoc, idem_mul_one_sub hq.1, zero_mul]
  have hdq : d.val * q = 0 := by
    rw [← hq'.corner_val_mul d, mul_assoc, one_sub_mul_idem hq.1, mul_zero]
  have hcomm : Commute q ((α - β) • q + d.val) := by
    change q * ((α - β) • q + d.val) = ((α - β) • q + d.val) * q
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hqd, hdq]
  have hc1 : hq₀.compress ((α - β) • q + d.val) = (α - β) • (1 : hq₀.Corner) := by
    apply Subtype.ext
    simp only [IsIdempotentElem.val_compress, mul_add, mul_smul_comm, smul_mul_assoc, hq.1, hqd,
      add_zero, IsIdempotentElem.Corner.val_smul, IsIdempotentElem.Corner.val_one]
  have hc2 : hq'.compress ((α - β) • q + d.val) = d := by
    apply Subtype.ext
    simp only [IsIdempotentElem.val_compress, mul_add, mul_smul_comm, one_sub_mul_idem hq.1,
      smul_zero, zero_add, hq'.mul_corner_val, hq'.corner_val_mul]
  rw [show IsUnit x ↔ IsUnit ((α - β) • q + d.val) by
    rw [← hLxR, Units.isUnit_mul_units, Units.isUnit_units_mul],
    isUnit_iff_compress_of_commute hq₀ hcomm, hc1, hc2, and_iff_left hd]
  have _ : Nontrivial hq₀.Corner := nontrivial_corner_of_ne_zero hq₀ hq.2.1
  refine ⟨fun hu h0 ↦ not_isUnit_zero (by rwa [h0, zero_smul] at hu), fun hne ↦
    ⟨⟨(α - β) • 1, (α - β)⁻¹ • 1,
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]⟩, rfl⟩⟩

private lemma peirce_nilpotent_off_diag {R : Type*} [Ring R] {p z : R} (hp : p * p = p)
    (hz_sq : z * z = 0) (hz_jord : p * z + z * p = z) :
    p * z * p = 0 ∧ (1 - p) * z * (1 - p) = 0 ∧ (p * z * (1 - p)) * ((1 - p) * z * p) = 0 := by
  have hpzp : p * z * p = 0 := by
    have := congr_arg (fun a ↦ p * a * p) hz_jord
    simp only [mul_add, add_mul, ← mul_assoc, hp] at this
    exact add_left_cancel ((show p * z * p + p * z * p = p * z * p by
      simpa only [mul_assoc, hp] using this).trans (add_zero _).symm)
  have h1p_z_1p : (1 - p) * z * (1 - p) = 0 := by
    have := congr_arg (fun a ↦ (1 - p) * a * (1 - p)) hz_jord
    simp only [mul_add, ← mul_assoc, one_sub_mul_idem hp, zero_mul, zero_add] at this
    rw [mul_assoc ((1 - p) * z), idem_mul_one_sub hp, mul_zero] at this; exact this.symm
  set z₁ := p * z * (1 - p); set z₂ := (1 - p) * z * p
  have hz_eq : z = z₁ + z₂ := by
    have hpeirce : z = p * z * p + z₁ + z₂ + (1 - p) * z * (1 - p) := by
      simp only [z₁, z₂, mul_sub, sub_mul, one_mul, mul_one]; abel
    rw [hpeirce, hpzp, h1p_z_1p, zero_add, add_zero]
  have hz₁_sq : z₁ * z₁ = 0 := by
    simp only [z₁, mul_assoc, ← mul_assoc (1 - p) p, one_sub_mul_idem hp, zero_mul, mul_zero]
  have hz₂_sq : z₂ * z₂ = 0 := by
    simp only [z₂, mul_assoc, ← mul_assoc p (1 - p), idem_mul_one_sub hp, zero_mul, mul_zero]
  rw [hz_eq, add_mul, mul_add, mul_add, hz₁_sq, hz₂_sq, zero_add, add_zero] at hz_sq
  have hz₁z₂ : z₁ * z₂ = 0 := by
    have := congr_arg (p * ·) hz_sq
    rw [mul_add, ← mul_assoc p z₁, show p * z₁ = z₁ by simp only [z₁, ← mul_assoc, hp],
      ← mul_assoc p z₂,
      show p * z₂ = 0 by simp only [z₂, ← mul_assoc, idem_mul_one_sub hp, zero_mul],
      zero_mul, add_zero, mul_zero] at this
    exact this
  exact ⟨hpzp, h1p_z_1p, hz₁z₂⟩

end SchurAlgebra

section SchurComplement

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma corner_resolvent_bound {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (d : R) {lam t : ℂ} (hlam : 1 ≤ ‖lam‖) (ht : ‖t‖ * ‖d‖ ≤ 1 / 2) :
    lam ∈ resolventSet ℂ (t • d) ∧
      let r := resolvent (t • d) lam
      r = lam⁻¹ • 1 + (t / lam) • (d * r) ∧ ‖r‖ ≤ 2 * ‖(1 : R)‖ := by
  have hlam0 : lam ≠ 0 := fun h ↦ by rw [h, norm_zero] at hlam; linarith
  have ha_lt : ‖(t / lam) • d‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_div]
    exact (mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg t) hlam) (norm_nonneg d)).trans ht
  have hres : lam ∈ resolventSet ℂ (t • d) := by
    rw [resolventSet, Set.mem_ofPred_eq,
      show algebraMap ℂ R lam - t • d = (lam • (1 : R)) * (1 - (t / lam) • d) by
        rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one, smul_mul_assoc, one_mul, smul_smul,
          mul_div_cancel₀ _ hlam0]]
    exact IsUnit.mul ⟨⟨lam • 1, lam⁻¹ • 1,
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam0, one_mul, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam0, one_mul, one_smul]⟩, rfl⟩
      (isUnit_one_sub_of_norm_lt_one (ha_lt.trans_lt (by norm_num)))
  set r := resolvent (t • d) lam
  have hrec : r = lam⁻¹ • 1 + (t / lam) • (d * r) := by
    have hmul : (algebraMap ℂ R lam - t • d) * r = 1 := Ring.mul_inverse_cancel _ hres
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc] at hmul
    conv_lhs => rw [show r = lam⁻¹ • (lam • r) by rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul],
      eq_add_of_sub_eq hmul, smul_add, smul_smul, ← div_eq_inv_mul]
  refine ⟨hres, hrec, ?_⟩
  have hinv : ‖lam‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have htl : ‖t / lam‖ * ‖d‖ ≤ 1 / 2 := by simpa only [norm_smul] using ha_lt
  have hle : ‖r‖ ≤ ‖(1 : R)‖ + (1 / 2) * ‖r‖ :=
    calc ‖r‖ = ‖lam⁻¹ • (1 : R) + (t / lam) • (d * r)‖ := by rw [← hrec]
      _ ≤ ‖lam‖⁻¹ * ‖(1 : R)‖ + ‖t / lam‖ * (‖d‖ * ‖r‖) := by
        refine (norm_add_le _ _).trans ?_; simp only [norm_smul, norm_inv]
        gcongr; exact norm_mul_le d r
      _ ≤ 1 * ‖(1 : R)‖ + (1 / 2) * ‖r‖ := by
        rw [← mul_assoc]; gcongr
      _ = ‖(1 : R)‖ + (1 / 2) * ‖r‖ := by ring
  linarith

private lemma corner_resolvent_val_eq {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {q : R} (hq : IsIdempotentElem q) (d : hq.one_sub.Corner) {lam t : ℂ}
    (hrec : resolvent (t • d) lam = lam⁻¹ • 1 + (t / lam) • (d * resolvent (t • d) lam)) :
    (resolvent (t • d) lam).val =
      lam⁻¹ • (1 - q) + (t / lam) • (d.val * (resolvent (t • d) lam).val) := by
  simpa only [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_smul,
    IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_mul] using
    congr_arg Subtype.val hrec

private lemma mem_spectrum_add_smul_iff_schur (hJA : Ring.jacobson A = ⊥) {q : A}
    (hq : IsMinimalIdempotent q) {hq' : IsIdempotentElem (1 - q)} (x : A) {lam t : ℂ}
    (hlam : 1 ≤ ‖lam‖) (ht : ‖t‖ * ‖hq'.compress x‖ ≤ 1 / 2) :
    lam ∈ spectrum ℂ (q + t • x) ↔
      (lam - 1) - t * socleTrace (q * x * q) -
        t ^ 2 * socleTrace ((q * x * (1 - q)) *
          (resolvent (t • hq'.compress x) lam).val *
          ((1 - q) * x * q)) = 0 := by
  set d := hq'.compress x
  set y := algebraMap ℂ A lam - (q + t • x)
  have hcomp : hq'.compress y = algebraMap ℂ hq'.Corner lam - t • d := by
    apply Subtype.ext
    simp only [y, d, IsIdempotentElem.val_compress, Algebra.algebraMap_eq_smul_one,
      IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc, one_sub_mul_idem hq.1, zero_mul]
    module
  have hd_unit : IsUnit (hq'.compress y) := by
    rw [hcomp]; exact (corner_resolvent_bound d hlam ht).1
  rw [spectrum.mem_iff, not_congr (isUnit_iff_schur_ne_zero hJA hq hd_unit), not_not]
  have hq_soc := mem_socle_of_isMinimalIdempotent hJA hq
  have hu_soc : q * x * (1 - q) ∈ TauCeti.socle A A :=
    mul_right_mem_socle (mul_right_mem_socle hq_soc x) _
  rw [show q * y * q = (lam - 1) • q - t • (q * x * q) by
        simp only [y, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_add, add_mul, mul_one,
          hq.1, mul_smul_comm, smul_mul_assoc]; module,
      show q * y * (1 - q) = (-t) • (q * x * (1 - q)) by
        simp only [y, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_add, add_mul, mul_one,
          hq.1, mul_smul_comm, smul_mul_assoc]; module,
      show (1 - q) * y * q = (-t) • ((1 - q) * x * q) by
        simp only [y, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_add, add_mul, mul_one,
          one_mul, hq.1, mul_smul_comm, smul_mul_assoc]; module, hcomp]
  change socleTrace ((lam - 1) • q - t • (q * x * q)) -
      socleTrace (((-t) • (q * x * (1 - q))) * (resolvent (t • d) lam).val *
        ((-t) • ((1 - q) * x * q))) = 0 ↔ _
  rw [socleTrace_sub hJA (smul_mem_socle hq_soc _)
        (smul_mem_socle (mul_right_mem_socle (mul_right_mem_socle hq_soc x) q) _),
      socleTrace_smul hJA hq_soc, socleTrace_isMinimalIdempotent hJA hq, mul_one,
      socleTrace_smul hJA (mul_right_mem_socle (mul_right_mem_socle hq_soc x) q),
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, ← sq,
      socleTrace_smul hJA (mul_right_mem_socle (mul_right_mem_socle hu_soc _) _)]

private lemma map_orth_diag_and_quad_eq_zero (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1)
    (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {p y : A}
    (hp : IsMinimalIdempotent p) (hpy : p * y = 0) :
    J p * J y * J p = 0 ∧ J p * J y * (1 - J p) * J y * J p = 0 := by
  set q := J p; set w := J y
  have hq : IsMinimalIdempotent q := isMinimalIdempotent_map hJA hJB h1 hunit hp
  have hq₀ : IsIdempotentElem q := hq.1
  set hq' : IsIdempotentElem (1 - q) := hq₀.one_sub
  set u := q * w * (1 - q); set v := (1 - q) * w * q; set d : hq'.Corner := hq'.compress w
  have hqu : q * u = u := by simp only [u, ← mul_assoc, hq.1]
  have hvq : v * q = v := by simp only [v, mul_assoc, hq.1]
  have hschur0 : ∀ t : ℂ, ‖t‖ * ‖d‖ ≤ 1 / 2 →
      (-t) * socleTrace (q * w * q) -
        t ^ 2 * socleTrace (u * (resolvent (t • d) (1 : ℂ)).val * v) = 0 := fun t ht ↦ by
    have h1mem : (1 : ℂ) ∈ spectrum ℂ (q + t • w) := by
      rw [← show J (p + t • y) = q + t • w by simp only [q, w, map_add, map_smul],
        spectrum_map_equiv h1 hunit]
      exact mem_spectrum_of_mul_sub_eq_zero hp.2.1 (by
        rw [map_one, mul_sub, mul_one, mul_add, hp.1, mul_smul_comm, hpy, smul_zero, add_zero,
          sub_self])
    simpa only [sub_self, zero_sub, neg_mul] using
      (mem_spectrum_add_smul_iff_schur hJB hq w (lam := 1) (by simp) ht).mp h1mem
  set s₀ : ℝ := (2 * (‖d‖ + 1))⁻¹; have hs₀ : 0 < s₀ := by positivity
  have ht_of_le : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖(s : ℂ)‖ * ‖d‖ ≤ 1 / 2 := fun s hs hle ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul hle (by linarith : ‖d‖ ≤ ‖d‖ + 1) (norm_nonneg _) hs₀.le).trans_eq
      (by simp only [s₀]; field_simp [show (0 : ℝ) < ‖d‖ + 1 by positivity])
  have hα0 : socleTrace (q * w * q) = 0 := by
    refine eq_zero_of_norm_le_linear hs₀ (C := 2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u‖ * ‖v‖) + 1)
      (by positivity) fun s hs hle ↦ ?_
    have ht := ht_of_le s hs hle
    obtain ⟨_, _, hr_bound⟩ := corner_resolvent_bound d (lam := (1 : ℂ)) (by simp) ht
    have hdiv : socleTrace (q * w * q) =
        -((s : ℂ) * socleTrace (u * (resolvent ((s : ℂ) • d) (1 : ℂ)).val * v)) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (s : ℂ) * _ = 0 by
        linear_combination -(hschur0 (s : ℂ) ht))).resolve_left
          (Complex.ofReal_ne_zero.mpr hs.ne'))
    have hrn : ‖(resolvent ((s : ℂ) • d) (1 : ℂ)).val‖ ≤ 2 * ‖1 - q‖ := by
      simpa only [norm_corner, IsIdempotentElem.Corner.val_one] using hr_bound
    rw [hdiv, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc s * ‖socleTrace (u * (resolvent ((s : ℂ) • d) (1 : ℂ)).val * v)‖
        ≤ s * (‖q‖⁻¹ * ‖u‖ * (2 * ‖1 - q‖) * ‖v‖) := by
          gcongr; exact (norm_socleTrace_mul3_le hJB hq hqu hvq _).trans (by gcongr)
      _ ≤ s * (2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u‖ * ‖v‖) + 1) := by gcongr; linarith
  have hqwq : q * w * q = 0 := by rw [corner_mul_eq_socleTrace_smul hJB hq w, hα0, zero_smul]
  have huv_tr : socleTrace (u * v) = 0 := by
    refine eq_zero_of_norm_le_linear hs₀ (C := 2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u‖ * ‖d.val‖ * ‖v‖) + 1)
      (by positivity) fun s hs hle ↦ ?_
    have ht := ht_of_le s hs hle
    obtain ⟨_, hrec, hr_bound⟩ := corner_resolvent_bound d (lam := (1 : ℂ)) (by simp) ht
    have h0 := hschur0 (s : ℂ) ht; rw [hα0, mul_zero, zero_sub, neg_eq_zero] at h0
    have htr0 : socleTrace (u * (resolvent ((s : ℂ) • d) (1 : ℂ)).val * v) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne'))
    have hrec_val : (resolvent ((s : ℂ) • d) (1 : ℂ)).val =
        (1 - q) + (s : ℂ) • (d.val * (resolvent ((s : ℂ) • d) (1 : ℂ)).val) := by
      simpa only [inv_one, one_smul, div_one] using corner_resolvent_val_eq hq.1 d hrec
    have hu_soc : u ∈ TauCeti.socle B B :=
      mul_right_mem_socle (mul_right_mem_socle (mem_socle_of_isMinimalIdempotent hJB hq) w) _
    rw [hrec_val, mul_add, add_mul, show u * (1 - q) = u by simp only [u, mul_assoc, hq'.eq],
      mul_smul_comm, smul_mul_assoc,
      socleTrace_add hJB (mul_right_mem_socle hu_soc v)
        (smul_mem_socle (mul_right_mem_socle (mul_right_mem_socle hu_soc _) v) _),
      socleTrace_smul hJB (mul_right_mem_socle (mul_right_mem_socle hu_soc _) v)] at htr0
    rw [eq_neg_of_add_eq_zero_left htr0, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left
      ((norm_socleTrace_mul3_resolvent_le hJB hq hqu hvq d _ hr_bound).trans (by linarith)) hs.le
  have huv0 : u * v = 0 := by
    have h1' : u * v = q * (u * v) * q := by
      simp only [← mul_assoc, hqu]; simp only [mul_assoc, hvq]
    rw [h1', corner_mul_eq_socleTrace_smul hJB hq (u * v), ← h1', huv_tr, zero_smul]
  exact ⟨hqwq, by simpa only [u, v, mul_assoc, ← mul_assoc (1 - q) (1 - q), hq'.eq] using huv0⟩

private lemma not_mem_spectrum_closedBall_of_schur (hJA : Ring.jacobson A = ⊥) {p y z : A}
    (hp : IsMinimalIdempotent p) {hp' : IsIdempotentElem (1 - p)}
    (hpy : p * y = 0) (hyp : y * p = 0)
    (hpzp : p * z * p = 0) (h1p_z_1p : (1 - p) * z * (1 - p) = 0)
    (hz₁z₂ : (p * z * (1 - p)) * ((1 - p) * z * p) = 0) {t : ℝ} (ht_pos : 0 < t)
    (ht_d : ‖(t : ℂ)‖ * ‖hp'.compress y‖ ≤ 1 / 2)
    (htCA : t * (2 * ‖1 - p‖ * (‖p‖⁻¹ * ‖p * z * (1 - p)‖ *
      ‖(hp'.compress y).val‖ * ‖(1 - p) * z * p‖) + 1) ≤ 1 / 4)
    {lam : ℂ} (hlam : lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2)) :
    lam ∉ spectrum ℂ (p + (t : ℂ) • (y + z)) := by
  intro hmem
  set dA := hp'.compress y
  set z₁ := p * z * (1 - p); set z₂ := (1 - p) * z * p
  set CA : ℝ := 2 * ‖1 - p‖ * (‖p‖⁻¹ * ‖z₁‖ * ‖dA.val‖ * ‖z₂‖) + 1
  have hlam1 := disk_norm_ge_one hlam
  rw [Metric.mem_closedBall, dist_eq_norm] at hlam
  have hsub1 : t ^ 2 / 2 ≤ ‖lam - 1‖ := by
    have htri := norm_sub_norm_le ((t : ℂ) ^ 2) (-(lam - (1 + (t : ℂ) ^ 2)))
    rw [show (t : ℂ) ^ 2 - -(lam - (1 + (t : ℂ) ^ 2)) = lam - 1 by ring, norm_neg,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at htri; linarith
  have hdA_eq : hp'.compress (y + z) = dA := by
    apply Subtype.ext
    simp only [IsIdempotentElem.val_compress, mul_add, add_mul, h1p_z_1p, add_zero, dA]
  have h0 := (mem_spectrum_add_smul_iff_schur hJA hp (y + z) hlam1 (by rwa [hdA_eq])).mp hmem
  rw [show p * (y + z) * p = 0 by rw [mul_add, add_mul, hpy, zero_mul, zero_add, hpzp],
    socleTrace_zero, mul_zero, sub_zero,
    show p * (y + z) * (1 - p) = z₁ by rw [mul_add, add_mul, hpy, zero_mul, zero_add],
    show (1 - p) * (y + z) * p = z₂ by rw [mul_add, add_mul, mul_assoc, hyp, mul_zero, zero_add],
    hdA_eq] at h0
  obtain ⟨_, hrec, hr_bound⟩ := corner_resolvent_bound dA hlam1 ht_d
  have hz₁_soc : z₁ ∈ TauCeti.socle A A :=
    mul_right_mem_socle (mul_right_mem_socle (mem_socle_of_isMinimalIdempotent hJA hp) z) _
  rw [corner_resolvent_val_eq hp.1 dA hrec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    show z₁ * (1 - p) = z₁ by simp only [z₁, mul_assoc, hp'.eq], hz₁z₂, smul_zero, zero_add,
    mul_smul_comm, smul_mul_assoc,
    socleTrace_smul hJA (mul_right_mem_socle (mul_right_mem_socle hz₁_soc _) z₂)] at h0
  have htr_A : ‖socleTrace (z₁ * (dA.val * (resolvent ((t : ℂ) • dA) lam).val) * z₂)‖ ≤ CA :=
    (norm_socleTrace_mul3_resolvent_le hJA hp (by simp only [z₁, ← mul_assoc, hp.1])
      (by simp only [z₂, mul_assoc, hp.1]) dA _ hr_bound).trans (by simp only [CA]; linarith)
  have hnorm_sub : ‖lam - 1‖ ≤ t ^ 3 * CA := by
    rw [sub_eq_zero.mp h0, norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    have hdiv_le : t / ‖lam‖ ≤ t := div_le_self ht_pos.le hlam1
    calc t ^ 2 * (t / ‖lam‖ * ‖socleTrace _‖) ≤ t ^ 2 * (t * CA) := by gcongr
      _ = t ^ 3 * CA := by ring
  have hlt : t ^ 2 / 2 ≤ t ^ 2 / 4 :=
    hsub1.trans (hnorm_sub.trans (by nlinarith [sq_nonneg t, htCA]))
  nlinarith [sq_pos_of_pos ht_pos]

private lemma exists_zero_of_approx_schur {φ : ℂ → ℂ} {t CB : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ 1 / 16) (htCB : t * (1 + CB) ≤ 1 / 8)
    (hdiff : ∀ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2), DifferentiableAt ℂ φ lam)
    (hφ_err : ∀ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2),
      ‖φ lam - ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹)‖ ≤ t ^ 3 * CB) :
    ∃ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2), φ lam = 0 := by
  by_contra hnone; push Not at hnone
  set lam_c : ℂ := 1 + (t : ℂ) ^ 2; set rad : ℝ := t ^ 2 / 2
  have hrad : 0 < rad := by positivity
  have hdiff_inv : DiffContOnCl ℂ (fun lam ↦ (φ lam)⁻¹) (Metric.ball lam_c rad) := by
    have hcl : ∀ lam ∈ Metric.closedBall lam_c rad, DifferentiableAt ℂ (fun z ↦ (φ z)⁻¹) lam :=
      fun lam hlam ↦ (hdiff lam hlam).inv (hnone lam hlam)
    exact ⟨fun lam hlam ↦ (hcl lam (Metric.ball_subset_closedBall hlam)).differentiableWithinAt,
      fun lam hlam ↦
        (hcl lam (Metric.closure_ball_subset_closedBall hlam)).continuousAt.continuousWithinAt⟩
  have hbound_front : ∀ lam ∈ frontier (Metric.ball lam_c rad), ‖(φ lam)⁻¹‖ ≤ (t ^ 2 / 4)⁻¹ := by
    intro lam hlam
    have hsph : lam ∈ Metric.sphere lam_c rad := Metric.frontier_ball_subset_sphere hlam
    have hcl : lam ∈ Metric.closedBall lam_c rad := Metric.sphere_subset_closedBall hsph
    have hdist : ‖lam - lam_c‖ = t ^ 2 / 2 := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hsph
    have hlam1 := disk_norm_ge_one hcl
    have hlam0 : lam ≠ 0 := fun h ↦ by rw [h, norm_zero] at hlam1; linarith
    have hnt : ‖(t : ℂ) ^ 2‖ = t ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hsub1_le : ‖lam - 1‖ ≤ (3 / 2) * t ^ 2 := by
      calc ‖lam - 1‖ = ‖(lam - lam_c) + (t : ℂ) ^ 2‖ := by congr 1; simp only [lam_c]; ring
        _ ≤ ‖lam - lam_c‖ + ‖(t : ℂ) ^ 2‖ := norm_add_le _ _
        _ = (3 / 2) * t ^ 2 := by rw [hdist, hnt]; ring
    have hmain_diff : ‖((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹) - (lam - lam_c)‖ ≤ (3 / 2) * t ^ 4 := by
      rw [show ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹) - (lam - lam_c) =
          (t : ℂ) ^ 2 * ((lam - 1) * lam⁻¹) by simp only [lam_c]; field_simp [hlam0]; ring,
        norm_mul, norm_mul, hnt, norm_inv]
      have hinv : ‖lam‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
      calc t ^ 2 * (‖lam - 1‖ * ‖lam‖⁻¹) ≤ t ^ 2 * ((3 / 2) * t ^ 2 * 1) := by gcongr
        _ = (3 / 2) * t ^ 4 := by ring
    have htot : ‖φ lam - (lam - lam_c)‖ ≤ (3 / 2) * t ^ 4 + t ^ 3 * CB := by
      rw [show φ lam - (lam - lam_c) = (φ lam - ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹)) +
        (((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹) - (lam - lam_c)) by ring]
      linarith [norm_add_le (φ lam - ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹))
        (((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹) - (lam - lam_c)), hφ_err lam hcl]
    have htri := norm_sub_norm_le (lam - lam_c) (lam - lam_c - φ lam)
    rw [sub_sub_cancel, norm_sub_rev (lam - lam_c) (φ lam), hdist] at htri
    have hCB1 : t * CB ≤ 1 / 8 := by nlinarith [htCB, ht_pos]
    have ht2 : (3 / 2) * t ^ 2 ≤ 1 / 8 := by nlinarith [ht_le, ht_pos]
    have hsum : (3 / 2) * t ^ 4 + t ^ 3 * CB ≤ t ^ 2 / 4 := by nlinarith [sq_nonneg t]
    rw [norm_inv]; exact inv_anti₀ (by positivity) (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := lam_c) (r := rad)) hdiff_inv hbound_front
    (subset_closure (Metric.mem_ball_self hrad))
  have hlc1 := disk_norm_ge_one (Metric.mem_closedBall_self hrad.le)
  have hlc_ne : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hlc1; linarith
  have hmain : ‖(lam_c - 1) - (t : ℂ) ^ 2 * lam_c⁻¹‖ ≤ t ^ 3 := by
    rw [show (lam_c - 1) - (t : ℂ) ^ 2 * lam_c⁻¹ = (t : ℂ) ^ 4 * lam_c⁻¹ by
          simp only [lam_c]; field_simp [hlc_ne]; ring,
      norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hinv : ‖lam_c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlc1
    calc t ^ 4 * ‖lam_c‖⁻¹ ≤ t ^ 4 * 1 := by gcongr
      _ ≤ t ^ 3 := by nlinarith [pow_nonneg ht_pos.le 3, ht_le]
  have hcenter_le : ‖φ lam_c‖ ≤ t ^ 3 * (1 + CB) := by
    have h1 := norm_add_le (φ lam_c - ((lam_c - 1) - (t : ℂ) ^ 2 * lam_c⁻¹))
      ((lam_c - 1) - (t : ℂ) ^ 2 * lam_c⁻¹)
    rw [sub_add_cancel] at h1; linarith [hφ_err lam_c (Metric.mem_closedBall_self hrad.le)]
  rw [norm_inv] at hmax
  have hcenter_ge : t ^ 2 / 4 ≤ ‖φ lam_c‖ :=
    (inv_le_inv₀ (norm_pos_iff.mpr (hnone lam_c (Metric.mem_closedBall_self hrad.le)))
      (by positivity)).mp hmax
  nlinarith [sq_pos_of_pos ht_pos, htCB]

private lemma exists_mem_spectrum_closedBall_of_schur (hJB : Ring.jacobson B = ⊥) {q w z' u' v' : B}
    (hq : IsMinimalIdempotent q) {hq' : IsIdempotentElem (1 - q)} (hqwq : q * w * q = 0)
    (hz'_diag : q * z' * q = 0) (hz'_off : (1 - q) * z' * (1 - q) = 0)
    (hu' : q * (w + z') * (1 - q) = u') (hv' : (1 - q) * (w + z') * q = v')
    (hu'v' : u' * v' = q) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 16)
    (ht_d : ‖(t : ℂ)‖ * ‖hq'.compress w‖ ≤ 1 / 2)
    (htCB : t * (1 + (2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u'‖ *
      ‖(hq'.compress w).val‖ * ‖v'‖) + 1)) ≤ 1 / 8) :
    ∃ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2),
      lam ∈ spectrum ℂ (q + (t : ℂ) • (w + z')) := by
  set dB := hq'.compress w
  set CB : ℝ := 2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u'‖ * ‖dB.val‖ * ‖v'‖) + 1
  have hq_soc := mem_socle_of_isMinimalIdempotent hJB hq
  have hu'_soc : u' ∈ TauCeti.socle B B := by
    rw [← hu']; exact mul_right_mem_socle (mul_right_mem_socle hq_soc _) _
  have hqu' : q * u' = u' := by rw [← hu']; simp only [← mul_assoc, hq.1]
  have hv'q : v' * q = v' := by rw [← hv']; simp only [mul_assoc, hq.1]
  have hdB_eq : hq'.compress (w + z') = dB := by
    apply Subtype.ext
    simp only [IsIdempotentElem.val_compress, mul_add, add_mul, hz'_off, add_zero, dB]
  set φ : ℂ → ℂ := fun lam ↦
    (lam - 1) - (t : ℂ) ^ 2 * socleTrace (u' * (resolvent ((t : ℂ) • dB) lam).val * v')
  set L_tr : hq'.Corner →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun r ↦ socleTrace (u' * r.val * v')
      map_add' := fun r₁ r₂ ↦ by
        rw [IsIdempotentElem.Corner.val_add, mul_add, add_mul,
          socleTrace_add hJB (mul_right_mem_socle (mul_right_mem_socle hu'_soc _) v')
            (mul_right_mem_socle (mul_right_mem_socle hu'_soc _) v')]
      map_smul' := fun c r ↦ by
        rw [IsIdempotentElem.Corner.val_smul, mul_smul_comm, smul_mul_assoc,
          socleTrace_smul hJB (mul_right_mem_socle (mul_right_mem_socle hu'_soc _) v'),
          RingHom.id_apply, smul_eq_mul] }
    (‖q‖⁻¹ * ‖u'‖ * ‖v'‖)
    (fun r ↦ (norm_socleTrace_mul3_le hJB hq hqu' hv'q r.val).trans_eq
      (by rw [norm_corner]; ring))
  have hdiff : ∀ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2),
      DifferentiableAt ℂ φ lam := fun lam hlam ↦ by
    have hres := (corner_resolvent_bound dB (disk_norm_ge_one hlam) ht_d).1
    have hd1 : DifferentiableAt ℂ (fun z ↦ L_tr (resolvent ((t : ℂ) • dB) z)) lam :=
      L_tr.differentiableAt.comp lam
        (spectrum.hasDerivAt_resolvent_const_left hres).differentiableAt
    exact (differentiableAt_id.sub (differentiableAt_const 1)).sub (hd1.const_mul ((t : ℂ) ^ 2))
  have hφ_err : ∀ lam ∈ Metric.closedBall (1 + (t : ℂ) ^ 2) (t ^ 2 / 2),
      ‖φ lam - ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹)‖ ≤ t ^ 3 * CB := fun lam hlam ↦ by
    have hlam1 := disk_norm_ge_one hlam
    obtain ⟨_, hrec, hr_bound⟩ := corner_resolvent_bound dB hlam1 ht_d
    have htr_split : socleTrace (u' * (resolvent ((t : ℂ) • dB) lam).val * v') =
        lam⁻¹ + ((t : ℂ) / lam) *
          socleTrace (u' * (dB.val * (resolvent ((t : ℂ) • dB) lam).val) * v') := by
      conv_lhs => rw [corner_resolvent_val_eq hq.1 dB hrec]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        show u' * (1 - q) = u' by rw [← hu']; simp only [mul_assoc, hq'.eq], hu'v',
        mul_smul_comm, smul_mul_assoc,
        socleTrace_add hJB (smul_mem_socle hq_soc _)
          (smul_mem_socle (mul_right_mem_socle (mul_right_mem_socle hu'_soc _) v') _),
        socleTrace_smul hJB hq_soc, socleTrace_isMinimalIdempotent hJB hq, mul_one,
        socleTrace_smul hJB (mul_right_mem_socle (mul_right_mem_socle hu'_soc _) v')]
    have htr_B : ‖socleTrace (u' * (dB.val * (resolvent ((t : ℂ) • dB) lam).val) * v')‖ ≤ CB :=
      (norm_socleTrace_mul3_resolvent_le hJB hq hqu' hv'q dB _ hr_bound).trans
        (by simp only [CB]; linarith)
    rw [show φ lam - ((lam - 1) - (t : ℂ) ^ 2 * lam⁻¹) =
          -((t : ℂ) ^ 2 * (((t : ℂ) / lam) *
            socleTrace (u' * (dB.val * (resolvent ((t : ℂ) • dB) lam).val) * v'))) by
          simp only [φ, htr_split]; ring,
      norm_neg, norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    have hdiv_le : t / ‖lam‖ ≤ t := div_le_self ht_pos.le hlam1
    calc t ^ 2 * (t / ‖lam‖ * ‖socleTrace _‖) ≤ t ^ 2 * (t * CB) := by gcongr
      _ = t ^ 3 * CB := by ring
  obtain ⟨lam, hlam, hφ0⟩ := exists_zero_of_approx_schur ht_pos ht_le htCB hdiff hφ_err
  refine ⟨lam, hlam, ?_⟩
  rw [mem_spectrum_add_smul_iff_schur hJB hq (w + z') (disk_norm_ge_one hlam) (by rwa [hdB_eq]),
    show q * (w + z') * q = 0 by rw [mul_add, add_mul, hqwq, hz'_diag, add_zero],
    socleTrace_zero, mul_zero, sub_zero, hu', hv', hdB_eq]
  exact hφ0

private lemma false_of_schur_perturbation (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1)
    (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {p y : A}
    (hp : IsMinimalIdempotent p) (hpy : p * y = 0) (hyp : y * p = 0)
    (hqwq : J p * J y * J p = 0) {z' u' v' : B}
    (hz'_soc : z' ∈ TauCeti.socle B B) (hz'_sq : z' * z' = 0)
    (hz'_jord : J p * z' + z' * J p = z')
    (hz'_diag : J p * z' * J p = 0) (hz'_off : (1 - J p) * z' * (1 - J p) = 0)
    (hu' : J p * (J y + z') * (1 - J p) = u') (hv' : (1 - J p) * (J y + z') * J p = v')
    (hu'v' : u' * v' = J p) : False := by
  set q := J p; set w := J y; set z := J.symm z'
  have hq : IsMinimalIdempotent q := isMinimalIdempotent_map hJA hJB h1 hunit hp
  have hz_soc : z ∈ TauCeti.socle A A :=
    (mem_socle_map_iff_of_isUnit_iff hJA hJB hunit).mp (by rwa [J.apply_symm_apply])
  have hz_sq : z * z = 0 := J.injective (by
    rw [map_zero, ← sq, map_sq_of_mem_socle hJA hJB h1 hunit hz_soc, J.apply_symm_apply, sq,
      hz'_sq])
  have hz_jord : p * z + z * p = z := J.injective (by
    rw [map_mul_add_mul_of_mem_socle hJA hJB h1 hunit (mem_socle_of_isMinimalIdempotent hJA hp)
      hz_soc, J.apply_symm_apply, hz'_jord])
  obtain ⟨hpzp, h1p_z_1p, hz₁z₂⟩ := peirce_nilpotent_off_diag hp.1 hz_sq hz_jord
  have hp₀ : IsIdempotentElem p := hp.1
  have hq₀ : IsIdempotentElem q := hq.1
  set hp' : IsIdempotentElem (1 - p) := hp₀.one_sub
  set hq' : IsIdempotentElem (1 - q) := hq₀.one_sub
  set dA := hp'.compress y
  set dB := hq'.compress w
  set CA : ℝ := 2 * ‖1 - p‖ * (‖p‖⁻¹ * ‖p * z * (1 - p)‖ * ‖dA.val‖ * ‖(1 - p) * z * p‖) + 1
  set CB : ℝ := 2 * ‖1 - q‖ * (‖q‖⁻¹ * ‖u'‖ * ‖dB.val‖ * ‖v'‖) + 1
  set M : ℝ := max (max (2 * (‖dA‖ + 1)) (2 * (‖dB‖ + 1))) (max (4 * CA) (max (8 * (1 + CB)) 16))
  have hM16 : 16 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set t : ℝ := M⁻¹; have ht_pos : 0 < t := by positivity
  have ht_mul : ∀ {x c : ℝ}, 0 < x → 0 < c → c * x ≤ M → t * x ≤ 1 / c := fun {x c} hx hc hle ↦ by
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hle) hx.le).trans_eq
      (by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one, one_div])
  have ht_norm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
  have ht_dA : ‖(t : ℂ)‖ * ‖dA‖ ≤ 1 / 2 := by
    rw [ht_norm]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖dA‖ ≤ ‖dA‖ + 1) ht_pos.le).trans
      (ht_mul (by positivity) (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have ht_dB : ‖(t : ℂ)‖ * ‖dB‖ ≤ 1 / 2 := by
    rw [ht_norm]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖dB‖ ≤ ‖dB‖ + 1) ht_pos.le).trans
      (ht_mul (by positivity) (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have htCA : t * CA ≤ 1 / 4 :=
    ht_mul (by positivity) (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  have htCB : t * (1 + CB) ≤ 1 / 8 :=
    ht_mul (by positivity) (by norm_num)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨lam, hlam, hmemB⟩ := exists_mem_spectrum_closedBall_of_schur hJB hq hqwq hz'_diag hz'_off
    hu' hv' hu'v' ht_pos (by rw [one_div]; exact inv_anti₀ (by norm_num) hM16) ht_dB htCB
  have hmap : J (p + (t : ℂ) • (y + z)) = q + (t : ℂ) • (w + z') := by
    simp only [q, w, z, map_add, map_smul, J.apply_symm_apply]
  rw [← hmap, spectrum_map_equiv h1 hunit] at hmemB
  exact not_mem_spectrum_closedBall_of_schur hJA hp hpy hyp hpzp h1p_z_1p hz₁z₂ ht_pos ht_dA
    htCA hlam hmemB

private lemma map_mul_eq_zero_of_isMinimalIdempotent_orth (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1)
    (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) {p y : A}
    (hp : IsMinimalIdempotent p) (hpy : p * y = 0) (hyp : y * p = 0) :
    J p * J y = 0 ∧ J y * J p = 0 := by
  set q := J p; set w := J y
  have hq : IsMinimalIdempotent q := isMinimalIdempotent_map hJA hJB h1 hunit hp
  have hq' : (1 - q) * (1 - q) = 1 - q := (IsIdempotentElem.one_sub hq.1).eq
  have hq_soc := mem_socle_of_isMinimalIdempotent hJB hq
  obtain ⟨hqwq, hquad⟩ := map_orth_diag_and_quad_eq_zero hJA hJB h1 hunit hp hpy
  set u := q * w * (1 - q); set v := (1 - q) * w * q
  have huv : u * v = 0 := by
    simpa only [u, v, mul_assoc, ← mul_assoc (1 - q) (1 - q), hq'] using hquad
  have hu0 : u = 0 := by
    by_contra hune
    have hu_soc : u ∈ TauCeti.socle B B := mul_right_mem_socle (mul_right_mem_socle hq_soc w) _
    have hex : ∃ b ∈ TauCeti.socle B B, socleTrace (u * b) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hune (eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero hJB hu_soc hall)
    obtain ⟨b, _, hκ⟩ := hex
    set κ := socleTrace (u * b); set z' := κ⁻¹ • ((1 - q) * b * q)
    have hqz' : q * z' = 0 := by
      simp only [z', mul_smul_comm, ← mul_assoc, idem_mul_one_sub hq.1, zero_mul, smul_zero]
    have hz'q : z' * q = z' := by simp only [z', smul_mul_assoc, mul_assoc, hq.1]
    have huz' : u * z' = q := by
      have htr_eq : socleTrace (q * (w * (1 - q) * b) * q) = κ := by
        simpa only [κ, u, mul_assoc, ← mul_assoc q q, hq.1] using
          socleTrace_mul_comm hJB (mul_right_mem_socle hu_soc b) q
      have hu1q : u * (1 - q) = u := by simp only [u, mul_assoc, hq']
      calc u * z' = κ⁻¹ • (q * (w * (1 - q) * b) * q) := by
            simp only [z', mul_smul_comm, ← mul_assoc, hu1q, u]
        _ = q := by rw [corner_mul_eq_socleTrace_smul hJB hq, htr_eq, smul_smul,
              inv_mul_cancel₀ hκ, one_smul]
    exact false_of_schur_perturbation hJA hJB h1 hunit hp hpy hyp hqwq (z' := z') (u' := u)
      (v' := v + z') (smul_mem_socle ((TauCeti.socle B B).smul_mem ((1 - q) * b) hq_soc) _)
      (by rw [show z' * z' = z' * (q * z') by rw [← mul_assoc, hz'q], hqz', mul_zero])
      (by rw [hqz', zero_add, hz'q]) (by rw [hqz', zero_mul])
      (by rw [mul_assoc, show z' * (1 - q) = z' * (q * (1 - q)) by rw [← mul_assoc, hz'q],
            idem_mul_one_sub hq.1, mul_zero, mul_zero])
      (by rw [mul_add, add_mul, hqz', zero_mul, add_zero])
      (by rw [mul_add, add_mul, show (1 - q) * z' = z' by
            simp only [z', mul_smul_comm, ← mul_assoc, hq'], hz'q])
      (by rw [mul_add, huv, zero_add, huz'])
  have hv0 : v = 0 := by
    by_contra hvne
    have hv_soc : v ∈ TauCeti.socle B B := (TauCeti.socle B B).smul_mem ((1 - q) * w) hq_soc
    have hex : ∃ b ∈ TauCeti.socle B B, socleTrace (b * v) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hvne (eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero hJB hv_soc
        fun b hb ↦ (socleTrace_mul_comm hJB hv_soc b).trans (hall b hb))
    obtain ⟨b, _, hκ⟩ := hex
    set κ := socleTrace (b * v); set z' := κ⁻¹ • (q * b * (1 - q))
    have hqz' : q * z' = z' := by simp only [z', mul_smul_comm, ← mul_assoc, hq.1]
    have hz'q : z' * q = 0 := by
      simp only [z', smul_mul_assoc, mul_assoc, one_sub_mul_idem hq.1, mul_zero, smul_zero]
    have hz'v : z' * v = q := by
      have htr_eq : socleTrace (q * (b * (1 - q) * w) * q) = κ := by
        calc socleTrace (q * (b * (1 - q) * w) * q) = socleTrace ((b * v) * q) := by
              rw [show q * (b * (1 - q) * w) * q = q * (b * v) by simp only [v, mul_assoc]]
              exact (socleTrace_mul_comm hJB ((TauCeti.socle B B).smul_mem b hv_soc) q).symm
          _ = κ := by simp only [κ, v, mul_assoc, hq.1]
      calc z' * v = κ⁻¹ • (q * (b * (1 - q) * w) * q) := by
            simp only [z', v, smul_mul_assoc, mul_assoc, ← mul_assoc (1 - q) (1 - q), hq']
        _ = q := by rw [corner_mul_eq_socleTrace_smul hJB hq, htr_eq, smul_smul,
              inv_mul_cancel₀ hκ, one_smul]
    exact false_of_schur_perturbation hJA hJB h1 hunit hp hpy hyp hqwq (z' := z') (u' := z')
      (v' := v) (smul_mem_socle (mul_right_mem_socle (mul_right_mem_socle hq_soc b) _) _)
      (by rw [show z' * z' = (z' * q) * z' by rw [mul_assoc, hqz'], hz'q, zero_mul])
      (by rw [hqz', hz'q, add_zero]) (by rw [hqz', hz'q])
      (by rw [show (1 - q) * z' * (1 - q) = ((1 - q) * q) * z' * (1 - q) by
            rw [mul_assoc (1 - q) q, hqz'], one_sub_mul_idem hq.1, zero_mul, zero_mul])
      (by rw [mul_add, add_mul, show q * w * (1 - q) = 0 from hu0, zero_add, hqz',
            show z' * (1 - q) = z' by
              simp only [z', smul_mul_assoc, mul_assoc, hq']])
      (by rw [mul_add, add_mul, mul_assoc (1 - q) z' q, hz'q, mul_zero, add_zero]) hz'v
  exact ⟨by rw [show q * w = q * w * q + u by simp only [u, mul_sub, mul_one]; abel,
              hqwq, hu0, add_zero],
         by rw [show w * q = q * w * q + v by simp only [v, sub_mul, one_mul]; abel,
              hqwq, hv0, add_zero]⟩

private lemma peirce_socle_decomp (hJA : Ring.jacobson A = ⊥) {p : A} (hp : IsMinimalIdempotent p)
    (x : A) :
    let xs := p * x + x * p - p * x * p
    let y := (1 - p) * x * (1 - p)
    xs ∈ TauCeti.socle A A ∧ x = xs + y ∧ p * y = 0 ∧ y * p = 0 := by
  have hp_soc := mem_socle_of_isMinimalIdempotent hJA hp
  refine ⟨Submodule.sub_mem _ (Submodule.add_mem _ (mul_right_mem_socle hp_soc x)
      ((TauCeti.socle A A).smul_mem x hp_soc))
      (mul_right_mem_socle (mul_right_mem_socle hp_soc x) p),
    by simp only [mul_sub, sub_mul, one_mul, mul_one]; abel,
    by simp only [← mul_assoc, idem_mul_one_sub hp.1, zero_mul],
    by simp only [mul_assoc, one_sub_mul_idem hp.1, mul_zero]⟩

private lemma mul_socle_eq_zero_of_isMinimalIdempotent {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] (hJR : Ring.jacobson R = ⊥) {d : R}
    (hmin : ∀ p : R, IsMinimalIdempotent p → d * p = 0) {b : R} (hb : b ∈ TauCeti.socle R R) :
    d * b = 0 :=
  Submodule.span_induction (p := fun c _ ↦ d * c = 0) (fun p hp ↦ hmin p hp) (mul_zero d)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [mul_smul_comm, hu, smul_zero])
    (mem_complexSpan_isMinimalIdempotent_of_mem_socle hJR hb)

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras satisfies `J (a * x + x * a) = J a * J x + J x * J a` for every
`a ∈ TauCeti.socle A A` and every `x : A`. -/
theorem map_mul_add_mul_of_mem_socle_left (hJA : Ring.jacobson A = ⊥) (hJB : Ring.jacobson B = ⊥)
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x))
    {a : A} (ha : a ∈ TauCeti.socle A A) (x : A) :
    J (a * x + x * a) = J a * J x + J x * J a := by
  refine jordan_span_induction J (mem_complexSpan_isMinimalIdempotent_of_mem_socle hJA ha) x ?_
  intro p hp
  obtain ⟨hxs_soc, hx_eq, hpy, hyp⟩ := peirce_socle_decomp hJA hp x
  set xs := p * x + x * p - p * x * p; set y := (1 - p) * x * (1 - p)
  obtain ⟨hJy1, hJy2⟩ := map_mul_eq_zero_of_isMinimalIdempotent_orth hJA hJB h1 hunit hp hpy hyp
  calc J (p * x + x * p) = J (p * xs + xs * p) := by
        rw [hx_eq, mul_add, add_mul, hpy, hyp, add_zero, add_zero]
    _ = J p * J xs + J xs * J p :=
        map_mul_add_mul_of_mem_socle hJA hJB h1 hunit (mem_socle_of_isMinimalIdempotent hJA hp)
          hxs_soc
    _ = J p * J x + J x * J p := by
        rw [hx_eq, map_add, mul_add, add_mul, hJy1, hJy2, add_zero, add_zero]

/-- A unital bijective `ℂ`-linear two-sided invertibility preserver between Jacobson-semisimple
complex unital Banach algebras transfers essentiality of the socle from `A` to `B`. -/
theorem isEssential_socle_target_of_isUnit_iff (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) (hess : TauCeti.IsEssential (TauCeti.socle A A))
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) :
    TauCeti.IsEssential (TauCeti.socle B B) := by
  rw [isEssential_socle_iff_forall_mul_eq_zero hJB]
  intro z hz
  have hright : ∀ b ∈ TauCeti.socle B B, b * z = 0 := fun b hb ↦
    (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp (isSemiprimeRing_of_jacobson_eq_bot hJB))
      (b * z) fun r ↦ by
        have hrb : r * b ∈ TauCeti.socle B B := (TauCeti.socle B B).smul_mem r hb
        rw [show (b * z) * r * (b * z) = b * (z * (r * b)) * z by simp only [mul_assoc],
          hz _ hrb, mul_zero, zero_mul]
  set z₀ := J.symm z
  have hz₀_mul : ∀ a ∈ TauCeti.socle A A, z₀ * a = 0 := fun _ ha ↦
    mul_socle_eq_zero_of_isMinimalIdempotent hJA (fun p hp ↦ by
      have hp_soc := mem_socle_of_isMinimalIdempotent hJA hp
      have hJp := (mem_socle_map_iff_of_isUnit_iff hJA hJB hunit).mpr hp_soc
      have h0 : p * z₀ + z₀ * p = 0 := J.injective (by
        rw [map_mul_add_mul_of_mem_socle_left hJA hJB h1 hunit hp_soc z₀, J.apply_symm_apply,
          hright _ hJp, hz _ hJp, add_zero, map_zero])
      have hpz₀p : p * z₀ * p = 0 := by
        have := congr_arg (fun a ↦ p * a * p) h0
        simp only [mul_add, add_mul, ← mul_assoc, hp.1, zero_mul, mul_zero] at this
        exact (smul_eq_zero.mp (show (2 : ℂ) • (p * z₀ * p) = 0 by
          rw [two_smul]; simpa only [mul_assoc, hp.1] using this)).resolve_left (by norm_num)
      have := congr_arg (· * p) h0
      rwa [add_mul, hpz₀p, zero_add, mul_assoc, hp.1, zero_mul] at this) ha
  have hz₀0 : z₀ = 0 := (isEssential_socle_iff_forall_mul_eq_zero hJA).mp hess z₀ hz₀_mul
  rw [← J.apply_symm_apply z, show J.symm z = 0 from hz₀0, map_zero]

end SchurComplement

/-! ## Section 6: Brešar–Fošner–Šemrl Jordan isomorphism theorem -/

section MainTheorem

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **Brešar–Fošner–Šemrl Jordan isomorphism theorem:** every unital bijective `ℂ`-linear
two-sided invertibility preserver between Jacobson-semisimple complex unital Banach algebras
preserves squares whenever the socle `TauCeti.socle A A` is an essential left ideal. -/
theorem map_sq_of_isUnit_iff_of_isEssential_socle (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) (hess : TauCeti.IsEssential (TauCeti.socle A A))
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (x : A) :
    J (x ^ 2) = J x ^ 2 := by
  have hessB := isEssential_socle_target_of_isUnit_iff hJA hJB hess h1 hunit
  set d := J (x ^ 2) - J x ^ 2
  suffices hd : d = 0 from sub_eq_zero.mp hd
  refine (isEssential_socle_iff_forall_mul_eq_zero hJB).mp hessB d fun _ hb ↦
    mul_socle_eq_zero_of_isMinimalIdempotent hJB (fun q hq ↦ ?_) hb
  set p := J.symm q
  have hp : IsMinimalIdempotent p :=
    isMinimalIdempotent_map hJB hJA (symm_map_one h1) (symm_isUnit_iff hunit) hq
  obtain ⟨hxs_soc, hx_eq, hpy, hyp⟩ := peirce_socle_decomp hJA hp x
  set xs := p * x + x * p - p * x * p; set y := (1 - p) * x * (1 - p)
  have hd_eq : d = J (y ^ 2) - J y ^ 2 := by
    have hx2 : x ^ 2 = xs ^ 2 + (xs * y + y * xs) + y ^ 2 := by
      rw [hx_eq]; simp only [sq, add_mul, mul_add]; abel
    have hJx2 : J x ^ 2 = J xs ^ 2 + (J xs * J y + J y * J xs) + J y ^ 2 := by
      rw [hx_eq, map_add]; simp only [sq, add_mul, mul_add]; abel
    simp only [d, hx2, hJx2, map_add, map_sq_of_mem_socle hJA hJB h1 hunit hxs_soc,
      map_mul_add_mul_of_mem_socle_left hJA hJB h1 hunit hxs_soc y]; abel
  have hJyq : J y * q = 0 := by
    rw [← J.apply_symm_apply q]
    exact (map_mul_eq_zero_of_isMinimalIdempotent_orth hJA hJB h1 hunit hp hpy hyp).2
  have hJy2q : J (y ^ 2) * q = 0 := by
    rw [← J.apply_symm_apply q]
    exact (map_mul_eq_zero_of_isMinimalIdempotent_orth hJA hJB h1 hunit hp
      (by rw [sq, ← mul_assoc, hpy, zero_mul]) (by rw [sq, mul_assoc, hyp, mul_zero])).2
  rw [hd_eq, sub_mul, hJy2q, sq, mul_assoc, hJyq, mul_zero, sub_self]

/-- **Brešar–Fošner–Šemrl Jordan product theorem:** under the hypotheses of
`map_sq_of_isUnit_iff_of_isEssential_socle`, `J` preserves all Jordan products
`J (x * y + y * x) = J x * J y + J y * J x`. -/
theorem map_mul_add_mul_of_isUnit_iff_of_isEssential_socle (hJA : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) (hess : TauCeti.IsEssential (TauCeti.socle A A))
    {J : A ≃ₗ[ℂ] B} (h1 : J 1 = 1) (hunit : ∀ x : A, IsUnit x ↔ IsUnit (J x)) (x y : A) :
    J (x * y + y * x) = J x * J y + J y * J x :=
  map_jordan_of_map_sq_triple J
    (map_sq_of_isUnit_iff_of_isEssential_socle hJA hJB hess h1 hunit x)
    (map_sq_of_isUnit_iff_of_isEssential_socle hJA hJB hess h1 hunit y)
    (map_sq_of_isUnit_iff_of_isEssential_socle hJA hJB hess h1 hunit (x + y))

end MainTheorem

end BanachAlgebra
