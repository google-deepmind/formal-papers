/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.SpectralRank

import PaperLib.Analysis.Spectral.RieszPerturbation
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Density of Maximal-Rank Elements and Unit-Pencil Spectral Rank Characterization

This module extends `PaperLib.Analysis.BanachAlgebra.SpectralRank` with two main results for
Jacobson-semisimple complex unital Banach algebras:

1. **Openness and density of `maximalRankSet a`** (`BanachAlgebra.isOpen_maximalRankSet`,
   `BanachAlgebra.dense_maximalRankSet`): for every element `a` in the socle `TauCeti.socle A A`,
   the maximal-rank set `maximalRankSet a` is open (by norm continuity of Riesz idempotents) and
   dense (via a block-matrix embedding of the Peirce corner `P A P` and nonvanishing of the
   determinant and characteristic-polynomial resultant along affine lines).
2. **Askes–Brits–Schulz unit-group and unit-pencil rank characterizations**
   (`BanachAlgebra.spectralRank_eq_iSup_units`,
   `BanachAlgebra.iSup_encard_not_isUnit_add_le_spectralRank`,
   `BanachAlgebra.spectralRank_eq_iff_iSup_isUnit_add`): the supremum defining `spectralRank a` is
   already attained over units `u : Aˣ`, and for any `m : ℕ` and `K ⊆ ℂ` with
   `m + 1 ≤ (K \ {0}).encard`, `spectralRank a = m` holds if and only if
   `⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard = m`.

## Main declarations

* `BanachAlgebra.isOpen_maximalRankSet`, `BanachAlgebra.dense_maximalRankSet`.
* `BanachAlgebra.spectralRank_eq_iSup_units`,
  `BanachAlgebra.iSup_encard_not_isUnit_add_le_spectralRank`,
  `BanachAlgebra.spectralRank_eq_iff_iSup_isUnit_add`.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Metric Set Topology TauCeti.Contour

namespace BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-! ## Section 1: Private helpers and openness/density of `maximalRankSet` -/

section Density

private lemma spectrum_mul_comm_sdiff_zero' {R : Type*} [Ring R] [Algebra ℂ R] (a b : R) :
    spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_congr_left_iff]
  intro hz
  simpa only [Units.val_mk0] using spectrum.unit_mem_mul_comm (R := ℂ) (a := a) (b := b)
    (r := Units.mk0 z hz)

private lemma exists_inj_range_eq_of_encard_eq' {S : Set ℂ} {n : ℕ} (hS : S.encard = n) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧ Set.range f = S := by
  classical
  have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
  have hcard : hfin.toFinset.card = n := by
    have h1 : S.encard = (hfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact_mod_cast (hS ▸ h1).symm
  let e : Fin n ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i ↦ (e i : ℂ), fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
  ext z
  exact ⟨by rintro ⟨i, rfl⟩; exact hfin.mem_toFinset.mp (e i).property,
    fun hz ↦ ⟨e.symm ⟨z, hfin.mem_toFinset.mpr hz⟩, by simp⟩⟩

private lemma exists_radius_separating' {n : ℕ} {f : Fin n → ℂ} (hf_inj : Function.Injective f)
    (hf0 : ∀ i, f i ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, ρ < ‖f i‖) ∧ ∀ i j, i ≠ j → 2 * ρ < dist (f i) (f j) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_pos, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let d₁ : ℝ := Finset.univ.inf' hne fun i ↦ ‖f i‖
    have hd₁ : 0 < d₁ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ norm_pos_iff.mpr (hf0 i)
    let pairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let d₂ : ℝ := pairs.inf' hp fun p ↦ dist (f p.1) (f p.2)
      have hd₂ : 0 < d₂ := (Finset.lt_inf'_iff hp).mpr fun p hp' ↦
        dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp').2 (hf_inj h)
      refine ⟨min d₁ d₂ / 3, by positivity, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · linarith [Finset.inf'_le (f := fun i ↦ ‖f i‖) (Finset.mem_univ i), min_le_left d₁ d₂]
      · have hij_mem : (i, j) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
        linarith [Finset.inf'_le (f := fun p : Fin n × Fin n ↦ dist (f p.1) (f p.2)) hij_mem,
          min_le_right d₁ d₂]
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      refine ⟨d₁ / 3, by positivity, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · linarith [Finset.inf'_le (f := fun i ↦ ‖f i‖) (Finset.mem_univ i)]
      · exfalso
        have : (i, j) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
        exact Finset.notMem_empty _ (hp ▸ this)

private lemma isSpectralCycle_singleton_circleCycle' {b : A} {n : ℕ} {f : Fin n → ℂ}
    (hf_range : Set.range f = spectrum ℂ b \ {0}) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ0 : ∀ i, ρ < ‖f i‖) (hρd : ∀ i j, i ≠ j → 2 * ρ < dist (f i) (f j)) (i : Fin n) :
    ((ContinuousLinearMap.mul ℂ A b).toLinearMap.toPMap ⊤).IsSpectralCycle {f i}
      (circleCycle (f i) ρ) := by
  have hCin : (circleCycle (f i) ρ).IsIn (resolventSet ℂ b) := by
    rw [Cycle.isIn_iff]
    intro z hz
    rw [Cycle.trace_circleCycle, abs_of_pos hρ, Metric.mem_sphere] at hz
    by_contra hnot
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, dist_zero_left] at hz; linarith [hρ0 i]
    obtain ⟨j, rfl⟩ : z ∈ Set.range f := hf_range.symm ▸ (⟨hnot, hz0⟩ : z ∈ spectrum ℂ b \ {0})
    rcases eq_or_ne i j with rfl | hij
    · rw [dist_self] at hz; linarith
    · linarith [hρd i j hij, dist_comm (f j) (f i)]
  have hball : Metric.ball (f i) ρ ∩ spectrum ℂ b = {f i} := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun ⟨hdist, hzspec⟩ ↦ ?_, ?_⟩
    · have hz0 : z ≠ 0 := fun h ↦ by rw [h, dist_zero_left] at hdist; linarith [hρ0 i]
      obtain ⟨j, rfl⟩ : z ∈ Set.range f := hf_range.symm ▸ (⟨hzspec, hz0⟩ : z ∈ spectrum ℂ b \ {0})
      by_contra hne
      linarith [hρd i j (fun h ↦ hne (congrArg f h.symm)), dist_comm (f j) (f i)]
    · rintro rfl; exact ⟨by simpa using hρ, (hf_range ▸ Set.mem_range_self i).1⟩
  simpa only [hball] using isSpectralCycle_circleCycle_of_isIn hρ hCin

private lemma sum_orth_idem_mul_self {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    (∑ i, p i) * (∑ i, p i) = ∑ i, p i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hidem i]

private lemma mul_sum_orth_idem {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) (i : Fin n) :
    p i * (∑ j, p j) = p i := by
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hidem i]

private lemma sum_orth_idem_mul {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) (i : Fin n) :
    (∑ j, p j) * p i = p i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ horth j i hji)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hidem i]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma minimalIdempotent_rel_symm' (hJ : Ring.jacobson A = ⊥) {p q : A}
    (h : ∃ z : A, p * z * q ≠ 0) : ∃ w : A, q * w * p ≠ 0 := by
  obtain ⟨z, hz⟩ := h
  have hsp := isSemiprimeRing_of_jacobson_eq_bot hJ
  have hne : ∃ w : A, (p * z * q) * w * (p * z * q) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hz ((isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hsp) (p * z * q) hall)
  obtain ⟨w, hw⟩ := hne
  refine ⟨w, fun h0 ↦ hw ?_⟩
  calc (p * z * q) * w * (p * z * q) = (p * z) * (q * w * p) * (z * q) := by
        simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

omit [CompleteSpace A] in
private lemma minimalIdempotent_rel_trans' (hJ : Ring.jacobson A = ⊥) {p q r : A}
    (hq : IsMinimalIdempotent q) (h₁ : ∃ z : A, p * z * q ≠ 0) (h₂ : ∃ z : A, q * z * r ≠ 0) :
    ∃ z : A, p * z * r ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  have hsp := isSemiprimeRing_of_jacobson_eq_bot hJ
  have hne : ∃ w : A, (p * z₁ * q) * w * (p * z₁ * q) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hz₁ ((isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hsp) (p * z₁ * q) hall)
  obtain ⟨w, hw⟩ := hne
  have hq_ne : q * (w * p * z₁) * q ≠ 0 := fun h0 ↦ hw <| by
    calc (p * z₁ * q) * w * (p * z₁ * q) = p * z₁ * (q * (w * p * z₁) * q) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  obtain ⟨c, hc⟩ := hq.2.2 (w * p * z₁)
  have hc0 : c ≠ 0 := fun h ↦ hq_ne (by rw [hc, h, zero_smul])
  refine ⟨z₁ * q * z₂, fun h0 ↦ hz₂ ?_⟩
  have hmul : q * w * (p * (z₁ * q * z₂) * r) = c • (q * z₂ * r) := by
    calc q * w * (p * (z₁ * q * z₂) * r)
        = (q * (w * p * z₁) * q) * (q * z₂ * r) := by
            calc q * w * (p * (z₁ * q * z₂) * r)
                = (q * w * p * z₁) * q * (z₂ * r) := by simp only [mul_assoc]
              _ = (q * w * p * z₁) * (q * q) * (z₂ * r) := by rw [hq.1]
              _ = (q * (w * p * z₁) * q) * (q * z₂ * r) := by simp only [mul_assoc]
      _ = (c • q) * (q * z₂ * r) := by rw [hc]
      _ = c • (q * z₂ * r) := by rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, hq.1]
  rw [h0, mul_zero] at hmul
  exact (smul_eq_zero.mp hmul.symm).resolve_left hc0

/-- For every element `a` in the socle of a Jacobson-semisimple complex unital Banach algebra, the
maximal-rank set `maximalRankSet a` is open in `A`. -/
theorem isOpen_maximalRankSet (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ TauCeti.socle A A) : IsOpen (maximalRankSet a) := by
  have hfin : spectralRank a ≠ ⊤ := spectralRank_ne_top_of_mem_socle hJ ha
  set n : ℕ := (spectralRank a).toNat
  have hrank : spectralRank a = (n : ℕ∞) := (ENat.natCast_toNat hfin).symm
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases eq_or_ne n 0 with hn0 | _
  · have huniv : maximalRankSet a = Set.univ := by
      ext y
      simp only [mem_maximalRankSet_iff, Set.mem_univ, iff_true, hrank, hn0, Nat.cast_zero]
      exact le_antisymm (by simpa only [hrank, hn0, Nat.cast_zero] using
        encard_spectrum_sdiff_zero_le_spectralRank y a) bot_le
    rw [huniv]; exact Filter.univ_mem
  · have hcard : (spectrum ℂ (x * a) \ {0}).encard = n := by
      rw [mem_maximalRankSet_iff.mp hx, hrank]
    obtain ⟨f, hf_inj, hf_range⟩ := exists_inj_range_eq_of_encard_eq' hcard
    have hf0 : ∀ i, f i ≠ 0 := fun i ↦ (hf_range ▸ Set.mem_range_self i).2
    obtain ⟨ρ, hρ, hρ0, hρd⟩ := exists_radius_separating' hf_inj hf0
    have hSC : ∀ i : Fin n,
        ((ContinuousLinearMap.mul ℂ A (x * a)).toLinearMap.toPMap ⊤).IsSpectralCycle
          {f i} (circleCycle (f i) ρ) :=
      isSpectralCycle_singleton_circleCycle' hf_range hρ hρ0 hρd
    have hCin : ∀ i : Fin n, (circleCycle (f i) ρ).IsIn (resolventSet ℂ (x * a)) := fun i ↦ by
      rw [← resolventSet_mulLeftPMap]; exact (hSC i).isIn_resolventSet
    have hcont_mul : Tendsto (fun y : A ↦ ContinuousLinearMap.mul ℂ A (y * a)) (𝓝 x)
        (𝓝 (ContinuousLinearMap.mul ℂ A (x * a))) :=
      ((ContinuousLinearMap.mul ℂ A).continuous.comp
        (continuous_id.mul continuous_const)).continuousAt
    have hev_in : ∀ i : Fin n,
        ∀ᶠ y in 𝓝 x, (circleCycle (f i) ρ).IsIn (resolventSet ℂ (y * a)) := by
      intro i
      have hK : IsCompact (Cycle.trace (circleCycle (f i) ρ)) := by
        rw [Cycle.trace_circleCycle]; exact isCompact_sphere (f i) |ρ|
      have hsub : Cycle.trace (circleCycle (f i) ρ) ⊆
          resolventSet ℂ (ContinuousLinearMap.mul ℂ A (x * a)) := by
        rw [resolventSet_mul_left]; exact Cycle.isIn_iff.mp (hCin i)
      filter_upwards
        [ContinuousLinearMap.eventually_subset_resolventSet_of_tendsto hcont_mul hK hsub] with y hy
      rw [Cycle.isIn_iff]
      rwa [resolventSet_mul_left] at hy
    have hev_ne : ∀ i : Fin n,
        ∀ᶠ y in 𝓝 x, rieszIdempotent (y * a) (circleCycle (f i) ρ) ≠ 0 := by
      intro i
      have hne0 : rieszIdempotent (x * a) (circleCycle (f i) ρ) ≠ 0 :=
        rieszIdempotent_ne_zero (hSC i) (Set.singleton_nonempty _)
      have hmul_cont : ContinuousAt (fun y : A ↦ y * a) x :=
        (continuous_id.mul continuous_const).continuousAt
      have hcont : ContinuousAt
          (fun y : A ↦ rieszIdempotent (y * a) (circleCycle (f i) ρ)) x :=
        ContinuousAt.comp (g := fun b ↦ rieszIdempotent b (circleCycle (f i) ρ))
          (continuousAt_rieszIdempotent (hCin i)) hmul_cont
      exact hcont.eventually (isOpen_ne.mem_nhds hne0)
    have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
        (circleCycle (f i) ρ).IsIn (resolventSet ℂ (y * a)) ∧
        rieszIdempotent (y * a) (circleCycle (f i) ρ) ≠ 0 :=
      eventually_all.mpr fun i ↦ (hev_in i).and (hev_ne i)
    filter_upwards [hall] with y hy
    rw [mem_maximalRankSet_iff]
    refine le_antisymm (encard_spectrum_sdiff_zero_le_spectralRank y a) ?_
    have hex : ∀ i : Fin n, ∃ μ : ℂ, μ ∈ Metric.ball (f i) ρ ∩ spectrum ℂ (y * a) := fun i ↦
      nonempty_ball_inter_spectrum_of_rieszIdempotent_ne_zero hρ (hy i).1 (hy i).2
    choose μ hμ using hex
    have hμ_inj : Function.Injective μ := fun i j hij ↦ by
      by_contra hne
      have h1 : dist (μ i) (f i) < ρ := Metric.mem_ball.mp (hμ i).1
      have h2 : dist (μ j) (f j) < ρ := Metric.mem_ball.mp (hμ j).1
      rw [hij] at h1
      have htri := dist_triangle_left (f i) (f j) (μ j)
      linarith [hρd i j hne]
    have hμ_sub : Set.range μ ⊆ spectrum ℂ (y * a) \ {0} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨(hμ i).2, fun h0 ↦ ?_⟩
      have hdist : dist (0 : ℂ) (f i) < ρ := h0 ▸ Metric.mem_ball.mp (hμ i).1
      rw [dist_zero_left] at hdist
      linarith [hρ0 i]
    calc spectralRank a = (n : ℕ∞) := hrank
      _ = (Set.range μ).encard := by
            rw [hμ_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      _ ≤ (spectrum ℂ (y * a) \ {0}).encard := Set.encard_le_encard hμ_sub

omit [CompleteSpace A] in
private lemma exists_matrix_embedding_corner (hJ : Ring.jacobson A = ⊥) {n : ℕ} {p : Fin n → A}
    (hp : ∀ i, IsMinimalIdempotent (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (hP : IsIdempotentElem (∑ i, p i)) :
    ∃ Φ : hP.Corner →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ w : hP.Corner, spectrum ℂ (Φ w) = spectrum ℂ w := by
  classical
  let rel : Fin n → Fin n → Prop := fun i j ↦ ∃ z : A, p i * z * p j ≠ 0
  have hrel_refl : ∀ i, rel i i := fun i ↦ ⟨p i, by rw [(hp i).1, (hp i).1]; exact (hp i).2.1⟩
  have hrel_symm : ∀ {i j}, rel i j → rel j i := fun h ↦ minimalIdempotent_rel_symm' hJ h
  have hrel_trans : ∀ {i j k}, rel i j → rel j k → rel i k := fun h₁ h₂ ↦
    minimalIdempotent_rel_trans' hJ (hp _) h₁ h₂
  let cls : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ rel i j
  let rep : Fin n → Fin n := fun i ↦ (cls i).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    hrel_refl i⟩⟩
  have hrep_rel : ∀ i, rel i (rep i) := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (cls i) _)).2
  have hrep_eq : ∀ {i j}, rel i j → rep i = rep j := fun {i j} hij ↦ by
    have hcls : cls i = cls j := by
      ext k
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hik ↦ hrel_trans (hrel_symm hij) hik, fun hjk ↦ hrel_trans hij hjk⟩
    simp only [rep, hcls]
  have huv_ex : ∀ i : Fin n, ∃ u v : A,
      p i * u = u ∧ u * p (rep i) = u ∧ p (rep i) * v = v ∧ v * p i = v ∧
      v * u = p (rep i) ∧ u * v = p i := by
    intro i
    obtain ⟨z, hz⟩ := hrep_rel i
    let u : A := p i * z * p (rep i)
    have hu_l : p i * u = u := by simp only [u, ← mul_assoc, (hp i).1]
    have hu_r : u * p (rep i) = u := by simp only [u, mul_assoc, (hp (rep i)).1]
    have hsp := isSemiprimeRing_of_jacobson_eq_bot hJ
    have hne : ∃ w : A, u * w * u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz ((isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hsp) u hall)
    obtain ⟨w, hw⟩ := hne
    have hne' : p (rep i) * (w * p i * z) * p (rep i) ≠ 0 := fun h0 ↦ hw <| by
      calc u * w * u = p i * z * (p (rep i) * (w * p i * z) * p (rep i)) := by
            simp only [u, mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    obtain ⟨c, hc⟩ := (hp (rep i)).2.2 (w * p i * z)
    have hc0 : c ≠ 0 := fun h ↦ hne' (by rw [hc, h, zero_smul])
    let v : A := c⁻¹ • (p (rep i) * w * p i)
    have hv_l : p (rep i) * v = v := by
      simp only [v, mul_smul_comm, ← mul_assoc, (hp (rep i)).1]
    have hv_r : v * p i = v := by
      simp only [v, smul_mul_assoc, mul_assoc, (hp i).1]
    have hvu : v * u = p (rep i) := by
      calc v * u = c⁻¹ • (p (rep i) * (w * p i * z) * p (rep i)) := by
            calc v * u = c⁻¹ • (p (rep i) * w * (p i * p i) * z * p (rep i)) := by
                  simp only [v, u, smul_mul_assoc, mul_assoc]
              _ = c⁻¹ • (p (rep i) * (w * p i * z) * p (rep i)) := by
                  rw [(hp i).1]; simp only [mul_assoc]
        _ = c⁻¹ • (c • p (rep i)) := by rw [hc]
        _ = p (rep i) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have huv : u * v = p i := by
      obtain ⟨d, hd⟩ := (hp i).2.2 (z * p (rep i) * v)
      have huv_eq : u * v = d • p i := by
        calc u * v = p i * (z * p (rep i) * v) * p i := by
              simp only [u, mul_assoc, hv_r]
          _ = d • p i := hd
      have hidem : (u * v) * (u * v) = u * v := by
        calc (u * v) * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
          _ = u * p (rep i) * v := by rw [hvu]
          _ = u * v := by rw [hu_r]
      have hd2 : d * d = d := by
        rw [huv_eq, smul_mul_smul_comm, (hp i).1] at hidem
        have hsub : (d * d - d) • p i = 0 := by rw [sub_smul, hidem, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hp i).2.1)
      have huv_ne : u * v ≠ 0 := fun h0 ↦ (hp (rep i)).2.1 <| by
        calc p (rep i) = (v * u) * (v * u) := by rw [hvu, (hp (rep i)).1]
          _ = v * (u * v) * u := by simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      have hd0 : d ≠ 0 := fun h ↦ huv_ne (by rw [huv_eq, h, zero_smul])
      have hd1 : d = 1 := mul_left_cancel₀ hd0 (by rw [hd2, mul_one])
      rw [huv_eq, hd1, one_smul]
    exact ⟨u, v, hu_l, hu_r, hv_l, hv_r, hvu, huv⟩
  choose u v hu_l hu_r hv_l hv_r hvu huv using huv_ex
  let e : Fin n → Fin n → A := fun i j ↦ if rel i j then u i * v j else 0
  have he_diag : ∀ i, e i i = p i := fun i ↦ by simp only [e, hrel_refl i, ↓reduceIte, huv i]
  have he_left : ∀ i j, p i * e i j = e i j := fun i j ↦ by
    by_cases h : rel i j <;> simp [e, h, ← mul_assoc, hu_l i]
  have he_right : ∀ i j, e i j * p j = e i j := fun i j ↦ by
    by_cases h : rel i j <;> simp [e, h, mul_assoc, hv_r j]
  have he_mul' : ∀ i j k l, e i j * e k l = if j = k ∧ rel i j ∧ rel j l then e i l else 0 := by
    intro i j k l
    by_cases hjk : j = k
    · subst hjk
      by_cases hij : rel i j
      · by_cases hjl : rel j l
        · have hil : rel i l := hrel_trans hij hjl
          simp only [e, hij, hjl, hil, true_and, ↓reduceIte]
          calc u i * v j * (u j * v l) = u i * (v j * u j) * v l := by simp only [mul_assoc]
            _ = u i * p (rep j) * v l := by rw [hvu j]
            _ = u i * p (rep i) * v l := by rw [hrep_eq hij]
            _ = u i * v l := by rw [hu_r i]
        · simp only [e, hjl, and_false, ↓reduceIte, mul_zero]
      · simp only [e, hij, false_and, and_false, ↓reduceIte, zero_mul]
    · simp only [hjk, false_and, ↓reduceIte]
      calc e i j * e k l = (e i j * p j) * (p k * e k l) := by rw [he_right, he_left]
        _ = e i j * (p j * p k) * e k l := by simp only [mul_assoc]
        _ = 0 := by rw [horth j k hjk, mul_zero, zero_mul]
  have he_ne : ∀ {i j}, rel i j → e i j ≠ 0 := fun {i j} hij h0 ↦ (hp j).2.1 <| by
    have h := he_mul' j i i j
    simp only [hrel_symm hij, hij, true_and, ↓reduceIte, he_diag j] at h
    rw [h0, mul_zero] at h
    exact h.symm
  have hcoord : ∀ (w : hP.Corner) (i j : Fin n),
      ∃ c : ℂ, p i * w.val * p j = c • e i j ∧ (¬rel i j → c = 0) := by
    intro w i j
    by_cases hij : rel i j
    · obtain ⟨c, hc⟩ := (hp (rep i)).2.2 (v i * w.val * u j)
      refine ⟨c, ?_, fun h ↦ absurd hij h⟩
      have hvwu : v i * w.val * u j = c • p (rep i) := by
        calc v i * w.val * u j = p (rep i) * (v i * w.val * u j) * p (rep i) := by
              rw [← mul_assoc (p (rep i)), ← mul_assoc (p (rep i)), hv_l i,
                mul_assoc _ (u j), hrep_eq hij, hu_r j]
          _ = c • p (rep i) := hc
      calc p i * w.val * p j = (u i * v i) * w.val * (u j * v j) := by rw [huv i, huv j]
        _ = u i * (v i * w.val * u j) * v j := by simp only [mul_assoc]
        _ = u i * (c • p (rep i)) * v j := by rw [hvwu]
        _ = c • e i j := by
            rw [mul_smul_comm, smul_mul_assoc, hu_r i]; simp only [e, hij, ↓reduceIte]
    · refine ⟨0, ?_, fun _ ↦ rfl⟩
      rw [zero_smul]
      by_contra hne
      exact hij ⟨w.val, hne⟩
  let coeff : hP.Corner → Fin n → Fin n → ℂ := fun w i j ↦ Classical.choose (hcoord w i j)
  have hcoeff_eq : ∀ w i j, p i * w.val * p j = coeff w i j • e i j :=
    fun w i j ↦ (Classical.choose_spec (hcoord w i j)).1
  have hcoeff_zero : ∀ w i j, ¬rel i j → coeff w i j = 0 :=
    fun w i j ↦ (Classical.choose_spec (hcoord w i j)).2
  have hcoeff_unique : ∀ (w : hP.Corner) (i j : Fin n) (c : ℂ),
      p i * w.val * p j = c • e i j → (¬rel i j → c = 0) → coeff w i j = c := fun w i j c hc h0 ↦ by
    by_cases hij : rel i j
    · have hsub : (coeff w i j - c) • e i j = 0 := by
        rw [sub_smul, ← hcoeff_eq, hc, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (he_ne hij))
    · rw [hcoeff_zero w i j hij, h0 hij]
  have hrecon : ∀ w : hP.Corner, w.val = ∑ i, ∑ j, coeff w i j • e i j := fun w ↦ by
    calc w.val = (∑ i, p i) * w.val * (∑ j, p j) := by
          rw [IsIdempotentElem.mul_corner_val hP w, IsIdempotentElem.corner_val_mul hP w]
      _ = ∑ i, ∑ j, p i * w.val * p j := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i, ∑ j, coeff w i j • e i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcoeff_eq w i j
  let Φ : hP.Corner →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun w ↦ Matrix.of (coeff w)
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply]
        refine hcoeff_unique 1 i j (if i = j then 1 else 0) ?_ fun hnot ↦ ?_
        · rw [IsIdempotentElem.Corner.val_one, mul_sum_orth_idem (fun k ↦ (hp k).1) horth]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, one_smul, he_diag i, (hp i).1]
          · simp only [hij, ↓reduceIte, zero_smul, horth i j hij]
        · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          rintro rfl; exact hnot (hrel_refl i)
      map_mul' := fun w₁ w₂ ↦ by
        ext i k
        simp only [Matrix.of_apply, Matrix.mul_apply]
        refine hcoeff_unique (w₁ * w₂) i k (∑ j, coeff w₁ i j * coeff w₂ j k) ?_ fun hnot ↦ ?_
        · calc p i * (w₁ * w₂).val * p k
              = p i * w₁.val * ((∑ j, p j) * w₂.val * p k) := by
                  rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.mul_corner_val hP w₂]
                  simp only [mul_assoc]
            _ = ∑ j, (p i * w₁.val * p j) * (p j * w₂.val * p k) := by
                  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  calc p i * w₁.val * (p j * w₂.val * p k)
                      = p i * w₁.val * ((p j * p j) * w₂.val * p k) := by rw [(hp j).1]
                    _ = (p i * w₁.val * p j) * (p j * w₂.val * p k) := by simp only [mul_assoc]
            _ = ∑ j, (coeff w₁ i j • e i j) * (coeff w₂ j k • e j k) := by
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_eq, hcoeff_eq]
            _ = (∑ j, coeff w₁ i j * coeff w₂ j k) • e i k := by
                  rw [Finset.sum_smul]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [smul_mul_smul_comm, he_mul']
                  by_cases hij : rel i j
                  · by_cases hjk : rel j k
                    · simp [hij, hjk]
                    · simp [hjk, hcoeff_zero w₂ j k hjk]
                  · simp [hij, hcoeff_zero w₁ i j hij]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : rel i j
          · have hnjk : ¬rel j k := fun hjk ↦ hnot (hrel_trans hij hjk)
            rw [hcoeff_zero w₂ j k hnjk, mul_zero]
          · rw [hcoeff_zero w₁ i j hij, zero_mul]
      map_zero' := by
        ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
        exact hcoeff_unique 0 i j 0 (by simp [IsIdempotentElem.Corner.val_zero]) (fun _ ↦ rfl)
      map_add' := fun w₁ w₂ ↦ by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
        refine hcoeff_unique (w₁ + w₂) i j (coeff w₁ i j + coeff w₂ i j) ?_ fun hnot ↦ by
          rw [hcoeff_zero w₁ i j hnot, hcoeff_zero w₂ i j hnot, add_zero]
        rw [IsIdempotentElem.Corner.val_add, mul_add, add_mul, hcoeff_eq, hcoeff_eq, add_smul]
      commutes' := fun c ↦ by
        ext i j
        simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        refine hcoeff_unique (c • 1) i j (if i = j then c else 0) ?_ fun hnot ↦ ?_
        · rw [IsIdempotentElem.Corner.val_smul, IsIdempotentElem.Corner.val_one, mul_smul_comm,
            smul_mul_assoc, mul_sum_orth_idem (fun k ↦ (hp k).1) horth]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, he_diag i, (hp i).1]
          · simp only [hij, ↓reduceIte, horth i j hij, smul_zero, zero_smul]
        · simp only [ite_eq_right_iff]
          rintro rfl; exact absurd (hrel_refl i) hnot }
  have hΦ_inj : Function.Injective Φ := fun w₁ w₂ h ↦ Subtype.ext <| by
    rw [hrecon w₁, hrecon w₂]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun h i) j
    simp only [Φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply] at hij
    rw [hij]
  refine ⟨Φ, fun w ↦ ?_⟩
  ext z
  simp only [spectrum.mem_iff, not_iff_not]
  constructor
  · intro hu
    have hmap : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - Φ w =
        Φ (algebraMap ℂ hP.Corner z - w) := by rw [map_sub, AlgHom.commutes]
    rw [hmap] at hu
    obtain ⟨U, hU⟩ := hu
    let M : Matrix (Fin n) (Fin n) ℂ := Φ (algebraMap ℂ hP.Corner z - w)
    let N : Matrix (Fin n) (Fin n) ℂ := ↑U⁻¹
    let N' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if rel i j then N i j else 0
    have hM_zero : ∀ i j, ¬rel i j → M i j = 0 := fun i j ↦ hcoeff_zero _ i j
    have hMN : M * N = 1 := by simpa only [M, N, hU] using U.mul_inv
    have hNM : N * M = 1 := by simpa only [M, N, hU] using U.inv_mul
    have hMN' : M * N' = 1 := by
      ext i k
      rw [Matrix.mul_apply]
      by_cases hik : rel i k
      · rw [← congrFun (congrFun hMN i) k, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : rel i j
        · have hjk : rel j k := hrel_trans (hrel_symm hij) hik
          simp [N', hjk]
        · simp [hM_zero i j hij]
      · have hne : i ≠ k := fun h ↦ hik (h ▸ hrel_refl i)
        rw [Matrix.one_apply_ne hne]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : rel i j
        · have hnjk : ¬rel j k := fun hjk ↦ hik (hrel_trans hij hjk)
          simp [N', hnjk]
        · simp [hM_zero i j hij]
    have hN'M : N' * M = 1 := by
      ext i k
      rw [Matrix.mul_apply]
      by_cases hik : rel i k
      · rw [← congrFun (congrFun hNM i) k, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : rel j k
        · have hij : rel i j := hrel_trans hik (hrel_symm hjk)
          simp [N', hij]
        · simp [hM_zero j k hjk]
      · have hne : i ≠ k := fun h ↦ hik (h ▸ hrel_refl i)
        rw [Matrix.one_apply_ne hne]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjk : rel j k
        · have hnij : ¬rel i j := fun hij ↦ hik (hrel_trans hij hjk)
          simp [N', hnij]
        · simp [hM_zero j k hjk]
    let w' : hP.Corner :=
      ⟨∑ i, ∑ j, N' i j • e i j, (Subsemigroup.mem_corner_iff hP).2
        ⟨by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, ← he_left i j, ← mul_assoc,
            sum_orth_idem_mul (fun k ↦ (hp k).1) horth],
         by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, ← he_right i j, mul_assoc,
            mul_sum_orth_idem (fun k ↦ (hp k).1) horth]⟩⟩
    have hΦw' : Φ w' = N' := by
      ext i j
      simp only [Φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
      refine hcoeff_unique w' i j (N' i j) ?_ fun hnot ↦ by simp [N', hnot]
      change p i * (∑ r, ∑ s, N' r s • e r s) * p j = N' i j • e i j
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [mul_smul_comm, smul_mul_assoc, he_left, he_right]
        · intro s _ hsj
          rw [mul_smul_comm, smul_mul_assoc, ← he_right i s, mul_assoc (p i), mul_assoc (e i s),
            horth s j hsj, mul_zero, mul_zero, smul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hri
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, ← he_left r s, ← mul_assoc (p i),
          horth i r hri.symm, zero_mul, zero_mul, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine ⟨⟨algebraMap ℂ hP.Corner z - w, w', ?_, ?_⟩, rfl⟩
    · exact hΦ_inj (by rw [map_mul, map_one, hΦw']; exact hMN')
    · exact hΦ_inj (by rw [map_mul, map_one, hΦw']; exact hN'M)
  · intro hu
    have hmap : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - Φ w =
        Φ (algebraMap ℂ hP.Corner z - w) := by rw [map_sub, AlgHom.commutes]
    rw [hmap]
    exact hu.map Φ

private lemma mem_spectrum_matrix_iff_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) : z ∈ spectrum ℂ M ↔ M.charpoly.IsRoot z := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Polynomial.IsRoot.def, Matrix.charpoly]
  have hmat : (Matrix.charmatrix M).map (Polynomial.evalRingHom z) =
      algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - M := by
    ext i j
    simp only [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.diagonal_apply, Polynomial.coe_evalRingHom, mul_ite, mul_one, mul_zero]
    by_cases hij : i = j <;> simp [hij]
  have hdet : Polynomial.eval z (Matrix.charmatrix M).det =
      ((Matrix.charmatrix M).map (Polynomial.evalRingHom z)).det :=
    RingHom.map_det (Polynomial.evalRingHom z) (Matrix.charmatrix M)
  rw [hdet, hmat]

/-- For every element `a` in the socle of a Jacobson-semisimple complex unital Banach algebra, the
maximal-rank set `maximalRankSet a` is dense in `A`. -/
theorem dense_maximalRankSet (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ TauCeti.socle A A) : Dense (maximalRankSet a) := by
  have hfin : spectralRank a ≠ ⊤ := spectralRank_ne_top_of_mem_socle hJ ha
  set n : ℕ := (spectralRank a).toNat
  have hrank : spectralRank a = (n : ℕ∞) := (ENat.natCast_toNat hfin).symm
  rcases eq_or_ne n 0 with hn0 | _
  · have huniv : maximalRankSet a = Set.univ := by
      ext y
      simp only [mem_maximalRankSet_iff, Set.mem_univ, iff_true, hrank, hn0, Nat.cast_zero]
      exact le_antisymm (by simpa only [hrank, hn0, Nat.cast_zero] using
        encard_spectrum_sdiff_zero_le_spectralRank y a) bot_le
    rw [huniv]; exact dense_univ
  · obtain ⟨x₀, hx₀⟩ := exists_mem_maximalRankSet_of_ne_top hfin
    obtain ⟨f, p, hf_inj, hf0, hf_range, hp_min, hp_orth, _, _, haQ⟩ :=
      exists_riesz_decomp_of_mem_maximalRankSet hJ hrank hx₀
    let P : A := ∑ i, p i
    have hP_idem : IsIdempotentElem P := sum_orth_idem_mul_self (fun i ↦ (hp_min i).1) hp_orth
    have haP : a * P = a := by
      rw [mul_sub, mul_one, sub_eq_zero] at haQ; exact haQ.symm
    obtain ⟨Φ, hΦ_spec⟩ := exists_matrix_embedding_corner hJ hp_min hp_orth hP_idem
    have hspec_eq : ∀ z : A,
        spectrum ℂ (z * a) \ {0} = spectrum ℂ (Φ (hP_idem.compress (z * a))) \ {0} := by
      intro z
      rw [hΦ_spec, spectrum_corner_sdiff_zero, IsIdempotentElem.val_compress]
      have h1 : z * a = (z * a) * P := by rw [mul_assoc, haP]
      have h2 : P * (z * a) = P * (P * (z * a)) := by rw [← mul_assoc P P (z * a), hP_idem.eq]
      calc spectrum ℂ (z * a) \ {0}
          = spectrum ℂ ((z * a) * P) \ {0} := by rw [← h1]
        _ = spectrum ℂ (P * (z * a)) \ {0} := spectrum_mul_comm_sdiff_zero' _ _
        _ = spectrum ℂ (P * (P * (z * a))) \ {0} := by rw [← h2]
        _ = spectrum ℂ ((P * (z * a)) * P) \ {0} := spectrum_mul_comm_sdiff_zero' _ _
        _ = spectrum ℂ (P * (z * a) * P) \ {0} := rfl
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M₀ : Matrix (Fin n) (Fin n) ℂ := Φ (hP_idem.compress (y * a))
    let M₁ : Matrix (Fin n) (Fin n) ℂ := Φ (hP_idem.compress ((x₀ - y) * a))
    let MT : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      Matrix.of fun i j ↦ Polynomial.C (M₀ i j) + Polynomial.C (M₁ i j) * Polynomial.X
    have hMT_eval : ∀ t : ℂ, MT.map (Polynomial.evalRingHom t) =
        Φ (hP_idem.compress ((y + t • (x₀ - y)) * a)) := fun t ↦ by
      rw [add_mul, smul_mul_assoc, IsIdempotentElem.compress_add, IsIdempotentElem.compress_smul,
        map_add, map_smul]
      ext i j
      simp only [Matrix.map_apply, MT, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, M₀, M₁]
      ring
    let Q : Polynomial (Polynomial ℂ) := MT.charpoly
    let D₁ : Polynomial ℂ := MT.det
    let D₂ : Polynomial ℂ := Polynomial.resultant Q (Polynomial.derivative Q) n (n - 1)
    have hD₁_eval : ∀ t : ℂ, D₁.eval t = (MT.map (Polynomial.evalRingHom t)).det := fun t ↦ by
      change (Polynomial.evalRingHom t) MT.det = _
      exact RingHom.map_det (Polynomial.evalRingHom t) MT
    have hD₂_eval : ∀ t : ℂ, D₂.eval t =
        ((MT.map (Polynomial.evalRingHom t)).charpoly.roots.map
          (MT.map (Polynomial.evalRingHom t)).charpoly.derivative.eval).prod := fun t ↦ by
      let Mt := MT.map (Polynomial.evalRingHom t)
      have hQmap : Q.map (Polynomial.evalRingHom t) = Mt.charpoly :=
        (Matrix.charpoly_map MT (Polynomial.evalRingHom t)).symm
      have hQder : (Polynomial.derivative Q).map (Polynomial.evalRingHom t) =
          Mt.charpoly.derivative := by
        rw [← Polynomial.derivative_map, hQmap]
      have hdeg : Mt.charpoly.natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hdeg' : Mt.charpoly.derivative.natDegree ≤ n - 1 := by
        calc Mt.charpoly.derivative.natDegree ≤ Mt.charpoly.natDegree - 1 :=
              Polynomial.natDegree_derivative_le _
          _ = n - 1 := by rw [hdeg]
      have hres := Polynomial.resultant_eq_prod_eval Mt.charpoly Mt.charpoly.derivative (n - 1)
        hdeg' (IsAlgClosed.splits _)
      rw [hdeg, (Matrix.charpoly_monic Mt).leadingCoeff, one_pow, one_mul] at hres
      change (Polynomial.evalRingHom t) (Polynomial.resultant Q (Polynomial.derivative Q) n (n - 1))
        = _
      rw [← Polynomial.resultant_map_map, hQmap, hQder]
      exact hres
    have hM1_eq : MT.map (Polynomial.evalRingHom 1) = Φ (hP_idem.compress (x₀ * a)) := by
      rw [hMT_eval 1, one_smul, add_sub_cancel]
    have hM1_roots_eq : ∀ z : ℂ, z ∈ (MT.map (Polynomial.evalRingHom 1)).charpoly.roots ↔
        z ∈ Set.range f := by
      let M1 := MT.map (Polynomial.evalRingHom 1)
      have hM1_ne : M1.charpoly ≠ 0 := (Matrix.charpoly_monic M1).ne_zero
      have hcard_roots : M1.charpoly.roots.card = n := by
        rw [← (IsAlgClosed.splits M1.charpoly).natDegree_eq_card_roots,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hsub_roots : (Finset.univ.image f).val ⊆ M1.charpoly.roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        obtain ⟨i, _, rfl⟩ := hz
        rw [Polynomial.mem_roots hM1_ne, ← mem_spectrum_matrix_iff_isRoot_charpoly]
        change f i ∈ spectrum ℂ (MT.map (Polynomial.evalRingHom 1))
        rw [hM1_eq]
        have hmem : f i ∈ spectrum ℂ (x₀ * a) \ {0} := hf_range ▸ Set.mem_range_self i
        rw [hspec_eq x₀] at hmem
        exact hmem.1
      have hnodup : (Finset.univ.image f).val.Nodup := (Finset.univ.image f).nodup
      have hle : (Finset.univ.image f).val ≤ M1.charpoly.roots :=
        (Multiset.le_iff_subset hnodup).mpr hsub_roots
      have hcard_img : (Finset.univ.image f).val.card = n := by
        rw [Finset.card_val, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
          Fintype.card_fin]
      have heq_ms : M1.charpoly.roots = (Finset.univ.image f).val :=
        (Multiset.eq_of_le_of_card_le hle (by rw [hcard_roots, hcard_img])).symm
      intro z
      rw [heq_ms, Finset.mem_val, Finset.mem_image]
      simp [Set.mem_range]
    have hD₁_ne : D₁ ≠ 0 := by
      intro h0
      have hdet0 : (MT.map (Polynomial.evalRingHom 1)).det = 0 := by
        rw [← hD₁_eval 1, h0, Polynomial.eval_zero]
      have h0spec : (0 : ℂ) ∈ spectrum ℂ (MT.map (Polynomial.evalRingHom 1)) := by
        rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det,
          hdet0]
        exact not_isUnit_zero
      have h0root : (0 : ℂ) ∈ (MT.map (Polynomial.evalRingHom 1)).charpoly.roots :=
        (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
          ((mem_spectrum_matrix_iff_isRoot_charpoly _ _).mp h0spec)
      obtain ⟨i, hi⟩ := (hM1_roots_eq 0).mp h0root
      exact hf0 i hi
    have hD₂_ne : D₂ ≠ 0 := by
      intro h0
      have hprod0 : ((MT.map (Polynomial.evalRingHom 1)).charpoly.roots.map
          (MT.map (Polynomial.evalRingHom 1)).charpoly.derivative.eval).prod = 0 := by
        rw [← hD₂_eval 1, h0, Polynomial.eval_zero]
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
      obtain ⟨r, hr_mem, hr_deriv⟩ := hprod0
      let P1 := (MT.map (Polynomial.evalRingHom 1)).charpoly
      have hP1_ne : P1 ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have hP1_nodup : P1.roots.Nodup := by
        have hcard_roots : P1.roots.card = n := by
          rw [← (IsAlgClosed.splits P1).natDegree_eq_card_roots,
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hsub : (Finset.univ.image f).val ≤ P1.roots :=
          (Multiset.le_iff_subset (Finset.univ.image f).nodup).mpr fun z hz ↦
            (hM1_roots_eq z).mpr (by
              rw [Finset.mem_val, Finset.mem_image] at hz
              obtain ⟨i, _, rfl⟩ := hz; exact Set.mem_range_self i)
        have heq := Multiset.eq_of_le_of_card_le hsub (by
          rw [hcard_roots, Finset.card_val, Finset.card_image_of_injective _ hf_inj,
            Finset.card_univ, Fintype.card_fin])
        rw [← heq]
        exact (Finset.univ.image f).nodup
      have hcount : P1.roots.count r = 1 := Multiset.count_eq_one_of_mem hP1_nodup hr_mem
      have hmult : P1.rootMultiplicity r = 1 := by rwa [← Polynomial.count_roots]
      have hsep_r : ¬(Polynomial.X - Polynomial.C r) ^ 2 ∣ P1 := by
        rw [← Polynomial.le_rootMultiplicity_iff hP1_ne, hmult]; omega
      have hdvd1 : Polynomial.X - Polynomial.C r ∣ P1 :=
        Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP1_ne).mp hr_mem)
      obtain ⟨g, hg⟩ := hdvd1
      have hg_r : g.eval r = 0 := by
        have hder := congrArg Polynomial.derivative hg
        rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul] at hder
        have hev := congrArg (Polynomial.eval r) hder
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
        rw [hr_deriv] at hev
        exact hev.symm
      obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hg_r
      exact hsep_r ⟨h, by rw [hg, hh, sq, mul_assoc]⟩
    have hD_ne : D₁ * D₂ ≠ 0 := mul_ne_zero hD₁_ne hD₂_ne
    let δ : ℝ := ε / (‖x₀ - y‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hball_inf : (Metric.ball (0 : ℂ) δ).Infinite := by
      have hsub : Complex.ofReal '' Set.Ioo (0 : ℝ) δ ⊆ Metric.ball (0 : ℂ) δ := by
        rintro _ ⟨r, ⟨hr0, hrδ⟩, rfl⟩
        simpa [Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hrδ
      exact ((Set.Ioo_infinite hδ).image (Complex.ofReal_injective.injOn)).mono hsub
    have hroots_fin : {t : ℂ | (D₁ * D₂).IsRoot t}.Finite :=
      Polynomial.finite_setOfPred_isRoot hD_ne
    obtain ⟨t, ht_ball, ht_not_root⟩ := (hball_inf.sdiff hroots_fin).nonempty
    have ht1 : D₁.eval t ≠ 0 := fun h ↦ ht_not_root (by simp [Polynomial.IsRoot, h])
    have ht2 : D₂.eval t ≠ 0 := fun h ↦ ht_not_root (by simp [Polynomial.IsRoot, h])
    let xt : A := y + t • (x₀ - y)
    refine ⟨xt, ?_, ?_⟩
    · rw [mem_maximalRankSet_iff]
      refine le_antisymm (encard_spectrum_sdiff_zero_le_spectralRank xt a) ?_
      let Mt := MT.map (Polynomial.evalRingHom t)
      have hMt_ne : Mt.charpoly ≠ 0 := (Matrix.charpoly_monic Mt).ne_zero
      have hMt_nodup : Mt.charpoly.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro r
        by_cases hr : r ∈ Mt.charpoly.roots
        · have hr_deriv : Mt.charpoly.derivative.eval r ≠ 0 := by
            intro h0
            apply ht2
            rw [hD₂_eval t, Multiset.prod_eq_zero_iff, Multiset.mem_map]
            exact ⟨r, hr, h0⟩
          have hnot2 : ¬(Polynomial.X - Polynomial.C r) ^ 2 ∣ Mt.charpoly := by
            rintro ⟨q, hq⟩
            apply hr_deriv
            have hder := congrArg Polynomial.derivative hq
            rw [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hder
            have hev := congrArg (Polynomial.eval r) hder
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
            exact hev
          rw [← Polynomial.le_rootMultiplicity_iff hMt_ne] at hnot2
          rw [Polynomial.count_roots]
          omega
        · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le 1
      have hroots_sub : (Mt.charpoly.roots.toFinset : Set ℂ) ⊆ spectrum ℂ (xt * a) \ {0} := by
        intro r hr
        rw [Finset.mem_coe, Multiset.mem_toFinset] at hr
        rw [hspec_eq xt, ← hMT_eval t]
        refine ⟨(mem_spectrum_matrix_iff_isRoot_charpoly Mt r).mpr
          ((Polynomial.mem_roots hMt_ne).mp hr), fun h0 ↦ ht1 ?_⟩
        rw [hD₁_eval t]
        have h0spec : (0 : ℂ) ∈ spectrum ℂ Mt :=
          (mem_spectrum_matrix_iff_isRoot_charpoly Mt 0).mpr
            ((Polynomial.mem_roots hMt_ne).mp (h0 ▸ hr))
        rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff,
          Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h0spec
        exact h0spec
      have hcard_finset : Mt.charpoly.roots.toFinset.card = n := by
        rw [Multiset.toFinset_card_of_nodup hMt_nodup,
          ← (IsAlgClosed.splits Mt.charpoly).natDegree_eq_card_roots,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      calc spectralRank a = (n : ℕ∞) := hrank
        _ = (Mt.charpoly.roots.toFinset : Set ℂ).encard := by
              rw [Set.encard_coe_eq_coe_finsetCard, hcard_finset]
        _ ≤ (spectrum ℂ (xt * a) \ {0}).encard := Set.encard_le_encard hroots_sub
    · rw [dist_comm, dist_eq_norm]
      have hsub : xt - y = t • (x₀ - y) := by simp [xt]
      rw [hsub, norm_smul]
      have ht_lt : ‖t‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ht_ball
      calc ‖t‖ * ‖x₀ - y‖ ≤ ‖t‖ * (‖x₀ - y‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
        _ < δ * (‖x₀ - y‖ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)

end Density

/-! ## Section 2: Askes–Brits–Schulz unit-group and unit-pencil rank characterizations -/

section UnitPencil

private lemma exists_iSup_eq_of_ne_top' {ι : Type*} [Nonempty ι] {f : ι → ℕ∞}
    (h : (⨆ i, f i) ≠ ⊤) : ∃ i : ι, f i = ⨆ j, f j := by
  set n : ℕ := (⨆ i, f i).toNat
  have hn : (⨆ i, f i) = (n : ℕ∞) := (ENat.natCast_toNat h).symm
  rw [hn]
  by_cases hn0 : n = 0
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨i₀, le_antisymm ((le_iSup f i₀).trans hn.le) ?_⟩
    rw [hn0, Nat.cast_zero]; exact bot_le
  · have hlt : (((n - 1 : ℕ) : ℕ∞)) < ⨆ i, f i := by
      rw [hn]; exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hlt
    refine ⟨i, le_antisymm ((le_iSup f i).trans hn.le) ?_⟩
    have hsucc : ((n - 1 : ℕ) : ℕ∞) + 1 ≤ f i := Order.add_one_le_of_lt hi
    have h2 : (((n - 1 + 1 : ℕ) : ℕ∞)) = (n : ℕ∞) := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    simpa only [Nat.cast_add, Nat.cast_one] using h2 ▸ hsucc

private lemma isUnit_unit_mul_iff {R : Type*} [Monoid R] (u : Rˣ) (x : R) :
    IsUnit ((u : R) * x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa only [← mul_assoc, u.inv_mul, one_mul] using u⁻¹.isUnit.mul h,
    fun h ↦ u.isUnit.mul h⟩

omit [CompleteSpace A] in
private lemma compress_eq_smul_of_isMinimalIdempotent_of_spectrum_singleton' {p b : A}
    (hp : IsMinimalIdempotent p) {hp' : IsIdempotentElem p} {lam : ℂ}
    (hspec : spectrum ℂ (hp'.compress b) = {lam}) :
    p * b * p = lam • p := by
  obtain ⟨c, hc⟩ := hp.2.2 b
  have hcomp : hp'.compress b = algebraMap ℂ hp'.Corner c :=
    Subtype.ext (by
      simpa only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_algebraMap] using hc)
  have hnt : Nontrivial hp'.Corner := nontrivial_corner_of_ne_zero hp' hp.2.1
  have hsc : spectrum ℂ (algebraMap ℂ hp'.Corner c) = {c} := by
    ext z
    simp only [spectrum.mem_iff, Set.mem_singleton_iff, ← map_sub]
    constructor
    · intro hnot
      by_contra hne
      exact hnot ((IsUnit.mk0 (z - c) (sub_ne_zero.mpr hne)).map (algebraMap ℂ hp'.Corner))
    · rintro rfl
      rw [sub_self, map_zero]
      exact not_isUnit_zero
  rw [hcomp, hsc] at hspec
  have hce : c = lam := Set.singleton_eq_singleton_iff.mp hspec
  rwa [hce] at hc

private lemma isUnit_algebraMap_sub_of_norm_lt {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {z : B} {c : ℂ} (hc : ‖z‖ < ‖c‖) :
    IsUnit (algebraMap ℂ B c - z) := by
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hc; exact not_lt_of_ge (norm_nonneg z) hc
  have hnorm : ‖c⁻¹ • z‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.mpr hc0)).mpr hc
  have hu1 : IsUnit (1 - c⁻¹ • z) := isUnit_one_sub_of_norm_lt_one hnorm
  have hcu : IsUnit (algebraMap ℂ B c) := (IsUnit.mk0 c hc0).map (algebraMap ℂ B)
  have heq : algebraMap ℂ B c - z = algebraMap ℂ B c * (1 - c⁻¹ • z) := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [heq]
  exact hcu.mul hu1

/-- **Unit-group spectral rank formula:** in a Jacobson-semisimple complex unital Banach algebra,
the spectral rank of any element `a` equals the supremum of
`(spectrum ℂ ((u : A) * a) \ {0}).encard` over units `u : Aˣ`. -/
theorem spectralRank_eq_iSup_units (hJ : Ring.jacobson A = ⊥) (a : A) :
    spectralRank a = ⨆ u : Aˣ, (spectrum ℂ ((u : A) * a) \ {0}).encard := by
  refine le_antisymm ?_ (iSup_le fun u ↦ encard_spectrum_sdiff_zero_le_spectralRank (u : A) a)
  set S : ℕ∞ := ⨆ u : Aˣ, (spectrum ℂ ((u : A) * a) \ {0}).encard
  by_cases hStop : S = ⊤
  · rw [hStop]; exact le_top
  set M : ℕ := S.toNat
  have hSM : S = (M : ℕ∞) := (ENat.natCast_toNat hStop).symm
  obtain ⟨u₀, hu₀⟩ := exists_iSup_eq_of_ne_top' hStop
  let b : A := (u₀ : A) * a
  have hcard : (spectrum ℂ b \ {0}).encard = M := hu₀.trans hSM
  obtain ⟨f, hf_inj, hf_range⟩ := exists_inj_range_eq_of_encard_eq' hcard
  have hf0 : ∀ i, f i ≠ 0 := fun i ↦ (hf_range ▸ Set.mem_range_self i).2
  obtain ⟨ρ, hρ, hρ0, hρd⟩ := exists_radius_separating' hf_inj hf0
  have hSC : ∀ i : Fin M,
      ((ContinuousLinearMap.mul ℂ A b).toLinearMap.toPMap ⊤).IsSpectralCycle
        {f i} (circleCycle (f i) ρ) :=
    isSpectralCycle_singleton_circleCycle' hf_range hρ hρ0 hρd
  let p : Fin M → A := fun i ↦ rieszIdempotent b (circleCycle (f i) ρ)
  have hp_idem : ∀ i, IsIdempotentElem (p i) := fun i ↦ isIdempotentElem_rieszIdempotent (hSC i)
  have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ rieszIdempotent_ne_zero (hSC i) (Set.singleton_nonempty _)
  have hp_comm : ∀ i, Commute (p i) b := fun i ↦
    rieszIdempotent_commute (by rw [← resolventSet_mulLeftPMap]; exact (hSC i).isIn_resolventSet)
  have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij ↦
    rieszIdempotent_mul_eq_zero (hSC i) (hSC j)
      (Set.disjoint_singleton.mpr fun heq ↦ hij (hf_inj heq))
  have hp_spec : ∀ i, spectrum ℂ ((hp_idem i).compress b) = {f i} := fun i ↦
    spectrum_compress_rieszIdempotent (hSC i)
  have hp_min : ∀ i, IsMinimalIdempotent (p i) := by
    intro i₀
    have h0not : (0 : ℂ) ∉ spectrum ℂ ((hp_idem i₀).compress b) := by
      rw [hp_spec i₀, Set.mem_singleton_iff]; exact (hf0 i₀).symm
    rw [spectrum.notMem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h0not
    obtain ⟨b₀u, hb₀u⟩ := h0not
    have hb₀_inv : (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * b = p i₀ := by
      have h1 := congrArg Subtype.val b₀u.inv_mul
      rw [IsIdempotentElem.Corner.val_mul, hb₀u, IsIdempotentElem.val_compress,
        IsIdempotentElem.Corner.val_one] at h1
      calc (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * b
          = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * p i₀ * b := by
              rw [(hp_idem i₀).corner_val_mul]
        _ = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * ((p i₀ * p i₀) * b) := by
              rw [(hp_idem i₀).eq, mul_assoc]
        _ = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * (p i₀ * b * p i₀) := by
              congr 1
              calc p i₀ * p i₀ * b = p i₀ * (p i₀ * b) := mul_assoc _ _ _
                _ = p i₀ * (b * p i₀) := by rw [(hp_comm i₀).eq]
                _ = p i₀ * b * p i₀ := (mul_assoc _ _ _).symm
        _ = p i₀ := h1
    have hsub : ∀ z : (hp_idem i₀).Corner, (spectrum ℂ z).Subsingleton := by
      intro z α hα β hβ
      by_contra hαβ
      let c : ℂ := ((‖z‖ + 1 : ℝ) : ℂ)
      have hc_res : IsUnit (algebraMap ℂ (hp_idem i₀).Corner c - z) :=
        isUnit_algebraMap_sub_of_norm_lt (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
      let w : (hp_idem i₀).Corner := algebraMap ℂ (hp_idem i₀).Corner c - z
      have hw_unit : IsUnit w := hc_res
      have hαw : c - α ∈ spectrum ℂ w := by
        rw [spectrum.mem_iff]; intro hu
        apply hα
        change IsUnit (algebraMap ℂ (hp_idem i₀).Corner α - z)
        have heq : algebraMap ℂ (hp_idem i₀).Corner α - z =
            -(algebraMap ℂ (hp_idem i₀).Corner (c - α) - w) := by
          simp only [w, map_sub]; abel
        rw [heq]; exact hu.neg
      have hβw : c - β ∈ spectrum ℂ w := by
        rw [spectrum.mem_iff]; intro hu
        apply hβ
        change IsUnit (algebraMap ℂ (hp_idem i₀).Corner β - z)
        have heq : algebraMap ℂ (hp_idem i₀).Corner β - z =
            -(algebraMap ℂ (hp_idem i₀).Corner (c - β) - w) := by
          simp only [w, map_sub]; abel
        rw [heq]; exact hu.neg
      have hαw0 : c - α ≠ 0 := fun h ↦ by
        have hca : c = α := sub_eq_zero.mp h
        exact hα (hca ▸ hc_res)
      have hβw0 : c - β ≠ 0 := fun h ↦ by
        have hcb : c = β := sub_eq_zero.mp h
        exact hβ (hcb ▸ hc_res)
      have hαβw : c - α ≠ c - β := fun h ↦ hαβ (sub_right_inj.mp h)
      let S' : Set ℂ := (spectrum ℂ b \ {0}) \ {f i₀}
      let F : Set ℂ := insert 0 S'
      have hF_fin : F.Finite := ((Set.finite_of_encard_eq_coe hcard).sdiff).insert 0
      let bad : Set ℂ := insert 0 (((fun q ↦ q / (c - α)) '' F) ∪ ((fun q ↦ q / (c - β)) '' F))
      have hbad_fin : bad.Finite := ((hF_fin.image _).union (hF_fin.image _)).insert 0
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      have ht0 : t ≠ 0 := fun h ↦ ht.2 (h ▸ Set.mem_insert 0 _)
      have htαF : t * (c - α) ∉ F := fun h ↦
        ht.2 (Set.mem_insert_of_mem 0 (Or.inl ⟨t * (c - α), h, mul_div_cancel_right₀ t hαw0⟩))
      have htβF : t * (c - β) ∉ F := fun h ↦
        ht.2 (Set.mem_insert_of_mem 0 (Or.inr ⟨t * (c - β), h, mul_div_cancel_right₀ t hβw0⟩))
      let g : A := (1 - p i₀) + ((t • w) * (↑b₀u⁻¹ : (hp_idem i₀).Corner)).val
      have hg_comm : Commute (p i₀) g := by
        change p i₀ * g = g * p i₀
        have h1 : p i₀ * (1 - p i₀) = 0 := by rw [mul_sub, mul_one, (hp_idem i₀).eq, sub_self]
        have h2 : (1 - p i₀) * p i₀ = 0 := by rw [sub_mul, one_mul, (hp_idem i₀).eq, sub_self]
        simp only [g, mul_add, add_mul, h1, h2, zero_add,
          (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
      have hg_unit : IsUnit g := by
        rw [isUnit_iff_compress_of_commute (hp_idem i₀) hg_comm]
        constructor
        · have hc1 : (hp_idem i₀).compress g = (t • w) * (↑b₀u⁻¹ : (hp_idem i₀).Corner) :=
            Subtype.ext <| by
              have h1 : p i₀ * (1 - p i₀) = 0 := by
                rw [mul_sub, mul_one, (hp_idem i₀).eq, sub_self]
              simp only [IsIdempotentElem.val_compress, g, mul_add, h1, zero_add,
                (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
          rw [hc1]
          have htw : IsUnit (t • w) := by
            rw [Algebra.smul_def]
            exact ((IsUnit.mk0 t ht0).map (algebraMap ℂ (hp_idem i₀).Corner)).mul hw_unit
          exact htw.mul b₀u⁻¹.isUnit
        · have hc2 : (hp_idem i₀).one_sub.compress g = 1 := Subtype.ext <| by
            have h2 : (1 - p i₀) * ((t • w) * (↑b₀u⁻¹ : (hp_idem i₀).Corner)).val = 0 := by
              rw [sub_mul, one_mul, (hp_idem i₀).mul_corner_val, sub_self]
            simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one, g, mul_add,
              h2, add_zero, (hp_idem i₀).one_sub.eq]
          rw [hc2]; exact isUnit_one
      obtain ⟨gu, hgu⟩ := hg_unit
      have hgb : g * b = (1 - p i₀) * b + (t • w).val := by
        simp only [g, add_mul, IsIdempotentElem.Corner.val_mul, mul_assoc, hb₀_inv,
          (hp_idem i₀).corner_val_mul]
      have hgb_comm : Commute (p i₀) (g * b) := by
        change p i₀ * (g * b) = (g * b) * p i₀
        have h1 : p i₀ * ((1 - p i₀) * b) = 0 := by
          rw [← mul_assoc, mul_sub, mul_one, (hp_idem i₀).eq, sub_self, zero_mul]
        have h2 : (1 - p i₀) * b * p i₀ = 0 := by
          rw [mul_assoc, ← (hp_comm i₀).eq, ← mul_assoc, sub_mul, one_mul, (hp_idem i₀).eq,
            sub_self, zero_mul]
        rw [hgb, mul_add, add_mul, h1, h2, zero_add, zero_add,
          (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
      have hcomp1 : (hp_idem i₀).compress (g * b) = t • w := Subtype.ext <| by
        have h1 : p i₀ * ((1 - p i₀) * b) = 0 := by
          rw [← mul_assoc, mul_sub, mul_one, (hp_idem i₀).eq, sub_self, zero_mul]
        rw [IsIdempotentElem.val_compress, hgb, mul_add, add_mul, h1, zero_mul, zero_add,
          (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
      have hcomp2 : (hp_idem i₀).one_sub.compress (g * b) =
          (hp_idem i₀).one_sub.compress b := Subtype.ext <| by
        have h2 : (1 - p i₀) * (t • w).val = 0 := by
          rw [sub_mul, one_mul, (hp_idem i₀).mul_corner_val, sub_self]
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, hgb, mul_add, add_mul, h2,
          zero_mul, add_zero, ← mul_assoc, (hp_idem i₀).one_sub.eq]
      have hspec_gb : spectrum ℂ (g * b) = spectrum ℂ (t • w) ∪ (spectrum ℂ b \ {f i₀}) := by
        rw [spectrum_eq_union_compress_of_commute (hp_idem i₀) hgb_comm, hcomp1, hcomp2,
          spectrum_compress_one_sub_rieszIdempotent (hSC i₀)]
      have hsmul_spec : ∀ μ ∈ spectrum ℂ w, t * μ ∈ spectrum ℂ (t • w) := fun μ hμ ↦ by
        rw [spectrum.mem_iff] at hμ ⊢
        intro hu
        apply hμ
        have heq : algebraMap ℂ (hp_idem i₀).Corner (t * μ) - t • w =
            algebraMap ℂ (hp_idem i₀).Corner t * (algebraMap ℂ (hp_idem i₀).Corner μ - w) := by
          rw [mul_sub, ← map_mul, ← Algebra.smul_def]
        rw [heq] at hu
        obtain ⟨tu, htu⟩ := (IsUnit.mk0 t ht0).map (algebraMap ℂ (hp_idem i₀).Corner)
        rw [← htu] at hu
        exact (isUnit_unit_mul_iff tu _).mp hu
      have hsub_set : insert (t * (c - α)) (insert (t * (c - β)) S') ⊆
          spectrum ℂ ((↑(gu * u₀) : A) * a) \ {0} := by
        intro q hq
        change q ∈ spectrum ℂ ((gu : A) * (u₀ : A) * a) \ {0}
        rw [mul_assoc, hgu, hspec_gb]
        rcases hq with rfl | rfl | hq'
        · exact ⟨Or.inl (hsmul_spec _ hαw), fun h0 ↦ htαF (h0 ▸ Set.mem_insert 0 S')⟩
        · exact ⟨Or.inl (hsmul_spec _ hβw), fun h0 ↦ htβF (h0 ▸ Set.mem_insert 0 S')⟩
        · exact ⟨Or.inr ⟨hq'.1.1, hq'.2⟩, hq'.1.2⟩
      have hS'_card : S'.encard + 1 = M := by
        have hmem : f i₀ ∈ spectrum ℂ b \ {0} := hf_range ▸ Set.mem_range_self i₀
        have := Set.encard_sdiff_singleton_add_one hmem
        rwa [hcard] at this
      have htα_not : t * (c - α) ∉ S' := fun h ↦ htαF (Set.mem_insert_of_mem 0 h)
      have htβ_not : t * (c - β) ∉ S' := fun h ↦ htβF (Set.mem_insert_of_mem 0 h)
      have hne_ab : t * (c - α) ≠ t * (c - β) := fun h ↦ hαβw (mul_left_cancel₀ ht0 h)
      have hle : ((M + 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by
        calc ((M + 1 : ℕ) : ℕ∞) = (M : ℕ∞) + 1 := by push_cast; rfl
          _ = S'.encard + 1 + 1 := by rw [hS'_card]
          _ = (insert (t * (c - α)) (insert (t * (c - β)) S')).encard := by
                rw [Set.encard_insert_of_notMem (by simp [hne_ab, htα_not]),
                  Set.encard_insert_of_notMem htβ_not]
          _ ≤ (spectrum ℂ ((↑(gu * u₀) : A) * a) \ {0}).encard := Set.encard_le_encard hsub_set
          _ ≤ S := le_iSup (fun u : Aˣ ↦ (spectrum ℂ ((u : A) * a) \ {0}).encard) (gu * u₀)
          _ = (M : ℕ∞) := hSM
      exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self M)
    refine ⟨(hp_idem i₀).eq, hp_ne i₀, fun z ↦ ?_⟩
    obtain ⟨c, hc⟩ := eq_smul_one_of_forall_subsingleton_spectrum
      (jacobson_corner_eq_bot (hp_idem i₀) hJ) hsub ((hp_idem i₀).compress z)
    refine ⟨c, ?_⟩
    simpa only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one] using congrArg Subtype.val hc
  have hp_val : ∀ i, p i * b * p i = f i • p i := fun i ↦
    compress_eq_smul_of_isMinimalIdempotent_of_spectrum_singleton' (hp_min i) (hp_spec i)
  let P : A := ∑ i, p i
  have hP_idem : IsIdempotentElem P :=
    sum_orth_idem_mul_self (fun i ↦ (hp_idem i).eq) hp_orth
  have hP_comm : Commute P b := Commute.sum_left _ _ _ fun i _ ↦ hp_comm i
  have hQ_idem : IsIdempotentElem (1 - P) := hP_idem.one_sub
  have hPb : P * b = ∑ i, f i • p i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc p i * b = p i * p i * b := by rw [(hp_idem i).eq]
      _ = p i * (p i * b) := mul_assoc _ _ _
      _ = p i * (b * p i) := by rw [(hp_comm i).eq]
      _ = p i * b * p i := (mul_assoc _ _ _).symm
      _ = f i • p i := hp_val i
  have hQb_zero : hQ_idem.compress b = 0 := by
    by_contra hne0
    have hnotJ : hQ_idem.compress b ∉ Ring.jacobson hQ_idem.Corner := by
      rw [jacobson_corner_eq_bot hQ_idem hJ, Submodule.mem_bot]; exact hne0
    rw [mem_jacobson_iff_forall_isUnit_add] at hnotJ
    push Not at hnotJ
    obtain ⟨y, hy_unit, hnot_unit⟩ := hnotJ
    obtain ⟨yu, hyu⟩ := hy_unit
    have hneg1 : (-1 : ℂ) ∈ spectrum ℂ ((↑yu⁻¹ : hQ_idem.Corner) * hQ_idem.compress b) := by
      rw [spectrum.mem_iff]
      intro hu
      apply hnot_unit
      have heq : algebraMap ℂ hQ_idem.Corner (-1) -
          (↑yu⁻¹ : hQ_idem.Corner) * hQ_idem.compress b =
          (↑(-yu⁻¹) : hQ_idem.Corner) * (hQ_idem.compress b + y) := by
        rw [Units.val_neg, map_neg, map_one, neg_mul, mul_add, ← hyu, yu.inv_mul, add_comm]
        abel
      rw [heq] at hu
      exact (isUnit_unit_mul_iff (-yu⁻¹) _).mp hu
    let bad : Set ℂ := insert 0 (Set.range fun i : Fin M ↦ (-1 : ℂ) / f i)
    have hbad_fin : bad.Finite := (Set.finite_range _).insert 0
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have ht0 : t ≠ 0 := fun h ↦ ht.2 (h ▸ Set.mem_insert 0 _)
    have htf_ne : ∀ i, t * f i ≠ -1 := fun i heq ↦
      ht.2 (Set.mem_insert_of_mem 0 ⟨i, ((eq_div_iff (hf0 i)).mpr heq).symm⟩)
    let g : A := t • P + (↑yu⁻¹ : hQ_idem.Corner).val
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP_idem.eq, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP_idem.eq, sub_self]
    have hP_y : P * (↑yu⁻¹ : hQ_idem.Corner).val = 0 := by
      rw [← hQ_idem.mul_corner_val (↑yu⁻¹), ← mul_assoc, hPQ, zero_mul]
    have hy_P : (↑yu⁻¹ : hQ_idem.Corner).val * P = 0 := by
      rw [← hQ_idem.corner_val_mul (↑yu⁻¹), mul_assoc, hQP, mul_zero]
    have hg_comm : Commute P g := by
      change P * g = g * P
      simp only [g, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hP_idem.eq, hP_y, hy_P]
    have hg_unit : IsUnit g := by
      rw [isUnit_iff_compress_of_commute hP_idem hg_comm]
      constructor
      · have hc1 : hP_idem.compress g = algebraMap ℂ hP_idem.Corner t := Subtype.ext <| by
          simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_algebraMap, g,
            mul_add, mul_smul_comm, smul_mul_assoc, hP_idem.eq, hP_y, add_zero]
        rw [hc1]; exact (IsUnit.mk0 t ht0).map (algebraMap ℂ hP_idem.Corner)
      · have hc2 : hQ_idem.compress g = ↑yu⁻¹ := Subtype.ext <| by
          simp only [IsIdempotentElem.val_compress, g, mul_add, mul_smul_comm, hQP, smul_zero,
            zero_add, hQ_idem.mul_corner_val, hQ_idem.corner_val_mul]
        rw [hc2]; exact yu⁻¹.isUnit
    obtain ⟨gu, hgu⟩ := hg_unit
    have hgb_comm : Commute P (g * b) := hg_comm.mul_right hP_comm
    have hcompQ : hQ_idem.compress (g * b) =
        (↑yu⁻¹ : hQ_idem.Corner) * hQ_idem.compress b := Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul,
        IsIdempotentElem.val_compress]
      have hQ_gb : (1 - P) * (g * b) = (↑yu⁻¹ : hQ_idem.Corner).val * b := by
        calc (1 - P) * (g * b)
            = (1 - P) * (t • (P * b) + (↑yu⁻¹ : hQ_idem.Corner).val * b) := by
                simp only [g, add_mul, smul_mul_assoc]
          _ = t • (((1 - P) * P) * b) + ((1 - P) * (↑yu⁻¹ : hQ_idem.Corner).val) * b := by
                rw [mul_add, mul_smul_comm, ← mul_assoc (1 - P) P b, ← mul_assoc (1 - P) _ b]
          _ = (↑yu⁻¹ : hQ_idem.Corner).val * b := by
                rw [hQP, zero_mul, smul_zero, zero_add, hQ_idem.mul_corner_val]
      calc (1 - P) * (g * b) * (1 - P)
          = (↑yu⁻¹ : hQ_idem.Corner).val * b * (1 - P) := by rw [hQ_gb]
        _ = ((↑yu⁻¹ : hQ_idem.Corner).val * (1 - P)) * b * (1 - P) := by
              rw [hQ_idem.corner_val_mul]
        _ = (↑yu⁻¹ : hQ_idem.Corner).val * ((1 - P) * b * (1 - P)) := by simp only [mul_assoc]
    have hspec_gb : spectrum ℂ (g * b) =
        spectrum ℂ (hP_idem.compress (g * b)) ∪ spectrum ℂ (hQ_idem.compress (g * b)) :=
      spectrum_eq_union_compress_of_commute hP_idem hgb_comm
    have htf_gb : ∀ i, t * f i ∈ spectrum ℂ (g * b) := fun i ↦ by
      refine mem_spectrum_of_mul_sub_eq_zero (hp_ne i) ?_
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have hpi : p i * (g * b) = (t * f i) • p i := by
        have hPgb : P * (g * b) = ∑ j, (t * f j) • p j := by
          calc P * (g * b) = t • (P * P * b) + (P * (↑yu⁻¹ : hQ_idem.Corner).val) * b := by
                simp only [g, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
            _ = t • (P * b) := by rw [hP_idem.eq, hP_y, zero_mul, add_zero]
            _ = ∑ j, (t * f j) • p j := by
                rw [hPb, Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ (mul_smul t (f j) (p j)).symm
        calc p i * (g * b) = (p i * P) * (g * b) := by
              rw [mul_sum_orth_idem (fun i ↦ (hp_idem i).eq) hp_orth]
          _ = p i * (P * (g * b)) := mul_assoc _ _ _
          _ = p i * ∑ j, (t * f j) • p j := by rw [hPgb]
          _ = (t * f i) • p i := by
              rw [Finset.mul_sum, Finset.sum_eq_single i]
              · rw [mul_smul_comm, (hp_idem i).eq]
              · intro j _ hji; rw [mul_smul_comm, hp_orth i j hji.symm, smul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hpi, sub_self]
    have hsub_set : insert (-1 : ℂ) (Set.range fun i : Fin M ↦ t * f i) ⊆
        spectrum ℂ ((↑(gu * u₀) : A) * a) \ {0} := by
      rintro q (rfl | ⟨i, rfl⟩)
      · change (-1 : ℂ) ∈ spectrum ℂ ((gu : A) * (u₀ : A) * a) \ {0}
        rw [mul_assoc, hgu, hspec_gb, hcompQ]
        exact ⟨Or.inr hneg1, neg_ne_zero.mpr one_ne_zero⟩
      · change t * f i ∈ spectrum ℂ ((gu : A) * (u₀ : A) * a) \ {0}
        rw [mul_assoc, hgu]
        exact ⟨htf_gb i, mul_ne_zero ht0 (hf0 i)⟩
    have htf_inj : Function.Injective (fun i : Fin M ↦ t * f i) :=
      fun i j h ↦ hf_inj (mul_left_cancel₀ ht0 h)
    have hnot_mem : (-1 : ℂ) ∉ Set.range (fun i : Fin M ↦ t * f i) := by
      rintro ⟨i, hi⟩; exact htf_ne i hi
    have hle : ((M + 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by
      calc ((M + 1 : ℕ) : ℕ∞) = (M : ℕ∞) + 1 := by push_cast; rfl
        _ = (Set.range fun i : Fin M ↦ t * f i).encard + 1 := by
              rw [htf_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        _ = (insert (-1 : ℂ) (Set.range fun i : Fin M ↦ t * f i)).encard :=
              (Set.encard_insert_of_notMem hnot_mem).symm
        _ ≤ (spectrum ℂ ((↑(gu * u₀) : A) * a) \ {0}).encard := Set.encard_le_encard hsub_set
        _ ≤ S := le_iSup (fun u : Aˣ ↦ (spectrum ℂ ((u : A) * a) \ {0}).encard) (gu * u₀)
        _ = (M : ℕ∞) := hSM
    exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self M)
  have hbQ0 : b * (1 - P) = 0 := by
    have h := congrArg Subtype.val hQb_zero
    rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero] at h
    have hQ_comm : Commute (1 - P) b := (Commute.one_left b).sub_left hP_comm
    calc b * (1 - P) = b * ((1 - P) * (1 - P)) := by rw [hQ_idem.eq]
      _ = (1 - P) * b * (1 - P) := by rw [← mul_assoc, ← hQ_comm.eq]
      _ = 0 := h
  have ha_eq : a = ∑ i : Fin M, ((↑u₀⁻¹ : A) * b) * p i := by
    have hbP : b = b * P := by rw [mul_sub, mul_one, sub_eq_zero] at hbQ0; exact hbQ0
    calc a = (↑u₀⁻¹ : A) * b := by simp only [b, ← mul_assoc, u₀.inv_mul, one_mul]
      _ = (↑u₀⁻¹ : A) * (b * ∑ i, p i) := by rw [← hbP]
      _ = ∑ i, ((↑u₀⁻¹ : A) * b) * p i := by rw [← mul_assoc, Finset.mul_sum]
  rw [ha_eq, hSM]
  exact spectralRank_sum_le_of_mul_right_isMinimalIdempotent hJ hp_min
    (fun i ↦ by rw [mul_assoc, (hp_idem i).eq])

private lemma not_isUnit_add_smul_iff {R : Type*} [Ring R] [Algebra ℂ R] {a : R} (y : Rˣ) {t : ℂ}
    (ht : t ≠ 0) :
    ¬IsUnit ((y : R) + t • a) ↔ -t⁻¹ ∈ spectrum ℂ ((↑y⁻¹ : R) * a) := by
  rw [spectrum.mem_iff, not_iff_not]
  have heq : (y : R) + t • a =
      (y : R) * (algebraMap ℂ R (-t) * (algebraMap ℂ R (-t⁻¹) - (↑y⁻¹ : R) * a)) := by
    calc (y : R) + t • a
        = (y : R) * (1 + t • ((↑y⁻¹ : R) * a)) := by
            rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, y.mul_inv, one_mul]
      _ = (y : R) * (algebraMap ℂ R (-t) * (algebraMap ℂ R (-t⁻¹) - (↑y⁻¹ : R) * a)) := by
            congr 1
            rw [mul_sub, ← map_mul, neg_mul_neg, mul_inv_cancel₀ ht, map_one, ← Algebra.smul_def,
              neg_smul, sub_neg_eq_add]
  rw [heq]
  obtain ⟨tu, htu⟩ := (IsUnit.mk0 (-t) (neg_ne_zero.mpr ht)).map (algebraMap ℂ R)
  rw [← htu, isUnit_unit_mul_iff y, isUnit_unit_mul_iff tu]

/-- Universal upper bound in the unit-pencil rank formula: for every `a : R` in a unital
`ℂ`-algebra and `K ⊆ ℂ`, the supremum of `{t ∈ K | ¬IsUnit ((y : R) + t • a)}.encard` over units
`y : Rˣ` is at most `spectralRank a`. -/
theorem iSup_encard_not_isUnit_add_le_spectralRank {R : Type*} [Ring R] [Algebra ℂ R]
    (a : R) (K : Set ℂ) :
    (⨆ y : Rˣ, {t ∈ K | ¬IsUnit ((y : R) + t • a)}.encard) ≤ spectralRank a := by
  refine iSup_le fun y ↦ ?_
  have hinj : Set.InjOn (fun t : ℂ ↦ -t⁻¹) {t ∈ K | ¬IsUnit ((y : R) + t • a)} :=
    fun _ _ _ _ h ↦ inv_injective (neg_inj.mp h)
  have himg : (fun t : ℂ ↦ -t⁻¹) '' {t ∈ K | ¬IsUnit ((y : R) + t • a)} ⊆
      spectrum ℂ ((↑y⁻¹ : R) * a) \ {0} := by
    rintro _ ⟨t, ⟨_, hnot⟩, rfl⟩
    have ht0 : t ≠ 0 := fun h ↦ hnot (by rw [h, zero_smul, add_zero]; exact y.isUnit)
    exact ⟨(not_isUnit_add_smul_iff y ht0).mp hnot, neg_ne_zero.mpr (inv_ne_zero ht0)⟩
  calc {t ∈ K | ¬IsUnit ((y : R) + t • a)}.encard
      = ((fun t : ℂ ↦ -t⁻¹) '' {t ∈ K | ¬IsUnit ((y : R) + t • a)}).encard :=
          (hinj.encard_image).symm
    _ ≤ (spectrum ℂ ((↑y⁻¹ : R) * a) \ {0}).encard := Set.encard_le_encard himg
    _ ≤ spectralRank a := encard_spectrum_sdiff_zero_le_spectralRank (↑y⁻¹ : R) a

omit [CompleteSpace A] in
private lemma commute_self_aeval (b : A) (P : Polynomial ℂ) :
    Commute b (Polynomial.aeval b P) := by
  induction P using Polynomial.induction_on with
  | C r =>
      rw [Polynomial.aeval_C]
      exact (Algebra.commutes r b).symm
  | add p q hp hq =>
      rw [map_add]
      exact hp.add_right hq
  | monomial n r _ =>
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      exact Commute.mul_right (Algebra.commutes r b).symm (Commute.pow_right rfl (n + 1))

private lemma exp_aeval_mul_mem_spectrum {b : A} (R : Polynomial ℂ) {μ₀ : ℂ}
    (hμ : μ₀ ∈ spectrum ℂ b) :
    Complex.exp (R.eval μ₀) * μ₀ ∈ spectrum ℂ (NormedSpace.exp (Polynomial.aeval b R) * b) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let c : ℂ := R.eval μ₀
  let u : A := algebraMap ℂ A c
  let w : A := Polynomial.aeval b R - u
  have huw : Commute u w := Algebra.commutes c w
  have hexp_split : NormedSpace.exp (Polynomial.aeval b R) =
      Complex.exp c • NormedSpace.exp w := by
    have hsum : Polynomial.aeval b R = u + w := by simp [w]
    rw [hsum, NormedSpace.exp_add_of_commute huw]
    have hexp_u : NormedSpace.exp u = algebraMap ℂ A (Complex.exp c) := by
      simpa only [Complex.exp_eq_exp_ℂ] using
        (NormedSpace.map_exp (algebraMap ℂ A) (continuous_algebraMap ℂ A) c).symm
    rw [hexp_u, Algebra.smul_def]
  have htsum : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • w ^ n : A) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) w
  have htsum_shift : Summable fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ • w ^ n : A) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ (‖(1 : A)‖ + 1) * (‖w‖ ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial ‖w‖).mul_left (‖(1 : A)‖ + 1)) fun n ↦ ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hinv : (((n + 1).factorial : ℝ))⁻¹ ≤ (n.factorial : ℝ)⁻¹ := inv_anti₀ hpos hfac
    have hpow : ‖w ^ n‖ ≤ (‖(1 : A)‖ + 1) * ‖w‖ ^ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [pow_zero, mul_one]; linarith
      · calc ‖w ^ n‖ ≤ ‖w‖ ^ n := norm_pow_le' w (Nat.pos_of_ne_zero hn0)
          _ = 1 * ‖w‖ ^ n := (one_mul _).symm
          _ ≤ (‖(1 : A)‖ + 1) * ‖w‖ ^ n :=
              mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (1 : A)]) (by positivity)
    calc (((n + 1).factorial : ℝ))⁻¹ * ‖w ^ n‖
        ≤ (n.factorial : ℝ)⁻¹ * ((‖(1 : A)‖ + 1) * ‖w‖ ^ n) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = (‖(1 : A)‖ + 1) * (‖w‖ ^ n / (n.factorial : ℝ)) := by rw [div_eq_inv_mul]; ring
  let S : A := ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ • w ^ n : A)
  have hexp_w : NormedSpace.exp w = 1 + w * S := by
    have hts : NormedSpace.exp w = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • w ^ n : A) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
    rw [hts, htsum.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    congr 1
    change ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ • w ^ (n + 1)) =
      (ContinuousLinearMap.mul ℂ A w) (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ • w ^ n : A))
    rw [(ContinuousLinearMap.mul ℂ A w).map_tsum htsum_shift]
    refine tsum_congr fun n ↦ ?_
    change ((n + 1).factorial : ℂ)⁻¹ • w ^ (n + 1) = w * (((n + 1).factorial : ℂ)⁻¹ • w ^ n)
    rw [mul_smul_comm, pow_succ']
  have hroot : (R - Polynomial.C c).IsRoot μ₀ := by simp [Polynomial.IsRoot, c]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let q : A := Polynomial.aeval b Q
  have hw_fac : w = (b - algebraMap ℂ A μ₀) * q := by
    have h := congrArg (Polynomial.aeval b) hQ
    simpa only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h
  have hcomm_bw : Commute b w :=
    (commute_self_aeval b R).sub_right (Algebra.commutes c b).symm
  have hcomm_bq : Commute b q := commute_self_aeval b Q
  have hcomm_bS : Commute b S := by
    change (ContinuousLinearMap.mul ℂ A b) (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ • w ^ n : A)) =
      ((ContinuousLinearMap.mul ℂ A).flip b) (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ • w ^ n : A))
    rw [(ContinuousLinearMap.mul ℂ A b).map_tsum htsum_shift,
      ((ContinuousLinearMap.mul ℂ A).flip b).map_tsum htsum_shift]
    refine tsum_congr fun n ↦ ?_
    change b * (((n + 1).factorial : ℂ)⁻¹ • w ^ n) = (((n + 1).factorial : ℂ)⁻¹ • w ^ n) * b
    rw [mul_smul_comm, smul_mul_assoc, (hcomm_bw.pow_right n).eq]
  let C : A := Complex.exp c • (1 + q * S * b)
  have hcomm_C : Commute (algebraMap ℂ A μ₀ - b) C := by
    have hbC : Commute b C :=
      ((Commute.one_right b).add_right ((hcomm_bq.mul_right hcomm_bS).mul_right rfl)).smul_right _
    exact (show Commute (algebraMap ℂ A μ₀) C from Algebra.commutes μ₀ C).sub_left hbC
  have hfac : algebraMap ℂ A (Complex.exp c * μ₀) - NormedSpace.exp (Polynomial.aeval b R) * b =
      (algebraMap ℂ A μ₀ - b) * C := by
    have h1 : (algebraMap ℂ A μ₀ - b) * q = -w := by
      rw [hw_fac, ← neg_sub, neg_mul]
    calc algebraMap ℂ A (Complex.exp c * μ₀) - NormedSpace.exp (Polynomial.aeval b R) * b
        = Complex.exp c • (algebraMap ℂ A μ₀ - (1 + w * S) * b) := by
            rw [hexp_split, hexp_w, Algebra.algebraMap_eq_smul_one, mul_smul,
              smul_mul_assoc, smul_sub, Algebra.algebraMap_eq_smul_one]
      _ = Complex.exp c • ((algebraMap ℂ A μ₀ - b) + (-w) * S * b) := by
            rw [add_mul, one_mul, neg_mul, neg_mul]; congr 1; abel
      _ = Complex.exp c • ((algebraMap ℂ A μ₀ - b) * (1 + q * S * b)) := by
            rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, h1]
      _ = (algebraMap ℂ A μ₀ - b) * C := by rw [mul_smul_comm]
  rw [spectrum.mem_iff] at hμ ⊢
  intro hu
  rw [hfac] at hu
  obtain ⟨U, hU⟩ := hu
  have hleft : C * (↑U⁻¹ : A) * (algebraMap ℂ A μ₀ - b) = 1 := by
    have h1 : (↑U⁻¹ : A) * ((algebraMap ℂ A μ₀ - b) * C) = 1 := by rw [← hU]; exact U.inv_mul
    calc C * (↑U⁻¹ : A) * (algebraMap ℂ A μ₀ - b)
        = (↑U⁻¹ : A) * (U : A) * (C * (↑U⁻¹ : A) * (algebraMap ℂ A μ₀ - b)) := by
            rw [U.inv_mul, one_mul]
      _ = (↑U⁻¹ : A) * (C * (algebraMap ℂ A μ₀ - b)) *
            (C * (↑U⁻¹ : A) * (algebraMap ℂ A μ₀ - b)) := by rw [hU, hcomm_C.eq]
      _ = (↑U⁻¹ : A) * C * (((algebraMap ℂ A μ₀ - b) * C) * (↑U⁻¹ : A)) *
            (algebraMap ℂ A μ₀ - b) := by simp only [mul_assoc]
      _ = (↑U⁻¹ : A) * (C * (algebraMap ℂ A μ₀ - b)) := by
            rw [← hU, U.mul_inv, mul_one, mul_assoc]
      _ = 1 := by rw [← hcomm_C.eq]; exact h1
  exact hμ ⟨⟨algebraMap ℂ A μ₀ - b, C * (↑U⁻¹ : A), by rw [← mul_assoc, ← hU, U.mul_inv], hleft⟩,
    rfl⟩

private lemma le_iSup_encard_not_isUnit_add (hJ : Ring.jacobson A = ⊥) {a : A} {K : Set ℂ} {k : ℕ}
    (hrank : (k : ℕ∞) ≤ spectralRank a) (hK : (k : ℕ∞) ≤ (K \ {0}).encard) :
    (k : ℕ∞) ≤ ⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard := by
  classical
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rcases eq_or_ne k 0 with rfl | hk0
  · exact bot_le
  rw [spectralRank_eq_iSup_units hJ a] at hrank
  have hlt : ((k - 1 : ℕ) : ℕ∞) < ⨆ u : Aˣ, (spectrum ℂ ((u : A) * a) \ {0}).encard :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hk0) one_pos) hrank
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt
  have hx_ge : (k : ℕ∞) ≤ (spectrum ℂ ((x : A) * a) \ {0}).encard := by
    have h1 : ((k - 1 : ℕ) : ℕ∞) + 1 ≤ (spectrum ℂ ((x : A) * a) \ {0}).encard :=
      Order.add_one_le_of_lt hx
    have h2 : (((k - 1 + 1 : ℕ) : ℕ∞)) = (k : ℕ∞) := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    simpa only [Nat.cast_add, Nat.cast_one] using h2 ▸ h1
  obtain ⟨Sμ, hSμ_sub, hSμ_card⟩ := Set.exists_subset_encard_eq hx_ge
  obtain ⟨μ, hμ_inj, hμ_range⟩ := exists_inj_range_eq_of_encard_eq' hSμ_card
  obtain ⟨St, hSt_sub, hSt_card⟩ := Set.exists_subset_encard_eq hK
  obtain ⟨t, ht_inj, ht_range⟩ := exists_inj_range_eq_of_encard_eq' hSt_card
  have hμ_mem : ∀ i : Fin k, μ i ∈ spectrum ℂ ((x : A) * a) \ {0} := fun i ↦
    hSμ_sub (hμ_range ▸ Set.mem_range_self i)
  have ht_mem : ∀ i : Fin k, t i ∈ K \ {0} := fun i ↦
    hSt_sub (ht_range ▸ Set.mem_range_self i)
  let lam : Fin k → ℂ := fun i ↦ -(t i)⁻¹
  have hlam0 : ∀ i, lam i ≠ 0 := fun i ↦ neg_ne_zero.mpr (inv_ne_zero (ht_mem i).2)
  let r : Fin k → ℂ := fun i ↦ Complex.log (lam i / μ i)
  let R : Polynomial ℂ := Lagrange.interpolate Finset.univ μ r
  have hR_eval : ∀ i : Fin k, R.eval (μ i) = r i := fun i ↦
    Lagrange.eval_interpolate_at_node r (hμ_inj.injOn) (Finset.mem_univ i)
  let b : A := (x : A) * a
  let v : A := NormedSpace.exp (Polynomial.aeval b R)
  have hv_unit : IsUnit v := NormedSpace.isUnit_exp (Polynomial.aeval b R)
  obtain ⟨vu, hvu⟩ := hv_unit
  let y : Aˣ := (vu * x)⁻¹
  have hy_sub : Set.range t ⊆ {s ∈ K | ¬IsUnit ((y : A) + s • a)} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨(ht_mem i).1, (not_isUnit_add_smul_iff y (ht_mem i).2).mpr ?_⟩
    have hya : (↑y⁻¹ : A) * a = v * b := by
      simp only [y, inv_inv, Units.val_mul, hvu, b, mul_assoc]
    rw [hya]
    have hval : Complex.exp (R.eval (μ i)) * μ i = -(t i)⁻¹ := by
      rw [hR_eval i]
      dsimp only [r, lam]
      rw [Complex.exp_log (div_ne_zero (hlam0 i) (hμ_mem i).2),
        div_mul_cancel₀ _ (hμ_mem i).2]
    rw [← hval]
    exact exp_aeval_mul_mem_spectrum R (hμ_mem i).1
  calc (k : ℕ∞) = (Set.range t).encard := by
        rw [ht_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ ≤ {s ∈ K | ¬IsUnit ((y : A) + s • a)}.encard := Set.encard_le_encard hy_sub
    _ ≤ ⨆ z : Aˣ, {s ∈ K | ¬IsUnit ((z : A) + s • a)}.encard :=
        le_iSup (fun z : Aˣ ↦ {s ∈ K | ¬IsUnit ((z : A) + s • a)}.encard) y

/-- **Askes–Brits–Schulz unit-pencil rank characterization:** in a Jacobson-semisimple complex
unital Banach algebra, for any `m : ℕ` and any `K ⊆ ℂ` with `m + 1 ≤ (K \ {0}).encard`,
`spectralRank a = m` holds if and only if
`⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard = m`. -/
theorem spectralRank_eq_iff_iSup_isUnit_add (hJ : Ring.jacobson A = ⊥) (a : A) (m : ℕ) {K : Set ℂ}
    (hK : ((m + 1 : ℕ) : ℕ∞) ≤ (K \ {0}).encard) :
    spectralRank a = (m : ℕ∞) ↔
      (⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard) = (m : ℕ∞) := by
  have hub := iSup_encard_not_isUnit_add_le_spectralRank a K
  constructor
  · intro hm
    have hKm : (m : ℕ∞) ≤ (K \ {0}).encard :=
      (ENat.natCast_le_natCast.mpr (Nat.le_succ m)).trans hK
    exact le_antisymm (hub.trans hm.le) (le_iSup_encard_not_isUnit_add hJ hm.ge hKm)
  · intro hL
    have hge : (m : ℕ∞) ≤ spectralRank a := hL ▸ hub
    refine le_antisymm ?_ hge
    by_contra hnot
    push Not at hnot
    have hsucc : ((m + 1 : ℕ) : ℕ∞) ≤ spectralRank a := by
      simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hnot
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
      (le_iSup_encard_not_isUnit_add hJ hsucc hK).trans hL.le
    exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self m)

end UnitPencil

end BanachAlgebra
