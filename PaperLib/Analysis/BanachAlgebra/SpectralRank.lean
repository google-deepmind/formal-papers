/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.RieszIdempotent
public import PaperLib.Analysis.BanachAlgebra.SpectralVariation
public import Mathlib.Data.Set.Card

import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Jacobson.Spectrum

/-!
# Spectral Rank, Maximal-Rank Riesz Decomposition, and Socle Equivalence

This module develops Aupetit–Mouton's spectral rank theory for unital complex Banach algebras:

1. **Spectral rank and maximal finite-rank sets** (`BanachAlgebra.spectralRank`,
   `BanachAlgebra.maximalRankSet`): for an element `a` of a unital `ℂ`-algebra `A`, the spectral
   rank `spectralRank a := ⨆ x : A, (spectrum ℂ (x * a) \ {0}).encard` is submultiplicative under
   left and right multiplication, invariant under unit and nonzero scalar multiplication, and
   vanishes if and only if `a ∈ Ring.jacobson A`.
2. **Riesz decomposition and rank-one elements**: in a Jacobson-semisimple complex unital Banach
   algebra, every `x ∈ maximalRankSet a` for a finite-rank element `a` decomposes `a` into a sum
   against mutually orthogonal minimal Riesz idempotents; rank-one elements coincide with nonzero
   elements `a = a * p` for minimal idempotents `p` (equivalently `a ≠ 0` with `a A a ⊆ ℂ a`), and
   every rank-one element is either a nonzero scalar multiple of a minimal idempotent or a
   difference of two minimal idempotents.
3. **Finite rank equals socle and subadditivity**: in a Jacobson-semisimple complex unital Banach
   algebra, `a ∈ TauCeti.socle A A ↔ spectralRank a ≠ ⊤`, and spectral rank is subadditive
   (`spectralRank (a + b) ≤ spectralRank a + spectralRank b`).

## Main declarations

* `BanachAlgebra.spectralRank`, `BanachAlgebra.spectralRank_def`,
  `BanachAlgebra.encard_spectrum_sdiff_zero_le_spectralRank`,
  `BanachAlgebra.encard_spectrum_self_sdiff_zero_le_spectralRank`,
  `BanachAlgebra.spectralRank_zero`, `BanachAlgebra.spectralRank_mul_left_le`,
  `BanachAlgebra.spectralRank_mul_right_le`, `BanachAlgebra.spectralRank_unit_mul`,
  `BanachAlgebra.spectralRank_mul_unit`, `BanachAlgebra.spectralRank_smul_of_ne_zero`,
  `BanachAlgebra.spectralRank_eq_zero_iff_mem_jacobson`, `BanachAlgebra.spectralRank_eq_zero_iff`.
* `BanachAlgebra.maximalRankSet`, `BanachAlgebra.maximalRankSet_def`,
  `BanachAlgebra.mem_maximalRankSet_iff`, `BanachAlgebra.exists_mem_maximalRankSet_of_ne_top`.
* `BanachAlgebra.spectralRank_le_one_of_mul_right_isMinimalIdempotent`,
  `BanachAlgebra.spectralRank_eq_one_of_isMinimalIdempotent`,
  `BanachAlgebra.exists_riesz_decomp_of_mem_maximalRankSet`,
  `BanachAlgebra.maximalRank_decomp`,
  `BanachAlgebra.exists_isMinimalIdempotent_mul_right_of_spectralRank_eq_one`,
  `BanachAlgebra.spectralRank_eq_one_iff`,
  `BanachAlgebra.spectralRank_eq_one_iff_forall_mul_mul_eq_smul`,
  `BanachAlgebra.exists_sq_eq_smul_of_spectralRank_eq_one`,
  `BanachAlgebra.exists_smul_or_sub_isMinimalIdempotent_of_spectralRank_eq_one`.
* `BanachAlgebra.mem_socle_of_spectralRank_ne_top`,
  `BanachAlgebra.spectralRank_sum_le_of_mul_right_isMinimalIdempotent`,
  `BanachAlgebra.spectralRank_sum_le`, `BanachAlgebra.spectralRank_add_le`,
  `BanachAlgebra.spectralRank_ne_top_of_mem_socle`,
  `BanachAlgebra.mem_socle_iff_spectralRank_ne_top`.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Metric Set Topology TauCeti.Contour

namespace BanachAlgebra

/-! ## Section 1: Spectral rank and maximal finite-rank sets -/

section Basic

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma spectrum_mul_comm_sdiff_zero (a b : A) :
    spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_congr_left_iff]
  intro hz
  have h := spectrum.unit_mem_mul_comm (R := ℂ) (a := a) (b := b) (r := Units.mk0 z hz)
  simpa only [Units.val_mk0] using h

private lemma spectrum_sdiff_zero_subset_singleton_of_mul_self_eq_smul {b : A} {c : ℂ}
    (hb : b * b = c • b) : spectrum ℂ b \ {0} ⊆ {c} := by
  intro z hz
  rw [Set.mem_singleton_iff]
  by_contra hzc
  have hz0 : z ≠ 0 := hz.2
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
  let w : A := z⁻¹ • (1 : A) + (z * (z - c))⁻¹ • b
  have hw1 : (algebraMap ℂ A z - b) * w = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, one_mul, mul_smul_comm, mul_one, mul_smul_comm, hb,
      smul_smul, mul_inv_cancel₀ hz0, one_smul]
    have hcoeff : z * (z * (z - c))⁻¹ - z⁻¹ - (z * (z - c))⁻¹ * c = 0 := by
      field_simp [hz0, hsub]; ring
    calc (1 : A) + (z * (z * (z - c))⁻¹) • b - (z⁻¹ • b + ((z * (z - c))⁻¹ * c) • b)
        = (1 : A) + (z * (z * (z - c))⁻¹ - z⁻¹ - (z * (z - c))⁻¹ * c) • b := by
            rw [sub_smul, sub_smul]; abel
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  have hw2 : w * (algebraMap ℂ A z - b) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc, hb,
      smul_smul, inv_mul_cancel₀ hz0, one_smul]
    have hcoeff : (z * (z - c))⁻¹ * z - z⁻¹ - (z * (z - c))⁻¹ * c = 0 := by
      field_simp [hz0, hsub]; ring
    calc (1 : A) + ((z * (z - c))⁻¹ * z) • b - (z⁻¹ • b + ((z * (z - c))⁻¹ * c) • b)
        = (1 : A) + ((z * (z - c))⁻¹ * z - z⁻¹ - (z * (z - c))⁻¹ * c) • b := by
            rw [sub_smul, sub_smul]; abel
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  exact hz.1 ⟨⟨algebraMap ℂ A z - b, w, hw1, hw2⟩, rfl⟩

private lemma exists_iSup_eq_of_ne_top {ι : Type*} [Nonempty ι] {f : ι → ℕ∞}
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

/-- The **spectral rank** of an element `a` in a unital `ℂ`-algebra `A`, defined as the supremum
of the cardinalities of the nonzero spectra `spectrum ℂ (x * a) \ {0}` as `x` ranges over `A`. -/
noncomputable def spectralRank (a : A) : ℕ∞ :=
  ⨆ x : A, (spectrum ℂ (x * a) \ {0}).encard

/-- Unfolding lemma for `BanachAlgebra.spectralRank`. -/
theorem spectralRank_def (a : A) :
    spectralRank a = ⨆ x : A, (spectrum ℂ (x * a) \ {0}).encard := rfl

theorem encard_spectrum_sdiff_zero_le_spectralRank (x a : A) :
    (spectrum ℂ (x * a) \ {0}).encard ≤ spectralRank a :=
  le_iSup (fun y : A ↦ (spectrum ℂ (y * a) \ {0}).encard) x

theorem encard_spectrum_self_sdiff_zero_le_spectralRank (a : A) :
    (spectrum ℂ a \ {0}).encard ≤ spectralRank a := by
  simpa only [one_mul] using encard_spectrum_sdiff_zero_le_spectralRank (1 : A) a

@[simp]
theorem spectralRank_zero : spectralRank (0 : A) = 0 := by
  rw [spectralRank_def]
  refine le_antisymm (iSup_le fun x ↦ ?_) bot_le
  rw [mul_zero]
  have hempty : spectrum ℂ (0 : A) \ {0} = ∅ := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hz0
    exact hz (show IsUnit (algebraMap ℂ A z - 0) by
      rw [sub_zero]; exact (IsUnit.mk0 z hz0).map (algebraMap ℂ A))
  rw [hempty, Set.encard_empty]

/-- Spectral rank does not increase under left multiplication. -/
theorem spectralRank_mul_left_le (b a : A) : spectralRank (b * a) ≤ spectralRank a :=
  iSup_le fun x ↦ by
    rw [← mul_assoc]
    exact encard_spectrum_sdiff_zero_le_spectralRank (x * b) a

/-- Spectral rank does not increase under right multiplication. -/
theorem spectralRank_mul_right_le (a b : A) : spectralRank (a * b) ≤ spectralRank a :=
  iSup_le fun x ↦ by
    rw [← mul_assoc, spectrum_mul_comm_sdiff_zero, ← mul_assoc]
    exact encard_spectrum_sdiff_zero_le_spectralRank (b * x) a

/-- Spectral rank is invariant under left multiplication by a unit. -/
theorem spectralRank_unit_mul (u : Aˣ) (a : A) : spectralRank ((u : A) * a) = spectralRank a :=
  le_antisymm (spectralRank_mul_left_le _ _) <| by
    simpa only [← mul_assoc, u.inv_mul, one_mul] using
      spectralRank_mul_left_le (↑u⁻¹ : A) ((u : A) * a)

/-- Spectral rank is invariant under right multiplication by a unit. -/
theorem spectralRank_mul_unit (a : A) (u : Aˣ) : spectralRank (a * (u : A)) = spectralRank a :=
  le_antisymm (spectralRank_mul_right_le _ _) <| by
    simpa only [mul_assoc, u.mul_inv, mul_one] using
      spectralRank_mul_right_le (a * (u : A)) (↑u⁻¹ : A)

/-- Spectral rank is invariant under multiplication by a nonzero complex scalar. -/
theorem spectralRank_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (a : A) :
    spectralRank (c • a) = spectralRank a := by
  have hu : IsUnit (algebraMap ℂ A c) := (IsUnit.mk0 c hc).map (algebraMap ℂ A)
  obtain ⟨u, hu⟩ := hu
  rw [Algebra.smul_def, ← hu]
  exact spectralRank_unit_mul u a

/-- An element of a unital `ℂ`-algebra has spectral rank `0` if and only if it belongs to the
Jacobson radical `Ring.jacobson A`. -/
theorem spectralRank_eq_zero_iff_mem_jacobson {a : A} :
    spectralRank a = 0 ↔ a ∈ Ring.jacobson A := by
  rw [TauCeti.Ring.mem_jacobson_iff_forall_spectrum_mul_subset_singleton_zero (𝕜 := ℂ),
    spectralRank_def]
  change (⨆ x : A, (spectrum ℂ (x * a) \ {0}).encard) = ⊥ ↔ _
  rw [iSup_eq_bot]
  refine forall_congr' fun x ↦ ?_
  change (spectrum ℂ (x * a) \ {0}).encard = 0 ↔ spectrum ℂ (x * a) ⊆ {0}
  rw [Set.encard_eq_zero, Set.sdiff_eq_empty]

/-- In a Jacobson-semisimple unital `ℂ`-algebra, `spectralRank a = 0` if and only if `a = 0`. -/
theorem spectralRank_eq_zero_iff (hJ : Ring.jacobson A = ⊥) {a : A} :
    spectralRank a = 0 ↔ a = 0 := by
  rw [spectralRank_eq_zero_iff_mem_jacobson, hJ, Submodule.mem_bot]

/-- The **maximal-rank set** `E(a)` of an element `a`, consisting of those `x : A` for which
`spectrum ℂ (x * a) \ {0}` attains the full spectral rank `spectralRank a`. -/
def maximalRankSet (a : A) : Set A :=
  {x : A | (spectrum ℂ (x * a) \ {0}).encard = spectralRank a}

/-- Unfolding lemma for `BanachAlgebra.maximalRankSet`. -/
theorem maximalRankSet_def (a : A) :
    maximalRankSet a = {x : A | (spectrum ℂ (x * a) \ {0}).encard = spectralRank a} := rfl

@[simp]
theorem mem_maximalRankSet_iff {a x : A} :
    x ∈ maximalRankSet a ↔ (spectrum ℂ (x * a) \ {0}).encard = spectralRank a := Iff.rfl

/-- Every element of finite spectral rank admits an element attaining its spectral rank. -/
theorem exists_mem_maximalRankSet_of_ne_top {a : A} (ha : spectralRank a ≠ ⊤) :
    ∃ x : A, x ∈ maximalRankSet a :=
  exists_iSup_eq_of_ne_top ha

/-- Every element right-fixed by a minimal idempotent has spectral rank at most `1`. -/
theorem spectralRank_le_one_of_mul_right_isMinimalIdempotent {a p : A}
    (hp : IsMinimalIdempotent p) (hap : a * p = a) : spectralRank a ≤ 1 := by
  refine iSup_le fun x ↦ ?_
  obtain ⟨c, hc⟩ := hp.2.2 (x * a)
  have hsq : (x * a) * (x * a) = c • (x * a) := by
    calc (x * a) * (x * a) = (x * a * p) * (x * a * p) := by rw [mul_assoc x a p, hap]
      _ = x * a * (p * (x * a) * p) := by simp only [mul_assoc]
      _ = x * a * (c • p) := by rw [hc]
      _ = c • (x * a) := by rw [mul_smul_comm, mul_assoc, hap]
  exact (Set.encard_le_encard (spectrum_sdiff_zero_subset_singleton_of_mul_self_eq_smul hsq)).trans
    (by simp)

/-- Every minimal idempotent has spectral rank `1`. -/
theorem spectralRank_eq_one_of_isMinimalIdempotent {p : A} (hp : IsMinimalIdempotent p) :
    spectralRank p = 1 := by
  refine le_antisymm (spectralRank_le_one_of_mul_right_isMinimalIdempotent hp hp.1) ?_
  have h1 : (1 : ℂ) ∈ spectrum ℂ p \ {0} := by
    refine ⟨?_, one_ne_zero⟩
    rw [spectrum.mem_iff, map_one]
    rintro ⟨u, hu⟩
    have hmul : (u : A) * p = 0 := by rw [hu, sub_mul, one_mul, hp.1, sub_self]
    have h0 : p = 0 := by
      have := congrArg ((↑u⁻¹ : A) * ·) hmul
      rwa [← mul_assoc, u.inv_mul, one_mul, mul_zero] at this
    exact hp.2.1 h0
  calc (1 : ℕ∞) = ({(1 : ℂ)} : Set ℂ).encard := (Set.encard_singleton 1).symm
    _ ≤ (spectrum ℂ p \ {0}).encard := Set.encard_le_encard (Set.singleton_subset_iff.mpr h1)
    _ ≤ spectralRank p := encard_spectrum_self_sdiff_zero_le_spectralRank p

end Basic

/-! ## Section 2: Riesz decomposition of finite-rank elements and rank-one theory -/

section RieszDecomposition

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma exists_inj_range_eq_of_encard_eq {S : Set ℂ} {n : ℕ} (hS : S.encard = n) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧ Set.range f = S := by
  classical
  have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
  have hcard : hfin.toFinset.card = n := by
    have h1 : S.encard = (hfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [hS] at h1
    exact_mod_cast h1.symm
  let e : Fin n ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i ↦ (e i : ℂ), fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact hfin.mem_toFinset.mp (e i).property
  · intro hz
    exact ⟨e.symm ⟨z, hfin.mem_toFinset.mpr hz⟩, by simp⟩

private lemma exists_radius_separating {n : ℕ} {f : Fin n → ℂ} (hf_inj : Function.Injective f)
    (hf0 : ∀ i, f i ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, ρ < ‖f i‖) ∧ ∀ i j, i ≠ j → 2 * ρ < dist (f i) (f j) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_pos, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let d₁ : ℝ := Finset.univ.inf' hne fun i ↦ ‖f i‖
    have hd₁ : 0 < d₁ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ norm_pos_iff.mpr (hf0 i)
    let pairs : Finset (Fin n × Fin n) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let d₂ : ℝ := pairs.inf' hp fun p ↦ dist (f p.1) (f p.2)
      have hd₂ : 0 < d₂ := (Finset.lt_inf'_iff hp).mpr fun p hp' ↦
        dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp').2 (hf_inj h)
      refine ⟨min d₁ d₂ / 3, by positivity, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi : d₁ ≤ ‖f i‖ := Finset.inf'_le (f := fun i ↦ ‖f i‖) (Finset.mem_univ i)
        linarith [min_le_left d₁ d₂]
      · have hij_mem : (i, j) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
        have hle : d₂ ≤ dist (f i) (f j) :=
          Finset.inf'_le (f := fun p : Fin n × Fin n ↦ dist (f p.1) (f p.2)) hij_mem
        linarith [min_le_right d₁ d₂]
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      refine ⟨d₁ / 3, by positivity, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi : d₁ ≤ ‖f i‖ := Finset.inf'_le (f := fun i ↦ ‖f i‖) (Finset.mem_univ i)
        linarith
      · exfalso
        have : (i, j) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
        rw [hp] at this
        exact Finset.notMem_empty _ this

private lemma isSpectralCycle_singleton_circleCycle {b : A} {n : ℕ} {f : Fin n → ℂ}
    (hf_range : Set.range f = spectrum ℂ b \ {0}) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ0 : ∀ i, ρ < ‖f i‖) (hρd : ∀ i j, i ≠ j → 2 * ρ < dist (f i) (f j)) (i : Fin n) :
    ((ContinuousLinearMap.mul ℂ A b).toLinearMap.toPMap ⊤).IsSpectralCycle {f i}
      (circleCycle (f i) ρ) := by
  have hCin : (circleCycle (f i) ρ).IsIn (resolventSet ℂ b) := by
    rw [Cycle.isIn_iff]
    intro z hz
    rw [Cycle.trace_circleCycle, abs_of_pos hρ, Metric.mem_sphere] at hz
    by_contra hnot
    have hzspec : z ∈ spectrum ℂ b := hnot
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, dist_zero_left] at hz; linarith [hρ0 i]
    have hmem : z ∈ Set.range f := hf_range.symm ▸ (⟨hzspec, hz0⟩ : z ∈ spectrum ℂ b \ {0})
    obtain ⟨j, rfl⟩ := hmem
    rcases eq_or_ne i j with rfl | hij
    · rw [dist_self] at hz; linarith
    · linarith [hρd i j hij, dist_comm (f j) (f i)]
  have hball : Metric.ball (f i) ρ ∩ spectrum ℂ b = {f i} := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdist, hzspec⟩
      have hz0 : z ≠ 0 := fun h ↦ by
        rw [h, dist_zero_left] at hdist; linarith [hρ0 i]
      have hmem : z ∈ Set.range f := hf_range.symm ▸ (⟨hzspec, hz0⟩ : z ∈ spectrum ℂ b \ {0})
      obtain ⟨j, rfl⟩ := hmem
      by_contra hne
      have hij : i ≠ j := fun h ↦ hne (congrArg f h.symm)
      linarith [hρd i j hij, dist_comm (f j) (f i)]
    · rintro rfl
      have hmem : f i ∈ spectrum ℂ b \ {0} := hf_range ▸ Set.mem_range_self i
      exact ⟨by simpa using hρ, hmem.1⟩
  simpa only [hball] using isSpectralCycle_circleCycle_of_isIn hρ hCin

private lemma sum_orth_idempotent_mul_self {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    (∑ i, p i) * (∑ i, p i) = ∑ i, p i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact hidem i
  · intro j _ hji; exact horth i j hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma mul_sum_orth_idempotent {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) (i : Fin n) :
    p i * (∑ j, p j) = p i := by
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hidem i]

private lemma sum_orth_idempotent_mul {R : Type*} [Ring R] {n : ℕ} {p : Fin n → R}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0) (i : Fin n) :
    (∑ j, p j) * p i = p i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ horth j i hji)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hidem i]

omit [CompleteSpace A] in
private lemma spectrum_sum_smul_orth_subset {n : ℕ} {p : Fin n → A} {c : Fin n → ℂ}
    (hidem : ∀ i, p i * p i = p i) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (hP : IsIdempotentElem (∑ i, p i)) :
    spectrum ℂ (hP.compress (∑ i, c i • p i)) ⊆ Set.range c := by
  intro μ hμ
  by_contra hnot
  have hne : ∀ i, μ - c i ≠ 0 := fun i h ↦ hnot ⟨i, (sub_eq_zero.mp h).symm⟩
  let v : hP.Corner := hP.compress (∑ i, (μ - c i)⁻¹ • p i)
  have hcompress_eq : ∀ d : Fin n → ℂ,
      (hP.compress (∑ i, d i • p i)).val = ∑ i, d i • p i := fun d ↦ by
    calc (hP.compress (∑ i, d i • p i)).val
        = ((∑ j, p j) * (∑ i, d i • p i)) * (∑ k, p k) := IsIdempotentElem.val_compress hP _
      _ = (∑ i, (∑ j, p j) * (d i • p i)) * (∑ k, p k) :=
            congrArg (· * ∑ k, p k) (Finset.mul_sum _ _ _)
      _ = ∑ i, ((∑ j, p j) * (d i • p i)) * (∑ k, p k) := Finset.sum_mul _ _ _
      _ = ∑ i, d i • p i := Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_smul_comm, smul_mul_assoc, sum_orth_idempotent_mul hidem horth,
              mul_sum_orth_idempotent hidem horth]
  have hprod : ∀ d e : Fin n → ℂ,
      (∑ i, d i • p i) * (∑ j, e j • p j) = ∑ i, (d i * e i) • p i := fun d e ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hidem i]
    · intro j _ hji; rw [smul_mul_smul_comm, horth i j hji.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub_val : (algebraMap ℂ hP.Corner μ - hP.compress (∑ i, c i • p i)).val =
      ∑ i, (μ - c i) • p i := by
    rw [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_algebraMap, hcompress_eq,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (sub_smul μ (c i) (p i)).symm
  have h1 : (algebraMap ℂ hP.Corner μ - hP.compress (∑ i, c i • p i)) * v = 1 := by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, hsub_val, hcompress_eq, hprod,
      IsIdempotentElem.Corner.val_one]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_inv_cancel₀ (hne i), one_smul]
  have h2 : v * (algebraMap ℂ hP.Corner μ - hP.compress (∑ i, c i • p i)) = 1 := by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, hsub_val, hcompress_eq, hprod,
      IsIdempotentElem.Corner.val_one]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inv_mul_cancel₀ (hne i), one_smul]
  exact hμ ⟨⟨algebraMap ℂ hP.Corner μ - hP.compress (∑ i, c i • p i), v, h1, h2⟩, rfl⟩

omit [CompleteSpace A] in
private lemma compress_eq_smul_of_isMinimalIdempotent_of_spectrum_singleton {p b : A}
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

/-- **Riesz decomposition of maximal finite-rank elements:** in a Jacobson-semisimple complex
unital Banach algebra, if `spectralRank a = n` is finite and `x ∈ maximalRankSet a`, then the
nonzero spectrum of `x * a` consists of `n` distinct points `f i` whose Riesz idempotents `p i`
are mutually orthogonal minimal idempotents commuting with `x * a`, satisfying
`p i * (x * a) * p i = f i • p i` and `a * (1 - ∑ i, p i) = 0`. -/
theorem exists_riesz_decomp_of_mem_maximalRankSet (hJ : Ring.jacobson A = ⊥) {a x : A} {n : ℕ}
    (hrank : spectralRank a = (n : ℕ∞)) (hx : x ∈ maximalRankSet a) :
    ∃ (f : Fin n → ℂ) (p : Fin n → A),
      Function.Injective f ∧ (∀ i, f i ≠ 0) ∧ Set.range f = spectrum ℂ (x * a) \ {0} ∧
      (∀ i, IsMinimalIdempotent (p i)) ∧ (∀ i j, i ≠ j → p i * p j = 0) ∧
      (∀ i, Commute (p i) (x * a)) ∧ (∀ i, p i * (x * a) * p i = f i • p i) ∧
      a * (1 - ∑ i, p i) = 0 := by
  have hcard : (spectrum ℂ (x * a) \ {0}).encard = n := by rw [mem_maximalRankSet_iff.mp hx, hrank]
  obtain ⟨f, hf_inj, hf_range⟩ := exists_inj_range_eq_of_encard_eq hcard
  have hf0 : ∀ i, f i ≠ 0 := fun i ↦ (hf_range ▸ Set.mem_range_self i).2
  obtain ⟨ρ, hρ, hρ0, hρd⟩ := exists_radius_separating hf_inj hf0
  have hSC : ∀ i : Fin n,
      ((ContinuousLinearMap.mul ℂ A (x * a)).toLinearMap.toPMap ⊤).IsSpectralCycle
        {f i} (circleCycle (f i) ρ) :=
    isSpectralCycle_singleton_circleCycle hf_range hρ hρ0 hρd
  let p : Fin n → A := fun i ↦ rieszIdempotent (x * a) (circleCycle (f i) ρ)
  have hp_idem : ∀ i, IsIdempotentElem (p i) := fun i ↦ isIdempotentElem_rieszIdempotent (hSC i)
  have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ rieszIdempotent_ne_zero (hSC i) (Set.singleton_nonempty _)
  have hp_comm : ∀ i, Commute (p i) (x * a) := fun i ↦
    rieszIdempotent_commute (by rw [← resolventSet_mulLeftPMap]; exact (hSC i).isIn_resolventSet)
  have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij ↦
    rieszIdempotent_mul_eq_zero (hSC i) (hSC j)
      (Set.disjoint_singleton.mpr fun heq ↦ hij (hf_inj heq))
  have hp_spec : ∀ i, spectrum ℂ ((hp_idem i).compress (x * a)) = {f i} := fun i ↦
    spectrum_compress_rieszIdempotent (hSC i)
  have hp_min : ∀ i, IsMinimalIdempotent (p i) := by
    intro i₀
    have h0not : (0 : ℂ) ∉ spectrum ℂ ((hp_idem i₀).compress (x * a)) := by
      rw [hp_spec i₀, Set.mem_singleton_iff]; exact (hf0 i₀).symm
    rw [spectrum.notMem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h0not
    obtain ⟨b₀u, hb₀u⟩ := h0not
    have hb₀_inv : (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * (x * a) = p i₀ := by
      have h1 := congrArg Subtype.val b₀u.inv_mul
      rw [IsIdempotentElem.Corner.val_mul, hb₀u, IsIdempotentElem.val_compress,
        IsIdempotentElem.Corner.val_one] at h1
      calc (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * (x * a)
          = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * p i₀ * (x * a) := by
              rw [(hp_idem i₀).corner_val_mul]
        _ = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * ((p i₀ * p i₀) * (x * a)) := by
              rw [(hp_idem i₀).eq, mul_assoc]
        _ = (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * (p i₀ * (x * a) * p i₀) := by
              congr 1
              calc p i₀ * p i₀ * (x * a) = p i₀ * (p i₀ * (x * a)) := mul_assoc _ _ _
                _ = p i₀ * ((x * a) * p i₀) := by rw [(hp_comm i₀).eq]
                _ = p i₀ * (x * a) * p i₀ := (mul_assoc _ _ _).symm
        _ = p i₀ := h1
    have hsub : ∀ w : (hp_idem i₀).Corner, (spectrum ℂ w).Subsingleton := by
      intro w α hα β hβ
      by_contra hαβ
      let S' : Set ℂ := (spectrum ℂ (x * a) \ {0}) \ {f i₀}
      let F : Set ℂ := insert 0 S'
      have hF_fin : F.Finite :=
        ((Set.finite_of_encard_eq_coe hcard).sdiff).insert 0
      let bad : Set ℂ := ((fun z ↦ α - z) '' F) ∪ ((fun z ↦ β - z) '' F)
      have hbad_fin : bad.Finite := (hF_fin.image _).union (hF_fin.image _)
      obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      have hcF_α : α - c ∉ F := fun h ↦ hc.2 (Or.inl ⟨α - c, h, by ring⟩)
      have hcF_β : β - c ∉ F := fun h ↦ hc.2 (Or.inr ⟨β - c, h, by ring⟩)
      let v : (hp_idem i₀).Corner := w - algebraMap ℂ (hp_idem i₀).Corner c
      have hαv : α - c ∈ spectrum ℂ v := by
        rw [spectrum.mem_iff]; intro hu
        apply hα
        change IsUnit (algebraMap ℂ (hp_idem i₀).Corner α - w)
        convert hu using 1
        simp only [v, map_sub]; abel
      have hβv : β - c ∈ spectrum ℂ v := by
        rw [spectrum.mem_iff]; intro hu
        apply hβ
        change IsUnit (algebraMap ℂ (hp_idem i₀).Corner β - w)
        convert hu using 1
        simp only [v, map_sub]; abel
      let u : A := v.val * (↑b₀u⁻¹ : (hp_idem i₀).Corner).val * x + (1 - p i₀) * x
      have hua : u * a = v.val + (1 - p i₀) * (x * a) := by
        simp only [u, add_mul, mul_assoc, hb₀_inv, (hp_idem i₀).corner_val_mul]
      have hcomm_u : Commute (p i₀) (u * a) := by
        change p i₀ * (u * a) = (u * a) * p i₀
        rw [hua, mul_add, add_mul, (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
        have h1 : p i₀ * ((1 - p i₀) * (x * a)) = 0 := by
          rw [← mul_assoc, mul_sub, mul_one, (hp_idem i₀).eq, sub_self, zero_mul]
        have h2 : (1 - p i₀) * (x * a) * p i₀ = 0 := by
          rw [mul_assoc, ← (hp_comm i₀).eq, ← mul_assoc, sub_mul, one_mul, (hp_idem i₀).eq,
            sub_self, zero_mul]
        rw [h1, h2]
      have hcomp1 : (hp_idem i₀).compress (u * a) = v := Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, hua, mul_add, add_mul,
          (hp_idem i₀).mul_corner_val, (hp_idem i₀).corner_val_mul]
        have h1 : p i₀ * ((1 - p i₀) * (x * a)) * p i₀ = 0 := by
          rw [← mul_assoc (p i₀), mul_sub, mul_one, (hp_idem i₀).eq, sub_self, zero_mul, zero_mul]
        rw [h1, add_zero]
      have hcomp2 : (hp_idem i₀).one_sub.compress (u * a) =
          (hp_idem i₀).one_sub.compress (x * a) := Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, hua, mul_add, add_mul]
        have h1 : (1 - p i₀) * v.val * (1 - p i₀) = 0 := by
          rw [sub_mul, one_mul, (hp_idem i₀).mul_corner_val, sub_self, zero_mul]
        rw [h1, zero_add, ← mul_assoc, (hp_idem i₀).one_sub.eq]
      have hspec_ua : spectrum ℂ (u * a) = spectrum ℂ v ∪ (spectrum ℂ (x * a) \ {f i₀}) := by
        rw [spectrum_eq_union_compress_of_commute (hp_idem i₀) hcomm_u, hcomp1, hcomp2,
          spectrum_compress_one_sub_rieszIdempotent (hSC i₀)]
      have hsub_set : insert (α - c) (insert (β - c) S') ⊆ spectrum ℂ (u * a) \ {0} := by
        intro z hz
        rw [hspec_ua]
        rcases hz with rfl | rfl | hz'
        · exact ⟨Or.inl hαv, fun h0 ↦ hcF_α (h0 ▸ Set.mem_insert 0 S')⟩
        · exact ⟨Or.inl hβv, fun h0 ↦ hcF_β (h0 ▸ Set.mem_insert 0 S')⟩
        · exact ⟨Or.inr ⟨hz'.1.1, hz'.2⟩, hz'.1.2⟩
      have hS'_card : S'.encard + 1 = n := by
        have hmem : f i₀ ∈ spectrum ℂ (x * a) \ {0} := hf_range ▸ Set.mem_range_self i₀
        have := Set.encard_sdiff_singleton_add_one hmem
        rwa [hcard] at this
      have hαβ' : α - c ≠ β - c := fun h ↦ hαβ (sub_left_inj.mp h)
      have hα_notS' : α - c ∉ S' := fun h ↦ hcF_α (Set.mem_insert_of_mem 0 h)
      have hβ_notS' : β - c ∉ S' := fun h ↦ hcF_β (Set.mem_insert_of_mem 0 h)
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
        calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
          _ = S'.encard + 1 + 1 := by rw [hS'_card]
          _ = (insert (α - c) (insert (β - c) S')).encard := by
                rw [Set.encard_insert_of_notMem (by simp [hαβ', hα_notS']),
                  Set.encard_insert_of_notMem hβ_notS']
          _ ≤ (spectrum ℂ (u * a) \ {0}).encard := Set.encard_le_encard hsub_set
          _ ≤ spectralRank a := encard_spectrum_sdiff_zero_le_spectralRank u a
          _ = (n : ℕ∞) := hrank
      exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self n)
    refine ⟨(hp_idem i₀).eq, hp_ne i₀, fun z ↦ ?_⟩
    obtain ⟨c, hc⟩ := eq_smul_one_of_forall_subsingleton_spectrum
      (jacobson_corner_eq_bot (hp_idem i₀) hJ) hsub ((hp_idem i₀).compress z)
    refine ⟨c, ?_⟩
    simpa only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one] using congrArg Subtype.val hc
  have hp_val : ∀ i, p i * (x * a) * p i = f i • p i := fun i ↦
    compress_eq_smul_of_isMinimalIdempotent_of_spectrum_singleton (hp_min i) (hp_spec i)
  let P : A := ∑ i, p i
  have hP_idem : IsIdempotentElem P :=
    sum_orth_idempotent_mul_self (fun i ↦ (hp_idem i).eq) hp_orth
  have hP_xa : P * (x * a) = ∑ i, f i • p i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc p i * (x * a) = p i * p i * (x * a) := by rw [(hp_idem i).eq]
      _ = p i * (p i * (x * a)) := mul_assoc _ _ _
      _ = p i * ((x * a) * p i) := by rw [(hp_comm i).eq]
      _ = p i * (x * a) * p i := (mul_assoc _ _ _).symm
      _ = f i • p i := hp_val i
  have haQ : a * (1 - P) = 0 := by
    by_contra hne0
    have hrank_ne0 : spectralRank (a * (1 - P)) ≠ 0 :=
      mt (spectralRank_eq_zero_iff hJ).mp hne0
    rw [spectralRank_def] at hrank_ne0
    have hgt : (0 : ℕ∞) < ⨆ z : A, (spectrum ℂ (z * (a * (1 - P))) \ {0}).encard :=
      pos_iff_ne_zero.mpr hrank_ne0
    obtain ⟨z, hz⟩ := lt_iSup_iff.mp hgt
    obtain ⟨μ, hμ⟩ := Set.ne_empty_iff_nonempty.mp (mt Set.encard_eq_zero.mpr (ne_of_gt hz))
    have hμ0 : μ ≠ 0 := hμ.2
    have hμ_comp :
        μ ∈ spectrum ℂ (hP_idem.one_sub.compress ((1 - P) * z * a)) := by
      have h1 : μ ∈ spectrum ℂ ((1 - P) * (z * a)) \ {0} := by
        rwa [← mul_assoc z a (1 - P), spectrum_mul_comm_sdiff_zero] at hμ
      have h2 : μ ∈ spectrum ℂ ((1 - P) * z * a * (1 - P)) \ {0} := by
        have hid := hP_idem.one_sub.eq
        have hmul : (1 - P) * (z * a) = (1 - P) * ((1 - P) * (z * a)) := by
          rw [← mul_assoc (1 - P) (1 - P) (z * a), hid]
        rw [hmul, spectrum_mul_comm_sdiff_zero, ← mul_assoc] at h1
        exact h1
      have h3 := spectrum_corner_sdiff_zero (𝕜 := ℂ) (hp := hP_idem.one_sub)
        (hP_idem.one_sub.compress ((1 - P) * z * a))
      rw [IsIdempotentElem.val_compress, ← mul_assoc (1 - P), ← mul_assoc (1 - P),
        hP_idem.one_sub.eq] at h3
      exact (h3.symm ▸ h2).1
    let bad : Set ℂ := insert 0 (Set.range fun i : Fin n ↦ μ / f i)
    have hbad_fin : bad.Finite := (Set.finite_range _).insert 0
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have ht0 : t ≠ 0 := fun h ↦ ht.2 (h ▸ Set.mem_insert 0 _)
    have htf_ne : ∀ i, t * f i ≠ μ := fun i heq ↦
      ht.2 (Set.mem_insert_of_mem 0 ⟨i, ((eq_div_iff (hf0 i)).mpr heq).symm⟩)
    let u : A := t • (P * x) + (1 - P) * z
    have hPb : P * (u * a) = ∑ i, (t * f i) • p i := by
      have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP_idem.eq, sub_self]
      calc P * (u * a) = t • (P * P * (x * a)) + P * (1 - P) * (z * a) := by
            simp only [u, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = t • (P * (x * a)) := by rw [hP_idem.eq, hPQ, zero_mul, add_zero]
        _ = ∑ i, (t * f i) • p i := by
            rw [hP_xa, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ (mul_smul t (f i) (p i)).symm
    have htri : P * (u * a) * (1 - P) = 0 := by
      rw [hPb, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_mul_assoc, mul_sub, mul_one,
        mul_sum_orth_idempotent (fun i ↦ (hp_idem i).eq) hp_orth, sub_self, smul_zero]
    have hcompP : hP_idem.compress (u * a) =
        hP_idem.compress (∑ i, (t * f i) • p i) := Subtype.ext <| by
      calc (hP_idem.compress (u * a)).val = (∑ i, (t * f i) • p i) * P := by
            rw [IsIdempotentElem.val_compress, hPb]
        _ = ∑ i, (t * f i) • p i := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_mul_assoc, mul_sum_orth_idempotent (fun i ↦ (hp_idem i).eq) hp_orth]
        _ = (∑ i, P * ((t * f i) • p i)) * P := by
            rw [Finset.sum_mul]
            exact (Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_smul_comm, smul_mul_assoc,
                sum_orth_idempotent_mul (fun i ↦ (hp_idem i).eq) hp_orth,
                mul_sum_orth_idempotent (fun i ↦ (hp_idem i).eq) hp_orth]).symm
        _ = (hP_idem.compress (∑ i, (t * f i) • p i)).val := by
            rw [IsIdempotentElem.val_compress]
            exact (congrArg (· * P) (Finset.mul_sum _ _ _)).symm
    have hcompQ : hP_idem.one_sub.compress (u * a) =
        hP_idem.one_sub.compress ((1 - P) * z * a) := Subtype.ext <| by
      have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP_idem.eq, sub_self]
      simp only [IsIdempotentElem.val_compress, u, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, hQP, zero_mul, smul_zero, zero_add]
    have hμ_notP : μ ∉ spectrum ℂ (hP_idem.compress (u * a)) := by
      rw [hcompP]
      intro hmem
      obtain ⟨i, hi⟩ :=
        spectrum_sum_smul_orth_subset (fun i ↦ (hp_idem i).eq) hp_orth hP_idem hmem
      exact htf_ne i hi
    have hμ_ua : μ ∈ spectrum ℂ (u * a) := by
      rw [← mem_spectrum_compress_one_sub_iff_of_blockTriangular hP_idem htri hμ_notP, hcompQ]
      exact hμ_comp
    have htf_ua : ∀ i, t * f i ∈ spectrum ℂ (u * a) := fun i ↦ by
      refine mem_spectrum_of_mul_sub_eq_zero (hp_ne i) ?_
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have hpi_ua : p i * (u * a) = (t * f i) • p i := by
        calc p i * (u * a) = (p i * P) * (u * a) := by
              rw [mul_sum_orth_idempotent hp_idem hp_orth]
          _ = p i * (P * (u * a)) := mul_assoc _ _ _
          _ = p i * (∑ j, (t * f j) • p j) := by rw [hPb]
          _ = (t * f i) • p i := by
              rw [Finset.mul_sum, Finset.sum_eq_single i]
              · rw [mul_smul_comm, hp_idem i]
              · intro j _ hji; rw [mul_smul_comm, hp_orth i j hji.symm, smul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hpi_ua, sub_self]
    have hsub_set : insert μ (Set.range fun i : Fin n ↦ t * f i) ⊆ spectrum ℂ (u * a) \ {0} := by
      rintro w (rfl | ⟨i, rfl⟩)
      · exact ⟨hμ_ua, hμ0⟩
      · exact ⟨htf_ua i, mul_ne_zero ht0 (hf0 i)⟩
    have htf_inj : Function.Injective (fun i : Fin n ↦ t * f i) :=
      fun i j h ↦ hf_inj (mul_left_cancel₀ ht0 h)
    have hnot_mem : μ ∉ Set.range (fun i : Fin n ↦ t * f i) := by
      rintro ⟨i, hi⟩; exact htf_ne i hi
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
      calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
        _ = (Set.range fun i : Fin n ↦ t * f i).encard + 1 := by
              rw [htf_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        _ = (insert μ (Set.range fun i : Fin n ↦ t * f i)).encard :=
              (Set.encard_insert_of_notMem hnot_mem).symm
        _ ≤ (spectrum ℂ (u * a) \ {0}).encard := Set.encard_le_encard hsub_set
        _ ≤ spectralRank a := encard_spectrum_sdiff_zero_le_spectralRank u a
        _ = (n : ℕ∞) := hrank
    exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self n)
  exact ⟨f, p, hf_inj, hf0, hf_range, hp_min, hp_orth, hp_comm, hp_val, haQ⟩

/-- **Spectral decomposition of maximal finite-rank elements:** in a Jacobson-semisimple complex
unital Banach algebra, if `a` has finite spectral rank and `1 ∈ maximalRankSet a`, then `a` is a
linear combination `a = ∑ i, f i • p i` of mutually orthogonal minimal idempotents with distinct
nonzero coefficients `f i` comprising `spectrum ℂ a \ {0}`. -/
theorem maximalRank_decomp (hJ : Ring.jacobson A = ⊥) {a : A} (hfin : spectralRank a ≠ ⊤)
    (h1 : (1 : A) ∈ maximalRankSet a) :
    ∃ (n : ℕ) (f : Fin n → ℂ) (p : Fin n → A),
      Function.Injective f ∧ (∀ i, f i ≠ 0) ∧ (∀ i, IsMinimalIdempotent (p i)) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧ a = ∑ i, f i • p i ∧
      spectrum ℂ a \ {0} = Set.range f ∧ spectralRank a = n := by
  set n : ℕ := (spectralRank a).toNat
  have hrank : spectralRank a = (n : ℕ∞) := (ENat.natCast_toNat hfin).symm
  obtain ⟨f, p, hf_inj, hf0, hf_range, hp_min, hp_orth, hp_comm, hp_val, haQ⟩ :=
    exists_riesz_decomp_of_mem_maximalRankSet hJ hrank h1
  rw [one_mul] at hf_range
  have ha_eq : a = ∑ i, f i • p i := by
    have haP : a = a * ∑ i, p i := sub_eq_zero.mp (by simpa [mul_sub] using haQ)
    rw [haP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : p i * a = a * p i := by simpa only [one_mul] using (hp_comm i).eq
    calc a * p i = a * (p i * p i) := by rw [(hp_min i).1]
      _ = p i * a * p i := by rw [← mul_assoc, ← hci]
      _ = f i • p i := by simpa only [one_mul] using hp_val i
  exact ⟨n, f, p, hf_inj, hf0, hp_min, hp_orth, ha_eq, hf_range.symm, hrank⟩

/-- Every rank-one element in a Jacobson-semisimple complex unital Banach algebra is right-fixed
by some minimal idempotent. -/
theorem exists_isMinimalIdempotent_mul_right_of_spectralRank_eq_one (hJ : Ring.jacobson A = ⊥)
    {a : A} (ha : spectralRank a = 1) : ∃ p : A, IsMinimalIdempotent p ∧ a * p = a := by
  have hfin : spectralRank a ≠ ⊤ := by rw [ha]; exact ENat.natCast_ne_top 1
  obtain ⟨x, hx⟩ := exists_mem_maximalRankSet_of_ne_top hfin
  obtain ⟨_, p, _, _, _, hp_min, _, _, _, haQ⟩ :=
    exists_riesz_decomp_of_mem_maximalRankSet hJ (n := 1) (by simpa using ha) hx
  refine ⟨p 0, hp_min 0, ?_⟩
  rw [Fin.sum_univ_one, mul_sub, mul_one, sub_eq_zero] at haQ
  exact haQ.symm

/-- Characterization of rank-one elements via minimal idempotents in a Jacobson-semisimple complex
unital Banach algebra. -/
theorem spectralRank_eq_one_iff (hJ : Ring.jacobson A = ⊥) {a : A} :
    spectralRank a = 1 ↔ a ≠ 0 ∧ ∃ p : A, IsMinimalIdempotent p ∧ a * p = a := by
  constructor
  · intro ha
    refine ⟨fun h0 ↦ by rw [h0, spectralRank_zero] at ha; exact zero_ne_one ha,
      exists_isMinimalIdempotent_mul_right_of_spectralRank_eq_one hJ ha⟩
  · rintro ⟨ha0, p, hp, hap⟩
    have hle : spectralRank a ≤ 1 := spectralRank_le_one_of_mul_right_isMinimalIdempotent hp hap
    have hne : spectralRank a ≠ 0 := mt (spectralRank_eq_zero_iff hJ).mp ha0
    have hge : 1 ≤ spectralRank a := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
    exact le_antisymm hle hge

/-- Characterization of rank-one elements as nonzero elements satisfying `a A a ⊆ ℂ a`. -/
theorem spectralRank_eq_one_iff_forall_mul_mul_eq_smul (hJ : Ring.jacobson A = ⊥) {a : A} :
    spectralRank a = 1 ↔ a ≠ 0 ∧ ∀ x : A, ∃ c : ℂ, a * x * a = c • a := by
  constructor
  · intro ha
    obtain ⟨ha0, p, hp, hap⟩ := (spectralRank_eq_one_iff hJ).mp ha
    refine ⟨ha0, fun x ↦ ?_⟩
    obtain ⟨c, hc⟩ := hp.2.2 (x * a)
    refine ⟨c, ?_⟩
    calc a * x * a = (a * p) * x * (a * p) := by rw [hap]
      _ = a * (p * (x * a) * p) := by simp only [mul_assoc]
      _ = a * (c • p) := by rw [hc]
      _ = c • a := by rw [mul_smul_comm, hap]
  · rintro ⟨ha0, hmul⟩
    have hle : spectralRank a ≤ 1 := by
      refine iSup_le fun x ↦ ?_
      obtain ⟨c, hc⟩ := hmul x
      have hsq : (x * a) * (x * a) = c • (x * a) := by
        calc (x * a) * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
          _ = x * (c • a) := by rw [hc]
          _ = c • (x * a) := mul_smul_comm c x a
      exact (Set.encard_le_encard
        (spectrum_sdiff_zero_subset_singleton_of_mul_self_eq_smul hsq)).trans (by simp)
    have hne : spectralRank a ≠ 0 := mt (spectralRank_eq_zero_iff hJ).mp ha0
    exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))

/-- Every rank-one element satisfies a quadratic scalar identity `a ^ 2 = c • a`. -/
theorem exists_sq_eq_smul_of_spectralRank_eq_one (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : spectralRank a = 1) : ∃ c : ℂ, a ^ 2 = c • a := by
  obtain ⟨_, hmul⟩ := (spectralRank_eq_one_iff_forall_mul_mul_eq_smul hJ).mp ha
  obtain ⟨c, hc⟩ := hmul 1
  exact ⟨c, by simpa only [sq, mul_one] using hc⟩

/-- Every rank-one element of a Jacobson-semisimple complex unital Banach algebra is either a
nonzero scalar multiple of a minimal idempotent or a difference `q - p` of two minimal
idempotents. -/
theorem exists_smul_or_sub_isMinimalIdempotent_of_spectralRank_eq_one (hJ : Ring.jacobson A = ⊥)
    {a : A} (ha : spectralRank a = 1) :
    (∃ (c : ℂ) (q : A), c ≠ 0 ∧ IsMinimalIdempotent q ∧ a = c • q) ∨
      ∃ p q : A, IsMinimalIdempotent p ∧ IsMinimalIdempotent q ∧ a = q - p := by
  obtain ⟨ha0, p, hp, hap⟩ := (spectralRank_eq_one_iff hJ).mp ha
  obtain ⟨c, hc⟩ := hp.2.2 a
  have ha2 : a * a = c • a := by
    calc a * a = a * p * (a * p) := by rw [hap]
      _ = a * (p * a * p) := by simp only [mul_assoc]
      _ = c • a := by rw [hc, mul_smul_comm, hap]
  by_cases hc0 : c = 0
  · right
    have hpa : p * a = 0 := by rw [← hap, ← mul_assoc, hc, hc0, zero_smul]
    have ha20 : a * a = 0 := by rw [ha2, hc0, zero_smul]
    let q : A := p + a
    have hq_idem : q * q = q := by
      simp only [q, add_mul, mul_add, hp.1, hpa, hap, ha20, add_zero]
    have hq0 : q ≠ 0 := fun h0 ↦ hp.2.1 <| by
      have := congrArg (p * ·) h0
      simpa only [q, mul_add, hp.1, hpa, add_zero, mul_zero] using this
    have hq_dim : ∀ x : A, ∃ d : ℂ, q * x * q = d • q := fun x ↦ by
      obtain ⟨d₁, hd₁⟩ := hp.2.2 x
      obtain ⟨d₂, hd₂⟩ := hp.2.2 (x * a)
      refine ⟨d₁ + d₂, ?_⟩
      have hpxa : p * x * a = d₂ • p := by
        calc p * x * a = p * (x * a) * p := by
              rw [mul_assoc p x a, mul_assoc p (x * a) p, mul_assoc x a p, hap]
          _ = d₂ • p := hd₂
      have haxp : a * x * p = d₁ • a := by
        calc a * x * p = a * (p * x * p) := by
              calc a * x * p = (a * p) * x * p := by rw [hap]
                _ = a * (p * x * p) := by simp only [mul_assoc]
          _ = d₁ • a := by rw [hd₁, mul_smul_comm, hap]
      have haxa : a * x * a = d₂ • a := by
        calc a * x * a = a * (p * x * a) := by
              calc a * x * a = (a * p) * x * a := by rw [hap]
                _ = a * (p * x * a) := by simp only [mul_assoc]
          _ = d₂ • a := by rw [hpxa, mul_smul_comm, hap]
      calc q * x * q = p * x * p + p * x * a + (a * x * p + a * x * a) := by
            simp only [q, add_mul, mul_add]; abel
        _ = (d₁ + d₂) • q := by
            rw [hd₁, hpxa, haxp, haxa, ← add_smul, ← add_smul, ← smul_add]
    exact ⟨p, q, hp, ⟨hq_idem, hq0, hq_dim⟩, by simp [q]⟩
  · left
    let q : A := c⁻¹ • a
    have hq_idem : q * q = q := by
      rw [smul_mul_smul_comm, ha2, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    have hq0 : q ≠ 0 := smul_ne_zero (inv_ne_zero hc0) ha0
    have hq_dim : ∀ x : A, ∃ d : ℂ, q * x * q = d • q := fun x ↦ by
      obtain ⟨_, hmul⟩ := (spectralRank_eq_one_iff_forall_mul_mul_eq_smul hJ).mp ha
      obtain ⟨d, hd⟩ := hmul x
      refine ⟨c⁻¹ * d, ?_⟩
      calc q * x * q = c⁻¹ • (c⁻¹ • (a * x * a)) := by
            simp only [q, smul_mul_assoc, mul_smul_comm]
        _ = (c⁻¹ * d) • q := by
            simp only [q, hd, smul_smul]
            congr 1; ring
    exact ⟨c, q, hc0, ⟨hq_idem, hq0, hq_dim⟩, by
      simp only [q, smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩

end RieszDecomposition

/-! ## Section 3: Equivalence of finite spectral rank and the socle -/

section SocleEquivalence

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Every element of finite spectral rank in a Jacobson-semisimple complex unital Banach algebra
belongs to the socle `TauCeti.socle A A`. -/
theorem mem_socle_of_spectralRank_ne_top (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : spectralRank a ≠ ⊤) : a ∈ TauCeti.socle A A := by
  set n : ℕ := (spectralRank a).toNat
  have hrank : spectralRank a = (n : ℕ∞) := (ENat.natCast_toNat ha).symm
  obtain ⟨x, hx⟩ := exists_mem_maximalRankSet_of_ne_top ha
  obtain ⟨_, p, _, _, _, hp_min, _, _, _, haQ⟩ :=
    exists_riesz_decomp_of_mem_maximalRankSet hJ hrank hx
  have ha_sum : a = ∑ i, a * p i := by
    rw [mul_sub, mul_one, sub_eq_zero, Finset.mul_sum] at haQ
    exact haQ
  rw [ha_sum, socle_eq_span_isMinimalIdempotent hJ]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  exact Ideal.mul_mem_left _ a (Ideal.subset_span (hp_min i))

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma minimalIdempotent_rel_symm (hJ : Ring.jacobson A = ⊥) {p q : A}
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
private lemma minimalIdempotent_rel_trans (hJ : Ring.jacobson A = ⊥) {p q r : A}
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

omit [CompleteSpace A] in
private lemma exists_smul_span_of_isMinimalIdempotent {E : Type*} [AddCommGroup E] [Module A E]
    [Module ℂ E] [IsScalarTower ℂ A E] [IsSimpleModule A E] {p : A}
    (hp : IsMinimalIdempotent p) : ∃ w₀ : E, ∀ v : E, ∃ c : ℂ, p • v = c • w₀ := by
  by_cases hall : ∀ v : E, p • v = 0
  · exact ⟨0, fun v ↦ ⟨0, by rw [hall v, smul_zero]⟩⟩
  · push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    refine ⟨p • v₀, fun v ↦ ?_⟩
    have hsub : Submodule.span A {p • v₀} = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A {p • v₀})).resolve_left fun hbot ↦
        hv₀ ((Submodule.eq_bot_iff _).mp hbot _ (Submodule.subset_span (Set.mem_singleton _)))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hsub ▸ Submodule.mem_top (x := v))
    obtain ⟨c, hc⟩ := hp.2.2 r
    refine ⟨c, ?_⟩
    calc p • v = p • (r • (p • v₀)) := by rw [hr]
      _ = (p * r * p) • v₀ := by rw [smul_smul, smul_smul, mul_assoc]
      _ = (c • p) • v₀ := by rw [hc]
      _ = c • (p • v₀) := smul_assoc c p v₀

private lemma surjective_sub_of_injective_finiteDimensional_range {V : Type*} [AddCommGroup V]
    [Module ℂ V] {L : V →ₗ[ℂ] V} (hfin : FiniteDimensional ℂ (LinearMap.range L))
    {lam : ℂ} (hlam : lam ≠ 0)
    (hinj : Function.Injective (lam • (LinearMap.id : V →ₗ[ℂ] V) - L)) :
    Function.Surjective (lam • (LinearMap.id : V →ₗ[ℂ] V) - L) := by
  let T : V →ₗ[ℂ] V := lam • LinearMap.id - L
  let W : Submodule ℂ V := LinearMap.range L
  have hinv : ∀ w ∈ W, T w ∈ W := fun w hw ↦ by
    change lam • w - L w ∈ W
    exact W.sub_mem (W.smul_mem lam hw) (LinearMap.mem_range_self L w)
  let TW : W →ₗ[ℂ] W := T.restrict hinv
  have hTW_inj : Function.Injective TW := fun x y hxy ↦
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hTW_surj : Function.Surjective TW := LinearMap.injective_iff_surjective.mp hTW_inj
  intro y
  obtain ⟨⟨w, hw⟩, hTw⟩ := hTW_surj ⟨L y, LinearMap.mem_range_self L y⟩
  have hTw' : T w = L y := congrArg Subtype.val hTw
  refine ⟨lam⁻¹ • (y + w), ?_⟩
  rw [map_smul, map_add, hTw']
  change lam⁻¹ • (lam • y - L y + L y) = y
  rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hlam, one_smul]

private lemma linearIndependent_eigenvectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : V →ₗ[ℂ] V} {ι : Type*} {μ : ι → ℂ} {v : ι → V} (hμ : Function.Injective μ)
    (hv0 : ∀ i, v i ≠ 0) (heig : ∀ i, L (v i) = μ i • v i) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg i hi
    by_cases hcard : s.card ≤ 1
    · have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj ↦
        (Finset.card_le_one.mp hcard) j hj i hi⟩
      rw [hs, Finset.sum_singleton] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hv0 i)
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hcard)
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i :=
        if hai : a = i then ⟨b, hb, fun hbi ↦ hab (hai.trans hbi.symm)⟩ else ⟨a, ha, hai⟩
      have h1 : ∑ k ∈ s, (g k * μ k) • v k = 0 := by
        have := congrArg L hg
        rw [map_zero, map_sum] at this
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, heig k, smul_smul]
      have h2 : ∑ k ∈ s, (g k * μ j) • v k = 0 := by
        have := congrArg (μ j • ·) hg
        rw [smul_zero, Finset.smul_sum] at this
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm (μ j)]
      have h3 : ∑ k ∈ s.erase j, (g k * (μ k - μ j)) • v k = 0 := by
        have hsub : ∑ k ∈ s, (g k * (μ k - μ j)) • v k = 0 := by
          calc ∑ k ∈ s, (g k * (μ k - μ j)) • v k
              = (∑ k ∈ s, (g k * μ k) • v k) - ∑ k ∈ s, (g k * μ j) • v k := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, sub_smul]
            _ = 0 := by rw [h1, h2, sub_self]
        rw [← Finset.add_sum_erase s _ hj] at hsub
        simpa only [sub_self, mul_zero, zero_smul, zero_add] using hsub
      have hmul0 := ih (s.erase j) (Finset.erase_ssubset hj) (fun k ↦ g k * (μ k - μ j)) h3
        i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr fun heq ↦ hji (hμ heq).symm)

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).encard ≤ ∑ a ∈ s, (f a).encard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

omit [CompleteSpace A] in
private lemma exists_eigenvector_simple_quotient (hJ : Ring.jacobson A = ⊥) {n : ℕ}
    {b_i p_i : Fin n → A} (hp : ∀ i, IsMinimalIdempotent (p_i i))
    (hb : ∀ i, b_i i * p_i i = b_i i) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (∑ i, b_i i) \ {0}) :
    ∃ (M : Ideal A), M.IsMaximal ∧
      ∃ v : A ⧸ M, v ≠ 0 ∧ (∑ i, b_i i) • v = lam • v := by
  let b : A := ∑ i, b_i i
  let d : A := algebraMap ℂ A lam - b
  by_cases hleft : ∃ u : A, u * d = 1
  · exfalso
    obtain ⟨u, hu⟩ := hleft
    have hright : d * u = 1 := by
      have hmemJ : d * u - 1 ∈ Ring.jacobson A := by
        rw [← Ideal.jacobson_bot, Ideal.jacobson]
        refine Submodule.mem_sInf.mpr fun (M : Ideal A) hM ↦ ?_
        have hMmax : M.IsMaximal := hM.2
        have : IsSimpleModule A (A ⧸ M) :=
          isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hMmax)
        let Lb : (A ⧸ M) →ₗ[ℂ] (A ⧸ M) :=
          { toFun := fun v ↦ b • v
            map_add' := smul_add b
            map_smul' := fun c v ↦ by
              change b • (c • v) = c • (b • v)
              rw [← algebraMap_smul A c v, smul_smul, ← algebraMap_smul A c (b • v),
                smul_smul, Algebra.commutes] }
        have hrange_fin : FiniteDimensional ℂ (LinearMap.range Lb) := by
          have hspan_i : ∀ i : Fin n,
              ∃ w : A ⧸ M, ∀ v : A ⧸ M, ∃ c : ℂ, b_i i • v = c • w := by
            intro i
            obtain ⟨w₀, hw₀⟩ := exists_smul_span_of_isMinimalIdempotent (E := A ⧸ M) (hp i)
            refine ⟨b_i i • w₀, fun v ↦ ?_⟩
            obtain ⟨c, hc⟩ := hw₀ v
            refine ⟨c, ?_⟩
            calc b_i i • v = (b_i i * p_i i) • v := by rw [hb i]
              _ = b_i i • (p_i i • v) := mul_smul _ _ _
              _ = b_i i • (c • w₀) := by rw [hc]
              _ = c • (b_i i • w₀) := by
                  rw [← algebraMap_smul A c w₀, smul_smul, ← algebraMap_smul A c (b_i i • w₀),
                    smul_smul, Algebra.commutes]
          choose w hw using hspan_i
          have hle : LinearMap.range Lb ≤ Submodule.span ℂ (Set.range w) := by
            rintro _ ⟨v, rfl⟩
            change (∑ i, b_i i) • v ∈ Submodule.span ℂ (Set.range w)
            rw [Finset.sum_smul]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            obtain ⟨c, hc⟩ := hw i v
            rw [hc]
            exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
          have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range w)) :=
            FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
          exact Submodule.finiteDimensional_of_le hle
        have hT_eq : ∀ v : A ⧸ M,
            (lam • (LinearMap.id : (A ⧸ M) →ₗ[ℂ] (A ⧸ M)) - Lb) v = d • v := by
          intro v
          change lam • v - b • v = (algebraMap ℂ A lam - b) • v
          rw [sub_smul, algebraMap_smul]
        have hT_inj : Function.Injective (lam • (LinearMap.id : (A ⧸ M) →ₗ[ℂ] (A ⧸ M)) - Lb) := by
          intro v₁ v₂ hv
          rw [hT_eq, hT_eq] at hv
          have := congrArg (u • ·) hv
          simpa only [smul_smul, hu, one_smul] using this
        have hT_surj := surjective_sub_of_injective_finiteDimensional_range hrange_fin hlam.2 hT_inj
        obtain ⟨v, hv⟩ := hT_surj (Submodule.Quotient.mk (1 : A))
        rw [hT_eq] at hv
        have hv_eq : v = Submodule.Quotient.mk u := by
          have := congrArg (u • ·) hv
          simp only [smul_smul, hu, one_smul] at this
          rw [this]
          change Submodule.Quotient.mk (u * 1) = Submodule.Quotient.mk u
          rw [mul_one]
        rw [hv_eq] at hv
        have hdu : (Submodule.Quotient.mk (d * u) : A ⧸ M) = Submodule.Quotient.mk 1 := by
          simpa only [← Submodule.Quotient.mk_smul, smul_eq_mul] using hv
        exact (Submodule.Quotient.eq M).mp hdu
      rw [hJ, Submodule.mem_bot] at hmemJ
      exact sub_eq_zero.mp hmemJ
    exact hlam.1 ⟨⟨d, u, hright, hu⟩, rfl⟩
  · have hproper : Ideal.span {d} ≠ ⊤ := fun htop ↦ hleft <| by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp htop)
      exact ⟨u, hu⟩
    obtain ⟨M, hM, hdM⟩ := Ideal.exists_le_maximal (Ideal.span {d}) hproper
    refine ⟨M, hM, Submodule.Quotient.mk 1, ?_, ?_⟩
    · intro h0
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h0))
    · have hd_mem : d ∈ M := hdM (Ideal.subset_span (Set.mem_singleton d))
      have hd_zero : d • (Submodule.Quotient.mk (1 : A) : A ⧸ M) = 0 := by
        change Submodule.Quotient.mk (d * 1) = 0
        rw [mul_one, Submodule.Quotient.mk_eq_zero]
        exact hd_mem
      rw [sub_smul, algebraMap_smul, sub_eq_zero] at hd_zero
      exact hd_zero.symm

/-- A finite sum of elements right-fixed by minimal idempotents in a Jacobson-semisimple complex
unital Banach algebra has spectral rank at most the number of summands. -/
theorem spectralRank_sum_le_of_mul_right_isMinimalIdempotent (hJ : Ring.jacobson A = ⊥) {n : ℕ}
    {a_i p_i : Fin n → A} (hp : ∀ i, IsMinimalIdempotent (p_i i))
    (ha : ∀ i, a_i i * p_i i = a_i i) :
    spectralRank (∑ i, a_i i) ≤ (n : ℕ∞) := by
  classical
  refine iSup_le fun x ↦ ?_
  let b_i : Fin n → A := fun i ↦ x * a_i i
  have hb_p : ∀ i, b_i i * p_i i = b_i i := fun i ↦ by
    simp only [b_i, mul_assoc, ha i]
  have hxa : x * ∑ i, a_i i = ∑ i, b_i i := Finset.mul_sum Finset.univ a_i x
  rw [hxa]
  let b : A := ∑ i, b_i i
  let rel : Fin n → Fin n → Prop := fun i j ↦ ∃ z : A, p_i i * z * p_i j ≠ 0
  have hrel_refl : ∀ i, rel i i := fun i ↦ ⟨p_i i, by rw [(hp i).1, (hp i).1]; exact (hp i).2.1⟩
  have hrel_symm : ∀ {i j}, rel i j → rel j i := fun h ↦ minimalIdempotent_rel_symm hJ h
  have hrel_trans : ∀ {i j k}, rel i j → rel j k → rel i k := fun h₁ h₂ ↦
    minimalIdempotent_rel_trans hJ (hp _) h₁ h₂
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
  let reps : Finset (Fin n) := Finset.univ.image rep
  let eigSet : Fin n → Set ℂ := fun r ↦
    {lam : ℂ | lam ≠ 0 ∧ ∃ v : Ideal.span {p_i r}, v ≠ 0 ∧ b • v = lam • v}
  have hcover : spectrum ℂ b \ {0} ⊆ ⋃ r ∈ reps, eigSet r := by
    intro lam hlam
    obtain ⟨M, hM, v, hv0, hbv⟩ := exists_eigenvector_simple_quotient hJ hp hb_p hlam
    have hbv_ne : b • v ≠ 0 := by rw [hbv]; exact smul_ne_zero hlam.2 hv0
    have hex_i : ∃ i : Fin n, p_i i • v ≠ 0 := by
      by_contra hall; push Not at hall
      apply hbv_ne
      change (∑ i, b_i i) • v = 0
      rw [Finset.sum_smul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← hb_p i, mul_smul, hall i, smul_zero]
    obtain ⟨i, hi⟩ := hex_i
    have : IsSimpleModule A (A ⧸ M) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
    have hsi : IsSimpleModule A (Ideal.span {p_i i}) :=
      ((isMinimalIdempotent_iff_isSimpleModule_span hJ).mp (hp i)).2
    have hsr : IsSimpleModule A (Ideal.span {p_i (rep i)}) :=
      ((isMinimalIdempotent_iff_isSimpleModule_span hJ).mp (hp (rep i))).2
    let φ₁ : Ideal.span {p_i i} →ₗ[A] (A ⧸ M) :=
      { toFun := fun y ↦ (y : A) • v
        map_add' := fun y₁ y₂ ↦ add_smul (y₁ : A) (y₂ : A) v
        map_smul' := fun r y ↦ mul_smul r (y : A) v }
    have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ hi <|
      congrArg (fun f : Ideal.span {p_i i} →ₗ[A] (A ⧸ M) ↦ f ⟨p_i i, Ideal.subset_span rfl⟩) h0
    let e₁ : Ideal.span {p_i i} ≃ₗ[A] (A ⧸ M) :=
      LinearEquiv.ofBijective φ₁ (LinearMap.bijective_of_ne_zero hφ₁_ne)
    obtain ⟨z, hz⟩ := hrep_rel i
    let φ₂ : Ideal.span {p_i i} →ₗ[A] Ideal.span {p_i (rep i)} :=
      { toFun := fun y ↦ ⟨(y : A) * z * p_i (rep i),
          Ideal.mem_span_singleton'.mpr ⟨(y : A) * z, rfl⟩⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp only [Submodule.coe_add, add_mul])
        map_smul' := fun r y ↦ Subtype.ext (by
          change r * (y : A) * z * p_i (rep i) = r * ((y : A) * z * p_i (rep i))
          simp only [mul_assoc]) }
    have hφ₂_ne : φ₂ ≠ 0 := fun h0 ↦ hz <|
      congrArg (fun f : Ideal.span {p_i i} →ₗ[A] Ideal.span {p_i (rep i)} ↦
        (f ⟨p_i i, Ideal.subset_span rfl⟩ : A)) h0
    let e₂ : Ideal.span {p_i i} ≃ₗ[A] Ideal.span {p_i (rep i)} :=
      LinearEquiv.ofBijective φ₂ (LinearMap.bijective_of_ne_zero hφ₂_ne)
    let e : (A ⧸ M) ≃ₗ[A] Ideal.span {p_i (rep i)} := e₁.symm.trans e₂
    refine Set.mem_iUnion₂.mpr ⟨rep i, Finset.mem_image_of_mem rep (Finset.mem_univ i), hlam.2,
      e v, fun h0 ↦ hv0 (e.injective (h0.trans (map_zero e).symm)), ?_⟩
    rw [← e.map_smul, hbv, ← algebraMap_smul A lam v, ← algebraMap_smul A lam (e v)]
    exact e.map_smul _ v
  have heig_le : ∀ r ∈ reps, (eigSet r).encard ≤ ((cls r).card : ℕ∞) := by
    intro r _
    have hsr : IsSimpleModule A (Ideal.span {p_i r}) :=
      ((isMinimalIdempotent_iff_isSimpleModule_span hJ).mp (hp r)).2
    let Lr : Ideal.span {p_i r} →ₗ[ℂ] Ideal.span {p_i r} :=
      { toFun := fun y ↦ b • y
        map_add' := smul_add b
        map_smul' := fun c y ↦ Subtype.ext <| by
          change b * (c • (y : A)) = c • (b * (y : A))
          rw [mul_smul_comm] }
    have hspan_j : ∀ j ∈ cls r, ∃ w : Ideal.span {p_i r},
        ∀ y : Ideal.span {p_i r}, ∃ c : ℂ, b_i j • y = c • w := fun j _ ↦ by
      obtain ⟨w₀, hw₀⟩ := exists_smul_span_of_isMinimalIdempotent (E := Ideal.span {p_i r}) (hp j)
      refine ⟨b_i j • w₀, fun y ↦ ?_⟩
      obtain ⟨c, hc⟩ := hw₀ y
      refine ⟨c, ?_⟩
      calc b_i j • y = (b_i j * p_i j) • y := by rw [hb_p j]
        _ = b_i j • (p_i j • y) := mul_smul _ _ _
        _ = b_i j • (c • w₀) := by rw [hc]
        _ = c • (b_i j • w₀) := Subtype.ext (mul_smul_comm c (b_i j) (w₀ : A))
    choose w hw using hspan_j
    let W : Submodule ℂ (Ideal.span {p_i r}) :=
      Submodule.span ℂ (Set.range fun j : cls r ↦ w j.val j.property)
    have hrange_le : LinearMap.range Lr ≤ W := by
      rintro _ ⟨y, rfl⟩
      change (∑ j, b_i j) • y ∈ W
      rw [Finset.sum_smul]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j ∈ cls r
      · obtain ⟨c, hc⟩ := hw j hj y
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · have hnot : ¬rel j r := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrel_symm h⟩)
        have hzero : b_i j • y = 0 := Subtype.ext <| by
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp y.property
          change b_i j * (y : A) = 0
          rw [← ht, ← hb_p j, mul_assoc (b_i j), ← mul_assoc (p_i j)]
          have : p_i j * t * p_i r = 0 := by by_contra hne; exact hnot ⟨t, hne⟩
          rw [this, mul_zero]
        rw [hzero]
        exact W.zero_mem
    have hW_fin : FiniteDimensional ℂ W :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hW_dim : Module.finrank ℂ W ≤ (cls r).card := by
      let g : cls r → Ideal.span {p_i r} := fun j ↦ w j.val j.property
      calc Module.finrank ℂ W ≤ Fintype.card (cls r) := finrank_range_le_card g
        _ = (cls r).card := Fintype.card_coe (cls r)
    by_contra hgt
    push Not at hgt
    have hge : (((cls r).card + 1 : ℕ) : ℕ∞) ≤ (eigSet r).encard :=
      Order.add_one_le_of_lt hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_encard_eq hge
    obtain ⟨μ, hμ_inj, hμ_range⟩ := exists_inj_range_eq_of_encard_eq hS_card
    have hμ_mem : ∀ k : Fin ((cls r).card + 1), μ k ∈ eigSet r := fun k ↦
      hS_sub (hμ_range ▸ Set.mem_range_self k)
    choose v hv0 hbv using fun k ↦ (hμ_mem k).2
    have hvW : ∀ k, v k ∈ W := fun k ↦ by
      have h1 : v k = (μ k)⁻¹ • Lr (v k) := by
        change v k = (μ k)⁻¹ • (b • v k)
        rw [hbv k, smul_smul, inv_mul_cancel₀ (hμ_mem k).1, one_smul]
      rw [h1]
      exact W.smul_mem _ (hrange_le (LinearMap.mem_range_self Lr (v k)))
    let vW : Fin ((cls r).card + 1) → W := fun k ↦ ⟨v k, hvW k⟩
    have hvW_li : LinearIndependent ℂ vW := by
      have hli : LinearIndependent ℂ v := linearIndependent_eigenvectors (L := Lr) hμ_inj hv0 hbv
      exact LinearIndependent.of_comp W.subtype hli
    have hcard_le : Fintype.card (Fin ((cls r).card + 1)) ≤ Module.finrank ℂ W :=
      hvW_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le
    exact absurd (hcard_le.trans hW_dim) (Nat.not_succ_le_self _)
  have hsum_card : ∑ r ∈ reps, (cls r).card = n := by
    have hdisj : (reps : Set (Fin n)).PairwiseDisjoint cls := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hr₂
      have h1 : rel (rep i₁) j := (Finset.mem_filter.mp hj₁).2
      have h2 : rel (rep i₂) j := (Finset.mem_filter.mp hj₂).2
      have hr12 : rel (rep i₁) (rep i₂) := hrel_trans h1 (hrel_symm h2)
      have hre : rep (rep i₁) = rep (rep i₂) := hrep_eq hr12
      rw [← hrep_eq (hrep_rel i₁), ← hrep_eq (hrep_rel i₂)] at hre
      exact hne hre
    rw [← Finset.card_biUnion hdisj]
    have hbi : reps.biUnion cls = Finset.univ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact ⟨rep j, Finset.mem_image_of_mem rep (Finset.mem_univ j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrel_symm (hrep_rel j)⟩⟩
    rw [hbi, Finset.card_univ, Fintype.card_fin]
  calc (spectrum ℂ b \ {0}).encard
      ≤ (⋃ r ∈ reps, eigSet r).encard := Set.encard_le_encard hcover
    _ ≤ ∑ r ∈ reps, (eigSet r).encard := encard_biUnion_finset_le reps eigSet
    _ ≤ ∑ r ∈ reps, ((cls r).card : ℕ∞) := Finset.sum_le_sum heig_le
    _ = ((∑ r ∈ reps, (cls r).card : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
    _ = (n : ℕ∞) := by rw [hsum_card]

/-- A finite sum of elements of spectral rank at most `1` in a Jacobson-semisimple complex unital
Banach algebra has spectral rank at most the number of summands. -/
theorem spectralRank_sum_le (hJ : Ring.jacobson A = ⊥) {n : ℕ} {a_i : Fin n → A}
    (h : ∀ i, spectralRank (a_i i) ≤ 1) : spectralRank (∑ i, a_i i) ≤ (n : ℕ∞) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ a_i i ≠ 0
  have hsum : ∑ i, a_i i = ∑ i ∈ s, a_i i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : a_i i = 0 <;> simp [h0]
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hsum' : ∑ i, a_i i = ∑ k : Fin s.card, a_i (e k).val := by
    rw [hsum, ← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e (fun x : s ↦ a_i x.val)).symm
  have hex_p : ∀ k : Fin s.card,
      ∃ p : A, IsMinimalIdempotent p ∧ a_i (e k).val * p = a_i (e k).val := by
    intro k
    have hne : a_i (e k).val ≠ 0 := (Finset.mem_filter.mp (e k).property).2
    have hr1 : spectralRank (a_i (e k).val) = 1 :=
      le_antisymm (h _) (Order.one_le_iff_pos.mpr
        (pos_iff_ne_zero.mpr (mt (spectralRank_eq_zero_iff hJ).mp hne)))
    exact exists_isMinimalIdempotent_mul_right_of_spectralRank_eq_one hJ hr1
  choose p hp hap using hex_p
  rw [hsum']
  have hle_n : s.card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ s
  exact (spectralRank_sum_le_of_mul_right_isMinimalIdempotent hJ hp hap).trans
    (ENat.natCast_le_natCast.mpr hle_n)

/-- **Subadditivity of spectral rank** in a Jacobson-semisimple complex unital Banach algebra. -/
theorem spectralRank_add_le (hJ : Ring.jacobson A = ⊥) (a b : A) :
    spectralRank (a + b) ≤ spectralRank a + spectralRank b := by
  by_cases ha : spectralRank a = ⊤
  · rw [ha, top_add]; exact le_top
  by_cases hb : spectralRank b = ⊤
  · rw [hb, add_top]; exact le_top
  set m : ℕ := (spectralRank a).toNat
  set n : ℕ := (spectralRank b).toNat
  have hm : spectralRank a = (m : ℕ∞) := (ENat.natCast_toNat ha).symm
  have hn : spectralRank b = (n : ℕ∞) := (ENat.natCast_toNat hb).symm
  obtain ⟨x, hx⟩ := exists_mem_maximalRankSet_of_ne_top ha
  obtain ⟨y, hy⟩ := exists_mem_maximalRankSet_of_ne_top hb
  obtain ⟨_, p, _, _, _, hp_min, _, _, _, haQ⟩ :=
    exists_riesz_decomp_of_mem_maximalRankSet hJ hm hx
  obtain ⟨_, q, _, _, _, hq_min, _, _, _, hbQ⟩ :=
    exists_riesz_decomp_of_mem_maximalRankSet hJ hn hy
  have ha_eq : a = ∑ i : Fin m, a * p i := by
    rw [mul_sub, mul_one, sub_eq_zero, Finset.mul_sum] at haQ; exact haQ
  have hb_eq : b = ∑ j : Fin n, b * q j := by
    rw [mul_sub, mul_one, sub_eq_zero, Finset.mul_sum] at hbQ; exact hbQ
  let c_i : Fin (m + n) → A := Fin.addCases (fun i ↦ a * p i) (fun j ↦ b * q j)
  let r_i : Fin (m + n) → A := Fin.addCases p q
  have hr_min : ∀ k, IsMinimalIdempotent (r_i k) :=
    Fin.addCases (fun i ↦ by simpa only [r_i, Fin.addCases_left] using hp_min i)
      (fun j ↦ by simpa only [r_i, Fin.addCases_right] using hq_min j)
  have hc_r : ∀ k, c_i k * r_i k = c_i k :=
    Fin.addCases (fun i ↦ by simp only [c_i, r_i, Fin.addCases_left, mul_assoc, (hp_min i).1])
      (fun j ↦ by simp only [c_i, r_i, Fin.addCases_right, mul_assoc, (hq_min j).1])
  have hab : a + b = ∑ k : Fin (m + n), c_i k := by
    rw [Fin.sum_univ_add, ha_eq, hb_eq]
    simp [c_i]
  rw [hab, hm, hn, ← Nat.cast_add]
  exact spectralRank_sum_le_of_mul_right_isMinimalIdempotent hJ hr_min hc_r

/-- Every element of the socle of a Jacobson-semisimple complex unital Banach algebra has finite
spectral rank. -/
theorem spectralRank_ne_top_of_mem_socle (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ TauCeti.socle A A) : spectralRank a ≠ ⊤ := by
  rw [mem_socle_iff_mem_complexSpan_minimalIdempotent hJ] at ha
  refine Submodule.span_induction (p := fun y _ ↦ spectralRank y ≠ ⊤) ?_ ?_ ?_ ?_ ha
  · rintro y ⟨p, hp, hyp⟩
    have hle := spectralRank_le_one_of_mul_right_isMinimalIdempotent hp hyp
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle
  · rw [spectralRank_zero]; exact ENat.natCast_ne_top 0
  · intro u v _ _ hu hv
    have hsum : spectralRank u + spectralRank v ≠ ⊤ := by
      intro htop
      rcases WithTop.add_eq_top.mp htop with h | h
      · exact hu h
      · exact hv h
    exact ne_top_of_le_ne_top hsum (spectralRank_add_le hJ u v)
  · intro c u _ hu
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_smul, spectralRank_zero]; exact ENat.natCast_ne_top 0
    · rwa [spectralRank_smul_of_ne_zero hc0]

/-- **Socle equals finite spectral rank:** in a Jacobson-semisimple complex unital Banach algebra,
an element lies in `TauCeti.socle A A` if and only if its spectral rank is finite. -/
theorem mem_socle_iff_spectralRank_ne_top (hJ : Ring.jacobson A = ⊥) {a : A} :
    a ∈ TauCeti.socle A A ↔ spectralRank a ≠ ⊤ :=
  ⟨spectralRank_ne_top_of_mem_socle hJ, mem_socle_of_spectralRank_ne_top hJ⟩

end SocleEquivalence

end BanachAlgebra
