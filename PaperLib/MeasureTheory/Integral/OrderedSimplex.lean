/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bochner Integration over Open Ordered Time Simplices

This module develops Banach-space-valued Bochner integration over the open ordered time simplex
`orderedSimplex k t := {r : Fin k → ℝ | (∀ i, 0 < r i) ∧ (∀ i, r i < t) ∧ StrictMono r}`:

1. **Core definitions (`MeasureTheory.orderedSimplex`, `MeasureTheory.orderedSimplexIntegral`)**:
   membership and boundary characterizations, openness, and measurability.
2. **Iterated slicing (`MeasureTheory.orderedSimplexIntegral_succ_eq_iterated`)**: Fubini
   decomposition, parameter continuity (`MeasureTheory.continuousOn_orderedSimplexIntegral`), and
   Leibniz differentiation rules (`MeasureTheory.hasDerivAt_orderedSimplexIntegral`,
   `MeasureTheory.hasDerivWithinAt_orderedSimplexIntegral_Ici`).
3. **Volume and norm bounds**: Lebesgue volume `t ^ k / k!`
   (`MeasureTheory.volume_orderedSimplex_toReal`) and factorial norm bounds
   (`MeasureTheory.norm_orderedSimplexIntegral_le`).
4. **Permutation symmetry**: cube-to-simplex identities
   (`MeasureTheory.factorial_smul_orderedSimplexIntegral`,
   `MeasureTheory.orderedSimplexIntegral_eq_inv_factorial_mul_cube`).
5. **Coordinate-insertion decomposition**: `MeasureTheory.sum_orderedSimplexIntegral_removeNth_eq`.
6. **Explicit two-dimensional evaluations**: `MeasureTheory.orderedSimplexIntegral_fin_two_mul`
   and `MeasureTheory.orderedSimplexIntegral_fin_two_proj_ne`.

## Main definitions

* `MeasureTheory.orderedSimplex`: the open ordered time simplex `0 < r₀ < ⋯ < r_{k-1} < t` in
  `Fin k → ℝ`.
* `MeasureTheory.orderedSimplexIntegral`: Banach-space-valued Bochner integral over
  `orderedSimplex k t`.

## Main results

* `MeasureTheory.orderedSimplex_def`, `MeasureTheory.mem_orderedSimplex_iff`,
  `MeasureTheory.isOpen_orderedSimplex`, `MeasureTheory.measurableSet_orderedSimplex`,
  `MeasureTheory.orderedSimplex_subset_Ioo`, `MeasureTheory.orderedSimplex_subset_Icc`,
  `MeasureTheory.orderedSimplex_zero`, `MeasureTheory.orderedSimplex_one_iff`,
  `MeasureTheory.orderedSimplex_succ_snoc_iff`: structural, topological, and boundary API for
  `orderedSimplex`.
* `MeasureTheory.orderedSimplexIntegral_def`, `MeasureTheory.orderedSimplexIntegral_zero`,
  `MeasureTheory.orderedSimplexIntegral_one`: base cases for `orderedSimplexIntegral`.
* `MeasureTheory.orderedSimplexIntegral_succ_eq_iterated`,
  `MeasureTheory.continuousOn_orderedSimplexIntegral_snoc`,
  `MeasureTheory.continuousOn_orderedSimplexIntegral`,
  `MeasureTheory.hasDerivAt_orderedSimplexIntegral`,
  `MeasureTheory.hasDerivWithinAt_orderedSimplexIntegral_Ici`: Fubini slicing, continuity in the
  horizon, and Leibniz differentiation rules.
* `MeasureTheory.volume_orderedSimplex_toReal`, `MeasureTheory.norm_orderedSimplexIntegral_le`:
  simplex Lebesgue volume `t ^ k / k!` and factorial norm estimate.
* `MeasureTheory.factorial_smul_orderedSimplexIntegral`,
  `MeasureTheory.orderedSimplexIntegral_eq_inv_factorial_mul_cube`: cube-to-simplex permutation
  symmetry identities.
* `MeasureTheory.sum_orderedSimplexIntegral_removeNth_eq`: coordinate-insertion decomposition.
* `MeasureTheory.orderedSimplexIntegral_fin_two_mul`,
  `MeasureTheory.orderedSimplexIntegral_fin_two_proj_ne`: explicit two-dimensional evaluations and
  orientation-sensitivity example.

## References

* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* Tuomas Hytönen, Jan van Neerven, Mark Veraar, and Lutz Weis, *Analysis in Banach Spaces*, Vol. I,
  Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, Cham, 2016,
  DOI `10.1007/978-3-319-48520-1`, ISBN `978-3-319-48520-1`.

## Tags

Bochner integral, ordered simplex, Fubini theorem, Leibniz rule, permutation symmetry
-/

public section

open Filter Set Topology Function
open scoped ENNReal Nat

namespace MeasureTheory

/-! ### 1. Core Definitions and Structural API -/

/-- The open ordered time simplex `{(r₀, …, r_{k-1}) | 0 < r₀ < ⋯ < r_{k-1} < t}` in
`Fin k → ℝ`. -/
@[expose] def orderedSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {r | (∀ i, 0 < r i) ∧ (∀ i, r i < t) ∧ StrictMono r}

/-- Definitional unfolding of `MeasureTheory.orderedSimplex`. -/
theorem orderedSimplex_def (k : ℕ) (t : ℝ) :
    orderedSimplex k t = {r | (∀ i, 0 < r i) ∧ (∀ i, r i < t) ∧ StrictMono r} :=
  rfl

/-- Membership characterization for `MeasureTheory.orderedSimplex`. -/
@[grind =]
theorem mem_orderedSimplex_iff {k : ℕ} {t : ℝ} {r : Fin k → ℝ} :
    r ∈ orderedSimplex k t ↔ (∀ i, 0 < r i) ∧ (∀ i, r i < t) ∧ StrictMono r :=
  Iff.rfl

/-- The open ordered time simplex `orderedSimplex k t` is an open subset of `Fin k → ℝ`. -/
theorem isOpen_orderedSimplex (k : ℕ) (t : ℝ) : IsOpen (orderedSimplex k t) := by
  have hEq : orderedSimplex k t =
      (⋂ i : Fin k, {r : Fin k → ℝ | 0 < r i}) ∩
        ((⋂ i : Fin k, {r : Fin k → ℝ | r i < t}) ∩
          (⋂ (i : Fin k) (j : Fin k) (_ : i < j), {r : Fin k → ℝ | r i < r j})) := by
    ext r
    simp only [mem_orderedSimplex_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, StrictMono]
  rw [hEq]
  refine (isOpen_iInter_of_finite fun i ↦ ?_).inter
    ((isOpen_iInter_of_finite fun i ↦ ?_).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦ ?_))
  · exact isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_apply i) continuous_const
  · exact isOpen_lt (continuous_apply i) (continuous_apply j)

/-- The open ordered time simplex `orderedSimplex k t` is Borel measurable. -/
@[measurability]
theorem measurableSet_orderedSimplex (k : ℕ) (t : ℝ) : MeasurableSet (orderedSimplex k t) :=
  (isOpen_orderedSimplex k t).measurableSet

/-- Every point of `orderedSimplex k t` lies in the open cube `(0, t)^k`. -/
theorem orderedSimplex_subset_Ioo (k : ℕ) (t : ℝ) :
    orderedSimplex k t ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo 0 t) :=
  fun _ hr i _ ↦ ⟨hr.1 i, hr.2.1 i⟩

/-- Every point of `orderedSimplex k t` lies in the closed cube `[0, t]^k`. -/
theorem orderedSimplex_subset_Icc (k : ℕ) (t : ℝ) :
    orderedSimplex k t ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t) :=
  fun _ hr i _ ↦ ⟨(hr.1 i).le, (hr.2.1 i).le⟩

/-- In dimension zero, `orderedSimplex 0 t` is all of `Fin 0 → ℝ`. -/
@[simp, grind =]
theorem orderedSimplex_zero (t : ℝ) : orderedSimplex 0 t = Set.univ := by
  ext r
  simp [mem_orderedSimplex_iff, StrictMono]

/-- In dimension one, `r ∈ orderedSimplex 1 t` if and only if `r 0 ∈ Set.Ioo 0 t`. -/
@[grind =]
theorem orderedSimplex_one_iff {t : ℝ} {r : Fin 1 → ℝ} :
    r ∈ orderedSimplex 1 t ↔ r 0 ∈ Set.Ioo 0 t := by
  simp only [mem_orderedSimplex_iff, Fin.forall_fin_one, Set.mem_Ioo]
  exact ⟨fun ⟨h0, ht, _⟩ ↦ ⟨h0, ht⟩, fun ⟨h0, ht⟩ ↦ ⟨h0, ht, Subsingleton.strictMono r⟩⟩

private lemma strictMono_snoc_iff {k : ℕ} {y : Fin k → ℝ} {u : ℝ} :
    StrictMono (Fin.snoc y u : Fin (k + 1) → ℝ) ↔ StrictMono y ∧ ∀ j : Fin k, y j < u := by
  have hsnoc : (Fin.snoc y u : Fin (k + 1) → ℝ) = (Fin.last k).insertNth u y := by
    ext i
    exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [hsnoc, Fin.strictMono_insertNth_iff]
  simp [Fin.castSucc_lt_last, Fin.not_le.2 (Fin.castSucc_lt_last _)]

/-- Appending `u` at the end of `y : Fin k → ℝ` via `Fin.snoc` lands in
`orderedSimplex (k + 1) t` if and only if `y ∈ orderedSimplex k u` and `u ∈ Set.Ioo 0 t`. -/
@[grind =]
theorem orderedSimplex_succ_snoc_iff {k : ℕ} {t u : ℝ} {y : Fin k → ℝ} :
    (Fin.snoc y u : Fin (k + 1) → ℝ) ∈ orderedSimplex (k + 1) t ↔
      y ∈ orderedSimplex k u ∧ u ∈ Set.Ioo 0 t := by
  rw [mem_orderedSimplex_iff, mem_orderedSimplex_iff, Fin.forall_iff_succAbove (Fin.last k),
    Fin.forall_iff_succAbove (Fin.last k), strictMono_snoc_iff]
  simp only [Fin.succAbove_last, Fin.snoc_last, Fin.snoc_castSucc, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hu0, hy0⟩, ⟨hut, _⟩, hymono, hyu⟩
    exact ⟨⟨hy0, hyu, hymono⟩, hu0, hut⟩
  · rintro ⟨⟨hy0, hyu, hymono⟩, hu0, hut⟩
    exact ⟨⟨hu0, hy0⟩, ⟨hut, fun j ↦ (hyu j).trans hut⟩, hymono, hyu⟩

/-- Bochner integral of `f : (Fin k → ℝ) → E` over the open ordered time simplex
`orderedSimplex k t`. -/
@[expose] noncomputable def orderedSimplexIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) : E :=
  ∫ r in orderedSimplex k t, f r

/-- Definitional unfolding of `MeasureTheory.orderedSimplexIntegral`. -/
theorem orderedSimplexIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) :
    orderedSimplexIntegral k t f = ∫ r in orderedSimplex k t, f r :=
  rfl

/-- The zero-dimensional ordered simplex integral evaluates `f` at `0 : Fin 0 → ℝ`. -/
@[simp, grind =]
theorem orderedSimplexIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t : ℝ) (f : (Fin 0 → ℝ) → E) :
    orderedSimplexIntegral 0 t f = f 0 := by
  rw [orderedSimplexIntegral_def, orderedSimplex_zero, Measure.restrict_univ, volume_pi,
    Measure.pi_of_empty (fun _ : Fin 0 ↦ volume) 0, integral_dirac]

/-- For `0 ≤ t`, the one-dimensional ordered simplex integral equals the interval integral over
`0..t`. -/
theorem orderedSimplexIntegral_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (f : (Fin 1 → ℝ) → E) :
    orderedSimplexIntegral 1 t f = ∫ u in (0 : ℝ)..t, f (fun _ ↦ u) := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' orderedSimplex 1 t = Set.Ioo 0 t := by
    ext u
    have heu : e u = fun _ ↦ u := rfl
    rw [Set.mem_preimage, heu, orderedSimplex_one_iff]
  rw [orderedSimplexIntegral_def, intervalIntegral.integral_of_le ht,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← he.setIntegral_preimage_emb e.measurableEmbedding f (orderedSimplex 1 t), hpre]
  rfl

/-! ### 2. Iterated Slicing and Leibniz Differentiation Rules -/

private lemma piFinSuccAbove_last_symm {k : ℕ} (u : ℝ) (y : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm (u, y) =
      (Fin.snoc y u : Fin (k + 1) → ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

private lemma continuous_snoc {k : ℕ} :
    Continuous (fun p : ℝ × (Fin k → ℝ) ↦ (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have : (fun p : ℝ × (Fin k → ℝ) ↦
        (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ) (Fin.last k)) = fun p ↦ p.1 := by
      ext p
      simp
    rw [this]
    exact continuous_fst
  · have : (fun p : ℝ × (Fin k → ℝ) ↦
        (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ) j.castSucc) = fun p ↦ p.2 j := by
      ext p
      simp
    rw [this]
    exact (continuous_apply j).comp continuous_snd

private lemma snoc_mapsTo_pi_Icc {k : ℕ} {t : ℝ} :
    MapsTo (fun p : ℝ × (Fin k → ℝ) ↦ (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ))
      ((Set.Icc 0 t) ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t))
      (Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc 0 t)) := by
  rintro ⟨u, y⟩ ⟨hu, hy⟩ i _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using hu
  · simpa only [Fin.snoc_castSucc] using hy j (Set.mem_univ j)

/-- Fubini slicing identity: for `0 ≤ t` and `f` continuous on `[0, t]^(k + 1)`, the
`(k + 1)`-dimensional ordered simplex integral equals the iterated integral over the last
coordinate `u ∈ 0..t` of the `k`-dimensional ordered simplex integral over `[0, u]^k`. -/
theorem orderedSimplexIntegral_succ_eq_iterated {k : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 ≤ t) {f : (Fin (k + 1) → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc 0 t))) :
    orderedSimplexIntegral (k + 1) t f =
      ∫ u in (0 : ℝ)..t, orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
  have he_eq : ∀ p : ℝ × (Fin k → ℝ), e p = (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ) :=
    fun ⟨u, y⟩ ↦ piFinSuccAbove_last_symm u y
  set S : Set (ℝ × (Fin k → ℝ)) := e ⁻¹' orderedSimplex (k + 1) t
  have hSm : MeasurableSet S := (measurableSet_orderedSimplex (k + 1) t).preimage e.measurable
  set R : Set (ℝ × (Fin k → ℝ)) :=
    (Set.Icc 0 t) ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)
  have hSR : S ⊆ R := by
    rintro ⟨u, y⟩ hp
    have hp' : (Fin.snoc y u : Fin (k + 1) → ℝ) ∈ orderedSimplex (k + 1) t := by
      simpa only [S, Set.mem_preimage, he_eq (u, y)] using hp
    rw [orderedSimplex_succ_snoc_iff] at hp'
    refine ⟨⟨hp'.2.1.le, hp'.2.2.le⟩, fun j _ ↦ ?_⟩
    exact ⟨(hp'.1.1 j).le, (hp'.1.2.1 j).trans hp'.2.2 |>.le⟩
  have hRcomp : IsCompact R := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcont : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)) R := by
    simp_rw [he_eq]
    exact hf.comp continuous_snoc.continuousOn snoc_mapsTo_pi_Icc
  have hintR : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)) R (volume.prod volume) :=
    hcont.integrableOn_compact hRcomp
  have hintS : Integrable (S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)))
      (volume.prod volume) :=
    (integrable_indicator_iff hSm).2 (hintR.mono_set hSR)
  rw [orderedSimplexIntegral_def,
    ← he.setIntegral_preimage_emb e.measurableEmbedding f (orderedSimplex (k + 1) t),
    ← integral_indicator hSm, integral_prod _ hintS]
  have hinner : ∀ u : ℝ,
      (∫ y, S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)) (u, y)) =
        (Set.Ioo 0 t).indicator
          (fun u ↦ orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem hu, orderedSimplexIntegral_def,
        ← integral_indicator (measurableSet_orderedSimplex k u)]
      congr 1
      ext y
      have hmem : (u, y) ∈ S ↔ y ∈ orderedSimplex k u := by
        change e (u, y) ∈ orderedSimplex (k + 1) t ↔ y ∈ orderedSimplex k u
        rw [piFinSuccAbove_last_symm, orderedSimplex_succ_snoc_iff]
        exact and_iff_left hu
      by_cases hy : y ∈ orderedSimplex k u
      · rw [Set.indicator_of_mem (hmem.2 hy), Set.indicator_of_mem hy, piFinSuccAbove_last_symm]
      · rw [Set.indicator_of_notMem (mt hmem.1 hy), Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun y : Fin k → ℝ ↦
          S.indicator (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)) (u, y)) = 0 := by
        ext y
        have hnot : (u, y) ∉ S := by
          intro hmem
          change e (u, y) ∈ orderedSimplex (k + 1) t at hmem
          rw [piFinSuccAbove_last_symm, orderedSimplex_succ_snoc_iff] at hmem
          exact hu hmem.2
        simp [Set.indicator_of_notMem hnot]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht]

private lemma volume_coord_eq_zero {m : ℕ} (j : Fin m) (u₀ : ℝ) :
    volume {y : Fin m → ℝ | y j = u₀} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin m ↦ (volume : Measure ℝ)) j u₀

private lemma continuousOn_orderedSimplexIntegral_snoc_succ {m : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (m + 2) → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin (m + 2) ↦ Set.Icc 0 T))) :
    ContinuousOn (fun u ↦ orderedSimplexIntegral (m + 1) u (fun y ↦ f (Fin.snoc y u)))
      (Set.Icc 0 T) := by
  -- Step 1: Rewrite the sliced integral on the common compact ambient box `K = [0, T]^(m + 1)`.
  let G : ℝ → E := fun u ↦ orderedSimplexIntegral (m + 1) u (fun y ↦ f (Fin.snoc y u))
  set K : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc 0 T)
  have hKm : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hKcomp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  set K' : Set (Fin (m + 2) → ℝ) := Set.pi Set.univ (fun _ : Fin (m + 2) ↦ Set.Icc 0 T)
  have hmaps : ∀ v ∈ Set.Icc 0 T, ∀ y ∈ K, (Fin.snoc y v : Fin (m + 2) → ℝ) ∈ K' :=
    fun v hv y hy ↦ snoc_mapsTo_pi_Icc (t := T) (x := (v, y)) ⟨hv, hy⟩
  obtain ⟨C, hC⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image_of_continuousOn hf.norm).bddAbove
  set C₀ : ℝ := max C 0
  have hC₀ : ∀ x ∈ K', ‖f x‖ ≤ C₀ := fun x hx ↦ (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)
  have hG_eq : ∀ u ∈ Set.Icc 0 T,
      G u = ∫ y, (orderedSimplex (m + 1) u).indicator (fun y ↦ f (Fin.snoc y u)) y
        ∂(volume.restrict K) := by
    intro u hu
    have hsub : orderedSimplex (m + 1) u ⊆ K :=
      (orderedSimplex_subset_Icc (m + 1) u).trans
        (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right hu.2)
    dsimp only [G]
    rw [orderedSimplexIntegral_def,
      setIntegral_indicator (measurableSet_orderedSimplex (m + 1) u),
      Set.inter_eq_self_of_subset_right hsub]
  -- Step 2: Check sequential continuity via Lebesgue's dominated convergence theorem.
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro v ⟨u₀, hu₀⟩ hv_lim
  let u : ℕ → ℝ := fun n ↦ v n
  have hu_mem : ∀ n, u n ∈ Set.Icc 0 T := fun n ↦ (v n).property
  have hu_lim : Tendsto u atTop (𝓝 u₀) := tendsto_subtype_rng.1 hv_lim
  have hu_eq : (fun n ↦ G (u n)) = fun n ↦
      ∫ y, (orderedSimplex (m + 1) (u n)).indicator
        (fun y ↦ f (Fin.snoc y (u n))) y ∂(volume.restrict K) :=
    funext fun n ↦ hG_eq (u n) (hu_mem n)
  change Tendsto (fun n ↦ G (u n)) atTop (𝓝 (G u₀))
  rw [hu_eq, hG_eq u₀ hu₀]
  have hF_meas : ∀ n, AEStronglyMeasurable
      (fun y ↦ (orderedSimplex (m + 1) (u n)).indicator
        (fun y ↦ f (Fin.snoc y (u n))) y) (volume.restrict K) := fun n ↦
    (hf.comp (continuous_snoc.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ hmaps (u n) (hu_mem n) y hy).aestronglyMeasurable hKm |>.indicator
        (measurableSet_orderedSimplex (m + 1) (u n))
  have hF_bound : ∀ n, ∀ᵐ y ∂(volume.restrict K),
      ‖(orderedSimplex (m + 1) (u n)).indicator
        (fun y ↦ f (Fin.snoc y (u n))) y‖ ≤ C₀ := by
    intro n
    filter_upwards [ae_restrict_mem hKm] with y hy
    by_cases hys : y ∈ orderedSimplex (m + 1) (u n)
    · rw [Set.indicator_of_mem hys]
      exact hC₀ _ (hmaps (u n) (hu_mem n) y hy)
    · rw [Set.indicator_of_notMem hys, norm_zero]
      exact le_max_right C 0
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKcomp.measure_lt_top⟩
  -- Step 3: Establish a.e. pointwise convergence away from the null hyperplanes `y j = u₀`.
  have hF_lim : ∀ᵐ y ∂(volume.restrict K), Tendsto
      (fun n ↦ (orderedSimplex (m + 1) (u n)).indicator (fun y ↦ f (Fin.snoc y (u n))) y)
      atTop (𝓝 ((orderedSimplex (m + 1) u₀).indicator (fun y ↦ f (Fin.snoc y u₀)) y)) := by
    have hnull : volume (⋃ j : Fin (m + 1), {y : Fin (m + 1) → ℝ | y j = u₀}) = 0 :=
      measure_iUnion_null fun j ↦ volume_coord_eq_zero j u₀
    have hae_ne : ∀ᵐ y ∂(volume.restrict K), ∀ j : Fin (m + 1), y j ≠ u₀ := by
      rw [ae_iff, ← nonpos_iff_eq_zero]
      have hsub : {y : Fin (m + 1) → ℝ | ¬ ∀ j : Fin (m + 1), y j ≠ u₀} ⊆
          ⋃ j : Fin (m + 1), {y : Fin (m + 1) → ℝ | y j = u₀} := by
        intro y hy
        push Not at hy
        rcases hy with ⟨j, hj⟩
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      exact (Measure.restrict_le_self _).trans ((measure_mono hsub).trans hnull.le)
    filter_upwards [ae_restrict_mem hKm, hae_ne] with y hyK hyne
    by_cases hy₀ : y ∈ orderedSimplex (m + 1) u₀
    · have hev : ∀ᶠ n in atTop, y ∈ orderedSimplex (m + 1) (u n) := by
        have hlt : ∀ j : Fin (m + 1), ∀ᶠ n in atTop, y j < u n :=
          fun j ↦ hu_lim (eventually_gt_nhds (hy₀.2.1 j))
        filter_upwards [eventually_all.2 hlt] with n hn
        exact ⟨hy₀.1, hn, hy₀.2.2⟩
      have hcont_u : Tendsto (fun n ↦ f (Fin.snoc y (u n))) atTop (𝓝 (f (Fin.snoc y u₀))) :=
        ((hf (Fin.snoc y u₀) (hmaps u₀ hu₀ y hyK)).comp
          (continuous_snoc.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
          fun v hv ↦ hmaps v hv y hyK).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨hu_lim, Eventually.of_forall hu_mem⟩)
      rw [Set.indicator_of_mem hy₀]
      refine hcont_u.congr' ?_
      filter_upwards [hev] with n hn
      rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hy₀]
      have hev_not : ∀ᶠ n in atTop, y ∉ orderedSimplex (m + 1) (u n) := by
        by_cases hbase : (∀ j, 0 < y j) ∧ StrictMono y
        · have hnotlt : ¬ ∀ j, y j < u₀ := fun hlt ↦ hy₀ ⟨hbase.1, hlt, hbase.2⟩
          push Not at hnotlt
          rcases hnotlt with ⟨j₀, hj₀⟩
          have hlt₀ : u₀ < y j₀ := lt_of_le_of_ne hj₀ (hyne j₀).symm
          filter_upwards [hu_lim (eventually_lt_nhds hlt₀)] with n hn hmem
          exact hn.not_gt (hmem.2.1 j₀)
        · exact Eventually.of_forall fun n hmem ↦ hbase ⟨hmem.1, hmem.2.2⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with n hn
      rw [Set.indicator_of_notMem hn]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ C₀) hF_meas (integrable_const C₀)
    hF_bound hF_lim

/-- Continuity in the upper time parameter `u ∈ [0, T]` of the sliced integral
`u ↦ orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u))` when `f` is continuous on
`[0, T]^(k + 1)`. -/
theorem continuousOn_orderedSimplexIntegral_snoc {k : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin (k + 1) → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc 0 T))) :
    ContinuousOn (fun u ↦ orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u)))
      (Set.Icc 0 T) := by
  rcases k with _ | m
  · have hG_eq : (fun u ↦ orderedSimplexIntegral 0 u
        (fun y : Fin 0 → ℝ ↦ f (Fin.snoc y u))) =
        fun u ↦ f (Fin.snoc (0 : Fin 0 → ℝ) u) :=
      funext fun u ↦ orderedSimplexIntegral_zero u _
    rw [hG_eq]
    refine hf.comp (continuous_snoc.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ Fin.elim0 j) i
    simpa only [Fin.snoc_last] using hu
  · exact continuousOn_orderedSimplexIntegral_snoc_succ hf

/-- Continuity of `t ↦ orderedSimplexIntegral k t f` on `[0, T]` for `0 ≤ T` whenever `f` is
continuous on `[0, T]^k`. -/
theorem continuousOn_orderedSimplexIntegral {k : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hT : 0 ≤ T) {f : (Fin k → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 T))) :
    ContinuousOn (fun t ↦ orderedSimplexIntegral k t f) (Set.Icc 0 T) := by
  rcases k with _ | m
  · simp_rw [orderedSimplexIntegral_zero]
    exact continuousOn_const
  · let G : ℝ → E := fun u ↦ orderedSimplexIntegral m u (fun y ↦ f (Fin.snoc y u))
    have hGcont : ContinuousOn G (Set.Icc 0 T) :=
      continuousOn_orderedSimplexIntegral_snoc hf
    have hGint : IntegrableOn G (Set.uIcc 0 T) volume :=
      Set.uIcc_of_le hT ▸ hGcont.integrableOn_Icc
    have hprim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, G u) (Set.Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval hGint
      rwa [Set.uIcc_of_le hT] at h
    refine hprim.congr fun t ht ↦ ?_
    exact orderedSimplexIntegral_succ_eq_iterated ht.1
      (hf.mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right ht.2))

/-- Leibniz differentiation rule in the interior `(0, T)`: for `0 < t < T` and `f` continuous on
`[0, T]^(k + 1)`, `s ↦ orderedSimplexIntegral (k + 1) s f` is differentiable at `t` with
derivative `orderedSimplexIntegral k t (fun y ↦ f (Fin.snoc y t))`. -/
theorem hasDerivAt_orderedSimplexIntegral {k : ℕ} {t T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ht0 : 0 < t) (htT : t < T) {f : (Fin (k + 1) → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc 0 T))) :
    HasDerivAt (fun s ↦ orderedSimplexIntegral (k + 1) s f)
      (orderedSimplexIntegral k t (fun y ↦ f (Fin.snoc y t))) t := by
  let G : ℝ → E := fun u ↦ orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u))
  have hGcont : ContinuousOn G (Set.Icc 0 T) :=
    continuousOn_orderedSimplexIntegral_snoc hf
  have hGint : IntervalIntegrable G volume 0 t :=
    (hGcont.mono (Set.Icc_subset_Icc_right htT.le)).intervalIntegrable_of_Icc ht0.le
  have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht0 htT
  have hGca : ContinuousAt G t := hGcont.continuousAt hnhds
  have hGmeas : StronglyMeasurableAtFilter G (𝓝 t) volume :=
    (hGcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, htT⟩
  have hderiv : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, G u) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right hGint hGmeas hGca
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with s hs
  exact orderedSimplexIntegral_succ_eq_iterated hs.1
    (hf.mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right hs.2))

/-- Right-hand Leibniz differentiation rule at `t = 0`: for `0 < T` and `f` continuous on
`[0, T]^(k + 1)`, `s ↦ orderedSimplexIntegral (k + 1) s f` has right derivative
`orderedSimplexIntegral k 0 (fun y ↦ f (Fin.snoc y 0))` within `Set.Ici 0` at `0`. -/
theorem hasDerivWithinAt_orderedSimplexIntegral_Ici {k : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hT : 0 < T) {f : (Fin (k + 1) → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc 0 T))) :
    HasDerivWithinAt (fun s ↦ orderedSimplexIntegral (k + 1) s f)
      (orderedSimplexIntegral k 0 (fun y ↦ f (Fin.snoc y 0))) (Set.Ici 0) 0 := by
  let G : ℝ → E := fun u ↦ orderedSimplexIntegral k u (fun y ↦ f (Fin.snoc y u))
  have hGcont : ContinuousOn G (Set.Icc 0 T) :=
    continuousOn_orderedSimplexIntegral_snoc hf
  have hGint : IntervalIntegrable G volume 0 0 := IntervalIntegrable.refl
  have hIcc_mem : Set.Icc 0 T ∈ 𝓝[>] (0 : ℝ) := Icc_mem_nhdsGT hT
  have hGcwa : ContinuousWithinAt G (Set.Ioi 0) 0 :=
    (hGcont 0 (left_mem_Icc.2 hT.le)).mono_of_mem_nhdsWithin hIcc_mem
  have hGmeas : StronglyMeasurableAtFilter G (𝓝[>] (0 : ℝ)) volume :=
    ⟨Set.Ioo 0 T, Ioo_mem_nhdsGT hT,
      (hGcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hderiv : HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, G u) (G 0) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right hGint hGmeas hGcwa
  refine hderiv.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE hT] with s hs
    exact orderedSimplexIntegral_succ_eq_iterated hs.1
      (hf.mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right hs.2))
  · exact orderedSimplexIntegral_succ_eq_iterated le_rfl
      (hf.mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right hT.le))

/-! ### 3. Volume and Factorial Norm Bound -/

private lemma volume_orderedSimplex_toReal_eq_integral (k : ℕ) (s : ℝ) :
    (volume (orderedSimplex k s)).toReal =
      orderedSimplexIntegral k s (fun _ : Fin k → ℝ ↦ (1 : ℝ)) := by
  rw [orderedSimplexIntegral_def, setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- For `0 ≤ t`, the Lebesgue measure of `orderedSimplex k t` is `t ^ k / k!`. -/
theorem volume_orderedSimplex_toReal (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (volume (orderedSimplex k t)).toReal = t ^ k / (k ! : ℝ) := by
  rw [volume_orderedSimplex_toReal_eq_integral]
  induction k generalizing t with
  | zero =>
    rw [orderedSimplexIntegral_zero]
    simp
  | succ m ih =>
    rw [orderedSimplexIntegral_succ_eq_iterated ht continuousOn_const]
    have hcongr : EqOn (fun u ↦ orderedSimplexIntegral m u (fun _ ↦ (1 : ℝ)))
        (fun u ↦ u ^ m / (m ! : ℝ)) (Set.uIcc 0 t) := by
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      exact ih hu.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Factorial norm bound: for `0 ≤ t`, if `‖f r‖ ≤ C` on `orderedSimplex k t`, then
`‖orderedSimplexIntegral k t f‖ ≤ C * t ^ k / k!`. -/
theorem norm_orderedSimplexIntegral_le {k : ℕ} {t C : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 ≤ t) {f : (Fin k → ℝ) → E} (hC : ∀ r ∈ orderedSimplex k t, ‖f r‖ ≤ C) :
    ‖orderedSimplexIntegral k t f‖ ≤ C * t ^ k / (k ! : ℝ) := by
  have hKcomp : IsCompact (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hvol_lt : volume (orderedSimplex k t) < ⊤ :=
    (measure_mono (orderedSimplex_subset_Icc k t)).trans_lt hKcomp.measure_lt_top
  rw [orderedSimplexIntegral_def]
  have hle := norm_setIntegral_le_of_norm_le_const hvol_lt hC
  have hreal : volume.real (orderedSimplex k t) = t ^ k / (k ! : ℝ) :=
    volume_orderedSimplex_toReal k ht
  rwa [hreal, ← mul_div_assoc] at hle

/-! ### 4. Cube-to-Simplex Permutation Symmetry Identity -/

private lemma volume_prod_fst_eq_snd_apply {k : ℕ} (j : Fin k) :
    (volume.prod volume) {p : ℝ × (Fin k → ℝ) | p.1 = p.2 j} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 = p.2 j} :=
    isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × (Fin k → ℝ) → ℝ))
      ((continuous_apply j).comp continuous_snd) |>.measurableSet
  rw [Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun τ ↦ ?_
  have hfib : Prod.mk τ ⁻¹' {p : ℝ × (Fin k → ℝ) | p.1 = p.2 j} =
      {s : Fin k → ℝ | s j = τ} := by
    ext s
    simp [eq_comm]
  change volume (Prod.mk τ ⁻¹' {p : ℝ × (Fin k → ℝ) | p.1 = p.2 j}) = 0
  rw [hfib]
  exact volume_coord_eq_zero j τ

private lemma volume_coord_eq_coord_eq_zero {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    volume {x : Fin k → ℝ | x i = x j} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hpre : {x : Fin (m + 1) → ℝ | x i = x (i.succAbove j')} =
      e ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} := by
    ext x
    simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
  rw [hpre]
  have hmeas : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
    isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × (Fin m → ℝ) → ℝ))
      ((continuous_apply j').comp continuous_snd) |>.measurableSet
  rw [he.measure_preimage hmeas.nullMeasurableSet]
  exact volume_prod_fst_eq_snd_apply j'

/-- Permuted-simplex cube identity: if `f : (Fin k → ℝ) → E` is continuous on `[0, t]^k` and
invariant under all coordinate permutations `σ : Equiv.Perm (Fin k)`, then
`k! • orderedSimplexIntegral k t f` equals the integral of `f` over `[0, t]^k`. -/
theorem factorial_smul_orderedSimplexIntegral {k : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin k → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)))
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ), f (x ∘ σ) = f x) :
    (k ! : ℝ) • orderedSimplexIntegral k t f =
      ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t), f x := by
  -- Step 1: Partition `(0, t)^k` up to diagonals into permuted simplices `S σ`.
  let S : Equiv.Perm (Fin k) → Set (Fin k → ℝ) :=
    fun σ ↦ {x : Fin k → ℝ | x ∘ σ ∈ orderedSimplex k t}
  let e : Equiv.Perm (Fin k) → (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    fun σ ↦ MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ
  have he_apply : ∀ (σ : Equiv.Perm (Fin k)) (r : Fin k → ℝ), e σ r = r ∘ σ.symm := by
    intro σ r
    ext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have he_mp : ∀ σ : Equiv.Perm (Fin k), MeasurePreserving (e σ) volume volume :=
    fun σ ↦ volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) σ
  have hS_pre : ∀ σ : Equiv.Perm (Fin k), S σ = (e σ).symm ⁻¹' orderedSimplex k t := by
    intro σ
    ext x
    have hcomp : (e σ).symm x = x ∘ σ :=
      (e σ).symm_apply_eq.2 (by rw [he_apply]; ext j; simp)
    simp [S, hcomp]
  have hS_meas : ∀ σ : Equiv.Perm (Fin k), MeasurableSet (S σ) := fun σ ↦ by
    rw [hS_pre σ]
    exact (measurableSet_orderedSimplex k t).preimage (e σ).symm.measurable
  have hS_disj : Pairwise (Disjoint on S) := by
    intro σ τ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxσ hxτ
    have hmono : x ∘ σ = x ∘ τ :=
      Tuple.unique_monotone hxσ.2.2.monotone hxτ.2.2.monotone
    have hinj : Function.Injective x := by
      have h1 : Function.Injective (x ∘ σ) := hxσ.2.2.injective
      intro a b hab
      have h2 := h1 (by simp [hab] : (x ∘ σ) (σ.symm a) = (x ∘ σ) (σ.symm b))
      exact σ.symm.injective h2
    exact hne (Equiv.ext fun i ↦ hinj (congrFun hmono i))
  have hS_sub : ∀ σ : Equiv.Perm (Fin k),
      S σ ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo 0 t) := by
    intro σ x hx i _
    have h1 := hx.1 (σ.symm i)
    have h2 := hx.2.1 (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    exact ⟨h1, h2⟩
  -- Step 2: Check integrability on `[0, t]^k` and identify each simplex integral via `hsym`.
  have hIoo_sub : Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo 0 t) ⊆
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t) :=
    Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
  have hintK : IntegrableOn f (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)) :=
    hf.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hintS : ∀ σ : Equiv.Perm (Fin k), IntegrableOn f (S σ) :=
    fun σ ↦ hintK.mono_set ((hS_sub σ).trans hIoo_sub)
  have hterm : ∀ σ : Equiv.Perm (Fin k), ∫ x in S σ, f x = orderedSimplexIntegral k t f := by
    intro σ
    have hpre' : (e σ) ⁻¹' S σ = orderedSimplex k t := by
      ext r
      simp [S, he_apply, Function.comp_def]
    rw [← (he_mp σ).setIntegral_preimage_emb (e σ).measurableEmbedding f (S σ), hpre',
      orderedSimplexIntegral_def]
    refine setIntegral_congr_fun (measurableSet_orderedSimplex k t) fun r _ ↦ ?_
    rw [he_apply, hsym σ.symm r]
  -- Step 3: Show `⋃ σ, S σ` agrees with `[0, t]^k` a.e. and sum the `k!` congruent integrals.
  have hae_union : (⋃ σ : Equiv.Perm (Fin k), S σ) =ᵐ[volume]
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo 0 t) := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hS_sub), measure_empty], ?_⟩
    have hsdiff : Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo 0 t) \
        (⋃ σ : Equiv.Perm (Fin k), S σ) ⊆
        ⋃ (i : Fin k) (j : Fin k) (_ : i ≠ j), {x : Fin k → ℝ | x i = x j} := by
      intro x hx
      by_contra hnot
      have hinj : Function.Injective x := by
        intro i j hij
        by_contra hne
        exact hnot (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hne, hij⟩⟩⟩)
      let σ : Equiv.Perm (Fin k) := Tuple.sort x
      have hxσ : x ∈ S σ := ⟨fun i ↦ (hx.1 (σ i) (Set.mem_univ _)).1,
        fun i ↦ (hx.1 (σ i) (Set.mem_univ _)).2,
        (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)⟩
      exact hx.2 (Set.mem_iUnion.2 ⟨σ, hxσ⟩)
    exact measure_mono_null hsdiff (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ volume_coord_eq_coord_eq_zero hij)
  have hIoo_ae_Icc : Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo (0 : ℝ) t) =ᵐ[volume]
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) t) := by
    have hIcc : Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) t) =
        Set.Icc (fun _ : Fin k ↦ (0 : ℝ)) (fun _ : Fin k ↦ t) := by
      ext x
      simp [Set.mem_Icc]
    rw [hIcc, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set hIoo_ae_Icc,
    ← setIntegral_congr_set hae_union,
    integral_iUnion_fintype hS_meas hS_disj hintS]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- Cube-to-simplex permutation symmetry identity: if `f : (Fin k → ℝ) → E` is
continuous on `[0, t]^k` and symmetric under all coordinate permutations, then
`orderedSimplexIntegral k t f = (k! : ℝ)⁻¹ • ∫ x in [0, t]^k, f x`. -/
theorem orderedSimplexIntegral_eq_inv_factorial_mul_cube {k : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin k → ℝ) → E}
    (hf : ContinuousOn f (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)))
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ), f (x ∘ σ) = f x) :
    orderedSimplexIntegral k t f =
      (k ! : ℝ)⁻¹ • ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t), f x := by
  rw [← factorial_smul_orderedSimplexIntegral hf hsym,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]

/-! ### 5. Insertion Decomposition -/

private lemma exists_insertNth_mem_orderedSimplex {k : ℕ} {t τ : ℝ} {s : Fin k → ℝ}
    (hτ : τ ∈ Set.Ioo 0 t) (hs : s ∈ orderedSimplex k t) (hne : ∀ j : Fin k, τ ≠ s j) :
    ∃ l : Fin (k + 1), l.insertNth τ s ∈ orderedSimplex (k + 1) t := by
  classical
  let F : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ s j < τ
  have hm_lt : F.card < k + 1 :=
    Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin k))
  let l : Fin (k + 1) := ⟨F.card, hm_lt⟩
  refine ⟨l, fun i ↦ ?_, fun i ↦ ?_, (Fin.strictMono_insertNth_iff l τ s).2 ⟨hs.2.2, ?_, ?_⟩⟩
  · rcases eq_or_ne l i with rfl | hi
    · simpa only [Fin.insertNth_apply_same] using hτ.1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.symm
      simpa only [Fin.insertNth_apply_succAbove] using hs.1 j
  · rcases eq_or_ne l i with rfl | hi
    · simpa only [Fin.insertNth_apply_same] using hτ.2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.symm
      simpa only [Fin.insertNth_apply_succAbove] using hs.2.1 j
  · intro j hj
    by_contra hnot
    have hle : τ ≤ s j := le_of_not_gt hnot
    have hsub : F ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      exact hs.2.2.lt_iff_lt.1 (hi.2.trans_le hle)
    have hcard : F.card ≤ j.val := by
      simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    exact (Nat.not_le_of_gt hj) hcard
  · intro j hj
    by_contra hnot
    have hlt : s j < τ := lt_of_le_of_ne (le_of_not_gt hnot) (hne j).symm
    have hsub : Finset.Iic j ⊆ F := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, (hs.2.2.monotone hi).trans_lt hlt⟩
    have hcard : j.val + 1 ≤ F.card := by
      simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    exact (Nat.not_lt_of_ge hj) hcard

/-- Coordinate-insertion decomposition: for `0 ≤ t` and `G : (Fin k → ℝ) → ℝ → E` continuous on
`[0, t]^k × [0, t]`, summing `orderedSimplexIntegral (k + 1) t (fun r ↦ G (r.removeNth l) (r l))`
over `l : Fin (k + 1)` equals `∫ τ in 0..t, orderedSimplexIntegral k t (fun s ↦ G s τ)`. -/
theorem sum_orderedSimplexIntegral_removeNth_eq {k : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 ≤ t) {G : (Fin k → ℝ) → ℝ → E}
    (hG : ContinuousOn (fun p : (Fin k → ℝ) × ℝ ↦ G p.1 p.2)
      ((Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)) ×ˢ Set.Icc 0 t)) :
    ∑ l : Fin (k + 1),
        orderedSimplexIntegral (k + 1) t (fun r ↦ G (Fin.removeNth l r) (r l)) =
      ∫ τ in (0 : ℝ)..t, orderedSimplexIntegral k t (fun s ↦ G s τ) := by
  -- Step 1: Pull back `orderedSimplex (k + 1) t` along the `l`-th insertion equivalence `e l`.
  let e : Fin (k + 1) → ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
    fun l ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) l).symm
  have he_apply : ∀ (l : Fin (k + 1)) (p : ℝ × (Fin k → ℝ)), e l p = l.insertNth p.1 p.2 := by
    intro l ⟨τ, s⟩
    ext i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have he_mp : ∀ l : Fin (k + 1), MeasurePreserving (e l) (volume.prod volume) volume :=
    fun l ↦ (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) l).symm
  let A : Fin (k + 1) → Set (ℝ × (Fin k → ℝ)) :=
    fun l ↦ {p : ℝ × (Fin k → ℝ) | l.insertNth p.1 p.2 ∈ orderedSimplex (k + 1) t}
  have hA_pre : ∀ l : Fin (k + 1), A l = e l ⁻¹' orderedSimplex (k + 1) t := by
    intro l
    ext p
    simp [A, he_apply]
  have hA_meas : ∀ l : Fin (k + 1), MeasurableSet (A l) := fun l ↦ by
    rw [hA_pre l]
    exact (measurableSet_orderedSimplex (k + 1) t).preimage (e l).measurable
  -- Step 2: Partition `(0, t) × orderedSimplex k t` a.e. into pairwise disjoint sets `A l`.
  have hA_disj : Pairwise (Disjoint on A) := by
    intro l₁ l₂ hne
    wlog hl : l₁ < l₂ generalizing l₁ l₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hl) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨τ, s⟩ h1 h2
    let j : Fin k := l₂.pred (Fin.ne_zero_of_lt hl)
    have hj_succ : j.succ = l₂ := Fin.succ_pred l₂ _
    have hgt : τ < s j :=
      ((Fin.strictMono_insertNth_iff l₁ τ s).1 h1.2.2).2.2 j
        (Fin.le_castSucc_iff.2 (hj_succ.symm ▸ hl))
    have hlt : s j < τ :=
      ((Fin.strictMono_insertNth_iff l₂ τ s).1 h2.2.2).2.1 j (hj_succ ▸ j.castSucc_lt_succ)
    exact lt_asymm hgt hlt
  set B : Set (ℝ × (Fin k → ℝ)) := (Set.Ioo 0 t) ×ˢ orderedSimplex k t
  have hA_sub : ∀ l : Fin (k + 1), A l ⊆ B := by
    rintro l ⟨τ, s⟩ hp
    refine ⟨⟨?_, ?_⟩, fun j ↦ ?_, fun j ↦ ?_, ((Fin.strictMono_insertNth_iff l τ s).1 hp.2.2).1⟩
    · simpa only [Fin.insertNth_apply_same] using hp.1 l
    · simpa only [Fin.insertNth_apply_same] using hp.2.1 l
    · simpa only [Fin.insertNth_apply_succAbove] using hp.1 (l.succAbove j)
    · simpa only [Fin.insertNth_apply_succAbove] using hp.2.1 (l.succAbove j)
  have hae_union : (⋃ l : Fin (k + 1), A l) =ᵐ[volume.prod volume] B := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hA_sub), measure_empty], ?_⟩
    have hsdiff : B \ (⋃ l : Fin (k + 1), A l) ⊆
        ⋃ j : Fin k, {p : ℝ × (Fin k → ℝ) | p.1 = p.2 j} := by
      rintro ⟨τ, s⟩ ⟨hpB, hpU⟩
      by_contra hnot
      have hne : ∀ j : Fin k, τ ≠ s j := fun j hj ↦ hnot (Set.mem_iUnion.2 ⟨j, hj⟩)
      obtain ⟨l, hl⟩ := exists_insertNth_mem_orderedSimplex hpB.1 hpB.2 hne
      exact hpU (Set.mem_iUnion.2 ⟨l, hl⟩)
    exact measure_mono_null hsdiff (measure_iUnion_null fun j ↦ volume_prod_fst_eq_snd_apply j)
  -- Step 3: Sum the pullback integrals over `A l` and apply Fubini's theorem on `B`.
  set K' : Set (ℝ × (Fin k → ℝ)) :=
    (Set.Icc 0 t) ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc 0 t)
  have hBK' : B ⊆ K' :=
    Set.prod_mono Set.Ioo_subset_Icc_self (orderedSimplex_subset_Icc k t)
  have hcont : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ G p.2 p.1) K' :=
    hG.comp continuous_swap.continuousOn fun ⟨τ, s⟩ ⟨hτ, hs⟩ ↦ ⟨hs, hτ⟩
  have hintB : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ G p.2 p.1) B (volume.prod volume) :=
    (hcont.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set hBK'
  have hintA : ∀ l : Fin (k + 1),
      IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ G p.2 p.1) (A l) (volume.prod volume) :=
    fun l ↦ hintB.mono_set (hA_sub l)
  have hterm : ∀ l : Fin (k + 1),
      orderedSimplexIntegral (k + 1) t (fun r ↦ G (Fin.removeNth l r) (r l)) =
        ∫ p in A l, G p.2 p.1 ∂(volume.prod volume) := by
    intro l
    rw [orderedSimplexIntegral_def,
      ← (he_mp l).setIntegral_preimage_emb (e l).measurableEmbedding
        (fun r ↦ G (Fin.removeNth l r) (r l)) (orderedSimplex (k + 1) t),
      ← hA_pre l]
    refine setIntegral_congr_fun (hA_meas l) fun ⟨τ, s⟩ _ ↦ ?_
    rw [he_apply l (τ, s), Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp_rw [hterm]
  rw [← integral_iUnion_fintype hA_meas hA_disj hintA,
    setIntegral_congr_set hae_union,
    setIntegral_prod (fun p : ℝ × (Fin k → ℝ) ↦ G p.2 p.1) hintB,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht]
  rfl

/-! ### 6. Explicit Two-Dimensional Evaluations -/

private lemma orderedSimplexIntegral_fin_two_eq_iterated {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    orderedSimplexIntegral 2 t f =
      ∫ u in (0 : ℝ)..t, ∫ y in (0 : ℝ)..u, f (Fin.snoc (fun _ : Fin 1 ↦ y) u) := by
  rw [orderedSimplexIntegral_succ_eq_iterated ht hf.continuousOn]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht] at hu
  exact orderedSimplexIntegral_one hu.1 _

/-- For `0 ≤ t`, the integral of `r 0 * r 1` over `orderedSimplex 2 t` equals `t ^ 4 / 8`. -/
theorem orderedSimplexIntegral_fin_two_mul {t : ℝ} (ht : 0 ≤ t) :
    orderedSimplexIntegral 2 t (fun r : Fin 2 → ℝ ↦ r 0 * r 1) = t ^ 4 / 8 := by
  have hf : Continuous (fun r : Fin 2 → ℝ ↦ r 0 * r 1) :=
    (continuous_apply 0).mul (continuous_apply 1)
  rw [orderedSimplexIntegral_fin_two_eq_iterated ht hf]
  have hinner : EqOn
      (fun u ↦ ∫ y in (0 : ℝ)..u,
        (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 0 *
          (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 1)
      (fun u ↦ u ^ 3 / 2) (Set.uIcc 0 t) := by
    intro u _
    have hsnoc : ∀ y : ℝ,
        (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 0 *
          (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 1 = y * u := fun _ ↦ rfl
    simp_rw [hsnoc]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_div, integral_pow]
  ring

/-- Orientation sensitivity on the two-dimensional simplex:
`orderedSimplexIntegral 2 1 (fun r ↦ r 0)` (`= 1 / 6`) differs from
`orderedSimplexIntegral 2 1 (fun r ↦ r 1)` (`= 1 / 3`). -/
theorem orderedSimplexIntegral_fin_two_proj_ne :
    orderedSimplexIntegral 2 1 (fun r : Fin 2 → ℝ ↦ r 0) ≠
      orderedSimplexIntegral 2 1 (fun r : Fin 2 → ℝ ↦ r 1) := by
  have hI0 : orderedSimplexIntegral 2 1 (fun r : Fin 2 → ℝ ↦ r 0) = 1 / 6 := by
    rw [orderedSimplexIntegral_fin_two_eq_iterated zero_le_one (continuous_apply 0)]
    have hinner : EqOn (fun u ↦ ∫ y in (0 : ℝ)..u, (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 0)
        (fun u ↦ u ^ 2 / 2) (Set.uIcc 0 1) := by
      intro u _
      have hsnoc : ∀ y : ℝ, (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 0 = y := fun _ ↦ rfl
      simp_rw [hsnoc]
      rw [integral_id]
      ring
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_div, integral_pow]
    norm_num
  have hI1 : orderedSimplexIntegral 2 1 (fun r : Fin 2 → ℝ ↦ r 1) = 1 / 3 := by
    rw [orderedSimplexIntegral_fin_two_eq_iterated zero_le_one (continuous_apply 1)]
    have hinner : EqOn (fun u ↦ ∫ y in (0 : ℝ)..u, (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 1)
        (fun u ↦ u ^ 2) (Set.uIcc 0 1) := by
      intro u _
      have hsnoc : ∀ y : ℝ, (Fin.snoc (fun _ : Fin 1 ↦ y) u : Fin 2 → ℝ) 1 = u := fun _ ↦ rfl
      simp_rw [hsnoc]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr hinner, integral_pow]
    norm_num
  rw [hI0, hI1]
  norm_num

end MeasureTheory
