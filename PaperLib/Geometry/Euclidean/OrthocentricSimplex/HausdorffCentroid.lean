/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff Measure Centroids and Simplex Centroid Coincidence

This module defines the `d`-dimensional Euclidean Hausdorff centroid
`EuclideanGeometry.hausdorffCentroid` of a subset of a real inner product space and proves,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), that
the `n`-dimensional Hausdorff centroid of the closed interior `s.closedInterior` of any Euclidean
`n`-simplex `s` coincides with its vertex centroid `s.centroid`:

- **Hausdorff measure centroid**: defined as `(μHE[d].real S)⁻¹ • ∫ x in S, x ∂μHE[d]`, with
  empty-set vanishing and affine-isometry equivariance on compact sets of positive finite measure.
- **Standard simplex invariance and centroid coincidence**: using the `n` volume-preserving affine
  involutions swapping vertex `0` with vertex `j + 1` on `TauCeti.fullSimplex n`, the
  Lebesgue centroid of the standard `n`-simplex equals
  `((n + 1)⁻¹, …, (n + 1)⁻¹) = (stdEuclideanSimplex n).centroid`.
- **General Euclidean `n`-simplex theorem**: transporting via `Affine.Simplex.coordMap` and an
  orthonormal affine isometry onto the affine span of `s` yields
  `∫ x in s.closedInterior, x ∂μHE[n] = (μHE[n].real s.closedInterior) • s.centroid` and
  `EuclideanGeometry.hausdorffCentroid n s.closedInterior = s.centroid` for every `n`-simplex `s`
  in any finite-dimensional real inner product space `V`.

## Main definitions

- `EuclideanGeometry.hausdorffCentroid`: the `d`-dimensional Euclidean Hausdorff centroid of a
  subset `S : Set V`.

## Main results

- `EuclideanGeometry.hausdorffCentroid_def`, `EuclideanGeometry.hausdorffCentroid_empty`:
  unfolding and empty-set evaluation of `EuclideanGeometry.hausdorffCentroid`.
- `EuclideanGeometry.hausdorffCentroid_image_affineIsometry`: equivariance of
  `EuclideanGeometry.hausdorffCentroid` under affine isometries on compact sets of positive finite
  measure.
- `Affine.Simplex.integral_closedInterior_eq_volume_smul_centroid`,
  `Affine.Simplex.hausdorffCentroid_closedInterior_eq_centroid`: Bochner integral identity and
  centroid coincidence for arbitrary Euclidean `n`-simplices.
- `Affine.Simplex.hausdorffCentroid_stdEuclideanSimplex`: specialization to `TauCeti.fullSimplex n`.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139003858`.
- L. Gerber, *The orthocentric simplex as an extreme simplex*, Pacific J. Math. **56** (1975),
  97–111, `doi:10.2140/pjm.1975.56.97`.
- H. Federer, *Curvature Measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  `doi:10.1090/s0002-9947-1959-0110078-1`.
* Oleg Mushkarov, Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (2025) (source licensed under CC BY 4.0).

## Tags

Hausdorff measure, centroid, simplex, affine isometry
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace EuclideanGeometry

/-- The $d$-dimensional Euclidean Hausdorff centroid of a set $S \subseteq V$, defined as
$(\muHE[d](S))^{-1} \int_S x\,d\muHE[d]$. -/
@[expose] noncomputable def hausdorffCentroid (d : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (S : Set V) : V :=
  (μHE[d].real S)⁻¹ • ∫ x in S, x ∂μHE[d]

/-- Definitional unfolding of `EuclideanGeometry.hausdorffCentroid`. -/
theorem hausdorffCentroid_def (d : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (S : Set V) :
    hausdorffCentroid d S = (μHE[d].real S)⁻¹ • ∫ x in S, x ∂μHE[d] :=
  rfl

/-- The Hausdorff centroid of the empty set is $0$. -/
@[simp, grind =]
theorem hausdorffCentroid_empty (d : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] :
    hausdorffCentroid d (∅ : Set V) = 0 := by
  simp [hausdorffCentroid_def]

private lemma integrableOn_continuousOn_of_compact_measure_lt_top {E F : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    {μ : Measure E} {K : Set E} (hK : IsCompact K) (hlt : μ K ≠ ⊤)
    {g : E → F} (hg : ContinuousOn g K) : IntegrableOn g K μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  have hconst : IntegrableOn (fun _ : E ↦ C) K μ := integrableOn_const hlt
  exact hconst.mono' (hg.aestronglyMeasurable hK.measurableSet)
    (ae_restrict_of_forall_mem hK.measurableSet hC)

private lemma affineIsometry_apply_eq {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : E →ᵃⁱ[ℝ] V) (x : E) :
    f x = f.linearIsometry x + f 0 := by
  simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x

private lemma setIntegral_image_affineIsometry (d : ℕ) {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : E →ᵃⁱ[ℝ] V) {K : Set E} (hK : IsCompact K) (hlt : μHE[d] K ≠ ⊤) :
    ∫ y in f '' K, y ∂μHE[d] =
      f.linearIsometry (∫ x in K, x ∂μHE[d]) + (μHE[d].real K) • f 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hf_emb : MeasurableEmbedding f := f.isometry.isClosedEmbedding.measurableEmbedding
  have hint_id : IntegrableOn (fun x : E ↦ x) K μHE[d] :=
    integrableOn_continuousOn_of_compact_measure_lt_top hK hlt continuousOn_id
  have hint_const : IntegrableOn (fun _ : E ↦ f 0) K μHE[d] :=
    integrableOn_const hlt
  have hint_lin : IntegrableOn (fun x : E ↦ f.linearIsometry x) K μHE[d] :=
    integrableOn_continuousOn_of_compact_measure_lt_top hK hlt
      f.linearIsometry.continuous.continuousOn
  have hlin_comm : ∫ x in K, f.linearIsometry x ∂μHE[d] =
      f.linearIsometry (∫ x in K, x ∂μHE[d]) :=
    f.linearIsometry.toContinuousLinearMap.integral_comp_comm hint_id
  have hrestrict : (μHE[d] : Measure V).restrict (f '' K) =
      (Measure.map f (μHE[d] : Measure E)).restrict (f '' K) := by
    rw [f.isometry.map_euclideanHausdorffMeasure,
      Measure.restrict_restrict_of_subset (Set.image_subset_range f K)]
  calc
    ∫ y in f '' K, y ∂μHE[d]
      = ∫ y, y ∂((μHE[d] : Measure V).restrict (f '' K)) := rfl
    _ = ∫ y in f '' K, y ∂Measure.map f μHE[d] := by rw [hrestrict]
    _ = ∫ x in f ⁻¹' (f '' K), f x ∂μHE[d] := hf_emb.setIntegral_map _ _
    _ = ∫ x in K, f x ∂μHE[d] := by rw [f.injective.preimage_image]
    _ = ∫ x in K, (f.linearIsometry x + f 0) ∂μHE[d] := by
          refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ affineIsometry_apply_eq f x
    _ = (∫ x in K, f.linearIsometry x ∂μHE[d]) + ∫ _ in K, f 0 ∂μHE[d] :=
          integral_add hint_lin hint_const
    _ = f.linearIsometry (∫ x in K, x ∂μHE[d]) + (μHE[d].real K) • f 0 := by
          rw [hlin_comm, setIntegral_const]

/-- Affine isometries into finite-dimensional real inner product spaces preserve the $d$-dimensional
Hausdorff centroid of any compact set of positive finite measure. -/
theorem hausdorffCentroid_image_affineIsometry (d : ℕ) {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : E →ᵃⁱ[ℝ] V) {K : Set E} (hK : IsCompact K) (hpos : 0 < μHE[d].real K) :
    hausdorffCentroid d (f '' K) = f (hausdorffCentroid d K) := by
  have hreal : μHE[d].real (f '' K) = μHE[d].real K := by
    simp [Measure.real, f.isometry.euclideanHausdorffMeasure_image K]
  have hlt : μHE[d] K ≠ ⊤ := by
    intro htop
    rw [Measure.real, htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  have hint_img := setIntegral_image_affineIsometry d f hK hlt
  rw [hausdorffCentroid_def, hreal, hint_img, smul_add, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul, ← f.linearIsometry.map_smul, ← hausdorffCentroid_def,
    ← affineIsometry_apply_eq]

end EuclideanGeometry

namespace Affine.Simplex

section HausdorffCentroid

private lemma sum_ite_eq_add_sum_sub {n : ℕ} (j : Fin n) (a : ℝ) (v : Fin n → ℝ) :
    (∑ i : Fin n, if i = j then a else v i) = a + (∑ i : Fin n, v i) - v j := by
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ if i = j then a else v i)
    (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have hsum : ∑ i ∈ Finset.univ.erase j, (if i = j then a else v i) =
      ∑ i ∈ Finset.univ.erase j, v i :=
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
  rw [hsum, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)]
  ring

private noncomputable def stdSimplexSwapLinear (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun k : Fin n ↦ if k = j then -(∑ i : Fin n, v i) else v k)
  map_add' u v := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs
    · simp [Finset.sum_add_distrib]
      ring
    · rfl
  map_smul' r v := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp [Finset.mul_sum]
    · rfl

private lemma stdSimplexSwapLinear_comp_self (n : ℕ) (j : Fin n) :
    (stdSimplexSwapLinear n j).comp (stdSimplexSwapLinear n j) = LinearMap.id := by
  ext v k
  simp only [LinearMap.comp_apply, LinearMap.id_apply, stdSimplexSwapLinear, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]
  split_ifs with hk
  · subst hk
    rw [sum_ite_eq_add_sum_sub k (-(∑ m : Fin n, v m)) v]
    ring
  · rfl

private lemma abs_det_stdSimplexSwapLinear (n : ℕ) (j : Fin n) :
    |LinearMap.det (stdSimplexSwapLinear n j)| = 1 := by
  have hsq : LinearMap.det (stdSimplexSwapLinear n j) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, stdSimplexSwapLinear_comp_self, LinearMap.det_id]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private noncomputable def stdSimplexSwapEquiv (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.equivOfDetNeZero (stdSimplexSwapLinear n j) (by
    intro h0
    have hdet := abs_det_stdSimplexSwapLinear n j
    simp [h0] at hdet)).toContinuousLinearEquiv

private lemma stdSimplexSwapEquiv_apply (n : ℕ) (j : Fin n) (v : EuclideanSpace ℝ (Fin n))
    (k : Fin n) :
    stdSimplexSwapEquiv n j v k = if k = j then -(∑ i : Fin n, v i) else v k :=
  rfl

private noncomputable def stdSimplexSwapHomeomorph (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (stdSimplexSwapEquiv n j).toHomeomorph.trans
    (Homeomorph.addLeft (EuclideanSpace.single j (1 : ℝ)))

private lemma stdSimplexSwapHomeomorph_coord (n : ℕ) (j : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    stdSimplexSwapHomeomorph n j v k = if k = j then 1 - ∑ i : Fin n, v i else v k := by
  change (EuclideanSpace.single j (1 : ℝ) + stdSimplexSwapEquiv n j v) k = _
  rw [PiLp.add_apply, stdSimplexSwapEquiv_apply, PiLp.single_apply]
  split_ifs with hk
  · subst hk; simp [sub_eq_add_neg]
  · simp

private lemma stdSimplexSwapHomeomorph_involutive (n : ℕ) (j : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    stdSimplexSwapHomeomorph n j (stdSimplexSwapHomeomorph n j v) = v := by
  ext k
  rw [stdSimplexSwapHomeomorph_coord]
  split_ifs with hk
  · subst hk
    simp_rw [stdSimplexSwapHomeomorph_coord]
    rw [sum_ite_eq_add_sum_sub k (1 - ∑ m : Fin n, v m) v]
    ring
  · rw [stdSimplexSwapHomeomorph_coord, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

private lemma image_stdSimplexSwapHomeomorph_fullSimplex (n : ℕ) (j : Fin n) :
    stdSimplexSwapHomeomorph n j '' TauCeti.fullSimplex n = TauCeti.fullSimplex n := by
  have hmaps : ∀ x ∈ TauCeti.fullSimplex n,
      stdSimplexSwapHomeomorph n j x ∈ TauCeti.fullSimplex n := by
    intro x hx
    rw [TauCeti.mem_fullSimplex_iff] at hx ⊢
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [stdSimplexSwapHomeomorph_coord]
      split_ifs
      · linarith [hx.2]
      · exact hx.1 k
    · simp_rw [stdSimplexSwapHomeomorph_coord]
      rw [sum_ite_eq_add_sum_sub j (1 - ∑ i : Fin n, x i) x]
      linarith [hx.1 j]
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmaps x hx
  · exact ⟨stdSimplexSwapHomeomorph n j y, hmaps y hy,
      stdSimplexSwapHomeomorph_involutive n j y⟩

private lemma measurePreserving_stdSimplexSwapHomeomorph (n : ℕ) (j : Fin n) :
    MeasurePreserving (stdSimplexSwapHomeomorph n j) MeasureTheory.volume MeasureTheory.volume := by
  have hL : MeasurePreserving (stdSimplexSwapEquiv n j) MeasureTheory.volume
      MeasureTheory.volume := by
    refine ⟨(stdSimplexSwapEquiv n j).continuous.measurable, ?_⟩
    change Measure.map ((stdSimplexSwapLinear n j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n))) MeasureTheory.volume = MeasureTheory.volume
    have hdet : LinearMap.det (stdSimplexSwapLinear n j) ≠ 0 := by
      intro h0
      have hdet_abs := abs_det_stdSimplexSwapLinear n j
      simp [h0] at hdet_abs
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar MeasureTheory.volume hdet, abs_inv,
      abs_det_stdSimplexSwapLinear, inv_one, ENNReal.ofReal_one, one_smul]
  exact (measurePreserving_add_left MeasureTheory.volume
    (EuclideanSpace.single j (1 : ℝ))).comp hL

private lemma stdEuclideanSimplex_centroid_apply (n : ℕ) (k : Fin n) :
    (stdEuclideanSimplex n).centroid k = (n + 1 : ℝ)⁻¹ := by
  rw [centroid_eq_smul_sum, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin (n + 1), (stdEuclideanSimplex n).points i) k = 1 := by
    change (EuclideanSpace.projₗ (𝕜 := ℝ) k)
      (∑ i : Fin (n + 1), (stdEuclideanSimplex n).points i) = 1
    rw [map_sum, Fin.sum_univ_succ, stdEuclideanSimplex_points_zero, map_zero, zero_add]
    simp [stdEuclideanSimplex_points_succ, PiLp.single_apply]
  rw [hsum, mul_one]

private lemma integral_fullSimplex_eq_volume_smul_centroid (n : ℕ) :
    ∫ x in TauCeti.fullSimplex n, x ∂MeasureTheory.volume =
      (MeasureTheory.volume.real (TauCeti.fullSimplex n)) • (stdEuclideanSimplex n).centroid := by
  -- Step 1: Verify positive finite volume of `TauCeti.fullSimplex n` and define its centroid `c`.
  have hK_comp : IsCompact (TauCeti.fullSimplex n) := TauCeti.isCompact_fullSimplex n
  have hK_vol : MeasureTheory.volume.real (TauCeti.fullSimplex n) =
      (stdEuclideanSimplex n).volume := by
    rw [← stdEuclideanSimplex_closedSimplex, closedSimplex_eq_closedInterior,
      volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hK_pos : 0 < MeasureTheory.volume.real (TauCeti.fullSimplex n) := by
    rw [hK_vol]
    exact (stdEuclideanSimplex n).volume_pos
  let c : EuclideanSpace ℝ (Fin n) :=
    (MeasureTheory.volume.real (TauCeti.fullSimplex n))⁻¹ •
      ∫ x in TauCeti.fullSimplex n, x ∂MeasureTheory.volume
  -- Step 2: Show `c` is fixed by every vertex-swap involution `stdSimplexSwapHomeomorph n j`.
  have hc_eq : c = (stdEuclideanSimplex n).centroid := by
    have hfixed : ∀ j : Fin n, c = stdSimplexSwapHomeomorph n j c := by
      intro j
      have hmp := measurePreserving_stdSimplexSwapHomeomorph n j
      have hemb := (stdSimplexSwapHomeomorph n j).measurableEmbedding
      have himg := image_stdSimplexSwapHomeomorph_fullSimplex n j
      have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
          (TauCeti.fullSimplex n) MeasureTheory.volume :=
        continuousOn_id.integrableOn_compact hK_comp
      have hint_const : IntegrableOn
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.single j (1 : ℝ))
          (TauCeti.fullSimplex n) MeasureTheory.volume :=
        integrableOn_const hK_comp.measure_lt_top.ne
      have hint_lin : IntegrableOn (fun x ↦ stdSimplexSwapEquiv n j x)
          (TauCeti.fullSimplex n) MeasureTheory.volume :=
        (stdSimplexSwapEquiv n j).continuous.continuousOn.integrableOn_compact hK_comp
      have hcomm :
          ∫ x in TauCeti.fullSimplex n, stdSimplexSwapEquiv n j x ∂MeasureTheory.volume =
            stdSimplexSwapEquiv n j (∫ x in TauCeti.fullSimplex n, x ∂MeasureTheory.volume) :=
        (stdSimplexSwapEquiv n j).toContinuousLinearMap.integral_comp_comm hint_id
      have hint_eq : ∫ y in TauCeti.fullSimplex n, y ∂MeasureTheory.volume =
          (MeasureTheory.volume.real (TauCeti.fullSimplex n)) •
              EuclideanSpace.single j (1 : ℝ) +
            stdSimplexSwapEquiv n j (∫ x in TauCeti.fullSimplex n, x ∂MeasureTheory.volume) := by
        calc
          ∫ y in TauCeti.fullSimplex n, y ∂MeasureTheory.volume
            = ∫ y in stdSimplexSwapHomeomorph n j '' TauCeti.fullSimplex n,
                y ∂MeasureTheory.volume := by
                rw [himg]
          _ = ∫ x in TauCeti.fullSimplex n,
                stdSimplexSwapHomeomorph n j x ∂MeasureTheory.volume :=
                hmp.setIntegral_image_emb hemb (fun y ↦ y) (TauCeti.fullSimplex n)
          _ = ∫ x in TauCeti.fullSimplex n,
                (EuclideanSpace.single j (1 : ℝ) +
                  stdSimplexSwapEquiv n j x) ∂MeasureTheory.volume := by
                refine setIntegral_congr_fun hK_comp.measurableSet fun x _ ↦ rfl
          _ = (∫ _ in TauCeti.fullSimplex n,
                  EuclideanSpace.single j (1 : ℝ) ∂MeasureTheory.volume) +
                ∫ x in TauCeti.fullSimplex n, stdSimplexSwapEquiv n j x ∂MeasureTheory.volume :=
                integral_add hint_const hint_lin
          _ = (MeasureTheory.volume.real (TauCeti.fullSimplex n)) •
                  EuclideanSpace.single j (1 : ℝ) +
                stdSimplexSwapEquiv n j
                  (∫ x in TauCeti.fullSimplex n, x ∂MeasureTheory.volume) := by
                rw [setIntegral_const, hcomm]
      have hsmul := congrArg ((MeasureTheory.volume.real (TauCeti.fullSimplex n))⁻¹ • ·)
        hint_eq
      dsimp only [c] at *
      rw [smul_add, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul,
        ← (stdSimplexSwapEquiv n j).map_smul] at hsmul
      exact hsmul
    -- Step 3: Solve the resulting coordinate equation `c j = 1 - ∑ i, c i = (n + 1)⁻¹`.
    have hcoord : ∀ j : Fin n, c j = 1 - ∑ i : Fin n, c i := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hfixed j)
      simpa [stdSimplexSwapHomeomorph_coord] using hj
    have hsum : ∑ i : Fin n, c i = (n : ℝ) * (1 - ∑ i : Fin n, c i) := by
      calc
        ∑ i : Fin n, c i = ∑ _ : Fin n, (1 - ∑ i : Fin n, c i) :=
            Finset.sum_congr rfl fun j _ ↦ hcoord j
        _ = (n : ℝ) * (1 - ∑ i : Fin n, c i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_val : 1 - ∑ i : Fin n, c i = (n + 1 : ℝ)⁻¹ := by
      have hmul : ((n : ℝ) + 1) * (1 - ∑ i : Fin n, c i) = 1 := by linarith
      exact eq_inv_of_mul_eq_one_right hmul
    ext k
    rw [hcoord k, hsum_val, stdEuclideanSimplex_centroid_apply]
  rw [← hc_eq]
  dsimp only [c]
  rw [smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]

private lemma integral_closedInterior_euclideanSpace (n : ℕ)
    (s : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    ∫ x in s.closedInterior, x ∂MeasureTheory.volume =
      (MeasureTheory.volume.real s.closedInterior) • s.centroid := by
  -- Step 1: Express `s.closedInterior` as an affine image of `TauCeti.fullSimplex n` via
  -- `s.coordMap`.
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := s.coordLinear
  have hL_bij : Function.Bijective L :=
    ⟨s.coordLinear_injective, LinearMap.injective_iff_surjective.mp s.coordLinear_injective⟩
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv
  have hdet_ne : LinearMap.det L ≠ 0 := by
    have hu : IsUnit (LinearMap.det (eL.toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
      rw [← LinearEquiv.coe_det]
      exact Units.isUnit _
    exact hu.ne_zero
  let K : Set (EuclideanSpace ℝ (Fin n)) := TauCeti.fullSimplex n
  have hK_comp : IsCompact K := TauCeti.isCompact_fullSimplex n
  have hclosed_eq : s.closedInterior =
      (Homeomorph.addLeft (s.points 0)) '' (eL '' K) := by
    rw [← s.closedSimplex_eq_closedInterior, ← s.image_coordMap_fullSimplex]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨eL α, ⟨α, hα, rfl⟩, (s.coordMap_eq_add_coordLinear α).symm⟩
    · rintro ⟨z, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨α, hα, s.coordMap_eq_add_coordLinear α⟩
  -- Step 2: Compute `volume.real s.closedInterior` and pushforward of `volume` under `eL`.
  have hvol_eq : MeasureTheory.volume.real s.closedInterior =
      |LinearMap.det L| * MeasureTheory.volume.real K := by
    rw [hclosed_eq]
    have hpre : (Homeomorph.addLeft (s.points 0)) '' (eL '' K) =
        (fun x ↦ (-s.points 0) + x) ⁻¹' (eL '' K) := by
      ext x
      simp [add_comm]
    have hadd : MeasureTheory.volume ((Homeomorph.addLeft (s.points 0)) '' (eL '' K)) =
        MeasureTheory.volume (eL '' K) := by
      rw [hpre, measure_preimage_add]
    have hmap_L : MeasureTheory.volume (eL '' K) =
        ENNReal.ofReal |LinearMap.det L| * MeasureTheory.volume K :=
      Measure.addHaar_image_linearMap MeasureTheory.volume L K
    simp only [Measure.real, hadd, hmap_L, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hmap_vol : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |LinearMap.det L| • Measure.map eL MeasureTheory.volume := by
    rw [show (eL : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = L from rfl]
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar MeasureTheory.volume hdet_ne, smul_smul,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), ENNReal.ofReal_one, one_smul]
  have hint_K : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x) K MeasureTheory.volume :=
    continuousOn_id.integrableOn_compact hK_comp
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ s.points 0) K
      MeasureTheory.volume :=
    integrableOn_const hK_comp.measure_lt_top.ne
  have hint_lin : IntegrableOn (fun x ↦ eL x) K MeasureTheory.volume :=
    eL.continuous.continuousOn.integrableOn_compact hK_comp
  have hcomm : ∫ x in K, eL x ∂MeasureTheory.volume =
      eL (∫ x in K, x ∂MeasureTheory.volume) :=
    eL.toContinuousLinearMap.integral_comp_comm hint_K
  have hcoord_cent : s.coordMap (stdEuclideanSimplex n).centroid = s.centroid := by
    rw [s.coordMap_eq_sum_coordBarycentric, s.centroid_eq_smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    cases i using Fin.cases with
    | zero =>
      rw [coordBarycentric_zero]
      have hsum : ∑ j : Fin n, (stdEuclideanSimplex n).centroid j =
          (n : ℝ) * (n + 1 : ℝ)⁻¹ := by
        simp_rw [stdEuclideanSimplex_centroid_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
      ring
    | succ j =>
      rw [coordBarycentric_succ, stdEuclideanSimplex_centroid_apply]
  -- Step 3: Change variables on the Bochner integral and substitute the standard simplex centroid.
  have hadd_mp := measurePreserving_add_left MeasureTheory.volume (s.points 0)
  have hadd_emb := (Homeomorph.addLeft (s.points 0)).measurableEmbedding
  have heL_emb := eL.toHomeomorph.measurableEmbedding
  calc
    ∫ x in s.closedInterior, x ∂MeasureTheory.volume
      = ∫ y in (Homeomorph.addLeft (s.points 0)) '' (eL '' K), y ∂MeasureTheory.volume := by
          rw [hclosed_eq]
    _ = ∫ z in eL '' K, (s.points 0 + z) ∂MeasureTheory.volume :=
          hadd_mp.setIntegral_image_emb hadd_emb (fun y ↦ y) (eL '' K)
    _ = ∫ z in eL '' K, (s.points 0 + z) ∂(ENNReal.ofReal |LinearMap.det L| •
          Measure.map eL MeasureTheory.volume) := by
          conv_lhs => rw [hmap_vol]
    _ = |LinearMap.det L| •
          ∫ z in eL '' K, (s.points 0 + z) ∂Measure.map eL MeasureTheory.volume := by
          rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = |LinearMap.det L| • ∫ x in eL ⁻¹' (eL '' K), (s.points 0 + eL x) ∂MeasureTheory.volume := by
          simpa using congrArg (|LinearMap.det L| • ·)
            (heL_emb.setIntegral_map (fun z ↦ s.points 0 + z) (eL '' K))
    _ = |LinearMap.det L| • ∫ x in K, (s.points 0 + eL x) ∂MeasureTheory.volume := by
          rw [eL.injective.preimage_image]
    _ = |LinearMap.det L| •
          ((∫ _ in K, s.points 0 ∂MeasureTheory.volume) +
            ∫ x in K, eL x ∂MeasureTheory.volume) := by
          rw [integral_add hint_const hint_lin]
    _ = |LinearMap.det L| •
          ((MeasureTheory.volume.real K) • s.points 0 +
            eL (∫ x in K, x ∂MeasureTheory.volume)) := by
          rw [setIntegral_const, hcomm]
    _ = |LinearMap.det L| •
          ((MeasureTheory.volume.real K) • s.points 0 +
            eL ((MeasureTheory.volume.real K) • (stdEuclideanSimplex n).centroid)) := by
          rw [integral_fullSimplex_eq_volume_smul_centroid]
    _ = (|LinearMap.det L| * MeasureTheory.volume.real K) •
          (s.points 0 + eL ((stdEuclideanSimplex n).centroid)) := by
          rw [eL.map_smul, ← smul_add, smul_smul]
    _ = (MeasureTheory.volume.real s.closedInterior) • s.centroid := by
          rw [← hvol_eq, ← hcoord_cent, s.coordMap_eq_add_coordLinear]
          rfl

/-- For every Euclidean $n$-simplex $s$ in a finite-dimensional real inner product space $V$,
the $n$-dimensional Hausdorff Bochner integral of the identity over `s.closedInterior` equals
`μHE[n].real s.closedInterior • s.centroid`. -/
theorem integral_closedInterior_eq_volume_smul_centroid {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (s : Simplex ℝ V n) :
    ∫ x in s.closedInterior, x ∂μHE[n] = (μHE[n].real s.closedInterior) • s.centroid := by
  -- Step 1: Identify `affineSpan ℝ (Set.range s.points)` with `EuclideanSpace ℝ (Fin n)`.
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let S : AffineSubspace ℝ V := affineSpan ℝ (Set.range s.points)
  have : Nonempty S := ⟨⟨s.points 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩⟩
  have hn : Module.finrank ℝ S.direction = n := by
    rw [direction_affineSpan]
    exact s.independent.finrank_vectorSpan (Fintype.card_fin (n + 1))
  let b : OrthonormalBasis (Fin n) ℝ S.direction :=
    (stdOrthonormalBasis ℝ S.direction).reindex (finCongr hn)
  let p₀ : S := ⟨s.points 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩
  let g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] S :=
    b.repr.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p₀)
  let ι : EuclideanSpace ℝ (Fin n) →ᵃⁱ[ℝ] V := S.subtypeₐᵢ.comp g.toAffineIsometry
  let s' : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
    (s.restrict S le_rfl).map g.symm.toAffineMap g.symm.injective
  have hs_eq : s'.map ι.toAffineMap ι.injective = s := by
    ext i
    simp [s', ι]
  have hclosed_img : s.closedInterior = ι '' s'.closedInterior := by
    conv_lhs => rw [← hs_eq]
    exact s'.closedInterior_map ι.injective
  have hcent_img : s.centroid = ι s'.centroid := by
    conv_lhs => rw [← hs_eq]
    exact s'.centroid_map ι.toAffineMap ι.injective
  -- Step 2: Transport the Hausdorff integral from `s'` to `s` via `ι`.
  have hK_comp : IsCompact s'.closedInterior := by
    rw [← s'.closedSimplex_eq_closedInterior]
    exact s'.isCompact_closedSimplex
  have hlt : μHE[n] s'.closedInterior ≠ ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact hK_comp.measure_lt_top.ne
  have hvol_eq : μHE[n].real s.closedInterior = MeasureTheory.volume.real s'.closedInterior := by
    rw [hclosed_img, Measure.real, Measure.real,
      ι.isometry.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  calc
    ∫ x in s.closedInterior, x ∂μHE[n]
      = ∫ y in ι '' s'.closedInterior, y ∂μHE[n] := by rw [hclosed_img]
    _ = ι.linearIsometry (∫ x in s'.closedInterior, x ∂μHE[n]) +
          (μHE[n].real s'.closedInterior) • ι 0 :=
          EuclideanGeometry.setIntegral_image_affineIsometry n ι hK_comp hlt
    _ = ι.linearIsometry ((MeasureTheory.volume.real s'.closedInterior) • s'.centroid) +
          (MeasureTheory.volume.real s'.closedInterior) • ι 0 := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
            integral_closedInterior_euclideanSpace]
    _ = (MeasureTheory.volume.real s'.closedInterior) • (ι.linearIsometry s'.centroid + ι 0) := by
          rw [ι.linearIsometry.map_smul, ← smul_add]
    _ = (μHE[n].real s.closedInterior) • s.centroid := by
          rw [← hvol_eq, ← EuclideanGeometry.affineIsometry_apply_eq, ← hcent_img]

/-- The $n$-dimensional Hausdorff centroid of the closed interior of any Euclidean $n$-simplex $s$
in a finite-dimensional real inner product space equals its vertex centroid `s.centroid`. -/
theorem hausdorffCentroid_closedInterior_eq_centroid {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (s : Simplex ℝ V n) :
    EuclideanGeometry.hausdorffCentroid n s.closedInterior = s.centroid := by
  have hpos : 0 < μHE[n].real s.closedInterior := by
    rw [← s.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
    exact s.volume_pos
  rw [EuclideanGeometry.hausdorffCentroid_def,
    s.integral_closedInterior_eq_volume_smul_centroid,
    smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Specialization of `Affine.Simplex.hausdorffCentroid_closedInterior_eq_centroid` to the
canonical Euclidean $n$-simplex `stdEuclideanSimplex n` (whose closed interior is
`TauCeti.fullSimplex n`). -/
theorem hausdorffCentroid_stdEuclideanSimplex (n : ℕ) :
    EuclideanGeometry.hausdorffCentroid n (TauCeti.fullSimplex n) =
      (stdEuclideanSimplex n).centroid := by
  rw [← stdEuclideanSimplex_closedSimplex, closedSimplex_eq_closedInterior]
  exact (stdEuclideanSimplex n).hausdorffCentroid_closedInterior_eq_centroid

end HausdorffCentroid

end Affine.Simplex
