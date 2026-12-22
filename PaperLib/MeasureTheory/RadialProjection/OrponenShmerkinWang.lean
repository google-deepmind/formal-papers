module

public import PaperLib.Meta.Megatheorem
public import PaperLib.MeasureTheory.RadialProjection.Basic

import PaperLib.Analysis.TwoEndsFurstenberg.FurstenbergSet
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.RadialProjection.VisibilityEnergy

/-!
# Mattila–Orponen and Orponen–Shmerkin–Wang Euclidean Radial Projection Pillars

This module proves the Mattila–Orponen radial visibility theorem on `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms, declares the single unified two-set Orponen–Shmerkin–Wang higher-dimensional
radial projection pillar (`PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet`), and
deduces from it—via Frostman compact extraction and Borel measurability of compact sub-threshold
radial projection loci—both the Orponen–Shmerkin–Wang small-set theorem (resolving the
Liu–Orponen conjecture), Liu's continuous small-set radial projection bound, the coordinate-subspace
exact dimension corollary, and the Orponen–Shmerkin–Wang large-set (Falconer-type) radial projection
theorem together with their real-valued Hausdorff dimension interfaces:

- **Mattila–Orponen radial visibility theorem**: for any Borel subset `E` of
  `EuclideanSpace ℝ (Fin d)` with `ENNReal.ofReal (d - 1) < dimH E`, the set of centers `y` from
  which `EuclideanSpace.radialProjSet y E` has `(d - 1)`-dimensional Hausdorff measure zero has
  Hausdorff dimension at most `ENNReal.ofReal (2 * (d - 1) - (dimH E).toReal)`.
- **Orponen–Shmerkin–Wang two-set higher-dimensional radial projection pillar**: for integers
  `1 ≤ k < d` and Borel subsets `X, Y` of `EuclideanSpace ℝ (Fin d)` with `X` nonempty and
  `(k : ℝ≥0∞) < max (dimH X) (dimH Y)`, the supremum of `dimH (radialProjSet x Y)` over `x ∈ X` is
  at least `ENNReal.ofReal (min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k))`.
- **Orponen–Shmerkin–Wang small-set radial projection theorem**: deduced for integers `k < d` and
  any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with `k - 1 < (dimH E).toReal ≤ k`.
- **Liu's small-set radial projection bound**: deduced for `1 ≤ d` and any Borel subset `E` with
  `(dimH E).toReal ≤ d - 1` by setting `k = ⌈(dimH E).toReal⌉₊`.
- **Orponen–Shmerkin–Wang large-set radial projection theorem**: deduced for any Borel subset `E`
  with `ENNReal.ofReal (d - 1) < dimH E` and any threshold `s ≤ d - 1`.

Unconditional boundary regimes (`d = 1`, `dimH E = 0`, and nonpositive target exponents) and planar
and coordinate-subspace hypothesis-sharpness witnesses under standard Lean axioms are proved in
`PaperLib.MeasureTheory.RadialProjection.Basic`; base-case and hypothesis-sharpness checks for the
two-set pillar under standard Lean axioms are proved privately in this module.

## Main results

- `MeasureTheory.mattila_orponen_radialProj_hausdorffMeasure_zero`,
  `MeasureTheory.toReal_dimH_radialProj_hausdorffMeasure_zero_le_max`,
  `MeasureTheory.toReal_dimH_radialProj_hausdorffMeasure_zero_le`: Mattila–Orponen radial
  visibility theorem (proved unconditionally under standard Lean axioms in `VisibilityEnergy`) and
  real-valued Hausdorff dimension corollaries.
- `PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet`: unified Orponen–Shmerkin–Wang
  two-set higher-dimensional radial projection pillar.
- `MeasureTheory.orponen_shmerkin_wang_radialProj_small`,
  `MeasureTheory.toReal_dimH_radialProj_lt_self_le`,
  `MeasureTheory.dimH_radialProj_exceptional_coordSubspace_eq`: Orponen–Shmerkin–Wang small-set
  radial projection theorem (deduced from `orponen_shmerkin_wang_radialProj_twoSet`), real-valued
  interface, and exact dimension `k` on `k`-dimensional coordinate subspaces.
- `MeasureTheory.liu_radialProj_dimH_le`, `MeasureTheory.toReal_liu_radialProj_dimH_le`: Liu's
  continuous small-set radial projection bound in `ℝ≥0∞` and `ℝ`.
- `MeasureTheory.orponen_shmerkin_wang_radialProj_large`,
  `MeasureTheory.toReal_dimH_radialProj_lt_le_max`,
  `MeasureTheory.toReal_dimH_radialProj_lt_le`: Orponen–Shmerkin–Wang large-set radial projection
  theorem (deduced from `orponen_shmerkin_wang_radialProj_twoSet`) and real-valued sub-threshold
  dimension corollaries.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, Cambridge, 1995, ISBN `0-521-46576-1`,
  DOI `10.1017/cbo9780511623813`, Chapter 9.
- P. Mattila and T. Orponen, *Hausdorff dimension, intersections of projections and exceptional
  plane sections*, Proc. Amer. Math. Soc. 144(8) (2016), 3419–3430, DOI `10.1090/proc/12985`,
  Theorem 1.1.
- B. Liu, *On Hausdorff dimension of radial projections*, Rev. Mat. Iberoam. 37(4) (2021),
  1307–1319 (published online 2020), DOI `10.4171/rmi/1227`.
- T. Orponen, P. Shmerkin, and H. Wang, *Kaufman and Falconer estimates for radial projections and
  a continuum version of Beck's theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201,
  DOI `10.1007/s00039-024-00660-3`, higher-dimensions section.
* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Unified Orponen–Shmerkin–Wang two-set higher-dimensional radial projection pillar -/

/-- **Orponen–Shmerkin–Wang two-set higher-dimensional radial projection theorem**
(T. Orponen, P. Shmerkin, and H. Wang, *Kaufman and Falconer estimates for radial projections and
a continuum version of Beck's theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201,
DOI `10.1007/s00039-024-00660-3`, higher-dimensions section; combined with Marstrand–Mattila
orthogonal projection in P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
Cambridge Studies in Advanced Mathematics 44, Cambridge Univ. Press, 1995, ISBN `0-521-46576-1`,
DOI `10.1017/cbo9780511623813`, Ch. 9).

For integers `1 ≤ k < d` and Borel measurable subsets `X, Y` of `EuclideanSpace ℝ (Fin d)` with
`X` nonempty and `(k : ℝ≥0∞) < max (dimH X) (dimH Y)`, the supremum of the Hausdorff dimensions
of the spherical radial projections `EuclideanSpace.radialProjSet x Y` over centers `x ∈ X`
satisfies
`ENNReal.ofReal (min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k)) ≤
  ⨆ x ∈ X, dimH (EuclideanSpace.radialProjSet x Y)`. -/
megatheorem orponen_shmerkin_wang_radialProj_twoSet {d k : ℕ} (hk1 : 1 ≤ k) (hk : k < d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hX_ne : X.Nonempty) (hdim : (k : ℝ≥0∞) < max (dimH X) (dimH Y)) :
    ENNReal.ofReal
        (min ((dimH X).toReal + (dimH Y).toReal - k) (min (dimH Y).toReal k)) ≤
      ⨆ x ∈ X, dimH (EuclideanSpace.radialProjSet x Y)

/-! ### Standard-Lean-axioms base case and hypothesis-sharpness checks -/

/-- Unconditional standard-Lean-axioms base case of `orponen_shmerkin_wang_radialProj_twoSet` in
`ℝ²` (`d = 2`, `k = 1`, `X = {0}`, `Y = Metric.closedBall 0 1`): all hypotheses hold jointly and
the bound is attained with equality (`1 ≤ 1`). -/
private theorem base_case_radialProj_twoSet_closedBall :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    MeasurableSet X ∧ MeasurableSet Y ∧ X.Nonempty ∧
      ((1 : ℕ) : ℝ≥0∞) < max (dimH X) (dimH Y) ∧
      ENNReal.ofReal
          (min ((dimH X).toReal + (dimH Y).toReal - (1 : ℕ)) (min (dimH Y).toReal (1 : ℕ))) ≤
        ⨆ x ∈ X, dimH (EuclideanSpace.radialProjSet x Y) := by
  intro X Y
  have hX_meas : MeasurableSet X := measurableSet_singleton 0
  have hY_meas : MeasurableSet Y := Metric.isClosed_closedBall.measurableSet
  have hX_ne : X.Nonempty := singleton_nonempty 0
  have hne_int : (interior Y).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hdimY : dimH Y = 2 := by
    rw [Real.dimH_of_nonempty_interior hne_int, finrank_euclideanSpace_fin]
    norm_num
  have hdimX : dimH X = 0 := dimH_singleton 0
  have hmax : ((1 : ℕ) : ℝ≥0∞) < max (dimH X) (dimH Y) := by
    rw [hdimX, hdimY]
    norm_num
  have hproj_univ : EuclideanSpace.radialProjSet (0 : EuclideanSpace ℝ (Fin 2)) Y = univ := by
    ext u
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hmem := u.property
      simp only [Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    simp only [EuclideanSpace.mem_radialProjSet_iff, mem_univ, iff_true, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨(u : EuclideanSpace ℝ (Fin 2)), ⟨?_, ?_⟩, ?_⟩
    · simp [Y, Metric.mem_closedBall, dist_zero_right, hu1]
    · intro h0
      simp [h0] at hu1
    · simp [EuclideanSpace.radialProj_def, hu1]
  have hdim_proj : dimH (EuclideanSpace.radialProjSet (0 : EuclideanSpace ℝ (Fin 2)) Y) = 1 := by
    rw [← dimH_image_coe_radialProjSet, hproj_univ, image_univ, Subtype.range_coe,
      dimH_sphere_eq 0 zero_lt_one, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hX_meas, hY_meas, hX_ne, hmax, ?_⟩
  rw [hdimX, hdimY]
  have hlhs : ENNReal.ofReal
      (min ((0 : ℝ≥0∞).toReal + (2 : ℝ≥0∞).toReal - ((1 : ℕ) : ℝ))
        (min (2 : ℝ≥0∞).toReal ((1 : ℕ) : ℝ))) = 1 := by
    norm_num
  rw [hlhs]
  refine le_iSup₂_of_le (0 : EuclideanSpace ℝ (Fin 2)) (mem_singleton 0) ?_
  rw [hdim_proj]

/-- Hypothesis-sharpness counterexample under standard Lean axioms showing that `X.Nonempty` cannot
be dropped from `orponen_shmerkin_wang_radialProj_twoSet` (`d = 2`, `k = 1`, `X = ∅`, `Y = univ`).
-/
private theorem sharpness_radialProj_twoSet_empty :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := univ
    MeasurableSet X ∧ MeasurableSet Y ∧
      ((1 : ℕ) : ℝ≥0∞) < max (dimH X) (dimH Y) ∧
      ¬ (ENNReal.ofReal
            (min ((dimH X).toReal + (dimH Y).toReal - (1 : ℕ)) (min (dimH Y).toReal (1 : ℕ))) ≤
          ⨆ x ∈ X, dimH (EuclideanSpace.radialProjSet x Y)) := by
  intro X Y
  have hdimX : dimH X = 0 := dimH_empty
  have hdimY : dimH Y = 2 := by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨MeasurableSet.empty, MeasurableSet.univ, ?_, ?_⟩
  · rw [hdimX, hdimY]
    norm_num
  · rw [hdimX, hdimY]
    simp [X]

/-- Hypothesis-sharpness counterexample under standard Lean axioms showing that the strict
inequality `(k : ℝ≥0∞) < max (dimH X) (dimH Y)` cannot be weakened to `≤` (`d = 2`, `k = 1`,
`X = Y = ℝ × {0}`). -/
private theorem sharpness_radialProj_twoSet_coordLine :
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, 1 ≤ i.val → x i = 0}
    MeasurableSet L ∧ L.Nonempty ∧
      max (dimH L) (dimH L) = ((1 : ℕ) : ℝ≥0∞) ∧
      ¬ (ENNReal.ofReal
            (min ((dimH L).toReal + (dimH L).toReal - (1 : ℕ)) (min (dimH L).toReal (1 : ℕ))) ≤
          ⨆ x ∈ L, dimH (EuclideanSpace.radialProjSet x L)) := by
  intro L
  obtain ⟨hmeas, hdim, _⟩ :=
    le_dimH_radialProj_exceptional_coordSubspace (d := 2) (k := 1) le_rfl one_lt_two
  have hne : L.Nonempty := ⟨0, fun _ _ ↦ rfl⟩
  refine ⟨hmeas, hne, by rw [hdim, max_self], ?_⟩
  rw [hdim]
  have hrhs : (⨆ x ∈ L, dimH (EuclideanSpace.radialProjSet x L)) = 0 := by
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) bot_le
    have hsub : Subtype.val '' EuclideanSpace.radialProjSet x L ⊆
        {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (-1 : ℝ)} := by
      rintro v ⟨u, hu, rfl⟩
      rcases EuclideanSpace.mem_radialProjSet_iff.mp hu with ⟨y, ⟨hyL, hyx⟩, hux⟩
      rw [hux, EuclideanSpace.radialProj_def]
      have h1 : y 1 = 0 := hyL 1 le_rfl
      have hx1 : x 1 = 0 := hx 1 le_rfl
      have hne0 : y 0 - x 0 ≠ 0 := by
        intro h0
        apply hyx
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · simp [h1, hx1]
      have hnorm : ‖y - x‖ = |y 0 - x 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, h1, hx1, Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · right
        ext i
        fin_cases i
        · change ‖y - x‖⁻¹ * (y 0 - x 0) =
            (EuclideanSpace.single 0 (-1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0
          rw [hnorm, abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hne0]
          simp
        · simp [h1, hx1]
      · left
        ext i
        fin_cases i
        · simp [hnorm, abs_of_pos hgt, inv_mul_cancel₀ hne0]
        · simp [h1, hx1]
    calc dimH (EuclideanSpace.radialProjSet x L)
        = dimH (Subtype.val '' EuclideanSpace.radialProjSet x L) :=
          (dimH_image_coe_radialProjSet x L).symm
      _ ≤ dimH ({EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (-1 : ℝ)} :
            Set (EuclideanSpace ℝ (Fin 2))) := dimH_mono hsub
      _ = 0 := (Set.to_countable _).dimH_zero
  rw [hrhs]
  norm_num

end PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### Private real-to-extended-real conversion helpers -/

private lemma ofReal_sub_one_lt_dimH {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hdim : (d : ℝ) - 1 < (dimH E).toReal) :
    ENNReal.ofReal ((d : ℝ) - 1) < dimH E := by
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (dimH E).toReal := by linarith
  calc ENNReal.ofReal ((d : ℝ) - 1)
      < ENNReal.ofReal (dimH E).toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdim
    _ = dimH E := ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne

private lemma toReal_le_max_zero_of_le_ofReal {a : ℝ≥0∞} {x : ℝ}
    (h : a ≤ ENNReal.ofReal x) :
    a.toReal ≤ max 0 x := by
  calc a.toReal ≤ (ENNReal.ofReal x).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ ≤ max 0 x := by
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.toReal_ofReal hx, max_eq_right hx]
      · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.toReal_zero, max_eq_left hx]

/-! ### Private Borel measurability of compact sub-threshold radial projection loci -/

private def radialProjShell {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u | ∃ x ∈ K, r ≤ ‖x - y‖ ∧ (u : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.radialProj y x}

private lemma radialProjSet_eq_iUnion_radialProjShell {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace.radialProjSet y K =
      ⋃ k : ℕ, radialProjShell y K (((k : ℝ) + 1)⁻¹) := by
  ext u
  simp only [EuclideanSpace.mem_radialProjSet_iff, Set.mem_sdiff, mem_iUnion,
    radialProjShell, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxK, hx_not⟩, hux⟩
    have hxy : x ≠ y := by simpa using hx_not
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x - y‖⁻¹
    refine ⟨k, x, hxK, ?_, hux⟩
    exact inv_le_of_inv_le₀ hpos (hk.le.trans (by linarith))
  · rintro ⟨k, x, hxK, hle, hux⟩
    have hpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hxy : x ≠ y := fun h ↦ by simp [h] at hle; linarith
    exact ⟨x, ⟨hxK, by simpa using hxy⟩, hux⟩

private lemma isCompact_radialProjShell {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsCompact (radialProjShell y K r) := by
  let K' : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | r ≤ ‖x - y‖}
  have hK'_comp : IsCompact K' :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hcont : ContinuousOn (EuclideanSpace.radialProj y) K' := by
    intro x hx
    have hne : ‖x - y‖ ≠ 0 := (hr.trans_le hx.2).ne'
    have hsub : ContinuousWithinAt (fun z ↦ z - y) K' x :=
      (continuous_id.sub continuous_const).continuousWithinAt
    exact (hsub.norm.inv₀ hne).smul hsub
  have himg_comp : IsCompact (EuclideanSpace.radialProj y '' K') :=
    hK'_comp.image_of_continuousOn hcont
  have himg_eq : Subtype.val '' radialProjShell y K r = EuclideanSpace.radialProj y '' K' := by
    ext v
    simp only [mem_image, radialProjShell, mem_ofPred_eq, K', mem_inter_iff]
    constructor
    · rintro ⟨u, ⟨x, hxK, hxr, hux⟩, rfl⟩
      exact ⟨x, ⟨hxK, hxr⟩, hux.symm⟩
    · rintro ⟨x, ⟨hxK, hxr⟩, rfl⟩
      have hxy : x ≠ y := fun h ↦ by simp [h] at hxr; linarith
      exact ⟨⟨EuclideanSpace.radialProj y x, EuclideanSpace.radialProj_mem_sphere_of_ne hxy⟩,
        ⟨x, hxK, hxr, rfl⟩, rfl⟩
  rw [← himg_eq] at himg_comp
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr himg_comp

private lemma isOpen_radialProjShell_subset {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hU : IsOpen U) :
    IsOpen {y : EuclideanSpace ℝ (Fin d) | radialProjShell y K r ⊆ U} := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have heq : {y : EuclideanSpace ℝ (Fin d) | radialProjShell y K r ⊆ Subtype.val ⁻¹' W} =
      {y : EuclideanSpace ℝ (Fin d) | ∃ x ∈ K, r ≤ ‖x - y‖ ∧
        EuclideanSpace.radialProj y x ∉ W}ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, Classical.not_not]
    constructor
    · intro hsub x hxK hxr
      have hxy : x ≠ y := fun h ↦ by simp [h] at hxr; linarith
      let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨EuclideanSpace.radialProj y x, EuclideanSpace.radialProj_mem_sphere_of_ne hxy⟩
      exact hsub (a := u) ⟨x, hxK, hxr, rfl⟩
    · rintro hall u ⟨x, hxK, hxr, hux⟩
      change (u : EuclideanSpace ℝ (Fin d)) ∈ W
      rw [hux]
      exact hall x hxK hxr
  rw [heq, isOpen_compl_iff]
  refine IsSeqClosed.isClosed fun yseq y₀ hyC hy_lim ↦ ?_
  choose xseq hxK hxr hxW using hyC
  obtain ⟨x₀, hx₀K, φ, hφ, hx_lim⟩ := hK.tendsto_subseq hxK
  have hdiff_lim : Tendsto (fun j ↦ xseq (φ j) - yseq (φ j)) atTop (𝓝 (x₀ - y₀)) :=
    hx_lim.sub (hy_lim.comp hφ.tendsto_atTop)
  have hnorm_lim : Tendsto (fun j ↦ ‖xseq (φ j) - yseq (φ j)‖) atTop (𝓝 ‖x₀ - y₀‖) :=
    hdiff_lim.norm
  have hxr₀ : r ≤ ‖x₀ - y₀‖ := ge_of_tendsto' hnorm_lim fun j ↦ hxr (φ j)
  have hne₀ : ‖x₀ - y₀‖ ≠ 0 := (hr.trans_le hxr₀).ne'
  have hproj_lim : Tendsto (fun j ↦ EuclideanSpace.radialProj (yseq (φ j)) (xseq (φ j)))
      atTop (𝓝 (EuclideanSpace.radialProj y₀ x₀)) := by
    simp only [EuclideanSpace.radialProj_def]
    exact (hnorm_lim.inv₀ hne₀).smul hdiff_lim
  have hx₀W : EuclideanSpace.radialProj y₀ x₀ ∉ W :=
    hW.isClosed_compl.mem_of_tendsto hproj_lim (Eventually.of_forall fun j ↦ hxW (φ j))
  exact ⟨x₀, hx₀K, hxr₀, hx₀W⟩

private def IsSmallSphereBallCover {d : ℕ} (r δ ε : ℝ)
    (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ρ : Fin N → ℝ),
    (∀ i, 0 < ρ i ∧ 2 * ρ i ≤ δ) ∧
    (∑ i, (2 * ρ i) ^ r) < ε ∧
    U = ⋃ i, Metric.ball (c i) (ρ i)

private lemma isOpen_of_isSmallSphereBallCover {d : ℕ} {r δ ε : ℝ}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsSmallSphereBallCover r δ ε U) : IsOpen U := by
  rcases hU with ⟨_, _, _, _, _, rfl⟩
  exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball

private lemma ediam_ball_le_ofReal {X : Type*} [PseudoMetricSpace X] (x : X) {ρ : ℝ} :
    Metric.ediam (Metric.ball x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ = dist a x + dist b x := by rw [dist_comm x b]
    _ ≤ ρ + ρ := add_le_add (le_of_lt (Metric.mem_ball.mp ha)) (le_of_lt (Metric.mem_ball.mp hb))
    _ = 2 * ρ := by ring

private lemma hausdorffMeasure_eq_zero_iff_isSmallSphereBallCover {d : ℕ} {r : ℝ} (hr : 0 < r)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hS : IsCompact S) :
    μH[r] S = 0 ↔
      ∀ m : ℕ, ∃ U, IsSmallSphereBallCover r (((m : ℝ) + 1)⁻¹) (((m : ℝ) + 1)⁻¹) U ∧ S ⊆ U := by
  constructor
  · intro hzero m
    set η : ℝ := ((m : ℝ) + 1)⁻¹
    have hη_pos : 0 < η := by positivity
    set δ₀ : ℝ≥0∞ := ENNReal.ofReal (η / 4)
    have hδ₀_pos : 0 < δ₀ := ENNReal.ofReal_pos.mpr (by positivity)
    have hinf_zero :
        (⨅ (t : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
          (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ₀),
          ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ r) = 0 := by
      have hle : (⨅ (t : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
          (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ₀),
          ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ r) ≤ μH[r] S := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂_of_le δ₀ hδ₀_pos le_rfl
      exact le_antisymm (hle.trans_eq hzero) bot_le
    have h4r_pos : 0 < (4 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hε_pos : 0 < η / (2 * (4 : ℝ) ^ r) := by positivity
    have hinf_lt :
        (⨅ (t : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
          (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ₀),
          ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ r) <
        ENNReal.ofReal (η / (2 * (4 : ℝ) ^ r)) := by
      rw [hinf_zero]
      exact ENNReal.ofReal_pos.mpr hε_pos
    simp only [iInf_lt_iff] at hinf_lt
    rcases hinf_lt with ⟨t, hSt, htdiam, htsum⟩
    let a : ℕ → ℝ := fun n ↦ min (η / 4) ((η / (4 * (2 : ℝ) ^ (n + 1))) ^ r⁻¹ / 4)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ by
      refine lt_min (by positivity) ?_
      have hnum : 0 < η / (4 * (2 : ℝ) ^ (n + 1)) := by positivity
      exact div_pos (Real.rpow_pos_of_pos hnum _) (by norm_num)
    have ha_le_quarter : ∀ n, a n ≤ η / 4 := fun n ↦ min_le_left _ _
    have ha_pow : ∀ n, (4 * a n) ^ r ≤ η / (4 * (2 : ℝ) ^ (n + 1)) := fun n ↦ by
      have h1 : 4 * a n ≤ (η / (4 * (2 : ℝ) ^ (n + 1))) ^ r⁻¹ := by
        have hmin := min_le_right (η / 4) ((η / (4 * (2 : ℝ) ^ (n + 1))) ^ r⁻¹ / 4)
        linarith
      calc (4 * a n) ^ r ≤ ((η / (4 * (2 : ℝ) ^ (n + 1))) ^ r⁻¹) ^ r :=
            Real.rpow_le_rpow (by linarith [ha_pos n]) h1 hr.le
        _ = η / (4 * (2 : ℝ) ^ (n + 1)) :=
            Real.rpow_inv_rpow (by positivity) hr.ne'
    let I : Set ℕ := {n | (t n).Nonempty}
    choose xc hxc using fun n : I ↦ n.property
    let ρ : I → ℝ := fun n ↦ (Metric.ediam (t n.val)).toReal + a n.val
    have hρ_pos : ∀ n : I, 0 < ρ n := fun n ↦ by
      dsimp only [ρ]
      linarith [ENNReal.toReal_nonneg (a := Metric.ediam (t n.val)), ha_pos n.val]
    have hρ_le : ∀ n : I, 2 * ρ n ≤ η := fun n ↦ by
      have hd_le : (Metric.ediam (t n.val)).toReal ≤ η / 4 := by
        have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htdiam n.val)
        rwa [ENNReal.toReal_ofReal (by positivity)] at hmono
      dsimp only [ρ]
      linarith [ha_le_quarter n.val]
    have hS_sub : S ⊆ ⋃ n : I, Metric.ball (xc n) (ρ n) := by
      intro x hxS
      rcases mem_iUnion.mp (hSt hxS) with ⟨n, hxn⟩
      refine mem_iUnion.mpr ⟨⟨n, ⟨x, hxn⟩⟩, ?_⟩
      rw [Metric.mem_ball]
      have hne_top : Metric.ediam (t n) ≠ ⊤ :=
        ((htdiam n).trans_lt ENNReal.ofReal_lt_top).ne
      have hdist : dist x (xc ⟨n, ⟨x, hxn⟩⟩) ≤ (Metric.ediam (t n)).toReal := by
        rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
        exact ENNReal.toReal_mono hne_top (Metric.edist_le_ediam_of_mem hxn (hxc ⟨n, ⟨x, hxn⟩⟩))
      dsimp only [ρ]
      linarith [ha_pos n]
    obtain ⟨F, hSF⟩ := hS.elim_finite_subcover (fun n : I ↦ Metric.ball (xc n) (ρ n))
      (fun _ ↦ Metric.isOpen_ball) hS_sub
    let e := F.equivFin
    refine ⟨⋃ i : Fin F.card, Metric.ball (xc (e.symm i).val) (ρ (e.symm i).val),
      ⟨F.card, fun i ↦ xc (e.symm i).val, fun i ↦ ρ (e.symm i).val,
        fun i ↦ ⟨hρ_pos _, hρ_le _⟩, ?_, rfl⟩, ?_⟩
    · rw [Fintype.sum_equiv e.symm _ (fun n : F ↦ (2 * ρ n.val) ^ r) (fun _ ↦ rfl),
        Finset.univ_eq_attach, Finset.sum_attach F (fun n ↦ (2 * ρ n) ^ r)]
      have hterm : ∀ n ∈ F, (2 * ρ n) ^ r ≤
          (4 : ℝ) ^ r * ((Metric.ediam (t n.val)).toReal) ^ r + (4 * a n.val) ^ r := fun n _ ↦ by
        set u : ℝ := (Metric.ediam (t n.val)).toReal
        set v : ℝ := a n.val
        have hu : 0 ≤ u := ENNReal.toReal_nonneg
        have hv : 0 ≤ v := (ha_pos n.val).le
        have h2 : 2 * (u + v) ≤ max (4 * u) (4 * v) := by
          rcases le_total u v with huv | hvu
          · exact le_trans (by linarith) (le_max_right _ _)
          · exact le_trans (by linarith) (le_max_left _ _)
        calc (2 * (u + v)) ^ r ≤ (max (4 * u) (4 * v)) ^ r :=
              Real.rpow_le_rpow (by linarith) h2 hr.le
          _ ≤ (4 * u) ^ r + (4 * v) ^ r := by
              rcases le_total (4 * u) (4 * v) with hle | hle
              · rw [max_eq_right hle]
                linarith [Real.rpow_nonneg (by linarith : 0 ≤ 4 * u) r]
              · rw [max_eq_left hle]
                linarith [Real.rpow_nonneg (by linarith : 0 ≤ 4 * v) r]
          _ = (4 : ℝ) ^ r * u ^ r + (4 * v) ^ r := by
              rw [Real.mul_rpow (by norm_num) hu]
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      have hF_diam : ∑ n ∈ F, ((Metric.ediam (t n.val)).toReal) ^ r < η / (2 * (4 : ℝ) ^ r) := by
        have hF_enn : ENNReal.ofReal (∑ n ∈ F, ((Metric.ediam (t n.val)).toReal) ^ r) ≤
            ∑' k, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ r := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg r)]
          let G : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
          have hG : ∑ n ∈ F, ENNReal.ofReal (((Metric.ediam (t n.val)).toReal) ^ r) =
              ∑ k ∈ G, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ r := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hn : (t n.val).Nonempty := n.property
            simp only [Function.Embedding.coeFn_mk]
            rw [ciSup_pos hn]
            have hne_top : Metric.ediam (t n.val) ≠ ⊤ :=
              ((htdiam n.val).trans_lt ENNReal.ofReal_lt_top).ne
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
              ENNReal.ofReal_toReal hne_top]
          rw [hG]
          exact CompleteLattice.summable.sum_le_tsum G (fun _ _ ↦ zero_le)
        exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp (hF_enn.trans_lt htsum)
      have hF_a : ∑ n ∈ F, (4 * a n.val) ^ r ≤ η / 4 := by
        let G : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
        have h1 : ∑ n ∈ F, (4 * a n.val) ^ r ≤ ∑ k ∈ G, η / (4 * (2 : ℝ) ^ (k + 1)) := by
          rw [Finset.sum_map]
          exact Finset.sum_le_sum fun n _ ↦ ha_pow n.val
        have hgeom : Summable (fun k : ℕ ↦ (η / 4) * ((1 / 2 : ℝ) ^ (k + 1))) :=
          ((summable_geometric_two).comp_injective (add_left_injective 1)).mul_left (η / 4)
        have h2 : ∑ k ∈ G, η / (4 * (2 : ℝ) ^ (k + 1)) ≤
            ∑' k : ℕ, (η / 4) * ((1 / 2 : ℝ) ^ (k + 1)) := by
          have hrew : ∀ k : ℕ,
              η / (4 * (2 : ℝ) ^ (k + 1)) = (η / 4) * ((1 / 2 : ℝ) ^ (k + 1)) := by
            intro k
            rw [one_div, inv_pow]
            ring
          simp_rw [hrew]
          exact hgeom.sum_le_tsum G (fun k _ ↦ by positivity)
        have h3 : ∑' k : ℕ, (η / 4) * ((1 / 2 : ℝ) ^ (k + 1)) = η / 4 := by
          rw [tsum_mul_left]
          have hhalf : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
            have hfun : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =
                fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
              ext k
              rw [pow_succ']
            rw [hfun, tsum_mul_left, tsum_geometric_two]
            norm_num
          rw [hhalf, mul_one]
        exact h1.trans (h2.trans_eq h3)
      have hmul : (4 : ℝ) ^ r * ∑ n ∈ F, ((Metric.ediam (t n.val)).toReal) ^ r < η / 2 := by
        have hlt := mul_lt_mul_of_pos_left hF_diam h4r_pos
        have hsimp : (4 : ℝ) ^ r * (η / (2 * (4 : ℝ) ^ r)) = η / 2 := by
          field_simp [h4r_pos.ne']
        linarith
      linarith
    · intro x hx
      rcases mem_iUnion₂.mp (hSF hx) with ⟨n, hnF, hxn⟩
      exact mem_iUnion.mpr ⟨e ⟨n, hnF⟩, by simpa using hxn⟩
  · intro hall
    rw [Measure.hausdorffMeasure_apply]
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hmin_pos : 0 < min δ (ε : ℝ≥0∞) := lt_min hδ (ENNReal.coe_pos.mpr hε)
    obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ min δ (ε : ℝ≥0∞) := by
      rcases eq_or_ne (min δ (ε : ℝ≥0∞)) ⊤ with htop | hne
      · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
      · exact ⟨(min δ (ε : ℝ≥0∞)).toReal, ENNReal.toReal_pos hmin_pos.ne' hne,
          by rw [ENNReal.ofReal_toReal hne]⟩
    obtain ⟨m, hm⟩ := exists_nat_gt c⁻¹
    have hm_le : ((m : ℝ) + 1)⁻¹ ≤ c := inv_le_of_inv_le₀ hc_pos (hm.le.trans (by linarith))
    obtain ⟨_, ⟨N, ctr, ρ, hρ, hsum, rfl⟩, hSU⟩ := hall m
    let t : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      fun n ↦ if h : n < N then Metric.ball (ctr ⟨n, h⟩) (ρ ⟨n, h⟩) else ∅
    have hSt : S ⊆ ⋃ n, t n := by
      intro x hx
      rcases mem_iUnion.mp (hSU hx) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i.val, by simp [t, i.isLt, hi]⟩
    have htdiam : ∀ n, Metric.ediam (t n) ≤ δ := fun n ↦ by
      by_cases h : n < N
      · simp only [t, h, ↓reduceDIte]
        exact (ediam_ball_le_ofReal _).trans
          ((ENNReal.ofReal_le_ofReal ((hρ ⟨n, h⟩).2.trans hm_le)).trans
            (hc_le.trans (min_le_left _ _)))
      · simp [t, h]
    refine iInf₂_le_of_le t hSt (iInf_le_of_le htdiam ?_)
    have htsum_eq : (∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ r) =
        ∑ i : Fin N, ⨆ (_ : (Metric.ball (ctr i) (ρ i)).Nonempty),
          Metric.ediam (Metric.ball (ctr i) (ρ i)) ^ r := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [t, i.isLt]
      · intro n hn
        have hge : ¬ n < N := by simpa [Finset.mem_range] using hn
        simp [t, hge]
    rw [htsum_eq]
    calc ∑ i : Fin N, ⨆ (_ : (Metric.ball (ctr i) (ρ i)).Nonempty),
            Metric.ediam (Metric.ball (ctr i) (ρ i)) ^ r
        ≤ ∑ i : Fin N, (ENNReal.ofReal (2 * ρ i)) ^ r := by
          refine Finset.sum_le_sum fun i _ ↦ iSup_le fun _ ↦ ?_
          exact ENNReal.rpow_le_rpow (ediam_ball_le_ofReal _) hr.le
      _ = ENNReal.ofReal (∑ i : Fin N, (2 * ρ i) ^ r) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (by linarith [(hρ i).1]) r)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [(hρ i).1]) hr.le]
      _ ≤ ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := ENNReal.ofReal_le_ofReal hsum.le
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hm_le
      _ ≤ (ε : ℝ≥0∞) := hc_le.trans (min_le_right _ _)

private lemma measurableSet_hausdorffMeasure_radialProjSet_eq_zero_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) |
      μH[r] (EuclideanSpace.radialProjSet y K) = 0} := by
  have heq : {y : EuclideanSpace ℝ (Fin d) | μH[r] (EuclideanSpace.radialProjSet y K) = 0} =
      ⋂ (j : ℕ) (m : ℕ), ⋃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
        (_ : IsSmallSphereBallCover r (((m : ℝ) + 1)⁻¹) (((m : ℝ) + 1)⁻¹) U),
        {y : EuclideanSpace ℝ (Fin d) | radialProjShell y K (((j : ℝ) + 1)⁻¹) ⊆ U} := by
    ext y
    simp only [mem_ofPred_eq, radialProjSet_eq_iUnion_radialProjShell, measure_iUnion_null_iff,
      mem_iInter, mem_iUnion, exists_prop]
    refine forall_congr' fun j ↦ ?_
    exact hausdorffMeasure_eq_zero_iff_isSmallSphereBallCover hr
      (isCompact_radialProjShell hK (by positivity) y)
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun m ↦ ?_
  have hj : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  exact (isOpen_iUnion fun (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ↦
    isOpen_iUnion fun (hU : IsSmallSphereBallCover r (((m : ℝ) + 1)⁻¹) (((m : ℝ) + 1)⁻¹) U) ↦
      isOpen_radialProjShell_subset hK hj (isOpen_of_isSmallSphereBallCover hU)).measurableSet

private lemma measurableSet_dimH_radialProjSet_lt_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (s : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y K) < ENNReal.ofReal s} := by
  have heq : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y K) < ENNReal.ofReal s} =
      ⋃ (q : ℚ) (_ : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < s),
        {y : EuclideanSpace ℝ (Fin d) | μH[(q : ℝ)] (EuclideanSpace.radialProjSet y K) = 0} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hlt
      have htoReal_lt : (dimH (EuclideanSpace.radialProjSet y K)).toReal < s :=
        (dimH_radialProjSet_lt_ofReal_iff y K s).mp hlt
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn htoReal_lt
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq_lo
      refine ⟨q, ⟨hq_pos, hq_hi⟩, ?_⟩
      let qnn : ℝ≥0 := ⟨(q : ℝ), hq_pos.le⟩
      have hqnn_coe : (qnn : ℝ) = (q : ℝ) := rfl
      have hdim_lt : dimH (EuclideanSpace.radialProjSet y K) < (qnn : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, hqnn_coe]
        exact (dimH_radialProjSet_lt_ofReal_iff y K (q : ℝ)).mpr hq_lo
      rw [← hqnn_coe]
      exact hausdorffMeasure_of_dimH_lt hdim_lt
    · rintro ⟨q, ⟨hq_pos, hq_lt⟩, hzero⟩
      let qnn : ℝ≥0 := ⟨(q : ℝ), hq_pos.le⟩
      have hqnn_coe : (qnn : ℝ) = (q : ℝ) := rfl
      have hzero' : μH[(qnn : ℝ)] (EuclideanSpace.radialProjSet y K) ≠ ⊤ := by
        rw [hqnn_coe, hzero]
        exact ENNReal.zero_ne_top
      have hle : dimH (EuclideanSpace.radialProjSet y K) ≤ (qnn : ℝ≥0∞) :=
        dimH_le_of_hausdorffMeasure_ne_top hzero'
      calc dimH (EuclideanSpace.radialProjSet y K) ≤ (qnn : ℝ≥0∞) := hle
        _ = ENNReal.ofReal (q : ℝ) := by rw [← ENNReal.ofReal_coe_nnreal, hqnn_coe]
        _ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff (hq_pos.trans hq_lt)).mpr hq_lt
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦
    measurableSet_hausdorffMeasure_radialProjSet_eq_zero_of_isCompact hK hq.1

private lemma exists_isCompact_subset_dimH_ge {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < (dimH E).toReal) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ K ⊆ E ∧ ENNReal.ofReal t ≤ dimH K := by
  let tnn : ℝ≥0 := ⟨t, ht_pos.le⟩
  have htnn_coe : (tnn : ℝ) = t := rfl
  have hlt_dimH : (tnn : ℝ≥0∞) < dimH E := by
    rw [← ENNReal.ofReal_coe_nnreal, htnn_coe, ← ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht_pos.trans ht_lt)).mpr ht_lt
  have hpos_E : 0 < μH[t] E := by
    rw [← htnn_coe, hausdorffMeasure_of_lt_dimH hlt_dimH]
    exact ENNReal.zero_lt_top
  obtain ⟨K, hK_comp, hKE, hK_pos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet ht_pos.le hBorel.analyticSet hpos_E
  refine ⟨K, hK_comp, hKE, ?_⟩
  by_contra! hK_lt
  have hK_lt' : dimH K < (tnn : ℝ≥0∞) := by
    rwa [← ENNReal.ofReal_coe_nnreal, htnn_coe]
  have hzero : μH[t] K = 0 := by
    rw [← htnn_coe]
    exact hausdorffMeasure_of_dimH_lt hK_lt'
  exact hK_pos.ne' hzero

/-! ### Mattila–Orponen radial visibility pillar -/

/-- **Mattila–Orponen radial visibility theorem** (P. Mattila and T. Orponen, *Hausdorff dimension,
intersections of projections and exceptional plane sections*, Proc. Amer. Math. Soc. 144(8) (2016),
3419–3430, DOI `10.1090/proc/12985`, Theorem 1.1). For any Borel subset `E` of
`EuclideanSpace ℝ (Fin d)` satisfying `ENNReal.ofReal ((d : ℝ) - 1) < dimH E`, the set of centers
`y` from which `EuclideanSpace.radialProjSet y E` has `(d - 1)`-dimensional Hausdorff measure zero
has Hausdorff dimension at most `ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal)`. -/
theorem mattila_orponen_radialProj_hausdorffMeasure_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : ENNReal.ofReal ((d : ℝ) - 1) < dimH E) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0} ≤
      ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal) :=
  dimH_radialProj_hausdorffMeasure_zero_le hBorel hdim

/-- Real-valued Mattila–Orponen radial visibility bound for `1 ≤ d`: if `E` is Borel in
`EuclideanSpace ℝ (Fin d)` with `(d : ℝ) - 1 < (dimH E).toReal`, then the `(d - 1)`-dimensional
visibility exceptional set has real Hausdorff dimension at most
`max 0 (2 * ((d : ℝ) - 1) - (dimH E).toReal)`. -/
theorem toReal_dimH_radialProj_hausdorffMeasure_zero_le_max {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0}).toReal ≤
      max 0 (2 * ((d : ℝ) - 1) - (dimH E).toReal) :=
  toReal_le_max_zero_of_le_ofReal
    (mattila_orponen_radialProj_hausdorffMeasure_zero hBorel (ofReal_sub_one_lt_dimH hd hdim))

/-- Real-valued Mattila–Orponen radial visibility bound in dimensions `2 ≤ d`: if `E` is Borel in
`EuclideanSpace ℝ (Fin d)` with `(d : ℝ) - 1 < (dimH E).toReal`, then `(dimH E).toReal ≤ d` ensures
`0 ≤ 2 * ((d : ℝ) - 1) - (dimH E).toReal`, and the `(d - 1)`-dimensional visibility exceptional set
has real Hausdorff dimension at most `2 * ((d : ℝ) - 1) - (dimH E).toReal`. -/
theorem toReal_dimH_radialProj_hausdorffMeasure_zero_le {d : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0}).toReal ≤
      2 * ((d : ℝ) - 1) - (dimH E).toReal := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE_le : (dimH E).toReal ≤ d := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top d) (dimH_euclidean_le E)
  have hnonneg : 0 ≤ 2 * ((d : ℝ) - 1) - (dimH E).toReal := by linarith
  exact (toReal_dimH_radialProj_hausdorffMeasure_zero_le_max (by omega) hBorel hdim).trans_eq
    (max_eq_right hnonneg)

/-! ### Orponen–Shmerkin–Wang small-set radial projection theorem and Liu's corollary -/

/-- **Orponen–Shmerkin–Wang small-set radial projection theorem** (T. Orponen, P. Shmerkin, and
H. Wang, *Kaufman and Falconer estimates for radial projections and a continuum version of Beck's
theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201, DOI `10.1007/s00039-024-00660-3`,
higher-dimensions section; resolving the Liu–Orponen conjecture). For integers `k < d` and any Borel
subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying `(k : ℝ) - 1 < (dimH E).toReal` and
`(dimH E).toReal ≤ k`, the strict dimension-drop exceptional set
`{y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}` has Hausdorff dimension at most `k`. -/
@[megatheorem_corollary]
theorem orponen_shmerkin_wang_radialProj_small {d k : ℕ} (hk : k < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hlow : (k : ℝ) - 1 < (dimH E).toReal) (hhigh : (dimH E).toReal ≤ k) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hE0 : dimH E = 0 := by
      rw [← ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne]
      exact ENNReal.ofReal_of_nonpos (by simpa using hhigh)
    rw [dimH_radialProj_lt_self_eq_zero_of_dimH_eq_zero hE0]
    exact zero_le
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
  set α : ℝ := (dimH E).toReal
  have hdecomp : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} =
      ⋃ n : ℕ, {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal (α - ((n : ℝ) + 1)⁻¹)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    have hE_eq : dimH E = ENNReal.ofReal α :=
      (ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne).symm
    rw [hE_eq, dimH_radialProjSet_lt_ofReal_iff]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (α - (dimH (EuclideanSpace.radialProjSet y E)).toReal)⁻¹
      refine ⟨n, (dimH_radialProjSet_lt_ofReal_iff y E _).mpr ?_⟩
      have hpos : 0 < α - (dimH (EuclideanSpace.radialProjSet y E)).toReal := sub_pos.mpr hlt
      have hinv : ((n : ℝ) + 1)⁻¹ < α - (dimH (EuclideanSpace.radialProjSet y E)).toReal :=
        inv_lt_of_inv_lt₀ hpos (hn.trans (by linarith))
      linarith
    · rintro ⟨n, hlt⟩
      have hlt' := (dimH_radialProjSet_lt_ofReal_iff y E _).mp hlt
      have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  rw [hdecomp, dimH_iUnion]
  refine iSup_le fun n ↦ ?_
  set s : ℝ := α - ((n : ℝ) + 1)⁻¹ with hs_def
  rcases le_or_gt s 0 with hs_nonpos | hs_pos
  · have hempty : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} = ∅ := by
      ext y
      simp [ENNReal.ofReal_of_nonpos hs_nonpos]
    rw [hempty, dimH_empty]
    exact zero_le
  have hs_lt_α : s < α := by
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  set t : ℝ := (s + α) / 2 with ht_def
  have hs_lt_t : s < t := by linarith
  have ht_lt_α : t < α := by linarith
  have ht_pos : 0 < t := hs_pos.trans hs_lt_t
  obtain ⟨K, hK_comp, hKE, hK_dim⟩ := exists_isCompact_subset_dimH_ge hBorel ht_pos ht_lt_α
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y K) < ENNReal.ofReal s}
  have hsub : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} ⊆ B := fun y hy ↦
    lt_of_le_of_lt (dimH_mono (EuclideanSpace.radialProjSet_mono hKE)) hy
  refine (dimH_mono hsub).trans ?_
  by_contra! hB_gt
  have hB_meas : MeasurableSet B := measurableSet_dimH_radialProjSet_lt_of_isCompact hK_comp s
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hB_ne : B.Nonempty := by
    by_contra hB_empty
    rw [Set.not_nonempty_iff_eq_empty] at hB_empty
    rw [hB_empty, dimH_empty] at hB_gt
    exact not_lt_bot hB_gt
  have hmax : (k : ℝ≥0∞) < max (dimH B) (dimH K) := hB_gt.trans_le (le_max_left _ _)
  have htwo := PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet hk1 hk hB_meas hK_meas
    hB_ne hmax
  have hsup_le : (⨆ y ∈ B, dimH (EuclideanSpace.radialProjSet y K)) ≤ ENNReal.ofReal s :=
    iSup₂_le fun y hy ↦ le_of_lt hy
  have hB_toReal : (k : ℝ) < (dimH B).toReal := by
    have hlt_real : (ENNReal.ofReal (k : ℝ)) < ENNReal.ofReal (dimH B).toReal := by
      rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (dimH_euclidean_lt_top B).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
      (lt_of_le_of_lt zero_le hB_gt).ne' (dimH_euclidean_lt_top B).ne)).mp hlt_real
  have hK_toReal_ge : t ≤ (dimH K).toReal := by
    have hmono := ENNReal.toReal_mono (dimH_euclidean_lt_top K).ne hK_dim
    rwa [ENNReal.toReal_ofReal ht_pos.le] at hmono
  have hK_toReal_le : (dimH K).toReal ≤ k :=
    (ENNReal.toReal_mono (dimH_euclidean_lt_top E).ne (dimH_mono hKE)).trans hhigh
  have ht_le_min : t ≤ min ((dimH B).toReal + (dimH K).toReal - k) (min (dimH K).toReal k) :=
    le_min (by linarith) (le_min hK_toReal_ge (hK_toReal_ge.trans hK_toReal_le))
  have hcontr : ENNReal.ofReal t ≤ ENNReal.ofReal s :=
    (ENNReal.ofReal_le_ofReal ht_le_min).trans (htwo.trans hsup_le)
  exact not_lt_of_ge hcontr ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hs_lt_t)

/-- Real-valued form of the Orponen–Shmerkin–Wang small-set radial projection bound: for `k < d` and
any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with `(k : ℝ) - 1 < (dimH E).toReal ≤ k`, the
strict dimension-drop exceptional set has real Hausdorff dimension at most `k`. -/
@[megatheorem_corollary]
theorem toReal_dimH_radialProj_lt_self_le {d k : ℕ} (hk : k < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hlow : (k : ℝ) - 1 < (dimH E).toReal) (hhigh : (dimH E).toReal ≤ k) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E}).toReal ≤ k := by
  simpa only [ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top k)
      (orponen_shmerkin_wang_radialProj_small hk hBorel hlow hhigh)

/-- Exact attainment of the Orponen–Shmerkin–Wang small-set bound on `k`-dimensional coordinate
subspaces: for `1 ≤ k` and `k < d`, the subspace `E = {x | ∀ i, k ≤ i.val → x i = 0}` in
`EuclideanSpace ℝ (Fin d)` has strict dimension-drop exceptional set of Hausdorff dimension equal
to `k`. -/
@[megatheorem_corollary]
theorem dimH_radialProj_exceptional_coordSubspace_eq {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    let E : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ i.val → x i = 0}
    dimH {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} = k := by
  intro E
  obtain ⟨hmeas, hdim, hle⟩ := le_dimH_radialProj_exceptional_coordSubspace hk hkd
  have htoReal : (dimH E).toReal = k := by rw [hdim, ENNReal.toReal_natCast]
  have hupper : dimH {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} ≤ k :=
    orponen_shmerkin_wang_radialProj_small hkd hmeas (by linarith) htoReal.le
  exact le_antisymm hupper hle

/-- **Liu's small-set radial projection bound** (B. Liu, *On Hausdorff dimension of radial
projections*, Rev. Mat. Iberoam. 37(4) (2021), 1307–1319, published online 2020, DOI
`10.4171/rmi/1227`), deduced from the Orponen–Shmerkin–Wang small-set theorem at
`k = ⌈(dimH E).toReal⌉₊`. For `1 ≤ d` and any Borel subset `E` of `EuclideanSpace ℝ (Fin d)`
satisfying `(dimH E).toReal ≤ (d : ℝ) - 1`, the strict dimension-drop exceptional set has Hausdorff
dimension at most
`ENNReal.ofReal (min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1))`. -/
@[megatheorem_corollary]
theorem liu_radialProj_dimH_le {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ≤ (d : ℝ) - 1) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} ≤
      ENNReal.ofReal (min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1)) := by
  set α : ℝ := (dimH E).toReal
  set k : ℕ := ⌈α⌉₊
  have hsub_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hk_le_sub : k ≤ d - 1 := Nat.ceil_le.mpr (hdim.trans_eq hsub_cast.symm)
  have hk_lt_d : k < d := hk_le_sub.trans_lt (Nat.sub_lt hd zero_lt_one)
  have hlow : (k : ℝ) - 1 < α := by
    rcases eq_or_ne k 0 with hk0 | hk_ne
    · have hα_nonneg : 0 ≤ α := ENNReal.toReal_nonneg
      rw [hk0, Nat.cast_zero]
      linarith
    · by_contra! hle
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
      have hceil_le : k ≤ k - 1 :=
        Nat.ceil_le.mpr (hle.trans_eq (by rw [Nat.cast_sub hk1, Nat.cast_one]))
      omega
  have hhigh : α ≤ k := Nat.le_ceil α
  have hk_real_le : (k : ℝ) ≤ (d : ℝ) - 1 := by
    exact (Nat.cast_le.mpr hk_le_sub).trans_eq hsub_cast
  calc dimH {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y E) < dimH E}
      ≤ k := orponen_shmerkin_wang_radialProj_small hk_lt_d hBorel hlow hhigh
    _ = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
    _ ≤ ENNReal.ofReal (min (2 * ((d : ℝ) - 1) - α) (α + 1)) :=
        ENNReal.ofReal_le_ofReal (le_min (by linarith) (by linarith))

/-- Real-valued form of Liu's small-set radial projection bound: for `1 ≤ d` and any Borel subset
`E` of `EuclideanSpace ℝ (Fin d)` satisfying `(dimH E).toReal ≤ (d : ℝ) - 1`, the strict
dimension-drop exceptional set has real Hausdorff dimension at most
`min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1)`. -/
@[megatheorem_corollary]
theorem toReal_liu_radialProj_dimH_le {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ≤ (d : ℝ) - 1) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E}).toReal ≤
      min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1) := by
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα_nonneg : 0 ≤ (dimH E).toReal := ENNReal.toReal_nonneg
  have hmin_nonneg :
      0 ≤ min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1) :=
    le_min (by linarith) (by linarith)
  simpa only [ENNReal.toReal_ofReal hmin_nonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (liu_radialProj_dimH_le hd hBorel hdim)

/-! ### Orponen–Shmerkin–Wang large-set radial projection theorem -/

/-- **Orponen–Shmerkin–Wang large-set radial projection theorem** (T. Orponen, P. Shmerkin, and
H. Wang, *Kaufman and Falconer estimates for radial projections and a continuum version of Beck's
theorem*, Geom. Funct. Anal. 34 (2024), no. 1, 164–201, DOI `10.1007/s00039-024-00660-3`,
higher-dimensions section). For any Borel subset `E` of
`EuclideanSpace ℝ (Fin d)` satisfying `ENNReal.ofReal ((d : ℝ) - 1) < dimH E` and any real
threshold `s ≤ (d : ℝ) - 1`, the sub-threshold exceptional set
`{y | dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s}` has Hausdorff dimension at most
`ENNReal.ofReal ((d : ℝ) - 1 + s - (dimH E).toReal)`. -/
@[megatheorem_corollary]
theorem orponen_shmerkin_wang_radialProj_large {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : ENNReal.ofReal ((d : ℝ) - 1) < dimH E)
    {s : ℝ} (hs : s ≤ (d : ℝ) - 1) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} ≤
      ENNReal.ofReal ((d : ℝ) - 1 + s - (dimH E).toReal) := by
  rcases le_or_gt s 0 with hs_nonpos | hs_pos
  · have hempty : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} = ∅ := by
      ext y
      simp [ENNReal.ofReal_of_nonpos hs_nonpos]
    rw [hempty, dimH_empty]
    exact zero_le
  have hd2 : 2 ≤ d := by
    by_contra! hd_lt
    have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hd_lt
    linarith
  set k : ℕ := d - 1
  have hk1 : 1 ≤ k := by omega
  have hk_lt_d : k < d := by omega
  have hk_cast : (k : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  set α : ℝ := (dimH E).toReal
  have hk_lt_α : (k : ℝ) < α := by
    have hlt_real : ENNReal.ofReal (k : ℝ) < ENNReal.ofReal α := by
      rwa [hk_cast, ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
      (lt_of_le_of_lt zero_le hdim).ne' (dimH_euclidean_lt_top E).ne)).mp hlt_real
  have hdecomp : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} =
      ⋃ n : ℕ, {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal (s - ((n : ℝ) + 1)⁻¹)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, dimH_radialProjSet_lt_ofReal_iff]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (s - (dimH (EuclideanSpace.radialProjSet y E)).toReal)⁻¹
      refine ⟨n, ?_⟩
      have hpos : 0 < s - (dimH (EuclideanSpace.radialProjSet y E)).toReal := sub_pos.mpr hlt
      have hinv : ((n : ℝ) + 1)⁻¹ < s - (dimH (EuclideanSpace.radialProjSet y E)).toReal :=
        inv_lt_of_inv_lt₀ hpos (hn.trans (by linarith))
      linarith
    · rintro ⟨n, hlt⟩
      have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  rw [hdecomp, dimH_iUnion]
  refine iSup_le fun n ↦ ?_
  set u : ℝ := s - ((n : ℝ) + 1)⁻¹ with hu_def
  rcases le_or_gt u 0 with hu_nonpos | hu_pos
  · have hempty : {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal u} = ∅ := by
      ext y
      simp [ENNReal.ofReal_of_nonpos hu_nonpos]
    rw [hempty, dimH_empty]
    exact zero_le
  have hu_lt_s : u < s := by
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hu_lt_k : u < (k : ℝ) := hu_lt_s.trans_le (hs.trans_eq hk_cast.symm)
  have hbound_t : ∀ t : ℝ, (k : ℝ) < t → t < α →
      dimH {y : EuclideanSpace ℝ (Fin d) |
          dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal u} ≤
        ENNReal.ofReal ((k : ℝ) + u - t) := by
    intro t hkt htα
    have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) hkt
    obtain ⟨K, hK_comp, hKE, hK_dim⟩ := exists_isCompact_subset_dimH_ge hBorel ht_pos htα
    let B : Set (EuclideanSpace ℝ (Fin d)) :=
      {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y K) < ENNReal.ofReal u}
    have hsub : {y : EuclideanSpace ℝ (Fin d) |
          dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal u} ⊆ B := fun y hy ↦
      lt_of_le_of_lt (dimH_mono (EuclideanSpace.radialProjSet_mono hKE)) hy
    refine (dimH_mono hsub).trans ?_
    by_contra! hB_gt
    have hB_meas : MeasurableSet B := measurableSet_dimH_radialProjSet_lt_of_isCompact hK_comp u
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hB_pos : 0 < dimH B := lt_of_le_of_lt zero_le hB_gt
    have hB_ne : B.Nonempty := by
      by_contra hB_empty
      rw [Set.not_nonempty_iff_eq_empty] at hB_empty
      rw [hB_empty, dimH_empty] at hB_pos
      exact not_lt_bot hB_pos
    have hk_lt_K : (k : ℝ≥0∞) < dimH K := by
      calc (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
        _ < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hkt
        _ ≤ dimH K := hK_dim
    have hmax : (k : ℝ≥0∞) < max (dimH B) (dimH K) := hk_lt_K.trans_le (le_max_right _ _)
    have htwo := PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet hk1 hk_lt_d
      hB_meas hK_meas hB_ne hmax
    have hsup_le : (⨆ y ∈ B, dimH (EuclideanSpace.radialProjSet y K)) ≤ ENNReal.ofReal u :=
      iSup₂_le fun y hy ↦ le_of_lt hy
    have hB_toReal_pos : 0 < (dimH B).toReal :=
      ENNReal.toReal_pos hB_pos.ne' (dimH_euclidean_lt_top B).ne
    have hB_toReal_gt : (k : ℝ) + u - t < (dimH B).toReal := by
      have hlt_real : ENNReal.ofReal ((k : ℝ) + u - t) < ENNReal.ofReal (dimH B).toReal := by
        rwa [ENNReal.ofReal_toReal (dimH_euclidean_lt_top B).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hB_toReal_pos).mp hlt_real
    have hK_toReal_ge : t ≤ (dimH K).toReal := by
      have hmono := ENNReal.toReal_mono (dimH_euclidean_lt_top K).ne hK_dim
      rwa [ENNReal.toReal_ofReal ht_pos.le] at hmono
    have hmin_gt : u < min ((dimH B).toReal + (dimH K).toReal - k) (min (dimH K).toReal k) :=
      lt_min (by linarith) (lt_min (hu_lt_k.trans (hkt.trans_le hK_toReal_ge)) hu_lt_k)
    have hcontr : ENNReal.ofReal u < ENNReal.ofReal u := by
      calc ENNReal.ofReal u
          < ENNReal.ofReal
              (min ((dimH B).toReal + (dimH K).toReal - k) (min (dimH K).toReal k)) :=
            (ENNReal.ofReal_lt_ofReal_iff (hu_pos.trans hmin_gt)).mpr hmin_gt
        _ ≤ ⨆ y ∈ B, dimH (EuclideanSpace.radialProjSet y K) := htwo
        _ ≤ ENNReal.ofReal u := hsup_le
    exact lt_irrefl _ hcontr
  -- Send `t ↑ α` to conclude `dimH A_u ≤ ENNReal.ofReal ((d : ℝ) - 1 + s - α)`.
  set A_u : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal u}
  rcases eq_or_ne (dimH A_u) 0 with h0 | hne0
  · rw [h0]
    exact zero_le
  have hAu_pos : 0 < (dimH A_u).toReal :=
    ENNReal.toReal_pos hne0 (dimH_euclidean_lt_top A_u).ne
  rw [← hk_cast, ← ENNReal.ofReal_toReal (dimH_euclidean_lt_top A_u).ne]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hgt
  set δ : ℝ := (dimH A_u).toReal - ((k : ℝ) + s - α) with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  set t : ℝ := max (((k : ℝ) + α) / 2) (α - δ / 2) with ht_def
  have hkt : (k : ℝ) < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htα : t < α := max_lt (by linarith) (by linarith)
  have hle_t := hbound_t t hkt htα
  have htoReal_le : (dimH A_u).toReal ≤ max 0 ((k : ℝ) + u - t) :=
    toReal_le_max_zero_of_le_ofReal hle_t
  have ht_ge : α - δ / 2 ≤ t := le_max_right _ _
  have hmax_lt : max 0 ((k : ℝ) + u - t) < (dimH A_u).toReal :=
    max_lt hAu_pos (by linarith)
  exact not_lt_of_ge htoReal_le hmax_lt

/-- Real-valued Orponen–Shmerkin–Wang large-set radial projection bound: for `1 ≤ d`, any Borel
subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying `(d : ℝ) - 1 < (dimH E).toReal`, and any real
threshold `s ≤ (d : ℝ) - 1`, the set `{y | (dimH (radialProjSet y E)).toReal < s}` has real
Hausdorff dimension at most `max 0 ((d : ℝ) - 1 + s - (dimH E).toReal)`. -/
@[megatheorem_corollary]
theorem toReal_dimH_radialProj_lt_le_max {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) {s : ℝ} (hs : s ≤ (d : ℝ) - 1) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}).toReal ≤
      max 0 ((d : ℝ) - 1 + s - (dimH E).toReal) := by
  have hset : {y : EuclideanSpace ℝ (Fin d) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < s} =
      {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} := by
    ext y
    simp only [mem_ofPred_eq, dimH_radialProjSet_lt_ofReal_iff]
  rw [hset]
  exact toReal_le_max_zero_of_le_ofReal
    (orponen_shmerkin_wang_radialProj_large hBorel (ofReal_sub_one_lt_dimH hd hdim) hs)

/-- Real-valued Orponen–Shmerkin–Wang large-set radial projection bound in the nonnegative exponent
regime: for any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying
`(d : ℝ) - 1 < (dimH E).toReal` and any real threshold `s ≤ (d : ℝ) - 1` with
`0 ≤ (d : ℝ) - 1 + s - (dimH E).toReal`, the set `{y | (dimH (radialProjSet y E)).toReal < s}` has
real Hausdorff dimension at most `(d : ℝ) - 1 + s - (dimH E).toReal`. -/
@[megatheorem_corollary]
theorem toReal_dimH_radialProj_lt_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) {s : ℝ} (hs : s ≤ (d : ℝ) - 1)
    (hnonneg : 0 ≤ (d : ℝ) - 1 + s - (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}).toReal ≤
      (d : ℝ) - 1 + s - (dimH E).toReal := by
  have hd_real : (1 : ℝ) ≤ d := by linarith [ENNReal.toReal_nonneg (a := dimH E)]
  have hd : 1 ≤ d := by exact_mod_cast hd_real
  exact (toReal_dimH_radialProj_lt_le_max hd hBorel hdim hs).trans_eq (max_eq_right hnonneg)

/-- Non-degenerate intended-domain witness under standard Lean axioms showing that all hypotheses
of `orponen_shmerkin_wang_radialProj_large` hold jointly in the strictly positive target-exponent
regime (`d = 3`, `E = Metric.closedBall 0 1`, `s = 3 / 2`): `E` is Borel measurable with
`dimH E = 3 > 2`, `0 < s ≤ 2`, and `0 < (3 : ℝ) - 1 + s - (dimH E).toReal`. -/
private theorem exists_borel_closedBall_radialProj_large_hyps :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 3))) (s : ℝ),
      E = Metric.closedBall 0 1 ∧
      MeasurableSet E ∧
      ENNReal.ofReal (((3 : ℕ) : ℝ) - 1) < dimH E ∧
      0 < s ∧
      s ≤ ((3 : ℕ) : ℝ) - 1 ∧
      0 < ((3 : ℕ) : ℝ) - 1 + s - (dimH E).toReal := by
  let E : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  have hmeas : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hne_int : (interior E).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hdimE : dimH E = 3 := by
    rw [Real.dimH_of_nonempty_interior hne_int, finrank_euclideanSpace_fin]
    norm_num
  have hdim_gt : ENNReal.ofReal (((3 : ℕ) : ℝ) - 1) < dimH E := by
    rw [hdimE, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have htoReal : (dimH E).toReal = 3 := by
    rw [hdimE]
    norm_num
  refine ⟨E, 3 / 2, rfl, hmeas, hdim_gt, by norm_num, by norm_num, ?_⟩
  rw [htoReal]
  norm_num

-- Non-degenerate instantiation of `orponen_shmerkin_wang_radialProj_large` on the closed unit
-- ball `E = Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 3)` at threshold `s = 3 / 2`: the
-- sub-threshold exceptional set has Hausdorff dimension at most `ENNReal.ofReal (1 / 2)`.
example :
    let E : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    dimH {y : EuclideanSpace ℝ (Fin 3) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal (3 / 2)} ≤
      ENNReal.ofReal (1 / 2) := by
  intro E
  have hmeas : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hne_int : (interior E).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hdimE : dimH E = 3 := by
    rw [Real.dimH_of_nonempty_interior hne_int, finrank_euclideanSpace_fin]
    norm_num
  have hdim_gt : ENNReal.ofReal (((3 : ℕ) : ℝ) - 1) < dimH E := by
    rw [hdimE, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have htoReal : (dimH E).toReal = 3 := by
    rw [hdimE]
    norm_num
  have hbound :=
    orponen_shmerkin_wang_radialProj_large hmeas hdim_gt (s := 3 / 2) (by norm_num)
  have hexp : ((3 : ℕ) : ℝ) - 1 + 3 / 2 - (dimH E).toReal = 1 / 2 := by
    rw [htoReal]
    norm_num
  rwa [hexp] at hbound

end MeasureTheory
