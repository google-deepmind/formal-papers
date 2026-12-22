module

public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import PaperLib.MeasureTheory.RadialProjection.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Compact Radial Visibility Regularity and Separated Frostman Submeasures

This module establishes the topological and measure-theoretic regularity of spherical radial
projection shadows of compact sets in Euclidean space, together with the compact separation lemma
for Frostman measures:

- **Spherical surface measure comparison and antipodal invariance**: nullity of `μH[(m : ℝ)] S` on
  `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin (m + 1))` implies nullity under Mathlib's spherical
  surface measure `(volume : Measure _).toSphere`, and antipodal negation `sphereAntipode` preserves
  `toSphere`.
- **$G_\delta$ Borel measurability of compact invisibility loci**: for every compact subset `K` of
  `EuclideanSpace ℝ (Fin (m + 1))`, the invisible center set
  `{y | (volume : Measure _).toSphere (radialProjSet y K) = 0}` is a countable intersection of open
  sets and hence Borel measurable.
- **Positively separated Frostman submeasures**: given two compact sets supporting positive-mass
  finite global Frostman measures (with first exponent `0 < s`), restricting to a small closed ball
  around a positive-density point of the second set and excising a concentric open ball of triple
  radius from the first set yields compact subsets `K₁ ⊆ K` and `F₁ ⊆ F` of positive mass separated
  by uniform bounds `2 * δ ≤ ‖x - y‖ ≤ R₀`.

## Main declarations

- `MeasureTheory.toSphere_eq_zero_of_hausdorffMeasure_eq_zero`,
  `MeasureTheory.sphereAntipode`, `MeasureTheory.sphereAntipode_def`,
  `MeasureTheory.toSphere_preimage_sphereAntipode`: Hausdorff-to-spherical nullity comparison and
  antipodal invariance of spherical surface measure.
- `MeasureTheory.measurableSet_radialProj_toSphere_eq_zero_of_isCompact`: $G_\delta$ Borel
  measurability of the spherical invisibility locus of a compact set.
- `MeasureTheory.exists_separated_frostman_measures`: extraction of positively separated compact
  Frostman submeasures.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Spherical surface measure comparison and antipodal invariance -/

/-- Nullity with respect to `m`-dimensional Hausdorff measure on the unit sphere in
`EuclideanSpace ℝ (Fin (m + 1))` implies nullity under `(volume : Measure _).toSphere`. -/
theorem toSphere_eq_zero_of_hausdorffMeasure_eq_zero {m : ℕ}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hS : μH[(m : ℝ)] S = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere S = 0 := by
  obtain ⟨B, hSB, _, hB0⟩ := exists_measurable_superset_of_null hS
  have hcoe : μH[(m : ℝ)] ((↑) '' B : Set (EuclideanSpace ℝ (Fin (m + 1)))) = 0 := by
    rw [isometry_subtypeVal.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
    exact hB0
  have heuc : (μHE[m] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ((↑) '' B) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hcoe, smul_zero]
  have hemb := MeasurableEmbedding.subtypeVal
    (Metric.isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1)).measurableSet
  have hBsph : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere B = 0 := by
    rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
      Nat.add_sub_cancel, hemb.comap_apply, heuc]
  exact measure_mono_null hSB hBsph

/-- Antipodal map `u ↦ -u` on the Euclidean unit sphere `Metric.sphere 0 1`. -/
def sphereAntipode {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨-u.val, by simp [norm_eq_of_mem_sphere u]⟩

/-- Definitional unfolding of `MeasureTheory.sphereAntipode`. -/
lemma sphereAntipode_def {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereAntipode u : EuclideanSpace ℝ (Fin n)) = -u.val := by
  unfold sphereAntipode
  rfl

private lemma map_sphereAntipode_toSphere (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map sphereAntipode =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have heq : (sphereAntipode (n := n)) =
      Subtype.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
        (fun x hx ↦ by simpa using hx) := by
    ext u i
    rw [sphereAntipode_def]
    rfl
  rw [heq, LinearIsometryEquiv.map_toSphere,
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).measurePreserving.map_eq]

/-- Antipodal preimage invariance of `(volume : Measure _).toSphere` on the unit sphere. -/
theorem toSphere_preimage_sphereAntipode {n : ℕ}
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (sphereAntipode ⁻¹' S) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere S := by
  have hcont : Continuous (sphereAntipode (n := n)) := by
    rw [continuous_induced_rng]
    have hfun : (Subtype.val ∘ sphereAntipode (n := n)) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          -(u : EuclideanSpace ℝ (Fin n)) := by
      ext u i
      rw [Function.comp_apply, sphereAntipode_def]
    rw [hfun]
    fun_prop
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := sphereAntipode
      invFun := sphereAntipode
      left_inv := fun u ↦ Subtype.ext (by rw [sphereAntipode_def, sphereAntipode_def, neg_neg])
      right_inv := fun u ↦ Subtype.ext (by rw [sphereAntipode_def, sphereAntipode_def, neg_neg])
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have hmp : MeasurePreserving e
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ⟨e.continuous.measurable, map_sphereAntipode_toSphere n⟩
  exact hmp.measure_preimage_emb e.measurableEmbedding S

/-! ### 2. $G_\delta$ Borel measurability of compact invisibility loci -/

private def radialProjShellSet {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {u | ∃ x ∈ K, r ≤ ‖x - y‖ ∧ (u : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.radialProj y x}

private lemma radialProjSet_eq_iUnion_shell {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace.radialProjSet y K =
      ⋃ k : ℕ, radialProjShellSet y K (((k : ℝ) + 1)⁻¹) := by
  ext u
  simp only [EuclideanSpace.mem_radialProjSet_iff, Set.mem_sdiff, mem_iUnion,
    radialProjShellSet, mem_ofPred_eq]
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

private lemma isOpen_radialProjShellSet_subset {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hU : IsOpen U) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | radialProjShellSet y K r ⊆ U} := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have heq : {y : EuclideanSpace ℝ (Fin n) | radialProjShellSet y K r ⊆ Subtype.val ⁻¹' W} =
      {y : EuclideanSpace ℝ (Fin n) | ∃ x ∈ K, r ≤ ‖x - y‖ ∧
        EuclideanSpace.radialProj y x ∉ W}ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, Classical.not_not]
    constructor
    · intro hsub x hxK hxr
      have hxy : x ≠ y := fun h ↦ by simp [h] at hxr; linarith
      let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨EuclideanSpace.radialProj y x, EuclideanSpace.radialProj_mem_sphere_of_ne hxy⟩
      exact hsub (a := u) ⟨x, hxK, hxr, rfl⟩
    · rintro hall u ⟨x, hxK, hxr, hux⟩
      change (u : EuclideanSpace ℝ (Fin n)) ∈ W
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

private lemma isOpen_toSphere_radialProjShellSet_lt {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (ε : ℝ≥0∞) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) |
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        (radialProjShellSet y K r) < ε} := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have heq : {y : EuclideanSpace ℝ (Fin n) | σ (radialProjShellSet y K r) < ε} =
      ⋃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
        (_ : IsOpen U ∧ σ U < ε),
        {y : EuclideanSpace ℝ (Fin n) | radialProjShellSet y K r ⊆ U} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hlt
      obtain ⟨U, hsub, hUo, hUε⟩ := Set.exists_isOpen_lt_of_lt (radialProjShellSet y K r) ε hlt
      exact ⟨U, ⟨hUo, hUε⟩, hsub⟩
    · rintro ⟨U, ⟨_, hUε⟩, hsub⟩
      exact (measure_mono hsub).trans_lt hUε
  rw [heq]
  exact isOpen_iUnion fun U ↦ isOpen_iUnion fun hU ↦
    isOpen_radialProjShellSet_subset hK hr hU.1

/-- For any compact subset `K` of `EuclideanSpace ℝ (Fin (m + 1))`, the set of centers `y` from
which `EuclideanSpace.radialProjSet y K` has spherical surface measure zero is a $G_\delta$ (hence
Borel measurable) set. -/
theorem measurableSet_radialProj_toSphere_eq_zero_of_isCompact {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 1)) |
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (EuclideanSpace.radialProjSet y K) = 0} := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  have heq : {y : EuclideanSpace ℝ (Fin (m + 1)) |
        σ (EuclideanSpace.radialProjSet y K) = 0} =
      ⋂ (j : ℕ) (k : ℕ), {y : EuclideanSpace ℝ (Fin (m + 1)) |
        σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹)) <
          ENNReal.ofReal (((k : ℝ) + 1)⁻¹)} := by
    ext y
    simp only [mem_ofPred_eq, radialProjSet_eq_iUnion_shell, measure_iUnion_null_iff, mem_iInter]
    constructor
    · intro hall j k
      rw [hall j]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    · intro hall j
      have hfin : σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹)) ≠ ⊤ := measure_ne_top σ _
      by_contra hne
      have hpos : 0 < (σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹))).toReal :=
        ENNReal.toReal_pos hne hfin
      obtain ⟨k, hk⟩ := exists_nat_gt ((σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹))).toReal)⁻¹
      have hk_le : ((k : ℝ) + 1)⁻¹ ≤ (σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹))).toReal :=
        inv_le_of_inv_le₀ hpos (hk.le.trans (by linarith))
      have hlt := hall j k
      have hge : ENNReal.ofReal (((k : ℝ) + 1)⁻¹) ≤
          σ (radialProjShellSet y K (((j : ℝ) + 1)⁻¹)) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hk_le
      exact (hlt.trans_le hge).false
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ ?_
  exact (isOpen_toSphere_radialProjShellSet_lt hK (by positivity) _).measurableSet

/-! ### 3. Positively separated Frostman submeasures -/

/-- Given compact sets `K, F` in `EuclideanSpace ℝ (Fin n)` supporting a positive-mass finite global
Frostman measure `μ` (with `0 < s`) and a positive-mass global Frostman measure `ν`, there exist
compact subsets `K₁ ⊆ K` and `F₁ ⊆ F` and separation scales `0 < δ` and `2 * δ ≤ R₀` such that
`μ.restrict K₁` and `ν.restrict F₁` retain positive mass and global Frostman bounds while
`2 * δ ≤ ‖x - y‖ ≤ R₀` for all `x ∈ K₁` and `y ∈ F₁`. -/
theorem exists_separated_frostman_measures {n : ℕ} {s t : ℝ} (hs : 0 < s)
    {K F : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hF : IsCompact F)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C₁ C₂ : ℝ≥0∞} (hμK : 0 < μ K) (hνF : 0 < ν F)
    (hμ : IsFrostmanMeasure μ s C₁ ⊤) (hν : IsFrostmanMeasure ν t C₂ ⊤) :
    ∃ (K₁ F₁ : Set (EuclideanSpace ℝ (Fin n))) (δ R₀ : ℝ),
      IsCompact K₁ ∧ K₁ ⊆ K ∧ IsCompact F₁ ∧ F₁ ⊆ F ∧
      0 < δ ∧ 2 * δ ≤ R₀ ∧
      0 < (μ.restrict K₁) K₁ ∧ 0 < (ν.restrict F₁) F₁ ∧
      IsFrostmanMeasure (μ.restrict K₁) s C₁ ⊤ ∧
      IsFrostmanMeasure (ν.restrict F₁) t C₂ ⊤ ∧
      ∀ x ∈ K₁, ∀ y ∈ F₁, 2 * δ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₀ := by
  classical
  have hex_y₀ : ∃ y₀ ∈ F, ∀ δ : ℝ, 0 < δ → 0 < ν (F ∩ Metric.closedBall y₀ δ) := by
    by_contra hall
    push Not at hall
    choose r hr_pos hr_null using fun y : F ↦ hall y.val y.property
    have hcov : F ⊆ ⋃ y : F, Metric.ball y.val (r y) := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
    obtain ⟨S, hS_cov⟩ := hF.elim_finite_subcover (fun y : F ↦ Metric.ball y.val (r y))
      (fun _ ↦ Metric.isOpen_ball) hcov
    have hF_sub : F ⊆ ⋃ y ∈ S, F ∩ Metric.closedBall y.val (r y) := fun x hx ↦ by
      rcases mem_iUnion₂.mp (hS_cov hx) with ⟨y, hyS, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, hyS, hx, Metric.ball_subset_closedBall hxy⟩
    have hF_zero : ν F = 0 := measure_mono_null hF_sub
      ((measure_biUnion_null_iff S.countable_toSet).mpr fun y _ ↦ nonpos_iff_eq_zero.mp (hr_null y))
    exact hνF.ne' hF_zero
  obtain ⟨y₀, _, hy₀_pos⟩ := hex_y₀
  have hμ_single : μ {y₀} = 0 := by
    have hsub : ({y₀} : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall y₀ 0 := by simp
    have hle := (measure_mono hsub).trans (hμ.measure_closedBall_le_of_top y₀ le_rfl)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hs, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball y₀ (3 / ((k : ℝ) + 1))
  have hB_anti : Antitone B := fun _ _ hij ↦ Metric.ball_subset_ball (by gcongr)
  have hB_inter : (⋂ k : ℕ, B k) = {y₀} := by
    ext x
    simp only [mem_iInter, B, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have hd_pos : 0 < dist x y₀ := dist_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_gt (3 / dist x y₀)
      have hge : dist x y₀ ≤ 3 / ((k : ℝ) + 1) := (hx k).le
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have h1 : 3 < (k : ℝ) * dist x y₀ := (div_lt_iff₀ hd_pos).mp hk
      have h2 : dist x y₀ * ((k : ℝ) + 1) ≤ 3 := (le_div_iff₀ hk_pos).mp hge
      nlinarith
    · rintro rfl k
      rw [dist_self]
      positivity
  have hB_tendsto : Tendsto (fun k ↦ μ (B k)) atTop (𝓝 0) := by
    rw [← hμ_single, ← hB_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨k₀, hk₀⟩ := (hB_tendsto.eventually (gt_mem_nhds hμK)).exists
  set δ : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hBk₀_eq : B k₀ = Metric.ball y₀ (3 * δ) := by
    simp only [B, δ, div_eq_mul_inv]
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := K \ Metric.ball y₀ (3 * δ)
  let F₁ : Set (EuclideanSpace ℝ (Fin n)) := F ∩ Metric.closedBall y₀ δ
  have hK₁_comp : IsCompact K₁ := hK.diff Metric.isOpen_ball
  have hF₁_comp : IsCompact F₁ := hF.inter_right Metric.isClosed_closedBall
  have hμK₁ : 0 < μ K₁ := by
    by_contra hle
    push Not at hle
    have hK₁_zero : μ K₁ = 0 := nonpos_iff_eq_zero.mp hle
    have hcov : K ⊆ K₁ ∪ B k₀ := fun x hx ↦ by
      by_cases hxb : x ∈ Metric.ball y₀ (3 * δ)
      · exact Or.inr (hBk₀_eq ▸ hxb)
      · exact Or.inl ⟨hx, hxb⟩
    have hμK_le : μ K ≤ μ (B k₀) := by
      calc μ K ≤ μ (K₁ ∪ B k₀) := measure_mono hcov
        _ ≤ μ K₁ + μ (B k₀) := measure_union_le _ _
        _ = μ (B k₀) := by rw [hK₁_zero, zero_add]
    exact (hk₀.trans_le hμK_le).false
  obtain ⟨R₁, hK₁_ball⟩ := hK₁_comp.isBounded.subset_closedBall 0
  obtain ⟨R₂, hF₁_ball⟩ := hF₁_comp.isBounded.subset_closedBall 0
  let R₀ : ℝ := max (2 * δ) (max 0 R₁ + max 0 R₂)
  refine ⟨K₁, F₁, δ, R₀, hK₁_comp, Set.sdiff_subset, hF₁_comp, inter_subset_left,
    hδ_pos, le_max_left _ _, ?_, ?_, hμ.restrict K₁, hν.restrict F₁, ?_⟩
  · rwa [Measure.restrict_apply_self]
  · rw [Measure.restrict_apply_self]
    exact hy₀_pos δ hδ_pos
  · intro x hx y hy
    constructor
    · have hx_out : 3 * δ ≤ dist x y₀ := not_lt.mp hx.2
      have hy_in : dist y y₀ ≤ δ := hy.2
      have htri : dist x y₀ ≤ dist x y + dist y y₀ := dist_triangle x y y₀
      rw [← dist_eq_norm]
      linarith
    · have hxR : ‖x‖ ≤ max 0 R₁ :=
        (mem_closedBall_zero_iff.mp (hK₁_ball hx)).trans (le_max_right _ _)
      have hyR : ‖y‖ ≤ max 0 R₂ :=
        (mem_closedBall_zero_iff.mp (hF₁_ball hy)).trans (le_max_right _ _)
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ max 0 R₁ + max 0 R₂ := add_le_add hxR hyR
        _ ≤ R₀ := le_max_right _ _

end MeasureTheory
