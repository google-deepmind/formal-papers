module

public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Slicing.Basic
import TauCeti.Analysis.BoundedVariation.SmoothApproximation
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Cheeger Constant and Kawohl--Lachand-Robert Inner-Parallel Characterization

This module defines `Convex.cheegerConstant` on subsets of any finite-dimensional real inner
product space under standard Lean axioms, proves its monotonicity, isometry-invariance, and
scaling properties, defines `Convex.planarCheegerRadius`, proves the finite separated component
decomposition of regular $C^1$ superlevel sets and the planar Crofton--Cauchy convex-hull
perimeter inequality, establishes the Kawohl--Lachand-Robert theorem $h(\Omega) = 1 / t_\star$
with attainment by $\Omega_{t_\star} + t_\star\,\overline{B}(0, 1)$, and deduces the classical
planar Cheeger inequality with closed-disk equality rigidity.

## Main declarations

- `Convex.cheegerConstant`, `Convex.cheegerConstant_def`, `Convex.cheegerConstant_nonneg`,
  `Convex.cheegerConstant_le_of_competitor`, `Convex.cheegerConstant_le_div_of_closedBall_subset`,
  `Convex.cheegerConstant_antitone_of_nonempty_interior`,
  `Convex.cheegerConstant_image_isometryEquiv`, `Convex.cheegerConstant_smul_pos`.
- `Convex.planarCheegerRadius`, `Convex.planarCheegerRadius_def`,
  `Convex.existsUnique_planarCheegerRadius`, `Convex.planarCheegerRadius_pos`,
  `Convex.planarCheegerRadius_lt_inradius`, `Convex.volume_real_innerParallel_planarCheegerRadius`,
  `Convex.planarCheegerRadius_eq_iff`, `Convex.planarCheegerRadius_image_isometryEquiv`,
  `Convex.planarCheegerRadius_smul_pos`, `Convex.planarCheegerRadius_mono`.
- `Convex.smooth_superlevel_finite_components`, `Convex.crofton_convexHull_perimeter_le`,
  `Convex.kawohl_lachand_robert_planar`, `Convex.planarCheegerRadius_closedBall`,
  `Convex.classical_planar_cheeger_closedBall`, `Convex.classical_planar_cheeger_lower_bound`,
  `Convex.classical_planar_cheeger_perimeter_lower_bound`,
  `Convex.classical_planar_cheeger_le_of_frontier_eq`,
  `Convex.classical_planar_cheeger_eq_iff_closedBall`,
  `Convex.kawohl_lachand_robert_unitDisk_witness`,
  `Convex.kawohl_lachand_robert_unitSquare_strict_witness`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace symmDiff Topology

namespace Convex

/-! ### 1. De Giorgi--Cheeger Constant and Elementary Properties -/

section CheegerConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The De Giorgi--Cheeger constant of `Ω ⊆ E`, defined as the infimum of
`(TauCeti.perimeter volume ⊤ X).toReal / volume.real X` over admissible subsets `X ⊆ Ω`. -/
def cheegerConstant (Ω : Set E) : ℝ :=
  sInf {q : ℝ | ∃ X : Set E, X ⊆ Ω ∧ NullMeasurableSet X volume ∧ 0 < volume X ∧
    volume X ≠ ∞ ∧ TauCeti.perimeter volume ⊤ X ≠ ∞ ∧
    q = (TauCeti.perimeter volume ⊤ X).toReal / volume.real X}

/-- Definitional unfolding of `Convex.cheegerConstant`. -/
theorem cheegerConstant_def (Ω : Set E) :
    cheegerConstant Ω = sInf {q : ℝ | ∃ X : Set E, X ⊆ Ω ∧ NullMeasurableSet X volume ∧
      0 < volume X ∧ volume X ≠ ∞ ∧ TauCeti.perimeter volume ⊤ X ≠ ∞ ∧
      q = (TauCeti.perimeter volume ⊤ X).toReal / volume.real X} := by rfl

private def cheegerCompetitors (Ω : Set E) : Set ℝ :=
  {q : ℝ | ∃ X : Set E, X ⊆ Ω ∧ NullMeasurableSet X volume ∧ 0 < volume X ∧
    volume X ≠ ∞ ∧ TauCeti.perimeter volume ⊤ X ≠ ∞ ∧
    q = (TauCeti.perimeter volume ⊤ X).toReal / volume.real X}

private lemma bddBelow_cheegerCompetitors (Ω : Set E) : BddBelow (cheegerCompetitors Ω) :=
  ⟨0, fun _ ⟨_, _, _, _, _, _, hq⟩ ↦ hq ▸ div_nonneg ENNReal.toReal_nonneg measureReal_nonneg⟩

/-- The Cheeger constant of any subset `Ω ⊆ E` is nonnegative. -/
theorem cheegerConstant_nonneg (Ω : Set E) : 0 ≤ cheegerConstant Ω :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, hq⟩ ↦
    hq ▸ div_nonneg ENNReal.toReal_nonneg measureReal_nonneg

/-- Any admissible competitor `X ⊆ Ω` bounds `cheegerConstant Ω` from above. -/
theorem cheegerConstant_le_of_competitor {Ω X : Set E} (hXΩ : X ⊆ Ω)
    (hXm : NullMeasurableSet X volume) (hX0 : 0 < volume X) (hXfin : volume X ≠ ∞)
    (hXP : TauCeti.perimeter volume ⊤ X ≠ ∞) :
    cheegerConstant Ω ≤ (TauCeti.perimeter volume ⊤ X).toReal / volume.real X :=
  csInf_le (bddBelow_cheegerCompetitors Ω) ⟨X, hXΩ, hXm, hX0, hXfin, hXP, rfl⟩

/-- If `Metric.closedBall x₀ r ⊆ Ω` with `0 < r`, then `cheegerConstant Ω ≤ finrank ℝ E / r`. -/
theorem cheegerConstant_le_div_of_closedBall_subset {Ω : Set E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ Ω) :
    cheegerConstant Ω ≤ (Module.finrank ℝ E : ℝ) / r := by
  have hpos : 0 < volume (Metric.ball x₀ r) := measure_ball_pos volume x₀ hr
  have hfin : volume (Metric.ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have hper : TauCeti.perimeter volume ⊤ (Metric.ball x₀ r) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / r) * volume (Metric.ball x₀ r) :=
    TauCeti.perimeter_ball_eq_ofReal_div_mul
  have hv_pos : 0 < volume.real (Metric.ball x₀ r) := ENNReal.toReal_pos hpos.ne' hfin
  refine (cheegerConstant_le_of_competitor (Metric.ball_subset_closedBall.trans hball)
    Metric.isOpen_ball.measurableSet.nullMeasurableSet hpos hfin
    (hper ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).trans_eq ?_
  rw [hper, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hr.le),
    ← Measure.real, mul_div_cancel_right₀ _ hv_pos.ne']

private lemma cheegerCompetitors_nonempty_of_nonempty_interior {Ω : Set E}
    (hΩi : (interior Ω).Nonempty) : (cheegerCompetitors Ω).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hfin : volume (Metric.ball x₀ ε) ≠ ∞ := measure_ball_lt_top.ne
  have hPfin : TauCeti.perimeter volume ⊤ (Metric.ball x₀ ε) ≠ ∞ := by
    rw [TauCeti.perimeter_ball_eq_ofReal_div_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  exact ⟨_, Metric.ball x₀ ε, hball.trans interior_subset,
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, measure_ball_pos volume x₀ hε, hfin,
    hPfin, rfl⟩

/-- Domain antitonicity: if `Ω ⊆ Ω'` and `(interior Ω).Nonempty`, then
`cheegerConstant Ω' ≤ cheegerConstant Ω`. -/
theorem cheegerConstant_antitone_of_nonempty_interior {Ω Ω' : Set E} (hsub : Ω ⊆ Ω')
    (hΩi : (interior Ω).Nonempty) : cheegerConstant Ω' ≤ cheegerConstant Ω :=
  csInf_le_csInf (bddBelow_cheegerCompetitors Ω')
    (cheegerCompetitors_nonempty_of_nonempty_interior hΩi)
    fun _ ⟨X, hXΩ, hXm, hX0, hXfin, hXP, hq⟩ ↦ ⟨X, hXΩ.trans hsub, hXm, hX0, hXfin, hXP, hq⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_eq_preimage_symm_affine {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Φ : E ≃ᵢ F) (s : Set E) :
    Φ '' s = Φ.toRealAffineIsometryEquiv.symm ⁻¹' s := by
  ext y; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
      rw [← hxy]; exact (Φ.toRealAffineIsometryEquiv.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨_, hy, Φ.toRealAffineIsometryEquiv.apply_symm_apply y⟩⟩

private lemma measure_image_isometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵢ F) (s : Set E) : volume (Φ '' s) = volume s := by
  rw [image_eq_preimage_symm_affine Φ s]
  exact Φ.toRealAffineIsometryEquiv.symm.measurePreserving.measure_preimage_emb
    Φ.toRealAffineIsometryEquiv.symm.toHomeomorph.measurableEmbedding s

private lemma cheegerCompetitors_subset_image {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵢ F) (Ω : Set E) : cheegerCompetitors Ω ⊆ cheegerCompetitors (Φ '' Ω) := by
  let f := Φ.toRealAffineIsometryEquiv
  have htop : Opens.comap ⟨f.symm, f.symm.continuous⟩ (⊤ : Opens E) = (⊤ : Opens F) := by
    ext y; simp
  have hper : ∀ s : Set E, TauCeti.perimeter volume ⊤ (Φ '' s) = TauCeti.perimeter volume ⊤ s :=
    fun s ↦ by
      rw [image_eq_preimage_symm_affine Φ s, ← htop]
      exact AffineIsometryEquiv.perimeter_comap f.symm f.symm.measurePreserving
        f.symm.symm.continuous.measurable
  rintro q ⟨X, hXΩ, hXm, hX0, hXfin, hXP, rfl⟩
  refine ⟨Φ '' X, image_mono hXΩ, ?_, by rwa [measure_image_isometryEquiv],
    by rwa [measure_image_isometryEquiv], by rwa [hper], ?_⟩
  · rw [image_eq_preimage_symm_affine Φ X]
    exact hXm.preimage f.symm.measurePreserving.quasiMeasurePreserving
  · simp only [hper, Measure.real, measure_image_isometryEquiv]

/-- Isometric invariance of `cheegerConstant` under any isometric equivalence `Φ : E ≃ᵢ F`. -/
theorem cheegerConstant_image_isometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵢ F) (Ω : Set E) : cheegerConstant (Φ '' Ω) = cheegerConstant Ω := by
  change sInf (cheegerCompetitors (Φ '' Ω)) = sInf (cheegerCompetitors Ω)
  congr 1; refine Subset.antisymm ?_ (cheegerCompetitors_subset_image Φ Ω)
  have hsub := cheegerCompetitors_subset_image Φ.symm (Φ '' Ω)
  rwa [show Φ.symm '' (Φ '' Ω) = Ω by ext x; simp] at hsub

/-- Positive-homothety scaling: for `c > 0`, `cheegerConstant (c • Ω) = c⁻¹ * cheegerConstant Ω`. -/
theorem cheegerConstant_smul_pos {c : ℝ} (hc : 0 < c) (Ω : Set E) :
    cheegerConstant (c • Ω) = c⁻¹ * cheegerConstant Ω := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ S : Set E, cheegerConstant S = 0 := fun S ↦ le_antisymm (by
      by_cases hne : (cheegerCompetitors S).Nonempty
      · rcases hne with ⟨_, X, _, _, hX0, _, _, rfl⟩
        have hXne : X.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hX0
        have hXuniv : X = Set.univ :=
          eq_univ_of_forall fun x ↦ let ⟨y, hy⟩ := hXne; Subsingleton.elim x y ▸ hy
        refine (csInf_le (bddBelow_cheegerCompetitors S) ⟨X, ‹_›, ‹_›, hX0, ‹_›, ‹_›, rfl⟩).trans ?_
        rw [hXuniv, TauCeti.perimeter_univ, ENNReal.toReal_zero, zero_div]
      · change sInf (cheegerCompetitors S) ≤ 0
        rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]) (cheegerConstant_nonneg S)
    rw [hzero, hzero, mul_zero]
  · have hn_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    have hscale : ∀ {d : ℝ} (hd : 0 < d) {X : Set E},
        NullMeasurableSet X volume → 0 < volume X → volume X ≠ ∞ →
        TauCeti.perimeter volume ⊤ X ≠ ∞ →
        NullMeasurableSet (d • X) volume ∧ 0 < volume (d • X) ∧ volume (d • X) ≠ ∞ ∧
          TauCeti.perimeter volume ⊤ (d • X) ≠ ∞ ∧
          (TauCeti.perimeter volume ⊤ (d • X)).toReal / volume.real (d • X) =
            d⁻¹ * ((TauCeti.perimeter volume ⊤ X).toReal / volume.real X) := by
      intro d hd X hXm hX0 hXfin hXP
      have hvol : volume (d • X) = ENNReal.ofReal (d ^ Module.finrank ℝ E) * volume X := by
        rw [Measure.addHaar_smul volume d X, abs_of_pos (pow_pos hd _)]
      have hper : TauCeti.perimeter volume ⊤ (d • X) =
          ENNReal.ofReal (d ^ (Module.finrank ℝ E - 1)) * TauCeti.perimeter volume ⊤ X := by
        have htop1 : MapsTo (fun x : E ↦ d • x)
            ((⊤ : TopologicalSpace.Opens E) : Set E) ((⊤ : TopologicalSpace.Opens E) : Set E) :=
          fun _ _ ↦ trivial
        have htop2 : MapsTo (fun y : E ↦ d⁻¹ • y)
            ((⊤ : TopologicalSpace.Opens E) : Set E) ((⊤ : TopologicalSpace.Opens E) : Set E) :=
          fun _ _ ↦ trivial
        rw [TauCeti.perimeter_smul hd.ne' htop1 htop2, abs_of_pos hd]
      refine ⟨NullMeasurableSet.const_smul hXm d,
        hvol ▸ ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hd _)).ne' hX0.ne',
        hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin,
        hper ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXP, ?_⟩
      have hpow : d ^ Module.finrank ℝ E = d * d ^ (Module.finrank ℝ E - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos]; rw [pow_succ']
      rw [hper, Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hd.le _), ENNReal.toReal_ofReal (pow_nonneg hd.le _),
        ← Measure.real, hpow]
      field_simp [hd.ne', (pow_pos hd (Module.finrank ℝ E - 1)).ne']
    have hset : cheegerCompetitors (c • Ω) = c⁻¹ • cheegerCompetitors Ω := Set.ext fun q ↦ by
      simp only [cheegerCompetitors, mem_smul_set, smul_eq_mul, mem_ofPred_eq]
      refine ⟨fun ⟨Y, hYΩ, hYm, hY0, hYfin, hYP, hq⟩ ↦ ?_,
        fun ⟨_, ⟨X, hXΩ, hXm, hX0, hXfin, hXP, hq'⟩, hq⟩ ↦ ?_⟩
      · obtain ⟨hm, h0, hfin, hP, hrat⟩ := hscale (inv_pos.mpr hc) hYm hY0 hYfin hYP
        have hsub : c⁻¹ • Y ⊆ Ω := by
          rintro _ ⟨y, hy, rfl⟩; rcases hYΩ hy with ⟨z, hz, rfl⟩
          simpa [inv_smul_smul₀ hc.ne'] using hz
        exact ⟨_, ⟨c⁻¹ • Y, hsub, hm, h0, hfin, hP, rfl⟩,
          by rw [hq, hrat, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩
      · obtain ⟨hm, h0, hfin, hP, hrat⟩ := hscale hc hXm hX0 hXfin hXP
        exact ⟨c • X, Set.smul_set_mono hXΩ, hm, h0, hfin, hP, by rw [← hq, hq', hrat]⟩
    change sInf (cheegerCompetitors (c • Ω)) = c⁻¹ * sInf (cheegerCompetitors Ω)
    rw [hset, ← smul_eq_mul, Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le)]

end CheegerConstant

/-! ### 2. Planar Cheeger Radius and Inner-Parallel Area Balance -/

section PlanarCheegerRadius

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The planar Cheeger radius
$t_\star(\Omega) = \sup \{ t \ge 0 : \pi t^2 \le \mathrm{vol}_2(\Omega_t) \}$. -/
def planarCheegerRadius (Ω : Set E₂) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ Real.pi * t ^ 2 ≤ volume.real (innerParallel t Ω)}

/-- Definitional unfolding of `Convex.planarCheegerRadius`. -/
theorem planarCheegerRadius_def (Ω : Set E₂) :
    planarCheegerRadius Ω =
      sSup {t : ℝ | 0 ≤ t ∧ Real.pi * t ^ 2 ≤ volume.real (innerParallel t Ω)} := by rfl

private def planarCheegerSet (Ω : Set E₂) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ Real.pi * t ^ 2 ≤ volume.real (innerParallel t Ω)}

private lemma bddAbove_planarCheegerSet_of_isBounded {Ω : Set E₂} (hΩb : Bornology.IsBounded Ω) :
    BddAbove (planarCheegerSet Ω) := by
  refine ⟨SpaceForm.inradius (closure Ω) + 1, fun t ⟨_, ht⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hΩempty : innerParallel t Ω = ∅ := eq_empty_of_subset (innerParallel_mono_set subset_closure)
    (innerParallel_eq_empty_of_inradius_lt hΩb.isCompact_closure (by linarith))
  rw [hΩempty, measureReal_empty] at ht
  linarith [mul_pos Real.pi_pos
    (sq_pos_of_pos (by linarith [SpaceForm.inradius_nonneg (closure Ω)] : 0 < t))]

private lemma strictAntiOn_innerParallel_diff_pi_sq {Ω : Set E₂} (hΩc : IsCompact Ω) :
    StrictAntiOn (fun t ↦ volume.real (innerParallel t Ω) - Real.pi * t ^ 2) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hs; have ht0 : 0 ≤ t := ht
  have hvol : volume.real (innerParallel t Ω) ≤ volume.real (innerParallel s Ω) :=
    ENNReal.toReal_mono (isCompact_innerParallel hΩc hs0).measure_lt_top.ne
      (measure_mono (innerParallel_antitone_radius hst.le Ω))
  dsimp only; linarith [mul_lt_mul_of_pos_left (show s ^ 2 < t ^ 2 by nlinarith) Real.pi_pos]

private lemma exists_planarCheegerRadius_root {Ω : Set E₂} (hΩc : IsCompact Ω)
    (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    ∃ t₀ ∈ Set.Ioo 0 (SpaceForm.inradius Ω),
      volume.real (innerParallel t₀ Ω) = Real.pi * t₀ ^ 2 := by
  set r := SpaceForm.inradius Ω
  have hr_pos : 0 < r := inradius_pos_of_isCompact_convex_nonempty_interior hΩc hΩi
  let φ : ℝ → ℝ := fun t ↦ volume.real (innerParallel t Ω) - Real.pi * t ^ 2
  have hcont : ContinuousOn φ (Set.Icc 0 r) :=
    (continuousOn_volume_real_innerParallel_planar hΩc hΩ hΩi).sub
      (continuous_const.mul (continuous_pow 2)).continuousOn
  have hv_pos : 0 < volume Ω :=
    (isOpen_interior.measure_pos volume hΩi).trans_le (measure_mono interior_subset)
  have hvr_pos : 0 < volume.real Ω := ENNReal.toReal_pos hv_pos.ne' hΩc.measure_lt_top.ne
  have hφ0 : 0 < φ 0 := by dsimp only [φ]; rw [innerParallel_zero]; linarith
  have hφr : φ r < 0 := by
    dsimp only [φ]
    rw [volume_real_innerParallel_eq_zero_of_inradius_le (by decide : 1 ≤ 2) hΩc hΩ le_rfl]
    nlinarith [Real.pi_pos, sq_pos_of_pos hr_pos]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hr_pos.le hcont ⟨hφr.le, hφ0.le⟩
  exact ⟨t₀, ⟨lt_of_le_of_ne ht₀_mem.1 (fun h ↦ by rw [← h] at ht₀_eq; linarith),
    lt_of_le_of_ne ht₀_mem.2 (fun h ↦ by rw [h] at ht₀_eq; linarith)⟩, sub_eq_zero.mp ht₀_eq⟩

/-- Unique positive area-balance root $\mathrm{vol}_2(\Omega_t) = \pi t^2$ on a planar convex
body. -/
theorem existsUnique_planarCheegerRadius {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) :
    ∃! t : ℝ, 0 < t ∧ volume.real (innerParallel t Ω) = Real.pi * t ^ 2 := by
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_planarCheegerRadius_root hΩc hΩ hΩi
  refine ⟨t₀, ⟨ht₀_mem.1, ht₀_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦ ?_⟩
  have hanti := strictAntiOn_innerParallel_diff_pi_sq hΩc
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have h := hanti ht_pos.le ht₀_mem.1.le hlt; dsimp only at h; linarith
  · rfl
  · have h := hanti ht₀_mem.1.le ht_pos.le hgt; dsimp only at h; linarith

private lemma planarCheegerRadius_eq_root {Ω : Set E₂} (hΩc : IsCompact Ω) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (heq : volume.real (innerParallel t₀ Ω) = Real.pi * t₀ ^ 2) :
    planarCheegerRadius Ω = t₀ := by
  have hanti := strictAntiOn_innerParallel_diff_pi_sq hΩc
  have hset : planarCheegerSet Ω = Set.Icc 0 t₀ := Set.ext fun t ↦ by
    simp only [planarCheegerSet, mem_ofPred_eq]
    refine ⟨fun ⟨ht0, ht⟩ ↦ ⟨ht0, ?_⟩, fun ⟨ht0, htle⟩ ↦ ⟨ht0, ?_⟩⟩
    · by_contra hgt; push Not at hgt
      have h := hanti ht₀.le ht0 hgt; dsimp only at h; linarith
    · rcases eq_or_lt_of_le htle with rfl | hlt
      · exact heq.ge
      · have h := hanti ht0 ht₀.le hlt; dsimp only at h; linarith
  change sSup (planarCheegerSet Ω) = t₀; rw [hset, csSup_Icc ht₀.le]

private lemma planarCheegerRadius_spec {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) :
    planarCheegerRadius Ω ∈ Set.Ioo 0 (SpaceForm.inradius Ω) ∧
      volume.real (innerParallel (planarCheegerRadius Ω) Ω) =
        Real.pi * planarCheegerRadius Ω ^ 2 := by
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_planarCheegerRadius_root hΩc hΩ hΩi
  rw [planarCheegerRadius_eq_root hΩc ht₀_mem.1 ht₀_eq]; exact ⟨ht₀_mem, ht₀_eq⟩

/-- For every planar convex body $\Omega \subseteq \mathbb{R}^2$, `0 < planarCheegerRadius Ω`. -/
theorem planarCheegerRadius_pos {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) : 0 < planarCheegerRadius Ω :=
  (planarCheegerRadius_spec hΩc hΩ hΩi).1.1

/-- For every planar convex body $\Omega \subseteq \mathbb{R}^2$,
`planarCheegerRadius Ω < SpaceForm.inradius Ω`. -/
theorem planarCheegerRadius_lt_inradius {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) : planarCheegerRadius Ω < SpaceForm.inradius Ω :=
  (planarCheegerRadius_spec hΩc hΩ hΩi).1.2

/-- Area-balance identity $\mathrm{vol}_2(\Omega_{t_\star}) = \pi t_\star^2$ for a planar convex
body. -/
theorem volume_real_innerParallel_planarCheegerRadius {Ω : Set E₂} (hΩc : IsCompact Ω)
    (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    volume.real (innerParallel (planarCheegerRadius Ω) Ω) =
      Real.pi * planarCheegerRadius Ω ^ 2 :=
  (planarCheegerRadius_spec hΩc hΩ hΩi).2

/-- Uniqueness characterization of `planarCheegerRadius Ω` on a planar convex body. -/
theorem planarCheegerRadius_eq_iff {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) {t : ℝ} :
    planarCheegerRadius Ω = t ↔ 0 < t ∧ volume.real (innerParallel t Ω) = Real.pi * t ^ 2 :=
  ⟨fun h ↦ h ▸ ⟨planarCheegerRadius_pos hΩc hΩ hΩi,
    volume_real_innerParallel_planarCheegerRadius hΩc hΩ hΩi⟩,
    fun ⟨ht, heq⟩ ↦ planarCheegerRadius_eq_root hΩc ht heq⟩

/-- Isometric invariance of `planarCheegerRadius` under Euclidean isometries of $\mathbb{R}^2$. -/
theorem planarCheegerRadius_image_isometryEquiv (Φ : E₂ ≃ᵢ E₂) (Ω : Set E₂) :
    planarCheegerRadius (Φ '' Ω) = planarCheegerRadius Ω := by
  rw [planarCheegerRadius_def, planarCheegerRadius_def]; congr 1; ext t
  simp only [mem_ofPred_eq, innerParallel_image_isometryEquiv, Measure.real,
    measure_image_isometryEquiv]

/-- Positive-homothety scaling: for `c > 0`,
`planarCheegerRadius (c • Ω) = c * planarCheegerRadius Ω`. -/
theorem planarCheegerRadius_smul_pos {c : ℝ} (hc : 0 < c) (Ω : Set E₂) :
    planarCheegerRadius (c • Ω) = c * planarCheegerRadius Ω := by
  have hset : planarCheegerSet (c • Ω) = c • planarCheegerSet Ω := Set.ext fun s ↦ by
    simp only [planarCheegerSet, mem_smul_set, smul_eq_mul, mem_ofPred_eq]
    refine ⟨fun ⟨hs0, hs⟩ ↦ ⟨c⁻¹ * s, ⟨mul_nonneg (inv_nonneg.mpr hc.le) hs0, ?_⟩,
      mul_inv_cancel_left₀ hc.ne' s⟩, fun ⟨t, ⟨ht0, ht⟩, hEq⟩ ↦ ⟨hEq ▸ mul_nonneg hc.le ht0, ?_⟩⟩
    · have heq : s = c * (c⁻¹ * s) := (mul_inv_cancel_left₀ hc.ne' s).symm
      rw [heq, innerParallel_smul_pos hc, Measure.real, Measure.addHaar_smul volume c,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc 2), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc.le 2), ← Measure.real,
        show Real.pi * (c * (c⁻¹ * s)) ^ 2 = c ^ 2 * (Real.pi * (c⁻¹ * s) ^ 2) by ring] at hs
      exact le_of_mul_le_mul_left hs (pow_pos hc 2)
    · rw [← hEq, innerParallel_smul_pos hc, Measure.real, Measure.addHaar_smul volume c,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc 2), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc.le 2), ← Measure.real]
      exact (show Real.pi * (c * t) ^ 2 = c ^ 2 * (Real.pi * t ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_left ht (pow_nonneg hc.le 2))
  change sSup (planarCheegerSet (c • Ω)) = c * sSup (planarCheegerSet Ω)
  rw [hset, ← smul_eq_mul, Real.sSup_smul_of_nonneg hc.le]

/-- Inclusion monotonicity: if `Ω₁ ⊆ Ω₂` and `Ω₂` is bounded, then
`planarCheegerRadius Ω₁ ≤ planarCheegerRadius Ω₂`. -/
theorem planarCheegerRadius_mono {Ω₁ Ω₂ : Set E₂} (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₂b : Bornology.IsBounded Ω₂) : planarCheegerRadius Ω₁ ≤ planarCheegerRadius Ω₂ := by
  refine csSup_le_csSup (bddAbove_planarCheegerSet_of_isBounded hΩ₂b)
    ⟨0, ⟨le_rfl, by simp [measureReal_nonneg]⟩⟩ fun t ⟨ht0, ht⟩ ↦ ⟨ht0, ht.trans ?_⟩
  exact ENNReal.toReal_mono (hΩ₂b.subset (innerParallel_subset_self ht0 Ω₂)).measure_lt_top.ne
    (measure_mono (innerParallel_mono_set hsub))

end PlanarCheegerRadius

/-! ### 3. Regular Smooth Superlevel Component Decomposition -/

section SmoothSuperlevelComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma smooth_superlevel_boundary_collar {u : E → ℝ} (hu : ContDiff ℝ 1 u) {τ : ℝ}
    (hreg : ∀ x, u x = τ → fderiv ℝ u x ≠ 0)
    (hfront : frontier {x : E | τ < u x} = {x : E | u x = τ})
    {p : E} (hp : p ∈ frontier {x : E | τ < u x}) :
    ∃ δ > 0, ∃ q ∈ {x : E | τ < u x}, ∀ x ∈ Metric.ball p δ ∩ {x : E | τ < u x},
      connectedComponentIn {x : E | τ < u x} x = connectedComponentIn {x : E | τ < u x} q := by
  let U : Set E := {x : E | τ < u x}
  have hp_eq : u p = τ := by rwa [hfront, mem_ofPred_eq] at hp
  have hfp_ne : fderiv ℝ u p ≠ 0 := hreg p hp_eq
  let gp : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u p)
  have hgp_ne : gp ≠ 0 := fun h ↦ hfp_ne ((LinearEquiv.map_eq_zero_iff _).mp h)
  have hgp_norm : ‖gp‖ = ‖fderiv ℝ u p‖ := LinearIsometryEquiv.norm_map _ _
  set cp : ℝ := ‖gp‖; have hcp_pos : 0 < cp := norm_pos_iff.mpr hgp_ne
  let vp : E := cp⁻¹ • gp; have hvp_norm : ‖vp‖ = 1 := norm_smul_inv_norm hgp_ne
  have hfp_vp : fderiv ℝ u p vp = cp := by
    rw [((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ u p)).symm,
      InnerProductSpace.toDual_apply_apply]; dsimp only [vp]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hcp_pos.ne']
  have hDf_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((isOpen_lt continuous_const (hDf_cont.clm_apply continuous_const)).mem_nhds
      (by change cp / 2 < fderiv ℝ u p vp; linarith [hfp_vp]))
    ((isOpen_lt hDf_cont.norm continuous_const).mem_nhds
      (by change ‖fderiv ℝ u p‖ < 2 * cp; linarith [hgp_norm]))
  set ρ : ℝ := ρ₀ / 2; have hρ_pos : 0 < ρ := by positivity
  have hball_bounds : ∀ z ∈ Metric.ball p (2 * ρ),
      cp / 2 ≤ fderiv ℝ u z vp ∧ ‖fderiv ℝ u z‖ ≤ 2 * cp := fun z hz ↦ by
    rw [show 2 * ρ = ρ₀ from mul_div_cancel₀ _ two_ne_zero] at hz
    exact ⟨(hρ₀ hz).1.le, (hρ₀ hz).2.le⟩
  have hray : ∀ z₀ ∈ Metric.ball p ρ, ∀ t ∈ Set.Icc (0 : ℝ) (ρ / 2),
      (cp / 2) * t ≤ u (z₀ + t • vp) - u z₀ := fun z₀ hz₀ t ⟨ht0, ht_le⟩ ↦ by
    let g : ℝ → ℝ := fun s ↦ u (z₀ + s • vp)
    have hg_deriv : ∀ s, HasDerivAt g (fderiv ℝ u (z₀ + s • vp) vp) s := fun s ↦
      (hu.differentiable one_ne_zero (z₀ + s • vp)).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const vp).const_add z₀)
    have hlow : ∀ s ∈ interior (Set.Icc 0 t), cp / 2 ≤ deriv g s := fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]
      refine (hball_bounds (z₀ + s • vp) ?_).1
      rw [mem_ball, dist_eq_norm, add_sub_right_comm]; refine (norm_add_le _ _).trans_lt ?_
      rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.1.le, hvp_norm, mul_one]
      linarith [mem_ball.mp hz₀, hs.2]
    simpa [g] using Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t)
      (hu.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) hlow
      0 ⟨le_rfl, ht0⟩ t ⟨ht0, le_rfl⟩ ht0
  let q : E := p + (ρ / 2) • vp
  have hq_val : τ + cp * ρ / 4 ≤ u q := by
    have h := hray p (mem_ball_self hρ_pos) (ρ / 2) ⟨by positivity, le_rfl⟩
    dsimp only [q]; linarith [hp_eq]
  refine ⟨ρ / 16, by positivity, q, by change τ < u q; linarith [mul_pos hcp_pos hρ_pos],
    fun x ⟨hx_ball, hxU⟩ ↦ ?_⟩
  let y : E := x + (ρ / 2) • vp
  have hseg1 : _root_.segment ℝ x y ⊆ U := by
    rw [segment_eq_image ℝ]; rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩; dsimp only
    rw [show (1 - θ) • x + θ • y = x + (θ * (ρ / 2)) • vp by
      dsimp only [y]; rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]]
    have h := hray x (Metric.ball_subset_ball (by linarith) hx_ball) (θ * (ρ / 2))
      ⟨by positivity, mul_le_of_le_one_left (by positivity) hθ1⟩
    have hux : τ < u x := hxU
    change τ < u (x + (θ * (ρ / 2)) • vp)
    linarith [show 0 ≤ (cp / 2) * (θ * (ρ / 2)) by positivity]
  have hseg2 : _root_.segment ℝ y q ⊆ U := fun z hz ↦ by
    have hy_q : y ∈ Metric.ball q (ρ / 16) := by
      dsimp only [y, q]; rw [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
      exact mem_ball.mp hx_ball
    have hq_sub : Metric.ball q (ρ / 16) ⊆ Metric.ball p (2 * ρ) := fun w hw ↦ by
      rw [mem_ball] at hw ⊢
      have hqp : dist q p = ρ / 2 := by
        dsimp only [q]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), hvp_norm, mul_one]
      linarith [dist_triangle w q p]
    have hz_ball := (convex_ball q (ρ / 16)).segment_subset hy_q (mem_ball_self (by positivity)) hz
    have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := u) (f' := fderiv ℝ u) (C := 2 * cp) (s := Metric.ball q (ρ / 16))
      (fun w _ ↦ (hu.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw ↦ (hball_bounds w (hq_sub hw)).2)
      (convex_ball q (ρ / 16)) (mem_ball_self (by positivity)) hz_ball
    rw [Real.norm_eq_abs] at hlip
    have hzq : ‖z - q‖ < ρ / 16 := by rwa [← dist_eq_norm, ← mem_ball]
    have habs : |u z - u q| ≤ cp * ρ / 8 := hlip.trans (by nlinarith [hcp_pos])
    change τ < u z; linarith [(abs_le.mp habs).1, mul_pos hcp_pos hρ_pos]
  exact (connectedComponentIn_eq ((convex_segment x y).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ x y) hseg1 (right_mem_segment ℝ x y))).trans
    (connectedComponentIn_eq ((convex_segment y q).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ y q) hseg2 (right_mem_segment ℝ y q)))

/-- **Finite Separated Component Decomposition of Regular Smooth Superlevels**: for a $C^1$
function $u : E \to \mathbb{R}$ and regular value $\tau$ with compact $\overline{U}$ and
$\partial U = \{u = \tau\}$ ($U = \{\tau < u\}$), $U$ decomposes into finitely many connected
components $V_j$ with pairwise disjoint compact closures, summing both measure and perimeter. -/
theorem smooth_superlevel_finite_components {u : E → ℝ} (hu : ContDiff ℝ 1 u) {τ : ℝ}
    (hreg : ∀ x, u x = τ → fderiv ℝ u x ≠ 0)
    (hUc : IsCompact (closure {x : E | τ < u x}))
    (hfront : frontier {x : E | τ < u x} = {x : E | u x = τ}) :
    ∃ (m : ℕ) (V : Fin m → Set E),
      Function.Injective V ∧
      {C : Set E | ∃ x ∈ {x : E | τ < u x}, C = connectedComponentIn {x : E | τ < u x} x} =
        Set.range V ∧
      {x : E | τ < u x} = ⋃ j, V j ∧
      (∀ j, (V j).Nonempty ∧ Bornology.IsBounded (V j) ∧ IsOpen (V j) ∧ IsConnected (V j) ∧
        frontier (V j) ⊆ frontier {x : E | τ < u x} ∧ IsCompact (closure (V j))) ∧
      Pairwise (fun i j ↦ Disjoint (closure (V i)) (closure (V j))) ∧
      volume {x : E | τ < u x} = ∑ j, volume (V j) ∧
      volume.real {x : E | τ < u x} = ∑ j, volume.real (V j) ∧
      TauCeti.perimeter volume ⊤ {x : E | τ < u x} =
        ∑ j, TauCeti.perimeter volume ⊤ (V j) := by
  classical
  let U : Set E := {x : E | τ < u x}
  have hUo : IsOpen U := isOpen_lt continuous_const hu.continuous
  let comps : Set (Set E) := {C : Set E | ∃ x ∈ U, C = connectedComponentIn U x}
  have hdisj_cl : ∀ {C₁ C₂ : Set E}, C₁ ∈ comps → C₂ ∈ comps → C₁ ≠ C₂ →
      Disjoint (closure C₁) (closure C₂) := by
    rintro _ _ ⟨x₁, _, rfl⟩ ⟨x₂, _, rfl⟩ hne; rw [Set.disjoint_left]; intro p hp₁ hp₂
    by_cases hpU : p ∈ U
    · have hmem := hUo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpU)
      obtain ⟨y₁, hy₁_p, hy₁⟩ := mem_closure_iff_nhds.mp hp₁ _ hmem
      obtain ⟨y₂, hy₂_p, hy₂⟩ := mem_closure_iff_nhds.mp hp₂ _ hmem
      exact hne (((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₁_p).symm).trans
        ((connectedComponentIn_eq hy₂).trans (connectedComponentIn_eq hy₂_p).symm).symm)
    · have hp_fr : p ∈ frontier U := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨closure_mono (connectedComponentIn_subset U x₁) hp₁, subset_closure hpU⟩
      obtain ⟨δ, hδ, q, _, hq_col⟩ := smooth_superlevel_boundary_collar hu hreg hfront hp_fr
      obtain ⟨y₁, hy₁_b, hy₁⟩ := mem_closure_iff_nhds.mp hp₁ _ (Metric.ball_mem_nhds p hδ)
      obtain ⟨y₂, hy₂_b, hy₂⟩ := mem_closure_iff_nhds.mp hp₂ _ (Metric.ball_mem_nhds p hδ)
      exact hne (((connectedComponentIn_eq hy₁).trans
        (hq_col y₁ ⟨hy₁_b, connectedComponentIn_subset U x₁ hy₁⟩)).trans
        ((connectedComponentIn_eq hy₂).trans
          (hq_col y₂ ⟨hy₂_b, connectedComponentIn_subset U x₂ hy₂⟩)).symm)
  have hfin_comps : comps.Finite := by
    by_cases hUne : U.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hUne
      have hcov_pt : ∀ p : E, ∃ (W : Set E) (z : E), IsOpen W ∧ z ∈ U ∧
          (p ∈ closure U → p ∈ W ∧ ∀ x ∈ W ∩ U,
            connectedComponentIn U x = connectedComponentIn U z) := fun p ↦ by
        by_cases hp : p ∈ closure U
        · by_cases hpU : p ∈ U
          · exact ⟨connectedComponentIn U p, p, hUo.connectedComponentIn, hpU, fun _ ↦
              ⟨mem_connectedComponentIn hpU, fun _ ⟨hx_comp, _⟩ ↦
                (connectedComponentIn_eq hx_comp).symm⟩⟩
          · have hp_fr : p ∈ frontier U := by
              rw [frontier_eq_closure_inter_closure]; exact ⟨hp, subset_closure hpU⟩
            obtain ⟨δ, hδ, q, hqU, hq_col⟩ :=
              smooth_superlevel_boundary_collar hu hreg hfront hp_fr
            exact ⟨Metric.ball p δ, q, Metric.isOpen_ball, hqU,
              fun _ ↦ ⟨Metric.mem_ball_self hδ, hq_col⟩⟩
        · exact ⟨Set.univ, x₀, isOpen_univ, hx₀, fun h ↦ absurd h hp⟩
      choose Wp zp hWp_open _ hWp_spec using hcov_pt
      obtain ⟨S, hS_mem, hS_cov⟩ := hUc.elim_nhds_subcover Wp fun p hp ↦
        (hWp_open p).mem_nhds (hWp_spec p hp).1
      refine (S.finite_toSet.image fun p ↦ connectedComponentIn U (zp p)).subset ?_
      rintro _ ⟨x, hxU, rfl⟩
      rcases mem_iUnion₂.mp (hS_cov (subset_closure hxU)) with ⟨p, hpS, hxp⟩
      exact ⟨p, hpS, ((hWp_spec p (hS_mem p hpS)).2 x ⟨hxp, hxU⟩).symm⟩
    · exact (show comps = ∅ by ext C; simp [comps, Set.not_nonempty_iff_eq_empty.mp hUne]) ▸
        Set.finite_empty
  let F : Finset (Set E) := hfin_comps.toFinset
  let eFin : Fin F.card ≃ F := F.equivFin.symm
  let V : Fin F.card → Set E := fun j ↦ (eFin j : Set E)
  have hV_inj : Function.Injective V := Subtype.val_injective.comp eFin.injective
  have hV_mem : ∀ j, V j ∈ comps := fun j ↦ hfin_comps.mem_toFinset.mp (eFin j).property
  have hrange : comps = Set.range V := Set.ext fun C ↦
    ⟨fun hC ↦ ⟨eFin.symm ⟨C, hfin_comps.mem_toFinset.mpr hC⟩, by simp [V]⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ hV_mem j⟩
  have hU_eq : U = ⋃ j, V j := Set.ext fun x ↦ by
    simp only [mem_iUnion]; refine ⟨fun hxU ↦ ?_, fun ⟨j, hxj⟩ ↦ ?_⟩
    · rcases (hrange ▸ ⟨x, hxU, rfl⟩ : connectedComponentIn U x ∈ Set.range V) with ⟨j, hj⟩
      exact ⟨j, hj ▸ mem_connectedComponentIn hxU⟩
    · rcases hV_mem j with ⟨y, _, hy_eq⟩; exact connectedComponentIn_subset U y (hy_eq ▸ hxj)
  have hdisj_V_cl : Pairwise fun i j ↦ Disjoint (closure (V i)) (closure (V j)) :=
    fun i j hij ↦ hdisj_cl (hV_mem i) (hV_mem j) (hV_inj.ne hij)
  have hdisj_V : Pairwise fun i j ↦ Disjoint (V i) (V j) :=
    fun i j hij ↦ (hdisj_V_cl hij).mono subset_closure subset_closure
  have hV_props : ∀ j, (V j).Nonempty ∧ Bornology.IsBounded (V j) ∧ IsOpen (V j) ∧
      IsConnected (V j) ∧ frontier (V j) ⊆ frontier U ∧ IsCompact (closure (V j)) := fun j ↦ by
    rcases hV_mem j with ⟨x, hxU, hx_eq⟩
    have hVj_open : IsOpen (V j) := hx_eq ▸ hUo.connectedComponentIn
    have hVj_ne : (V j).Nonempty := ⟨x, hx_eq ▸ mem_connectedComponentIn hxU⟩
    have hVj_cl_sub : closure (V j) ⊆ closure U :=
      closure_mono (hx_eq ▸ connectedComponentIn_subset U x)
    have hVj_cl_cpt := hUc.of_isClosed_subset isClosed_closure hVj_cl_sub
    refine ⟨hVj_ne, hVj_cl_cpt.isBounded.subset subset_closure, hVj_open,
      ⟨hVj_ne, hx_eq ▸ isPreconnected_connectedComponentIn⟩, fun y hy ↦ ?_, hVj_cl_cpt⟩
    rw [hVj_open.frontier_eq] at hy; rw [hUo.frontier_eq]
    refine ⟨hVj_cl_sub hy.1, fun hyU ↦ ?_⟩
    rw [hU_eq, mem_iUnion] at hyU; rcases hyU with ⟨i, hyi⟩
    exact if hij : j = i then hy.2 (hij ▸ hyi)
      else Set.disjoint_left.mp (hdisj_V_cl hij) hy.1 (subset_closure hyi)
  have hvol : volume U = ∑ j, volume (V j) := by
    rw [hU_eq, measure_iUnion hdisj_V fun j ↦ (hV_props j).2.2.1.measurableSet, tsum_fintype]
  have hvol_real : volume.real U = ∑ j, volume.real (V j) := by
    simp only [Measure.real]
    rw [hvol, ENNReal.toReal_sum fun j _ ↦ (hV_props j).2.1.measure_lt_top.ne]
  have hper : TauCeti.perimeter volume ⊤ U = ∑ j, TauCeti.perimeter volume ⊤ (V j) := by
    have hfin_per : ∀ s : Finset (Fin F.card),
        TauCeti.perimeter volume ⊤ (⋃ j ∈ s, V j) =
          ∑ j ∈ s, TauCeti.perimeter volume ⊤ (V j) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [TauCeti.perimeter_empty]
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
        refine TauCeti.perimeter_union_of_disjoint_closure
          (hV_props a).2.2.1.measurableSet.nullMeasurableSet
          (isOpen_biUnion fun j _ ↦ (hV_props j).2.2.1).measurableSet.nullMeasurableSet ?_
        rw [s.closure_biUnion, disjoint_iUnion₂_right]
        exact fun j hj ↦ hdisj_V_cl fun h ↦ ha (h ▸ hj)
    simpa [hU_eq] using hfin_per Finset.univ
  exact ⟨F.card, V, hV_inj, hrange, hU_eq, hV_props, hdisj_V_cl, hvol, hvol_real, hper⟩

end SmoothSuperlevelComponents

/-! ### 4. Planar Crofton--Cauchy Convex-Hull Perimeter Inequality -/

section CroftonConvexHull

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private lemma perimeter_eq_frontier_planar {A : Set E₂} (hA : Convex ℝ A)
    (hAi : (interior A).Nonempty) : TauCeti.perimeter volume ⊤ A = μHE[1] (frontier A) := by
  have h := hA.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hAi
  rwa [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl] at h

private lemma expand_planarRot90 (u : S₁) (x : E₂) :
    ⟪x, (u : E₂)⟫ • (u : E₂) + ⟪x, ConvexBody.planarRot90 (u : E₂)⟫ •
      ConvexBody.planarRot90 (u : E₂) = x := by
  have hu_sq : (u : E₂) 0 ^ 2 + (u : E₂) 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (u : E₂)
    rw [norm_eq_of_mem_sphere u, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hi1 : ⟪x, (u : E₂)⟫ = x 0 * (u : E₂) 0 + x 1 * (u : E₂) 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hi2 : ⟪x, ConvexBody.planarRot90 (u : E₂)⟫ = -(x 0 * (u : E₂) 1) + x 1 * (u : E₂) 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  rw [hi1, hi2]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ConvexBody.planarRot90_apply_zero]; linear_combination x 0 * hu_sq
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ConvexBody.planarRot90_apply_one]; linear_combination x 1 * hu_sq

private def orthLineLinearEquiv (u : S₁) : ℝ ≃ₗ[ℝ] (ℝ ∙ ConvexBody.planarRot90 (u : E₂))ᗮ where
  toFun s := ⟨s • (u : E₂), by
    rw [Submodule.mem_orthogonal']; intro _ hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      ConvexBody.inner_planarRot90_self, mul_zero, mul_zero]⟩
  map_add' s₁ s₂ := Subtype.ext (add_smul s₁ s₂ (u : E₂))
  map_smul' c s := Subtype.ext (mul_smul c s (u : E₂))
  invFun y := ⟪(y : E₂), (u : E₂)⟫
  left_inv s := by simp [real_inner_smul_left, norm_eq_of_mem_sphere u]
  right_inv y := Subtype.ext <| by
    have hy0 := (Submodule.mem_orthogonal' _ _).mp y.property _
        (Submodule.mem_span_singleton_self _)
    have hex := expand_planarRot90 u (y : E₂); rwa [hy0, zero_smul, add_zero] at hex

private def orthLineIso (u : S₁) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ ConvexBody.planarRot90 (u : E₂))ᗮ :=
  LinearIsometryEquiv.ofBounds (orthLineLinearEquiv u)
    (fun s ↦ by change ‖s • (u : E₂)‖ ≤ ‖s‖; rw [norm_smul, norm_eq_of_mem_sphere u, mul_one])
    (fun y ↦ by
      change ‖⟪(y : E₂), (u : E₂)⟫‖ ≤ ‖(y : E₂)‖; rw [Real.norm_eq_abs]
      simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm (y : E₂) (u : E₂))

private lemma innerSupportFun_closure_convexHull {V : Set E₂} (hVb : Bornology.IsBounded V)
    (hVne : V.Nonempty) (hC_conv : Convex ℝ (closure (convexHull ℝ V)))
    (hC_cpt : IsCompact (closure (convexHull ℝ V))) (w : E₂) :
    (⟨closure (convexHull ℝ V), hC_conv, hC_cpt,
      hVne.mono ((subset_convexHull ℝ V).trans subset_closure)⟩ : ConvexBody E₂).innerSupportFun w =
      sSup ((fun x : E₂ ↦ ⟪x, w⟫) '' V) := by
  let CB : ConvexBody E₂ := ⟨closure (convexHull ℝ V), hC_conv, hC_cpt,
    hVne.mono ((subset_convexHull ℝ V).trans subset_closure)⟩
  obtain ⟨R, hR⟩ := hVb.subset_closedBall 0
  have hJw_bdd : BddAbove ((fun x : E₂ ↦ ⟪x, w⟫) '' V) :=
    ⟨max R 0 * ‖w‖, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (real_inner_le_norm x w).trans
      (mul_le_mul_of_nonneg_right ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
        (norm_nonneg w))⟩
  refine le_antisymm (CB.innerSupportFun_le_iff.mpr ?_) ?_
  · set b := sSup ((fun x : E₂ ↦ ⟪x, w⟫) '' V)
    have hH_conv : Convex ℝ {x : E₂ | ⟪x, w⟫ ≤ b} := fun x hx y hy p q hp hq hpq ↦ by
      change ⟪p • x + q • y, w⟫ ≤ b; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hx' : ⟪x, w⟫ ≤ b := hx; have hy' : ⟪y, w⟫ ≤ b := hy
      calc p * ⟪x, w⟫ + q * ⟪y, w⟫ ≤ p * b + q * b := by gcongr
        _ = b := by rw [← add_mul, hpq, one_mul]
    exact closure_minimal (convexHull_min (fun x hx ↦ le_csSup hJw_bdd ⟨x, hx, rfl⟩) hH_conv)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  · obtain ⟨x₀, hx₀⟩ := hVne
    exact csSup_le ⟨⟪x₀, w⟫, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hEq⟩ ↦
      hEq ▸ CB.inner_le_innerSupportFun w (((subset_convexHull ℝ V).trans subset_closure) hx)

private lemma two_mul_width_le_lintegral_section_perimeter {V : Set E₂} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVconn : IsConnected V)
    (hC_conv : Convex ℝ (closure (convexHull ℝ V)))
    (hC_cpt : IsCompact (closure (convexHull ℝ V))) (u : S₁) :
    let CB : ConvexBody E₂ := ⟨closure (convexHull ℝ V), hC_conv, hC_cpt,
      hVconn.nonempty.mono ((subset_convexHull ℝ V).trans subset_closure)⟩
    ENNReal.ofReal (2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) ≤
      ∫⁻ y : (ℝ ∙ ConvexBody.planarRot90 (u : E₂))ᗮ,
        TauCeti.perimeter volume ⊤ {t : ℝ |
          (y : E₂) + t • ConvexBody.planarRot90 (u : E₂) ∈ V} := by
  intro CB
  let e : E₂ := ConvexBody.planarRot90 (u : E₂)
  have he : ‖e‖ = 1 := by rw [ConvexBody.norm_planarRot90]; exact norm_eq_of_mem_sphere u
  let ι := orthLineIso u
  rw [show (∫⁻ y : (ℝ ∙ e)ᗮ, TauCeti.perimeter volume ⊤ {t : ℝ | (y : E₂) + t • e ∈ V}) =
      ∫⁻ s : ℝ, TauCeti.perimeter volume ⊤ {t : ℝ | s • (u : E₂) + t • e ∈ V} by
    rw [← ι.measurePreserving.lintegral_comp_emb ι.toHomeomorph.measurableEmbedding]; rfl]
  let J : Set ℝ := (fun x : E₂ ↦ ⟪x, (u : E₂)⟫) '' V
  have hJ_ne : J.Nonempty := hVconn.nonempty.image _
  have hJ_ord : J.OrdConnected :=
    (hVconn.isPreconnected.image _ (continuous_id.inner continuous_const).continuousOn).ordConnected
  obtain ⟨R, hR⟩ := hVb.subset_closedBall 0
  set a := sInf J; set b := sSup J
  have hb_eq := innerSupportFun_closure_convexHull hVb hVconn.nonempty hC_conv hC_cpt (u : E₂)
  have ha_eq : CB.innerSupportFun (-(u : E₂)) = -a := by
    rw [innerSupportFun_closure_convexHull hVb hVconn.nonempty hC_conv hC_cpt (-(u : E₂)),
      show ((fun x : E₂ ↦ ⟪x, -(u : E₂)⟫) '' V) = -J from Set.ext fun r ↦ by
        simp only [J, Set.mem_neg, mem_image, inner_neg_right]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, neg_eq_iff_eq_neg.mp h⟩,
          fun ⟨x, hx, h⟩ ↦ ⟨x, hx, neg_eq_iff_eq_neg.mpr h⟩⟩, Real.sSup_neg]
  have hw_eq : CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂)) = b - a := by
    rw [ConvexBody.width_def, ← map_neg, ← CB.innerSupportFun_eq_supportFun_toDual,
      ← CB.innerSupportFun_eq_supportFun_toDual, hb_eq, ha_eq]; ring
  have hsec_ge : ∀ s ∈ Set.Ioo a b,
      (2 : ℝ≥0∞) ≤ TauCeti.perimeter volume ⊤ {t : ℝ | s • (u : E₂) + t • e ∈ V} :=
    fun s ⟨has, hsb⟩ ↦ by
      obtain ⟨s₁, hs₁J, hs₁⟩ := exists_lt_of_csInf_lt hJ_ne has
      obtain ⟨s₂, hs₂J, hs₂⟩ := exists_lt_of_lt_csSup hJ_ne hsb
      rcases hJ_ord.out hs₁J hs₂J ⟨hs₁.le, hs₂.le⟩ with ⟨x, hxV, hxs⟩
      let Vs : Set ℝ := {t : ℝ | s • (u : E₂) + t • e ∈ V}
      have hVs_open : IsOpen Vs :=
        hVo.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hVs_ne : Vs.Nonempty :=
        ⟨⟪x, e⟫, by change s • (u : E₂) + ⟪x, e⟫ • e ∈ V; rwa [← hxs, expand_planarRot90 u x]⟩
      have hVs_bdd : Bornology.IsBounded Vs :=
        (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max R 0 + |s|, fun t ht ↦ by
          have hxt : ‖s • (u : E₂) + t • e‖ ≤ max R 0 :=
            (mem_closedBall_zero_iff.mp (hR ht)).trans (le_max_left R 0)
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
          have htri : |t| ≤ ‖s • (u : E₂) + t • e‖ + |s| :=
            calc |t| = ‖(s • (u : E₂) + t • e) - s • (u : E₂)‖ := by
                  rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
              _ ≤ ‖s • (u : E₂) + t • e‖ + |s| := (norm_sub_le _ _).trans <| by
                  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
          linarith⟩
      exact TauCeti.Real.two_le_perimeter hVs_open.measurableSet.nullMeasurableSet
        (hVs_open.measure_pos volume hVs_ne).ne' hVs_bdd.measure_lt_top.ne
  calc ENNReal.ofReal (2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂)))
      = ∫⁻ _ in Set.Ioo a b, (2 : ℝ≥0∞) := by
        rw [hw_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
          setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ s in Set.Ioo a b, TauCeti.perimeter volume ⊤ {t : ℝ | s • (u : E₂) + t • e ∈ V} :=
        setLIntegral_mono' measurableSet_Ioo hsec_ge
    _ ≤ ∫⁻ s : ℝ, TauCeti.perimeter volume ⊤ {t : ℝ | s • (u : E₂) + t • e ∈ V} :=
        setLIntegral_le_lintegral _ _

private lemma lintegral_section_perimeter_le_liminf_fderiv {V : Set E₂}
    (hVm : NullMeasurableSet V volume) (hVfin : volume V ≠ ∞) {w : ℕ → E₂ → ℝ}
    (hw : ∀ k, ContDiff ℝ 1 (w k))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x : E₂, ‖w k x - V.indicator 1 x‖ₑ) atTop (𝓝 0))
    (e : E₂) (he : ‖e‖ = 1) :
    (∫⁻ y : (ℝ ∙ e)ᗮ, TauCeti.perimeter volume ⊤ {t : ℝ | (y : E₂) + t • e ∈ V}) ≤
      liminf (fun k ↦ ∫⁻ x : E₂, ‖fderiv ℝ (w k) x e‖ₑ) atTop := by
  set lhs := ∫⁻ y : (ℝ ∙ e)ᗮ, TauCeti.perimeter volume ⊤ {t : ℝ | (y : E₂) + t • e ∈ V}
  set a : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x : E₂, ‖fderiv ℝ (w k) x e‖ₑ
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
  obtain ⟨τ, hτ, hτ_le⟩ := Filter.extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt ⟨⊤, fun _ _ ↦ le_top⟩ hb_gt)
  let χ : E₂ → ℝ := V.indicator 1
  have hχ : Integrable χ volume := (integrable_indicator_iff₀ hVm).mpr (integrableOn_const hVfin)
  obtain ⟨φ, _, hFlim⟩ := TauCeti.exists_strictMono_ae_tendsto_lintegral_line e he
    (fun m ↦ ((hw (τ m)).continuous.aestronglyMeasurable.sub hχ.aestronglyMeasurable).eNorm)
    (hL1.comp hτ.tendsto_atTop)
  have hline : ∀ᵐ y : (ℝ ∙ e)ᗮ, Integrable (fun t : ℝ ↦ χ ((y : E₂) + t • e)) := by
    simpa only [Function.comp_def, TauCeti.orthogonalLineEquiv_apply] using
      ((TauCeti.measurePreserving_orthogonalLineEquiv e he).integrable_comp_of_integrable
        hχ).prod_right_ae
  let W (j : ℕ) (y : (ℝ ∙ e)ᗮ) : ℝ≥0∞ :=
    TauCeti.totalVariationOn volume ⊤ (fun t : ℝ ↦ w (τ (φ j)) ((y : E₂) + t • e))
  have hW_meas (j : ℕ) : AEMeasurable (W j) volume := by
    have hlin_eq : W j = fun y : (ℝ ∙ e)ᗮ ↦
        ∫⁻ t : ℝ, ‖fderiv ℝ (w (τ (φ j))) ((y : E₂) + t • e) e‖ₑ := funext fun y ↦ by
      have hc : ContDiff ℝ 1 (fun t : ℝ ↦ w (τ (φ j)) ((y : E₂) + t • e)) :=
        (hw _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      dsimp only [W]
      rw [hc.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv,
        Opens.coe_top, Measure.restrict_univ]
      refine lintegral_congr fun t ↦ ?_
      have hl : HasDerivAt (fun s : ℝ ↦ (y : E₂) + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add (y : E₂)
      have hd := (((hw (τ (φ j))).differentiable one_ne_zero
        ((y : E₂) + t • e)).hasFDerivAt.comp_hasDerivAt t hl).deriv
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm,
        coe_nnNorm, ← norm_deriv_eq_norm_fderiv]
      exact congrArg norm hd
    rw [hlin_eq]
    exact TauCeti.aemeasurable_lintegral_line e he
      (((hw _).continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm.aemeasurable
  have hae_le : ∀ᵐ y : (ℝ ∙ e)ᗮ,
      TauCeti.perimeter volume ⊤ {t : ℝ | (y : E₂) + t • e ∈ V} ≤
        liminf (fun j ↦ W j y) atTop := by
    filter_upwards [hFlim, hline] with y hy hyi
    rw [TauCeti.perimeter_def, ← show (fun t : ℝ ↦ χ ((y : E₂) + t • e)) =
      {t : ℝ | (y : E₂) + t • e ∈ V}.indicator 1 from
        funext fun _ ↦ (indicator_comp_right (fun t : ℝ ↦ (y : E₂) + t • e)).symm]
    exact TauCeti.totalVariationOn_le_liminf
      (.of_forall fun _ ↦ ((hw _).continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).locallyIntegrable.locallyIntegrableOn _)
      (hyi.locallyIntegrable.locallyIntegrableOn _) fun _ _ _ ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ ↦ zero_le)
          fun _ ↦ setLIntegral_le_lintegral _ _
  refine not_le_of_gt hb_lt <|
    calc lhs ≤ ∫⁻ y : (ℝ ∙ e)ᗮ, liminf (fun j ↦ W j y) atTop := lintegral_mono_ae hae_le
      _ ≤ liminf (fun j ↦ ∫⁻ y : (ℝ ∙ e)ᗮ, W j y) atTop := lintegral_liminf_le' hW_meas
      _ = liminf (fun j ↦ a (τ (φ j))) atTop := by
          congr 1; ext j; exact ContDiff.lintegral_totalVariationOn_line_eq (hw (τ (φ j))) e he
      _ ≤ liminf (fun _ : ℕ ↦ b) atTop := liminf_le_liminf (.of_forall fun j ↦ (hτ_le (φ j)).le)
      _ = b := liminf_const b

private lemma lintegral_sphere_enorm_fderiv_planarRot90 {w : E₂ → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫⁻ u : S₁, (∫⁻ x : E₂, ‖fderiv ℝ w x (ConvexBody.planarRot90 (u : E₂))‖ₑ)
      ∂(volume : Measure E₂).toSphere) = 4 * TauCeti.totalVariationOn volume ⊤ w := by
  set σ := (volume : Measure E₂).toSphere
  rw [lintegral_lintegral_swap ((((hw.continuous_fderiv one_ne_zero).comp
    continuous_snd).clm_apply (ConvexBody.planarRot90.continuous.comp
      (continuous_subtypeVal.comp continuous_fst))).eNorm.measurable.aemeasurable)]
  have hinner : ∀ x : E₂,
      (∫⁻ u : S₁, ‖fderiv ℝ w x (ConvexBody.planarRot90 (u : E₂))‖ₑ ∂σ) =
        4 * ‖fderiv ℝ w x‖ₑ := fun x ↦ by
    let gx : E₂ := (InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ w x)
    have hgx_norm : ‖gx‖ = ‖fderiv ℝ w x‖ := LinearIsometryEquiv.norm_map _ _
    have hpt : ∀ u : S₁, ‖fderiv ℝ w x (ConvexBody.planarRot90 (u : E₂))‖ₑ =
        ENNReal.ofReal |⟪ConvexBody.planarRot90 (u : E₂), gx⟫| := fun u ↦ by
      rw [((InnerProductSpace.toDual ℝ E₂).apply_symm_apply (fderiv ℝ w x)).symm,
        InnerProductSpace.toDual_apply_apply, real_inner_comm, Real.eNorm_eq_ofReal_abs]
    simp_rw [hpt]
    let g : S₁ → S₁ := Subtype.map ConvexBody.planarRot90 fun _ hx ↦ by simpa using hx
    have hg_mp : MeasurePreserving g σ σ :=
      ⟨ConvexBody.planarRot90.continuous.measurable.subtype_map _,
        by rw [ConvexBody.planarRot90.map_toSphere volume,
          ConvexBody.planarRot90.measurePreserving.map_eq]⟩
    have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
    rw [show (∫⁻ u : S₁, ENNReal.ofReal |⟪ConvexBody.planarRot90 (u : E₂), gx⟫| ∂σ) =
        ∫⁻ u : S₁, ENNReal.ofReal |⟪(u : E₂), gx⟫| ∂σ from
      hg_mp.lintegral_comp (ENNReal.measurable_ofReal.comp
        (continuous_subtypeVal.inner continuous_const).abs.measurable),
      ← ofReal_integral_eq_lintegral_ofReal ((continuous_subtypeVal.inner continuous_const).abs
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun _ ↦ abs_nonneg _),
      ConvexBody.integral_abs_inner_toSphere gx, show (2 : ℕ) - 1 = 1 by rfl,
      ConvexBody.unitBallVol_one, hgx_norm,
      show (2 : ℝ) * 2 * ‖fderiv ℝ w x‖ = 4 * ‖fderiv ℝ w x‖ by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ofReal_norm]
  simp_rw [hinner]
  rw [lintegral_const_mul'' 4 (hw.continuous_fderiv one_ne_zero).eNorm.aemeasurable,
    hw.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv,
    Opens.coe_top, Measure.restrict_univ]

/-- **Planar Crofton--Cauchy Convex-Hull Perimeter Inequality**: for a nonempty bounded connected
open set $V \subseteq \mathbb{R}^2$ of finite De Giorgi perimeter, $C = \overline{\mathrm{conv}}(V)$
is a planar convex body satisfying $\mathcal{H}^1(\partial C) = P(C) \le P(V)$. -/
theorem crofton_convexHull_perimeter_le {V : Set E₂} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVconn : IsConnected V)
    (hVP : TauCeti.perimeter volume ⊤ V ≠ ∞) :
    let C : Set E₂ := closure (convexHull ℝ V)
    IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      μHE[1] (frontier C) = TauCeti.perimeter volume ⊤ C ∧
      TauCeti.perimeter volume ⊤ C ≤ TauCeti.perimeter volume ⊤ V ∧
      (μHE[1] (frontier C)).toReal = (TauCeti.perimeter volume ⊤ C).toReal ∧
      (TauCeti.perimeter volume ⊤ C).toReal ≤ (TauCeti.perimeter volume ⊤ V).toReal := by
  intro C
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ V).closure
  have hC_cpt : IsCompact C := by
    obtain ⟨R, hR⟩ := hVb.subset_closedBall 0
    exact ((isBounded_closedBall (x := (0 : E₂)) (r := R)).subset
      (convexHull_min hR (convex_closedBall 0 R))).isCompact_closure
  have hCi : (interior C).Nonempty :=
    hVconn.nonempty.mono (interior_maximal ((subset_convexHull ℝ V).trans subset_closure) hVo)
  have hC_fr : μHE[1] (frontier C) = TauCeti.perimeter volume ⊤ C :=
    (perimeter_eq_frontier_planar hC_conv hCi).symm
  let CB : ConvexBody E₂ := ⟨C, hC_conv, hC_cpt, hCi.mono interior_subset⟩
  have hVm : NullMeasurableSet V volume := hVo.measurableSet.nullMeasurableSet
  have hVfin : volume V ≠ ∞ := hVb.measure_lt_top.ne
  have hχ : Integrable (V.indicator (1 : E₂ → ℝ)) volume :=
    (integrable_indicator_iff₀ hVm).mpr (integrableOn_const hVfin)
  obtain ⟨w, hw, hL1, hTV⟩ :=
    hχ.exists_contDiff_hasCompactSupport_strict_approximation (μ := volume)
  have hw1 (k : ℕ) : ContDiff ℝ 1 (w k) := (hw k).1.of_le (WithTop.coe_le_coe.mpr le_top)
  set σ := (volume : Measure E₂).toSphere
  let F (k : ℕ) (u : S₁) : ℝ≥0∞ :=
    ∫⁻ x : E₂, ‖fderiv ℝ (w k) x (ConvexBody.planarRot90 (u : E₂))‖ₑ
  have hF_meas (k : ℕ) : AEMeasurable (F k) σ :=
    ((((hw1 k).continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
      (ConvexBody.planarRot90.continuous.comp (continuous_subtypeVal.comp continuous_fst))
        ).eNorm.measurable.lintegral_prod_right'.aemeasurable
  have hpt : ∀ u : S₁,
      ENNReal.ofReal (2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) ≤
        liminf (fun k ↦ F k u) atTop := fun u ↦
    (two_mul_width_le_lintegral_section_perimeter hVo hVb hVconn hC_conv hC_cpt u).trans
      (lintegral_section_perimeter_le_liminf_fderiv hVm hVfin hw1 hL1
        (ConvexBody.planarRot90 (u : E₂))
        (by rw [ConvexBody.norm_planarRot90]; exact norm_eq_of_mem_sphere u))
  have hlhs_eq : (∫⁻ u : S₁,
      ENNReal.ofReal (2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) ∂σ) =
        4 * TauCeti.perimeter volume ⊤ C := by
    have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (CB : Set E₂)), CB.sSup_norm_image_nonneg⟩
        CB.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact CB.abs_supportFun_sub_le f g
    have hfn : (fun u : S₁ ↦ CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) =
        fun u : S₁ ↦ CB.supportFun (InnerProductSpace.toDual ℝ E₂ (u : E₂)) +
          CB.supportFun (-InnerProductSpace.toDual ℝ E₂ (u : E₂)) :=
      funext fun _ ↦ ConvexBody.width_def _ _
    have hcont_w : Continuous (fun u : S₁ ↦
        2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) :=
      continuous_const.mul (hfn ▸
        (hlip.continuous.comp ((InnerProductSpace.toDual ℝ E₂).continuous.comp
          continuous_subtypeVal)).add
        (hlip.continuous.comp (((InnerProductSpace.toDual ℝ E₂).continuous.comp
          continuous_subtypeVal).neg)))
    have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_w.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun u ↦ mul_nonneg zero_le_two (CB.width_nonneg _)), integral_const_mul]
    have hperC := CB.planarCauchyPerimeter_eq_perimeter_toReal_of_nonempty_interior hCi
    rw [CB.planarCauchyPerimeter_eq_half_integral_width] at hperC
    change (1 / 2 : ℝ) * ∫ u : S₁, CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂)) ∂σ =
      (TauCeti.perimeter volume ⊤ C).toReal at hperC
    rw [show 2 * ∫ u : S₁, CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂)) ∂σ =
        4 * (TauCeti.perimeter volume ⊤ C).toReal by linarith,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (Convex.perimeter_lt_top hC_conv hC_cpt.isBounded).ne]
  have hrhs_lim : Tendsto (fun k ↦ ∫⁻ u : S₁, F k u ∂σ) atTop
      (𝓝 (4 * TauCeti.perimeter volume ⊤ V)) := by
    rw [show (fun k ↦ ∫⁻ u : S₁, F k u ∂σ) =
        fun k ↦ 4 * TauCeti.totalVariationOn volume ⊤ (w k) from
      funext fun k ↦ lintegral_sphere_enorm_fderiv_planarRot90 (hw1 k), TauCeti.perimeter_def]
    exact ENNReal.Tendsto.const_mul hTV (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ∞))
  have h4le : 4 * TauCeti.perimeter volume ⊤ C ≤ 4 * TauCeti.perimeter volume ⊤ V :=
    calc 4 * TauCeti.perimeter volume ⊤ C
        = ∫⁻ u : S₁,
            ENNReal.ofReal (2 * CB.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) ∂σ :=
          hlhs_eq.symm
      _ ≤ ∫⁻ u : S₁, liminf (fun k ↦ F k u) atTop ∂σ := lintegral_mono hpt
      _ ≤ liminf (fun k ↦ ∫⁻ u : S₁, F k u ∂σ) atTop := lintegral_liminf_le' hF_meas
      _ = 4 * TauCeti.perimeter volume ⊤ V := hrhs_lim.liminf_eq
  have hPle : TauCeti.perimeter volume ⊤ C ≤ TauCeti.perimeter volume ⊤ V :=
    (ENNReal.mul_le_mul_iff_right (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mp h4le
  exact ⟨hC_cpt, hC_conv, hCi, hC_fr, hPle, congrArg ENNReal.toReal hC_fr,
    ENNReal.toReal_mono hVP hPle⟩

end CroftonConvexHull

/-! ### 5. Kawohl--Lachand-Robert Planar Convex Cheeger Theorem -/

section KawohlLachandRobert

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma volume_real_le_planarCheegerRadius_mul_perimeter_of_convex_subset {Ω C : Set E₂}
    (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (hCc : IsCompact C) (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) :
    volume.real C ≤ planarCheegerRadius Ω * (TauCeti.perimeter volume ⊤ C).toReal := by
  set t' := planarCheegerRadius Ω
  have ht'_pos : 0 < t' := planarCheegerRadius_pos hΩc hΩ hΩi
  by_cases hCi : (interior C).Nonempty
  · set rC := SpaceForm.inradius C
    have hrC_pos : 0 < rC := inradius_pos_of_isCompact_convex_nonempty_interior hCc hCi
    have hC_fr : (μHE[1] (frontier C)).toReal = (TauCeti.perimeter volume ⊤ C).toReal :=
      congrArg ENNReal.toReal (perimeter_eq_frontier_planar hC hCi).symm
    set P := (TauCeti.perimeter volume ⊤ C).toReal; set τ := min t' rC
    have hτ0 : 0 ≤ τ := le_min ht'_pos.le hrC_pos.le; have hτr : τ ≤ rC := min_le_right t' rC
    have hcoarea0 := volume_real_eq_integral_frontier_innerParallel (by decide : 1 ≤ 2) hCc hC
    have hcoareaτ := volume_real_innerParallel_eq_integral_frontier (by decide : 1 ≤ 2) hCc hC
      ⟨hτ0, hτr⟩
    rw [show (2 : ℕ) - 1 = 1 by rfl] at hcoarea0 hcoareaτ
    have hint_0τ := AntitoneOn.intervalIntegrable (μ := volume) (uIcc_of_le hτ0 ▸
      (antitoneOn_frontier_innerParallel_planar hCc hC hCi).mono (Set.Icc_subset_Icc_right hτr))
    have hint_τr := AntitoneOn.intervalIntegrable (μ := volume) (uIcc_of_le hτr ▸
      (antitoneOn_frontier_innerParallel_planar hCc hC hCi).mono (Set.Icc_subset_Icc_left hτ0))
    have hlin_ci : IntervalIntegrable (fun s : ℝ ↦ P - 2 * Real.pi * s) volume 0 τ :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
    have hdiff_le : volume.real C - volume.real (innerParallel τ C) ≤ τ * P - Real.pi * τ ^ 2 := by
      have hsplit : volume.real C - volume.real (innerParallel τ C) =
          ∫ s in (0 : ℝ)..τ, (μHE[1] (frontier (innerParallel s C))).toReal := by
        rw [hcoarea0, hcoareaτ, ← intervalIntegral.integral_add_adjacent_intervals hint_0τ hint_τr]
        ring
      have hlin_int : ∫ s in (0 : ℝ)..τ, (P - 2 * Real.pi * s) = τ * P - Real.pi * τ ^ 2 :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s * P - Real.pi * s ^ 2)
          (f' := fun s : ℝ ↦ P - 2 * Real.pi * s)
          (fun s _ ↦ (((hasDerivAt_id s).mul_const P).sub
            ((hasDerivAt_pow 2 s).const_mul Real.pi)).congr_deriv (by push_cast; ring))
          hlin_ci).trans (by ring)
      rw [hsplit, ← hlin_int]
      refine intervalIntegral.integral_mono_on hτ0 hint_0τ hlin_ci fun s hs ↦ ?_
      have hfr := frontier_innerParallel_add_two_pi_le_planar hCc hC hCi ⟨hs.1, hs.2.trans hτr⟩
      rw [hC_fr] at hfr; linarith
    rcases le_or_gt rC t' with hrle | htl
    · have hτ_eq : τ = rC := min_eq_right hrle
      rw [hτ_eq, volume_real_innerParallel_eq_zero_of_inradius_le (by decide : 1 ≤ 2) hCc hC le_rfl]
        at hdiff_le
      linarith [show 0 ≤ Real.pi * rC ^ 2 by positivity,
        mul_le_mul_of_nonneg_right hrle (ENNReal.toReal_nonneg : 0 ≤ P)]
    · have hτ_eq : τ = t' := min_eq_left htl.le
      have hvol_le : volume.real (innerParallel t' C) ≤ Real.pi * t' ^ 2 := by
        rw [← volume_real_innerParallel_planarCheegerRadius hΩc hΩ hΩi]
        exact ENNReal.toReal_mono (isCompact_innerParallel hΩc ht'_pos.le).measure_lt_top.ne
          (measure_mono (innerParallel_mono_set hCΩ))
      rw [hτ_eq] at hdiff_le; linarith
  · rw [Measure.real, (hC.addHaar_eq_zero_iff_interior_eq_empty (μ := volume)).mpr
      (Set.not_nonempty_iff_eq_empty.mp hCi), ENNReal.toReal_zero]
    exact mul_nonneg ht'_pos.le ENNReal.toReal_nonneg

/-- **Kawohl--Lachand-Robert Planar Convex Cheeger Theorem**: for every planar convex body
$\Omega \subseteq \mathbb{R}^2$, $h(\Omega) = 1 / t_\star(\Omega)$, and the body
$X_\star = \Omega_{t_\star} + t_\star\,\overline{B}(0, 1) \subseteq \Omega$ attains the Cheeger
infimum. -/
theorem kawohl_lachand_robert_planar {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) :
    let t := planarCheegerRadius Ω
    let X := innerParallel t Ω + t • Metric.closedBall (0 : E₂) 1
    cheegerConstant Ω = 1 / t ∧
      X ⊆ Ω ∧ IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧ 0 < volume.real X ∧
      (μHE[1] (frontier X)).toReal / volume.real X = 1 / t ∧
      (TauCeti.perimeter volume ⊤ X).toReal / volume.real X = 1 / t := by
  intro t X
  have ht_pos : 0 < t := planarCheegerRadius_pos hΩc hΩ hΩi
  have ht_lt : t < SpaceForm.inradius Ω := planarCheegerRadius_lt_inradius hΩc hΩ hΩi
  have hΩne : Ω.Nonempty := hΩi.mono interior_subset
  let Bt : ConvexBody E₂ := innerParallelBody hΩc hΩ hΩne ⟨ht_pos.le, ht_lt.le⟩
  have hBt : (Bt : Set E₂) = innerParallel t Ω := coe_innerParallelBody hΩc hΩ hΩne _
  let B₁ : ConvexBody E₂ := ConvexBody.closedBall (0 : E₂) 1 zero_le_one
  have hX_coe : ((Bt + t • B₁ : ConvexBody E₂) : Set E₂) = X := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_closedBall, hBt]
  have hX_sub : X ⊆ Ω := innerParallel_add_smul_closedBall_subset ht_pos.le Ω
  have hX_cpt : IsCompact X := hX_coe ▸ (Bt + t • B₁).isCompact
  have hX_conv : Convex ℝ X := hX_coe ▸ (Bt + t • B₁).convex
  have hX_int : (interior X).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := interior_innerParallel_nonempty_of_lt_inradius hΩc ht_pos.le ht_lt
    exact ⟨x₀, mem_interior.mpr ⟨interior (innerParallel t Ω), fun x hx ↦
      ⟨x, interior_subset hx, 0, ⟨0, by simp, smul_zero t⟩, add_zero x⟩, isOpen_interior, hx₀⟩⟩
  have hX0 : 0 < volume X :=
    (isOpen_interior.measure_pos volume hX_int).trans_le (measure_mono interior_subset)
  have hXfin : volume X ≠ ∞ := hX_cpt.measure_lt_top.ne
  have hX_vol_pos : 0 < volume.real X := ENNReal.toReal_pos hX0.ne' hXfin
  have hX_vol_eq : volume.real X = t * (Bt.planarCauchyPerimeter + 2 * Real.pi * t) := by
    have hst := Bt.volume_real_add_smul_closedBall_planar ht_pos.le
    rw [hBt] at hst; change volume.real X = _ at hst
    rw [hst, volume_real_innerParallel_planarCheegerRadius hΩc hΩ hΩi]; ring
  have hX_fr_eq : (μHE[1] (frontier X)).toReal = Bt.planarCauchyPerimeter + 2 * Real.pi * t := by
    have hfr := Bt.frontier_add_smul_closedBall_planar ht_pos; rwa [hBt] at hfr
  have hX_rat_fr : (μHE[1] (frontier X)).toReal / volume.real X = 1 / t := by
    rw [hX_vol_eq, hX_fr_eq]
    field_simp [ht_pos.ne', right_ne_zero_of_mul (hX_vol_eq ▸ hX_vol_pos).ne']
  have hX_rat_per : (TauCeti.perimeter volume ⊤ X).toReal / volume.real X = 1 / t := by
    rw [perimeter_eq_frontier_planar hX_conv hX_int, hX_rat_fr]
  have hub : cheegerConstant Ω ≤ 1 / t :=
    (cheegerConstant_le_of_competitor hX_sub hX_cpt.isClosed.measurableSet.nullMeasurableSet
      hX0 hXfin (Convex.perimeter_lt_top hX_conv hX_cpt.isBounded).ne).trans_eq hX_rat_per
  have hlb : 1 / t ≤ cheegerConstant Ω := by
    refine le_csInf (cheegerCompetitors_nonempty_of_nonempty_interior hΩi) ?_
    rintro _ ⟨Y, hYΩ, hYm, hY0, hYfin, hYP, rfl⟩
    have hY_vol_pos : 0 < volume.real Y := ENNReal.toReal_pos hY0.ne' hYfin
    obtain ⟨u, τ, hspec, hvol_lim, hper_lim⟩ := hYm.exists_smooth_perimeter_approximation hYfin
    have hseq : ∀ n : ℕ,
        volume.real Y - (volume ({x : E₂ | τ n < u n x} ∆ Y)).toReal ≤
          t * (TauCeti.perimeter volume ⊤ {x : E₂ | τ n < u n x}).toReal := fun n ↦ by
      obtain ⟨hun, _, _, hreg_surj, hUc, hfront, hUP_lt⟩ := hspec n
      have hreg : ∀ x, u n x = τ n → fderiv ℝ (u n) x ≠ 0 := fun x hx h0 ↦ by
        obtain ⟨v, hv⟩ := hreg_surj x hx (1 : ℝ); rw [h0] at hv; exact one_ne_zero hv.symm
      obtain ⟨m, V, _, _, hU_eq, hV_props, _, _, _, hU_per⟩ :=
        smooth_superlevel_finite_components (hun.of_le (WithTop.coe_le_coe.mpr le_top))
          hreg hUc hfront
      have hVj_Pfin : ∀ j : Fin m, TauCeti.perimeter volume ⊤ (V j) ≠ ∞ := fun j ↦
        ((hU_per ▸ Finset.single_le_sum (f := fun i ↦ TauCeti.perimeter volume ⊤ (V i))
          (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans_lt hUP_lt).ne
      let K : Fin m → Set E₂ := fun j ↦ closure (convexHull ℝ (V j)) ∩ Ω
      have hK_bound : ∀ j : Fin m,
          volume.real (K j) ≤ t * (TauCeti.perimeter volume ⊤ (V j)).toReal ∧
            volume (K j) ≠ ∞ := fun j ↦ by
        obtain ⟨hCj_cpt, hCj_conv, _, _, hCj_per_le, _, _⟩ := crofton_convexHull_perimeter_le
          (hV_props j).2.2.1 (hV_props j).2.1 (hV_props j).2.2.2.1 (hVj_Pfin j)
        have hKj_cpt : IsCompact (K j) := hCj_cpt.inter_right hΩc.isClosed
        have hKj_per := (hΩ.perimeter_inter_le hCj_cpt.isClosed.measurableSet.nullMeasurableSet
          hCj_cpt.measure_lt_top.ne).trans hCj_per_le
        exact ⟨(volume_real_le_planarCheegerRadius_mul_perimeter_of_convex_subset
          hΩc hΩ hΩi hKj_cpt (hCj_conv.inter hΩ) inter_subset_right).trans
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hVj_Pfin j) hKj_per) ht_pos.le),
          hKj_cpt.measure_lt_top.ne⟩
      have hYU_sub : Y ∩ {x : E₂ | τ n < u n x} ⊆ ⋃ j : Fin m, K j := fun z ⟨hzY, hzU⟩ ↦ by
        rw [hU_eq, mem_iUnion] at hzU; rcases hzU with ⟨j, hzj⟩
        exact mem_iUnion.mpr ⟨j, ((subset_convexHull ℝ (V j)).trans subset_closure) hzj, hYΩ hzY⟩
      have hYU_fin : volume (Y ∩ {x : E₂ | τ n < u n x}) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hYfin.lt_top).ne
      have hYU_vol_le : volume.real (Y ∩ {x : E₂ | τ n < u n x}) ≤
          t * (TauCeti.perimeter volume ⊤ {x : E₂ | τ n < u n x}).toReal :=
        calc volume.real (Y ∩ {x : E₂ | τ n < u n x})
            ≤ ∑ j : Fin m, volume.real (K j) :=
              (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ (hK_bound j).2.lt_top).ne
                ((measure_mono hYU_sub).trans (measure_iUnion_fintype_le volume K))).trans_eq
                (ENNReal.toReal_sum fun j _ ↦ (hK_bound j).2)
          _ ≤ ∑ j : Fin m, t * (TauCeti.perimeter volume ⊤ (V j)).toReal :=
              Finset.sum_le_sum fun j _ ↦ (hK_bound j).1
          _ = t * (TauCeti.perimeter volume ⊤ {x : E₂ | τ n < u n x}).toReal := by
              rw [← Finset.mul_sum, hU_per, ENNReal.toReal_sum fun j _ ↦ hVj_Pfin j]
      have hsub_symm : Y ⊆ (Y ∩ {x : E₂ | τ n < u n x}) ∪ ({x : E₂ | τ n < u n x} ∆ Y) :=
        fun z hz ↦ if hzU : z ∈ {x : E₂ | τ n < u n x} then Or.inl ⟨hz, hzU⟩
          else Or.inr (Or.inr ⟨hz, hzU⟩)
      have hsymm_fin : volume ({x : E₂ | τ n < u n x} ∆ Y) ≠ ∞ :=
        (((measure_mono symmDiff_subset_union).trans (measure_union_le _ _)).trans_lt
          (ENNReal.add_lt_top.mpr
            ⟨(hUc.isBounded.subset subset_closure).measure_lt_top, hYfin.lt_top⟩)).ne
      have hY_le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hYU_fin, hsymm_fin⟩)
        ((measure_mono hsub_symm).trans (measure_union_le _ _))
      rw [ENNReal.toReal_add hYU_fin hsymm_fin] at hY_le
      change volume.real Y ≤ volume.real (Y ∩ {x : E₂ | τ n < u n x}) +
        (volume ({x : E₂ | τ n < u n x} ∆ Y)).toReal at hY_le
      linarith
    have hlhs_lim : Tendsto
        (fun n ↦ volume.real Y - (volume ({x : E₂ | τ n < u n x} ∆ Y)).toReal)
        atTop (𝓝 (volume.real Y)) := by
      simpa using tendsto_const_nhds.sub
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol_lim)
    have hY_bound : volume.real Y ≤ t * (TauCeti.perimeter volume ⊤ Y).toReal :=
      le_of_tendsto_of_tendsto hlhs_lim
        (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hYP).comp hper_lim))
        (.of_forall hseq)
    rw [div_le_div_iff₀ ht_pos hY_vol_pos, one_mul]; linarith
  exact ⟨le_antisymm hub hlb, hX_sub, hX_cpt, hX_conv, hX_int, hX_vol_pos, hX_rat_fr, hX_rat_per⟩

end KawohlLachandRobert

/-! ### 6. Classical Planar Cheeger Inequality, Disk Rigidity, and Sharpness Witnesses -/

section ClassicalPlanarCheeger

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma volume_real_unitBall_finTwo : volume.real (Metric.ball (0 : E₂) 1) = Real.pi := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp

private lemma volume_real_closedBall_finTwo_eq (c : E₂) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball volume c hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 2),
    ← Measure.real, volume_real_unitBall_finTwo, mul_comm]

private lemma frontier_closedBall_finTwo (c : E₂) {R : ℝ} (hR : 0 < R) :
    (μHE[1] (frontier (Metric.closedBall c R))).toReal = 2 * Real.pi * R := by
  let B : ConvexBody E₂ := ConvexBody.closedBall c _ hR.le
  have hBi : (interior (B : Set E₂)).Nonempty := ConvexBody.coe_closedBall c _ hR.le ▸
    ⟨c, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds c hR)⟩
  rw [← ConvexBody.coe_closedBall c _ hR.le,
    ← B.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hBi,
    ConvexBody.planarCauchyPerimeter_closedBall c hR.le]

private lemma innerParallel_closedBall_finTwo (c : E₂) {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    innerParallel t (Metric.closedBall c R) = Metric.closedBall c (R - t) := by
  ext x; rw [mem_innerParallel, mem_closedBall]
  refine ⟨fun hsub ↦ ?_, fun hx z hz ↦ mem_closedBall.mpr
    ((dist_triangle z x c).trans (by linarith [mem_closedBall.mp hz]))⟩
  by_cases hxc : x = c
  · simp [hxc, sub_nonneg.mpr htR]
  · have hpos : 0 < dist x c := dist_pos.mpr hxc
    let v : E₂ := (t / dist x c) • (x - c)
    have hmem : x + v ∈ Metric.closedBall x t := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ht hpos.le), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
    have hle := mem_closedBall.mp (hsub hmem)
    have hcol : dist (x + v) c = dist x c + t := by
      dsimp only [v]
      rw [dist_eq_norm, dist_eq_norm, show x + (t / ‖x - c‖) • (x - c) - c =
        (1 + t / ‖x - c‖) • (x - c) by rw [add_smul, one_smul, add_sub_right_comm],
        norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ (dist_eq_norm x c ▸ hpos.ne')]
    linarith

/-- For every closed disk $\overline{B}(c, R) \subset \mathbb{R}^2$ ($R > 0$),
`planarCheegerRadius (Metric.closedBall c R) = R / 2`. -/
@[simp, grind =] theorem planarCheegerRadius_closedBall (c : E₂) {R : ℝ} (hR : 0 < R) :
    planarCheegerRadius (Metric.closedBall c R) = R / 2 := by
  rw [planarCheegerRadius_eq_iff (isCompact_closedBall c R) (convex_closedBall c R)
    ⟨c, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds c hR)⟩]
  refine ⟨by positivity, ?_⟩
  rw [innerParallel_closedBall_finTwo c (by positivity) (by linarith),
    volume_real_closedBall_finTwo_eq c (by linarith)]; ring

/-- For every closed disk $\overline{B}(c, R) \subset \mathbb{R}^2$ ($R > 0$),
$t_\star(\overline{B}(c, R)) = R / 2$ and $h(\overline{B}(c, R)) = 2 / R$. -/
theorem classical_planar_cheeger_closedBall (c : E₂) {R : ℝ} (hR : 0 < R) :
    planarCheegerRadius (Metric.closedBall c R) = R / 2 ∧
      cheegerConstant (Metric.closedBall c R) = 2 / R := by
  have hrad := planarCheegerRadius_closedBall c hR
  have hklr : cheegerConstant (Metric.closedBall c R) =
      1 / planarCheegerRadius (Metric.closedBall c R) :=
    (kawohl_lachand_robert_planar (isCompact_closedBall c R) (convex_closedBall c R)
      ⟨c, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds c hR)⟩).1
  exact ⟨hrad, by rw [hklr, hrad]; ring⟩

private lemma two_mul_sqrt_pi_mul_volume_le_perimeter_toReal {X : Set E₂}
    (hXm : NullMeasurableSet X volume) (hX0 : 0 < volume X) (hXfin : volume X ≠ ∞)
    (hXP : TauCeti.perimeter volume ⊤ X ≠ ∞) :
    2 * Real.sqrt (Real.pi * volume.real X) ≤ (TauCeti.perimeter volume ⊤ X).toReal := by
  have hiso := hXm.mul_volume_real_rpow_mul_le_perimeter_toReal hXfin hX0.ne' hXP
  rwa [finrank_euclideanSpace_fin, volume_real_unitBall_finTwo, Nat.cast_ofNat,
    show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul Real.pi_pos.le] at hiso

private lemma volume_real_le_pi_mul_sq_of_perimeter_toReal_le {Ω : Set E₂}
    (hΩm : NullMeasurableSet Ω volume) (hΩ0 : 0 < volume Ω) (hΩfin : volume Ω ≠ ∞)
    (hΩP : TauCeti.perimeter volume ⊤ Ω ≠ ∞) {R : ℝ}
    (hP : (TauCeti.perimeter volume ⊤ Ω).toReal ≤ 2 * Real.pi * R) :
    volume.real Ω ≤ Real.pi * R ^ 2 := by
  have hiso := two_mul_sqrt_pi_mul_volume_le_perimeter_toReal hΩm hΩ0 hΩfin hΩP
  have hsq : (Real.sqrt (Real.pi * volume.real Ω)) ^ 2 ≤ (Real.pi * R) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith [Real.pi_pos]

/-- **Classical Planar Isoperimetric Lower Bound**: for $\Omega \subseteq \mathbb{R}^2$ with
nonempty interior and finite measure, $2\sqrt{\pi / \mathrm{vol}_2(\Omega)} \le h(\Omega)$. -/
theorem classical_planar_cheeger_lower_bound {Ω : Set E₂} (hΩi : (interior Ω).Nonempty)
    (hΩfin : volume Ω ≠ ∞) :
    2 * Real.sqrt (Real.pi / volume.real Ω) ≤ cheegerConstant Ω := by
  refine le_csInf (cheegerCompetitors_nonempty_of_nonempty_interior hΩi) ?_
  rintro _ ⟨X, hXΩ, hXm, hX0, hXfin, hXP, rfl⟩
  have hX_pos : 0 < volume.real X := ENNReal.toReal_pos hX0.ne' hXfin
  have hX_le_Ω : volume.real X ≤ volume.real Ω := ENNReal.toReal_mono hΩfin (measure_mono hXΩ)
  calc 2 * Real.sqrt (Real.pi / volume.real Ω)
      ≤ 2 * Real.sqrt (Real.pi / volume.real X) := by gcongr
    _ = 2 * Real.sqrt (Real.pi * volume.real X) / volume.real X := by
        rw [mul_div_assoc]; congr 1
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
          div_eq_div_iff (Real.sqrt_pos.mpr hX_pos).ne' hX_pos.ne', mul_assoc,
          Real.mul_self_sqrt hX_pos.le]
    _ ≤ (TauCeti.perimeter volume ⊤ X).toReal / volume.real X :=
        div_le_div_of_nonneg_right
          (two_mul_sqrt_pi_mul_volume_le_perimeter_toReal hXm hX0 hXfin hXP) hX_pos.le

/-- Perimeter-controlled classical planar Cheeger lower bound: if $P(\Omega) \le 2\pi R$, then
$2 / R \le h(\Omega)$. -/
theorem classical_planar_cheeger_perimeter_lower_bound {Ω : Set E₂}
    (hΩm : NullMeasurableSet Ω volume) (hΩi : (interior Ω).Nonempty) (hΩfin : volume Ω ≠ ∞)
    {R : ℝ} (hR : 0 < R)
    (hP : TauCeti.perimeter volume ⊤ Ω ≤ ENNReal.ofReal (2 * Real.pi * R)) :
    2 / R ≤ cheegerConstant Ω := by
  have hΩ0 : 0 < volume Ω :=
    (isOpen_interior.measure_pos volume hΩi).trans_le (measure_mono interior_subset)
  have hΩ_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ0.ne' hΩfin
  have hvol_le := volume_real_le_pi_mul_sq_of_perimeter_toReal_le hΩm hΩ0 hΩfin
    (hP.trans_lt ENNReal.ofReal_lt_top).ne
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hP).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  calc 2 / R = 2 * Real.sqrt (1 / R ^ 2) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hR.le]; ring
    _ ≤ 2 * Real.sqrt (Real.pi / volume.real Ω) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          ((div_le_div_iff₀ (pow_pos hR 2) hΩ_pos).mpr (by linarith))) zero_le_two
    _ ≤ cheegerConstant Ω := classical_planar_cheeger_lower_bound hΩi hΩfin

/-- Among planar convex bodies of prescribed perimeter $2\pi R$, the closed disk minimizes the
Cheeger constant. -/
theorem classical_planar_cheeger_le_of_frontier_eq {Ω : Set E₂} (hΩc : IsCompact Ω)
    (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (c : E₂) {R : ℝ} (hR : 0 < R)
    (hper : (μHE[1] (frontier Ω)).toReal =
      (μHE[1] (frontier (Metric.closedBall c R))).toReal) :
    cheegerConstant (Metric.closedBall c R) ≤ cheegerConstant Ω := by
  have hΩP_le : TauCeti.perimeter volume ⊤ Ω ≤ ENNReal.ofReal (2 * Real.pi * R) := by
    rw [← ENNReal.ofReal_toReal (Convex.perimeter_lt_top hΩ hΩc.isBounded).ne,
      perimeter_eq_frontier_planar hΩ hΩi, hper, frontier_closedBall_finTwo c hR]
  rw [(classical_planar_cheeger_closedBall c hR).2]
  exact classical_planar_cheeger_perimeter_lower_bound
    hΩc.isClosed.measurableSet.nullMeasurableSet hΩi hΩc.measure_lt_top.ne hR hΩP_le

/-- **Classical Planar Cheeger Equality Rigidity**: for a planar convex body $\Omega$ and disk
$B = \overline{B}(c, R)$ ($R > 0$) with equal boundary lengths, $h(\Omega) = h(B)$ holds iff
$\Omega = \overline{B}(o, R)$ for some $o \in \mathbb{R}^2$. -/
theorem classical_planar_cheeger_eq_iff_closedBall {Ω : Set E₂} (hΩc : IsCompact Ω)
    (hΩ : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (c : E₂) {R : ℝ} (hR : 0 < R)
    (hper : (μHE[1] (frontier Ω)).toReal =
      (μHE[1] (frontier (Metric.closedBall c R))).toReal) :
    cheegerConstant Ω = cheegerConstant (Metric.closedBall c R) ↔
      ∃ o : E₂, Ω = Metric.closedBall o R := by
  have hB_fr := frontier_closedBall_finTwo c hR
  refine ⟨fun heq ↦ ?_, fun ⟨o, ho⟩ ↦ by
    rw [ho, (classical_planar_cheeger_closedBall o hR).2,
      (classical_planar_cheeger_closedBall c hR).2]⟩
  have hΩ0 : 0 < volume Ω :=
    (isOpen_interior.measure_pos volume hΩi).trans_le (measure_mono interior_subset)
  have hΩ_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ0.ne' hΩc.measure_lt_top.ne
  have hlb := classical_planar_cheeger_lower_bound hΩi hΩc.measure_lt_top.ne
  rw [heq, (classical_planar_cheeger_closedBall c hR).2] at hlb
  have hvol_le := volume_real_le_pi_mul_sq_of_perimeter_toReal_le
    hΩc.isClosed.measurableSet.nullMeasurableSet hΩ0 hΩc.measure_lt_top.ne
    (Convex.perimeter_lt_top hΩ hΩc.isBounded).ne
    (by rw [perimeter_eq_frontier_planar hΩ hΩi, hper, hB_fr])
  have hvol_ge : Real.pi * R ^ 2 ≤ volume.real Ω := by
    have hsq : (Real.sqrt (Real.pi / volume.real Ω)) ^ 2 ≤ (1 / R) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by linarith [show (2 : ℝ) / R = 2 * (1 / R) by ring]) 2
    rwa [Real.sq_sqrt (by positivity), div_pow, one_pow,
      div_le_div_iff₀ hΩ_pos (pow_pos hR 2), one_mul] at hsq
  obtain ⟨o, R', hR'_pos, hΩ_ball⟩ := (planar_isoperimetric_eq_iff_exists_closedBall hΩc hΩ hΩi).mp
    (by rw [le_antisymm hvol_le hvol_ge, hper, hB_fr]; field_simp [Real.pi_pos.ne']; ring)
  have heq_per : 2 * Real.pi * R' = 2 * Real.pi * R := by
    rw [← frontier_closedBall_finTwo o hR'_pos, ← hΩ_ball, hper, hB_fr]
  exact ⟨o, (show R' = R by nlinarith [Real.pi_pos]) ▸ hΩ_ball⟩

/-- Non-vacuity witness on the unit disk $D = \overline{B}(0, 1)$:
$t_\star(D) = 1 / 2$ and $h(D) = 2$. -/
theorem kawohl_lachand_robert_unitDisk_witness :
    let D : Set E₂ := Metric.closedBall 0 1
    planarCheegerRadius D = 1 / 2 ∧ cheegerConstant D = 2 := by
  intro D
  obtain ⟨h1, h2⟩ := classical_planar_cheeger_closedBall (0 : E₂) one_pos
  exact ⟨h1, by linarith⟩

/-- Non-disk polygon witness and strict Cheeger separation on $Q = [-1, 1]^2 \subset \mathbb{R}^2$
versus the equal-perimeter disk $B = \overline{B}(0, 4 / \pi)$. -/
theorem kawohl_lachand_robert_unitSquare_strict_witness :
    let Q : Set E₂ := {x : E₂ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    let B : Set E₂ := Metric.closedBall 0 (4 / Real.pi)
    planarCheegerRadius Q = 2 / (2 + Real.sqrt Real.pi) ∧
      cheegerConstant Q = 1 + Real.sqrt Real.pi / 2 ∧
      (μHE[1] (frontier Q)).toReal = (μHE[1] (frontier B)).toReal ∧
      cheegerConstant B = Real.pi / 2 ∧
      cheegerConstant B < cheegerConstant Q := by
  intro Q B
  obtain ⟨hQc, hQ_conv, hQi, _, hQ_per, hQ_vol, _, _⟩ := bonnesen_square_strict_witness_planar
  set tQ : ℝ := 2 / (2 + Real.sqrt Real.pi)
  have hden_pos : 0 < 2 + Real.sqrt Real.pi := by positivity
  have htQ_pos : 0 < tQ := by positivity
  have htQ_lt1 : tQ < 1 := (div_lt_one hden_pos).mpr (by linarith [Real.sqrt_pos.mpr Real.pi_pos])
  have h1tQ : 0 < 1 - tQ := sub_pos.mpr htQ_lt1
  have hipQ : innerParallel tQ Q = (1 - tQ) • Q := Subset.antisymm (fun x hx ↦ by
      rw [mem_innerParallel] at hx
      have hunit : ∀ v : E₂, ‖v‖ = 1 → x + tQ • v ∈ Q := fun v hv ↦ hx <| by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg htQ_pos.le, hv, mul_one]
      let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
      have h0p := hunit e₀ (by simp [e₀]); have h0m := hunit (-e₀) (by simp [e₀])
      have h1p := hunit e₁ (by simp [e₁]); have h1m := hunit (-e₁) (by simp [e₁])
      have hcoord (i : Fin 2) (hl : -1 ≤ x i - tQ) (hr : x i + tQ ≤ 1) :
          ((1 - tQ)⁻¹ • x) i ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨(le_inv_mul_iff₀' h1tQ).mpr (by linarith),
          (inv_mul_le_iff₀' h1tQ).mpr (by linarith)⟩
      exact ⟨(1 - tQ)⁻¹ • x,
        ⟨hcoord 0 (by simpa [e₀, sub_eq_add_neg] using h0m.1.1) (by simpa [e₀] using h0p.1.2),
         hcoord 1 (by simpa [e₁, sub_eq_add_neg] using h1m.2.1) (by simpa [e₁] using h1p.2.2)⟩,
        smul_inv_smul₀ h1tQ.ne' x⟩)
    (by
      have hhom := homothety_subset_innerParallel_of_closedBall_subset hQ_conv one_pos
        (fun z hz ↦
          ⟨abs_le.mp ((Real.norm_eq_abs (z 0) ▸ PiLp.norm_apply_le z 0).trans
              (mem_closedBall_zero_iff.mp hz)),
            abs_le.mp ((Real.norm_eq_abs (z 1) ▸ PiLp.norm_apply_le z 1).trans
              (mem_closedBall_zero_iff.mp hz))⟩)
        ⟨htQ_pos.le, htQ_lt1.le⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hhom ⟨(1 - tQ / 1) • y, ⟨y, hy, rfl⟩, 0, ⟨0, rfl, smul_zero _⟩, by simp [div_one]⟩)
  have hrad_Q : planarCheegerRadius Q = tQ := by
    rw [planarCheegerRadius_eq_iff hQc hQ_conv hQi]; refine ⟨htQ_pos, ?_⟩
    rw [hipQ, Measure.real, Measure.addHaar_smul volume (1 - tQ) Q,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos h1tQ 2), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg h1tQ.le 2), ← Measure.real, hQ_vol,
      show 1 - tQ = Real.sqrt Real.pi / (2 + Real.sqrt Real.pi) by
        dsimp only [tQ]; field_simp [hden_pos.ne']; ring]
    dsimp only [tQ]; field_simp [hden_pos.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  have hch_Q : cheegerConstant Q = 1 + Real.sqrt Real.pi / 2 := by
    have hklr : cheegerConstant Q = 1 / planarCheegerRadius Q :=
      (kawohl_lachand_robert_planar hQc hQ_conv hQi).1
    rw [hklr, hrad_Q]; dsimp only [tQ]; field_simp [hden_pos.ne']
  have hR_pos : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hB_per : (μHE[1] (frontier B)).toReal = 8 := by
    rw [frontier_closedBall_finTwo 0 hR_pos]; field_simp [Real.pi_pos.ne']; ring
  have hch_B : cheegerConstant B = Real.pi / 2 := by
    rw [(classical_planar_cheeger_closedBall 0 hR_pos).2]; field_simp [Real.pi_pos.ne']; ring
  have hlt_BQ : cheegerConstant B < cheegerConstant Q := by
    rw [hch_B, hch_Q]
    have hsqrt_gt : (3 : ℝ) / 2 < Real.sqrt Real.pi := by
      rw [lt_iff_not_ge]; intro hle
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt Real.pi_pos.le] at hsq; linarith [Real.pi_gt_three]
    linarith [Real.pi_lt_d2]
  exact ⟨hrad_Q, hch_Q, hQ_per.trans hB_per.symm, hch_B, hlt_BQ⟩

end ClassicalPlanarCheeger

end Convex
