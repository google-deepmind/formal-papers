module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiAdjoint
public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Annular Star-Shaped Cover and Tree-Flow Decomposition on Spherical Shells

This module constructs a finite cover of an open spherical shell
$A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$) by star-shaped conical sectors
$U_i$ with respect to open balls $B_i \Subset U_i$, connects the cover via a breadth-first spanning
tree on the unit sphere $S^2$, builds a smooth partition of unity $\{\eta_i\}$ subordinate to
$\{U_i\}$ on $A$, and develops the tree-flow decomposition `decomp` preserving zero mean on each
sector.

## Main declarations

* `TauCeti.PDE.AnnularStarCover`: bundled finite cover, BFS tree, smooth partition of unity, and
  normalized bumps on $A = \mathrm{sphericalShell}\,3\,R_1\,R_2$.
* `TauCeti.PDE.exists_annularStarCover`: construction of `AnnularStarCover R₁ R₂` for every
  $0 < R_1 < R_2$.
* `TauCeti.PDE.AnnularStarCover.treeWeight`, `TauCeti.PDE.AnnularStarCover.treeFlux`,
  `TauCeti.PDE.AnnularStarCover.decomp`: tree-flow weights, subtree flux, and decomposition pieces.
* `TauCeti.PDE.AnnularStarCover.integral_decomp_eq_zero`: zero-mean preservation for each piece.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

/-! ### Conical Star-Shaped Sectors on Spherical Shells -/

/-- Mid-radius $(R_1 + R_2) / 2$ of the spherical shell $\{R_1 < \|x\| < R_2\}$. -/
private def sectorMid (R₁ R₂ : ℝ) : ℝ := (R₁ + R₂) / 2

/-- Cosine aperture parameter $\alpha_0 = (R_1 / R_{\mathrm{mid}} + 1) / 2 \in (0, 1)$. -/
private def sectorAlpha0 (R₁ R₂ : ℝ) : ℝ := (R₁ / sectorMid R₁ R₂ + 1) / 2

/-- Star-center ball radius for a conical sector of $\{R_1 < \|x\| < R_2\}$. -/
private def sectorRadius (R₁ R₂ : ℝ) : ℝ :=
  min ((R₂ - R₁) / 4)
    ((1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ / (2 * (1 + sectorAlpha0 R₁ R₂)))

/-- Open conical sector of $\{R_1 < \|x\| < R_2\}$ centered in direction $e \in S^2$. -/
private def conicalSector (R₁ R₂ : ℝ) (e : Euclid3) : Set Euclid3 :=
  {x : Euclid3 | R₁ < ‖x‖ ∧ ‖x‖ < R₂ ∧ sectorAlpha0 R₁ R₂ * ‖x‖ < ⟪x, e⟫_ℝ}

/-- Open ball around $R_{\mathrm{mid}} e$ inside `conicalSector R₁ R₂ e`. -/
private def conicalBall (R₁ R₂ : ℝ) (e : Euclid3) : Set Euclid3 :=
  ball (sectorMid R₁ R₂ • e) (sectorRadius R₁ R₂)

private lemma sectorMid_pos {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    0 < sectorMid R₁ R₂ := by
  unfold sectorMid; linarith

private lemma sectorAlpha0_mem {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    0 < sectorAlpha0 R₁ R₂ ∧ sectorAlpha0 R₁ R₂ < 1 ∧
      sectorAlpha0 R₁ R₂ * sectorMid R₁ R₂ - R₁ = (R₂ - R₁) / 4 := by
  have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
  have h1 : R₁ < sectorMid R₁ R₂ := by unfold sectorMid; linarith
  have hdiv : R₁ / sectorMid R₁ R₂ < 1 := (div_lt_one hm).mpr h1
  have hdiv0 : 0 < R₁ / sectorMid R₁ R₂ := div_pos hR₁ hm
  refine ⟨by unfold sectorAlpha0; linarith, by unfold sectorAlpha0; linarith, ?_⟩
  unfold sectorAlpha0 sectorMid
  field_simp [show R₁ + R₂ ≠ 0 by linarith]
  ring

private lemma sectorRadius_props {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    0 < sectorRadius R₁ R₂ ∧
    sectorMid R₁ R₂ + sectorRadius R₁ R₂ < R₂ ∧
    R₁ < sectorMid R₁ R₂ - sectorRadius R₁ R₂ ∧
    R₁ ≤ sectorAlpha0 R₁ R₂ * sectorMid R₁ R₂ - sectorRadius R₁ R₂ ∧
    sectorAlpha0 R₁ R₂ * (sectorMid R₁ R₂ + sectorRadius R₁ R₂) <
      sectorMid R₁ R₂ - sectorRadius R₁ R₂ := by
  obtain ⟨hα0, hα1, hαeq⟩ := sectorAlpha0_mem hR₁ hR₁₂
  have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
  have hr1 : sectorRadius R₁ R₂ ≤ (R₂ - R₁) / 4 := min_le_left _ _
  have hr2 : sectorRadius R₁ R₂ ≤
      (1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ / (2 * (1 + sectorAlpha0 R₁ R₂)) :=
    min_le_right _ _
  have hrpos : 0 < sectorRadius R₁ R₂ := lt_min (by linarith) (by positivity)
  have hcone : (1 + sectorAlpha0 R₁ R₂) * sectorRadius R₁ R₂ <
      (1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ := by
    have hmul : (1 + sectorAlpha0 R₁ R₂) * sectorRadius R₁ R₂ ≤
        (1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ / 2 := by
      have hden : 0 < 1 + sectorAlpha0 R₁ R₂ := by linarith
      calc (1 + sectorAlpha0 R₁ R₂) * sectorRadius R₁ R₂
          ≤ (1 + sectorAlpha0 R₁ R₂) *
              ((1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ / (2 * (1 + sectorAlpha0 R₁ R₂))) :=
            mul_le_mul_of_nonneg_left hr2 hden.le
        _ = (1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ / 2 := by field_simp [hden.ne']
    have hnum : 0 < (1 - sectorAlpha0 R₁ R₂) * sectorMid R₁ R₂ := by nlinarith
    linarith
  refine ⟨hrpos, ?_, ?_, by linarith, by linarith⟩
  · unfold sectorMid at *; linarith
  · unfold sectorMid at *; linarith

private lemma isOpen_conicalSector (R₁ R₂ : ℝ) (e : Euclid3) :
    IsOpen (conicalSector R₁ R₂ e) := by
  have hset : conicalSector R₁ R₂ e =
      {x : Euclid3 | R₁ < ‖x‖} ∩
        ({x : Euclid3 | ‖x‖ < R₂} ∩ {x : Euclid3 | sectorAlpha0 R₁ R₂ * ‖x‖ < ⟪x, e⟫_ℝ}) := rfl
  rw [hset]
  refine (isOpen_lt continuous_const (continuous_norm (E := Euclid3))).inter ?_
  refine (isOpen_lt (continuous_norm (E := Euclid3)) continuous_const).inter ?_
  exact isOpen_lt (continuous_const.mul (continuous_norm (E := Euclid3)))
    (continuous_id.inner continuous_const)

private lemma conicalSector_subset_sphericalShell (R₁ R₂ : ℝ) (e : Euclid3) :
    conicalSector R₁ R₂ e ⊆ sphericalShell 3 R₁ R₂ := fun _ hx ↦
  mem_sphericalShell.mpr ⟨hx.1, hx.2.1⟩

private lemma conicalBall_subset_conicalSector {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {e : Euclid3} (he : ‖e‖ = 1) :
    conicalBall R₁ R₂ e ⊆ conicalSector R₁ R₂ e := by
  intro y hy
  obtain ⟨hα0, _, _⟩ := sectorAlpha0_mem hR₁ hR₁₂
  obtain ⟨_, htop, hbot, _, hcone⟩ := sectorRadius_props hR₁ hR₁₂
  have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
  have hdist : ‖y - sectorMid R₁ R₂ • e‖ < sectorRadius R₁ R₂ := by
    simpa [conicalBall, Metric.mem_ball, dist_eq_norm] using hy
  have hne : ‖sectorMid R₁ R₂ • e‖ = sectorMid R₁ R₂ := by
    rw [norm_smul, Real.norm_of_nonneg hm.le, he, mul_one]
  have hy_hi : ‖y‖ < sectorMid R₁ R₂ + sectorRadius R₁ R₂ := by
    calc ‖y‖ = ‖sectorMid R₁ R₂ • e + (y - sectorMid R₁ R₂ • e)‖ := by congr 1; abel
      _ ≤ ‖sectorMid R₁ R₂ • e‖ + ‖y - sectorMid R₁ R₂ • e‖ := norm_add_le _ _
      _ < sectorMid R₁ R₂ + sectorRadius R₁ R₂ := by linarith
  have hy_lo : sectorMid R₁ R₂ - sectorRadius R₁ R₂ < ‖y‖ := by
    have htri : ‖sectorMid R₁ R₂ • e‖ ≤ ‖y‖ + ‖y - sectorMid R₁ R₂ • e‖ := by
      calc ‖sectorMid R₁ R₂ • e‖ = ‖y - (y - sectorMid R₁ R₂ • e)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - sectorMid R₁ R₂ • e‖ := norm_sub_le _ _
    linarith
  have hy_inn : sectorMid R₁ R₂ - sectorRadius R₁ R₂ < ⟪y, e⟫_ℝ := by
    have hdec : ⟪y, e⟫_ℝ = sectorMid R₁ R₂ + ⟪y - sectorMid R₁ R₂ • e, e⟫_ℝ := by
      have hy_eq : y = sectorMid R₁ R₂ • e + (y - sectorMid R₁ R₂ • e) := by abel
      conv_lhs => rw [hy_eq]
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
      simp
    have hcs : |⟪y - sectorMid R₁ R₂ • e, e⟫_ℝ| ≤ ‖y - sectorMid R₁ R₂ • e‖ := by
      simpa [he] using abs_real_inner_le_norm (y - sectorMid R₁ R₂ • e) e
    have hlow : -‖y - sectorMid R₁ R₂ • e‖ ≤ ⟪y - sectorMid R₁ R₂ • e, e⟫_ℝ :=
      neg_le_of_abs_le hcs
    linarith
  exact ⟨hbot.trans hy_lo, hy_hi.trans htop, by nlinarith⟩

/-- Every conical sector of $\{R_1 < \|x\| < R_2\}$ is star-shaped with respect to its inscribed
ball `conicalBall R₁ R₂ e`. -/
private lemma isStarShapedWRT_conicalSector {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {e : Euclid3} (he : ‖e‖ = 1) :
    IsStarShapedWRT (conicalSector R₁ R₂ e) (conicalBall R₁ R₂ e) := by
  intro x hx y hy t ht
  obtain ⟨hα0, _, _⟩ := sectorAlpha0_mem hR₁ hR₁₂
  obtain ⟨_, htop, hbot, hinner_bd, hcone⟩ := sectorRadius_props hR₁ hR₁₂
  have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
  have hyU : y ∈ conicalSector R₁ R₂ e := conicalBall_subset_conicalSector hR₁ hR₁₂ he hy
  have hdist : ‖y - sectorMid R₁ R₂ • e‖ < sectorRadius R₁ R₂ := by
    simpa [conicalBall, Metric.mem_ball, dist_eq_norm] using hy
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht0 : 0 ≤ t := ht.1
  let z : Euclid3 := (1 - t) • x + t • y
  have hz_hi : ‖z‖ < R₂ := by
    calc ‖z‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ < (1 - t) * R₂ + t * R₂ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [hx.2.1]
        · rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
          · have ht1 : t = 1 := by linarith
            subst ht1; simp [hyU.2.1]
          · exact add_lt_add (mul_lt_mul_of_pos_left hx.2.1 h1t_pos)
              (mul_lt_mul_of_pos_left hyU.2.1 ht_pos)
      _ = R₂ := by ring
  have hz_cone : sectorAlpha0 R₁ R₂ * ‖z‖ < ⟪z, e⟫_ℝ := by
    have hnorm_z : ‖z‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ := by
      calc ‖z‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    have hinn_z : ⟪z, e⟫_ℝ = (1 - t) * ⟪x, e⟫_ℝ + t * ⟪y, e⟫_ℝ := by
      simp [z, inner_add_left, inner_smul_left]
    have hstrict : (1 - t) * (sectorAlpha0 R₁ R₂ * ‖x‖) + t * (sectorAlpha0 R₁ R₂ * ‖y‖) <
        (1 - t) * ⟪x, e⟫_ℝ + t * ⟪y, e⟫_ℝ := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [hx.2.2]
      · rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
        · have ht1 : t = 1 := by linarith
          subst ht1; simp [hyU.2.2]
        · exact add_lt_add (mul_lt_mul_of_pos_left hx.2.2 h1t_pos)
            (mul_lt_mul_of_pos_left hyU.2.2 ht_pos)
    nlinarith
  have hz_lo : R₁ < ‖z‖ := by
    have hxy : R₁ ^ 2 < ⟪x, y⟫_ℝ := by
      have hdec : ⟪x, y⟫_ℝ = sectorMid R₁ R₂ * ⟪x, e⟫_ℝ + ⟪x, y - sectorMid R₁ R₂ • e⟫_ℝ := by
        have hy_eq : y = sectorMid R₁ R₂ • e + (y - sectorMid R₁ R₂ • e) := by abel
        conv_lhs => rw [hy_eq]
        rw [inner_add_right, inner_smul_right]
      have hcs : |⟪x, y - sectorMid R₁ R₂ • e⟫_ℝ| ≤ ‖x‖ * ‖y - sectorMid R₁ R₂ • e‖ :=
        abs_real_inner_le_norm x (y - sectorMid R₁ R₂ • e)
      have hlow : -(‖x‖ * ‖y - sectorMid R₁ R₂ • e‖) ≤ ⟪x, y - sectorMid R₁ R₂ • e⟫_ℝ :=
        neg_le_of_abs_le hcs
      have hx_pos : 0 < ‖x‖ := hR₁.trans hx.1
      have h1 : sectorMid R₁ R₂ * (sectorAlpha0 R₁ R₂ * ‖x‖) < sectorMid R₁ R₂ * ⟪x, e⟫_ℝ :=
        mul_lt_mul_of_pos_left hx.2.2 hm
      have h2 : ‖x‖ * ‖y - sectorMid R₁ R₂ • e‖ < ‖x‖ * sectorRadius R₁ R₂ :=
        mul_lt_mul_of_pos_left hdist hx_pos
      have h3 : R₁ * ‖x‖ ≤ (sectorAlpha0 R₁ R₂ * sectorMid R₁ R₂ - sectorRadius R₁ R₂) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hinner_bd hx_pos.le
      have h4 : R₁ ^ 2 < R₁ * ‖x‖ := by nlinarith [hx.1]
      linarith
    have hsq : R₁ ^ 2 < ‖z‖ ^ 2 := by
      have hexp :
          ‖z‖ ^ 2 = (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm y x]
        ring
      have hdiff : ‖z‖ ^ 2 - R₁ ^ 2 =
          (1 - t) ^ 2 * (‖x‖ ^ 2 - R₁ ^ 2) +
          2 * (1 - t) * t * (⟪x, y⟫_ℝ - R₁ ^ 2) +
          t ^ 2 * (‖y‖ ^ 2 - R₁ ^ 2) := by
        rw [hexp]; ring
      have hx2 : 0 < ‖x‖ ^ 2 - R₁ ^ 2 := by nlinarith [hx.1]
      have hy2 : 0 < ‖y‖ ^ 2 - R₁ ^ 2 := by nlinarith [hyU.1]
      have hxy2 : 0 < ⟪x, y⟫_ℝ - R₁ ^ 2 := by linarith
      have hpos : 0 < (1 - t) ^ 2 * (‖x‖ ^ 2 - R₁ ^ 2) +
          2 * (1 - t) * t * (⟪x, y⟫_ℝ - R₁ ^ 2) + t ^ 2 * (‖y‖ ^ 2 - R₁ ^ 2) := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [hx2]
        · have hterm3 : 0 < t ^ 2 * (‖y‖ ^ 2 - R₁ ^ 2) := by positivity
          have hterm1 : 0 ≤ (1 - t) ^ 2 * (‖x‖ ^ 2 - R₁ ^ 2) := by positivity
          have hterm2 : 0 ≤ 2 * (1 - t) * t * (⟪x, y⟫_ℝ - R₁ ^ 2) := by positivity
          linarith
      linarith
    nlinarith [norm_nonneg z]
  exact ⟨hz_lo, hz_hi, hz_cone⟩

/-! ### Finite Cover, BFS Spanning Tree, and Smooth Partition of Unity -/

/-- Every nonempty open subset $V \subseteq \mathbb{R}^3$ carries a smooth normalized bump
function $\psi \in C_c^\infty(V; \mathbb{R})$ with $\int \psi = 1$. -/
private lemma exists_smooth_unit_bump {V : Set Euclid3} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ V ∧ ∫ x : Euclid3, ψ x = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball

/-- Bundled annular cover, BFS spanning tree, smooth partition of unity, and normalized bumps on
$A = \mathrm{sphericalShell}\,3\,R_1\,R_2$. -/
structure AnnularStarCover (R₁ R₂ : ℝ) where
  /-- Number of star-shaped conical sectors covering the shell. -/
  N : ℕ
  /-- Positivity of the cover cardinality. -/
  hN : 0 < N
  /-- Open conical sectors $U_i \subseteq A$. -/
  U : Fin N → Set Euclid3
  /-- Inscribed star-center balls $B_i \subseteq U_i$. -/
  B : Fin N → Set Euclid3
  /-- Each sector $U_i$ is open. -/
  hU_open : ∀ i, IsOpen (U i)
  /-- Each sector $U_i$ lies inside $A$. -/
  hU_sub : ∀ i, U i ⊆ sphericalShell 3 R₁ R₂
  /-- Each ball $B_i$ is open. -/
  hB_open : ∀ i, IsOpen (B i)
  /-- Each ball $B_i$ lies inside $U_i$. -/
  hB_sub : ∀ i, B i ⊆ U i
  /-- Each sector $U_i$ is star-shaped with respect to $B_i$. -/
  hstar : ∀ i, IsStarShapedWRT (U i) (B i)
  /-- Breadth-first tree depth of each sector. -/
  depth : Fin N → ℕ
  /-- Breadth-first tree parent of each sector. -/
  parent : Fin N → Fin N
  /-- The root sector `⟨0, hN⟩` has depth $0$. -/
  hdepth_root : depth ⟨0, hN⟩ = 0
  /-- The root sector is its own parent sentinel. -/
  hparent_root : parent ⟨0, hN⟩ = ⟨0, hN⟩
  /-- Every non-root sector has parent at depth one smaller. -/
  hdepth_parent : ∀ i, i ≠ ⟨0, hN⟩ → depth (parent i) + 1 = depth i
  /-- Smooth partition of unity functions $\eta_i \in C_c^\infty(B(0, R_2 + 1); \mathbb{R})$. -/
  η : Fin N → Euclid3 → ℝ
  /-- Smoothness of each $\eta_i$. -/
  hη_cd : ∀ i, ContDiff ℝ ∞ (η i)
  /-- Compact support of each $\eta_i$ inside $B(0, R_2 + 1)$. -/
  hη_supp : ∀ i, tsupport (η i) ⊆ ball 0 (R₂ + 1)
  /-- Partition of unity identity $\sum_i \eta_i(x) = 1$ on $A$. -/
  hη_sum : ∀ x ∈ sphericalShell 3 R₁ R₂, ∑ i, η i x = 1
  /-- Subordination of $\eta_i$ to $U_i$ on $A$. -/
  hη_sector : ∀ i, tsupport (η i) ∩ sphericalShell 3 R₁ R₂ ⊆ U i
  /-- Normalized smooth star-center bump $\mathrm{bump}_i \in C_c^\infty(B_i; \mathbb{R})$. -/
  bump : Fin N → Euclid3 → ℝ
  /-- Smoothness of each `bump i`. -/
  hbump_cd : ∀ i, ContDiff ℝ ∞ (bump i)
  /-- Support of `bump i` inside $B_i$. -/
  hbump_supp : ∀ i, tsupport (bump i) ⊆ B i
  /-- Unit integral $\int \mathrm{bump}_i = 1$. -/
  hbump_int : ∀ i, ∫ x : Euclid3, bump i x = 1
  /-- Overlap bumps $\varphi_i \in C_c^\infty(U_i \cap U_{\mathrm{parent}(i)}; \mathbb{R})$. -/
  φ : Fin N → Euclid3 → ℝ
  /-- Root overlap bump vanishes identically. -/
  hφ_root : φ ⟨0, hN⟩ = 0
  /-- Smoothness of each $\varphi_i$. -/
  hφ_cd : ∀ i, ContDiff ℝ ∞ (φ i)
  /-- Support of $\varphi_i$ inside $U_i \cap U_{\mathrm{parent}(i)}$ for $i \ne \mathrm{root}$. -/
  hφ_supp : ∀ i, i ≠ ⟨0, hN⟩ → tsupport (φ i) ⊆ U i ∩ U (parent i)
  /-- Unit integral $\int \varphi_i = 1$ for $i \ne \mathrm{root}$. -/
  hφ_int : ∀ i, i ≠ ⟨0, hN⟩ → ∫ x : Euclid3, φ i x = 1

/-- Existence of a bundled annular star-shaped cover, BFS spanning tree, and smooth partition of
unity for every $0 < R_1 < R_2$. -/
theorem exists_annularStarCover {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    Nonempty (AnnularStarCover R₁ R₂) := by
  obtain ⟨hα0, hα1, _⟩ := sectorAlpha0_mem hR₁ hR₁₂
  let α₀ : ℝ := sectorAlpha0 R₁ R₂
  let α₁ : ℝ := (α₀ + 1) / 2
  let αc : ℝ := (α₀ + α₁) / 2
  have hα0_lt_c : α₀ < αc := by dsimp only [αc, α₁]; linarith
  have hαc_lt_1 : αc < α₁ := by dsimp only [αc, α₁]; linarith
  have hα1_lt_one : α₁ < 1 := by dsimp only [α₁]; linarith
  -- Finite cover of the compact unit sphere $S^2$ by open spherical caps
  -- $\{v : \alpha_1 < \langle v, u \rangle\}$.
  let S2 : Set Euclid3 := Metric.sphere (0 : Euclid3) 1
  have hS2_cpt : IsCompact S2 := isCompact_sphere (0 : Euclid3) 1
  have hS2_ne : S2.Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_⟩
    simp [S2]
  let cap1 : Euclid3 → Set Euclid3 := fun u ↦ {v : Euclid3 | α₁ < ⟪v, u⟫_ℝ}
  have hcap1_open : ∀ u : Euclid3, IsOpen (cap1 u) := fun u ↦
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hS2_cov : S2 ⊆ ⋃ u ∈ S2, cap1 u := by
    intro v hv
    refine mem_iUnion₂.mpr ⟨v, hv, ?_⟩
    have hv1 : ‖v‖ = 1 := by simpa [S2, Metric.mem_sphere] using hv
    simpa [cap1, real_inner_self_eq_norm_sq, hv1] using hα1_lt_one
  obtain ⟨t_set, htS2, ht_fin, hS2_sub⟩ :=
    hS2_cpt.elim_finite_subcover_image (fun u _ ↦ hcap1_open u) hS2_cov
  let t : Finset Euclid3 := ht_fin.toFinset
  have ht_ne : t.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hS2_ne
    obtain ⟨u, hu, _⟩ := mem_iUnion₂.mp (hS2_sub hv₀)
    exact ⟨u, ht_fin.mem_toFinset.mpr hu⟩
  -- Enumerate the finite subcover `t` by `e : Fin N → Euclid3`.
  let N : ℕ := t.card
  have hN : 0 < N := Finset.card_pos.mpr ht_ne
  let eEquiv : Fin N ≃ {u // u ∈ t} := (t.equivFin).symm
  let e : Fin N → Euclid3 := fun i ↦ (eEquiv i).val
  have he_norm : ∀ i : Fin N, ‖e i‖ = 1 := fun i ↦ by
    have hm : e i ∈ S2 := htS2 (ht_fin.mem_toFinset.mp (eEquiv i).property)
    simpa [S2, Metric.mem_sphere] using hm
  have he_cov : ∀ v : Euclid3, ‖v‖ = 1 → ∃ i : Fin N, α₁ < ⟪v, e i⟫_ℝ := by
    intro v hv
    have hvS : v ∈ S2 := by simpa [S2, Metric.mem_sphere] using hv
    obtain ⟨u, hut, hvu⟩ := mem_iUnion₂.mp (hS2_sub hvS)
    refine ⟨eEquiv.symm ⟨u, ht_fin.mem_toFinset.mpr hut⟩, ?_⟩
    simpa [e, cap1] using hvu
  let U : Fin N → Set Euclid3 := fun i ↦ conicalSector R₁ R₂ (e i)
  let B : Fin N → Set Euclid3 := fun i ↦ conicalBall R₁ R₂ (e i)
  let root : Fin N := ⟨0, hN⟩
  -- BFS reachability from `root` in the intersection graph of `U`.
  let Reach : ℕ → Set (Fin N) :=
    Nat.rec {root} (fun _ S ↦ S ∪ {j : Fin N | ∃ i ∈ S, (U i ∩ U j).Nonempty})
  have hReach_zero : Reach 0 = {root} := rfl
  have hReach_succ : ∀ k : ℕ,
      Reach (k + 1) = Reach k ∪ {j : Fin N | ∃ i ∈ Reach k, (U i ∩ U j).Nonempty} := fun _ ↦ rfl
  have hReach_mono : Monotone Reach := monotone_nat_of_le_succ fun k ↦ by
    rw [hReach_succ]; exact subset_union_left
  let Sreach : Set (Fin N) := ⋃ k : ℕ, Reach k
  have hroot_reach : root ∈ Sreach := mem_iUnion.mpr ⟨0, mem_singleton root⟩
  have hSreach_closed : ∀ i ∈ Sreach, ∀ j : Fin N, (U i ∩ U j).Nonempty → j ∈ Sreach := by
    intro i hi j hij
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨i, hk, hij⟩⟩
  -- Connectedness of $S^2$ proves `Sreach = univ`.
  have hSreach_univ : ∀ j : Fin N, j ∈ Sreach := by
    let cap0 : Fin N → Set Euclid3 := fun i ↦ {v : Euclid3 | α₀ < ⟪v, e i⟫_ℝ}
    have hcap0_open : ∀ i : Fin N, IsOpen (cap0 i) := fun i ↦
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    let W₁ : Set Euclid3 := ⋃ i ∈ Sreach, cap0 i
    let W₂ : Set Euclid3 := ⋃ i ∈ Sreachᶜ, cap0 i
    have hW₁_open : IsOpen W₁ := isOpen_biUnion fun i _ ↦ hcap0_open i
    have hW₂_open : IsOpen W₂ := isOpen_biUnion fun i _ ↦ hcap0_open i
    have hS2_conn : IsPreconnected S2 := by
      have hrank : (1 : Cardinal) < Module.rank ℝ Euclid3 := by
        rw [← Module.finrank_eq_rank]
        have hfin : 1 < Module.finrank ℝ Euclid3 := by
          rw [show Module.finrank ℝ Euclid3 = 3 from finrank_euclideanSpace_fin]
          norm_num
        exact_mod_cast hfin
      exact (isConnected_sphere hrank (0 : Euclid3) zero_le_one).isPreconnected
    have hS2_sub_W : S2 ⊆ W₁ ∪ W₂ := by
      intro v hv
      have hv1 : ‖v‖ = 1 := by simpa [S2, Metric.mem_sphere] using hv
      obtain ⟨i, hi⟩ := he_cov v hv1
      have hi0 : v ∈ cap0 i := show α₀ < ⟪v, e i⟫_ℝ by linarith
      by_cases hir : i ∈ Sreach
      · exact Or.inl (mem_iUnion₂.mpr ⟨i, hir, hi0⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, hir, hi0⟩)
    have hS2_disj : S2 ∩ (W₁ ∩ W₂) = ∅ := by
      ext v; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hv hW1 hW2
      obtain ⟨i, hiS, hvi⟩ := mem_iUnion₂.mp hW1
      obtain ⟨j, hjS, hvj⟩ := mem_iUnion₂.mp hW2
      have hv1 : ‖v‖ = 1 := by simpa [S2, Metric.mem_sphere] using hv
      have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
      have hx_mem : ∀ k : Fin N, v ∈ cap0 k → sectorMid R₁ R₂ • v ∈ U k := by
        intro k hvk
        have hnorm : ‖sectorMid R₁ R₂ • v‖ = sectorMid R₁ R₂ := by
          rw [norm_smul, Real.norm_of_nonneg hm.le, hv1, mul_one]
        refine ⟨?_, ?_, ?_⟩
        · rw [hnorm]; unfold sectorMid; linarith
        · rw [hnorm]; unfold sectorMid; linarith
        · rw [hnorm, inner_smul_left]; simp only [conj_trivial]
          rw [mul_comm (sectorAlpha0 R₁ R₂) (sectorMid R₁ R₂)]
          exact mul_lt_mul_of_pos_left hvk hm
      exact hjS (hSreach_closed i hiS j ⟨sectorMid R₁ R₂ • v, hx_mem i hvi, hx_mem j hvj⟩)
    have hW1_ne : (S2 ∩ W₁).Nonempty := by
      refine ⟨e root, ?_, mem_iUnion₂.mpr ⟨root, hroot_reach, ?_⟩⟩
      · simpa [S2, Metric.mem_sphere] using he_norm root
      · simpa [cap0, real_inner_self_eq_norm_sq, he_norm root] using hα1
    have hS2_W1 : S2 ⊆ W₁ := by
      intro v hv
      rcases hS2_sub_W hv with hv1 | hv2
      · exact hv1
      · exfalso
        have hne := hS2_conn W₁ W₂ hW₁_open hW₂_open hS2_sub_W hW1_ne ⟨v, hv, hv2⟩
        rw [hS2_disj] at hne
        exact hne.ne_empty rfl
    intro j
    have hejS : e j ∈ S2 := by simpa [S2, Metric.mem_sphere] using he_norm j
    obtain ⟨i, hiS, hei⟩ := mem_iUnion₂.mp (hS2_W1 hejS)
    have hm : 0 < sectorMid R₁ R₂ := sectorMid_pos hR₁ hR₁₂
    have hnorm : ‖sectorMid R₁ R₂ • e j‖ = sectorMid R₁ R₂ := by
      rw [norm_smul, Real.norm_of_nonneg hm.le, he_norm j, mul_one]
    have hmem_i : sectorMid R₁ R₂ • e j ∈ U i := by
      refine ⟨by rw [hnorm]; unfold sectorMid; linarith,
        by rw [hnorm]; unfold sectorMid; linarith, ?_⟩
      rw [hnorm, inner_smul_left]; simp only [conj_trivial]
      rw [mul_comm (sectorAlpha0 R₁ R₂) (sectorMid R₁ R₂)]
      exact mul_lt_mul_of_pos_left hei hm
    have hmem_j : sectorMid R₁ R₂ • e j ∈ U j :=
      conicalBall_subset_conicalSector hR₁ hR₁₂ (he_norm j)
        (mem_ball_self (sectorRadius_props hR₁ hR₁₂).1)
    exact hSreach_closed i hiS j ⟨sectorMid R₁ R₂ • e j, hmem_i, hmem_j⟩
  -- Extract BFS depth and parent map.
  have hreach_ex : ∀ j : Fin N, ∃ k : ℕ, j ∈ Reach k := fun j ↦ mem_iUnion.mp (hSreach_univ j)
  let depth : Fin N → ℕ := fun j ↦ sInf {k : ℕ | j ∈ Reach k}
  have hdepth_spec : ∀ j : Fin N, j ∈ Reach (depth j) := fun j ↦
    Nat.sInf_mem (show {k : ℕ | j ∈ Reach k}.Nonempty from hreach_ex j)
  have hdepth_le : ∀ (j : Fin N) {m : ℕ}, j ∈ Reach m → depth j ≤ m := fun _ _ hm ↦ Nat.sInf_le hm
  have hdepth_min : ∀ j : Fin N, ∀ m < depth j, j ∉ Reach m := fun j m hm hmem ↦
    (hdepth_le j hmem).not_gt hm
  have hdepth_root : depth root = 0 := by
    have hle : depth root ≤ 0 := hdepth_le root (mem_singleton root)
    omega
  have hparent_ex : ∀ j : Fin N, j ≠ root →
      ∃ i : Fin N, depth i + 1 = depth j ∧ (U j ∩ U i).Nonempty := by
    intro j hj
    have hdpos : 0 < depth j := by
      by_contra h0
      have hd0 : depth j = 0 := by omega
      have hmem0 : j ∈ Reach 0 := hd0 ▸ hdepth_spec j
      exact hj (mem_singleton_iff.mp hmem0)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, depth j = m + 1 := ⟨depth j - 1, by omega⟩
    have hj_in : j ∈ Reach (m + 1) := hm ▸ hdepth_spec j
    have hj_not : j ∉ Reach m := hdepth_min j m (by omega)
    rw [hReach_succ] at hj_in
    rcases hj_in with hmem | ⟨i, hi_in, hij⟩
    · exact absurd hmem hj_not
    · refine ⟨i, ?_, by rwa [inter_comm]⟩
      have hdi_le : depth i ≤ m := hdepth_le i hi_in
      have hdi_ge : m ≤ depth i := by
        by_contra hlt
        have hlt' : depth i + 1 ≤ m := by omega
        have hj_in' : j ∈ Reach (depth i + 1) := Or.inr ⟨i, hdepth_spec i, hij⟩
        exact hj_not (hReach_mono hlt' hj_in')
      omega
  let parent : Fin N → Fin N := fun j ↦
    if hj : j = root then root else (hparent_ex j hj).choose
  have hparent_root : parent root = root := dite_eq_left rfl
  have hdepth_parent : ∀ j : Fin N, j ≠ root → depth (parent j) + 1 = depth j := by
    intro j hj
    dsimp only [parent]; rw [dite_eq_right hj]
    exact (hparent_ex j hj).choose_spec.1
  have hoverlap_ne : ∀ j : Fin N, j ≠ root → (U j ∩ U (parent j)).Nonempty := by
    intro j hj
    dsimp only [parent]; rw [dite_eq_right hj]
    exact (hparent_ex j hj).choose_spec.2
  -- Build smooth partition of unity `η : Fin N → Euclid3 → ℝ`.
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euclid3)
  obtain ⟨ψ_out, hψo_cd, _, hψo_one, hψo_supp, _, _⟩ :=
    hcut (0 : Euclid3) (r := R₂) (R := R₂ + 1 / 2) (by linarith) (by linarith)
  obtain ⟨ψ_in, hψi_cd, _, hψi_one, hψi_supp, _, _⟩ :=
    hcut (0 : Euclid3) (r := R₁ / 2) (R := 3 * R₁ / 4) (by linarith) (by linarith)
  let χrad : Euclid3 → ℝ := fun x ↦ ψ_out x * (1 - ψ_in x)
  have hχrad_cd : ContDiff ℝ ∞ χrad := hψo_cd.mul (contDiff_const.sub hψi_cd)
  let w : Fin N → Euclid3 → ℝ := fun i x ↦
    Real.smoothTransition ((⟪x, e i⟫_ℝ / ‖x‖ - αc) / (α₁ - αc))
  let W : Euclid3 → ℝ := fun x ↦ ∑ i : Fin N, w i x
  let η : Fin N → Euclid3 → ℝ := fun i x ↦ χrad x * (w i x / W x)
  have hW_ge_one : ∀ x : Euclid3, x ≠ 0 → 1 ≤ W x := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have huv : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    obtain ⟨i₀, hi₀⟩ := he_cov (‖x‖⁻¹ • x) huv
    have hinner : ⟪‖x‖⁻¹ • x, e i₀⟫_ℝ = ⟪x, e i₀⟫_ℝ / ‖x‖ := by
      rw [inner_smul_left]; simp [div_eq_inv_mul]
    rw [hinner] at hi₀
    have hwi₀ : w i₀ x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (sub_pos.mpr hαc_lt_1)]; linarith)
    calc (1 : ℝ) = w i₀ x := hwi₀.symm
      _ ≤ ∑ i : Fin N, w i x :=
        Finset.single_le_sum (f := fun i ↦ w i x) (fun i _ ↦ Real.smoothTransition.nonneg _)
          (Finset.mem_univ i₀)
  have hη_cd : ∀ i : Fin N, ContDiff ℝ ∞ (η i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ ball (0 : Euclid3) (R₁ / 2)
    · have hev : η i =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
        have h1 : ψ_in x = 1 := hψi_one (ball_subset_closedBall hx)
        simp [η, χrad, h1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hx₀_ne : x₀ ≠ 0 := by
        intro h0; subst h0; exact hx₀ (mem_ball_self (by linarith))
      have hw_cd : ∀ j : Fin N, ContDiffAt ℝ ∞ (w j) x₀ := fun j ↦ by
        have hnorm_cd : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ‖x‖) x₀ := contDiffAt_norm ℝ hx₀_ne
        have hinn_cd : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ⟪x, e j⟫_ℝ) x₀ :=
          ((innerSL ℝ (e j)).contDiff.contDiffAt).congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ real_inner_comm (e j) x)
        have hquot_cd : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ⟪x, e j⟫_ℝ / ‖x‖) x₀ :=
          hinn_cd.div hnorm_cd (norm_ne_zero_iff.mpr hx₀_ne)
        exact Real.smoothTransition.contDiffAt.comp x₀
          ((hquot_cd.sub contDiffAt_const).div_const (α₁ - αc))
      have hW_cd : ContDiffAt ℝ ∞ W x₀ := ContDiffAt.sum fun j _ ↦ hw_cd j
      have hW_ne : W x₀ ≠ 0 := by linarith [hW_ge_one x₀ hx₀_ne]
      exact hχrad_cd.contDiffAt.mul ((hw_cd i).div hW_cd hW_ne)
  have hη_supp : ∀ i : Fin N, tsupport (η i) ⊆ ball 0 (R₂ + 1) := by
    intro i
    have hsub : Function.support (η i) ⊆ closedBall (0 : Euclid3) (R₂ + 1 / 2) := by
      intro x hx
      by_contra hxB
      have hψo0 : ψ_out x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hψo_supp hm)
      exact hx (by simp [η, χrad, hψo0])
    exact (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
  have hη_sum : ∀ x ∈ sphericalShell 3 R₁ R₂, ∑ i : Fin N, η i x = 1 := by
    intro x hx
    rw [mem_sphericalShell] at hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
    have hψo1 : ψ_out x = 1 := hψo_one (mem_closedBall_zero_iff.mpr hx.2.le)
    have hψi0 : ψ_in x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hle : ‖x‖ ≤ 3 * R₁ / 4 := mem_closedBall_zero_iff.mp (hψi_supp hm)
      linarith
    have hχ1 : χrad x = 1 := by simp [χrad, hψo1, hψi0]
    have hW_ne : W x ≠ 0 := by linarith [hW_ge_one x hx_ne]
    simp only [η, hχ1, one_mul, ← Finset.sum_div]
    exact div_self hW_ne
  have hη_sector : ∀ i : Fin N, tsupport (η i) ∩ sphericalShell 3 R₁ R₂ ⊆ U i := by
    intro i x ⟨hx_supp, hxA⟩
    rw [mem_sphericalShell] at hxA
    by_contra hxU
    have hle : ⟪x, e i⟫_ℝ ≤ α₀ * ‖x‖ := by
      by_contra hlt
      exact hxU ⟨hxA.1, hxA.2, not_le.mp hlt⟩
    have hx_pos : 0 < ‖x‖ := hR₁.trans hxA.1
    have hdiv_lt : ⟪x, e i⟫_ℝ / ‖x‖ < αc := by
      have : ⟪x, e i⟫_ℝ / ‖x‖ ≤ α₀ := (div_le_iff₀ hx_pos).mpr hle
      linarith
    have hcont : ContinuousAt (fun y : Euclid3 ↦ ⟪y, e i⟫_ℝ / ‖y‖) x :=
      (((innerSL ℝ (e i)).continuous.continuousAt).congr
        (Eventually.of_forall fun y ↦ real_inner_comm y (e i))).div
        continuous_norm.continuousAt hx_pos.ne'
    have hopen_mem : {y : Euclid3 | ⟪y, e i⟫_ℝ / ‖y‖ < αc} ∈ 𝓝 x :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hdiv_lt)
    have hzero_on : ∀ᶠ y in 𝓝 x, η i y = 0 := by
      filter_upwards [hopen_mem] with y hy
      have harg : (⟪y, e i⟫_ℝ / ‖y‖ - αc) / (α₁ - αc) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [η, w, Real.smoothTransition.zero_of_nonpos harg]
    exact notMem_tsupport_iff_eventuallyEq.mpr hzero_on hx_supp
  -- Construct normalized bumps `bump i` in `B i` and `φ i` in `U i ∩ U (parent i)`.
  have hbump_ex : ∀ i : Fin N, ∃ ψ : Euclid3 → ℝ,
      ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ B i ∧ ∫ x : Euclid3, ψ x = 1 := fun i ↦
    exists_smooth_unit_bump isOpen_ball ⟨sectorMid R₁ R₂ • e i,
      mem_ball_self (sectorRadius_props hR₁ hR₁₂).1⟩
  choose bump hbump_cd hbump_supp hbump_int using hbump_ex
  have hφ_ex : ∀ i : Fin N, ∃ ψ : Euclid3 → ℝ,
      (i = root → ψ = 0) ∧ ContDiff ℝ ∞ ψ ∧
      (i ≠ root → tsupport ψ ⊆ U i ∩ U (parent i)) ∧
      (i ≠ root → ∫ x : Euclid3, ψ x = 1) := by
    intro i
    by_cases hi : i = root
    · exact ⟨0, fun _ ↦ rfl, contDiff_const, fun hne ↦ absurd hi hne, fun hne ↦ absurd hi hne⟩
    · obtain ⟨ψ, hcd, hsupp, hint⟩ := exists_smooth_unit_bump
        ((isOpen_conicalSector R₁ R₂ (e i)).inter (isOpen_conicalSector R₁ R₂ (e (parent i))))
        (hoverlap_ne i hi)
      exact ⟨ψ, fun heq ↦ absurd heq hi, hcd, fun _ ↦ hsupp, fun _ ↦ hint⟩
  choose φ hφ_root' hφ_cd hφ_supp hφ_int using hφ_ex
  exact ⟨{
    N := N
    hN := hN
    U := U
    B := B
    hU_open := fun i ↦ isOpen_conicalSector R₁ R₂ (e i)
    hU_sub := fun i ↦ conicalSector_subset_sphericalShell R₁ R₂ (e i)
    hB_open := fun _ ↦ isOpen_ball
    hB_sub := fun i ↦ conicalBall_subset_conicalSector hR₁ hR₁₂ (he_norm i)
    hstar := fun i ↦ isStarShapedWRT_conicalSector hR₁ hR₁₂ (he_norm i)
    depth := depth
    parent := parent
    hdepth_root := hdepth_root
    hparent_root := hparent_root
    hdepth_parent := hdepth_parent
    η := η
    hη_cd := hη_cd
    hη_supp := hη_supp
    hη_sum := hη_sum
    hη_sector := hη_sector
    bump := bump
    hbump_cd := hbump_cd
    hbump_supp := hbump_supp
    hbump_int := hbump_int
    φ := φ
    hφ_root := hφ_root' root rfl
    hφ_cd := hφ_cd
    hφ_supp := hφ_supp
    hφ_int := hφ_int
  }⟩

/-! ### Tree Combinatorics and Tree-Flow Decomposition -/

namespace AnnularStarCover

variable {R₁ R₂ : ℝ} (d : AnnularStarCover R₁ R₂)

/-- The root index of the BFS spanning tree. -/
def root : Fin d.N := ⟨0, d.hN⟩

private lemma depth_root : d.depth d.root = 0 := d.hdepth_root

private lemma φ_root : d.φ d.root = 0 := d.hφ_root

/-- Children of node $i$ in the BFS spanning tree. -/
def children (i : Fin d.N) : Finset (Fin d.N) :=
  Finset.univ.filter fun c : Fin d.N ↦ c ≠ d.root ∧ d.parent c = i

/-- Subtree descendants of node $i$ (including $i$ itself) in the BFS spanning tree. -/
def descFinset (i : Fin d.N) : Finset (Fin d.N) :=
  Finset.univ.filter fun j : Fin d.N ↦
    ∃ k : Fin (d.depth j + 1), d.parent^[k.val] j = i

private lemma depth_eq_zero_iff (j : Fin d.N) : d.depth j = 0 ↔ j = d.root := by
  constructor
  · intro h0
    by_contra hj
    have hp := d.hdepth_parent j hj
    omega
  · rintro rfl; exact d.depth_root

private lemma depth_iterate_parent :
    ∀ (k : ℕ) (j : Fin d.N), k ≤ d.depth j → d.depth (d.parent^[k] j) + k = d.depth j := by
  intro k
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hkj
    have hj_ne : j ≠ d.root := by
      intro h; subst h; rw [d.depth_root] at hkj; omega
    have hdp : d.depth (d.parent j) + 1 = d.depth j := d.hdepth_parent j hj_ne
    have hle : k ≤ d.depth (d.parent j) := by omega
    have hstep := ih (d.parent j) hle
    rw [Function.iterate_succ_apply]
    omega

private lemma descFinset_root : d.descFinset d.root = Finset.univ := by
  ext j
  simp only [descFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine ⟨⟨d.depth j, Nat.lt_succ_self _⟩, ?_⟩
  dsimp only
  have h := d.depth_iterate_parent (d.depth j) j le_rfl
  exact (d.depth_eq_zero_iff _).mp (by omega)

private lemma mem_descFinset_iff (i j : Fin d.N) :
    j ∈ d.descFinset i ↔ j = i ∨ ∃ c ∈ d.children i, j ∈ d.descFinset c := by
  simp only [descFinset, children, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hk⟩, hiter⟩
    cases k with
    | zero => exact Or.inl hiter
    | succ m =>
      right
      let c : Fin d.N := d.parent^[m] j
      have hdm : d.depth c + m = d.depth j := d.depth_iterate_parent m j (by omega)
      have hdm1 : d.depth i + (m + 1) = d.depth j := by
        simpa [hiter] using d.depth_iterate_parent (m + 1) j (by omega)
      have hc_ne : c ≠ d.root := by
        intro hc0; rw [hc0, d.depth_root] at hdm; omega
      have hpc : d.parent c = i := by
        simpa [c, Function.iterate_succ_apply'] using hiter
      exact ⟨c, ⟨hc_ne, hpc⟩, ⟨m, by omega⟩, rfl⟩
  · rintro (rfl | ⟨c, ⟨hc_ne, hpc⟩, ⟨m, hm⟩, hiter⟩)
    · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    · have hdm : d.depth c + m = d.depth j := by
        simpa [hiter] using d.depth_iterate_parent m j (by omega)
      have hdc : d.depth i + 1 = d.depth c := by
        simpa [hpc] using d.hdepth_parent c hc_ne
      refine ⟨⟨m + 1, by omega⟩, ?_⟩
      rw [Function.iterate_succ_apply', hiter, hpc]

/-- Tree-sum recursion over `descFinset i`. -/
lemma sum_descFinset {M : Type*} [AddCommMonoid M] (i : Fin d.N) (f : Fin d.N → M) :
    ∑ j ∈ d.descFinset i, f j = f i + ∑ c ∈ d.children i, ∑ j ∈ d.descFinset c, f j := by
  have hdisj : Set.PairwiseDisjoint (d.children i : Set (Fin d.N)) d.descFinset := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [children, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    simp only [descFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases hj₁ with ⟨⟨k₁, hk₁⟩, heq₁⟩
    rcases hj₂ with ⟨⟨k₂, hk₂⟩, heq₂⟩
    dsimp only at heq₁ heq₂
    have hd1 := d.depth_iterate_parent k₁ j (by omega)
    have hd2 := d.depth_iterate_parent k₂ j (by omega)
    rw [heq₁] at hd1; rw [heq₂] at hd2
    have hpc1 := d.hdepth_parent c₁ hc₁.1; rw [hc₁.2] at hpc1
    have hpc2 := d.hdepth_parent c₂ hc₂.1; rw [hc₂.2] at hpc2
    have hk_eq : k₁ = k₂ := by omega
    exact hne (by rw [← heq₁, hk_eq, heq₂])
  have hi_not : i ∉ (d.children i).biUnion d.descFinset := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hic⟩
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [descFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hic
    rcases hic with ⟨⟨k, hk⟩, hiter⟩
    have hd := d.depth_iterate_parent k i (by omega)
    rw [hiter] at hd
    have hpc := d.hdepth_parent c hc.1; rw [hc.2] at hpc
    omega
  have hset : d.descFinset i = insert i ((d.children i).biUnion d.descFinset) := by
    ext j
    rw [d.mem_descFinset_iff, Finset.mem_insert, Finset.mem_biUnion]
  rw [hset, Finset.sum_insert hi_not, Finset.sum_biUnion hdisj]

/-- Summing over all children of all nodes hits every non-root node exactly once. -/
lemma sum_children_eq_sum_erase {M : Type*} [AddCommMonoid M] (f : Fin d.N → M) :
    ∑ i : Fin d.N, ∑ c ∈ d.children i, f c = ∑ c ∈ Finset.univ.erase d.root, f c := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin d.N)) : Set (Fin d.N))
      d.children := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.2.symm.trans hc₂.2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, children, Finset.mem_filter,
    Finset.mem_erase, and_true]
  exact ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦ ⟨d.parent c, hc, rfl⟩⟩

/-- Cumulative smooth subtree weight $\tilde\eta_i(y) = \sum_{j \in \mathrm{desc}(i)} \eta_j(y)$. -/
def treeWeight (i : Fin d.N) (y : Euclid3) : ℝ :=
  ∑ j ∈ d.descFinset i, d.η j y

/-- Pointwise evaluation of `treeWeight`. -/
lemma treeWeight_apply (i : Fin d.N) (y : Euclid3) :
    d.treeWeight i y = ∑ j ∈ d.descFinset i, d.η j y := rfl

/-- Smoothness of `treeWeight`. -/
lemma contDiff_treeWeight (i : Fin d.N) : ContDiff ℝ ∞ (d.treeWeight i) :=
  ContDiff.sum fun j _ ↦ d.hη_cd j

/-- Compact support of `treeWeight` inside $B(0, R_2 + 1)$. -/
lemma tsupport_treeWeight_subset (i : Fin d.N) :
    tsupport (d.treeWeight i) ⊆ ball 0 (R₂ + 1) := by
  have hsub : Function.support (d.treeWeight i) ⊆ ⋃ j ∈ d.descFinset i, tsupport (d.η j) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    exact Finset.sum_eq_zero fun j hj ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion₂.mpr ⟨j, hj, hm⟩)
  have hclosed : IsClosed (⋃ j ∈ d.descFinset i, tsupport (d.η j)) :=
    (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ isClosed_tsupport (d.η j)
  exact (closure_minimal hsub hclosed).trans (iUnion₂_subset fun j _ ↦ d.hη_supp j)

/-- Compact support of `treeWeight`. -/
lemma hasCompactSupport_treeWeight (i : Fin d.N) : HasCompactSupport (d.treeWeight i) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
    ((subset_tsupport _).trans ((d.tsupport_treeWeight_subset i).trans ball_subset_closedBall))

/-- Tree recursion for `treeWeight`. -/
lemma treeWeight_eq (i : Fin d.N) (y : Euclid3) :
    d.treeWeight i y = d.η i y + ∑ c ∈ d.children i, d.treeWeight c y :=
  d.sum_descFinset i fun j ↦ d.η j y

/-- Root `treeWeight` equals the full partition sum $\sum_j \eta_j(y)$. -/
lemma treeWeight_root (y : Euclid3) : d.treeWeight d.root y = ∑ j : Fin d.N, d.η j y := by
  simp [treeWeight, d.descFinset_root]

/-- Subtree flux functional $F_i(h) = \int_{\mathbb{R}^3} \tilde\eta_i(y)\,h(y)\,dy$. -/
def treeFlux (i : Fin d.N) (h : Euclid3 → ℂ) : ℂ :=
  ∫ y : Euclid3, (d.treeWeight i y : ℂ) * h y

/-- Definitional unfolding of `treeFlux`. -/
lemma treeFlux_def (i : Fin d.N) (h : Euclid3 → ℂ) :
    d.treeFlux i h = ∫ y : Euclid3, (d.treeWeight i y : ℂ) * h y := rfl

/-- The subtree flux of the zero function vanishes. -/
@[simp] lemma treeFlux_zero (i : Fin d.N) : d.treeFlux i 0 = 0 := by
  simp [treeFlux]

/-- Linearity of `treeFlux` on continuous functions. -/
lemma treeFlux_linear (i : Fin d.N) (c₁ c₂ : ℂ) {h₁ h₂ : Euclid3 → ℂ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    d.treeFlux i (c₁ • h₁ + c₂ • h₂) = c₁ * d.treeFlux i h₁ + c₂ * d.treeFlux i h₂ := by
  have hint : ∀ h : Euclid3 → ℂ, Continuous h →
      Integrable (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ) * h y) volume := fun h hh ↦
    ((Complex.continuous_ofReal.comp (d.contDiff_treeWeight i).continuous).mul hh)
      |>.integrable_of_hasCompactSupport
        (((d.hasCompactSupport_treeWeight i).comp_left Complex.ofReal_zero).mul_right)
  have heq : (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ) * (c₁ • h₁ + c₂ • h₂) y) =
      fun y ↦ c₁ * ((d.treeWeight i y : ℂ) * h₁ y) + c₂ * ((d.treeWeight i y : ℂ) * h₂ y) := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [treeFlux, heq, integral_add ((hint h₁ hh₁).const_mul c₁) ((hint h₂ hh₂).const_mul c₂),
    integral_const_mul, integral_const_mul]
  rfl

/-- Tree-flow decomposition piece $h_i$ associated with sector $U_i$. -/
def decomp (i : Fin d.N) (h : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  (d.η i x : ℂ) * h x - (if i = d.root then 0 else d.treeFlux i h * (d.φ i x : ℂ)) +
    ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ)

/-- Pointwise evaluation of `decomp`. -/
lemma decomp_apply (i : Fin d.N) (h : Euclid3 → ℂ) (x : Euclid3) :
    d.decomp i h x =
      (d.η i x : ℂ) * h x - (if i = d.root then 0 else d.treeFlux i h * (d.φ i x : ℂ)) +
        ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ) := rfl

/-- The tree-flow decomposition of the zero function vanishes. -/
@[simp] lemma decomp_zero (i : Fin d.N) : d.decomp i 0 = 0 := by
  ext x; simp [decomp]

/-- Pointwise sum identity $\sum_i (\mathrm{decomp}\,i\,h)(x) = (\sum_i \eta_i(x))\,h(x)$. -/
lemma sum_decomp (h : Euclid3 → ℂ) (x : Euclid3) :
    ∑ i : Fin d.N, d.decomp i h x = ((∑ i : Fin d.N, d.η i x : ℝ) : ℂ) * h x := by
  have h1 : ∑ i : Fin d.N, (if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ)) =
      ∑ c ∈ Finset.univ.erase d.root, d.treeFlux c h * (d.φ c x : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.root)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.ne_of_mem_erase hc)
  have h2 : ∑ i : Fin d.N, ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ) =
      ∑ c ∈ Finset.univ.erase d.root, d.treeFlux c h * (d.φ c x : ℂ) :=
    d.sum_children_eq_sum_erase fun c ↦ d.treeFlux c h * (d.φ c x : ℂ)
  simp only [decomp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, sub_add_cancel]
  rw [Complex.ofReal_sum, Finset.sum_mul]

/-- Smoothness of `decomp i h`. -/
lemma contDiff_decomp (i : Fin d.N) {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (d.decomp i h) := by
  have h1 : ContDiff ℝ ∞ (fun x : Euclid3 ↦ (d.η i x : ℂ) * h x) :=
    (Complex.ofRealCLM.contDiff.comp (d.hη_cd i)).mul hh
  have h2 : ContDiff ℝ ∞ (fun x : Euclid3 ↦
      if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ)) := by
    by_cases hi : i = d.root
    · simp only [hi, ↓reduceIte]; exact contDiff_const
    · simp only [hi, ↓reduceIte]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (d.hφ_cd i))
  have h3 : ContDiff ℝ ∞ (fun x : Euclid3 ↦
      ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ)) :=
    ContDiff.sum fun c _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (d.hφ_cd c))
  exact (h1.sub h2).add h3

/-- Support of each overlap bump `d.φ j` stays inside $B(0, R_2 + 1)$. -/
lemma tsupport_φ_subset_ball (j : Fin d.N) : tsupport (d.φ j) ⊆ ball 0 (R₂ + 1) := by
  by_cases hj : j = d.root
  · rw [hj, d.φ_root]; simp
  · exact (d.hφ_supp j hj).trans (inter_subset_left.trans
      ((d.hU_sub j).trans ((sphericalShell_subset_ball 3 R₁ R₂).trans
        (ball_subset_ball (by linarith)))))

/-- Support of `decomp i h` stays inside $B(0, R_2 + 1)$ for every function $h$. -/
lemma tsupport_decomp_subset_ball (i : Fin d.N) (h : Euclid3 → ℂ) :
    tsupport (d.decomp i h) ⊆ ball 0 (R₂ + 1) := by
  let K : Set Euclid3 :=
    tsupport (d.η i) ∪ tsupport (d.φ i) ∪ ⋃ c ∈ d.children i, tsupport (d.φ c)
  have hK_closed : IsClosed K :=
    ((isClosed_tsupport _).union (isClosed_tsupport _)).union
      ((Finset.finite_toSet _).isClosed_biUnion fun c _ ↦ isClosed_tsupport _)
  have hK_sub : K ⊆ ball 0 (R₂ + 1) :=
    union_subset (union_subset (d.hη_supp i) (d.tsupport_φ_subset_ball i))
      (iUnion₂_subset fun c _ ↦ d.tsupport_φ_subset_ball c)
  have hsupp : Function.support (d.decomp i h) ⊆ K := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxK
    apply hx
    have hη0 : d.η i x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (Or.inl (Or.inl hm))
    have hφi0 : d.φ i x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (Or.inl (Or.inr hm))
    have hφc0 : ∀ c ∈ d.children i, d.φ c x = 0 := fun c hc ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (Or.inr (mem_iUnion₂.mpr ⟨c, hc, hm⟩))
    simp only [decomp, hη0, Complex.ofReal_zero, zero_mul, hφi0, mul_zero, ite_self, sub_zero,
      zero_add]
    exact Finset.sum_eq_zero fun c hc ↦ by simp [hφc0 c hc]
  exact (closure_minimal hsupp hK_closed).trans hK_sub

/-- Compact support of `decomp i h`. -/
lemma hasCompactSupport_decomp (i : Fin d.N) (h : Euclid3 → ℂ) :
    HasCompactSupport (d.decomp i h) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
    ((subset_tsupport _).trans ((d.tsupport_decomp_subset_ball i h).trans ball_subset_closedBall))

/-- When `tsupport h ⊆ sphericalShell 3 R₁ R₂`, each `decomp i h` has topological support inside
its sector $U_i$. -/
lemma tsupport_decomp_subset_sector (i : Fin d.N) {h : Euclid3 → ℂ}
    (hhA : tsupport h ⊆ sphericalShell 3 R₁ R₂) :
    tsupport (d.decomp i h) ⊆ d.U i := by
  let K : Set Euclid3 :=
    (tsupport (d.η i) ∩ tsupport h) ∪ (if i = d.root then ∅ else tsupport (d.φ i)) ∪
      ⋃ c ∈ d.children i, tsupport (d.φ c)
  have hK_closed : IsClosed K := by
    refine (((isClosed_tsupport _).inter (isClosed_tsupport _)).union ?_).union
      ((Finset.finite_toSet _).isClosed_biUnion fun c _ ↦ isClosed_tsupport _)
    split_ifs
    · exact isClosed_empty
    · exact isClosed_tsupport _
  have hK_sub : K ⊆ d.U i := by
    refine union_subset (union_subset ?_ ?_) (iUnion₂_subset fun c hc ↦ ?_)
    · exact (inter_subset_inter_right _ hhA).trans (d.hη_sector i)
    · split_ifs with hi
      · exact empty_subset _
      · exact (d.hφ_supp i hi).trans inter_subset_left
    · simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact (d.hφ_supp c hc.1).trans (by rw [hc.2]; exact inter_subset_right)
  have hsupp : Function.support (d.decomp i h) ⊆ K := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxK
    apply hx
    have h1 : (d.η i x : ℂ) * h x = 0 := by
      by_contra hne
      have hm1 : x ∈ tsupport (d.η i) := subset_tsupport _ fun h0 ↦ hne (by simp [h0])
      have hm2 : x ∈ tsupport h := subset_tsupport _ fun h0 ↦ hne (by simp [h0])
      exact hxK (Or.inl (Or.inl ⟨hm1, hm2⟩))
    have h2 : (if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ)) = 0 := by
      by_cases hi : i = d.root
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hφ0 : d.φ i x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hxK (Or.inl (Or.inr (by simp [hi, hm])))
        simp [hφ0]
    have h3 : ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hφ0 : d.φ c x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hxK (Or.inr (mem_iUnion₂.mpr ⟨c, hc, hm⟩))
        simp [hφ0]
    simp [decomp, h1, h2, h3]
  exact (closure_minimal hsupp hK_closed).trans hK_sub

/-- Linearity of `decomp i` on continuous functions. -/
lemma decomp_linear (i : Fin d.N) (c₁ c₂ : ℂ) {h₁ h₂ : Euclid3 → ℂ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    d.decomp i (c₁ • h₁ + c₂ • h₂) = c₁ • d.decomp i h₁ + c₂ • d.decomp i h₂ := by
  ext x
  simp only [decomp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d.treeFlux_linear _ c₁ c₂ hh₁ hh₂]
  by_cases hi : i = d.root
  · simp only [hi, ↓reduceIte, sub_zero, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring
  · simp only [hi, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- Zero-mean preservation of every decomposition piece `decomp i h` when $h \in C_c(A)$ has zero
mean on $A$. -/
lemma integral_decomp_eq_zero (i : Fin d.N) {h : Euclid3 → ℂ} (hh : Continuous h)
    (hhA : tsupport h ⊆ sphericalShell 3 R₁ R₂)
    (hmean : IsZeroMeanOn (sphericalShell 3 R₁ R₂) h) :
    ∫ x : Euclid3, d.decomp i h x = 0 := by
  have hη_int : ∀ j : Fin d.N,
      Integrable (fun x : Euclid3 ↦ (d.η j x : ℂ) * h x) volume := fun j ↦
    ((Complex.continuous_ofReal.comp (d.hη_cd j).continuous).mul hh)
      |>.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
          ((subset_tsupport _).trans ((d.hη_supp j).trans ball_subset_closedBall))
          |>.comp_left Complex.ofReal_zero).mul_right)
  have htw_int : ∀ j : Fin d.N,
      Integrable (fun x : Euclid3 ↦ (d.treeWeight j x : ℂ) * h x) volume := fun j ↦
    ((Complex.continuous_ofReal.comp (d.contDiff_treeWeight j).continuous).mul hh)
      |>.integrable_of_hasCompactSupport
        (((d.hasCompactSupport_treeWeight j).comp_left Complex.ofReal_zero).mul_right)
  have hφ_int_able : ∀ j : Fin d.N, Integrable (fun x : Euclid3 ↦ (d.φ j x : ℂ)) volume := fun j ↦
    (Complex.continuous_ofReal.comp (d.hφ_cd j).continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
        ((subset_tsupport _).trans ((d.tsupport_φ_subset_ball j).trans ball_subset_closedBall)))
        |>.comp_left Complex.ofReal_zero)
  have hflux_rec : d.treeFlux i h =
      (∫ x : Euclid3, (d.η i x : ℂ) * h x) + ∑ c ∈ d.children i, d.treeFlux c h := by
    have heq : (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ) * h y) =
        fun y ↦ (d.η i y : ℂ) * h y + ∑ c ∈ d.children i, (d.treeWeight c y : ℂ) * h y := by
      ext y; rw [d.treeWeight_eq i y, Complex.ofReal_add, Complex.ofReal_sum, add_mul,
        Finset.sum_mul]
    rw [treeFlux, heq,
      integral_add (hη_int i) (integrable_finsetSum _ fun c _ ↦ htw_int c),
      integral_finsetSum _ fun c _ ↦ htw_int c]
    rfl
  have hflux_root : d.treeFlux d.root h = 0 := by
    have heq : ∫ y : Euclid3, (d.treeWeight d.root y : ℂ) * h y =
        ∫ y in sphericalShell 3 R₁ R₂, h y := by
      rw [← integral_indicator (isOpen_sphericalShell 3 R₁ R₂).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ sphericalShell 3 R₁ R₂
      · rw [indicator_of_mem hy]
        dsimp only
        rw [d.treeWeight_root, d.hη_sum y hy, Complex.ofReal_one, one_mul]
      · rw [indicator_of_notMem hy]
        have hh0 : h y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hhA hm)
        simp [hh0]
    rw [treeFlux, heq, (isZeroMeanOn_iff.mp hmean).2]
  have hmid_int : Integrable (fun x : Euclid3 ↦
      if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ)) volume := by
    by_cases hi : i = d.root
    · simp only [hi, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [hi, ↓reduceIte]; exact (hφ_int_able i).const_mul _
  have hsum_int : Integrable (fun x : Euclid3 ↦
      ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ)) volume :=
    integrable_finsetSum _ fun c _ ↦ (hφ_int_able c).const_mul _
  have hφ_cint : ∀ j : Fin d.N, j ≠ d.root → ∫ x : Euclid3, (d.φ j x : ℂ) = 1 := fun j hj ↦ by
    rw [integral_complex_ofReal, d.hφ_int j hj, Complex.ofReal_one]
  calc ∫ x : Euclid3, d.decomp i h x
      = (∫ x : Euclid3, (d.η i x : ℂ) * h x) -
          (∫ x : Euclid3, if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ)) +
          ∫ x : Euclid3, ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ) := by
        simp only [decomp]
        rw [integral_add (f := fun x ↦ (d.η i x : ℂ) * h x -
            if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ))
            (g := fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ))
            ((hη_int i).sub hmid_int) hsum_int,
          integral_sub (hη_int i) hmid_int]
    _ = (∫ x : Euclid3, (d.η i x : ℂ) * h x) - (if i = d.root then 0 else d.treeFlux i h) +
          ∑ c ∈ d.children i, d.treeFlux c h := by
        congr 1
        · congr 1
          by_cases hi : i = d.root
          · simp [hi]
          · simp only [hi, ↓reduceIte, integral_const_mul, hφ_cint i hi, mul_one]
        · rw [integral_finsetSum _ fun c _ ↦ (hφ_int_able c).const_mul _]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hc_ne : c ≠ d.root := (Finset.mem_filter.mp hc).2.1
          rw [integral_const_mul, hφ_cint c hc_ne, mul_one]
    _ = 0 := by
        by_cases hi : i = d.root
        · subst hi
          simp only [↓reduceIte, sub_zero]
          rw [← hflux_rec, hflux_root]
        · simp only [hi, ↓reduceIte]
          linear_combination -hflux_rec


/-- Compact support of each star-center bump `d.bump i`. -/
lemma hasCompactSupport_bump (i : Fin d.N) : HasCompactSupport (d.bump i) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
    ((subset_tsupport _).trans ((d.hbump_supp i).trans ((d.hB_sub i).trans
      ((d.hU_sub i).trans ((sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall)))))

/-- Support of each star-center bump `d.bump i` lies inside $B(0, R_2 + 1)$. -/
lemma tsupport_bump_subset_ball (i : Fin d.N) :
    tsupport (d.bump i) ⊆ ball 0 (R₂ + 1) :=
  (d.hbump_supp i).trans ((d.hB_sub i).trans ((d.hU_sub i).trans
    ((sphericalShell_subset_ball 3 R₁ R₂).trans (ball_subset_ball (by linarith)))))

end AnnularStarCover

end TauCeti.PDE
