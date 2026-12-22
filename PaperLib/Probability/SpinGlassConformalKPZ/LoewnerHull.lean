module

public import PaperLib.Probability.SpinGlassConformalKPZ.ChordalLoewner
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Compact $\mathbb{H}$-Hulls, Forward Chordal Loewner Chains, and $\mathrm{SLE}_\kappa$ Invariance

Foundations (under standard Lean axioms) of compact $\mathbb{H}$-hulls, half-plane capacity, forward
chordal Loewner
chains, Brownian diffusive scaling, $\mathrm{Aut}(\mathbb{H})$ rigidity, and conformal
well-posedness and fractal transport for chordal $\mathrm{SLE}_\kappa$.

## Main declarations

* **Compact $\mathbb{H}$-hulls & capacity**: `hullComplement`, `atInftyHullComplement`,
  `upperHalfUnitDisk`, `IsCompactHHull`, `IsClosedCompactHHull`, `HasHydrodynamicNormalization`,
  `hcap`, `dilateHull`, `hcap_empty`, `hcap_dilateHull`.
* **Forward Loewner ODE & hulls**: `SatisfiesForwardLoewnerODE`, `chordalMinGap`,
  `chordalExplosionTime`, `chordalLoewnerHull`, `SurvivesForwardLoewnerODE`,
  `intrinsicChordalExplosionTime`, `intrinsicChordalHull`, `sleHullProcess`,
  `IsChordalLoewnerChainOn`, `IsChordalLoewnerChain`, `eqOn_of_satisfiesForwardLoewnerODE`.
* **Brownian & $\mathrm{SLE}_\kappa$ scaling**: `IsBrownianReal.aemeasurable_path`,
  `IsBrownianReal.identDistrib_path`, `identDistrib_brownianScale_nnreal`,
  `identDistrib_sleDrivingProcess_scale`, `identDistrib_sleHullProcess_scale`.
* **Chordal domains & fractal transport**: `IsHAutomorphismFixingZeroInfty`,
  `existsUnique_pos_mul_of_isHAutomorphismFixingZeroInfty`, `IsChordalDomain`,
  `IsChordalConformalMap`, `existsUnique_pos_mul_of_isChordalConformalMap`,
  `transportedSLEHullProcess`, `sle_conformalDomain_wellPosedness`,
  `unitDisc_sle_conformalDomain_wellPosedness`, `IsChordalConformalMap.dimH_image_eq`,
  `IsChordalConformalMap.volume_image_eq_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Metric Set Topology
open ProbabilityTheory.BrownianReal
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open Function (invFunOn)
open scoped ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Private polar and Cayley helpers -/

section PrivateHelpers

private lemma norm_ofReal_mul_I {y : ℝ} (hy : 0 < y) : ‖(y : ℂ) * I‖ = y := by
  simp [abs_of_pos hy]

private lemma ofReal_mul_I_mem_upperHalfPlaneSet {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * I ∈ upperHalfPlaneSet := by change 0 < ((y : ℂ) * I).im; simpa using hy

private lemma polar_mem_upperHalfPlane_and_norm_gt {R r θ : ℝ} (hR : 0 ≤ R) (hr : R < r)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).im ∧
      R < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := by
  have hr_pos : 0 < r := hR.trans_lt hr
  refine ⟨?_, by rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    Complex.norm_exp_ofReal_mul_I, mul_one]⟩
  simpa [Complex.exp_mul_I, Complex.sin_ofReal_re] using
    mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.arg z ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h0 ↦ by
    linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2], Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private lemma isConnected_upperHalfPlane_norm_gt {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {w : ℂ | 0 < w.im ∧ R < ‖w‖} := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  rw [show {w : ℂ | 0 < w.im ∧ R < ‖w‖} = f '' (Ioi R ×ˢ Ioo (0 : ℝ) Real.pi) by
    ext w; simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq, f]
    exact ⟨fun ⟨him, hn⟩ ↦ ⟨(‖w‖, Complex.arg w), ⟨hn, arg_mem_Ioo_of_im_pos him⟩,
      Complex.norm_mul_exp_arg_mul_I w⟩,
      fun ⟨⟨r, θ⟩, ⟨hr, hθ⟩, h⟩ ↦ h ▸ polar_mem_upperHalfPlane_and_norm_gt hR hr hθ⟩]
  exact (isConnected_Ioi.prod (isConnected_Ioo Real.pi_pos)).image f
    (by fun_prop : Continuous f).continuousOn

private lemma cayley_mobius_affine_alg {u c cb z : ℂ} (huc : u * (1 - c) = 1 - cb)
    (hu : u + cb ≠ 0) (hzI : z + I ≠ 0) (hd : 1 - cb * ((z - I) / (z + I)) ≠ 0) :
    let Fw := u * (((z - I) / (z + I) - c) / (1 - cb * ((z - I) / (z + I))))
    I * (1 + Fw) / (1 - Fw) =
      ((1 - cb) / (u + cb)) * z + I * (1 - u * c - u + cb) / (2 * (u + cb)) := by
  intro Fw; set w : ℂ := (z - I) / (z + I) with hw_def
  have h1w : 1 - w = 2 * I / (z + I) := by rw [hw_def]; field_simp [hzI]; ring
  have hsub : 1 - Fw = (u + cb) * (1 - w) / (1 - cb * w) := by
    change 1 - u * ((w - c) / (1 - cb * w)) = _
    rw [mul_div_assoc', one_sub_div hd]; congr 1; linear_combination -huc
  have hadd : 1 + Fw = ((1 - u * c) + (u - cb) * w) / (1 - cb * w) := by
    change 1 + u * ((w - c) / (1 - cb * w)) = _
    rw [mul_div_assoc', one_add_div hd]; congr 1; ring
  rw [hadd, hsub, mul_div_assoc, div_div_div_cancel_right₀ hd, h1w, hw_def]
  field_simp [hzI, hu, mul_ne_zero two_ne_zero I_ne_zero]; linear_combination z * huc

private lemma tendsto_nat_mul_I_atInftyH :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ) * I) atTop
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  rw [tendsto_inf, ← comap_norm_atTop, tendsto_comap_iff, tendsto_principal]
  refine ⟨?_, Eventually.of_forall fun n ↦ ofReal_mul_I_mem_upperHalfPlaneSet (by positivity)⟩
  exact (funext fun n : ℕ ↦ norm_ofReal_mul_I (y := (n : ℝ) + 1) (by positivity) :
    (norm ∘ fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ) * I) = fun n : ℕ ↦ (n : ℝ) + 1) ▸
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private def IsHAut (α β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ α upperHalfPlaneSet ∧ DifferentiableOn ℂ β upperHalfPlaneSet ∧
    MapsTo α upperHalfPlaneSet upperHalfPlaneSet ∧ MapsTo β upperHalfPlaneSet upperHalfPlaneSet ∧
    EqOn (β ∘ α) id upperHalfPlaneSet ∧ EqOn (α ∘ β) id upperHalfPlaneSet

private lemma exists_discAut_conj_cayley {α β : ℂ → ℂ} (h : IsHAut α β) :
    ∃ (u : Circle) (c : Complex.UnitDisc), ∀ z ∈ upperHalfPlaneSet,
      (α z - I) / (α z + I) = (u : ℂ) * (((z - I) / (z + I) - (c : ℂ)) /
        (1 - conj (c : ℂ) * ((z - I) / (z + I)))) := by
  rcases h with ⟨hdα, hdβ, hmα, hmβ, hl, hr⟩
  let C : ℂ → ℂ := fun z ↦ (z - I) / (z + I); let K : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  have hCH := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hKb := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
  have hCd : DifferentiableOn ℂ C upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hz : 0 < _) ↦ hz.le
  have hKd : DifferentiableOn ℂ K (ball (0 : ℂ) 1) := fun w hw ↦
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      (by rintro rfl; simp at hw)).differentiableAt.differentiableWithinAt
  have hCK : ∀ w ∈ ball (0 : ℂ) 1, C (K w) = w := fun w hw ↦ by
    dsimp only [C, K]; field_simp [sub_ne_zero.mpr (by rintro rfl; simp at hw : (1 : ℂ) ≠ w)]; ring
  have hKC : ∀ z ∈ upperHalfPlaneSet, K (C z) = z := fun z (hz : 0 < z.im) ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)
  obtain ⟨u, c, _, hform⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hCd.comp (hdα.comp hKd hKb.mapsTo) fun _ hw ↦ hmα (hKb.mapsTo hw))
    (hCd.comp (hdβ.comp hKd hKb.mapsTo) fun _ hw ↦ hmβ (hKb.mapsTo hw))
    (fun _ hw ↦ hCH.mapsTo (hmα (hKb.mapsTo hw))) (fun _ hw ↦ hCH.mapsTo (hmβ (hKb.mapsTo hw)))
    (fun w hw ↦ by dsimp only [Function.comp_apply]; rw [hKC _ (hmα (hKb.mapsTo hw)),
      show β (α (K w)) = K w from hl (hKb.mapsTo hw), hCK w hw])
    (fun w hw ↦ by dsimp only [Function.comp_apply]; rw [hKC _ (hmβ (hKb.mapsTo hw)),
      show α (β (K w)) = K w from hr (hKb.mapsTo hw), hCK w hw])
  refine ⟨u, c, fun z hz ↦ ?_⟩
  have h := hform (Complex.UnitDisc.mk (C z) (mem_ball_zero_iff.mp (hCH.mapsTo hz)))
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at h
  simpa only [Function.comp_apply, hKC z hz] using h

private lemma exists_affine_of_aut_upperHalfPlane_cobounded {α β : ℂ → ℂ} (h : IsHAut α β)
    (hinf : Tendsto α (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ)) :
    ∃ (r b : ℂ), ∀ z ∈ upperHalfPlaneSet, α z = r * z + b := by
  obtain ⟨u, c, hF_cay⟩ := exists_discAut_conj_cayley h
  let F : ℂ → ℂ := fun w ↦ (u : ℂ) * ((w - (c : ℂ)) / (1 - conj (c : ℂ) * w))
  have hden_ne : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - conj (c : ℂ) * w ≠ 0 := fun w hw h0 ↦ by
    have h1 : ‖(c : ℂ)‖ * ‖w‖ = 1 := by
      simpa [norm_mul, Complex.norm_conj] using congrArg norm (sub_eq_zero.mp h0).symm
    nlinarith [c.norm_lt_one, norm_nonneg w, norm_nonneg (c : ℂ)]
  have hF1 : F 1 = 1 := tendsto_nhds_unique
    ((((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (hden_ne 1 (by simp))) : ContinuousAt F 1).tendsto.comp
      (TauCeti.tendsto_sub_I_div_add_I_cobounded.comp
        (tendsto_nat_mul_I_atInftyH.mono_right inf_le_left)))).congr fun n ↦
          (hF_cay _ (ofReal_mul_I_mem_upperHalfPlaneSet (by positivity))).symm)
    (TauCeti.tendsto_sub_I_div_add_I_cobounded.comp (hinf.comp tendsto_nat_mul_I_atInftyH))
  have huc : (u : ℂ) * (1 - (c : ℂ)) = 1 - conj (c : ℂ) := by
    dsimp only [F] at hF1; rw [mul_div_assoc', div_eq_iff (hden_ne 1 (by simp))] at hF1
    simpa using hF1
  have hu_ne : (u : ℂ) + conj (c : ℂ) ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [Complex.norm_conj, norm_neg, Circle.norm_coe] at hnorm; exact c.norm_lt_one.ne hnorm
  refine ⟨(1 - conj (c : ℂ)) / ((u : ℂ) + conj (c : ℂ)),
    I * (1 - (u : ℂ) * (c : ℂ) - (u : ℂ) + conj (c : ℂ)) / (2 * ((u : ℂ) + conj (c : ℂ))),
    fun z hz ↦ ?_⟩
  rw [← TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (h.2.2.1 hz))), hF_cay z hz]
  exact cayley_mobius_affine_alg huc hu_ne (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
    (hden_ne _ (mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)).le)

private lemma eqOn_id_of_aut_upperHalfPlane_tendsto_sub_id {α β : ℂ → ℂ} (h : IsHAut α β)
    (hsub : Tendsto (fun z : ℂ ↦ α z - z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) :
    EqOn α id upperHalfPlaneSet := by
  have hinf : Tendsto α (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ) := by
    rw [← comap_norm_atTop, tendsto_comap_iff, Filter.tendsto_atTop]; intro M
    have h1 := Metric.tendsto_nhds.mp hsub 1 zero_lt_one; rw [← comap_norm_atTop] at h1
    filter_upwards [h1, ((eventually_ge_atTop (M + 1)).comap norm).filter_mono inf_le_left]
      with z hz1 hz2
    have htri := norm_le_norm_sub_add z (α z); rw [norm_sub_rev] at htri
    dsimp only [Function.comp_apply]
    linarith [show ‖α z - z‖ < 1 by simpa [dist_eq_norm] using hz1]
  obtain ⟨r, b, haff⟩ := exists_affine_of_aut_upperHalfPlane_cobounded h hinf
  let Zn : ℕ → ℂ := fun n ↦ (((n : ℝ) + 1 : ℝ) : ℂ) * I
  have hsub_n : Tendsto (fun n ↦ (r - 1) * Zn n + b) atTop (𝓝 0) :=
    (hsub.comp tendsto_nat_mul_I_atInftyH).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [haff _ (ofReal_mul_I_mem_upperHalfPlaneSet (by positivity))]; ring
  have hZn_inv : Tendsto (fun n ↦ (Zn n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_nat_mul_I_atInftyH.mono_right inf_le_left)
  have hr1 : r = 1 := sub_eq_zero.mp (tendsto_nhds_unique
    ((by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hZn_inv) :
      Tendsto (fun n ↦ (r - 1) + b * (Zn n)⁻¹) atTop (𝓝 (r - 1))).congr fun n ↦ by
        have hne : Zn n ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) I_ne_zero
        field_simp [hne])
    (by simpa using hsub_n.mul hZn_inv :
      Tendsto (fun n ↦ ((r - 1) * Zn n + b) * (Zn n)⁻¹) atTop (𝓝 0)))
  have hb0 : b = 0 := by simpa [hr1] using hsub_n
  intro z hz; rw [haff z hz, hr1, hb0, one_mul, add_zero, id_eq]

end PrivateHelpers

/-! ### Compact $\mathbb{H}$-hulls, hydrodynamic normalization, and half-plane capacity -/

section HullsAndCapacity

/-- Upper half-plane complement $\mathbb{H} \setminus K$ of a subset $K \subseteq \mathbb{C}$. -/
def hullComplement (K : Set ℂ) : Set ℂ := upperHalfPlaneSet \ K

theorem hullComplement_def (K : Set ℂ) : hullComplement K = upperHalfPlaneSet \ K := rfl

@[simp, grind =]
theorem mem_hullComplement_iff (K : Set ℂ) (z : ℂ) : z ∈ hullComplement K ↔ 0 < z.im ∧ z ∉ K :=
  Iff.rfl

@[simp, grind =]
theorem hullComplement_empty : hullComplement ∅ = upperHalfPlaneSet := by
  ext z; simp [hullComplement_def]

/-- Filter of points tending to infinity within $\mathbb{H} \setminus K$. -/
def atInftyHullComplement (K : Set ℂ) : Filter ℂ := cobounded ℂ ⊓ 𝓟 (hullComplement K)

theorem atInftyHullComplement_def (K : Set ℂ) :
    atInftyHullComplement K = cobounded ℂ ⊓ 𝓟 (hullComplement K) := rfl

/-- For any bounded hull $K \subseteq \mathbb{C}$, `atInftyHullComplement K` is `NeBot`. -/
theorem atInftyHullComplement_neBot_of_isBounded {K : Set ℂ} (hK : IsBounded K) :
    (atInftyHullComplement K).NeBot := by
  obtain ⟨R, hR⟩ := hK.subset_ball (0 : ℂ)
  rw [atInftyHullComplement_def, ← comap_norm_atTop, inf_principal_neBot_iff]; intro U hU
  obtain ⟨S, hS, hSU⟩ := mem_comap.mp hU; obtain ⟨M, hM⟩ := mem_atTop_sets.mp hS
  set y : ℝ := max (max R M) 0 + 1; have hy : 0 < y := by positivity
  have hny : ‖(y : ℂ) * I‖ = y := norm_ofReal_mul_I hy
  refine ⟨(y : ℂ) * I, hSU (hM _ (by
    rw [hny]; linarith [le_max_right R M, le_max_left (max R M) 0])),
    ofReal_mul_I_mem_upperHalfPlaneSet hy, fun hk ↦ ?_⟩
  linarith [mem_ball_zero_iff.mp (hR hk), le_max_left R M, le_max_left (max R M) 0]

/-- The open upper half of the closed unit disk $\{z \in \mathbb{H} : \lVert z \rVert \le 1\}$. -/
def upperHalfUnitDisk : Set ℂ := {z : ℂ | 0 < z.im ∧ ‖z‖ ≤ 1}

theorem upperHalfUnitDisk_def : upperHalfUnitDisk = {z : ℂ | 0 < z.im ∧ ‖z‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_upperHalfUnitDisk_iff (z : ℂ) : z ∈ upperHalfUnitDisk ↔ 0 < z.im ∧ ‖z‖ ≤ 1 := Iff.rfl

/-- The upper unit half-disk is nonempty (containing $i$). -/
theorem nonempty_upperHalfUnitDisk : upperHalfUnitDisk.Nonempty := ⟨I, by simp⟩

/-- Compact $\mathbb{H}$-hull $K \subseteq \mathbb{H}$ with simply connected complement. -/
def IsCompactHHull (K : Set ℂ) : Prop :=
  K ⊆ upperHalfPlaneSet ∧ IsBounded K ∧
    closure K ∩ upperHalfPlaneSet = K ∧ SimplyConnectedSpace (hullComplement K)

@[simp, grind =]
theorem isCompactHHull_iff (K : Set ℂ) :
    IsCompactHHull K ↔ K ⊆ upperHalfPlaneSet ∧ IsBounded K ∧
      closure K ∩ upperHalfPlaneSet = K ∧ SimplyConnectedSpace (hullComplement K) := Iff.rfl

/-- Every compact $\mathbb{H}$-hull has an open complement $\mathbb{H} \setminus K$. -/
theorem IsCompactHHull.isOpen_hullComplement {K : Set ℂ} (hK : IsCompactHHull K) :
    IsOpen (hullComplement K) := by
  have heq : hullComplement K = upperHalfPlaneSet ∩ (closure K)ᶜ := by
    ext z; simp only [mem_hullComplement_iff, mem_inter_iff, mem_compl_iff, upperHalfPlaneSet,
      mem_ofPred_eq]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun hcl ↦ h (hK.2.2.1 ▸ ⟨hcl, hz⟩)⟩,
      fun ⟨hz, h⟩ ↦ ⟨hz, fun hk ↦ h (subset_closure hk)⟩⟩
  rw [heq]; exact isOpen_upperHalfPlaneSet.inter isClosed_closure.isOpen_compl

/-- The empty set is a compact $\mathbb{H}$-hull. -/
theorem isCompactHHull_empty : IsCompactHHull ∅ := by
  have hsc : SimplyConnectedSpace (hullComplement ∅) := by
    rw [hullComplement_empty]
    have hconv : Convex ℝ upperHalfPlaneSet := by
      intro x (hx : 0 < x.im) y (hy : 0 < y.im) a b ha hb hab; change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    have _ := hconv.contractibleSpace ⟨I, by simp [upperHalfPlaneSet]⟩
    exact SimplyConnectedSpace.ofContractible _
  exact ⟨empty_subset _, isBounded_empty, by simp, hsc⟩

/-- The upper half of the unit disk is a nonempty compact $\mathbb{H}$-hull. -/
theorem isCompactHHull_upperHalfUnitDisk : IsCompactHHull upperHalfUnitDisk := by
  have hsub : upperHalfUnitDisk ⊆ upperHalfPlaneSet := fun _ hz ↦ hz.1
  have hcl : closure upperHalfUnitDisk ∩ upperHalfPlaneSet = upperHalfUnitDisk :=
    Subset.antisymm (fun _ ⟨hclz, hzH⟩ ↦ ⟨hzH, mem_closedBall_zero_iff.mp
      ((isClosed_closedBall.closure_subset_iff.mpr fun _ (hw : _ ∈ upperHalfUnitDisk) ↦
        mem_closedBall_zero_iff.mpr hw.2) hclz)⟩) (subset_inter subset_closure hsub)
  have hcomp : ∀ z : ℂ, z ∈ hullComplement upperHalfUnitDisk ↔ 0 < z.im ∧ 1 < ‖z‖ := fun z ↦ by
    simp only [mem_hullComplement_iff, mem_upperHalfUnitDisk_iff, not_and, not_le]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, h hz⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun _ ↦ h⟩⟩
  have hsc : SimplyConnectedSpace (hullComplement upperHalfUnitDisk) := by
    have _ := (convex_Ioi (1 : ℝ)).contractibleSpace ⟨2, by norm_num⟩
    have _ := (convex_Ioo (0 : ℝ) Real.pi).contractibleSpace
      ⟨Real.pi / 2, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have _ : SimplyConnectedSpace (Ioi (1 : ℝ) × Ioo (0 : ℝ) Real.pi) :=
      SimplyConnectedSpace.ofContractible _
    have harg : Continuous (Complex.arg ∘ (Subtype.val : hullComplement upperHalfUnitDisk → ℂ)) :=
      continuous_iff_continuousAt.mpr fun ⟨z, hz⟩ ↦
        (Complex.continuousAt_arg (Or.inr ((hcomp z).mp hz).1.ne')).comp
          continuous_subtypeVal.continuousAt
    let e : (Ioi (1 : ℝ) × Ioo (0 : ℝ) Real.pi) ≃ₜ hullComplement upperHalfUnitDisk :=
      { toFun := fun p ↦ ⟨(p.1.val : ℂ) * Complex.exp ((p.2.val : ℂ) * I),
          (hcomp _).mpr (polar_mem_upperHalfPlane_and_norm_gt zero_le_one p.1.property
              p.2.property)⟩
        invFun := fun z ↦ (⟨‖z.val‖, ((hcomp z.val).mp z.property).2⟩,
          ⟨Complex.arg z.val, arg_mem_Ioo_of_im_pos ((hcomp z.val).mp z.property).1⟩)
        left_inv := fun ⟨⟨r, hr⟩, ⟨θ, hθ⟩⟩ ↦ by
          have hr_pos : 0 < r := zero_lt_one.trans hr; ext
          · simp [abs_of_pos hr_pos]
          · change Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = θ
            rw [Complex.arg_ofReal_mul hr_pos, Complex.arg_exp_mul_I]
            exact (toIocMod_eq_self Real.two_pi_pos).mpr
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Complex.norm_mul_exp_arg_mul_I z)
        continuous_toFun := by fun_prop
        continuous_invFun := Continuous.prodMk (by fun_prop) (harg.subtype_mk _) }
    exact e.toHomotopyEquiv.symm.simplyConnectedSpace
  exact ⟨hsub, isBounded_closedBall.subset fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2, hcl, hsc⟩

/-- The full open upper half-plane is not a compact $\mathbb{H}$-hull because it is unbounded. -/
theorem not_isCompactHHull_upperHalfPlaneSet : ¬ IsCompactHHull upperHalfPlaneSet := by
  intro h; obtain ⟨R, hR⟩ := h.2.1.subset_ball (0 : ℂ)
  set y : ℝ := max R 0 + 1; have hy : 0 < y := by positivity
  have hlt : ‖(y : ℂ) * I‖ < R := mem_ball_zero_iff.mp (hR (ofReal_mul_I_mem_upperHalfPlaneSet hy))
  rw [norm_ofReal_mul_I hy] at hlt; linarith [le_max_left R 0]

/-- Positive non-vacuity witness for `IsCompactHHull`. -/
theorem exists_isCompactHHull_nonempty : ∃ K : Set ℂ, K.Nonempty ∧ IsCompactHHull K :=
  ⟨upperHalfUnitDisk, nonempty_upperHalfUnitDisk, isCompactHHull_upperHalfUnitDisk⟩

/-- Closed compact $\mathbb{H}$-hull $K \subseteq \overline{\mathbb{H}}$. -/
def IsClosedCompactHHull (K : Set ℂ) : Prop :=
  IsCompact K ∧ K ⊆ {z : ℂ | 0 ≤ z.im} ∧ K = closure (K ∩ upperHalfPlaneSet) ∧
    SimplyConnectedSpace (hullComplement K)

@[simp, grind =]
theorem isClosedCompactHHull_iff (K : Set ℂ) :
    IsClosedCompactHHull K ↔ IsCompact K ∧ K ⊆ {z : ℂ | 0 ≤ z.im} ∧
      K = closure (K ∩ upperHalfPlaneSet) ∧ SimplyConnectedSpace (hullComplement K) := Iff.rfl

/-- Every closed compact $\mathbb{H}$-hull is bounded. -/
theorem IsClosedCompactHHull.isBounded {K : Set ℂ} (hK : IsClosedCompactHHull K) : IsBounded K :=
  hK.1.isBounded

/-- Every closed compact $\mathbb{H}$-hull has an open complement $\mathbb{H} \setminus K$. -/
theorem IsClosedCompactHHull.isOpen_hullComplement {K : Set ℂ} (hK : IsClosedCompactHHull K) :
    IsOpen (hullComplement K) := isOpen_upperHalfPlaneSet.inter hK.1.isClosed.isOpen_compl

/-- Restricting a closed compact $\mathbb{H}$-hull to $\mathbb{H}$ gives a compact hull. -/
theorem IsClosedCompactHHull.isCompactHHull_inter_upperHalfPlaneSet {K : Set ℂ}
    (hK : IsClosedCompactHHull K) : IsCompactHHull (K ∩ upperHalfPlaneSet) := by
  rcases hK with ⟨hcpt, _, hcl, hsc⟩
  have hcomp : hullComplement (K ∩ upperHalfPlaneSet) = hullComplement K := by
    ext z; simp only [mem_hullComplement_iff, mem_inter_iff, upperHalfPlaneSet, mem_ofPred_eq]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun hk ↦ h ⟨hk, hz⟩⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun ⟨hk, _⟩ ↦ h hk⟩⟩
  exact ⟨inter_subset_right, hcpt.isBounded.subset inter_subset_left, by rw [← hcl], hcomp ▸ hsc⟩

/-- The closure of a compact $\mathbb{H}$-hull is a closed compact $\mathbb{H}$-hull. -/
theorem IsCompactHHull.isClosedCompactHHull_closure {K₀ : Set ℂ} (hK₀ : IsCompactHHull K₀) :
    IsClosedCompactHHull (closure K₀) := by
  have hcomp : hullComplement (closure K₀) = hullComplement K₀ := by
    ext z; simp only [mem_hullComplement_iff]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun hk ↦ h (subset_closure hk)⟩,
      fun ⟨hz, h⟩ ↦ ⟨hz, fun hcl ↦ h (hK₀.2.2.1 ▸ ⟨hcl, hz⟩)⟩⟩
  exact ⟨hK₀.2.1.isCompact_closure,
    (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      fun _ hz ↦ (hK₀.1 hz).le, hK₀.2.2.1.symm ▸ rfl, hcomp ▸ hK₀.2.2.2⟩

/-- The closure of the upper unit half-disk is a nonempty closed compact $\mathbb{H}$-hull. -/
theorem isClosedCompactHHull_closure_upperHalfUnitDisk :
    IsClosedCompactHHull (closure upperHalfUnitDisk) :=
  isCompactHHull_upperHalfUnitDisk.isClosedCompactHHull_closure

/-- The closed upper half-plane is not a closed compact $\mathbb{H}$-hull. -/
theorem not_isClosedCompactHHull_closedUpperHalfPlane :
    ¬ IsClosedCompactHHull {z : ℂ | 0 ≤ z.im} := fun h ↦ by
  have heq : {z : ℂ | 0 ≤ z.im} ∩ upperHalfPlaneSet = upperHalfPlaneSet :=
    inter_eq_self_of_subset_right fun (_ : ℂ) (hz : 0 < _) ↦ hz.le
  exact not_isCompactHHull_upperHalfPlaneSet (heq ▸ h.isCompactHHull_inter_upperHalfPlaneSet)

/-- Positive non-vacuity witness for `IsClosedCompactHHull`. -/
theorem exists_isClosedCompactHHull_nonempty :
    ∃ K : Set ℂ, K.Nonempty ∧ IsClosedCompactHHull K :=
  ⟨closure upperHalfUnitDisk, nonempty_upperHalfUnitDisk.closure,
    isClosedCompactHHull_closure_upperHalfUnitDisk⟩

/-- Hydrodynamic normalization of $g : \mathbb{H} \setminus K \to \mathbb{H}$ with capacity $a$:
holomorphic bijection onto $\mathbb{H}$ with $g(z) = z + a / z + O(|z|^{-2})$ at $\infty$. -/
def HasHydrodynamicNormalization (K : Set ℂ) (g : ℂ → ℂ) (a : ℝ) : Prop :=
  DifferentiableOn ℂ g (hullComplement K) ∧ BijOn g (hullComplement K) upperHalfPlaneSet ∧
    (fun z : ℂ ↦ g z - z - (a : ℂ) / z) =O[atInftyHullComplement K] (fun z : ℂ ↦ 1 / z ^ 2)

@[simp, grind =]
theorem hasHydrodynamicNormalization_iff (K : Set ℂ) (g : ℂ → ℂ) (a : ℝ) :
    HasHydrodynamicNormalization K g a ↔
      DifferentiableOn ℂ g (hullComplement K) ∧ BijOn g (hullComplement K) upperHalfPlaneSet ∧
        (fun z : ℂ ↦ g z - z - (a : ℂ) / z) =O[atInftyHullComplement K] (fun z : ℂ ↦ 1 / z ^ 2) :=
  Iff.rfl

/-- The identity map on $\mathbb{H} \setminus \emptyset$ has hydrodynamic capacity $0$. -/
theorem hasHydrodynamicNormalization_empty_id : HasHydrodynamicNormalization ∅ id 0 :=
  ⟨differentiableOn_id, hullComplement_empty ▸ bijOn_id _, by simp [isBigO_zero]⟩

private lemma tendsto_one_div_atInftyHullComplement (K : Set ℂ) :
    Tendsto (fun z : ℂ ↦ 1 / z) (atInftyHullComplement K) (𝓝 0) := by
  simpa [atInftyHullComplement_def, one_div] using
    (tendsto_inv₀_cobounded (α := ℂ)).mono_left inf_le_left

/-- Every hydrodynamically normalized map satisfies $\lim_{z \to \infty} (g(z) - z) = 0$. -/
theorem HasHydrodynamicNormalization.tendsto_sub_id {K : Set ℂ} {g : ℂ → ℂ} {a : ℝ}
    (hg : HasHydrodynamicNormalization K g a) :
    Tendsto (fun z : ℂ ↦ g z - z) (atInftyHullComplement K) (𝓝 0) := by
  have h1 := tendsto_one_div_atInftyHullComplement K
  have h2 : Tendsto (fun z : ℂ ↦ 1 / z ^ 2) (atInftyHullComplement K) (𝓝 0) := by
    simpa [sq, div_mul_div_comm] using h1.mul h1
  simpa using ((hg.2.2.trans_tendsto h2).add
    (tendsto_const_nhds (x := (a : ℂ)).mul h1)).congr fun z ↦ by ring

/-- Hydrodynamically normalized maps with capacity $a$ satisfy $z (g(z) - z) \to a$. -/
theorem HasHydrodynamicNormalization.tendsto_mul_sub_id {K : Set ℂ} {g : ℂ → ℂ} {a : ℝ}
    (hg : HasHydrodynamicNormalization K g a) :
    Tendsto (fun z : ℂ ↦ z * (g z - z)) (atInftyHullComplement K) (𝓝 (a : ℂ)) := by
  have hbig : (fun z : ℂ ↦ z * (g z - z - (a : ℂ) / z)) =O[atInftyHullComplement K]
      (fun z : ℂ ↦ 1 / z) := by
    obtain ⟨C, hC⟩ := hg.2.2.bound; refine IsBigO.of_bound C ?_
    filter_upwards [hC, (eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz hzne
    calc ‖z * (g z - z - (a : ℂ) / z)‖ = ‖z‖ * ‖g z - z - (a : ℂ) / z‖ := norm_mul _ _
      _ ≤ ‖z‖ * (C * ‖(1 : ℂ) / z ^ 2‖) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = C * ‖(1 : ℂ) / z‖ := by
        simp only [norm_div, norm_one, norm_pow]; field_simp [(norm_pos_iff.mpr hzne).ne']
  have hsum : Tendsto (fun z : ℂ ↦ z * (g z - z - (a : ℂ) / z) + (a : ℂ))
      (atInftyHullComplement K) (𝓝 (a : ℂ)) := by
    simpa using (hbig.trans_tendsto (tendsto_one_div_atInftyHullComplement K)).add
      tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hzne
  field_simp [hzne]; ring

/-- For a bounded hull $K$, the hydrodynamic capacity coefficient $a$ of $g$ is unique. -/
theorem HasHydrodynamicNormalization.unique_cap {K : Set ℂ} (hK : IsBounded K) {g : ℂ → ℂ}
    {a₁ a₂ : ℝ} (h₁ : HasHydrodynamicNormalization K g a₁)
    (h₂ : HasHydrodynamicNormalization K g a₂) : a₁ = a₂ := by
  have _ : (atInftyHullComplement K).NeBot := atInftyHullComplement_neBot_of_isBounded hK
  exact Complex.ofReal_injective (tendsto_nhds_unique h₁.tendsto_mul_sub_id h₂.tendsto_mul_sub_id)

/-- Uniqueness of hydrodynamically normalized maps on bounded hulls with open complement. -/
theorem HasHydrodynamicNormalization.eq_of_isOpen_hullComplement {K : Set ℂ} (hK : IsBounded K)
    (hopen : IsOpen (hullComplement K)) {g₁ g₂ : ℂ → ℂ} {a₁ a₂ : ℝ}
    (h₁ : HasHydrodynamicNormalization K g₁ a₁) (h₂ : HasHydrodynamicNormalization K g₂ a₂) :
    EqOn g₁ g₂ (hullComplement K) ∧ a₁ = a₂ := by
  set f₁ := invFunOn g₁ (hullComplement K); set f₂ := invFunOn g₂ (hullComplement K)
  have hf₁_d : DifferentiableOn ℂ f₁ upperHalfPlaneSet := by
    simpa [h₁.2.1.image_eq] using h₁.1.invFunOn hopen h₁.2.1.injOn
  have hf₂_d : DifferentiableOn ℂ f₂ upperHalfPlaneSet := by
    simpa [h₂.2.1.image_eq] using h₂.1.invFunOn hopen h₂.2.1.injOn
  have hf₁_m := h₁.2.1.surjOn.mapsTo_invFunOn; have hf₂_m := h₂.2.1.surjOn.mapsTo_invFunOn
  have hL₁ := h₁.2.1.injOn.leftInvOn_invFunOn; have hR₁_inv := h₁.2.1.surjOn.rightInvOn_invFunOn
  have hL₂ := h₂.2.1.injOn.leftInvOn_invFunOn; have hR₂_inv := h₂.2.1.surjOn.rightInvOn_invFunOn
  have hf₁_t : Tendsto f₁ (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (atInftyHullComplement K) := by
    rw [atInftyHullComplement_def, tendsto_inf, tendsto_principal]
    refine ⟨?_, eventually_inf_principal.mpr (Eventually.of_forall hf₁_m)⟩
    rw [← comap_norm_atTop, tendsto_comap_iff, Filter.tendsto_atTop]; intro M
    obtain ⟨RK, hRK⟩ := hK.subset_ball (0 : ℂ)
    have hsub1 := Metric.tendsto_nhds.mp h₁.tendsto_sub_id 1 zero_lt_one
    rw [atInftyHullComplement_def, ← comap_norm_atTop, Filter.eventually_inf_principal] at hsub1
    obtain ⟨S, hS, hSsub⟩ := Filter.mem_comap.mp hsub1; obtain ⟨R₁, hR₁⟩ := mem_atTop_sets.mp hS
    set R₀ : ℝ := max (max M 1) (max RK R₁)
    have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_left _ _))
    have hgap : ∀ z ∈ hullComplement K, R₀ ≤ ‖z‖ → ‖g₁ z - z‖ < 1 := fun z hz hzn ↦ by
      simpa [dist_eq_norm] using hSsub (hR₁ _ (((le_max_right RK R₁).trans
        (le_max_right (max M 1) (max RK R₁))).trans hzn)) hz
    set U := {z : ℂ | 0 < z.im ∧ R₀ < ‖z‖}; set W := {w : ℂ | 0 < w.im ∧ R₀ + 2 < ‖w‖}
    have hU_sub : U ⊆ hullComplement K := fun z ⟨hzH, hzR⟩ ↦ ⟨hzH, fun hk ↦ by
      linarith [mem_ball_zero_iff.mp (hRK hk), le_max_left RK R₁,
        le_max_right (max M 1) (max RK R₁)]⟩
    have hf₁_W : Continuous (fun w : W ↦ f₁ w.val) := (hf₁_d.continuousOn.mono
      fun _ (hw : _ ∈ W) ↦ hw.1).comp_continuous continuous_subtypeVal fun w ↦ w.property
    have hclopen : IsClopen {w : W | f₁ w.val ∈ U} := ⟨by
      rw [← closure_subset_iff_isClosed]; intro ⟨w, hwW⟩ hcl
      have hf₁_cl : f₁ w ∈ closure U := closure_mono (by rintro _ ⟨⟨_, _⟩, hx, rfl⟩; exact hx)
        (image_closure_subset_closure_image hf₁_W ⟨⟨w, hwW⟩, hcl, rfl⟩)
      have hnge : R₀ ≤ ‖f₁ w‖ := (isClosed_le continuous_const continuous_norm).closure_subset_iff
        |>.mpr (fun _ (hz : _ ∈ U) ↦ hz.2.le) hf₁_cl
      have hlt1 : ‖w - f₁ w‖ < 1 := by
        simpa [show g₁ (f₁ w) = w from hR₁_inv hwW.1] using hgap (f₁ w) (hf₁_m hwW.1) hnge
      exact ⟨(hf₁_m hwW.1).1, by linarith [norm_le_norm_sub_add w (f₁ w), hwW.2]⟩,
      (isOpen_upperHalfPlaneSet.inter (isOpen_lt continuous_const continuous_norm)).preimage hf₁_W⟩
    have hne_sub : ({w : W | f₁ w.val ∈ U}).Nonempty := by
      set z₀ : ℂ := ((R₀ + 4 : ℝ) : ℂ) * I
      have hz₀_n : ‖z₀‖ = R₀ + 4 := norm_ofReal_mul_I (by linarith)
      have hz₀_U : z₀ ∈ U := ⟨ofReal_mul_I_mem_upperHalfPlaneSet (by linarith), by linarith⟩
      have hg₁_lt : ‖g₁ z₀ - z₀‖ < 1 := hgap z₀ (hU_sub hz₀_U) (by linarith)
      have htri := norm_le_norm_sub_add z₀ (g₁ z₀); rw [norm_sub_rev] at htri
      refine ⟨⟨g₁ z₀, h₁.2.1.mapsTo (hU_sub hz₀_U), by linarith⟩, ?_⟩
      change f₁ (g₁ z₀) ∈ U; rwa [show f₁ (g₁ z₀) = z₀ from hL₁ (hU_sub hz₀_U)]
    have _ : PreconnectedSpace W :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_upperHalfPlane_norm_gt (by linarith)).2
    have huniv := hclopen.eq_univ hne_sub
    filter_upwards [((eventually_gt_atTop (R₀ + 2)).comap (norm : ℂ → ℝ)).filter_mono inf_le_left,
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)] with w hwn hwH
    have hmem : (⟨w, ⟨hwH, hwn⟩⟩ : W) ∈ {x : W | f₁ x.val ∈ U} := by rw [huniv]; trivial
    exact ((le_max_left M 1).trans (le_max_left _ _)).trans hmem.2.le
  let α := g₂ ∘ f₁; let β := g₁ ∘ f₂
  have hα_sub : Tendsto (fun w : ℂ ↦ α w - w) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    have hdiff := (h₂.tendsto_sub_id.comp hf₁_t).sub (h₁.tendsto_sub_id.comp hf₁_t)
    rw [sub_self] at hdiff; refine hdiff.congr' ?_
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)] with w hw
    dsimp only [α, Function.comp_apply]; rw [show g₁ (f₁ w) = w from hR₁_inv hw]; ring
  have hα_id : EqOn α id upperHalfPlaneSet :=
    eqOn_id_of_aut_upperHalfPlane_tendsto_sub_id ⟨h₂.1.comp hf₁_d hf₁_m, h₁.1.comp hf₂_d hf₂_m,
      h₂.2.1.mapsTo.comp hf₁_m, h₁.2.1.mapsTo.comp hf₂_m,
      fun w hw ↦ by dsimp only [α, β, Function.comp_apply, id_eq]
                    rw [show f₂ (g₂ (f₁ w)) = f₁ w from hL₂ (hf₁_m hw), hR₁_inv hw],
      fun w hw ↦ by dsimp only [α, β, Function.comp_apply, id_eq]
                    rw [show f₁ (g₁ (f₂ w)) = f₂ w from hL₁ (hf₂_m hw), hR₂_inv hw]⟩ hα_sub
  have hg_eq : EqOn g₁ g₂ (hullComplement K) := fun z hz ↦ by
    have h := hα_id (h₁.2.1.mapsTo hz); dsimp only [α, Function.comp_apply, id_eq] at h
    rw [show f₁ (g₁ z) = z from hL₁ hz] at h; exact h.symm
  refine ⟨hg_eq, HasHydrodynamicNormalization.unique_cap hK ⟨h₂.1, h₂.2.1, h₁.2.2.congr' ?_
    EventuallyEq.rfl⟩ h₂⟩
  filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall hg_eq)] with z hz; rw [hz]

/-- Half-plane capacity $\mathrm{hcap}(K) \in \mathbb{R}$, totalized to $0$ if none exists. -/
def hcap (K : Set ℂ) : ℝ := by
  classical
  exact if h : ∃ a : ℝ, ∃ g : ℂ → ℂ, HasHydrodynamicNormalization K g a then
    Classical.choose h else 0

/-- For bounded $K$ with open complement, a normalized map of capacity $a$ gives `hcap K = a`. -/
theorem HasHydrodynamicNormalization.hcap_eq {K : Set ℂ} (hK : IsBounded K)
    (hopen : IsOpen (hullComplement K)) {g : ℂ → ℂ} {a : ℝ}
    (hg : HasHydrodynamicNormalization K g a) : hcap K = a := by
  classical
  have hex : ∃ a' : ℝ, ∃ g' : ℂ → ℂ, HasHydrodynamicNormalization K g' a' := ⟨a, g, hg⟩
  have hval : hcap K = Classical.choose hex := by unfold hcap; split_ifs; rfl
  rw [hval]; obtain ⟨g', hg'⟩ := Classical.choose_spec hex
  exact (hg'.eq_of_isOpen_hullComplement hK hopen hg).2

/-- The empty hull has half-plane capacity $0$. -/
@[simp, grind =]
theorem hcap_empty : hcap ∅ = 0 :=
  hasHydrodynamicNormalization_empty_id.hcap_eq isBounded_empty
    (hullComplement_empty ▸ isOpen_upperHalfPlaneSet)

/-- Positive-real planar dilation $r K := \{r z : z \in K\}$ of $K \subseteq \mathbb{C}$. -/
def dilateHull (r : ℝ) (K : Set ℂ) : Set ℂ := (fun z : ℂ ↦ (r : ℂ) * z) '' K

theorem dilateHull_def (r : ℝ) (K : Set ℂ) : dilateHull r K = (fun z : ℂ ↦ (r : ℂ) * z) '' K := rfl

@[simp, grind =]
theorem mem_dilateHull_iff {r : ℝ} (hr : r ≠ 0) (K : Set ℂ) (z : ℂ) :
    z ∈ dilateHull r K ↔ z / (r : ℂ) ∈ K := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [dilateHull_def, mem_image]
  exact ⟨fun ⟨u, hu, hzu⟩ ↦ by rw [← hzu, mul_div_cancel_left₀ u hrC]; exact hu,
    fun h ↦ ⟨z / (r : ℂ), h, mul_div_cancel₀ z hrC⟩⟩

/-- Real dilation preserves boundedness in $\mathbb{C}$. -/
theorem isBounded_dilateHull (r : ℝ) {K : Set ℂ} (hK : IsBounded K) :
    IsBounded (dilateHull r K) := by
  obtain ⟨R, hR⟩ := hK.subset_ball (0 : ℂ)
  refine (isBounded_ball (x := (0 : ℂ)) (r := |r| * max R 1 + 1)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hle := mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.mp (hR hz)).le.trans (le_max_left R 1))
    (abs_nonneg r)
  simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith

/-- Real dilation preserves compactness in $\mathbb{C}$. -/
theorem isCompact_dilateHull (r : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (dilateHull r K) := hK.image (continuous_const.mul continuous_id)

/-- Positive real dilation commutes with taking the upper half-plane complement. -/
theorem hullComplement_dilateHull {r : ℝ} (hr : 0 < r) (K : Set ℂ) :
    hullComplement (dilateHull r K) = dilateHull r (hullComplement K) := by
  ext z; simp only [mem_hullComplement_iff, mem_dilateHull_iff hr.ne']
  rw [show (0 < z.im ↔ 0 < (z / (r : ℂ)).im) by
    rw [Complex.div_ofReal_im, div_pos_iff_of_pos_right hr]]

/-- Positive real dilation preserves openness of $\mathbb{H} \setminus K$. -/
theorem isOpen_hullComplement_dilateHull {r : ℝ} (hr : 0 < r) {K : Set ℂ}
    (hopen : IsOpen (hullComplement K)) : IsOpen (hullComplement (dilateHull r K)) := by
  rw [hullComplement_dilateHull hr, dilateHull_def]
  exact (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).isOpenMap _ hopen

/-- Positive real dilation $K \mapsto r K$ ($r > 0$) preserves compact $\mathbb{H}$-hulls. -/
theorem IsCompactHHull.dilate {K : Set ℂ} (hK : IsCompactHHull K) {r : ℝ} (hr : 0 < r) :
    IsCompactHHull (dilateHull r K) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨?_, isBounded_dilateHull r hK.2.1, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; change 0 < ((r : ℂ) * z).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hr (hK.1 hz)
  · have hcl : closure (dilateHull r K) = dilateHull r (closure K) :=
      ((Homeomorph.mulLeft₀ (r : ℂ) hrC).image_closure K).symm
    ext z; simp only [hcl, mem_inter_iff, mem_dilateHull_iff hr.ne', upperHalfPlaneSet,
      mem_ofPred_eq]
    rw [show (0 < z.im ↔ 0 < (z / (r : ℂ)).im) by
      rw [Complex.div_ofReal_im, div_pos_iff_of_pos_right hr],
      ← mem_ofPred_eq (p := fun w : ℂ ↦ 0 < w.im), ← mem_inter_iff, hK.2.2.1]
  · have _ := hK.2.2.2
    let e : hullComplement K ≃ₜ hullComplement (dilateHull r K) :=
      { toFun := fun z ↦ ⟨(r : ℂ) * z.val, hullComplement_dilateHull hr K ▸ ⟨z.val, z.property,
          rfl⟩⟩
        invFun := fun w ↦ ⟨w.val / (r : ℂ), by
          rw [← mem_dilateHull_iff hr.ne', ← hullComplement_dilateHull hr]; exact w.property⟩
        left_inv := fun z ↦ Subtype.ext (mul_div_cancel_left₀ z.val hrC)
        right_inv := fun w ↦ Subtype.ext (mul_div_cancel₀ w.val hrC)
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    exact e.toHomotopyEquiv.symm.simplyConnectedSpace

/-- Positive real dilation $K \mapsto r K$ ($r > 0$) preserves closed compact $\mathbb{H}$-hulls. -/
theorem IsClosedCompactHHull.dilate {K : Set ℂ} (hK : IsClosedCompactHHull K) {r : ℝ} (hr : 0 < r) :
    IsClosedCompactHHull (dilateHull r K) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heq : closure (dilateHull r (K ∩ upperHalfPlaneSet)) = dilateHull r K := by
    rw [dilateHull_def, dilateHull_def,
      show (fun z : ℂ ↦ (r : ℂ) * z) = Homeomorph.mulLeft₀ (r : ℂ) hrC from rfl,
      ← (Homeomorph.mulLeft₀ (r : ℂ) hrC).image_closure, ← hK.2.2.1]
  exact heq ▸ ((hK.isCompactHHull_inter_upperHalfPlaneSet).dilate hr).isClosedCompactHHull_closure

/-- Positive real dilation transforms capacity $a$ into capacity $r^2 a$. -/
theorem hasHydrodynamicNormalization_dilateHull {K : Set ℂ} {g : ℂ → ℂ} {a r : ℝ} (hr : 0 < r)
    (hg : HasHydrodynamicNormalization K g a) :
    HasHydrodynamicNormalization (dilateHull r K) (fun z : ℂ ↦ (r : ℂ) * g (z / (r : ℂ)))
      (r ^ 2 * a) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmaps_div : MapsTo (fun z : ℂ ↦ z / (r : ℂ)) (hullComplement (dilateHull r K))
      (hullComplement K) := fun z hz ↦ by
    rwa [hullComplement_dilateHull hr, mem_dilateHull_iff hr.ne'] at hz
  refine ⟨(hg.1.comp (differentiableOn_id.div_const (r : ℂ)) hmaps_div).const_mul (r : ℂ),
    ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ (div_left_inj₀ hrC).mp
      (hg.2.1.injOn (hmaps_div hz₁) (hmaps_div hz₂) (mul_left_cancel₀ hrC heq)),
      fun w (hw : 0 < w.im) ↦ ?_⟩, ?_⟩
  · change 0 < ((r : ℂ) * g (z / (r : ℂ))).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hr (hg.2.1.mapsTo (hmaps_div hz))
  · obtain ⟨u, hu, hgu⟩ := hg.2.1.surjOn (show w / (r : ℂ) ∈ upperHalfPlaneSet by
      change 0 < (w / (r : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hw hr)
    exact ⟨(r : ℂ) * u, hullComplement_dilateHull hr K ▸ ⟨u, hu, rfl⟩,
      by dsimp only; rw [mul_div_cancel_left₀ u hrC, hgu, mul_div_cancel₀ _ hrC]⟩
  · set F := atInftyHullComplement (dilateHull r K)
    have htend : Tendsto (fun z : ℂ ↦ z / (r : ℂ)) F (atInftyHullComplement K) := by
      rw [atInftyHullComplement_def, tendsto_inf, ← comap_norm_atTop, tendsto_comap_iff,
        tendsto_principal]
      refine ⟨Filter.tendsto_atTop.mpr fun M ↦ ?_,
        eventually_inf_principal.mpr (Eventually.of_forall hmaps_div)⟩
      filter_upwards [((eventually_ge_atTop (r * max M 0)).comap norm).filter_mono
        (by rw [comap_norm_atTop]; exact inf_le_left)] with z hz
      simp only [Function.comp_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (le_div_iff₀ hr).mpr ((by nlinarith [le_max_left M 0] : M * r ≤ r * max M 0).trans hz)
    have hrhs : (fun z : ℂ ↦ 1 / (z / (r : ℂ)) ^ 2) =O[F] (fun z : ℂ ↦ 1 / z ^ 2) :=
      IsBigO.of_bound (r ^ 2) (Eventually.of_forall fun z ↦ by
        rw [show (1 : ℂ) / (z / (r : ℂ)) ^ 2 = (r : ℂ) ^ 2 * (1 / z ^ 2) by
          rw [div_pow, one_div_div, div_eq_mul_one_div],
          norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
    refine (((hg.2.2.comp_tendsto htend).const_mul_left (r : ℂ)).trans hrhs).congr'
      (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hrC]

/-- Quadratic scaling $\mathrm{hcap}(r K) = r^2 \mathrm{hcap}(K)$ for bounded $K$ ($r > 0$). -/
theorem hcap_dilateHull {K : Set ℂ} (hK : IsBounded K) (hopen : IsOpen (hullComplement K))
    {r : ℝ} (hr : 0 < r) : hcap (dilateHull r K) = r ^ 2 * hcap K := by
  classical
  by_cases h : ∃ a : ℝ, ∃ g : ℂ → ℂ, HasHydrodynamicNormalization K g a
  · obtain ⟨a, g, hg⟩ := h
    rw [hg.hcap_eq hK hopen, (hasHydrodynamicNormalization_dilateHull hr hg).hcap_eq
      (isBounded_dilateHull r hK) (isOpen_hullComplement_dilateHull hr hopen)]
  · have h' : ¬ ∃ a : ℝ, ∃ g : ℂ → ℂ, HasHydrodynamicNormalization (dilateHull r K) g a := by
      rintro ⟨a, g, hg⟩
      have hback := hasHydrodynamicNormalization_dilateHull (inv_pos.mpr hr) hg
      rw [show dilateHull r⁻¹ (dilateHull r K) = K by
        ext z; simp only [mem_dilateHull_iff (inv_pos.mpr hr).ne', mem_dilateHull_iff hr.ne',
          Complex.ofReal_inv, div_inv_eq_mul,
          mul_div_cancel_right₀ z (Complex.ofReal_ne_zero.mpr hr.ne')]] at hback
      exact h ⟨_, _, hback⟩
    rw [show hcap (dilateHull r K) = 0 by
      dsimp only [hcap]; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc h',
      show hcap K = 0 by dsimp only [hcap]; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      mul_zero]

end HullsAndCapacity

/-! ### Forward chordal Loewner ODE, explosion times, intrinsic hulls, and Grönwall uniqueness -/

section ForwardLoewnerODE

/-- Forward chordal Loewner ODE: $\gamma(t) \ne W(t)$ and $\dot{\gamma} = 2 / (\gamma - W)$. -/
def SatisfiesForwardLoewnerODE (W : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  γ t ≠ (W t : ℂ) ∧ HasDerivAt γ (chordalLoewnerField (W t) (γ t)) t

@[simp, grind =]
theorem satisfiesForwardLoewnerODE_iff (W : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    SatisfiesForwardLoewnerODE W γ t ↔
      γ t ≠ (W t : ℂ) ∧ HasDerivAt γ (chordalLoewnerField (W t) (γ t)) t := Iff.rfl

/-- Every `IsChordalLoewnerTrajectory` satisfies `SatisfiesForwardLoewnerODE` at each $t \in I$. -/
theorem IsChordalLoewnerTrajectory.satisfiesForwardLoewnerODE {W : ℝ → ℝ} {I : Set ℝ}
    {γ : ℝ → ℂ} (hγ : IsChordalLoewnerTrajectory W I γ) {t : ℝ} (ht : t ∈ I) :
    SatisfiesForwardLoewnerODE W γ t :=
  ⟨fun h ↦ by have him := congrArg Complex.im h; simp only [Complex.ofReal_im] at him
              linarith [hγ.im_pos ht], hγ.hasDerivAt ht⟩

/-- Diffusive scaling of `SatisfiesForwardLoewnerODE` under $s \mapsto r \gamma(s / r^2)$. -/
theorem satisfiesForwardLoewnerODE_scale {W : ℝ → ℝ} {γ : ℝ → ℂ} {t r : ℝ} (hr : 0 < r)
    (hγ : SatisfiesForwardLoewnerODE W γ (t / r ^ 2)) :
    SatisfiesForwardLoewnerODE (fun s ↦ r * W (s / r ^ 2))
      (fun s ↦ (r : ℂ) * γ (s / r ^ 2)) t := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨fun heq ↦ hγ.1 (mul_left_cancel₀ hrC (by simpa [Complex.ofReal_mul] using heq)), ?_⟩
  have htime : HasDerivAt (fun s : ℝ ↦ s / r ^ 2) (1 / r ^ 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (r ^ 2)
  refine ((hγ.2.scomp t htime).const_mul (r : ℂ)).congr_deriv ?_
  rw [chordalLoewnerField_def, chordalLoewnerField_def, Complex.real_smul]; push_cast
  field_simp [hrC, sub_ne_zero.mpr hγ.1]

/-- Grönwall uniqueness for `SatisfiesForwardLoewnerODE` with uniform separation on $[0, t]$. -/
theorem eqOn_of_satisfiesForwardLoewnerODE {W : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℂ} {t : ℝ≥0}
    (h0 : γ₁ 0 = γ₂ 0)
    (hode₁ : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), SatisfiesForwardLoewnerODE W γ₁ s)
    (hode₂ : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), SatisfiesForwardLoewnerODE W γ₂ s)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hgap₁ : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), ε₁ ≤ ‖γ₁ s - (W s : ℂ)‖)
    (hgap₂ : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), ε₂ ≤ ‖γ₂ s - (W s : ℂ)‖) :
    EqOn γ₁ γ₂ (Icc 0 (t : ℝ)) := fun s hs ↦ sub_eq_zero.mp <|
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun u ↦ γ₁ u - γ₂ u)
    (f' := fun u ↦ chordalLoewnerField (W u) (γ₁ u) - chordalLoewnerField (W u) (γ₂ u))
    (K := 2 / (ε₁ * ε₂))
    (fun u hu ↦ ((hode₁ u hu).2.sub (hode₂ u hu).2).continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hode₁ u ⟨hu.1, hu.2.le⟩).2.sub (hode₂ u ⟨hu.1, hu.2.le⟩).2).hasDerivWithinAt)
    (by simp [h0]) (fun u hu ↦ by
      have hu' : u ∈ Icc (0 : ℝ) (t : ℝ) := ⟨hu.1, hu.2.le⟩
      have hid : chordalLoewnerField (W u) (γ₁ u) - chordalLoewnerField (W u) (γ₂ u) =
          -2 * (γ₁ u - γ₂ u) / ((γ₁ u - (W u : ℂ)) * (γ₂ u - (W u : ℂ))) := by
        rw [chordalLoewnerField_def, chordalLoewnerField_def]
        field_simp [sub_ne_zero.mpr (hode₁ u hu').1, sub_ne_zero.mpr (hode₂ u hu').1]; ring
      rw [hid, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (mul_pos hε₁ hε₂)
        (mul_le_mul (hgap₁ u hu') (hgap₂ u hu') hε₂.le (norm_nonneg _))) (norm_nonneg _)) s hs

/-- Minimum separation $\inf_{s \in [0, t]} \lVert g_s(z) - W_s \rVert$ on $[0, t]$. -/
def chordalMinGap (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (z : ℂ) (t : ℝ≥0) : ℝ :=
  sInf ((fun s : ℝ ↦ ‖g s z - (W s : ℂ)‖) '' Icc (0 : ℝ) t)

theorem chordalMinGap_def (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (z : ℂ) (t : ℝ≥0) :
    chordalMinGap W g z t = sInf ((fun s : ℝ ↦ ‖g s z - (W s : ℂ)‖) '' Icc (0 : ℝ) t) := rfl

/-- Pointwise upper bound on `chordalMinGap` at any $s \in [0, t]$. -/
theorem chordalMinGap_le_of_mem_Icc (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (z : ℂ) (t : ℝ≥0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) : chordalMinGap W g z t ≤ ‖g s z - (W s : ℂ)‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨s, hs, rfl⟩

/-- Maximal chordal explosion time $\tau(z) := \sup\{t \ge 0 : \text{gap}(z, t) > 0\}$. -/
def chordalExplosionTime (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | 0 < chordalMinGap W g z t})

theorem chordalExplosionTime_def (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (z : ℂ) :
    chordalExplosionTime W g z =
      sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | 0 < chordalMinGap W g z t}) := rfl

/-- At $z = W_0$, any flow with $g_0(W_0) = W_0$ has explosion time $0$. -/
theorem chordalExplosionTime_at_initial {W : ℝ → ℝ} {g : ℝ → ℂ → ℂ}
    (h0 : g 0 (W 0 : ℂ) = (W 0 : ℂ)) : chordalExplosionTime W g (W 0 : ℂ) = 0 := by
  have hempty : {t : ℝ≥0 | 0 < chordalMinGap W g (W 0 : ℂ) t} = ∅ := by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    simpa [h0] using chordalMinGap_le_of_mem_Icc W g (W 0 : ℂ) t ⟨le_rfl, t.val_nonneg⟩
  rw [chordalExplosionTime_def, hempty, image_empty, sSup_empty]; rfl

/-- If $z \ne W_0$, $g_0(z) = z$, and $g(z) - W$ is right-continuous at $0$, then $\tau(z) > 0$. -/
theorem chordalExplosionTime_pos_of_ne {W : ℝ → ℝ} {g : ℝ → ℂ → ℂ} {z : ℂ}
    (hg0 : g 0 z = z) (hne : z ≠ (W 0 : ℂ))
    (hcont : ContinuousWithinAt (fun s : ℝ ↦ g s z - (W s : ℂ)) (Ici 0) 0) :
    0 < chordalExplosionTime W g z := by
  set ε : ℝ := ‖z - (W 0 : ℂ)‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hcont (Metric.ball_mem_nhds (g 0 z - (W 0 : ℂ)) hε))
  let t₀ : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  refine (show (0 : ℝ≥0∞) < (t₀ : ℝ≥0∞) by exact_mod_cast half_pos hδ_pos).trans_le
    (le_sSup ⟨t₀, lt_of_lt_of_le hε (le_csInf ((nonempty_Icc.mpr t₀.val_nonneg).image _) ?_), rfl⟩)
  rintro _ ⟨s, hs, rfl⟩
  have hdist : ‖(g s z - (W s : ℂ)) - (z - (W 0 : ℂ))‖ < ε := by
    have hm := hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                      linarith [show s ≤ δ / 2 from hs.2], hs.1⟩
    rwa [mem_preimage, Metric.mem_ball, hg0, dist_eq_norm] at hm
  have htri := norm_le_norm_sub_add (z - (W 0 : ℂ)) (g s z - (W s : ℂ))
  rw [norm_sub_rev (z - (W 0 : ℂ)) (g s z - (W s : ℂ))] at htri
  dsimp only; linarith [show ‖z - (W 0 : ℂ)‖ = 2 * ε by dsimp only [ε]; ring]

/-- Chordal Loewner hull $K_t := \{z \in \overline{\mathbb{H}} : \tau(z) \le t\}$. -/
def chordalLoewnerHull (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (t : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ chordalExplosionTime W g z ≤ ENNReal.ofReal t}

theorem chordalLoewnerHull_def (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (t : ℝ) :
    chordalLoewnerHull W g t =
      {z : ℂ | 0 ≤ z.im ∧ chordalExplosionTime W g z ≤ ENNReal.ofReal t} := rfl

@[simp, grind =]
theorem mem_chordalLoewnerHull_iff (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    z ∈ chordalLoewnerHull W g t ↔
      0 ≤ z.im ∧ chordalExplosionTime W g z ≤ ENNReal.ofReal t := Iff.rfl

/-- Monotonicity $K_s \subseteq K_t$ ($s \le t$) of the chordal Loewner hull family. -/
theorem chordalLoewnerHull_mono {W : ℝ → ℝ} {g : ℝ → ℂ → ℂ} {s t : ℝ} (hst : s ≤ t) :
    chordalLoewnerHull W g s ⊆ chordalLoewnerHull W g t :=
  fun _ ⟨hz, hτ⟩ ↦ ⟨hz, hτ.trans (ENNReal.ofReal_le_ofReal hst)⟩

/-- Scaling of `chordalMinGap` under parabolic rescaling ($r > 0$). -/
theorem chordalMinGap_scale (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) (t : ℝ≥0) :
    chordalMinGap (fun s ↦ r * W (s / r ^ 2))
      (fun s w ↦ (r : ℂ) * g (s / r ^ 2) (w / (r : ℂ))) z t =
      r * chordalMinGap W g (z / (r : ℂ)) (t / ⟨r, hr.le⟩ ^ 2) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let u₀ : ℝ≥0 := t / ⟨r, hr.le⟩ ^ 2
  have hcoe : (u₀ : ℝ) = (t : ℝ) / r ^ 2 := by rw [NNReal.coe_div]; rfl
  have hnorm : ∀ u : ℝ, ‖(r : ℂ) * g u (z / (r : ℂ)) - ((r * W u : ℝ) : ℂ)‖ =
      r * ‖g u (z / (r : ℂ)) - (W u : ℂ)‖ := fun u ↦ by
    rw [show (r : ℂ) * g u (z / (r : ℂ)) - ((r * W u : ℝ) : ℂ) =
      (r : ℂ) * (g u (z / (r : ℂ)) - (W u : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  apply le_antisymm
  · rw [← div_le_iff₀' hr]; refine le_csInf ((nonempty_Icc.mpr u₀.val_nonneg).image _) ?_
    rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩; rw [div_le_iff₀' hr]; rw [hcoe] at hut
    refine (chordalMinGap_le_of_mem_Icc _ _ z t
      ⟨mul_nonneg hr2.le hu0, by linarith [(le_div_iff₀ hr2).mp hut]⟩).trans_eq ?_
    dsimp only; rw [mul_div_cancel_left₀ u hr2.ne', hnorm u]
  · refine le_csInf ((nonempty_Icc.mpr t.val_nonneg).image _) ?_
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    simpa only [hnorm] using mul_le_mul_of_nonneg_left (chordalMinGap_le_of_mem_Icc W g (z / r) u₀
      (hcoe.symm ▸ ⟨div_nonneg hs0 hr2.le, (div_le_div_iff_of_pos_right hr2).mpr hst⟩)) hr.le

private lemma sSup_image_coe_scale {P₁ P₂ : ℝ≥0 → Prop} {r : ℝ} (hr : 0 < r)
    (hiff : ∀ t : ℝ≥0, P₁ t ↔ P₂ (t / ⟨r, hr.le⟩ ^ 2)) :
    sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | P₁ t}) =
      ENNReal.ofReal (r ^ 2) * sSup ((fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) '' {u : ℝ≥0 | P₂ u}) := by
  let c : ℝ≥0 := ⟨r, hr.le⟩ ^ 2
  have hc_pos : (0 : ℝ≥0) < c := by exact_mod_cast sq_pos_of_pos hr
  rw [show ENNReal.ofReal (r ^ 2) = (c : ℝ≥0∞) by
    rw [ENNReal.ofReal_pow hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]; rfl, ENNReal.mul_sSup]
  refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
  · rintro _ ⟨t, ht, rfl⟩
    have hle := le_biSup (s := (fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) '' {u : ℝ≥0 | P₂ u})
      (fun b ↦ (c : ℝ≥0∞) * b) ⟨t / c, (hiff t).mp ht, rfl⟩
    dsimp only at hle; rwa [← ENNReal.coe_mul, mul_div_cancel₀ _ hc_pos.ne'] at hle
  · rintro _ ⟨u, hu, rfl⟩
    exact ENNReal.coe_mul c u ▸
      le_sSup ⟨c * u, (hiff (c * u)).mpr (by rwa [mul_div_cancel_left₀ u hc_pos.ne']), rfl⟩

private lemma im_nonneg_div_ofReal_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    0 ≤ (z / (r : ℂ)).im ↔ 0 ≤ z.im := by
  rw [Complex.div_ofReal_im, div_nonneg_iff]
  exact ⟨fun h ↦ h.elim And.left fun h2 ↦ absurd h2.2 hr.not_ge, fun h ↦ Or.inl ⟨h, hr.le⟩⟩

private lemma ofReal_mul_le_iff {r : ℝ} (hr : 0 < r) (a : ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal (r ^ 2) * a ≤ ENNReal.ofReal t ↔ a ≤ ENNReal.ofReal (t / r ^ 2) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [show ENNReal.ofReal t = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (t / r ^ 2) by
    rw [← ENNReal.ofReal_mul hr2.le, mul_div_cancel₀ t hr2.ne'],
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr2).ne' ENNReal.ofReal_ne_top]

/-- Parabolic scaling $\widetilde{\tau}(z) = r^2 \tau(z / r)$ of `chordalExplosionTime`. -/
theorem chordalExplosionTime_scale (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    chordalExplosionTime (fun s ↦ r * W (s / r ^ 2))
      (fun s w ↦ (r : ℂ) * g (s / r ^ 2) (w / (r : ℂ))) z =
      ENNReal.ofReal (r ^ 2) * chordalExplosionTime W g (z / (r : ℂ)) :=
  sSup_image_coe_scale hr fun t ↦ by rw [chordalMinGap_scale W g hr z t, mul_pos_iff_of_pos_left hr]

/-- Deterministic Loewner hull scaling $\widetilde{K}_t = r K_{t / r^2}$ ($r > 0$). -/
theorem chordalLoewnerHull_scale (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    chordalLoewnerHull (fun s ↦ r * W (s / r ^ 2))
      (fun s w ↦ (r : ℂ) * g (s / r ^ 2) (w / (r : ℂ))) t =
      dilateHull r (chordalLoewnerHull W g (t / r ^ 2)) := by
  ext z; simp only [mem_chordalLoewnerHull_iff, mem_dilateHull_iff hr.ne',
    chordalExplosionTime_scale W g hr z, im_nonneg_div_ofReal_iff hr, ofReal_mul_le_iff hr]

/-- Survival of a point $z \in \mathbb{C}$ under the forward chordal Loewner ODE up to $t \ge 0$. -/
def SurvivesForwardLoewnerODE (W : ℝ → ℝ) (z : ℂ) (t : ℝ≥0) : Prop :=
  ∃ γ : ℝ → ℂ, γ 0 = z ∧ (∀ s ∈ Icc (0 : ℝ) t, SatisfiesForwardLoewnerODE W γ s) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) t, ε ≤ ‖γ s - (W s : ℂ)‖

@[simp, grind =]
theorem survivesForwardLoewnerODE_iff (W : ℝ → ℝ) (z : ℂ) (t : ℝ≥0) :
    SurvivesForwardLoewnerODE W z t ↔ ∃ γ : ℝ → ℂ, γ 0 = z ∧
      (∀ s ∈ Icc (0 : ℝ) t, SatisfiesForwardLoewnerODE W γ s) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) t, ε ≤ ‖γ s - (W s : ℂ)‖ := Iff.rfl

/-- Positive witness: $z = 2 i$ survives up to $t = 1 / 2$ under $W \equiv 0$. -/
theorem survivesForwardLoewnerODE_two_I_half :
    SurvivesForwardLoewnerODE 0 (2 * I) ⟨1 / 2, by norm_num⟩ := by
  refine ⟨unitVerticalSlitTrajectory, unitVerticalSlitTrajectory_zero, fun s hs ↦
    isChordalLoewnerTrajectory_unitVerticalSlitTrajectory.satisfiesForwardLoewnerODE
      (show s < 1 by linarith [show s ≤ 1 / 2 from hs.2]), 1, zero_lt_one, fun s hs ↦ ?_⟩
  have hge : (1 / 2 : ℝ) ≤ √(1 - s) := (show √(1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]) ▸
    Real.sqrt_le_sqrt (by linarith [show s ≤ 1 / 2 from hs.2])
  rw [unitVerticalSlitTrajectory_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero, sub_zero, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]; linarith

/-- Negative witness: the initial driving point $z = W_0$ never survives at any $t \ge 0$. -/
theorem not_survivesForwardLoewnerODE_initial (W : ℝ → ℝ) (t : ℝ≥0) :
    ¬ SurvivesForwardLoewnerODE W (W 0 : ℂ) t := by
  rintro ⟨γ, h0, hode, -⟩; exact (hode 0 ⟨le_rfl, t.val_nonneg⟩).1 h0

private lemma survivesForwardLoewnerODE_scale_of {W : ℝ → ℝ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    {t : ℝ≥0} (h : SurvivesForwardLoewnerODE W (z / (r : ℂ)) (t / ⟨r, hr.le⟩ ^ 2)) :
    SurvivesForwardLoewnerODE (fun s ↦ r * W (s / r ^ 2)) z t := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcoe : ((t / ⟨r, hr.le⟩ ^ 2 : ℝ≥0) : ℝ) = (t : ℝ) / r ^ 2 := by rw [NNReal.coe_div]; rfl
  rcases h with ⟨γ, hγ0, hode, ε, hε, hgap⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      s / r ^ 2 ∈ Icc (0 : ℝ) ((t / ⟨r, hr.le⟩ ^ 2 : ℝ≥0) : ℝ) :=
    fun s hs ↦ hcoe.symm ▸ ⟨div_nonneg hs.1 hr2.le, (div_le_div_iff_of_pos_right hr2).mpr hs.2⟩
  refine ⟨fun s ↦ (r : ℂ) * γ (s / r ^ 2),
    by dsimp only; rw [zero_div, hγ0, mul_div_cancel₀ z hrC],
    fun s hs ↦ satisfiesForwardLoewnerODE_scale hr (hode (s / r ^ 2) (hmem s hs)),
    r * ε, mul_pos hr hε, fun s hs ↦ ?_⟩
  rw [show (r : ℂ) * γ (s / r ^ 2) - ((r * W (s / r ^ 2) : ℝ) : ℂ) =
    (r : ℂ) * (γ (s / r ^ 2) - (W (s / r ^ 2) : ℂ)) by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (hgap (s / r ^ 2) (hmem s hs)) hr.le

/-- Diffusive scaling equivalence for `SurvivesForwardLoewnerODE` ($r > 0$). -/
theorem survivesForwardLoewnerODE_scale_iff (W : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) (t : ℝ≥0) :
    SurvivesForwardLoewnerODE (fun s ↦ r * W (s / r ^ 2)) z t ↔
      SurvivesForwardLoewnerODE W (z / (r : ℂ)) (t / ⟨r, hr.le⟩ ^ 2) := by
  refine ⟨fun h ↦ ?_, survivesForwardLoewnerODE_scale_of hr⟩
  have h1 := survivesForwardLoewnerODE_scale_of (inv_pos.mpr hr)
    (W := fun s ↦ r * W (s / r ^ 2)) (z := z / (r : ℂ)) (t := t / ⟨r, hr.le⟩ ^ 2)
  rw [show (fun s : ℝ ↦ r⁻¹ * (r * W (s / r⁻¹ ^ 2 / r ^ 2))) = W from funext fun s ↦ by
    rw [inv_pow, div_inv_eq_mul, mul_div_cancel_right₀ s (sq_pos_of_pos hr).ne',
      inv_mul_cancel_left₀ hr.ne']] at h1
  exact h1 (by
    rwa [Complex.ofReal_inv, show z / (r : ℂ) / (r : ℂ)⁻¹ = z by
      rw [div_inv_eq_mul, div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hr.ne')],
      show t / ⟨r, hr.le⟩ ^ 2 / ⟨r⁻¹, (inv_pos.mpr hr).le⟩ ^ 2 = t by
        ext; change (t : ℝ) / r ^ 2 / r⁻¹ ^ 2 = t
        rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (sq_pos_of_pos hr).ne']])

/-- Intrinsic maximal explosion time $\tau_W(z) \in [0, \infty]$ determined by $W$. -/
def intrinsicChordalExplosionTime (W : ℝ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | SurvivesForwardLoewnerODE W z t})

theorem intrinsicChordalExplosionTime_def (W : ℝ → ℝ) (z : ℂ) :
    intrinsicChordalExplosionTime W z =
      sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | SurvivesForwardLoewnerODE W z t}) := rfl

/-- Intrinsic chordal Loewner hull $K_t(W) := \{z \in \overline{\mathbb{H}} : \tau_W(z) \le t\}$. -/
def intrinsicChordalHull (W : ℝ → ℝ) (t : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ intrinsicChordalExplosionTime W z ≤ ENNReal.ofReal t}

theorem intrinsicChordalHull_def (W : ℝ → ℝ) (t : ℝ) :
    intrinsicChordalHull W t =
      {z : ℂ | 0 ≤ z.im ∧ intrinsicChordalExplosionTime W z ≤ ENNReal.ofReal t} := rfl

@[simp, grind =]
theorem mem_intrinsicChordalHull_iff (W : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    z ∈ intrinsicChordalHull W t ↔
      0 ≤ z.im ∧ intrinsicChordalExplosionTime W z ≤ ENNReal.ofReal t := Iff.rfl

/-- Parabolic scaling $\tau_{\widetilde{W}}(z) = r^2 \tau_W(z / r)$ ($r > 0$). -/
theorem intrinsicChordalExplosionTime_scale (W : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    intrinsicChordalExplosionTime (fun s ↦ r * W (s / r ^ 2)) z =
      ENNReal.ofReal (r ^ 2) * intrinsicChordalExplosionTime W (z / (r : ℂ)) :=
  sSup_image_coe_scale hr (survivesForwardLoewnerODE_scale_iff W hr z)

/-- Intrinsic deterministic Loewner hull scaling $K_t(\widetilde{W}) = r K_{t / r^2}(W)$. -/
theorem intrinsicChordalHull_scale (W : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    intrinsicChordalHull (fun s ↦ r * W (s / r ^ 2)) t =
      dilateHull r (intrinsicChordalHull W (t / r ^ 2)) := by
  ext z; simp only [mem_intrinsicChordalHull_iff, mem_dilateHull_iff hr.ne',
    intrinsicChordalExplosionTime_scale W hr z, im_nonneg_div_ofReal_iff hr, ofReal_mul_le_iff hr]

/-- Chordal $\mathrm{SLE}_\kappa$ hull family $K_t(\omega)$ driven by $\sqrt{\kappa} B_t$. -/
def sleHullProcess {Ω : Type*} (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : Set ℂ :=
  intrinsicChordalHull (fun s : ℝ ↦ Real.sqrt κ * B s.toNNReal ω) (t : ℝ)

theorem sleHullProcess_def {Ω : Type*} (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    sleHullProcess κ B ω t =
      intrinsicChordalHull (fun s : ℝ ↦ Real.sqrt κ * B s.toNNReal ω) (t : ℝ) := rfl

@[simp, grind =]
theorem mem_sleHullProcess_iff {Ω : Type*} (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) (z : ℂ) :
    z ∈ sleHullProcess κ B ω t ↔
      z ∈ intrinsicChordalHull (fun s : ℝ ↦ Real.sqrt κ * B s.toNNReal ω) (t : ℝ) := Iff.rfl

/-- A forward chordal Loewner chain $(g_t)_{t \in T}$ driven by $W$ on $T \subseteq [0, \infty)$. -/
def IsChordalLoewnerChainOn (T : Set ℝ) (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) : Prop :=
  (∀ t ∈ T, 0 ≤ t ∧ IsCompactHHull (chordalLoewnerHull W g t ∩ upperHalfPlaneSet) ∧
    HasHydrodynamicNormalization (chordalLoewnerHull W g t) (g t) (2 * t)) ∧
  (∀ z : ℂ, 0 ≤ z.im → g 0 z = z ∧ ∀ t : ℝ≥0, (t : ℝ) ∈ T →
      (0 < chordalMinGap W g z t ↔ SurvivesForwardLoewnerODE W z t) ∧
      (0 < chordalMinGap W g z t →
        ∀ s ∈ Icc (0 : ℝ) t, SatisfiesForwardLoewnerODE W (fun u ↦ g u z) s))

@[simp, grind =]
theorem isChordalLoewnerChainOn_iff (T : Set ℝ) (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) :
    IsChordalLoewnerChainOn T W g ↔
      (∀ t ∈ T, 0 ≤ t ∧ IsCompactHHull (chordalLoewnerHull W g t ∩ upperHalfPlaneSet) ∧
        HasHydrodynamicNormalization (chordalLoewnerHull W g t) (g t) (2 * t)) ∧
      (∀ z : ℂ, 0 ≤ z.im → g 0 z = z ∧ ∀ t : ℝ≥0, (t : ℝ) ∈ T →
        (0 < chordalMinGap W g z t ↔ SurvivesForwardLoewnerODE W z t) ∧
        (0 < chordalMinGap W g z t →
          ∀ s ∈ Icc (0 : ℝ) t, SatisfiesForwardLoewnerODE W (fun u ↦ g u z) s)) := Iff.rfl

/-- Full-ray forward chordal Loewner chain on $[0, \infty)$ driven by $W$. -/
def IsChordalLoewnerChain (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) : Prop := IsChordalLoewnerChainOn (Ici 0) W g

@[simp, grind =]
theorem isChordalLoewnerChain_iff (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) :
    IsChordalLoewnerChain W g ↔ IsChordalLoewnerChainOn (Ici 0) W g := Iff.rfl

/-- Positive witness: $g_u(z) = z + (2 / z) u$ is a chordal Loewner chain on $\{0\}$ for $W = 0$. -/
theorem isChordalLoewnerChainOn_singleton_zero :
    IsChordalLoewnerChainOn {0} 0 (fun u z ↦ z + (2 / z) * (u : ℂ)) := by
  have hcomp : chordalLoewnerHull 0 (fun u z ↦ z + (2 / z) * (u : ℂ)) 0 ∩
      upperHalfPlaneSet = ∅ := by
    ext z; simp only [mem_inter_iff, mem_chordalLoewnerHull_iff, ENNReal.ofReal_zero,
      mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hτ⟩ (hz : 0 < z.im)
    have hct : Continuous fun s : ℝ ↦ z + (2 / z) * (s : ℂ) - ((0 : ℝ) : ℂ) := by fun_prop
    exact hτ.not_gt (chordalExplosionTime_pos_of_ne (by simp) (fun h0 ↦ by simp [h0] at hz)
      hct.continuousWithinAt)
  refine ⟨fun t ht ↦ ?_, fun z _ ↦ ⟨by simp, fun t ht ↦ ?_⟩⟩
  · subst ht
    have hhull : hullComplement (chordalLoewnerHull 0 (fun u z ↦ z + (2 / z) * (u : ℂ)) 0) =
        hullComplement ∅ := by
      ext z; simp only [mem_hullComplement_iff, mem_empty_iff_false, not_false_eq_true, and_true]
      exact ⟨And.left, fun hz ↦ ⟨hz, fun hk ↦ notMem_empty z (hcomp ▸ ⟨hk, hz⟩)⟩⟩
    refine ⟨le_rfl, hcomp ▸ isCompactHHull_empty, ?_⟩
    dsimp only; rw [show (fun z : ℂ ↦ z + 2 / z * ((0 : ℝ) : ℂ)) = id from funext fun _ ↦ by simp,
      mul_zero]
    simpa [hasHydrodynamicNormalization_iff, atInftyHullComplement_def, hhull] using
      hasHydrodynamicNormalization_empty_id
  · have ht0 : t = 0 := NNReal.coe_eq_zero.mp ht; subst ht0
    have hgap_eq : chordalMinGap 0 (fun u w ↦ w + (2 / w) * (u : ℂ)) z 0 = ‖z‖ := by
      simp [chordalMinGap_def]
    have hlin : ∀ z0 : ℂ, z0 ≠ 0 →
        SatisfiesForwardLoewnerODE 0 (fun u : ℝ ↦ z0 + (2 / z0) * (u : ℂ)) 0 := fun z0 hz0 ↦
      ⟨by simpa using hz0, by simpa [chordalLoewnerField_def] using
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)).const_mul (2 / z0)).const_add z0⟩
    refine ⟨?_, fun hpos s hs ↦ by
      rw [hgap_eq, norm_pos_iff] at hpos; rw [show s = 0 by simpa using hs]; exact hlin z hpos⟩
    rw [hgap_eq, norm_pos_iff]
    exact ⟨fun hz0 ↦ ⟨fun u ↦ z + (2 / z) * (u : ℂ), by simp,
      fun s hs ↦ by rw [show s = 0 by simpa using hs]; exact hlin z hz0,
      ‖z‖, norm_pos_iff.mpr hz0, fun s hs ↦ by rw [show s = 0 by simpa using hs]; simp⟩,
      fun hsurv hz0 ↦ by
        subst hz0; exact not_survivesForwardLoewnerODE_initial 0 0 (by simpa using hsurv)⟩

/-- Negative witness: $g_u(z) = z + 1$ fails the initial condition $g_0(0) = 0$. -/
theorem not_isChordalLoewnerChainOn_add_one :
    ¬ IsChordalLoewnerChainOn {0} 0 (fun _ z ↦ z + 1) := fun h ↦ by
  have h0 := (h.2 0 (by simp)).1; norm_num at h0

/-- Every full-ray chordal Loewner chain has hull family coinciding with `intrinsicChordalHull`. -/
theorem IsChordalLoewnerChain.chordalLoewnerHull_eq_intrinsic {W : ℝ → ℝ} {g : ℝ → ℂ → ℂ}
    (hg : IsChordalLoewnerChain W g) (t : ℝ) :
    chordalLoewnerHull W g t = intrinsicChordalHull W t := by
  ext z; simp only [mem_chordalLoewnerHull_iff, mem_intrinsicChordalHull_iff]
  refine and_congr_right fun hz ↦ ?_
  have heq : {u : ℝ≥0 | 0 < chordalMinGap W g z u} =
      {u : ℝ≥0 | SurvivesForwardLoewnerODE W z u} := by
    ext u; exact ((hg.2 z hz).2 u u.val_nonneg).1
  simp only [chordalExplosionTime_def, intrinsicChordalExplosionTime_def, heq]

end ForwardLoewnerODE

/-! ### Brownian path law and chordal $\mathrm{SLE}_\kappa$ diffusive scale invariance -/

section BrownianAndSLEScaling

/-- Path continuity of `IsBrownianReal` yields full path-space `AEMeasurable` via dyadics. -/
theorem IsBrownianReal.aemeasurable_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ B t ω) P := by
  let dyadic : ℕ × ℕ → ℝ≥0 := fun p ↦ (p.1 : ℝ≥0) / (2 : ℝ≥0) ^ p.2
  let M : ℕ × ℕ → Ω → ℝ := fun p ↦ (hB.aemeasurable (dyadic p)).mk (B (dyadic p))
  let idx : ℝ≥0 → ℕ → ℕ × ℕ := fun t n ↦ (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)), n)
  refine ⟨fun ω t ↦ EReal.toReal (limsup (fun n : ℕ ↦ (M (idx t n) ω : EReal)) atTop),
    Measurable.of_eval fun t ↦ measurable_ereal_toReal.comp (Measurable.limsup fun n ↦
      measurable_coe_real_ereal.comp (hB.aemeasurable _).measurable_mk), ?_⟩
  filter_upwards [hB.cont, ae_all_iff.mpr fun p ↦ (hB.aemeasurable (dyadic p)).ae_eq_mk]
    with ω hcont hM
  funext t
  have htend_t : Tendsto (fun n : ℕ ↦ dyadic (idx t n)) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle1 := Nat.floor_le (a := (2 : ℝ) ^ n * (t : ℝ)) (by positivity)
    have hlt2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, show (dyadic (idx t n) : ℝ) =
      (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) / (2 : ℝ) ^ n by simp [dyadic, idx], abs_le]
    constructor <;> field_simp [h2.ne'] <;> linarith
  have htend : Tendsto (fun n : ℕ ↦ (M (idx t n) ω : EReal)) atTop (𝓝 (B t ω : EReal)) := by
    rw [show (fun n : ℕ ↦ (M (idx t n) ω : EReal)) =
      fun n : ℕ ↦ (B (dyadic (idx t n)) ω : EReal) from funext fun n ↦ by rw [hM (idx t n)]]
    exact ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp
      ((hcont.tendsto t).comp htend_t)
  simp [htend.limsup_eq]

/-- Every `IsBrownianReal` process pushes forward to the Brownian projective limit. -/
theorem IsBrownianReal.isProjectiveLimit_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsProjectiveLimit (P.map fun ω t ↦ B t ω) projectiveFamily := fun I ↦ by
  rw [AEMeasurable.map_map_of_aemeasurable
    (Finset.measurable_restrict I).aemeasurable hB.aemeasurable_path]
  exact (hB.hasLaw I).map_eq

/-- Any two `IsBrownianReal` processes induce the identical probability law on path space. -/
theorem IsBrownianReal.identDistrib_path {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsBrownianReal B₁ P₁) (hB₂ : IsBrownianReal B₂ P₂) :
    IdentDistrib (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P₁ P₂ where
  aemeasurable_fst := hB₁.aemeasurable_path
  aemeasurable_snd := hB₂.aemeasurable_path
  map_eq := IsProjectiveLimit.unique hB₁.isProjectiveLimit_map hB₂.isProjectiveLimit_map

/-- Diffusive scaling $(r B_{t / r^2})_{t \ge 0} \stackrel{d}{=} (B_t)_{t \ge 0}$ ($r > 0$). -/
theorem identDistrib_brownianScale_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {r : ℝ} (hr : 0 < r) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ r * B (t / r.toNNReal ^ 2) ω)
      (fun ω (t : ℝ≥0) ↦ B t ω) P P := by
  let c : ℝ≥0 := (r.toNNReal ^ 2)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero 2 (Real.toNNReal_pos.mpr hr).ne')
  have hsqrt : (Real.sqrt (c : ℝ))⁻¹ = r := by
    rw [show (c : ℝ) = (r ^ 2)⁻¹ by
      simp [c, NNReal.coe_inv, NNReal.coe_pow, Real.coe_toNNReal r hr.le],
      Real.sqrt_inv, Real.sqrt_sq hr.le, inv_inv]
  have hdiv : ∀ t : ℝ≥0, c * t = t / r.toNNReal ^ 2 := fun t ↦ by simp [c, div_eq_inv_mul]
  exact (by simpa only [hsqrt, hdiv] using hB.smul hc_ne :
    IsBrownianReal (fun t ω ↦ r * B (t / r.toNNReal ^ 2) ω) P).identDistrib_path hB

/-- Diffusive scaling invariance of the chordal $\mathrm{SLE}_\kappa$ driver $\sqrt{\kappa} B_t$. -/
theorem identDistrib_sleDrivingProcess_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ r * (Real.sqrt κ * B (t / r.toNNReal ^ 2) ω))
      (fun ω (t : ℝ≥0) ↦ Real.sqrt κ * B t ω) P P := by
  have hid := (identDistrib_brownianScale_nnreal hB hr).comp
    (show Measurable fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ Real.sqrt κ * f t from
      Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t))
  exact (IdentDistrib.of_ae_eq hid.aemeasurable_fst (Eventually.of_forall fun ω ↦ funext fun t ↦ by
    dsimp only [Function.comp_apply]; ring)).symm.trans hid

/-- Scale invariance $(r K_{t / r^2})_{t \ge 0} \stackrel{d}{=} (K_t)_{t \ge 0}$ of chordal SLE. -/
theorem identDistrib_sleHullProcess_scale {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (κ : ℝ) {r : ℝ} (hr : 0 < r)
    {Φ : (ℝ≥0 → Set ℂ) → E}
    (hΦ : Measurable (fun (W : ℝ≥0 → ℝ) ↦
      Φ (fun t : ℝ≥0 ↦ intrinsicChordalHull (fun s : ℝ ↦ W s.toNNReal) (t : ℝ)))) :
    IdentDistrib
      (fun ω ↦ Φ (fun t : ℝ≥0 ↦ dilateHull r (sleHullProcess κ B ω (t / r.toNNReal ^ 2))))
      (fun ω ↦ Φ (sleHullProcess κ B ω)) P P := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hid := (identDistrib_sleDrivingProcess_scale hB κ hr).comp hΦ
  refine (IdentDistrib.of_ae_eq hid.aemeasurable_fst
    (Eventually.of_forall fun ω ↦ ?_)).symm.trans hid
  dsimp only [Function.comp_apply]; congr 1; funext t
  have hW : (fun s : ℝ ↦ r * (Real.sqrt κ * B (s.toNNReal / r.toNNReal ^ 2) ω)) =
      fun s : ℝ ↦ r * ((fun u : ℝ ↦ Real.sqrt κ * B u.toNNReal ω) (s / r ^ 2)) := funext fun s ↦ by
    have hnn : s.toNNReal / r.toNNReal ^ 2 = (s / r ^ 2).toNNReal := by
      ext; simp only [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal r hr.le, Real.coe_toNNReal']
      by_cases hs : 0 ≤ s
      · rw [max_eq_left hs, max_eq_left (div_nonneg hs hr2.le)]
      · have hs' := lt_of_not_ge hs
        rw [max_eq_right hs'.le, zero_div, max_eq_right (div_neg_of_neg_of_pos hs' hr2).le]
    rw [hnn]
  rw [hW, intrinsicChordalHull_scale (fun u : ℝ ↦ Real.sqrt κ * B u.toNNReal ω) hr (t : ℝ),
    ← show ((t / r.toNNReal ^ 2 : ℝ≥0) : ℝ) = (t : ℝ) / r ^ 2 by
      simp [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal r hr.le], ← sleHullProcess_def]

end BrownianAndSLEScaling

/-! ### $\mathrm{Aut}(\mathbb{H})$ rigidity, chordal conformal maps, and fractal preservation -/

section ChordalConformalAndFractal

/-- Automorphisms of $\mathbb{H}$ continuous on $\overline{\mathbb{H}}$ fixing $0$ and $\infty$. -/
def IsHAutomorphismFixingZeroInfty (α : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ α upperHalfPlaneSet ∧
    (∃ β : ℂ → ℂ, DifferentiableOn ℂ β upperHalfPlaneSet ∧
      MapsTo α upperHalfPlaneSet upperHalfPlaneSet ∧ MapsTo β upperHalfPlaneSet upperHalfPlaneSet ∧
      EqOn (β ∘ α) id upperHalfPlaneSet ∧ EqOn (α ∘ β) id upperHalfPlaneSet) ∧
    ContinuousOn α {z : ℂ | 0 ≤ z.im} ∧ α 0 = 0 ∧
    Tendsto α (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ)

@[simp, grind =]
theorem isHAutomorphismFixingZeroInfty_iff (α : ℂ → ℂ) :
    IsHAutomorphismFixingZeroInfty α ↔
      DifferentiableOn ℂ α upperHalfPlaneSet ∧
        (∃ β : ℂ → ℂ, DifferentiableOn ℂ β upperHalfPlaneSet ∧
          MapsTo α upperHalfPlaneSet upperHalfPlaneSet ∧
          MapsTo β upperHalfPlaneSet upperHalfPlaneSet ∧
          EqOn (β ∘ α) id upperHalfPlaneSet ∧ EqOn (α ∘ β) id upperHalfPlaneSet) ∧
        ContinuousOn α {z : ℂ | 0 ≤ z.im} ∧ α 0 = 0 ∧
        Tendsto α (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ) := Iff.rfl

/-- Automorphisms of $\mathbb{H}$ fixing $0, \infty$ equal $z \mapsto r z$ for unique $r > 0$. -/
theorem existsUnique_pos_mul_of_isHAutomorphismFixingZeroInfty {α : ℂ → ℂ}
    (hα : IsHAutomorphismFixingZeroInfty α) :
    ∃! r : ℝ, 0 < r ∧ EqOn α (fun z : ℂ ↦ (r : ℂ) * z) {z : ℂ | 0 ≤ z.im} := by
  rcases hα with ⟨hdα, ⟨β, hdβ, hmα, hmβ, hl, hr⟩, hcα, hα0, hinf⟩
  obtain ⟨rC, b, haff⟩ :=
    exists_affine_of_aut_upperHalfPlane_cobounded ⟨hdα, hdβ, hmα, hmβ, hl, hr⟩ hinf
  have hcl_H : {z : ℂ | 0 ≤ z.im} ⊆ closure upperHalfPlaneSet := by
    intro z (hz : 0 ≤ z.im); rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨z + ((ε / 2 : ℝ) : ℂ) * I, by change 0 < _; simp; linarith, ?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_ofReal_mul_I (half_pos hε)]; linarith
  have hα_cl : EqOn α (fun z : ℂ ↦ rC * z + b) {z : ℂ | 0 ≤ z.im} :=
    Set.EqOn.of_subset_closure (show EqOn α (fun z ↦ rC * z + b) upperHalfPlaneSet from haff) hcα
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      (fun _ (hz : 0 < _) ↦ hz.le) hcl_H
  have hb0 : b = 0 := by
    simpa [hα0] using (hα_cl (show (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)).symm
  have hr_pos : 0 < rC.re := by
    have hI : 0 < (α I).im := hmα (by change 0 < _; simp)
    rw [haff I (by change 0 < _; simp), hb0, add_zero] at hI; simpa using hI
  have hr_im : rC.im = 0 := by
    have hsign : ∀ s : ℝ, 0 ≤ s * rC.im := fun s ↦ by
      by_contra hlt; push Not at hlt
      set ε : ℝ := -(s * rC.im) / (2 * rC.re)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hH : ((s : ℂ) + (ε : ℂ) * I) ∈ upperHalfPlaneSet := by change 0 < _; simp [hε]
      have hpos : 0 < (rC * ((s : ℂ) + (ε : ℂ) * I) + 0).im := hb0 ▸ haff _ hH ▸ hmα hH
      have hval : (rC * ((s : ℂ) + (ε : ℂ) * I) + 0).im = s * rC.im + ε * rC.re := by
        simp [Complex.mul_im]; ring
      have hεr : ε * rC.re = -(s * rC.im) / 2 := by dsimp only [ε]; field_simp [hr_pos.ne']
      linarith
    linarith [hsign 1, hsign (-1)]
  have hα_mul : EqOn α (fun z : ℂ ↦ (rC.re : ℂ) * z) {z : ℂ | 0 ≤ z.im} := fun z hz ↦ by
    simpa [hb0, ← Complex.ext (z := rC) (w := (rC.re : ℂ)) rfl (by simp [hr_im])] using hα_cl hz
  refine ⟨rC.re, ⟨hr_pos, hα_mul⟩, fun r' ⟨_, hr'⟩ ↦ Complex.ofReal_injective ?_⟩
  simpa using (hr' (show (1 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)).symm.trans (hα_mul (by simp))

/-- Planar Jordan domain $D \subseteq \mathbb{C}$ with distinct marks $a, b \in \partial D$. -/
def IsChordalDomain (D : Set ℂ) (a b : ℂ) : Prop :=
  TauCeti.IsJordanDomain D ∧ a ∈ frontier D ∧ b ∈ frontier D ∧ a ≠ b

@[simp, grind =]
theorem isChordalDomain_iff (D : Set ℂ) (a b : ℂ) :
    IsChordalDomain D a b ↔ TauCeti.IsJordanDomain D ∧ a ∈ frontier D ∧ b ∈ frontier D ∧ a ≠ b :=
  Iff.rfl

/-- Every chordal domain is simply connected. -/
theorem IsChordalDomain.isSimplyConnected {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b) :
    IsSimplyConnected D := hD.1.isSimplyConnected

/-- Every chordal domain has compact closure. -/
theorem IsChordalDomain.isCompact_closure {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b) :
    IsCompact (closure D) := hD.1.isCompact_closure

/-- Positive witness: the unit disk $(\mathbb{D}, -1, 1)$ is a chordal domain. -/
theorem isChordalDomain_ball : IsChordalDomain (ball (0 : ℂ) 1) (-1) 1 := by
  have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  refine ⟨TauCeti.isJordanDomain_ball 0 zero_lt_one, ?_, ?_, by norm_num⟩ <;> simp [hfr]

/-- Negative witness: coinciding boundary marks $a = b$ cannot form a chordal domain. -/
theorem not_isChordalDomain_same (D : Set ℂ) (a : ℂ) : ¬ IsChordalDomain D a a :=
  fun h ↦ h.2.2.2 rfl

/-- Conformal map $\varphi : \mathbb{H} \to D$ sending $0 \mapsto a$, $\infty \mapsto b$. -/
def IsChordalConformalMap (D : Set ℂ) (a b : ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ContinuousOn φ {z : ℂ | 0 ≤ z.im} ∧ φ 0 = a ∧
    Tendsto φ (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 b) ∧
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ D ∧ ContinuousOn ψ (closure D \ {b}) ∧
      MapsTo φ upperHalfPlaneSet D ∧ MapsTo φ {z : ℂ | 0 ≤ z.im} (closure D \ {b}) ∧
      MapsTo ψ D upperHalfPlaneSet ∧ EqOn (ψ ∘ φ) id {z : ℂ | 0 ≤ z.im} ∧
      EqOn (φ ∘ ψ) id (closure D \ {b}) ∧ Tendsto ψ (𝓝[D] b) (cobounded ℂ)

@[simp, grind =]
theorem isChordalConformalMap_iff (D : Set ℂ) (a b : ℂ) (φ : ℂ → ℂ) :
    IsChordalConformalMap D a b φ ↔
      DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ContinuousOn φ {z : ℂ | 0 ≤ z.im} ∧ φ 0 = a ∧
        Tendsto φ (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 b) ∧
        ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ D ∧ ContinuousOn ψ (closure D \ {b}) ∧
          MapsTo φ upperHalfPlaneSet D ∧ MapsTo φ {z : ℂ | 0 ≤ z.im} (closure D \ {b}) ∧
          MapsTo ψ D upperHalfPlaneSet ∧ EqOn (ψ ∘ φ) id {z : ℂ | 0 ≤ z.im} ∧
          EqOn (φ ∘ ψ) id (closure D \ {b}) ∧ Tendsto ψ (𝓝[D] b) (cobounded ℂ) := Iff.rfl

/-- Positive witness: the Cayley map is chordal conformal on $(\mathbb{D}, -1, 1)$. -/
theorem isChordalConformalMap_cayley :
    IsChordalConformalMap (ball (0 : ℂ) 1) (-1) 1 (fun z : ℂ ↦ (z - I) / (z + I)) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  refine ⟨TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hz : 0 < _) ↦ hz.le,
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.continuousOn, by simp,
    TauCeti.tendsto_sub_I_div_add_I_cobounded.mono_left inf_le_left,
    fun w : ℂ ↦ I * (1 + w) / (1 - w),
    fun w hw ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      (by rintro rfl; simp at hw)).differentiableAt.differentiableWithinAt,
    fun w hw ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw.2).continuousAt.continuousWithinAt,
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo,
    hcl.symm ▸ TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo,
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo,
    fun z hz ↦ TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg hz),
    fun w hw ↦ by
      dsimp only [Function.comp_apply, id_eq]; field_simp [sub_ne_zero.mpr (Ne.symm hw.2)]; ring,
    TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.mono_left
      (nhdsWithin_mono _ fun w hw ↦ by rintro rfl; simp at hw)⟩

/-- Negative witness: no constant map is a chordal conformal isomorphism. -/
theorem not_isChordalConformalMap_const (D : Set ℂ) (a b c : ℂ) :
    ¬ IsChordalConformalMap D a b (fun _ ↦ c) := by
  rintro ⟨_, _, _, _, ψ, _, _, _, _, _, hleft, _⟩
  exact zero_ne_one ((hleft (show (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)).symm.trans
    (hleft (show (1 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)))

/-- Chordal conformal maps restrict to bijections $\mathbb{H} \xrightarrow{\sim} D$. -/
theorem IsChordalConformalMap.bijOn_upperHalfPlaneSet {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) : BijOn φ upperHalfPlaneSet D := by
  rcases hφ with ⟨_, _, _, _, ψ, hdψ, _, hm, _, hmψ, hl, hr, htψ⟩
  have hsubD : D ⊆ closure D \ {b} := fun w hw ↦ ⟨subset_closure hw, fun h ↦ by
    subst h
    have hlim := (continuous_norm.tendsto _).comp (hdψ.continuousOn w hw)
    have htψ' : Tendsto (norm ∘ ψ) (𝓝[D] w) atTop :=
      tendsto_comap_iff.mp ((comap_norm_atTop (E := ℂ)).symm ▸ htψ)
    obtain ⟨_, h1, h2⟩ := (nhdsWithin_neBot_of_mem hw).nonempty_of_mem
      ((htψ'.eventually (eventually_gt_atTop (‖ψ w‖ + 1))).and
        (hlim.eventually (Iio_mem_nhds (lt_add_one ‖ψ w‖))))
    exact (h1.trans h2).false⟩
  refine ⟨hm, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ⟨ψ w, hmψ hw, hr (hsubD hw)⟩⟩
  have h1 := hl (show 0 < z₁.im from hz₁).le; have h2 := hl (show 0 < z₂.im from hz₂).le
  dsimp only [Function.comp_apply, id_eq] at h1 h2; rw [← h1, ← h2, heq]

/-- Chordal conformal maps biject $\overline{\mathbb{H}}$ onto $\overline{D} \setminus \{b\}$. -/
theorem IsChordalConformalMap.bijOn_closedUpperHalfPlane {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) :
    BijOn φ {z : ℂ | 0 ≤ z.im} (closure D \ {b}) := by
  rcases hφ with ⟨_, _, _, _, ψ, _, hcψ, _, hmc, hmψ, hl, hr, _⟩
  have hcl : closure upperHalfPlaneSet ⊆ {z : ℂ | 0 ≤ z.im} :=
    (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
      fun _ (hz : 0 < _) ↦ hz.le
  refine ⟨hmc, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ⟨ψ w, hcl ?_, hr hw⟩⟩
  · have h1 := hl hz₁; have h2 := hl hz₂
    dsimp only [Function.comp_apply, id_eq] at h1 h2; rw [← h1, ← h2, heq]
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcψ w hw) ε hε
    obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp hw.1 (min δ (dist w b))
      (lt_min hδ (dist_pos.mpr hw.2))
    have hy_nb : y ≠ b := fun h ↦ by subst h; linarith [min_le_right δ (dist w y)]
    rw [dist_comm] at hyd; refine ⟨ψ y, hmψ hyD, ?_⟩; rw [dist_comm]
    exact hball ⟨subset_closure hyD, hy_nb⟩ (lt_of_lt_of_le hyd (min_le_left _ _))

/-- Chordal conformal maps tend to $b$ as $z \to \infty$ in $\overline{\mathbb{H}}$. -/
theorem IsChordalConformalMap.tendsto_atTop_closedUpperHalfPlane {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) :
    Tendsto φ (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 b) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ :=
    Filter.mem_inf_iff.mp (Metric.tendsto_nhds.mp hφ.2.2.2.1 (ε / 2) (half_pos hε))
  rw [← comap_norm_atTop] at hS₁
  obtain ⟨R, hR, hRS₁⟩ := Filter.mem_comap.mp hS₁; obtain ⟨R₀, hR₀⟩ := Filter.mem_atTop_sets.mp hR
  filter_upwards [((eventually_ge_atTop (max R₀ 0 + 1)).comap (norm : ℂ → ℝ)).filter_mono
      (by rw [comap_norm_atTop]; exact inf_le_left),
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hz ↦ hz)] with z hnorm_z
    (hz_im : 0 ≤ z.im)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hφ.2.1 z hz_im) (ε / 2) (half_pos hε)
  set η : ℝ := min (δ / 2) (1 / 2); have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
  set w : ℂ := z + (η : ℂ) * I
  have hw_H : w ∈ upperHalfPlaneSet := by
    change 0 < w.im; simp [w, add_pos_of_nonneg_of_pos hz_im hη]
  have hw_norm : R₀ ≤ ‖w‖ := by
    have htri : ‖z‖ - ‖(η : ℂ) * I‖ ≤ ‖w‖ := by
      simpa [w, sub_neg_eq_add, norm_neg] using norm_sub_norm_le z (-(η : ℂ) * I)
    rw [norm_ofReal_mul_I hη] at htri
    linarith [show max R₀ 0 + 1 ≤ ‖z‖ from hnorm_z, le_max_left R₀ 0, min_le_right (δ / 2) (1 / 2)]
  have hw_b : dist (φ w) b < ε / 2 := by
    have hm : w ∈ S₁ ∩ S₂ := ⟨hRS₁ (hR₀ _ hw_norm), hS₂ hw_H⟩; rwa [← hsub] at hm
  have hw_z : dist (φ w) (φ z) < ε / 2 := hcont (show 0 ≤ w.im from hw_H.le) (by
    rw [dist_eq_norm, show w - z = (η : ℂ) * I by simp [w], norm_ofReal_mul_I hη]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  linarith [dist_triangle_left (φ z) b (φ w)]

/-- Two chordal conformal maps onto $(D, a, b)$ differ by a unique dilation $z \mapsto r z$. -/
theorem existsUnique_pos_mul_of_isChordalConformalMap {D : Set ℂ} {a b : ℂ} {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : IsChordalConformalMap D a b φ₁) (hφ₂ : IsChordalConformalMap D a b φ₂) :
    ∃! r : ℝ, 0 < r ∧ ∀ z ∈ {w : ℂ | 0 ≤ w.im}, φ₂ z = φ₁ ((r : ℂ) * z) := by
  have hb₂ := hφ₂.bijOn_upperHalfPlaneSet
  rcases hφ₁ with ⟨hd₁, _, h0₁, _, ψ₁, hdψ₁, hcψ₁, hm₁, _, hmψ₁, hl₁, hr₁, htψ₁⟩
  rcases hφ₂ with ⟨hd₂, hc₂, h0₂, ht₂, ψ₂, hdψ₂, _, hm₂, hmc₂, hmψ₂, hl₂, hr₂, _⟩
  have hsubD : D ⊆ closure D \ {b} := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hb₂.surjOn hw; exact hmc₂ (show (0 : ℝ) ≤ z.im from le_of_lt hz)
  have hψ₁a : ψ₁ a = 0 := by simpa [h0₁] using hl₁ (show (0 : ℂ) ∈ {w : ℂ | 0 ≤ w.im} by simp)
  have haut : IsHAutomorphismFixingZeroInfty (ψ₁ ∘ φ₂) :=
    ⟨hdψ₁.comp hd₂ hm₂, ⟨ψ₂ ∘ φ₁, hdψ₂.comp hd₁ hm₁, hmψ₁.comp hm₂, hmψ₂.comp hm₁,
      fun z hz ↦ by dsimp only [Function.comp_apply, id_eq]
                    rw [show φ₁ (ψ₁ (φ₂ z)) = φ₂ z from hr₁ (hsubD (hm₂ hz))]
                    exact hl₂ (show 0 < z.im from hz).le,
      fun z hz ↦ by dsimp only [Function.comp_apply, id_eq]
                    rw [show φ₂ (ψ₂ (φ₁ z)) = φ₁ z from hr₂ (hsubD (hm₁ hz))]
                    exact hl₁ (show 0 < z.im from hz).le⟩,
      hcψ₁.comp hc₂ hmc₂, by simp [h0₂, hψ₁a],
      htψ₁.comp (tendsto_nhdsWithin_iff.mpr ⟨ht₂, eventually_inf_principal.mpr
        (Eventually.of_forall hm₂)⟩)⟩
  obtain ⟨r, ⟨hr_pos, hr_eq⟩, huniq⟩ := existsUnique_pos_mul_of_isHAutomorphismFixingZeroInfty haut
  refine ⟨r, ⟨hr_pos, fun z hz ↦ ?_⟩, fun r' ⟨hr'_pos, hr'⟩ ↦ huniq r' ⟨hr'_pos, fun z hz ↦ ?_⟩⟩
  · rw [← show φ₁ (ψ₁ (φ₂ z)) = φ₂ z from hr₁ (hmc₂ hz),
      show ψ₁ (φ₂ z) = (r : ℂ) * z from hr_eq hz]
  · dsimp only [Function.comp_apply]; rw [hr' z hz]
    exact hl₁ (by change 0 ≤ ((r' : ℂ) * z).im; simp [mul_nonneg hr'_pos.le hz])

/-- Chordal $\mathrm{SLE}_\kappa$ hull process $(\varphi(K_t))_{t \ge 0}$ in $(D, a, b)$. -/
def transportedSLEHullProcess {Ω : Type*} (φ : ℂ → ℂ) (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : ℝ≥0) : Set ℂ := φ '' sleHullProcess κ B ω t

theorem transportedSLEHullProcess_def {Ω : Type*} (φ : ℂ → ℂ) (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : ℝ≥0) : transportedSLEHullProcess φ κ B ω t = φ '' sleHullProcess κ B ω t := rfl

@[simp, grind =]
theorem mem_transportedSLEHullProcess_iff {Ω : Type*} (φ : ℂ → ℂ) (κ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) (w : ℂ) :
    w ∈ transportedSLEHullProcess φ κ B ω t ↔ ∃ z ∈ sleHullProcess κ B ω t, φ z = w := Iff.rfl

/-- Conformal domain well-posedness of chordal $\mathrm{SLE}_\kappa$ on $(D, a, b)$. -/
theorem sle_conformalDomain_wellPosedness {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (κ : ℝ)
    {D : Set ℂ} {a b : ℂ} {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : IsChordalConformalMap D a b φ₁) (hφ₂ : IsChordalConformalMap D a b φ₂)
    {Ψ : (ℝ≥0 → Set ℂ) → E}
    (hΨ : Measurable (fun (W : ℝ≥0 → ℝ) ↦
      Ψ (fun t : ℝ≥0 ↦ φ₁ '' intrinsicChordalHull (fun s : ℝ ↦ W s.toNNReal) (t : ℝ)))) :
    ∃! r : ℝ, 0 < r ∧ (∀ z ∈ {w : ℂ | 0 ≤ w.im}, φ₂ z = φ₁ ((r : ℂ) * z)) ∧
      IdentDistrib
        (fun ω ↦ Ψ (fun t : ℝ≥0 ↦ transportedSLEHullProcess φ₂ κ B ω (t / r.toNNReal ^ 2)))
        (fun ω ↦ Ψ (transportedSLEHullProcess φ₁ κ B ω)) P P := by
  obtain ⟨r, ⟨hr_pos, hr_eq⟩, huniq⟩ := existsUnique_pos_mul_of_isChordalConformalMap hφ₁ hφ₂
  refine ⟨r, ⟨hr_pos, hr_eq, ?_⟩, fun r' ⟨hr'_pos, hr'_eq, _⟩ ↦ huniq r' ⟨hr'_pos, hr'_eq⟩⟩
  have hid := identDistrib_sleHullProcess_scale hB κ hr_pos (Φ := fun H ↦ Ψ (fun t ↦ φ₁ '' H t)) hΨ
  refine (IdentDistrib.of_ae_eq hid.aemeasurable_fst
    (Eventually.of_forall fun ω ↦ ?_)).symm.trans hid
  dsimp only; congr 1; funext t; ext w
  simp only [mem_transportedSLEHullProcess_iff, dilateHull_def, mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, h1⟩, h2⟩ ↦ ⟨z, hz, by rw [← h2, ← h1, hr_eq z hz.1]⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨(r : ℂ) * z, ⟨z, hz, rfl⟩, by rw [← h, hr_eq z hz.1]⟩⟩

/-- Conformal well-posedness of chordal $\mathrm{SLE}_\kappa$ on $(\mathbb{D}, -1, 1)$. -/
theorem unitDisc_sle_conformalDomain_wellPosedness {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (κ : ℝ)
    {φ : ℂ → ℂ} (hφ : IsChordalConformalMap (ball (0 : ℂ) 1) (-1) 1 φ)
    {Ψ : (ℝ≥0 → Set ℂ) → E}
    (hΨ : Measurable fun W : ℝ≥0 → ℝ ↦ Ψ fun t ↦
      (fun z : ℂ ↦ (z - I) / (z + I)) '' intrinsicChordalHull (fun s ↦ W s.toNNReal) t) :
    ∃! r : ℝ, 0 < r ∧
      (∀ z ∈ {w : ℂ | 0 ≤ w.im}, φ z = ((r : ℂ) * z - I) / ((r : ℂ) * z + I)) ∧
      IdentDistrib (fun ω ↦ Ψ fun t ↦ transportedSLEHullProcess φ κ B ω (t / r.toNNReal ^ 2))
        (fun ω ↦ Ψ (transportedSLEHullProcess (fun z : ℂ ↦ (z - I) / (z + I)) κ B ω)) P P :=
  sle_conformalDomain_wellPosedness hB κ isChordalConformalMap_cayley hφ hΨ

/-- Chordal conformal maps $\varphi : \mathbb{H} \to D$ preserve `dimH` on $\mathbb{H}$. -/
theorem IsChordalConformalMap.dimH_image_eq {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) {S : Set ℂ} (hS : S ⊆ upperHalfPlaneSet) :
    dimH (φ '' S) = dimH S := by
  have hinj : InjOn φ upperHalfPlaneSet := hφ.bijOn_upperHalfPlaneSet.injOn
  refine le_antisymm (hφ.1.mono hS).dimH_image_le ?_
  have hinv : DifferentiableOn ℂ (Function.invFunOn φ upperHalfPlaneSet) (φ '' S) :=
    (hφ.1.invFunOn isOpen_upperHalfPlaneSet hinj).mono (image_mono hS)
  simpa [hinj.leftInvOn_invFunOn.image_image' hS] using hinv.dimH_image_le

/-- Chordal conformal maps $\varphi : \mathbb{H} \to D$ preserve nullity on $\mathbb{H}$. -/
theorem IsChordalConformalMap.volume_image_eq_zero {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) {S : Set ℂ} (hS : S ⊆ upperHalfPlaneSet)
    (hvol : volume S = 0) : volume (φ '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hφ.1.restrictScalars ℝ).mono hS) hvol

end ChordalConformalAndFractal

end ProbabilityTheory
