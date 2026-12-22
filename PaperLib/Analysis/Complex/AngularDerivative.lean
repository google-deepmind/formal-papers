module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Dynamics.HolomorphicSemigroup.BerksonPorta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

/-!
# Generalized Schwarz Lemma, Julia–Carathéodory Theorem, and Denjoy–Wolff Theorem

Boundary regularity and iteration dynamics for holomorphic self-maps of `Metric.ball (0 : ℂ) 1`:

1. **Generalized Schwarz Lemma** (`norm_le_div_of_mapsTo_ball`,
   `norm_le_mul_div_of_mapsTo_ball_zero`).
2. **Stolz regions, nontangential limits, angular derivatives, and lower dilation limit**
   (`stolzRegion`, `HasNontangentialLimit`, `HasAngularDerivAt`, `lowerDilationLim`).
3. **Julia's Lemma and the Julia–Carathéodory Theorem** (`julia_lemma`, `julia_caratheodory_tfae`,
   `julia_caratheodory_eq`, `HasAngularDerivAt.eq_mul_lowerDilationLim`), proved in Lean with
   standard axioms via the
   Schwarz–Pick inequality and the Herglotz integral representation.
4. **Elliptic automorphisms and the Denjoy–Wolff Theorem** (`IsEllipticAut`,
   `isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one`, `denjoy_wolff`,
   `eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt`).

## References

* Marco Abate, *Multipoint Julia theorems*, arXiv:2101.03559 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal ENNReal

namespace Complex

/-! ### Section 1: Generalized Schwarz Lemma -/

section GeneralizedSchwarz

private lemma norm_moebius_add_le {ξ a : ℂ} (hξ : ‖ξ‖ < 1) (ha : ‖a‖ < 1) :
    ‖(ξ + a) / (1 + starRingEnd ℂ a * ξ)‖ ≤ (‖ξ‖ + ‖a‖) / (1 + ‖ξ‖ * ‖a‖) := by
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a * ξ‖ := by
    simpa [sub_neg_eq_add, map_neg] using
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hξ.le
        (show ‖-a‖ < 1 by simpa using ha)
  rw [norm_div, div_le_div_iff₀ hden_pos (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
  have hdef : ‖(1 : ℂ) + starRingEnd ℂ a * ξ‖ ^ 2 - ‖ξ + a‖ ^ 2 =
      (1 - ‖ξ‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ξ (-a)
  have hD : 0 < (1 - ‖ξ‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
    mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hξ)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
  have htri : ‖ξ + a‖ ^ 2 ≤ (‖ξ‖ + ‖a‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le ξ a)
  nlinarith

/-- **Generalized Schwarz Lemma** for holomorphic self-maps of `Metric.ball (0 : ℂ) 1` without
assuming `φ 0 = 0`: for every `z ∈ ball 0 1`, `‖φ z‖ ≤ (‖z‖ + ‖φ 0‖) / (1 + ‖z‖ * ‖φ 0‖)`. -/
theorem norm_le_div_of_mapsTo_ball {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ (‖z‖ + ‖φ 0‖) / (1 + ‖z‖ * ‖φ 0‖) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps h0)
  have hsp : TauCeti.pseudoHyperbolicExpr (φ z) (φ 0) ≤ ‖z‖ := by
    simpa using TauCeti.pseudoHyperbolicExpr_map_le hφ hmaps hz h0
  set ξ : ℂ := (φ z - φ 0) / (1 - starRingEnd ℂ (φ 0) * φ z) with hξ_def
  have hξ_norm : ‖ξ‖ ≤ ‖z‖ := by rwa [TauCeti.pseudoHyperbolicExpr_def] at hsp
  have hinv : (ξ + φ 0) / (1 + starRingEnd ℂ (φ 0) * ξ) = φ z := by
    simpa [hξ_def, sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hmaps hz)
  calc ‖φ z‖ = ‖(ξ + φ 0) / (1 + starRingEnd ℂ (φ 0) * ξ)‖ := by rw [hinv]
    _ ≤ (‖ξ‖ + ‖φ 0‖) / (1 + ‖ξ‖ * ‖φ 0‖) :=
        norm_moebius_add_le (hξ_norm.trans_lt (mem_ball_zero_iff.mp hz)) ha
    _ ≤ (‖z‖ + ‖φ 0‖) / (1 + ‖z‖ * ‖φ 0‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha]

/-- **Origin-fixing Generalized Schwarz Lemma**: if `φ` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` fixing `0` that is not a rotation on `ball 0 1`, then for every
`z ∈ ball 0 1`, `‖φ z‖ ≤ ‖z‖ * (‖z‖ + ‖deriv φ 0‖) / (1 + ‖z‖ * ‖deriv φ 0‖)`. -/
theorem norm_le_mul_div_of_mapsTo_ball_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (h0 : φ 0 = 0)
    (hnotrot : ∀ c : ℂ, ‖c‖ = 1 → ¬ EqOn φ (fun z ↦ c * z) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ ‖z‖ * (‖z‖ + ‖deriv φ 0‖) / (1 + ‖z‖ * ‖deriv φ 0‖) := by
  have hg_diff : DifferentiableOn ℂ (dslope φ 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  have hmaps_cl : MapsTo φ (ball 0 1) (closedBall (φ 0) 1) :=
    h0.symm ▸ fun _ hw ↦ ball_subset_closedBall (hmaps hw)
  have hg_maps : MapsTo (dslope φ 0) (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    refine (show ‖dslope φ 0 w‖ ≤ 1 by
      simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hφ hmaps_cl hw).lt_of_ne fun heq ↦ ?_
    obtain ⟨c, hc, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hφ hmaps_cl ⟨w, hw, by simpa using heq⟩
    exact hnotrot c (by simpa using hc) fun u hu ↦ by simpa [h0, mul_comm] using haff hu
  have hbound := norm_le_div_of_mapsTo_ball hg_diff hg_maps hz
  rw [dslope_same] at hbound
  rcases eq_or_ne z 0 with rfl | hne
  · simp [h0]
  · rw [show ‖φ z‖ = ‖z‖ * ‖dslope φ 0 z‖ by
      rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero, sub_zero, norm_div,
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hne)], mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg z)

end GeneralizedSchwarz

/-! ### Section 2: Stolz Regions, Nontangential Limits, and Angular Derivatives -/

section StolzAndAngularDeriv

/-- The **Stolz region** (nontangential approach region) at boundary point `ω` with aperture
parameter `M`: `{z ∈ ball 0 1 | ‖ω - z‖ < M * (1 - ‖z‖)}`. -/
def stolzRegion (ω : ℂ) (M : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖ω - z‖ < M * (1 - ‖z‖)}

/-- Defining formula for `Complex.stolzRegion`. -/
theorem stolzRegion_def (ω : ℂ) (M : ℝ) :
    stolzRegion ω M = {z ∈ ball (0 : ℂ) 1 | ‖ω - z‖ < M * (1 - ‖z‖)} := by rfl

/-- Membership characterization for `Complex.stolzRegion`. -/
@[simp, grind =]
theorem mem_stolzRegion_iff {ω z : ℂ} {M : ℝ} :
    z ∈ stolzRegion ω M ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖ω - z‖ < M * (1 - ‖z‖) := Iff.rfl

/-- Every Stolz region is contained in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem stolzRegion_subset_ball (ω : ℂ) (M : ℝ) :
    stolzRegion ω M ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1

private lemma sub_ne_zero_of_norm_eq_one {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    u - z ≠ 0 := fun h0 ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, hu])

private lemma conj_mul_self_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    starRingEnd ℂ u * u = 1 := by rw [Complex.conj_mul', hu]; norm_num

private lemma norm_ofReal_mul {r : ℝ} (hr : 0 ≤ r) {ω : ℂ} (hω : ‖ω‖ = 1) :
    ‖(r : ℂ) * ω‖ = r := by rw [norm_mul, norm_real, Real.norm_of_nonneg hr, hω, mul_one]

private lemma norm_sub_ofReal_mul {r : ℝ} (hr : r ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) :
    ‖ω - (r : ℂ) * ω‖ = 1 - r := by
  rw [show ω - (r : ℂ) * ω = ((1 - r : ℝ) : ℂ) * ω by push_cast; ring,
    norm_ofReal_mul (sub_nonneg.mpr hr) hω]

private lemma one_sub_norm_le_norm_sub {u z : ℂ} (hu : ‖u‖ = 1) : 1 - ‖z‖ ≤ ‖u - z‖ := by
  have := norm_sub_norm_le u z; rwa [hu] at this

private lemma tendsto_stolz_sub_zero (ω : ℂ) (M : ℝ) :
    Tendsto (fun z : ℂ ↦ ω - z) (𝓝[stolzRegion ω M] ω) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := ω)).sub
    ((tendsto_id (x := 𝓝 ω)).mono_left nhdsWithin_le_nhds)

private lemma differentiableOn_cayley {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) {η : ℂ} (hη : ‖η‖ = 1) :
    DifferentiableOn ℂ (fun z ↦ (η + φ z) / (η - φ z)) (ball 0 1) :=
  ((differentiableOn_const η).add hφ).div ((differentiableOn_const η).sub hφ)
    fun _ hz ↦ sub_ne_zero_of_norm_eq_one hη (hmaps hz)

/-- For `‖ω‖ = 1` and `M > 1`, every radial point `r * ω` with `0 ≤ r < 1` lies in
`stolzRegion ω M`. -/
theorem mul_mem_stolzRegion {ω : ℂ} (hω : ‖ω‖ = 1) {M : ℝ} (hM : 1 < M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) * ω ∈ stolzRegion ω M := by
  refine ⟨by rw [mem_ball_zero_iff, norm_ofReal_mul hr0 hω]; exact hr1, ?_⟩
  rw [norm_sub_ofReal_mul hr1.le hω, norm_ofReal_mul hr0 hω]; nlinarith

/-- For `‖ω‖ = 1` and `M > 1`, the within-Stolz-region neighborhood filter at `ω` is nontrivial. -/
theorem stolzRegion_nhdsWithin_neBot {ω : ℂ} (hω : ‖ω‖ = 1) {M : ℝ} (hM : 1 < M) :
    (𝓝[stolzRegion ω M] ω).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]; intro ε hε
  set r : ℝ := max 0 (1 - ε / 2)
  have hr1 : r < 1 := max_lt one_pos (by linarith)
  refine ⟨(r : ℂ) * ω, mul_mem_stolzRegion hω hM (le_max_left _ _) hr1, ?_⟩
  rw [dist_eq_norm, norm_sub_ofReal_mul hr1.le hω]; linarith [le_max_right (0 : ℝ) (1 - ε / 2)]

/-- For `‖ω‖ = 1` and `z ∈ stolzRegion ω M`, every point on the half-open segment `(ω, z]` lies in
`stolzRegion ω M`. -/
theorem segment_mem_stolzRegion {ω z : ℂ} (hω : ‖ω‖ = 1) {M : ℝ}
    (hz : z ∈ stolzRegion ω M) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * ω + (t : ℂ) * z ∈ stolzRegion ω M := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hnorm_le : ‖((1 - t : ℝ) : ℂ) * ω + (t : ℂ) * z‖ ≤ (1 - t) + t * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_ofReal_mul (sub_nonneg.mpr ht1) hω, norm_mul, norm_real, Real.norm_of_nonneg ht0.le])
  have hM0 : 0 < M := by nlinarith [hz.2, norm_nonneg (ω - z), sub_pos.mpr hz1]
  have hsub : ‖ω - (((1 - t : ℝ) : ℂ) * ω + (t : ℂ) * z)‖ = t * ‖ω - z‖ := by
    rw [show ω - (((1 - t : ℝ) : ℂ) * ω + (t : ℂ) * z) = (t : ℂ) * (ω - z) by push_cast; ring,
      norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
  refine ⟨by rw [mem_ball_zero_iff]; nlinarith, ?_⟩
  rw [hsub]; nlinarith [mul_lt_mul_of_pos_left hz.2 ht0]

/-- A function `f : ℂ → ℂ` has **nontangential limit** `L` at `ω` if `f z → L` as `z → ω` within
every Stolz region `stolzRegion ω M` (`M > 1`). -/
def HasNontangentialLimit (f : ℂ → ℂ) (ω L : ℂ) : Prop :=
  ∀ M > 1, Tendsto f (𝓝[stolzRegion ω M] ω) (𝓝 L)

/-- Defining formula for `Complex.HasNontangentialLimit`. -/
theorem hasNontangentialLimit_def (f : ℂ → ℂ) (ω L : ℂ) :
    HasNontangentialLimit f ω L ↔ ∀ M > 1, Tendsto f (𝓝[stolzRegion ω M] ω) (𝓝 L) := Iff.rfl

/-- Characterization of `Complex.HasNontangentialLimit`. -/
@[simp, grind =]
theorem hasNontangentialLimit_iff {f : ℂ → ℂ} {ω L : ℂ} :
    HasNontangentialLimit f ω L ↔ ∀ M > 1, Tendsto f (𝓝[stolzRegion ω M] ω) (𝓝 L) := Iff.rfl

/-- A nontangential limit at `ω ∈ sphere 0 1` implies the corresponding radial limit as `r → 1⁻`. -/
theorem HasNontangentialLimit.tendsto_radial {f : ℂ → ℂ} {ω L : ℂ} (hω : ‖ω‖ = 1)
    (hf : HasNontangentialLimit f ω L) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ω)) (𝓝[<] 1) (𝓝 L) :=
  (hf 2 one_lt_two).comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const ω,
     by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        exact mul_mem_stolzRegion hω one_lt_two hr0.le hr1⟩)

/-- Nontangential limits at a point of the unit circle are unique. -/
theorem HasNontangentialLimit.unique {f : ℂ → ℂ} {ω L₁ L₂ : ℂ} (hω : ‖ω‖ = 1)
    (h₁ : HasNontangentialLimit f ω L₁) (h₂ : HasNontangentialLimit f ω L₂) : L₁ = L₂ := by
  have : (𝓝[stolzRegion ω 2] ω).NeBot := stolzRegion_nhdsWithin_neBot hω one_lt_two
  exact tendsto_nhds_unique (h₁ 2 one_lt_two) (h₂ 2 one_lt_two)

/-- Positive witness for `Complex.HasNontangentialLimit`: every constant function has itself as
nontangential limit at every point. -/
theorem hasNontangentialLimit_const (c ω : ℂ) : HasNontangentialLimit (fun _ ↦ c) ω c :=
  fun _ _ ↦ tendsto_const_nhds

/-- Positive witness for `Complex.HasNontangentialLimit`: the identity function has nontangential
limit `ω` at `ω`. -/
theorem hasNontangentialLimit_id (ω : ℂ) : HasNontangentialLimit id ω ω :=
  fun _ _ ↦ tendsto_id.mono_left nhdsWithin_le_nhds

/-- Negative witness for `Complex.HasNontangentialLimit`: the constant function `0` does not have
nontangential limit `1` at `1`. -/
theorem not_hasNontangentialLimit_zero_one :
    ¬ HasNontangentialLimit (fun _ ↦ (0 : ℂ)) 1 1 := fun h ↦
  zero_ne_one (HasNontangentialLimit.unique norm_one (hasNontangentialLimit_const 0 1) h)

/-- A map `φ : ℂ → ℂ` has **angular derivative** `c` at `ω` with boundary value `η` if
`‖ω‖ = 1`, `‖η‖ = 1`, and the difference quotient `(η - φ z) / (ω - z)` has nontangential limit
`c` at `ω`. -/
def HasAngularDerivAt (φ : ℂ → ℂ) (ω η c : ℂ) : Prop :=
  ‖ω‖ = 1 ∧ ‖η‖ = 1 ∧ HasNontangentialLimit (fun z ↦ (η - φ z) / (ω - z)) ω c

/-- Defining formula for `Complex.HasAngularDerivAt`. -/
theorem hasAngularDerivAt_def (φ : ℂ → ℂ) (ω η c : ℂ) :
    HasAngularDerivAt φ ω η c ↔
      ‖ω‖ = 1 ∧ ‖η‖ = 1 ∧ HasNontangentialLimit (fun z ↦ (η - φ z) / (ω - z)) ω c := Iff.rfl

/-- Characterization of `Complex.HasAngularDerivAt`. -/
@[simp, grind =]
theorem hasAngularDerivAt_iff {φ : ℂ → ℂ} {ω η c : ℂ} :
    HasAngularDerivAt φ ω η c ↔
      ‖ω‖ = 1 ∧ ‖η‖ = 1 ∧ HasNontangentialLimit (fun z ↦ (η - φ z) / (ω - z)) ω c := Iff.rfl

/-- If `φ` has angular derivative `c` at `ω` with boundary value `η`, then `φ` has nontangential
limit `η` at `ω`. -/
theorem HasAngularDerivAt.hasNontangentialLimit {φ : ℂ → ℂ} {ω η c : ℂ}
    (h : HasAngularDerivAt φ ω η c) : HasNontangentialLimit φ ω η := fun M hM ↦ by
  refine (show Tendsto (fun z : ℂ ↦ η - (ω - z) * ((η - φ z) / (ω - z)))
      (𝓝[stolzRegion ω M] ω) (𝓝 η) by
    simpa using (tendsto_const_nhds (x := η)).sub ((tendsto_stolz_sub_zero ω M).mul (h.2.2 M hM)))
    |>.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz
                  rw [mul_div_cancel₀ _ (sub_ne_zero_of_norm_eq_one h.1 hz.1), sub_sub_cancel])

/-- Radial difference-quotient corollary of `Complex.HasAngularDerivAt`. -/
theorem HasAngularDerivAt.tendsto_radial_div {φ : ℂ → ℂ} {ω η c : ℂ}
    (h : HasAngularDerivAt φ ω η c) :
    Tendsto (fun r : ℝ ↦ (η - φ ((r : ℂ) * ω)) / (ω - (r : ℂ) * ω)) (𝓝[<] 1) (𝓝 c) :=
  h.2.2.tendsto_radial h.1

/-- Uniqueness of the boundary value `η` in `Complex.HasAngularDerivAt`. -/
theorem HasAngularDerivAt.unique_limit {φ : ℂ → ℂ} {ω η₁ η₂ c₁ c₂ : ℂ}
    (h₁ : HasAngularDerivAt φ ω η₁ c₁) (h₂ : HasAngularDerivAt φ ω η₂ c₂) : η₁ = η₂ :=
  h₁.hasNontangentialLimit.unique h₁.1 h₂.hasNontangentialLimit

/-- Uniqueness of the angular derivative `c` in `Complex.HasAngularDerivAt`. -/
theorem HasAngularDerivAt.unique_deriv {φ : ℂ → ℂ} {ω η₁ η₂ c₁ c₂ : ℂ}
    (h₁ : HasAngularDerivAt φ ω η₁ c₁) (h₂ : HasAngularDerivAt φ ω η₂ c₂) : c₁ = c₂ := by
  obtain rfl := h₁.unique_limit h₂; exact h₁.2.2.unique h₁.1 h₂.2.2

/-- Positive witness for `Complex.HasAngularDerivAt`: the identity map has angular derivative `1`
at every point of the unit circle. -/
theorem hasAngularDerivAt_id {ω : ℂ} (hω : ‖ω‖ = 1) : HasAngularDerivAt id ω ω 1 :=
  ⟨hω, hω, fun _ _ ↦ tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (div_self (sub_ne_zero_of_norm_eq_one hω hz.1)).symm)⟩

/-- Negative witness for `Complex.HasAngularDerivAt`: the constant zero map has no angular
derivative at `1`. -/
theorem not_hasAngularDerivAt_zero (η c : ℂ) :
    ¬ HasAngularDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 1 η c := fun h ↦ by
  have h0 : η = 0 := h.hasNontangentialLimit.unique h.1 (hasNontangentialLimit_const 0 1)
  have h1 := h.2.1; simp [h0] at h1

/-- The unrestricted **lower dilation limit** of `φ` at `ω`:
`liminf_{z → ω, z ∈ ball 0 1} (1 - ‖φ z‖) / (1 - ‖z‖)` valued in `EReal`. -/
noncomputable def lowerDilationLim (φ : ℂ → ℂ) (ω : ℂ) : EReal :=
  liminf (fun z ↦ (((1 - ‖φ z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[ball (0 : ℂ) 1] ω)

/-- Defining formula for `Complex.lowerDilationLim`. -/
theorem lowerDilationLim_def (φ : ℂ → ℂ) (ω : ℂ) :
    lowerDilationLim φ ω =
      liminf (fun z ↦ (((1 - ‖φ z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[ball (0 : ℂ) 1] ω) := by rfl

private lemma nhdsWithin_ball_neBot {ω : ℂ} (hω : ‖ω‖ = 1) : (𝓝[ball (0 : ℂ) 1] ω).NeBot :=
  (stolzRegion_nhdsWithin_neBot hω one_lt_two).mono
    (nhdsWithin_mono ω (stolzRegion_subset_ball ω 2))

/-- By the generalized Schwarz lemma, every holomorphic self-map of `ball 0 1` has strictly
positive lower dilation limit at every boundary point `ω ∈ sphere 0 1`, bounded below by
`(1 - ‖φ 0‖) / (1 + ‖φ 0‖) > 0`. -/
theorem le_lowerDilationLim_of_mapsTo_ball {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    (((1 - ‖φ 0‖) / (1 + ‖φ 0‖) : ℝ) : EReal) ≤ lowerDilationLim φ ω := by
  have := nhdsWithin_ball_neBot hω
  have ha : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rw [lowerDilationLim_def]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hle := norm_le_div_of_mapsTo_ball hφ hmaps hz
  have hden1 : 0 < 1 + ‖z‖ * ‖φ 0‖ := by positivity
  have hrew : 1 - (‖z‖ + ‖φ 0‖) / (1 + ‖z‖ * ‖φ 0‖) =
      (1 - ‖φ 0‖) * (1 - ‖z‖) / (1 + ‖z‖ * ‖φ 0‖) := by field_simp [hden1.ne']; ring
  have h1 : (1 - ‖φ 0‖) / (1 + ‖φ 0‖) ≤ (1 - ‖φ 0‖) / (1 + ‖z‖ * ‖φ 0‖) := by
    gcongr; nlinarith [norm_nonneg (φ 0)]
  exact_mod_cast h1.trans (by rw [le_div_iff₀ (sub_pos.mpr hz'), div_mul_eq_mul_div]; linarith)

/-- Strict positivity of `lowerDilationLim` for every holomorphic self-map of `ball 0 1`. -/
theorem pos_lowerDilationLim_of_mapsTo_ball {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) : (0 : EReal) < lowerDilationLim φ ω :=
  lt_of_lt_of_le (by exact_mod_cast div_pos (sub_pos.mpr
    (mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos)))) (by positivity))
    (le_lowerDilationLim_of_mapsTo_ball hφ hmaps hω)

end StolzAndAngularDeriv

/-! ### Section 3: Julia's Lemma and the Julia–Carathéodory Theorem -/

section JuliaCaratheodory

private lemma norm_one_sub_conj_mul_eq_norm_sub {u v : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - starRingEnd ℂ u * v‖ = ‖u - v‖ := by
  have hmul : u * starRingEnd ℂ u = 1 := by rw [mul_comm]; exact conj_mul_self_of_norm_eq_one hu
  rw [← show u * (1 - starRingEnd ℂ u * v) = u - v by linear_combination -v * hmul,
    norm_mul, hu, one_mul]

private lemma re_add_div_sub_eq {u z : ℂ} (hu : ‖u‖ = 1) :
    ((u + z) / (u - z)).re = (1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by
  rw [div_re, normSq_eq_norm_sq, ← add_div]; congr 1
  have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq, hu] at hu2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [add_re, add_im, sub_re, sub_im]; nlinarith

private lemma lowerDilationLim_lt_top_iff_exists_real {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    lowerDilationLim φ ω < ⊤ ↔ ∃ δ : ℝ, lowerDilationLim φ ω = (δ : EReal) :=
  ⟨fun hlt ↦ ⟨(lowerDilationLim φ ω).toReal, (EReal.coe_toReal hlt.ne (ne_of_gt
    (lt_trans (EReal.bot_lt_coe 0) (pos_lowerDilationLim_of_mapsTo_ball hφ hmaps hω)))).symm⟩,
   fun ⟨δ, hδ⟩ ↦ hδ ▸ EReal.coe_lt_top δ⟩

private lemma exists_seq_tendsto_of_lowerDilationLim_eq {φ : ℂ → ℂ}
    {ω : ℂ} (hω : ‖ω‖ = 1) {δ : ℝ} (hδ : lowerDilationLim φ ω = (δ : EReal)) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ ball (0 : ℂ) 1) ∧ Tendsto z atTop (𝓝 ω) ∧
      Tendsto (fun n ↦ (1 - ‖φ (z n)‖) / (1 - ‖z n‖)) atTop (𝓝 δ) := by
  have := nhdsWithin_ball_neBot hω
  have hex : ∀ n : ℕ, ∃ w ∈ ball (0 : ℂ) 1,
      dist w ω < 1 / ((n : ℝ) + 1) ∧ (1 - ‖φ w‖) / (1 - ‖w‖) < δ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : lowerDilationLim φ ω < ((δ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hδ]; exact_mod_cast (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)] :
        δ < δ + 1 / ((n : ℝ) + 1))
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hmem : ball ω (1 / ((n : ℝ) + 1)) ∩ ball (0 : ℂ) 1 ∈ 𝓝[ball (0 : ℂ) 1] ω :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds ω (by positivity))) self_mem_nhdsWithin
    obtain ⟨w, hw_lt, hw_ball, hw_disc⟩ :=
      (hfreq.and_eventually (eventually_of_mem hmem fun _ h ↦ h)).exists
    exact ⟨w, hw_disc, mem_ball.mp hw_ball, by exact_mod_cast hw_lt⟩
  choose z hz_disc hz_dist hz_up using hex
  have hz_lim : Tendsto z atTop (𝓝 ω) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hz_dist n).trans <| (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN⟩
  refine ⟨z, hz_disc, hz_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hlt_lo : ((δ - ε : ℝ) : EReal) < lowerDilationLim φ ω := by
    rw [hδ]; exact_mod_cast (by linarith : δ - ε < δ)
  have hev_lo : ∀ᶠ n in atTop, δ - ε < (1 - ‖φ (z n)‖) / (1 - ‖z n‖) :=
    ((tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_disc⟩).eventually
      (eventually_lt_of_lt_liminf hlt_lo (by isBoundedDefault))).mono
      fun _ hn ↦ by exact_mod_cast hn
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_lo
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := (one_div_le_one_div_of_le (by positivity) (show (N₂ : ℝ) + 1 ≤ (n : ℝ) + 1 by
    exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right _ _) hn) 1)).trans_lt hN₂
  constructor <;> linarith [hz_up n]

private lemma lowerDilationLim_le_of_seq_tendsto {φ : ℂ → ℂ} {ω : ℂ} {z : ℕ → ℂ} {d : ℝ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) (hlim : Tendsto z atTop (𝓝 ω))
    (hd : Tendsto (fun n ↦ (1 - ‖φ (z n)‖) / (1 - ‖z n‖)) atTop (𝓝 d)) :
    lowerDilationLim φ ω ≤ (d : EReal) := by
  rw [lowerDilationLim_def, ← ((continuous_coe_real_ereal.tendsto d).comp hd).liminf_eq]
  exact liminf_le_liminf_of_le (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hz⟩)

/-- **Julia's Lemma**: if `φ` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1` and
`lowerDilationLim φ ω = δ` is finite at `ω ∈ sphere 0 1`, then `δ > 0` and there exists
`η ∈ sphere 0 1` such that `φ` maps every horocycle tangent at `ω` into the horocycle tangent at
`η` scaled by `δ`: `‖η - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ δ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2))`. -/
theorem julia_lemma {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) {δ : ℝ} (hδ : lowerDilationLim φ ω = (δ : EReal)) :
    0 < δ ∧ ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ‖η - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ δ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hδ_pos : 0 < δ := by
    have hpos := pos_lowerDilationLim_of_mapsTo_ball hφ hmaps hω
    rw [hδ] at hpos; exact_mod_cast hpos
  obtain ⟨z, hz_disc, hz_lim, hz_dil⟩ := exists_seq_tendsto_of_lowerDilationLim_eq hω hδ
  obtain ⟨η, -, k, hk_mono, hη_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦
    ball_subset_closedBall (hmaps (hz_disc n))
  have hz_sub_lim : Tendsto (z ∘ k) atTop (𝓝 ω) := hz_lim.comp hk_mono.tendsto_atTop
  have hdil_sub : Tendsto (fun n ↦ (1 - ‖φ (z (k n))‖) / (1 - ‖z (k n)‖)) atTop (𝓝 δ) :=
    hz_dil.comp hk_mono.tendsto_atTop
  have hη_norm : ‖η‖ = 1 := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hη_lim.norm
    have h2 := hdil_sub.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_sub_lim.norm)
    rw [hω, sub_self, mul_zero] at h2
    linarith [tendsto_nhds_unique (h1.congr fun n ↦
      (div_mul_cancel₀ _ (sub_pos.mpr (mem_ball_zero_iff.mp (hz_disc (k n)))).ne').symm) h2]
  refine ⟨hδ_pos, η, hη_norm, fun w hw ↦ ?_⟩
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hfw_lt : ‖φ w‖ < 1 := mem_ball_zero_iff.mp (hmaps hw)
  have hdef_w := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt
  have hdef_fw := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfw_lt
  have hstep : ∀ n, ‖1 - starRingEnd ℂ (φ (z (k n))) * φ w‖ ^ 2 / (1 - ‖φ w‖ ^ 2) ≤
      ((1 - ‖φ (z (k n))‖ ^ 2) / (1 - ‖z (k n)‖ ^ 2)) *
        (‖1 - starRingEnd ℂ (z (k n)) * w‖ ^ 2 / (1 - ‖w‖ ^ 2)) := fun n ↦ by
    have hzn := hz_disc (k n); have hfzn := hmaps hzn
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hφ hmaps hw hzn
    have hdef : ∀ u v : ℂ, u ∈ ball (0 : ℂ) 1 → v ∈ ball (0 : ℂ) 1 →
        1 - TauCeti.pseudoHyperbolicExpr u v ^ 2 =
          (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 - starRingEnd ℂ v * u‖ ^ 2 := fun u v hu hv ↦ by
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow, one_sub_div (pow_ne_zero 2
        (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hu).le (mem_ball_zero_iff.mp hv)).ne'),
        TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
    have hge : (1 - ‖w‖ ^ 2) * (1 - ‖z (k n)‖ ^ 2) / ‖1 - starRingEnd ℂ (z (k n)) * w‖ ^ 2 ≤
        (1 - ‖φ w‖ ^ 2) * (1 - ‖φ (z (k n))‖ ^ 2) /
          ‖1 - starRingEnd ℂ (φ (z (k n))) * φ w‖ ^ 2 := by
      rw [← hdef w (z (k n)) hw hzn, ← hdef (φ w) (φ (z (k n))) (hmaps hw) hfzn]
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (φ w) (φ (z (k n))),
        TauCeti.pseudoHyperbolicExpr_nonneg w (z (k n))]
    rw [div_le_div_iff₀ (pow_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        hw_lt.le (mem_ball_zero_iff.mp hzn)) 2)
      (pow_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        hfw_lt.le (mem_ball_zero_iff.mp hfzn)) 2)] at hge
    rw [div_mul_div_comm, div_le_div_iff₀ hdef_fw
      (mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hzn)) hdef_w)]
    nlinarith
  have hratio_lim : Tendsto (fun n ↦ (1 - ‖φ (z (k n))‖ ^ 2) / (1 - ‖z (k n)‖ ^ 2))
      atTop (𝓝 δ) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hη_lim.norm).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hz_sub_lim.norm) (by rw [hω]; norm_num)).mul hdil_sub
    rw [hη_norm, hω] at h1; norm_num at h1
    refine h1.congr fun n ↦ ?_
    have h1z : 1 - ‖z (k n)‖ ≠ 0 := (sub_pos.mpr (mem_ball_zero_iff.mp (hz_disc (k n)))).ne'
    have hsqz :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz_disc (k n)))).ne'
    have h2z : 1 + ‖z (k n)‖ ≠ 0 := by positivity
    field_simp [h1z, h2z, hsqz]; ring
  refine le_of_tendsto_of_tendsto (b := atTop) ?_ ?_ (Eventually.of_forall hstep)
  · rw [← norm_one_sub_conj_mul_eq_norm_sub hη_norm]
    exact (((tendsto_const_nhds.sub ((Complex.continuous_conj.tendsto η).comp hη_lim |>.mul_const
      (φ w))).norm).pow 2).div_const _
  · rw [← norm_one_sub_conj_mul_eq_norm_sub hω]
    exact hratio_lim.mul ((((tendsto_const_nhds.sub ((Complex.continuous_conj.tendsto ω).comp
      hz_sub_lim |>.mul_const w)).norm).pow 2).div_const _)

private lemma hasNontangentialLimit_of_julia {φ : ℂ → ℂ}
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) {ω η : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hjulia : ∀ z ∈ ball (0 : ℂ) 1,
      ‖η - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ δ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) :
    HasNontangentialLimit φ ω η := fun M hM ↦ by
  have hsq_lim : Tendsto (fun z : ℂ ↦ ‖η - φ z‖ ^ 2) (𝓝[stolzRegion ω M] ω) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa using (tendsto_stolz_sub_zero ω M).norm.const_mul (δ * M))
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
    have hj := (div_le_iff₀ (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hz.1)))).mp (hjulia z hz.1)
    have hquot : ‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ M * ‖ω - z‖ := by
      rw [div_le_iff₀ h1z]
      have h1 : ‖ω - z‖ ^ 2 ≤ M * (1 - ‖z‖) * ‖ω - z‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hz.2.le (norm_nonneg _)
      have h2 : 0 ≤ M * (1 - ‖z‖) * ‖ω - z‖ :=
        mul_nonneg (by nlinarith [sub_pos.mpr hz_lt]) (norm_nonneg _)
      nlinarith [norm_nonneg z]
    have h1fz_le : 1 - ‖φ z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖φ z‖]
    have hstep1 := hj.trans
      ((mul_le_mul_of_nonneg_left h1fz_le (by positivity)).trans_eq (mul_one _))
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hquot hδ).trans_eq (by ring))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun z ↦ by
    dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

private lemma circle_sub_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (ζ : Circle) :
    (ζ : ℂ) - w ≠ 0 := sub_ne_zero_of_norm_eq_one (Circle.norm_coe ζ) hw

private lemma ae_ne_circle {ω : ℂ} (hω : ‖ω‖ = 1) {μ : Measure Circle}
    (hμ0 : μ ({⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} : Set Circle) = 0) :
    ∀ᵐ ζ : Circle ∂μ, ζ ≠ ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩ := by
  rw [ae_iff, show {ζ : Circle | ¬ ζ ≠ ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} =
    ({⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} : Set Circle) by ext x; exact not_not]; exact hμ0

private lemma hasDerivAt_herglotzTransform (μ : Measure Circle) [IsFiniteMeasure μ]
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    HasDerivAt μ.herglotzTransform (∫ z : Circle, 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2 ∂μ) w₀ := by
  rw [funext μ.herglotzTransform_def]
  have hw₀' : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by positivity
  have hball : ball w₀ ε ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  have hcont : ∀ w ∈ ball (0 : ℂ) 1, Continuous fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w) :=
    fun w hw ↦ (continuous_subtypeVal.add continuous_const).div
      (continuous_subtypeVal.sub continuous_const) (circle_sub_ne_zero hw)
  have hF' : Continuous fun z : Circle ↦ 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2 :=
    (continuous_const.mul continuous_subtypeVal).div
      ((continuous_subtypeVal.sub continuous_const).pow 2)
      fun z ↦ pow_ne_zero 2 (circle_sub_ne_zero hw₀ z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (z : Circle) ↦ 2 * (z : ℂ) / ((z : ℂ) - w) ^ 2) (bound := fun _ ↦ 2 / ε ^ 2)
    (ball_mem_nhds w₀ hε) (by filter_upwards [ball_mem_nhds w₀ hε] with w hw
                              exact (hcont w (hball hw)).aestronglyMeasurable)
    ((hcont w₀ hw₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'.aestronglyMeasurable (ae_of_all _ fun z w hw ↦ ?_) (integrable_const _)
    (ae_of_all _ fun z w hw ↦ (((hasDerivAt_id' w).const_add (z : ℂ)).div
      ((hasDerivAt_id' w).const_sub (z : ℂ)) (circle_sub_ne_zero (hball hw) z)).congr_deriv
      (by ring))).2
  rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]; gcongr
  linarith [mem_ball_iff_norm.mp hw, one_sub_norm_le_norm_sub (z := w) (Circle.norm_coe z),
    norm_le_norm_add_norm_sub' w w₀, hε_def]

private lemma radialSeq_props {ω : ℂ} (hω : ‖ω‖ = 1) :
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    (∀ n, 0 < r n) ∧ (∀ n, r n < 1) ∧ Tendsto r atTop (𝓝[<] 1) ∧
      Tendsto (fun n ↦ (r n : ℂ) * ω) atTop (𝓝[ball (0 : ℂ) 1] ω) := by
  intro r
  have hr0 : ∀ n, 0 < r n := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    dsimp only [r]; linarith
  have hr1 : ∀ n, r n < 1 := fun n ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  refine ⟨hr0, hr1, tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr1⟩,
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_ofReal.tendsto 1).comp hr_lim).mul_const ω,
       Eventually.of_forall fun n ↦ by
         rw [mem_ball_zero_iff, norm_ofReal_mul (hr0 n).le hω]; exact hr1 n⟩⟩

private lemma lowerDilationLim_le_of_radialSeq {φ : ℂ → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1)
    {f : ℕ → ℝ} {L : ℝ} (hf_lim : Tendsto f atTop (𝓝 L))
    (hle : ∀ n : ℕ, (1 - ‖φ (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ω)‖) /
      (1 - (1 - 1 / ((n : ℝ) + 2))) ≤ f n) :
    lowerDilationLim φ ω ≤ (L : EReal) := by
  obtain ⟨hr0, _, _, hz_within⟩ := radialSeq_props hω
  rw [lowerDilationLim_def, ← ((continuous_coe_real_ereal.tendsto L).comp hf_lim).liminf_eq]
  exact (liminf_le_liminf_of_le hz_within).trans (liminf_le_liminf
    (Eventually.of_forall fun (n : ℕ) ↦ by
      change (((1 - ‖φ (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ω)‖) /
        (1 - ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ω‖) : ℝ) : EReal) ≤ (f n : EReal)
      rw [norm_ofReal_mul (hr0 n).le hω]; exact_mod_cast hle n)
    (by isBoundedDefault) (by isBoundedDefault))

private lemma lowerDilationLim_le_inv_of_horocycle {φ : ℂ → ℂ}
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) {ω η : ℂ} (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hre_ge : ∀ z ∈ ball (0 : ℂ) 1,
      c * ((1 - ‖z‖ ^ 2) / ‖ω - z‖ ^ 2) ≤ (1 - ‖φ z‖ ^ 2) / ‖η - φ z‖ ^ 2) :
    lowerDilationLim φ ω ≤ ((c⁻¹ : ℝ) : EReal) := by
  obtain ⟨hr0, hr1, hr_lim, _⟩ := radialSeq_props hω
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hlim_rhs : Tendsto (fun n ↦ (2 / (1 + r n)) / c) atTop (𝓝 c⁻¹) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hr_lim.mono_right nhdsWithin_le_nhds))
      (by norm_num)).div_const c
    rwa [show (2 : ℝ) / (1 + 1) / c = c⁻¹ by norm_num] at h
  refine lowerDilationLim_le_of_radialSeq hω hlim_rhs fun n ↦ ?_
  have hmem : (r n : ℂ) * ω ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_ofReal_mul (hr0 n).le hω]; exact hr1 n
  have hre := hre_ge _ hmem
  rw [norm_ofReal_mul (hr0 n).le hω, norm_sub_ofReal_mul (hr1 n).le hω] at hre
  have h1fw : 0 < 1 - ‖φ ((r n : ℂ) * ω)‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hmaps hmem))
  have h1r : 0 < 1 - r n := sub_pos.mpr (hr1 n)
  have hdist_ge := one_sub_norm_le_norm_sub (z := φ ((r n : ℂ) * ω)) hη
  have hdist_pos : 0 < ‖η - φ ((r n : ℂ) * ω)‖ := h1fw.trans_le hdist_ge
  have hupper : (1 - ‖φ ((r n : ℂ) * ω)‖ ^ 2) / ‖η - φ ((r n : ℂ) * ω)‖ ^ 2 ≤
      2 / (1 - ‖φ ((r n : ℂ) * ω)‖) := by
    rw [div_le_div_iff₀ (pow_pos hdist_pos 2) h1fw]
    nlinarith [(sq_le_sq₀ h1fw.le hdist_pos.le).mpr hdist_ge, norm_nonneg (φ ((r n : ℂ) * ω))]
  rw [show (1 - r n ^ 2) / (1 - r n) ^ 2 = (1 + r n) / (1 - r n) by
    field_simp [h1r.ne']; ring] at hre
  have hcomb := hre.trans hupper
  rw [div_div, div_le_div_iff₀ h1r (mul_pos (by linarith [hr0 n]) hc_pos)]
  rw [mul_div_assoc', div_le_div_iff₀ h1r h1fw] at hcomb; nlinarith

private lemma measure_singleton_eq_zero_of_herglotz {φ : ℂ → ℂ}
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) {ω η : ℂ} (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ : lowerDilationLim φ ω = (δ : EReal))
    {μ : Measure Circle} [IsFiniteMeasure μ] {b : ℝ}
    (hrep : ∀ z ∈ ball (0 : ℂ) 1,
      (η + φ z) / (η - φ z) - ((δ⁻¹ : ℝ) : ℂ) * ((ω + z) / (ω - z)) =
        μ.herglotzTransform z + (b : ℂ) * I) :
    μ ({⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} : Set Circle) = 0 := by
  let ω₀ : Circle := ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩
  set a : ℝ := μ.real {ω₀} with ha_def
  have hpos_da : 0 < δ⁻¹ + a := add_pos_of_pos_of_nonneg (inv_pos.mpr hδ_pos) measureReal_nonneg
  have hre_ge : ∀ z ∈ ball (0 : ℂ) 1,
      (δ⁻¹ + a) * ((1 - ‖z‖ ^ 2) / ‖ω - z‖ ^ 2) ≤ (1 - ‖φ z‖ ^ 2) / ‖η - φ z‖ ^ 2 := fun z hz ↦ by
    have hre_eq := congrArg Complex.re (hrep z hz)
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, I_re, I_im,
      mul_zero, add_zero] at hre_eq
    rw [re_add_div_sub_eq hη, re_add_div_sub_eq hω] at hre_eq
    have hcont : Continuous fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z) :=
      (continuous_subtypeVal.add continuous_const).div
        (continuous_subtypeVal.sub continuous_const) (circle_sub_ne_zero hz)
    have hint : Integrable (fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z)) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_re : Integrable (fun ζ : Circle ↦ (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re) μ :=
      reCLM.integrable_comp hint
    have hre_int : (μ.herglotzTransform z).re =
        ∫ ζ : Circle, (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re ∂μ := by
      rw [Measure.herglotzTransform_def, ← reCLM_apply, ← reCLM.integral_comp_comm hint]; rfl
    have hsplit := integral_add_compl (measurableSet_singleton ω₀) hint_re
    have hcompl_nn : 0 ≤ ∫ ζ in ({ω₀} : Set Circle)ᶜ, (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re ∂μ :=
      integral_nonneg fun ζ ↦ by
        rw [re_add_div_sub_eq (Circle.norm_coe ζ)]
        exact div_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).le
          (sq_nonneg _)
    have hsing : ∫ ζ in ({ω₀} : Set Circle), (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re ∂μ =
        a * ((1 - ‖z‖ ^ 2) / ‖ω - z‖ ^ 2) := by
      rw [integral_singleton, smul_eq_mul, ha_def, re_add_div_sub_eq hω]
    linarith
  have hle_inv : δ ≤ (δ⁻¹ + a)⁻¹ := by
    have hE := lowerDilationLim_le_inv_of_horocycle hmaps hω hη hpos_da hre_ge
    rw [hδ] at hE; exact_mod_cast hE
  have ha0 : a = 0 := by
    have hmul : δ * (δ⁻¹ + a) ≤ 1 := by
      simpa [inv_mul_cancel₀ hpos_da.ne'] using mul_le_mul_of_nonneg_right hle_inv hpos_da.le
    rw [mul_add, mul_inv_cancel₀ hδ_pos.ne'] at hmul
    nlinarith [measureReal_nonneg (μ := μ) (s := {ω₀})]
  exact (ENNReal.toReal_eq_zero_iff _).mp ha0 |>.resolve_right (measure_ne_top μ {ω₀})

private lemma tendsto_stolz_herglotz_mul_zero {ω : ℂ} (hω : ‖ω‖ = 1) {M : ℝ}
    {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ0 : μ ({⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} : Set Circle) = 0) :
    Tendsto (fun z : ℂ ↦ (ω - z) * μ.herglotzTransform z) (𝓝[stolzRegion ω M] ω) (𝓝 0) := by
  have hdom : Tendsto (fun z : ℂ ↦ ∫ ζ : Circle, (ω - z) * (((ζ : ℂ) + z) / ((ζ : ℂ) - z)) ∂μ)
      (𝓝[stolzRegion ω M] ω) (𝓝 (∫ _ : Circle, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact (continuous_const.mul ((continuous_subtypeVal.add continuous_const).div
            (continuous_subtypeVal.sub continuous_const)
            (circle_sub_ne_zero hz.1))).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ae_of_all _ fun ζ ↦ ?_
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz.1)
      have hnum : ‖(ζ : ℂ) + z‖ ≤ 2 := (norm_add_le _ _).trans
        (by rw [Circle.norm_coe]; linarith [mem_ball_zero_iff.mp hz.1])
      rw [norm_mul, norm_div, mul_comm ‖ω - z‖, div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul hnum (div_le_div_of_nonneg_left (norm_nonneg _) h1z
        (one_sub_norm_le_norm_sub (Circle.norm_coe ζ)))
        (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ h1z).mpr hz.2.le) (by norm_num))
    · filter_upwards [ae_ne_circle hω hμ0] with ζ hζ
      simpa using (tendsto_stolz_sub_zero ω M).mul
        ((tendsto_const_nhds.add ((tendsto_id (x := 𝓝 ω)).mono_left nhdsWithin_le_nhds)).div
          (tendsto_const_nhds.sub ((tendsto_id (x := 𝓝 ω)).mono_left nhdsWithin_le_nhds))
          (sub_ne_zero.mpr fun h0 ↦ hζ (Subtype.ext h0)))
  rw [integral_zero] at hdom
  exact hdom.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ by
    dsimp only; rw [Measure.herglotzTransform_def, ← integral_const_mul])

private lemma tendsto_stolz_herglotz_deriv_mul_zero {ω : ℂ} (hω : ‖ω‖ = 1) {M : ℝ}
    {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ0 : μ ({⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩} : Set Circle) = 0) :
    Tendsto (fun z : ℂ ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) * ((ω - z) / ((ζ : ℂ) - z)) ^ 2 ∂μ)
      (𝓝[stolzRegion ω M] ω) (𝓝 0) := by
  have hdom : Tendsto (fun z : ℂ ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) * ((ω - z) / ((ζ : ℂ) - z)) ^ 2 ∂μ)
      (𝓝[stolzRegion ω M] ω) (𝓝 (∫ _ : Circle, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M ^ 2)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact ((continuous_const.mul continuous_subtypeVal).mul ((continuous_const.div
            (continuous_subtypeVal.sub continuous_const)
            (circle_sub_ne_zero hz.1)).pow 2)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ae_of_all _ fun ζ ↦ ?_
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz.1)
      have hq : ‖ω - z‖ / ‖(ζ : ℂ) - z‖ ≤ M := (div_le_div_of_nonneg_left (norm_nonneg _) h1z
        (one_sub_norm_le_norm_sub (Circle.norm_coe ζ))).trans ((div_le_iff₀ h1z).mpr hz.2.le)
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one, norm_pow, norm_div]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hq 2) (by norm_num)
    · filter_upwards [ae_ne_circle hω hμ0] with ζ hζ
      simpa using (((tendsto_stolz_sub_zero ω M).div
        (tendsto_const_nhds.sub ((tendsto_id (x := 𝓝 ω)).mono_left nhdsWithin_le_nhds))
        (sub_ne_zero.mpr fun h0 ↦ hζ (Subtype.ext h0))).pow 2).const_mul (2 * (ζ : ℂ))
  simpa only [integral_zero] using hdom

/-- **Quantitative Julia–Carathéodory Theorem**: if `φ` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` and `lowerDilationLim φ ω = δ` is finite at `ω ∈ sphere 0 1`, then
`0 < δ` and there exists `η ∈ sphere 0 1` such that `φ` has nontangential limit `η` at `ω`,
angular derivative `conj ω * η * δ` at `ω`, and `deriv φ` has the same nontangential limit
`conj ω * η * δ` (of norm `δ`) at `ω`. -/
theorem julia_caratheodory_eq {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) {δ : ℝ} (hδ : lowerDilationLim φ ω = (δ : EReal)) :
    0 < δ ∧ ∃ η : ℂ, ‖η‖ = 1 ∧
      HasNontangentialLimit φ ω η ∧
      HasAngularDerivAt φ ω η (starRingEnd ℂ ω * η * (δ : ℂ)) ∧
      HasNontangentialLimit (deriv φ) ω (starRingEnd ℂ ω * η * (δ : ℂ)) ∧
      ‖starRingEnd ℂ ω * η * (δ : ℂ)‖ = δ := by
  obtain ⟨hδ_pos, η, hη, hjulia⟩ := julia_lemma hφ hmaps hω hδ
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  let F : ℂ → ℂ := fun z ↦ (η + φ z) / (η - φ z) - ((δ⁻¹ : ℝ) : ℂ) * ((ω + z) / (ω - z))
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    (differentiableOn_cayley hφ hmaps hη).sub ((differentiableOn_const _).mul
      (differentiableOn_cayley differentiableOn_id (mapsTo_id _) hω))
  have hF_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (F z).re := fun z hz ↦ by
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
    have h1fz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
    change 0 ≤ ((η + φ z) / (η - φ z) - ((δ⁻¹ : ℝ) : ℂ) * ((ω + z) / (ω - z))).re
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [re_add_div_sub_eq hη, re_add_div_sub_eq hω, sub_nonneg, mul_div_assoc',
      div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one hω hz)) 2)
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one hη (hmaps hz))) 2)]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ h1fz).mp (hjulia z hz)) h1z.le)
      (inv_nonneg.mpr hδ_pos.le)
    have hrew : δ⁻¹ * (δ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2)) =
        (1 - ‖φ z‖ ^ 2) * ‖ω - z‖ ^ 2 := by field_simp [hδ_pos.ne', h1z.ne']
    linarith
  obtain ⟨μ, _, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF_diff hF_re
  have hμ0 := measure_singleton_eq_zero_of_herglotz hmaps hω hη hδ_pos hδ hrep
  have hφ_lim : HasNontangentialLimit φ ω η := hasNontangentialLimit_of_julia hmaps hδ_pos.le hjulia
  let c : ℂ := starRingEnd ℂ ω * η * (δ : ℂ)
  have hc_norm : ‖c‖ = δ := by
    simp only [c, norm_mul, RCLike.norm_conj, hω, hη, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le, one_mul]
  have hconj := conj_mul_self_of_norm_eq_one hω
  have hδne : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ_pos.ne'
  have hlim_ne : ((δ⁻¹ : ℝ) : ℂ) * (2 * ω) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (inv_ne_zero hδ_pos.ne')) (mul_ne_zero two_ne_zero hω_ne)
  have hang : HasAngularDerivAt φ ω η c := ⟨hω, hη, fun M hM ↦ by
    have hF_lim : Tendsto (fun z : ℂ ↦ (ω - z) * F z) (𝓝[stolzRegion ω M] ω) (𝓝 0) :=
      (show Tendsto (fun z : ℂ ↦ (ω - z) * μ.herglotzTransform z +
          (ω - z) * ((F 0).im * I)) (𝓝[stolzRegion ω M] ω) (𝓝 0) by
        simpa using (tendsto_stolz_herglotz_mul_zero hω hμ0).add
          ((tendsto_stolz_sub_zero ω M).mul_const ((F 0).im * I))).congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz; rw [hrep z hz.1, mul_add])
    have hdenom_lim : Tendsto (fun z : ℂ ↦ (ω - z) * ((η + φ z) / (η - φ z)))
        (𝓝[stolzRegion ω M] ω) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * (2 * ω))) := by
      have h1 : Tendsto (fun z : ℂ ↦ ω + z) (𝓝[stolzRegion ω M] ω) (𝓝 (2 * ω)) := by
        simpa [two_mul] using (tendsto_const_nhds (x := ω)).add
          ((tendsto_id (x := 𝓝 ω)).mono_left nhdsWithin_le_nhds)
      refine (show Tendsto (fun z : ℂ ↦ ((δ⁻¹ : ℝ) : ℂ) * (ω + z) + (ω - z) * F z)
          (𝓝[stolzRegion ω M] ω) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * (2 * ω))) by
        simpa using (h1.const_mul ((δ⁻¹ : ℝ) : ℂ)).add hF_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne := sub_ne_zero_of_norm_eq_one hω hz.1; dsimp only [F]; field_simp [hne]; ring
    have hnum_lim : Tendsto (fun z : ℂ ↦ η + φ z) (𝓝[stolzRegion ω M] ω) (𝓝 (2 * η)) := by
      simpa [two_mul] using (tendsto_const_nhds (x := η)).add (hφ_lim M hM)
    have hval : (2 * η) / (((δ⁻¹ : ℝ) : ℂ) * (2 * ω)) = c := by
      rw [div_eq_iff hlim_ne]
      calc 2 * η = 2 * η * (starRingEnd ℂ ω * ω) * ((δ : ℂ) * (δ : ℂ)⁻¹) := by
              rw [hconj, mul_inv_cancel₀ hδne]; ring
        _ = c * (((δ⁻¹ : ℝ) : ℂ) * (2 * ω)) := by simp only [c, ofReal_inv]; ring
    refine (hval ▸ hnum_lim.div hdenom_lim hlim_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hnum_lim.eventually_ne (mul_ne_zero two_ne_zero hη_ne)] with z hz hadd_ne
    have h1 := sub_ne_zero_of_norm_eq_one hω hz.1
    have h2 := sub_ne_zero_of_norm_eq_one hη (hmaps hz.1)
    simp only [Pi.div_apply]; field_simp [h1, h2, hadd_ne]⟩
  have hderiv_lim : HasNontangentialLimit (deriv φ) ω c := fun M hM ↦ by
    have hderiv_eq : ∀ z ∈ ball (0 : ℂ) 1,
        2 * η * deriv φ z / (η - φ z) ^ 2 - ((δ⁻¹ : ℝ) : ℂ) * (2 * ω / (ω - z) ^ 2) =
          ∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 2 ∂μ := fun z hz ↦ by
      have hφ_at := (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hLHS : HasDerivAt F
          (2 * η * deriv φ z / (η - φ z) ^ 2 - ((δ⁻¹ : ℝ) : ℂ) * (2 * ω / (ω - z) ^ 2)) z :=
        (((hφ_at.const_add η).div (hφ_at.const_sub η)
          (sub_ne_zero_of_norm_eq_one hη (hmaps hz))).congr_deriv (by ring)).sub
          (((((hasDerivAt_id' z).const_add ω).div ((hasDerivAt_id' z).const_sub ω)
            (sub_ne_zero_of_norm_eq_one hω hz)).congr_deriv (by ring)).const_mul _)
      exact hLHS.unique (((hasDerivAt_herglotzTransform μ hz).add_const
        ((F 0).im * I)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
        hrep))
    have hprod_lim : Tendsto (fun z : ℂ ↦ 2 * η * deriv φ z * ((ω - z) / (η - φ z)) ^ 2)
        (𝓝[stolzRegion ω M] ω) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * (2 * ω))) := by
      refine (show Tendsto (fun z : ℂ ↦ ((δ⁻¹ : ℝ) : ℂ) * (2 * ω) +
          ∫ ζ : Circle, 2 * (ζ : ℂ) * ((ω - z) / ((ζ : ℂ) - z)) ^ 2 ∂μ)
          (𝓝[stolzRegion ω M] ω) (𝓝 (((δ⁻¹ : ℝ) : ℂ) * (2 * ω))) by
        simpa using tendsto_const_nhds.add (tendsto_stolz_herglotz_deriv_mul_zero hω hμ0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hmul := congrArg (fun u : ℂ ↦ (ω - z) ^ 2 * u) (hderiv_eq z hz.1)
      rw [← integral_const_mul,
        show (∫ ζ : Circle, (ω - z) ^ 2 * (2 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 2) ∂μ) =
          ∫ ζ : Circle, 2 * (ζ : ℂ) * ((ω - z) / ((ζ : ℂ) - z)) ^ 2 ∂μ by
          congr 1; ext ζ; rw [div_pow]; ring] at hmul
      rw [← hmul]; have h1w := sub_ne_zero_of_norm_eq_one hω hz.1
      have h1e := sub_ne_zero_of_norm_eq_one hη (hmaps hz.1); field_simp [h1w, h1e]; ring
    have hval2 : (((δ⁻¹ : ℝ) : ℂ) * (2 * ω) * c ^ 2) / (2 * η) = c := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero hη_ne)]
      calc ((δ⁻¹ : ℝ) : ℂ) * (2 * ω) * c ^ 2 = 2 * (starRingEnd ℂ ω * ω) * ((δ : ℂ)⁻¹ * (δ : ℂ)) *
              (starRingEnd ℂ ω * η ^ 2 * (δ : ℂ)) := by simp only [c, ofReal_inv]; ring
        _ = c * (2 * η) := by rw [hconj, inv_mul_cancel₀ hδne]; simp only [c]; ring
    refine (hval2 ▸ (hprod_lim.mul ((hang.2.2 M hM).pow 2)).div_const (2 * η)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h1w := sub_ne_zero_of_norm_eq_one hω hz.1
    have h1e := sub_ne_zero_of_norm_eq_one hη (hmaps hz.1); field_simp [h1w, h1e, hη_ne]
  exact ⟨hδ_pos, η, hη, hφ_lim, hang, hderiv_lim, hc_norm⟩

private lemma hasAngularDerivAt_of_hasNontangentialLimit_deriv {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) {ω η c : ℂ} (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    (hφ_lim : HasNontangentialLimit φ ω η) (hd_lim : HasNontangentialLimit (deriv φ) ω c) :
    HasAngularDerivAt φ ω η c := ⟨hω, hη, fun M hM ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
  obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (hd_lim M hM) (ε / 2) (half_pos hε)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun z hz_dist hz_stolz ↦ ?_⟩
  have hne := sub_ne_zero_of_norm_eq_one hω hz_stolz.1
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * ω + (t : ℂ) * z
  let g : ℝ → ℂ := fun t ↦ φ (γ t) - c * γ t
  have hγ_stolz : ∀ t : ℝ, 0 < t → t ≤ 1 → γ t ∈ stolzRegion ω M :=
    fun t ht0 ht1 ↦ segment_mem_stolzRegion hω hz_stolz ht0 ht1
  have hγ_dist : ∀ t : ℝ, 0 < t → t ≤ 1 → dist (γ t) ω < r := fun t ht0 ht1 ↦ by
    rw [dist_eq_norm, show γ t - ω = (t : ℂ) * (z - ω) by dsimp only [γ]; push_cast; ring,
      norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
    exact ((mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)).trans_eq
      (by rw [one_mul, dist_eq_norm])).trans_lt hz_dist
  have hg_bound : ∀ a : ℝ, 0 < a → a < 1 → ‖g 1 - g a‖ ≤ (ε / 2) * ‖ω - z‖ := fun a ha0 ha1 ↦ by
    have hderiv_g : ∀ t ∈ Icc a 1, HasDerivWithinAt g ((deriv φ (γ t) - c) * (z - ω)) (Icc a 1) t :=
      fun t ht ↦ by
        have hγ_at : HasDerivAt γ (z - ω) t := by
          rw [show γ = fun s : ℝ ↦ ω + (s : ℂ) * (z - ω) from funext fun _ ↦ by
            dsimp only [γ]; push_cast; ring]
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (z - ω)).const_add ω
        have hcomp : HasDerivAt (φ ∘ γ) ((z - ω) * deriv φ (γ t)) t := by
          simpa [smul_eq_mul] using ((hφ.differentiableAt (isOpen_ball.mem_nhds
            (hγ_stolz t (ha0.trans_le ht.1) ht.2).1)).hasDerivAt).scomp t hγ_at
        exact ((hcomp.sub (hγ_at.const_mul c)).congr_deriv (by ring)).hasDerivWithinAt
    have hmvt := (convex_Icc a 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_g
      (fun t ht ↦ by
        rw [norm_mul, norm_sub_rev z ω]
        have hlt := hr_spec (hγ_dist t (ha0.trans_le ht.1) ht.2)
          (hγ_stolz t (ha0.trans_le ht.1) ht.2)
        rw [dist_eq_norm] at hlt; exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _))
      ⟨le_rfl, ha1.le⟩ ⟨ha1.le, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha1.le)] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
      (mul_one _))
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[stolzRegion ω M] ω) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : Continuous γ := (continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const |>.add (continuous_ofReal.mul continuous_const)
      simpa [γ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
    by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩; exact hγ_stolz t ht0 ht1.le⟩
  have hle : ‖g 1 - (η - c * ω)‖ ≤ (ε / 2) * ‖ω - z‖ := le_of_tendsto
    (tendsto_const_nhds.sub (((hφ_lim M hM).comp hγ_tendsto).sub
      ((hγ_tendsto.mono_right nhdsWithin_le_nhds).const_mul c))).norm
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ⟨ha0, ha1⟩; exact hg_bound a ha0 ha1)
  rw [show g 1 - (η - c * ω) = -((η - φ z) - c * (ω - z)) by
    simp only [g, γ, sub_self, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_add]; ring,
    norm_neg] at hle
  have hdiv : ‖(η - φ z) / (ω - z) - c‖ ≤ ε / 2 := by
    rw [show (η - φ z) / (ω - z) - c = ((η - φ z) - c * (ω - z)) / (ω - z) by field_simp [hne],
      norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]; exact hle
  rw [dist_eq_norm]; linarith⟩

/-- **Direction (JC2) → (JC1)**: if `φ` has angular derivative `c` at `ω` with boundary value `η`,
then `lowerDilationLim φ ω ≤ ‖c‖` (and in particular `lowerDilationLim φ ω < ⊤`). -/
private lemma lowerDilationLim_le_norm_of_hasAngularDerivAt {φ : ℂ → ℂ} {ω η c : ℂ}
    (h : HasAngularDerivAt φ ω η c) : lowerDilationLim φ ω ≤ (‖c‖ : EReal) := by
  obtain ⟨_, hr1, hr_lim, _⟩ := radialSeq_props h.1
  refine lowerDilationLim_le_of_radialSeq h.1 (h.tendsto_radial_div.comp hr_lim).norm fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [norm_div, norm_sub_ofReal_mul (hr1 n).le h.1]
  exact div_le_div_of_nonneg_right (one_sub_norm_le_norm_sub h.2.1) (sub_nonneg.mpr (hr1 n).le)

/-- **Julia–Carathéodory Theorem (TFAE)**: for a holomorphic self-map `φ` of `ball 0 1` and a
boundary point `ω ∈ sphere 0 1`, finiteness of `lowerDilationLim φ ω`, existence of a
bounded-dilation sequence approaching `ω`, existence of an angular derivative at `ω`, and
existence of nontangential limits of both `deriv φ` and `φ` (into `sphere 0 1`) at `ω` are all
equivalent. -/
theorem julia_caratheodory_tfae {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    List.TFAE [
      lowerDilationLim φ ω < ⊤,
      ∃ (z : ℕ → ℂ) (d : ℝ), (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
        Tendsto z atTop (𝓝 ω) ∧
        Tendsto (fun n ↦ (1 - ‖φ (z n)‖) / (1 - ‖z n‖)) atTop (𝓝 d),
      ∃ η c, HasAngularDerivAt φ ω η c,
      (∃ c, HasNontangentialLimit (deriv φ) ω c) ∧
        (∃ η, ‖η‖ = 1 ∧ HasNontangentialLimit φ ω η)
    ] := by
  tfae_have 1 → 2 := fun hlt ↦ by
    obtain ⟨δ, hδ⟩ := (lowerDilationLim_lt_top_iff_exists_real hφ hmaps hω).mp hlt
    obtain ⟨z, hz, hlim, hd⟩ := exists_seq_tendsto_of_lowerDilationLim_eq hω hδ
    exact ⟨z, δ, hz, hlim, hd⟩
  tfae_have 2 → 1 := fun ⟨_, d, hz, hlim, hd⟩ ↦
    (lowerDilationLim_le_of_seq_tendsto hz hlim hd).trans_lt (EReal.coe_lt_top d)
  tfae_have 1 → 3 := fun hlt ↦ by
    obtain ⟨δ, hδ⟩ := (lowerDilationLim_lt_top_iff_exists_real hφ hmaps hω).mp hlt
    obtain ⟨_, η, _, _, hang, _, _⟩ := julia_caratheodory_eq hφ hmaps hω hδ
    exact ⟨η, _, hang⟩
  tfae_have 3 → 4 := fun ⟨_, c, hang⟩ ↦ by
    obtain ⟨δ, hδ⟩ := (lowerDilationLim_lt_top_iff_exists_real hφ hmaps hω).mp
      ((lowerDilationLim_le_norm_of_hasAngularDerivAt hang).trans_lt (EReal.coe_lt_top ‖c‖))
    obtain ⟨_, η', hη', hφ_lim, _, hd_lim, _⟩ := julia_caratheodory_eq hφ hmaps hω hδ
    exact ⟨⟨_, hd_lim⟩, ⟨η', hη', hφ_lim⟩⟩
  tfae_have 4 → 3 := fun ⟨⟨c, hd_lim⟩, ⟨η, hη, hφ_lim⟩⟩ ↦
    ⟨η, c, hasAngularDerivAt_of_hasNontangentialLimit_deriv hφ hω hη hφ_lim hd_lim⟩
  tfae_have 3 → 1 := fun ⟨_, c, hang⟩ ↦
    (lowerDilationLim_le_norm_of_hasAngularDerivAt hang).trans_lt (EReal.coe_lt_top ‖c‖)
  tfae_finish

/-- Complete identification of the angular derivative, nontangential derivative limit, and lower
dilation limit from `HasAngularDerivAt φ ω η c`: `lowerDilationLim φ ω = ‖c‖ > 0`,
`c = conj ω * η * ‖c‖`, and `deriv φ` has nontangential limit `c` at `ω`. -/
theorem HasAngularDerivAt.eq_mul_lowerDilationLim {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω η c : ℂ} (h : HasAngularDerivAt φ ω η c) :
    0 < ‖c‖ ∧ lowerDilationLim φ ω = (‖c‖ : EReal) ∧
      c = starRingEnd ℂ ω * η * (‖c‖ : ℂ) ∧
      HasNontangentialLimit (deriv φ) ω c := by
  obtain ⟨δ, hδ⟩ := (lowerDilationLim_lt_top_iff_exists_real hφ hmaps h.1).mp
    ((lowerDilationLim_le_norm_of_hasAngularDerivAt h).trans_lt (EReal.coe_lt_top ‖c‖))
  obtain ⟨hδ_pos, η', _, _, hang', hd_lim', hc'_norm⟩ := julia_caratheodory_eq hφ hmaps h.1 hδ
  obtain rfl := hang'.unique_limit h
  have hc_eq : c = starRingEnd ℂ ω * η' * (δ : ℂ) := h.unique_deriv hang'
  rw [show ‖c‖ = δ by rw [hc_eq, hc'_norm]]
  exact ⟨hδ_pos, hδ, hc_eq, hc_eq ▸ hd_lim'⟩

/-- At a boundary fixed point `η = ω`, the angular derivative `c` is a positive real number
`c = (‖c‖ : ℂ)` with `0 < ‖c‖`. -/
theorem HasAngularDerivAt.eq_real_of_fixedPt {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω c : ℂ} (h : HasAngularDerivAt φ ω ω c) :
    0 < ‖c‖ ∧ c = (‖c‖ : ℂ) := by
  obtain ⟨hpos, _, hceq, _⟩ := h.eq_mul_lowerDilationLim hφ hmaps
  rw [conj_mul_self_of_norm_eq_one h.1, one_mul] at hceq; exact ⟨hpos, hceq⟩

/-- Julia's horocycle inequality stated directly from `HasAngularDerivAt φ ω η c`, with sharp
constant `‖c‖`. -/
theorem julia_lemma_of_hasAngularDerivAt {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ω η c : ℂ} (h : HasAngularDerivAt φ ω η c) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖η - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ ‖c‖ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨_, hδ, _, _⟩ := h.eq_mul_lowerDilationLim hφ hmaps
  obtain ⟨_, η', _, hjulia⟩ := julia_lemma hφ hmaps h.1 hδ
  rwa [← (hasNontangentialLimit_of_julia hmaps (norm_nonneg c) hjulia).unique h.1
    h.hasNontangentialLimit]

end JuliaCaratheodory

/-! ### Section 4: Elliptic Automorphisms and the Denjoy–Wolff Theorem -/

section DenjoyWolff

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` is an **elliptic automorphism** if it is a
holomorphic bijection of `ball 0 1` onto itself possessing a fixed point in `ball 0 1`. -/
def IsEllipticAut (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) (ball 0 1) ∧
    ∃ z ∈ ball (0 : ℂ) 1, φ z = z

/-- Defining formula for `Complex.IsEllipticAut`. -/
theorem isEllipticAut_def (φ : ℂ → ℂ) :
    IsEllipticAut φ ↔
      DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) (ball 0 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, φ z = z := Iff.rfl

/-- Characterization of `Complex.IsEllipticAut`. -/
@[simp, grind =]
theorem isEllipticAut_iff {φ : ℂ → ℂ} :
    IsEllipticAut φ ↔
      DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) (ball 0 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, φ z = z := Iff.rfl

/-- Positive witness for `Complex.IsEllipticAut`: the identity map is an elliptic automorphism. -/
theorem isEllipticAut_id : IsEllipticAut id :=
  ⟨differentiableOn_id, bijOn_id _, 0, mem_ball_self one_pos, rfl⟩

/-- Negative witness for `Complex.IsEllipticAut`: the constant zero map is not an elliptic
automorphism. -/
theorem not_isEllipticAut_zero : ¬ IsEllipticAut (fun _ : ℂ ↦ (0 : ℂ)) := fun h ↦ by
  have heq := h.2.1.injOn (mem_ball_self one_pos)
    (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ ball 0 1) rfl
  norm_num at heq

private lemma horocycle_iff_julia_one {w z fz : ℂ} (hw : ‖w‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : fz ∈ ball (0 : ℂ) 1) :
    ((w + z) / (w - z)).re ≤ ((w + fz) / (w - fz)).re ↔
      ‖w - fz‖ ^ 2 / (1 - ‖fz‖ ^ 2) ≤ ‖w - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  rw [re_add_div_sub_eq hw, re_add_div_sub_eq hw]
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have h1fz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hfz)
  have hd1 : 0 < ‖w - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one hw hz)) 2
  have hd2 : 0 < ‖w - fz‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one hw hfz)) 2
  rw [div_le_div_iff₀ hd1 hd2, div_le_div_iff₀ h1fz h1z]; constructor <;> intro h <;> linarith

private lemma hasDerivAt_schwarzPickConjugate_zero_of_fixedPt {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hfw : φ w = w) :
    HasDerivAt (TauCeti.schwarzPickConjugate φ w) (deriv φ w) 0 := by
  have hhp : (1 : ℂ) - starRingEnd ℂ (φ w) * φ w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hw)).le (mem_ball_zero_iff.mp (hmaps hw))
  have h := TauCeti.hasDerivAt_schwarzPickConjugate_zero hhp
    (hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  rwa [hfw, mul_div_cancel_right₀ _ (by rwa [← hfw])] at h

/-- A holomorphic self-map `φ` of `ball 0 1` is an elliptic automorphism if and only if it fixes a
point `w ∈ ball 0 1` with `‖deriv φ w‖ = 1`. -/
theorem isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsEllipticAut φ ↔ ∃ w ∈ ball (0 : ℂ) 1, φ w = w ∧ ‖deriv φ w‖ = 1 := by
  constructor
  · rintro ⟨_, hbij, w, hw, hfw⟩
    have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
    refine ⟨w, hw, hfw, le_antisymm ?_ ?_⟩
    · have h1 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ hmaps hw
      rwa [hfw, div_le_div_iff_of_pos_right hpos] at h1
    · let ψ := Function.invFunOn φ (ball 0 1)
      have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
        simpa [hbij.image_eq] using hφ.invFunOn isOpen_ball hbij.injOn
      have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun _ hu ↦ by
        rw [← hbij.image_eq] at hu; exact Function.invFunOn_mem hu
      have hψd := TauCeti.hasDerivAt_invFunOn hφ isOpen_ball hbij.injOn hw
      have h2 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hψ_maps hw
      rw [show ψ w = w by simpa [hfw] using hbij.injOn.leftInvOn_invFunOn hw,
        (by simpa [hfw] using hψd : HasDerivAt ψ (deriv φ w)⁻¹ w).deriv, norm_inv,
        div_le_div_iff_of_pos_right hpos] at h2
      have hdpos : 0 < ‖deriv φ w‖ := by
        by_contra h0; push Not at h0
        have hid : HasDerivAt (ψ ∘ φ) 1 w := (hasDerivAt_id w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
            fun _ hu ↦ hbij.injOn.leftInvOn_invFunOn hu)
        have h10 :=
          (hψd.comp w (hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).unique hid
        simp [norm_le_zero_iff.mp h0] at h10
      exact (inv_le_one_iff₀.mp h2).resolve_left hdpos.not_ge
  · rintro ⟨w, hw, hfw, hderiv⟩
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    obtain ⟨hψd, hψm, hψ0⟩ :=
      TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hφ hmaps hw_lt
    have hψd0 := hasDerivAt_schwarzPickConjugate_zero_of_fixedPt hφ hmaps hw hfw
    have hψ_cl : MapsTo (TauCeti.schwarzPickConjugate φ w) (ball 0 1)
        (closedBall (TauCeti.schwarzPickConjugate φ w 0) 1) :=
      hψ0.symm ▸ fun _ hu ↦ ball_subset_closedBall (hψm hu)
    obtain ⟨C, hC, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hψd hψ_cl
      ⟨0, mem_ball_self one_pos, by rw [dslope_same, hψd0.deriv, hderiv, div_one]⟩
    let z : ℂ := if w = 0 then (1 / 2 : ℂ) else 0
    have hz : z ∈ ball (0 : ℂ) 1 := by
      dsimp only [z]; split_ifs
      · rw [mem_ball_zero_iff]; norm_num
      · exact mem_ball_self one_pos
    have hne : z ≠ w := by
      dsimp only [z]; split_ifs with h0
      · rw [h0]; norm_num
      · exact Ne.symm h0
    have hph : TauCeti.pseudoHyperbolicExpr (φ z) (φ w) = TauCeti.pseudoHyperbolicExpr z w := by
      rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def,
        ← TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := φ) hw_lt
          (mem_ball_zero_iff.mp hz)]
      have hev := haff (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_lt hz)
      simp only [hψ0, sub_zero, zero_add, smul_eq_mul] at hev
      rw [hev, norm_mul, show ‖C‖ = 1 by simpa using hC, mul_one]
    exact ⟨hφ, TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hφ hmaps hz hw hne hph, w, hw, hfw⟩

private lemma iterate_differentiableOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    ∀ n, DifferentiableOn ℂ (φ^[n]) (ball 0 1)
  | 0 => differentiableOn_id
  | n + 1 => by
    rw [Function.iterate_succ']
    exact hφ.comp (iterate_differentiableOn hφ hmaps n) (hmaps.iterate n)

private lemma isLocallyBoundedOn_iterate {φ : ℂ → ℂ}
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) (s : ℕ → ℕ) :
    TauCeti.IsLocallyBoundedOn (fun k ↦ φ^[s k]) (ball (0 : ℂ) 1) :=
  TauCeti.isLocallyBoundedOn_def.mpr fun _ hK _ ↦
    ⟨1, fun k _ hz ↦ (mem_ball_zero_iff.mp (hmaps.iterate (s k) (hK hz))).le⟩

private lemma tendstoLocallyUniformlyOn_iterate_of_fixedPt {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hfw : φ w = w) (hnot : ¬ IsEllipticAut φ) :
    ‖deriv φ w‖ < 1 ∧
      TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hderiv_lt : ‖deriv φ w‖ < 1 := by
    have hle : ‖deriv φ w‖ ≤ 1 := by
      have h1 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ hmaps hw
      rwa [hfw, div_le_div_iff_of_pos_right
        (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt)] at h1
    exact hle.lt_of_ne fun heq ↦
      hnot ((isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hφ hmaps).mpr ⟨w, hw, hfw, heq⟩)
  refine ⟨hderiv_lt, ?_⟩
  let ψ := TauCeti.schwarzPickConjugate φ w
  let M : ℂ → ℂ := fun z ↦ (z - w) / (1 - starRingEnd ℂ w * z)
  let Minv : ℂ → ℂ := fun ξ ↦ (ξ - (-w)) / (1 - starRingEnd ℂ (-w) * ξ)
  obtain ⟨hψd, hψm, hψ0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hφ hmaps hw_lt
  have hψd0 : deriv ψ 0 = deriv φ w :=
    (hasDerivAt_schwarzPickConjugate_zero_of_fixedPt hφ hmaps hw hfw).deriv
  have hnotrot : ∀ c : ℂ, ‖c‖ = 1 → ¬ EqOn ψ (fun z ↦ c * z) (ball 0 1) := fun c hc heq ↦ by
    have hd : HasDerivAt ψ c 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) heq)
    rw [← hd.deriv, hψd0] at hc; linarith
  have hconj_it : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ψ^[n] (M z) = M (φ^[n] z) := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro z hz; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hz]
      simpa [ψ, M, hfw] using TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := φ)
        hw_lt (mem_ball_zero_iff.mp (hmaps.iterate n hz))
  have hMinv_cont : ContinuousAt Minv 0 :=
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -w)
      (by simpa using hw_lt)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε x hx
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hMinv_cont ε hε
  let R : ℝ := (‖M x‖ + 1) / 2
  have hMx_lt : ‖M x‖ < 1 :=
    mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_lt hx)
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg (M x)]
  let q : ℝ := (R + ‖deriv φ w‖) / (1 + R * ‖deriv φ w‖)
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    dsimp only [q]; rw [div_lt_one (by positivity)]; nlinarith [norm_nonneg (deriv φ w)]
  have hiter_bd : ∀ n, ∀ u : ℂ, ‖u‖ ≤ R → ‖ψ^[n] u‖ ≤ q ^ n * R := fun n ↦ by
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      have hun_le : ‖ψ^[n] u‖ ≤ R :=
        (ih u hu).trans (by nlinarith [pow_le_one₀ hq_nn hq_lt.le (n := n)])
      have hstep := norm_le_mul_div_of_mapsTo_ball_zero hψd hψm hψ0 hnotrot
        (mem_ball_zero_iff.mpr (hun_le.trans_lt hR_lt))
      rw [hψd0, mul_div_assoc] at hstep
      have hfrac : (‖ψ^[n] u‖ + ‖deriv φ w‖) / (1 + ‖ψ^[n] u‖ * ‖deriv φ w‖) ≤ q := by
        dsimp only [q]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 0 ≤ 1 - ‖deriv φ w‖ ^ 2 := by nlinarith [hderiv_lt, norm_nonneg (deriv φ w)]
        nlinarith
      rw [Function.iterate_succ_apply']
      exact hstep.trans ((mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)).trans
        (by rw [pow_succ', mul_assoc, mul_comm ‖ψ^[n] u‖ q]
            exact mul_le_mul_of_nonneg_left (ih u hu) hq_nn))
  have hM_cont : ContinuousAt M x :=
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_lt).differentiableAt
      (isOpen_ball.mem_nhds hx)).continuousAt
  refine ⟨ball (0 : ℂ) 1 ∩ M ⁻¹' ball 0 R,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hM_cont.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; dsimp only [R]; linarith)))), ?_⟩
  have hq_lim : Tendsto (fun n : ℕ ↦ q ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const R
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hq_lim δ hδ_pos)] with n hn z hz
  have hψn_lt : ‖ψ^[n] (M z)‖ < δ := (hiter_bd n (M z) (mem_ball_zero_iff.mp hz.2).le).trans_lt
    (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn)
  rw [show φ^[n] z = Minv (ψ^[n] (M z)) by rw [hconj_it n z hz.1]; exact
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_lt (hmaps.iterate n hz.1)).symm,
    show w = Minv 0 by simp [Minv], dist_comm]
  exact hδ_spec (by simpa [dist_zero_right] using hψn_lt)

private lemma cayley_eq_add_div_sub {w z : ℂ} (hw : ‖w‖ = 1) :
    (1 + z * starRingEnd ℂ w) / (1 - z * starRingEnd ℂ w) = (w + z) / (w - z) := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hmul : w * starRingEnd ℂ w = 1 := by rw [mul_comm]; exact conj_mul_self_of_norm_eq_one hw
  rw [← show w * (1 + z * starRingEnd ℂ w) = w + z by linear_combination z * hmul,
    ← show w * (1 - z * starRingEnd ℂ w) = w - z by linear_combination -z * hmul,
    mul_div_mul_left _ _ hw_ne]

private lemma tendsto_comp_of_tendstoLocallyUniformlyOn {H : ℕ → ℂ → ℂ} {h : ℂ → ℂ} {a : ℕ → ℂ}
    {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hH : TendstoLocallyUniformlyOn H h atTop (ball 0 1))
    (hh : ContinuousAt h y) (ha : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun n ↦ H n (a n)) atTop (𝓝 (h y)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hH _
      ((closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
      (isCompact_closedBall y (r / 2))) (ε / 2) (half_pos hε)).and ((ha.eventually
    (closedBall_mem_nhds y (half_pos hr_pos))).and (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (hh.tendsto.comp ha) (ε / 2) (half_pos hε)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hu, hmem, hhh⟩ := hN n hn
  have h1 := hu (a n) hmem; rw [dist_comm] at h1; simp only [Function.comp_apply] at hhh
  exact (dist_triangle _ (h (a n)) _).trans_lt (by linarith)

private lemma horocycle_iterate {φ : ℂ → ℂ} (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) {w : ℂ}
    (hhoro : ∀ z ∈ ball (0 : ℂ) 1, ((w + z) / (w - z)).re ≤ ((w + φ z) / (w - φ z)).re) :
    ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ((w + z) / (w - z)).re ≤ ((w + φ^[n] z) / (w - φ^[n] z)).re
  | 0, _, _ => le_rfl
  | n + 1, z, hz => by
    rw [Function.iterate_succ_apply']
    exact (horocycle_iterate hmaps hhoro n z hz).trans (hhoro _ (hmaps.iterate n hz))

private lemma subseq_limit_eq_const_of_horocycle {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hnofix : ∀ z ∈ ball (0 : ℂ) 1, φ z ≠ z) {w : ℂ} (hw : ‖w‖ = 1)
    (hhoro : ∀ z ∈ ball (0 : ℂ) 1, ((w + z) / (w - z)).re ≤ ((w + φ z) / (w - φ z)).re)
    {p : ℕ → ℕ} (hp : StrictMono p) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlim : TendstoLocallyUniformlyOn (fun k z ↦ φ^[p k] z) g atTop (ball 0 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, g z = w := by
  have hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (hlim.tendsto_at hz).norm
      (Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp (hmaps.iterate (p k) hz)).le)
  by_cases hmax : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · obtain ⟨z₀, hz₀, hg0⟩ := hmax
    have hg_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hg hz₀ (fun z hz ↦ by simp [hg_le z hz, hg0])
    have hPpos : 0 < ((w + z₀) / (w - z₀)).re := by
      rw [re_add_div_sub_eq hw]
      exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀))
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one hw hz₀)) 2)
    have hle0 : ((w + z₀) / (w - z₀)).re * ‖w - g z₀‖ ^ 2 ≤ 1 - ‖g z₀‖ ^ 2 :=
      le_of_tendsto_of_tendsto
        ((((tendsto_const_nhds.sub (hlim.tendsto_at hz₀)).norm).pow 2).const_mul _)
        (tendsto_const_nhds.sub ((hlim.tendsto_at hz₀).norm.pow 2)) (Eventually.of_forall fun k ↦ by
          have hk := horocycle_iterate hmaps hhoro (p k) z₀ hz₀
          rw [re_add_div_sub_eq (u := w) (z := φ^[p k] z₀) hw] at hk
          exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr
            (sub_ne_zero_of_norm_eq_one hw (hmaps.iterate (p k) hz₀))) 2)).mp hk)
    rw [hg0, one_pow, sub_self] at hle0
    exact fun z hz ↦ (hg_const hz).trans (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle0 hPpos) (sq_nonneg _))))).symm
  · push Not at hmax
    have hg_ball : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ ball (0 : ℂ) 1 := fun z hz ↦
      mem_ball_zero_iff.mpr ((hg_le z hz).lt_of_ne (hmax z hz))
    exfalso; have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rcases (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball 0 1).isPreconnected with ⟨c, hc⟩ | hopen
    · have hc_ball : c ∈ ball (0 : ℂ) 1 := hc 0 h0 ▸ hg_ball 0 h0
      have h1 : Tendsto (fun k ↦ φ (φ^[p k] 0)) atTop (𝓝 (φ c)) :=
        ((hφ.differentiableAt (isOpen_ball.mem_nhds hc_ball)).continuousAt).tendsto.comp
          (hc 0 h0 ▸ hlim.tendsto_at h0)
      exact hnofix c hc_ball (tendsto_nhds_unique (h1.congr fun k ↦
        (Function.iterate_succ_apply' φ (p k) 0).symm.trans (Function.iterate_succ_apply φ (p k) 0))
        (hc (φ 0) (hmaps h0) ▸ hlim.tendsto_at (hmaps h0)))
    · let m : ℕ → ℕ := fun k ↦ p (k + 1) - p k
      have hm_pos : ∀ k, 1 ≤ m k := fun k ↦ Nat.sub_pos_of_lt (hp (Nat.lt_succ_self k))
      have hm_add : ∀ k, m k + p k = p (k + 1) := fun k ↦
        Nat.sub_add_cancel (hp (Nat.lt_succ_self k)).le
      obtain ⟨q, h, hq, hh, hh_lim⟩ := TauCeti.montel isOpen_ball
        (fun k ↦ iterate_differentiableOn hφ hmaps (m k)) (isLocallyBoundedOn_iterate hmaps m)
      have hhg : ∀ z ∈ ball (0 : ℂ) 1, h (g z) = g z := fun z hz ↦
        tendsto_nhds_unique ((tendsto_comp_of_tendstoLocallyUniformlyOn (hg_ball z hz) hh_lim
          ((hh.differentiableAt (isOpen_ball.mem_nhds (hg_ball z hz))).continuousAt)
          ((hlim.tendsto_at hz).comp hq.tendsto_atTop)).congr fun j ↦ by
            simp only [Function.comp_apply]; rw [← Function.iterate_add_apply, hm_add])
          ((hlim.tendsto_at hz).comp ((tendsto_add_atTop_nat 1).comp hq.tendsto_atTop))
      have hh_id : ∀ z ∈ ball (0 : ℂ) 1, h z = z :=
        (hh.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
          (convex_ball 0 1).isPreconnected (hg_ball 0 h0) (Filter.eventually_of_mem
            ((hopen (ball 0 1) Subset.rfl isOpen_ball).mem_nhds ⟨0, h0, rfl⟩)
            (by rintro _ ⟨u, hu, rfl⟩; exact hhg u hu))
      have hPeq : ∀ z ∈ ball (0 : ℂ) 1, ((w + φ z) / (w - φ z)).re = ((w + z) / (w - z)).re :=
        fun z hz ↦ by
          have htz : Tendsto (fun j ↦ φ^[m (q j)] z) atTop (𝓝 z) := by
            simpa [hh_id z hz] using hh_lim.tendsto_at hz
          refine le_antisymm (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
            ((tendsto_const_nhds.add htz).div (tendsto_const_nhds.sub htz)
              (sub_ne_zero_of_norm_eq_one hw hz))) (Eventually.of_forall fun j ↦ ?_)) (hhoro z hz)
          have h1 := horocycle_iterate hmaps hhoro (m (q j) - 1) (φ z) (hmaps hz)
          rwa [show φ^[m (q j) - 1] (φ z) = φ^[m (q j)] z by
            rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
              Nat.sub_add_cancel (hm_pos _)]] at h1
      let G : ℂ → ℂ := fun z ↦ (w + φ z) / (w - φ z) - (w + z) / (w - z)
      have hG_diff : DifferentiableOn ℂ G (ball 0 1) := (differentiableOn_cayley hφ hmaps hw).sub
        (differentiableOn_cayley differentiableOn_id (mapsTo_id _) hw)
      obtain ⟨k, hk⟩ := (hG_diff.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const (c₀ := 0)
        (fun z hz ↦ by dsimp only [G]; rw [sub_re, hPeq z hz, sub_self]) isOpen_ball
        ((convex_ball (0 : ℂ) 1).isConnected ⟨0, h0⟩)
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
      have hlin : ∀ n, (w + φ^[n] 0) / (w - φ^[n] 0) = 1 + (n : ℂ) * k := fun n ↦ by
        induction n with
        | zero => simp [div_self hw_ne]
        | succ n ih =>
          have hstep := hk (φ^[n] 0) (hmaps.iterate n h0)
          dsimp only [G] at hstep; rw [Function.iterate_succ_apply']
          push_cast; linear_combination hstep + ih
      have ht0 : Tendsto (fun j ↦ φ^[m (q j)] 0) atTop (𝓝 0) := by
        simpa [hh_id 0 h0] using hh_lim.tendsto_at h0
      have hlim1 : Tendsto (fun j ↦ (w + φ^[m (q j)] 0) / (w - φ^[m (q j)] 0)) atTop (𝓝 1) := by
        have h := ((tendsto_const_nhds (x := w)).add ht0).div
          ((tendsto_const_nhds (x := w)).sub ht0) (by simpa using hw_ne)
        exact (by simpa [div_self hw_ne] using h : Tendsto
          ((fun x ↦ w + φ^[m (q x)] 0) / fun x ↦ w - φ^[m (q x)] 0) atTop (𝓝 1)).congr fun _ ↦ rfl
      have hk0 : k = 0 := by
        have hmk : Tendsto (fun j ↦ ‖((m (q j) : ℝ) : ℂ) * k‖) atTop (𝓝 0) := by
          have := (hlim1.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
          rw [sub_self, norm_zero] at this
          exact this.congr fun j ↦ by rw [hlin (m (q j))]; simp
        exact norm_le_zero_iff.mp (ge_of_tendsto hmk (Eventually.of_forall fun j ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          have h1 : (1 : ℝ) ≤ (m (q j) : ℝ) := by exact_mod_cast hm_pos (q j)
          nlinarith [norm_nonneg k]))
      have hG0 := hk 0 h0; rw [hk0] at hG0; dsimp only [G] at hG0
      rw [add_zero, sub_zero, div_self hw_ne, sub_eq_zero,
        div_eq_one_iff_eq (sub_ne_zero_of_norm_eq_one hw (hmaps h0))] at hG0
      exact hnofix 0 h0 (by linear_combination (1 / 2 : ℂ) * hG0)

/-- **Denjoy–Wolff Theorem**: every holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1` that is
not an elliptic automorphism has a unique Denjoy–Wolff point `w ∈ Metric.closedBall (0 : ℂ) 1`
such that the iterates `φ^[n]` converge locally uniformly on `ball 0 1` to the constant `w`.
Moreover, if `w ∈ ball 0 1` then `φ w = w` and `‖deriv φ w‖ < 1`, whereas if `w ∈ sphere 0 1`
then `φ` has nontangential limit `w` and real angular derivative `δ ∈ (0, 1]` at `w`. -/
theorem denjoy_wolff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hnot : ¬ IsEllipticAut φ) :
    ∃! w ∈ closedBall (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1) ∧
      (w ∈ ball (0 : ℂ) 1 → φ w = w ∧ ‖deriv φ w‖ < 1) ∧
      (w ∈ sphere (0 : ℂ) 1 → HasNontangentialLimit φ w w ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt φ w w (δ : ℂ)) := by
  have huniq : ∀ w₁ w₂ : ℂ,
      TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w₁) atTop (ball 0 1) →
      TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w₂) atTop (ball 0 1) → w₁ = w₂ :=
    fun _ _ h₁ h₂ ↦ tendsto_nhds_unique
      (h₁.tendsto_at (mem_ball_self one_pos)) (h₂.tendsto_at (mem_ball_self one_pos))
  by_cases hfix : ∃ w ∈ ball (0 : ℂ) 1, φ w = w
  · obtain ⟨w, hw, hfw⟩ := hfix
    obtain ⟨hderiv, hconv⟩ := tendstoLocallyUniformlyOn_iterate_of_fixedPt hφ hmaps hw hfw hnot
    exact ⟨w, ⟨ball_subset_closedBall hw, hconv, fun _ ↦ ⟨hfw, hderiv⟩,
      fun hs ↦ ((mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hs)).elim⟩,
      fun w' ⟨_, hconv', _, _⟩ ↦ huniq w' w hconv' hconv⟩
  · push Not at hfix
    obtain ⟨w, hw_sph, hhoro_c⟩ := exists_mem_sphere_re_cayley_le_of_no_fixedPt hφ hmaps hfix
    have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hhoro : ∀ z ∈ ball (0 : ℂ) 1, ((w + z) / (w - z)).re ≤ ((w + φ z) / (w - φ z)).re :=
      fun z hz ↦ by simpa [cayley_eq_add_div_sub hw] using hhoro_c z hz
    have hconv : TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1) := by
      by_contra hnc
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hnc; push Not at hnc
      obtain ⟨K, hK_sub, hK_cpt, hnu⟩ := hnc
      rw [Metric.tendstoUniformlyOn_iff] at hnu; push Not at hnu
      obtain ⟨ε, hε, hfreq⟩ := hnu
      obtain ⟨p, hp, hpe⟩ := Filter.extraction_of_frequently_atTop hfreq
      obtain ⟨q, g, hq, hg, hg_lim⟩ := TauCeti.montel isOpen_ball
        (fun k ↦ iterate_differentiableOn hφ hmaps (p k)) (isLocallyBoundedOn_iterate hmaps p)
      have hgw := subseq_limit_eq_const_of_horocycle hφ hmaps hfix hw hhoro (hp.comp hq) hg hg_lim
      obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hg_lim K hK_sub hK_cpt)
        ε hε).exists
      obtain ⟨z, hzK, hzε⟩ := hpe (q j)
      have hlt := hj z hzK; rw [hgw z (hK_sub hzK)] at hlt; linarith
    have hlim_w : HasNontangentialLimit φ w w := hasNontangentialLimit_of_julia hmaps zero_le_one
      fun z hz ↦ by rw [one_mul]; exact (horocycle_iff_julia_one hw hz (hmaps hz)).mp (hhoro z hz)
    have hle1 : lowerDilationLim φ w ≤ (1 : EReal) := by
      simpa using lowerDilationLim_le_inv_of_horocycle hmaps hw hw one_pos fun z hz ↦ by
        simpa [re_add_div_sub_eq hw] using hhoro z hz
    obtain ⟨δ, hδ⟩ := (lowerDilationLim_lt_top_iff_exists_real hφ hmaps hw).mp
      (hle1.trans_lt (EReal.coe_lt_top 1))
    obtain ⟨hδ_pos, η, _, hφ_lim, hang, _, _⟩ := julia_caratheodory_eq hφ hmaps hw hδ
    rcases (hφ_lim.unique hw hlim_w).symm with rfl
    rw [conj_mul_self_of_norm_eq_one hw, one_mul] at hang
    exact ⟨w, ⟨sphere_subset_closedBall hw_sph, hconv,
      fun hb ↦ ((mem_ball_zero_iff.mp hb).ne hw).elim,
      fun _ ↦ ⟨hlim_w, δ, hδ_pos, by rw [hδ] at hle1; exact_mod_cast hle1, hang⟩⟩,
      fun w' ⟨_, hconv', _, _⟩ ↦ huniq w' w hconv' hconv⟩

/-- **Converse boundary characterization of the Denjoy–Wolff point**: if the iterates `φ^[n]` of a
holomorphic self-map `φ` of `ball 0 1` converge locally uniformly on `ball 0 1` to
`w ∈ closedBall 0 1`, and `ζ ∈ sphere 0 1` is a boundary fixed point with real angular derivative
`δ ≤ 1`, then `w = ζ` (and in particular `w ∉ ball 0 1`). -/
theorem eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {w ζ : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ w) atTop (ball 0 1))
    {δ : ℝ} (hδ : δ ≤ 1) (hang : HasAngularDerivAt φ ζ ζ (δ : ℂ)) : w = ζ := by
  have hζ : ‖ζ‖ = 1 := hang.1
  have hnorm_δ : ‖(δ : ℂ)‖ = δ := by
    simpa using (congrArg Complex.re (hang.eq_real_of_fixedPt hφ hmaps).2).symm
  have hhoro : ∀ z ∈ ball (0 : ℂ) 1, ((ζ + z) / (ζ - z)).re ≤ ((ζ + φ z) / (ζ - φ z)).re :=
    fun z hz ↦ (horocycle_iff_julia_one hζ hz (hmaps hz)).mpr <|
      (julia_lemma_of_hasAngularDerivAt hφ hmaps hang z hz).trans <| by
        rw [hnorm_δ]; exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _)
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).le) hδ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hw_lt | hw_eq
  · exfalso
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_lt
    have hfw : φ w = w := tendsto_nhds_unique (((hφ.differentiableAt
      (isOpen_ball.mem_nhds hw_ball)).continuousAt).tendsto.comp (hconv.tendsto_at h0))
      (((hconv.tendsto_at h0).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ Function.iterate_succ_apply' φ n 0)
    let G : ℂ → ℂ := fun z ↦ (ζ + φ z) / (ζ - φ z) - (ζ + z) / (ζ - z)
    have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
      (differentiableOn_cayley hφ hmaps hζ).sub
        (differentiableOn_cayley differentiableOn_id (mapsTo_id _) hζ)
    have hGw : G w = 0 := by simp [G, hfw]
    have hH_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball 0 1).isPreconnected
      isOpen_ball (hG_diff.neg.cexp) hw_ball fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, Function.comp_apply, Pi.neg_apply, Complex.norm_exp, neg_re,
          hGw, neg_zero, zero_re, Real.exp_zero, Real.exp_le_one_iff, neg_nonpos]
        dsimp only [G]; rw [sub_re, sub_nonneg]; exact hhoro z hz
    obtain ⟨c, hc⟩ := (hG_diff.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const (c₀ := 0)
      (fun z hz ↦ by
        have h := hH_eq hz
        simp only [Function.comp_apply, Function.const_apply, Pi.neg_apply, Complex.norm_exp,
          neg_re, hGw, neg_zero, zero_re, Real.exp_zero] at h
        linarith [Real.exp_injective (h.trans Real.exp_zero.symm)])
      isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, h0⟩)
    have hφ_id : ∀ z ∈ ball (0 : ℂ) 1, φ z = z := fun z hz ↦ by
      have h := (hc z hz).trans ((hc w hw_ball).symm.trans hGw); dsimp only [G] at h
      rw [sub_eq_zero, div_eq_div_iff (sub_ne_zero_of_norm_eq_one hζ (hmaps hz))
        (sub_ne_zero_of_norm_eq_one hζ hz)] at h
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * ζ * (φ z - z) = 0 by linear_combination h))
        |>.resolve_left (mul_ne_zero two_ne_zero hζ0))
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hbad : (1 / 2 : ℂ) = 0 := (tendsto_nhds_unique tendsto_const_nhds
      ((hconv.tendsto_at hhalf).congr fun n ↦
        Function.IsFixedPt.iterate (hφ_id (1 / 2) hhalf) n)).trans
      (tendsto_nhds_unique tendsto_const_nhds
        ((hconv.tendsto_at h0).congr fun n ↦ Function.IsFixedPt.iterate (hφ_id 0 h0) n)).symm
    norm_num at hbad
  · have hle0 : ‖ζ - w‖ ^ 2 ≤ 1 - ‖w‖ ^ 2 := le_of_tendsto_of_tendsto
      (((tendsto_const_nhds.sub (hconv.tendsto_at h0)).norm).pow 2)
      (tendsto_const_nhds.sub ((hconv.tendsto_at h0).norm.pow 2)) (Eventually.of_forall fun n ↦ by
        have hn := horocycle_iterate hmaps hhoro n 0 h0
        rw [re_add_div_sub_eq hζ, re_add_div_sub_eq hζ, norm_zero, zero_pow two_ne_zero, sub_zero,
          sub_zero, hζ, one_pow, div_one] at hn
        simpa using (le_div_iff₀ (pow_pos (norm_pos_iff.mpr
          (sub_ne_zero_of_norm_eq_one hζ (hmaps.iterate n h0))) 2)).mp hn)
    rw [hw_eq, one_pow, sub_self] at hle0
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [sq_nonneg ‖ζ - w‖, norm_nonneg (ζ - w)]))).symm

end DenjoyWolff

end Complex
