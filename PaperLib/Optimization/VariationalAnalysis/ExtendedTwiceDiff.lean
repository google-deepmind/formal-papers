module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extended Twice Differentiability in Variational Analysis

This module develops extended twice differentiability (in the sense of Rockafellar and Wets,
Chapter 13) for extended-real-valued functions `f : H → EReal` and vector-valued mappings
`F : H₁ → H₂` on real inner product spaces.

An extended-real-valued function `f : H → EReal` is *extended twice differentiable* at `xBar`
with gradient `g` and extended Hessian `A : H →L[ℝ] H` if `f` is finite and locally Lipschitz
on a neighborhood `U` of `xBar`, differentiable at `xBar` with gradient `g`, differentiable at
every point of a full-measure subset `D ⊆ U`, and its gradient satisfies the first-order
expansion `∇f(x) = g + A (x - xBar) + o(‖x - xBar‖)` as `x → xBar` along `D \ {xBar}`.

## Main Results

- `VariationalAnalysis.IsExtendedTwiceDiffAt`: definition and basic API (uniqueness of gradient
  and extended Hessian, local congruence, negation, scalar multiplication, addition, and
  implication from classical twice differentiability and `C²`).
- `VariationalAnalysis.IsExtendedTwiceDiffAt.hasStrictFDerivAt`: strict differentiability at
  `xBar`.
- `VariationalAnalysis.IsExtendedTwiceDiffAt.isLittleO_quadraticExpansion` and
  `VariationalAnalysis.IsExtendedTwiceDiffAt.quadraticExpansion`: second-order Taylor
  expansion at `xBar`.
- `VariationalAnalysis.IsExtendedTwiceDiffAt.inner_hessian_comm` and
  `VariationalAnalysis.IsExtendedTwiceDiffAt.adjoint_eq`: symmetry (self-adjointness) of the
  extended Hessian `A`.
- `VariationalAnalysis.IsExtendedTwiceDiffAt.innerLimitingSubdiff_expansion` and
  `VariationalAnalysis.IsExtendedTwiceDiffAt.innerLimitingSubdiff_eq_singleton`: first-order
  subdifferential expansion and singleton limiting subdifferential at `xBar`.
- `VariationalAnalysis.IsExtendedTwiceDiffAtVec`: coordinate-free vector-valued extended
  twice differentiability, equivalence with basis/coordinate conditions, local Lipschitz
  continuity, strict differentiability, quadratic expansion, and `C²` sufficiency.

All theorems are proved under standard Lean axioms.

## References

* Nguyen Huy Chieu, Nguyen Thi Quynh Trang, Ha Anh Tuan, *Quadratic Growth and Strong Metric
  Subregularity of the Subdifferential for a Class of Non-prox-regular Functions*,
  arXiv:2109.03399 (2021) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Topology
open scoped NNReal InnerProductSpace

public section

namespace VariationalAnalysis

section DefAndBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma toDual_eq_innerSL [CompleteSpace H] (g : H) :
    InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma eventuallyEq_gradient_eq [CompleteSpace H] {φ₁ φ₂ : H → ℝ} {x : H}
    (h : φ₁ =ᶠ[𝓝 x] φ₂) : gradient φ₁ x = gradient φ₂ x := by
  rw [gradient, gradient, h.fderiv_eq]

private lemma hasGradientAt_const_mul [CompleteSpace H] {φ : H → ℝ} {g x : H} (c : ℝ)
    (h : HasGradientAt φ g x) : HasGradientAt (fun y ↦ c * φ y) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp h).const_smul c

private lemma hasGradientAt_add [CompleteSpace H] {φ₁ φ₂ : H → ℝ} {g₁ g₂ x : H}
    (h₁ : HasGradientAt φ₁ g₁ x) (h₂ : HasGradientAt φ₂ g₂ x) :
    HasGradientAt (fun y ↦ φ₁ y + φ₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp h₁).add (hasGradientAt_iff_hasFDerivAt.mp h₂)

private lemma lipschitzOnWith_congr {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {K : ℝ≥0} {f g : α → β} {s : Set α} (hf : LipschitzOnWith K f s)
    (hfg : ∀ x ∈ s, f x = g x) : LipschitzOnWith K g s :=
  fun x hx y hy ↦ by rw [← hfg x hx, ← hfg y hy]; exact hf hx hy

/-- An extended-real-valued function `f : H → EReal` is *extended twice differentiable* at
`xBar` with gradient `g` and extended Hessian `A : H →L[ℝ] H` if on a neighborhood `U` of
`xBar` it is finite and Lipschitz, differentiable at `xBar` with gradient `g`, differentiable
on a full-measure subset `D ⊆ U`, and its gradient admits the first-order approximation
`g + A (x - xBar)` along `D \ {xBar}`. -/
def IsExtendedTwiceDiffAt [CompleteSpace H] [MeasureSpace H]
    (f : H → EReal) (xBar g : H) (A : H →L[ℝ] H) : Prop :=
  ∃ (U D : Set H) (K : ℝ≥0),
    U ∈ 𝓝 xBar ∧ D ⊆ U ∧ MeasureTheory.volume (U \ D) = 0 ∧
    (∀ x ∈ U, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
    LipschitzOnWith K (fun x ↦ (f x).toReal) U ∧
    HasGradientAt (fun x ↦ (f x).toReal) g xBar ∧
    (∀ x ∈ D, DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) ∧
    Filter.Tendsto
      (fun x ↦ ‖x - xBar‖⁻¹ *
        ‖gradient (fun y ↦ (f y).toReal) x - g - A (x - xBar)‖)
      (𝓝[D \ {xBar}] xBar) (𝓝 0)

/-- Definitional unfolding of `VariationalAnalysis.IsExtendedTwiceDiffAt`. -/
theorem isExtendedTwiceDiffAt_def [CompleteSpace H] [MeasureSpace H]
    (f : H → EReal) (xBar g : H) (A : H →L[ℝ] H) :
    IsExtendedTwiceDiffAt f xBar g A ↔
      ∃ (U D : Set H) (K : ℝ≥0),
        U ∈ 𝓝 xBar ∧ D ⊆ U ∧ MeasureTheory.volume (U \ D) = 0 ∧
        (∀ x ∈ U, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        LipschitzOnWith K (fun x ↦ (f x).toReal) U ∧
        HasGradientAt (fun x ↦ (f x).toReal) g xBar ∧
        (∀ x ∈ D, DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) ∧
        Filter.Tendsto
          (fun x ↦ ‖x - xBar‖⁻¹ *
            ‖gradient (fun y ↦ (f y).toReal) x - g - A (x - xBar)‖)
          (𝓝[D \ {xBar}] xBar) (𝓝 0) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsExtendedTwiceDiffAt`. -/
@[simp, grind =]
theorem isExtendedTwiceDiffAt_iff [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H} :
    IsExtendedTwiceDiffAt f xBar g A ↔
      ∃ (U D : Set H) (K : ℝ≥0),
        U ∈ 𝓝 xBar ∧ D ⊆ U ∧ MeasureTheory.volume (U \ D) = 0 ∧
        (∀ x ∈ U, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        LipschitzOnWith K (fun x ↦ (f x).toReal) U ∧
        HasGradientAt (fun x ↦ (f x).toReal) g xBar ∧
        (∀ x ∈ D, DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) ∧
        Filter.Tendsto
          (fun x ↦ ‖x - xBar‖⁻¹ *
            ‖gradient (fun y ↦ (f y).toReal) x - g - A (x - xBar)‖)
          (𝓝[D \ {xBar}] xBar) (𝓝 0) := Iff.rfl

/-- Because the remainder quotient vanishes at `xBar` by totalization of `0⁻¹`, the limit
along `𝓝[D \ {xBar}] xBar` is equivalent to the limit along `𝓝[D] xBar`. -/
theorem isExtendedTwiceDiffAt_iff_nhdsWithin [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H} :
    IsExtendedTwiceDiffAt f xBar g A ↔
      ∃ (U D : Set H) (K : ℝ≥0),
        U ∈ 𝓝 xBar ∧ D ⊆ U ∧ MeasureTheory.volume (U \ D) = 0 ∧
        (∀ x ∈ U, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        LipschitzOnWith K (fun x ↦ (f x).toReal) U ∧
        HasGradientAt (fun x ↦ (f x).toReal) g xBar ∧
        (∀ x ∈ D, DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) ∧
        Filter.Tendsto
          (fun x ↦ ‖x - xBar‖⁻¹ *
            ‖gradient (fun y ↦ (f y).toReal) x - g - A (x - xBar)‖)
          (𝓝[D] xBar) (𝓝 0) := by
  rw [isExtendedTwiceDiffAt_iff]
  refine exists₃_congr fun U D K ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦
      ⟨fun h ↦ ?_, fun h ↦ h.mono_left (nhdsWithin_mono xBar Set.sdiff_subset)⟩
  have hD : D ⊆ (D \ {xBar}) ∪ {xBar} := fun x hx ↦ by
    by_cases hxeq : x = xBar
    · exact Or.inr hxeq
    · exact Or.inl ⟨hx, hxeq⟩
  refine (Tendsto.mono_left ?_ (nhdsWithin_mono xBar hD))
  rw [nhdsWithin_union, nhdsWithin_singleton]
  refine Tendsto.sup h (tendsto_pure_left.mpr fun s hs ↦ ?_)
  simpa using mem_of_mem_nhds hs

/-- An extended twice differentiable function does not take the value `⊥` at `xBar`. -/
theorem IsExtendedTwiceDiffAt.ne_bot [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) : f xBar ≠ ⊥ := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, _, hU, _, _, hfin, _⟩
  exact (hfin xBar (mem_of_mem_nhds hU)).1

/-- An extended twice differentiable function does not take the value `⊤` at `xBar`. -/
theorem IsExtendedTwiceDiffAt.ne_top [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) : f xBar ≠ ⊤ := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, _, hU, _, _, hfin, _⟩
  exact (hfin xBar (mem_of_mem_nhds hU)).2

/-- At a point of extended twice differentiability, `f xBar` equals the coercion of its real
part `(f xBar).toReal`. -/
theorem IsExtendedTwiceDiffAt.coe_toReal_eq [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    ((f xBar).toReal : EReal) = f xBar :=
  EReal.coe_toReal hf.ne_top hf.ne_bot

/-- An extended twice differentiable function has gradient `g` at `xBar`. -/
theorem IsExtendedTwiceDiffAt.hasGradientAt [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    HasGradientAt (fun x ↦ (f x).toReal) g xBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨_, _, _, _, _, _, _, _, hg, _⟩
  exact hg

/-- The real part of an extended twice differentiable function is locally Lipschitz at `xBar`. -/
theorem IsExtendedTwiceDiffAt.isLocallyLipschitzAt [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    IsLocallyLipschitzAt (fun x ↦ (f x).toReal) xBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, K, hU, _, _, _, hLip, _⟩
  exact (isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr ⟨U, hU, hLip⟩
    ).isLocallyLipschitzAt

/-- An extended twice differentiable function is locally lower semicontinuous at `xBar`. -/
theorem IsExtendedTwiceDiffAt.isLocallyLowerSemicontinuousAt [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    IsLocallyLowerSemicontinuousAt f xBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, K, hU, _, _, hfin, hLip, _⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr_pos, hrU⟩
  refine isLocallyLowerSemicontinuousAt_iff.mpr
    ⟨hf.ne_bot, hf.ne_top, r / 2, half_pos hr_pos, fun α _ ↦ ?_⟩
  have hcb_sub : Metric.closedBall xBar (r / 2) ⊆ U := fun v hv ↦ hrU <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖v - xBar‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    linarith
  have hcont : ContinuousOn (fun v ↦ (f v).toReal) (Metric.closedBall xBar (r / 2)) :=
    (hLip.mono hcb_sub).continuousOn
  have hset : {v : H | ‖v - xBar‖ ≤ r / 2 ∧ f v ≤ (α : EReal)} =
      Metric.closedBall xBar (r / 2) ∩ (fun v ↦ (f v).toReal) ⁻¹' Set.Iic α := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      Set.mem_preimage, Set.mem_Iic]
    refine and_congr_right fun hv ↦ ?_
    have hvU : v ∈ U := hcb_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    have hcoe : ((f v).toReal : EReal) = f v := EReal.coe_toReal (hfin v hvU).2 (hfin v hvU).1
    exact ⟨fun h ↦ by rw [← hcoe, EReal.coe_le_coe_iff] at h; exact h,
      fun h ↦ by rw [← hcoe, EReal.coe_le_coe_iff]; exact h⟩
  rw [hset]
  exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic

/-- Uniqueness of the gradient in `IsExtendedTwiceDiffAt`. -/
theorem IsExtendedTwiceDiffAt.unique_grad [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g₁ g₂ : H} {A₁ A₂ : H →L[ℝ] H}
    (h₁ : IsExtendedTwiceDiffAt f xBar g₁ A₁)
    (h₂ : IsExtendedTwiceDiffAt f xBar g₂ A₂) : g₁ = g₂ :=
  h₁.hasGradientAt.unique h₂.hasGradientAt

/-- Uniqueness of the extended Hessian operator in `IsExtendedTwiceDiffAt` when open sets have
positive measure. -/
theorem IsExtendedTwiceDiffAt.unique_hessian [CompleteSpace H] [MeasureSpace H]
    [MeasureTheory.Measure.IsOpenPosMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {f : H → EReal} {xBar g₁ g₂ : H} {A₁ A₂ : H →L[ℝ] H}
    (h₁ : IsExtendedTwiceDiffAt f xBar g₁ A₁)
    (h₂ : IsExtendedTwiceDiffAt f xBar g₂ A₂) : A₁ = A₂ := by
  have hg : g₁ = g₂ := h₁.unique_grad h₂
  subst hg
  rcases isExtendedTwiceDiffAt_iff.mp h₁ with ⟨U₁, D₁, _, hU₁, hD₁, hvol₁, _, _, _, _, hlim₁⟩
  rcases isExtendedTwiceDiffAt_iff.mp h₂ with ⟨U₂, D₂, _, hU₂, hD₂, hvol₂, _, _, _, _, hlim₂⟩
  set U : Set H := U₁ ∩ U₂
  set D : Set H := D₁ ∩ D₂
  have hU : U ∈ 𝓝 xBar := Filter.inter_mem hU₁ hU₂
  have hvol : volume (U \ D) = 0 := by
    have hsub : U \ D ⊆ (U₁ \ D₁) ∪ (U₂ \ D₂) := by
      rintro x ⟨⟨hx₁, hx₂⟩, hnot⟩
      by_cases hxD₁ : x ∈ D₁
      · exact Or.inr ⟨hx₂, fun hxD₂ ↦ hnot ⟨hxD₁, hxD₂⟩⟩
      · exact Or.inl ⟨hx₁, hxD₁⟩
    exact measure_mono_null hsub (measure_union_null hvol₁ hvol₂)
  have hlim_sub : Tendsto (fun x ↦ ‖x - xBar‖⁻¹ * ‖(A₁ - A₂) (x - xBar)‖)
      (𝓝[D \ {xBar}] xBar) (𝓝 0) := by
    have h1' : Tendsto
        (fun x ↦ ‖x - xBar‖⁻¹ * ‖gradient (fun y ↦ (f y).toReal) x - g₁ - A₁ (x - xBar)‖)
        (𝓝[D \ {xBar}] xBar) (𝓝 0) :=
      hlim₁.mono_left (nhdsWithin_mono xBar (Set.sdiff_subset_sdiff_left Set.inter_subset_left))
    have h2' : Tendsto
        (fun x ↦ ‖x - xBar‖⁻¹ * ‖gradient (fun y ↦ (f y).toReal) x - g₁ - A₂ (x - xBar)‖)
        (𝓝[D \ {xBar}] xBar) (𝓝 0) :=
      hlim₂.mono_left (nhdsWithin_mono xBar (Set.sdiff_subset_sdiff_left Set.inter_subset_right))
    have hsum := h1'.add h2'
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) hsum
    rw [← mul_add]; gcongr
    have heq : (A₁ - A₂) (x - xBar) =
        (gradient (fun y ↦ (f y).toReal) x - g₁ - A₂ (x - xBar)) -
          (gradient (fun y ↦ (f y).toReal) x - g₁ - A₁ (x - xBar)) := by
      simp only [sub_apply]; abel
    rw [heq, add_comm]; exact norm_sub_le _ _
  ext v
  by_cases hv : v = 0
  · simp [hv]
  suffices hnorm : ‖(A₁ - A₂) v‖ = 0 from
    sub_eq_zero.mp (by simpa using norm_eq_zero.mp hnorm)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set ε' : ℝ := ε / (2 * ‖v‖)
  have hlim_ev := (Metric.tendsto_nhds.mp hlim_sub) (ε' / 2) (by positivity)
  rw [eventually_nhdsWithin_iff] at hlim_ev
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hlim_ev) with ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := δ / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  have htv : t * ‖v‖ = δ / 2 := by dsimp [t]; field_simp [hv_pos.ne']
  set η : ℝ := min (1 / 2) (ε / (4 * (‖A₁ - A₂‖ + 1) * ‖v‖))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_bound : η * ‖A₁ - A₂‖ * ‖v‖ ≤ ε / 4 := by
    have hη_le : η ≤ ε / (4 * (‖A₁ - A₂‖ + 1) * ‖v‖) := min_le_right _ _
    have h1 := (le_div_iff₀ (show 0 < 4 * (‖A₁ - A₂‖ + 1) * ‖v‖ by positivity)).mp hη_le
    nlinarith [norm_nonneg (A₁ - A₂)]
  set B : Set H := Metric.ball (xBar + t • v) (η * (t * ‖v‖))
  have hB_pos : 0 < volume B := Measure.measure_pos_of_nonempty_interior _
    ⟨xBar + t • v, by
      rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by positivity)⟩
  have hB_sub_ball : B ⊆ Metric.ball xBar δ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have htri : ‖x - xBar‖ ≤ ‖x - (xBar + t • v)‖ + ‖t • v‖ := by
      rw [show x - xBar = (x - (xBar + t • v)) + t • v by abel]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, htv] at htri; rw [htv] at hx; nlinarith
  have hBD : (B ∩ D).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hB_pos.ne' (measure_mono_null (show B ⊆ U \ D from fun x hx ↦
      ⟨(hδ (hB_sub_ball hx)).1, fun hxD ↦ by
        have : x ∈ B ∩ D := ⟨hx, hxD⟩; rw [h] at this; exact this⟩) hvol)
  rcases hBD with ⟨x, hxB, hxD⟩
  have hx_dist : ‖x - (xBar + t • v)‖ < η * (t * ‖v‖) := by
    simpa [B, Metric.mem_ball, dist_eq_norm] using hxB
  have hx_ne : x ≠ xBar := fun hxeq ↦ by
    rw [hxeq, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at hx_dist
    nlinarith [mul_pos ht_pos hv_pos]
  have hx_lim := (hδ (hB_sub_ball hxB)).2 ⟨hxD, hx_ne⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx_lim
  have hAx : ‖(A₁ - A₂) (x - xBar)‖ ≤ (ε' / 2) * ‖x - xBar‖ := by
    have h1 := (inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))).mp hx_lim; linarith
  have hnorm_x_le : ‖x - xBar‖ ≤ (1 + η) * (t * ‖v‖) := by
    have htri : ‖x - xBar‖ ≤ ‖x - (xBar + t • v)‖ + ‖t • v‖ := by
      rw [show x - xBar = (x - (xBar + t • v)) + t • v by abel]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri; nlinarith
  have hsplit : t • (A₁ - A₂) v = (A₁ - A₂) (x - xBar) - (A₁ - A₂) (x - (xBar + t • v)) := by
    rw [← map_sub, ← map_smul]; congr 1; abel
  have htAv : t * ‖(A₁ - A₂) v‖ ≤ ((ε' / 2) * (1 + η) * ‖v‖ + η * ‖A₁ - A₂‖ * ‖v‖) * t :=
    calc t * ‖(A₁ - A₂) v‖ = ‖t • (A₁ - A₂) v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ ‖(A₁ - A₂) (x - xBar)‖ + ‖(A₁ - A₂) (x - (xBar + t • v))‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ (ε' / 2) * ‖x - xBar‖ + ‖A₁ - A₂‖ * ‖x - (xBar + t • v)‖ := by
          gcongr; exact (A₁ - A₂).le_opNorm _
      _ ≤ (ε' / 2) * ((1 + η) * (t * ‖v‖)) + ‖A₁ - A₂‖ * (η * (t * ‖v‖)) := by gcongr
      _ = ((ε' / 2) * (1 + η) * ‖v‖ + η * ‖A₁ - A₂‖ * ‖v‖) * t := by ring
  have hAv : ‖(A₁ - A₂) v‖ ≤ ε' / 2 * (1 + η) * ‖v‖ + η * ‖A₁ - A₂‖ * ‖v‖ :=
    le_of_mul_le_mul_right (by linarith) ht_pos
  have hε'v : ε' * ‖v‖ = ε / 2 := by dsimp [ε']; field_simp [hv_pos.ne']
  nlinarith [hε'v, hη_half, hε]

/-- Extended twice differentiability depends only on the germ of `f` at `xBar`. -/
theorem IsExtendedTwiceDiffAt.congr_nhds [CompleteSpace H] [MeasureSpace H]
    {f₁ f₂ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf₁ : IsExtendedTwiceDiffAt f₁ xBar g A) (heq : f₁ =ᶠ[𝓝 xBar] f₂) :
    IsExtendedTwiceDiffAt f₂ xBar g A := by
  rcases isExtendedTwiceDiffAt_iff.mp hf₁ with
    ⟨U, D, K, hU, _, hvol, hfin, hLip, hgrad, hdiff, hlim⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hU heq) with ⟨V, hV_sub, hV_open, hxV⟩
  have hV_nhds : V ∈ 𝓝 xBar := hV_open.mem_nhds hxV
  have hVU : V ⊆ U := fun x hx ↦ (hV_sub hx).1
  have hVeq : ∀ x ∈ V, f₁ x = f₂ x := fun x hx ↦ (hV_sub hx).2
  have htoReal_ev : ∀ x ∈ V,
      (fun y ↦ (f₂ y).toReal) =ᶠ[𝓝 x] (fun y ↦ (f₁ y).toReal) :=
    fun x hx ↦ Filter.mem_of_superset (hV_open.mem_nhds hx) fun y hy ↦
      show (f₂ y).toReal = (f₁ y).toReal by rw [hVeq y hy]
  have hvolV : volume (V \ (D ∩ V)) = 0 :=
    measure_mono_null (show V \ (D ∩ V) ⊆ U \ D from fun x ⟨hxV, hnot⟩ ↦
      ⟨hVU hxV, fun hxD ↦ hnot ⟨hxD, hxV⟩⟩) hvol
  refine isExtendedTwiceDiffAt_iff.mpr ⟨V, D ∩ V, K, hV_nhds, Set.inter_subset_right, hvolV,
    fun x hxV ↦ by rw [← hVeq x hxV]; exact hfin x (hVU hxV),
    lipschitzOnWith_congr (hLip.mono hVU) (fun x hxV ↦ by rw [hVeq x hxV]),
    hgrad.congr_of_eventuallyEq (htoReal_ev xBar hxV),
    fun x ⟨hxD, hxV⟩ ↦ (hdiff x hxD).congr_of_eventuallyEq (htoReal_ev x hxV), ?_⟩
  refine (hlim.mono_left (nhdsWithin_mono xBar
    (Set.sdiff_subset_sdiff_left Set.inter_subset_left))).congr' ?_
  refine eventually_nhdsWithin_of_forall fun x ⟨⟨_, hxV⟩, _⟩ ↦ ?_
  dsimp only
  rw [eventuallyEq_gradient_eq (htoReal_ev x hxV)]

/-- Scalar multiplication by any `c : ℝ` preserves extended twice differentiability. -/
theorem IsExtendedTwiceDiffAt.const_mul [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) (c : ℝ) :
    IsExtendedTwiceDiffAt (fun x ↦ (c : EReal) * f x) xBar (c • g) (c • A) := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with
    ⟨U, D, K, hU, _, hvol, hfin, hLip, hgrad, hdiff, hlim⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hxV⟩
  have htoReal : ∀ x ∈ V, ((c : EReal) * f x).toReal = c * (f x).toReal := fun x hxV ↦ by
    have hcoe := EReal.coe_toReal (hfin x (hVU hxV)).2 (hfin x (hVU hxV)).1
    calc ((c : EReal) * f x).toReal = ((c : EReal) * ((f x).toReal : EReal)).toReal := by rw [hcoe]
      _ = ((c * (f x).toReal : ℝ) : EReal).toReal := by rw [← EReal.coe_mul]
      _ = c * (f x).toReal := EReal.toReal_coe _
  have htoReal_ev : ∀ x ∈ V,
      (fun y ↦ ((c : EReal) * f y).toReal) =ᶠ[𝓝 x] (fun y ↦ c * (f y).toReal) :=
    fun x hxV ↦ Filter.mem_of_superset (hV_open.mem_nhds hxV) htoReal
  have hLip_c : LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * (f x).toReal) V :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      have h1 := lipschitzOnWith_iff_dist_le_mul.mp (hLip.mono hVU) x hx y hy
      simp only [Real.dist_eq, NNReal.coe_mul, coe_nnNorm, ← mul_sub, abs_mul] at h1 ⊢
      calc |c| * |(f x).toReal - (f y).toReal| ≤ |c| * (K * dist x y) := by gcongr
        _ = ‖c‖ * K * dist x y := by rw [Real.norm_eq_abs]; ring
  have hvolV : volume (V \ (D ∩ V)) = 0 :=
    measure_mono_null (show V \ (D ∩ V) ⊆ U \ D from fun x ⟨hxV, hnot⟩ ↦
      ⟨hVU hxV, fun hxD ↦ hnot ⟨hxD, hxV⟩⟩) hvol
  refine isExtendedTwiceDiffAt_iff.mpr ⟨V, D ∩ V, ‖c‖₊ * K, hV_open.mem_nhds hxV,
    Set.inter_subset_right, hvolV,
    fun x hxV ↦ by
      have hcoe := EReal.coe_toReal (hfin x (hVU hxV)).2 (hfin x (hVU hxV)).1
      rw [← hcoe, ← EReal.coe_mul]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    lipschitzOnWith_congr hLip_c (fun x hxV ↦ (htoReal x hxV).symm),
    (hasGradientAt_const_mul c hgrad).congr_of_eventuallyEq (htoReal_ev xBar hxV),
    fun x ⟨hxD, hxV⟩ ↦ ((hdiff x hxD).const_mul c).congr_of_eventuallyEq (htoReal_ev x hxV), ?_⟩
  have hlim' := (hlim.mono_left (nhdsWithin_mono xBar
    (Set.sdiff_subset_sdiff_left (Set.inter_subset_left (t := V))))).const_mul ‖c‖
  rw [mul_zero] at hlim'
  refine hlim'.congr' (eventually_nhdsWithin_of_forall fun x ⟨⟨hxD, hxV⟩, _⟩ ↦ ?_)
  dsimp only
  rw [eventuallyEq_gradient_eq (htoReal_ev x hxV),
    (hasGradientAt_const_mul c (hdiff x hxD).hasGradientAt).gradient, smul_apply]
  have hfac : c • gradient (fun y ↦ (f y).toReal) x - c • g - c • A (x - xBar) =
      c • (gradient (fun y ↦ (f y).toReal) x - g - A (x - xBar)) := by rw [smul_sub, smul_sub]
  rw [hfac, norm_smul]; ring

/-- Negation preserves extended twice differentiability, negating both gradient and Hessian. -/
theorem IsExtendedTwiceDiffAt.neg [CompleteSpace H] [MeasureSpace H]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    IsExtendedTwiceDiffAt (fun x ↦ -(f x)) xBar (-g) (-A) := by
  have h := hf.const_mul (-1)
  rw [neg_one_smul, neg_one_smul] at h
  refine h.congr_nhds ?_
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, _, hU, _, _, hfin, _⟩
  refine Filter.mem_of_superset hU fun x hx ↦ ?_
  change ((-1 : ℝ) : EReal) * f x = -f x
  rw [← EReal.coe_toReal (hfin x hx).2 (hfin x hx).1, ← EReal.coe_mul, neg_one_mul, EReal.coe_neg]

/-- The sum of two extended twice differentiable functions is extended twice differentiable. -/
theorem IsExtendedTwiceDiffAt.add [CompleteSpace H] [MeasureSpace H]
    {f₁ f₂ : H → EReal} {xBar g₁ g₂ : H} {A₁ A₂ : H →L[ℝ] H}
    (hf₁ : IsExtendedTwiceDiffAt f₁ xBar g₁ A₁)
    (hf₂ : IsExtendedTwiceDiffAt f₂ xBar g₂ A₂) :
    IsExtendedTwiceDiffAt (fun x ↦ f₁ x + f₂ x) xBar (g₁ + g₂) (A₁ + A₂) := by
  rcases isExtendedTwiceDiffAt_iff.mp hf₁ with
    ⟨U₁, D₁, K₁, hU₁, _, hvol₁, hfin₁, hLip₁, hgrad₁, hdiff₁, hlim₁⟩
  rcases isExtendedTwiceDiffAt_iff.mp hf₂ with
    ⟨U₂, D₂, K₂, hU₂, _, hvol₂, hfin₂, hLip₂, hgrad₂, hdiff₂, hlim₂⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂) with ⟨V, hV_sub, hV_open, hxV⟩
  have hVU₁ : V ⊆ U₁ := fun x hx ↦ (hV_sub hx).1
  have hVU₂ : V ⊆ U₂ := fun x hx ↦ (hV_sub hx).2
  have htoReal : ∀ x ∈ V, (f₁ x + f₂ x).toReal = (f₁ x).toReal + (f₂ x).toReal := fun x hxV ↦ by
    have h1 := EReal.coe_toReal (hfin₁ x (hVU₁ hxV)).2 (hfin₁ x (hVU₁ hxV)).1
    have h2 := EReal.coe_toReal (hfin₂ x (hVU₂ hxV)).2 (hfin₂ x (hVU₂ hxV)).1
    conv_lhs => rw [← h1, ← h2, ← EReal.coe_add]
    exact EReal.toReal_coe _
  have htoReal_ev : ∀ x ∈ V,
      (fun y ↦ (f₁ y + f₂ y).toReal) =ᶠ[𝓝 x] (fun y ↦ (f₁ y).toReal + (f₂ y).toReal) :=
    fun x hxV ↦ Filter.mem_of_superset (hV_open.mem_nhds hxV) htoReal
  set D : Set H := (D₁ ∩ D₂) ∩ V
  have hLip_add : LipschitzOnWith (K₁ + K₂) (fun x ↦ (f₁ x).toReal + (f₂ x).toReal) V :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      have h1 := lipschitzOnWith_iff_dist_le_mul.mp (hLip₁.mono hVU₁) x hx y hy
      have h2 := lipschitzOnWith_iff_dist_le_mul.mp (hLip₂.mono hVU₂) x hx y hy
      simp only [Real.dist_eq, NNReal.coe_add] at h1 h2 ⊢
      have habs : |((f₁ x).toReal + (f₂ x).toReal) - ((f₁ y).toReal + (f₂ y).toReal)| ≤
          |(f₁ x).toReal - (f₁ y).toReal| + |(f₂ x).toReal - (f₂ y).toReal| := by
        rw [show ((f₁ x).toReal + (f₂ x).toReal) - ((f₁ y).toReal + (f₂ y).toReal) =
          ((f₁ x).toReal - (f₁ y).toReal) + ((f₂ x).toReal - (f₂ y).toReal) by ring]
        exact abs_add_le _ _
      linarith
  refine isExtendedTwiceDiffAt_iff.mpr ⟨V, D, K₁ + K₂, hV_open.mem_nhds hxV,
    Set.inter_subset_right, ?_, ?_,
    lipschitzOnWith_congr hLip_add (fun x hxV ↦ (htoReal x hxV).symm),
    (hasGradientAt_add hgrad₁ hgrad₂).congr_of_eventuallyEq (htoReal_ev xBar hxV),
    fun x ⟨⟨hxD₁, hxD₂⟩, hxV⟩ ↦
      ((hdiff₁ x hxD₁).add (hdiff₂ x hxD₂)).congr_of_eventuallyEq (htoReal_ev x hxV), ?_⟩
  · refine measure_mono_null ?_ (measure_union_null hvol₁ hvol₂)
    rintro x ⟨hxV, hxnot⟩
    by_cases hxD₁ : x ∈ D₁
    · exact Or.inr ⟨hVU₂ hxV, fun hxD₂ ↦ hxnot ⟨⟨hxD₁, hxD₂⟩, hxV⟩⟩
    · exact Or.inl ⟨hVU₁ hxV, hxD₁⟩
  · intro x hxV
    rw [← EReal.coe_toReal (hfin₁ x (hVU₁ hxV)).2 (hfin₁ x (hVU₁ hxV)).1,
      ← EReal.coe_toReal (hfin₂ x (hVU₂ hxV)).2 (hfin₂ x (hVU₂ hxV)).1, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hD₁_sub : D \ {xBar} ⊆ D₁ \ {xBar} :=
      Set.sdiff_subset_sdiff_left (Set.inter_subset_left.trans Set.inter_subset_left)
    have hD₂_sub : D \ {xBar} ⊆ D₂ \ {xBar} :=
      Set.sdiff_subset_sdiff_left (Set.inter_subset_left.trans Set.inter_subset_right)
    have hsum := (hlim₁.mono_left (nhdsWithin_mono xBar hD₁_sub)).add
      (hlim₂.mono_left (nhdsWithin_mono xBar hD₂_sub))
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum
    refine eventually_nhdsWithin_of_forall fun x ⟨⟨⟨hxD₁, hxD₂⟩, hxV⟩, _⟩ ↦ ?_
    rw [eventuallyEq_gradient_eq (htoReal_ev x hxV),
      (hasGradientAt_add (hdiff₁ x hxD₁).hasGradientAt (hdiff₂ x hxD₂).hasGradientAt).gradient,
      add_apply, ← mul_add]
    gcongr
    have hsplit : (gradient (fun y ↦ (f₁ y).toReal) x + gradient (fun y ↦ (f₂ y).toReal) x) -
        (g₁ + g₂) - (A₁ (x - xBar) + A₂ (x - xBar)) =
        (gradient (fun y ↦ (f₁ y).toReal) x - g₁ - A₁ (x - xBar)) +
          (gradient (fun y ↦ (f₂ y).toReal) x - g₂ - A₂ (x - xBar)) := by abel
    rw [hsplit]; exact norm_add_le _ _

/-- Classical twice differentiability at `xBar` (differentiability of `φ` near `xBar` together
with Fréchet differentiability of `gradient φ` at `xBar`) implies extended twice
differentiability. -/
theorem IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient [CompleteSpace H] [MeasureSpace H]
    {φ : H → ℝ} {xBar : H} {A : H →L[ℝ] H}
    (hdiff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x)
    (hgrad_diff : HasFDerivAt (gradient φ) A xBar) :
    IsExtendedTwiceDiffAt (fun x ↦ (φ x : EReal)) xBar (gradient φ xBar) A := by
  have hbd : ∀ᶠ x in 𝓝 xBar, ‖gradient φ x‖ < ‖gradient φ xBar‖ + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hgrad_diff.continuousAt.tendsto) 1 zero_lt_one]
      with x hx
    rw [dist_eq_norm] at hx
    linarith [norm_sub_norm_le (gradient φ x) (gradient φ xBar)]
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hdiff hbd) with ⟨r, hr_pos, hr⟩
  set U : Set H := Metric.ball xBar r
  set M : ℝ≥0 := (‖gradient φ xBar‖ + 1).toNNReal
  have hLip : LipschitzOnWith M φ U := by
    refine (convex_ball xBar r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hr hx).1) (fun x hx ↦ ?_)
    have hfd : fderiv ℝ φ x = (InnerProductSpace.toDual ℝ H) (gradient φ x) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hr hx).1.hasGradientAt).fderiv
    rw [hfd, LinearIsometryEquiv.nnNorm_map, ← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (by positivity)]
    exact (hr hx).2.le
  have htoReal : (fun x ↦ ((φ x : EReal)).toReal) = φ := by ext x; exact EReal.toReal_coe _
  refine isExtendedTwiceDiffAt_iff.mpr ⟨U, U, M, Metric.ball_mem_nhds xBar hr_pos, Set.Subset.rfl,
    by simp, fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    by simpa [htoReal] using hLip,
    by rw [htoReal]; exact (hr (Metric.mem_ball_self hr_pos)).1.hasGradientAt,
    fun x hx ↦ by rw [htoReal]; exact (hr hx).1, ?_⟩
  rw [htoReal]
  exact (hasFDerivAt_iff_tendsto.mp hgrad_diff).mono_left nhdsWithin_le_nhds

/-- Every `C²` function at `xBar` is extended twice differentiable at `xBar`. -/
theorem IsExtendedTwiceDiffAt.of_contDiffAt_two [CompleteSpace H] [MeasureSpace H]
    {φ : H → ℝ} {xBar : H} (hφ : ContDiffAt ℝ 2 φ xBar) :
    IsExtendedTwiceDiffAt (fun x ↦ (φ x : EReal)) xBar (gradient φ xBar)
      (fderiv ℝ (gradient φ) xBar) := by
  have hdiff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x := by
    rcases hφ.contDiffOn (by decide : (1 : WithTop ℕ∞) ≤ 2) (fun h ↦ absurd h (by decide)) with
      ⟨U, hU, hC1⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hxV⟩
    exact Filter.mem_of_superset (hV_open.mem_nhds hxV) fun x hx ↦
      ((hC1.mono hVU).differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hx)
  let R : StrongDual ℝ H →L[ℝ] H := LinearMap.mkContinuous
    { toFun := fun ξ ↦ (InnerProductSpace.toDual ℝ H).symm ξ
      map_add' := fun ξ₁ ξ₂ ↦ map_add _ _ _
      map_smul' := fun c ξ ↦ by simp }
    1 fun ξ ↦ by simp
  have hgrad_cd : ContDiffAt ℝ 1 (gradient φ) xBar :=
    R.contDiff.contDiffAt.comp xBar
      (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  exact IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient hdiff
    (hgrad_cd.differentiableAt one_ne_zero).hasFDerivAt

end DefAndBasic

section RockafellarWetsThm132

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]

/-- Fubini/Tonelli helper: for any null set `N ⊆ H`, direction `v : H`, center `x₁ : H`, and
radius `r > 0`, there exists `z ∈ Metric.ball x₁ r` whose line `t ↦ z + t • v` meets `N` in a
Lebesgue-null set of `t ∈ ℝ`. -/
private theorem exists_good_segment_near {N : Set H} (hN : volume N = 0)
    (x₁ v : H) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball x₁ r, ∀ᵐ (t : ℝ) ∂volume, z + t • v ∉ N := by
  set M : Set H := toMeasurable volume N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume N
  have hM_vol : volume M = 0 := by rw [measure_toMeasurable]; exact hN
  set S : Set (H × ℝ) := {p | p.1 + p.2 • v ∈ M}
  have hS_meas : MeasurableSet S :=
    hM_meas.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hprod : ((volume : Measure H).prod (volume : Measure ℝ)) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ t : ℝ, volume ((fun z : H ↦ (z, t)) ⁻¹' S) = 0 := fun t ↦ by
      have heq : (fun z : H ↦ (z, t)) ⁻¹' S = (fun z : H ↦ t • v + z) ⁻¹' M := by
        ext z; simp [S, add_comm]
      rw [heq, measure_preimage_add]; exact hM_vol
    simp [hslice]
  have hprod' : ((volume : Measure H).prod (volume : Measure ℝ))
      {p : H × ℝ | ¬ p ∉ S} = 0 := by
    simpa [not_not] using hprod
  have hae : ∀ᵐ (z : H) ∂volume, ∀ᵐ (t : ℝ) ∂volume, z + t • v ∉ M :=
    Measure.ae_ae_of_ae_prod (ae_iff.mpr hprod')
  have hB_pos : 0 < volume (Metric.ball x₁ r) := Measure.measure_pos_of_nonempty_interior _
    ⟨x₁, by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr⟩
  have hne : (Metric.ball x₁ r ∩ {z : H | ∀ᵐ (t : ℝ) ∂volume, z + t • v ∉ M}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : Metric.ball x₁ r ⊆ {z : H | ¬ ∀ᵐ (t : ℝ) ∂volume, z + t • v ∉ M} :=
      fun z hz hgood ↦ by
        have : z ∈ Metric.ball x₁ r ∩ {z : H | ∀ᵐ (t : ℝ) ∂volume, z + t • v ∉ M} := ⟨hz, hgood⟩
        rw [h] at this; exact this
    exact hB_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  rcases hne with ⟨z, hzB, hzgood⟩
  exact ⟨z, hzB, hzgood.mono fun t ht hmem ↦ ht (subset_toMeasurable volume N hmem)⟩

/-- Master two-point integral expansion for an extended twice differentiable function. -/
private theorem two_point_expansion {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ Metric.ball xBar δ, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
      (∀ x₁ ∈ Metric.ball xBar δ, ∀ x₂ ∈ Metric.ball xBar δ,
        |(f x₂).toReal - (f x₁).toReal - ⟪g, x₂ - x₁⟫_ℝ -
          ⟪A (x₁ - xBar), x₂ - x₁⟫_ℝ - (1 / 2) * ⟪A (x₂ - x₁), x₂ - x₁⟫_ℝ| ≤
        ε * max ‖x₁ - xBar‖ ‖x₂ - xBar‖ * ‖x₂ - x₁‖) := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with
    ⟨U, D, K, hU, _, hvol, hfin, hLip, hgrad, hdiff, hlim⟩
  set φ : H → ℝ := fun x ↦ (f x).toReal
  intro ε hε
  have hlim_ev := (Metric.tendsto_nhds.mp hlim) ε hε
  rw [eventually_nhdsWithin_iff] at hlim_ev
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hlim_ev) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun x hx ↦ hfin x (hδ hx).1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  set v : H := x₂ - x₁
  have hx₁_norm : ‖x₁ - xBar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁
  have hx₂_norm : ‖x₂ - xBar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx₂
  set r₀ : ℝ := min (δ - ‖x₁ - xBar‖) (δ - ‖x₂ - xBar‖)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hgrad_bound : ∀ x ∈ D ∩ Metric.ball xBar δ,
      ‖gradient φ x - (g + A (x - xBar))‖ ≤ ε * ‖x - xBar‖ := fun x ⟨hxD, hxB⟩ ↦ by
    by_cases hxeq : x = xBar
    · subst hxeq; simp [hgrad.gradient]
    · have hx_lim := (hδ hxB).2 ⟨hxD, hxeq⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hx_lim
      have h1 := (inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxeq))).mp hx_lim
      rw [mul_comm] at h1
      simpa [sub_sub] using h1.le
  have hgood_bound : ∀ r > (0 : ℝ), r ≤ r₀ →
      ∃ z ∈ Metric.ball x₁ r,
        |φ (z + v) - φ z - ⟪g, v⟫_ℝ - ⟪A (z - xBar), v⟫_ℝ - (1 / 2) * ⟪A v, v⟫_ℝ| ≤
          ε * max ‖z - xBar‖ ‖z + v - xBar‖ * ‖v‖ := by
    intro r hr_pos hr_le
    rcases exists_good_segment_near hvol x₁ v hr_pos with ⟨z, hzB, hz_ae⟩
    refine ⟨z, hzB, ?_⟩
    have hz_dist : ‖z - x₁‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
    have hz_in : z ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖z - xBar‖ ≤ ‖z - x₁‖ + ‖x₁ - xBar‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - x₁) (x₁ - xBar)
      linarith [min_le_left (δ - ‖x₁ - xBar‖) (δ - ‖x₂ - xBar‖)]
    have hzv_in : z + v ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖z + v - xBar‖ ≤ ‖z - x₁‖ + ‖x₂ - xBar‖ := by
        rw [show z + v - xBar = (z - x₁) + (x₂ - xBar) by dsimp [v]; abel]; exact norm_add_le _ _
      linarith [min_le_right (δ - ‖x₁ - xBar‖) (δ - ‖x₂ - xBar‖)]
    set γ : ℝ → H := fun t ↦ z + t • v
    set ψ : ℝ → ℝ := φ ∘ γ
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball xBar δ := fun t ht ↦ by
      rw [show γ t = (1 - t) • z + t • (z + v) by
        dsimp [γ]; rw [smul_add, sub_smul, one_smul]; abel]
      exact (convex_ball xBar δ) hz_in hzv_in (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_U : Set.MapsTo γ (Set.uIcc 0 1) U := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact (hδ (hγ_ball t ht)).1
    have hγ_lip : LipschitzWith ‖v‖₊ γ := lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ by
      dsimp [γ]; rw [dist_eq_norm, Real.dist_eq]
      rw [show (z + t₁ • v) - (z + t₂ • v) = (t₁ - t₂) • v by rw [sub_smul]; abel,
        norm_smul, Real.norm_eq_abs, mul_comm]
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
      (hLip.comp hγ_lip.lipschitzOnWith hγ_U).absolutelyContinuousOnInterval
    have hftc : ∫ t in (0 : ℝ)..1, deriv ψ t = φ (z + v) - φ z := by
      simpa [ψ, γ] using hψ_ac.integral_deriv_eq_sub
    set G : ℝ → ℝ := fun t ↦ ⟪g + A (γ t - xBar), v⟫_ℝ
    have hG_eq : ∀ t : ℝ, G t = ⟪g, v⟫_ℝ + ⟪A (z - xBar), v⟫_ℝ + t * ⟪A v, v⟫_ℝ := fun t ↦ by
      dsimp [G, γ]
      rw [show z + t • v - xBar = (z - xBar) + t • v by abel,
        map_add, map_smul, inner_add_left, inner_add_left, inner_smul_left]
      simp [add_assoc]
    have hG_int : IntervalIntegrable G volume 0 1 := by
      rw [show G = fun t ↦ ⟪g, v⟫_ℝ + ⟪A (z - xBar), v⟫_ℝ + t * ⟪A v, v⟫_ℝ from funext hG_eq]
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hG_eval : ∫ t in (0 : ℝ)..1, G t =
        ⟪g, v⟫_ℝ + ⟪A (z - xBar), v⟫_ℝ + (1 / 2) * ⟪A v, v⟫_ℝ := by
      have hG_lin : IntervalIntegrable (fun t : ℝ ↦ t * ⟪A v, v⟫_ℝ) volume 0 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_congr fun t _ ↦ hG_eq t,
        intervalIntegral.integral_add intervalIntegrable_const hG_lin,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [show φ (z + v) - φ z - ⟪g, v⟫_ℝ - ⟪A (z - xBar), v⟫_ℝ - (1 / 2) * ⟪A v, v⟫_ℝ =
        ∫ t in (0 : ℝ)..1, (deriv ψ t - G t) by
      rw [intervalIntegral.integral_sub hψ_ac.intervalIntegrable_deriv hG_int, hftc, hG_eval]; ring]
    have hbound_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ‖deriv ψ t - G t‖ ≤ ε * max ‖z - xBar‖ ‖z + v - xBar‖ * ‖v‖ := by
      filter_upwards [hz_ae] with t ht ht_mem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht_mem
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_mem.1.le, ht_mem.2⟩
      have hγB : γ t ∈ Metric.ball xBar δ := hγ_ball t ht_icc
      have hγD : γ t ∈ D := by by_contra hnot; exact ht ⟨(hδ hγB).1, hnot⟩
      have hγ_deriv : HasDerivAt γ v t := by
        simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
      have hψ_deriv : HasDerivAt ψ ⟪gradient φ (γ t), v⟫_ℝ t := by
        have hfd := hasGradientAt_iff_hasFDerivAt.mp (hdiff (γ t) hγD).hasGradientAt
        simpa [ψ, InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt t hγ_deriv
      rw [hψ_deriv.deriv]
      dsimp [G]
      rw [← inner_sub_left]
      have hγ_norm : ‖γ t - xBar‖ ≤ max ‖z - xBar‖ ‖z + v - xBar‖ := by
        rw [show γ t - xBar = (1 - t) • (z - xBar) + t • (z + v - xBar) by
          dsimp [γ, v]; module]
        have htri := norm_add_le ((1 - t) • (z - xBar)) (t • (z + v - xBar))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_icc.2),
          Real.norm_of_nonneg ht_icc.1] at htri
        nlinarith [ht_icc.1, sub_nonneg.mpr ht_icc.2,
          le_max_left ‖z - xBar‖ ‖z + v - xBar‖, le_max_right ‖z - xBar‖ ‖z + v - xBar‖]
      calc |⟪gradient φ (γ t) - (g + A (γ t - xBar)), v⟫_ℝ|
          ≤ ‖gradient φ (γ t) - (g + A (γ t - xBar))‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * ‖γ t - xBar‖) * ‖v‖ := by gcongr; exact hgrad_bound (γ t) ⟨hγD, hγB⟩
        _ ≤ (ε * max ‖z - xBar‖ ‖z + v - xBar‖) * ‖v‖ := by gcongr
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound_ae
  choose z hz_ball hz_ineq using fun n : ℕ ↦
    hgood_bound (min r₀ ((n + 1 : ℝ)⁻¹)) (lt_min hr₀_pos (by positivity)) (min_le_left _ _)
  have hz_tendsto : Tendsto z atTop (𝓝 x₁) := Metric.tendsto_atTop.mpr fun η hη ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.mp (hz_ball n)).trans_le (min_le_right _ _) |>.trans ?_⟩
    have hlt' : η⁻¹ < (n : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hn]
    exact (inv_lt_comm₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hη).mpr hlt'
  have hφ_cont_x₁ : ContinuousAt φ x₁ := hLip.continuousOn.continuousAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₁) fun x hx ↦ (hδ hx).1)
  have hφ_cont_x₂ : ContinuousAt φ x₂ := hLip.continuousOn.continuousAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₂) fun x hx ↦ (hδ hx).1)
  have hzv_tendsto : Tendsto (fun n ↦ z n + v) atTop (𝓝 x₂) := by
    have hv_eq : x₁ + v = x₂ := add_sub_cancel x₁ x₂
    simpa [hv_eq] using hz_tendsto.add (tendsto_const_nhds (x := v))
  have hlhs_tendsto : Tendsto
      (fun n ↦ |φ (z n + v) - φ (z n) - ⟪g, v⟫_ℝ - ⟪A (z n - xBar), v⟫_ℝ -
        (1 / 2) * ⟪A v, v⟫_ℝ|) atTop
      (𝓝 |φ x₂ - φ x₁ - ⟪g, v⟫_ℝ - ⟪A (x₁ - xBar), v⟫_ℝ - (1 / 2) * ⟪A v, v⟫_ℝ|) := by
    have h3 : Tendsto (fun n ↦ ⟪A (z n - xBar), v⟫_ℝ) atTop (𝓝 ⟪A (x₁ - xBar), v⟫_ℝ) :=
      ((A.continuous.comp (continuous_id.sub continuous_const)).inner continuous_const
        ).continuousAt.tendsto.comp hz_tendsto
    exact (((((hφ_cont_x₂.tendsto.comp hzv_tendsto).sub
      (hφ_cont_x₁.tendsto.comp hz_tendsto)).sub tendsto_const_nhds).sub h3).sub
      tendsto_const_nhds).abs
  have hrhs_tendsto : Tendsto (fun n ↦ ε * max ‖z n - xBar‖ ‖z n + v - xBar‖ * ‖v‖) atTop
      (𝓝 (ε * max ‖x₁ - xBar‖ ‖x₂ - xBar‖ * ‖v‖)) :=
    (tendsto_const_nhds.mul ((hz_tendsto.sub tendsto_const_nhds).norm.max
      (hzv_tendsto.sub tendsto_const_nhds).norm)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hz_ineq)

/-- **Rockafellar–Wets Theorem 13.2 (Strict Differentiability)**: every extended twice
differentiable function is strictly differentiable at `xBar`. -/
theorem IsExtendedTwiceDiffAt.hasStrictFDerivAt
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    HasStrictFDerivAt (fun x ↦ (f x).toReal) (innerSL ℝ g) xBar := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, _, hexp⟩ := two_point_expansion hf 1 zero_lt_one
  set δ : ℝ := min δ₁ (c / (2 * ‖A‖ + 1))
  have hδ_pos : 0 < δ := lt_min hδ₁ (div_pos hc (by positivity))
  have hmem : Metric.ball xBar δ ×ˢ Metric.ball xBar δ ∈ 𝓝 (xBar, xBar) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds xBar hδ_pos) (Metric.ball_mem_nhds xBar hδ_pos)
  refine Filter.mem_of_superset hmem fun p ⟨hp₁, hp₂⟩ ↦ ?_
  set R := (f p.1).toReal - (f p.2).toReal - ⟪g, p.1 - p.2⟫_ℝ -
    ⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ - (1 / 2) * ⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ
  have hbound : |R| ≤ max ‖p.2 - xBar‖ ‖p.1 - xBar‖ * ‖p.1 - p.2‖ := by
    simpa [R] using hexp p.2 (Metric.ball_subset_ball (min_le_left _ _) hp₂)
      p.1 (Metric.ball_subset_ball (min_le_left _ _) hp₁)
  have hp₁_norm : ‖p.1 - xBar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp₁
  have hp₂_norm : ‖p.2 - xBar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp₂
  have hdiff_norm : ‖p.1 - p.2‖ ≤ 2 * δ := by
    rw [show p.1 - p.2 = (p.1 - xBar) - (p.2 - xBar) by abel]
    linarith [norm_sub_le (p.1 - xBar) (p.2 - xBar)]
  simp only [Real.norm_eq_abs, innerSL_apply_apply]
  have hterm1 : |⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ| ≤ ‖A‖ * δ * ‖p.1 - p.2‖ :=
    calc |⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ|
        ≤ ‖A (p.2 - xBar)‖ * ‖p.1 - p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖p.2 - xBar‖) * ‖p.1 - p.2‖ := by gcongr; exact A.le_opNorm _
      _ ≤ (‖A‖ * δ) * ‖p.1 - p.2‖ := by gcongr
  have hterm2 : (1 / 2) * |⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ| ≤ ‖A‖ * δ * ‖p.1 - p.2‖ :=
    calc (1 / 2) * |⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ|
        ≤ (1 / 2) * (‖A (p.1 - p.2)‖ * ‖p.1 - p.2‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ (1 / 2) * ((‖A‖ * ‖p.1 - p.2‖) * ‖p.1 - p.2‖) := by gcongr; exact A.le_opNorm _
      _ ≤ (1 / 2) * ((‖A‖ * (2 * δ)) * ‖p.1 - p.2‖) := by gcongr
      _ = ‖A‖ * δ * ‖p.1 - p.2‖ := by ring
  have htri : |(f p.1).toReal - (f p.2).toReal - ⟪g, p.1 - p.2⟫_ℝ| ≤
      |R| + |⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ| + (1 / 2) * |⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ| := by
    rw [show (f p.1).toReal - (f p.2).toReal - ⟪g, p.1 - p.2⟫_ℝ =
      R + ⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ + (1 / 2) * ⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ by dsimp [R]; ring]
    have h1 := abs_add_le (R + ⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ)
      ((1 / 2) * ⟪A (p.1 - p.2), p.1 - p.2⟫_ℝ)
    have h2 := abs_add_le R ⟪A (p.2 - xBar), p.1 - p.2⟫_ℝ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1; linarith
  have hδc : (2 * ‖A‖ + 1) * δ ≤ c :=
    (le_div_iff₀' (by positivity : 0 < 2 * ‖A‖ + 1)).mp (min_le_right _ _)
  have hbound' : |R| ≤ δ * ‖p.1 - p.2‖ :=
    hbound.trans (mul_le_mul_of_nonneg_right (max_le hp₂_norm.le hp₁_norm.le) (norm_nonneg _))
  calc |(f p.1).toReal - (f p.2).toReal - ⟪g, p.1 - p.2⟫_ℝ|
      ≤ (2 * ‖A‖ + 1) * δ * ‖p.1 - p.2‖ := by linarith
    _ ≤ c * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_right hδc (norm_nonneg _)

/-- **Rockafellar–Wets Theorem 13.2 (Quadratic Expansion, `IsLittleO` form)**:
`(f x).toReal = (f xBar).toReal + ⟪g, x - xBar⟫_ℝ + (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ`
up to `o(‖x - xBar‖²)`. -/
theorem IsExtendedTwiceDiffAt.isLittleO_quadraticExpansion
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    (fun x ↦ (f x).toReal - (f xBar).toReal - ⟪g, x - xBar⟫_ℝ -
      (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ) =o[𝓝 xBar] (fun x ↦ ‖x - xBar‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, _, hexp⟩ := two_point_expansion hf ε hε
  refine Filter.mem_of_superset (Metric.ball_mem_nhds xBar hδ) fun x hx ↦ ?_
  change ‖(f x).toReal - (f xBar).toReal - ⟪g, x - xBar⟫_ℝ -
    (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ‖ ≤ ε * ‖‖x - xBar‖ ^ 2‖
  have h := hexp xBar (Metric.mem_ball_self hδ) x hx
  simp only [sub_self, map_zero, inner_zero_left, sub_zero, norm_zero,
    max_eq_right (norm_nonneg _), Real.norm_eq_abs, norm_pow, abs_of_nonneg (norm_nonneg _)] at h ⊢
  rw [real_inner_comm (A (x - xBar)) (x - xBar)]
  simpa [sq, mul_assoc] using h

/-- **Rockafellar–Wets Theorem 13.2 (Quadratic Expansion, quotient limit form)**. -/
theorem IsExtendedTwiceDiffAt.quadraticExpansion
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    Filter.Tendsto
      (fun x ↦ ‖x - xBar‖⁻¹ ^ 2 *
        |(f x).toReal - (f xBar).toReal - ⟪g, x - xBar⟫_ℝ -
          (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ|)
      (𝓝[≠] xBar) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO_quadraticExpansion) (half_pos hε)
  refine eventually_nhdsWithin_iff.mpr (hlo.mono fun x hx hxne ↦ ?_)
  have hpos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  simp only [Real.norm_eq_abs, norm_pow, abs_of_nonneg (norm_nonneg _)] at hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hle : ‖x - xBar‖⁻¹ ^ 2 *
      |(f x).toReal - (f xBar).toReal - ⟪g, x - xBar⟫_ℝ -
        (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ| ≤ ε / 2 := by
    calc _ ≤ ‖x - xBar‖⁻¹ ^ 2 * (ε / 2 * ‖x - xBar‖ ^ 2) := by gcongr
      _ = ε / 2 * ((‖x - xBar‖⁻¹ * ‖x - xBar‖) ^ 2) := by ring
      _ = ε / 2 := by rw [inv_mul_cancel₀ hpos.ne', one_pow, mul_one]
  linarith

/-- **Rockafellar–Wets Theorem 13.2 (Symmetry of the Extended Hessian)**:
the extended Hessian operator `A` satisfies `⟪A u, w⟫_ℝ = ⟪A w, u⟫_ℝ`. -/
theorem IsExtendedTwiceDiffAt.inner_hessian_comm
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) (u w : H) :
    ⟪A u, w⟫_ℝ = ⟪A w, u⟫_ℝ := by
  suffices h : |⟪A u, w⟫_ℝ - ⟪A w, u⟫_ℝ| = 0 by exact sub_eq_zero.mp (abs_eq_zero.mp h)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  by_cases huw : ‖u‖ + ‖w‖ = 0
  · have hu : u = 0 := norm_eq_zero.mp (by linarith [norm_nonneg u, norm_nonneg w])
    simp [hu, hε.le]
  have huw_pos : 0 < ‖u‖ + ‖w‖ := lt_of_le_of_ne (by positivity) (Ne.symm huw)
  set M : ℝ := 4 * (‖u‖ + ‖w‖) ^ 2
  obtain ⟨δ, hδ, _, hexp⟩ := two_point_expansion hf (ε / M) (by positivity)
  set t : ℝ := δ / (2 * (‖u‖ + ‖w‖))
  have ht_pos : 0 < t := div_pos hδ (by positivity)
  have htsum : t * (‖u‖ + ‖w‖) = δ / 2 := by dsimp [t]; field_simp [huw_pos.ne']
  set p₀ : H := xBar; set p₁ : H := xBar + t • u
  set p₂ : H := xBar + t • u + t • w; set p₃ : H := xBar + t • w
  have hnorm_p₁ : ‖p₁ - xBar‖ ≤ t * (‖u‖ + ‖w‖) := by
    simp only [p₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    nlinarith [norm_nonneg w]
  have hnorm_p₃ : ‖p₃ - xBar‖ ≤ t * (‖u‖ + ‖w‖) := by
    simp only [p₃, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    nlinarith [norm_nonneg u]
  have hnorm_p₂ : ‖p₂ - xBar‖ ≤ t * (‖u‖ + ‖w‖) := by
    rw [show p₂ - xBar = t • u + t • w by dsimp [p₂]; abel]
    have htri := norm_add_le (t • u) (t • w)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri; linarith
  have hnorm_p₀ : ‖p₀ - xBar‖ ≤ t * (‖u‖ + ‖w‖) := by
    simp only [p₀, sub_self, norm_zero]; positivity
  have hp₀ : p₀ ∈ Metric.ball xBar δ := Metric.mem_ball_self hδ
  have hp₁ : p₁ ∈ Metric.ball xBar δ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hp₂ : p₂ ∈ Metric.ball xBar δ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hp₃ : p₃ ∈ Metric.ball xBar δ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  let rem : H → H → ℝ := fun a b ↦ (f b).toReal - (f a).toReal - ⟪g, b - a⟫_ℝ -
    ⟪A (a - xBar), b - a⟫_ℝ - (1 / 2) * ⟪A (b - a), b - a⟫_ℝ
  have htel : rem p₀ p₃ + rem p₃ p₂ - (rem p₀ p₁ + rem p₁ p₂) =
      t ^ 2 * (⟪A u, w⟫_ℝ - ⟪A w, u⟫_ℝ) := by
    dsimp [rem]
    rw [show p₁ - p₀ = t • u by dsimp [p₁, p₀]; abel,
      show p₂ - p₁ = t • w by dsimp [p₂, p₁]; abel,
      show p₃ - p₀ = t • w by dsimp [p₃, p₀]; abel,
      show p₂ - p₃ = t • u by dsimp [p₂, p₃]; abel,
      show p₀ - xBar = 0 from sub_self xBar]
    simp only [map_zero, inner_zero_left, map_smul, inner_smul_left, inner_smul_right,
      conj_trivial]
    ring
  have hbound : ∀ {a b : H}, a ∈ Metric.ball xBar δ → b ∈ Metric.ball xBar δ →
      ‖a - xBar‖ ≤ t * (‖u‖ + ‖w‖) → ‖b - xBar‖ ≤ t * (‖u‖ + ‖w‖) →
      ‖b - a‖ ≤ t * (‖u‖ + ‖w‖) → |rem a b| ≤ (ε / M) * (t ^ 2 * (‖u‖ + ‖w‖) ^ 2) := by
    intro a b ha hb hna hnb hba
    calc |rem a b| ≤ ε / M * max ‖a - xBar‖ ‖b - xBar‖ * ‖b - a‖ := hexp a ha b hb
      _ ≤ ε / M * (t * (‖u‖ + ‖w‖)) * (t * (‖u‖ + ‖w‖)) := by gcongr; exact max_le hna hnb
      _ = (ε / M) * (t ^ 2 * (‖u‖ + ‖w‖) ^ 2) := by ring
  have hR₁ := hbound hp₀ hp₁ hnorm_p₀ hnorm_p₁ hnorm_p₁
  have hR₂ := hbound hp₁ hp₂ hnorm_p₁ hnorm_p₂ (by
    rw [show p₂ - p₁ = t • w by dsimp [p₂, p₁]; abel, norm_smul, Real.norm_of_nonneg ht_pos.le]
    nlinarith [norm_nonneg u])
  have hR₃ := hbound hp₀ hp₃ hnorm_p₀ hnorm_p₃ hnorm_p₃
  have hR₄ := hbound hp₃ hp₂ hnorm_p₃ hnorm_p₂ (by
    rw [show p₂ - p₃ = t • u by dsimp [p₂, p₃]; abel, norm_smul, Real.norm_of_nonneg ht_pos.le]
    nlinarith [norm_nonneg w])
  have hsq : t ^ 2 * |⟪A u, w⟫_ℝ - ⟪A w, u⟫_ℝ| ≤ t ^ 2 * ε :=
    calc t ^ 2 * |⟪A u, w⟫_ℝ - ⟪A w, u⟫_ℝ|
        = |rem p₀ p₃ + rem p₃ p₂ - (rem p₀ p₁ + rem p₁ p₂)| := by
          rw [htel, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)]
      _ ≤ |rem p₀ p₃ + rem p₃ p₂| + |rem p₀ p₁ + rem p₁ p₂| := abs_sub _ _
      _ ≤ (|rem p₀ p₃| + |rem p₃ p₂|) + (|rem p₀ p₁| + |rem p₁ p₂|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ 4 * ((ε / M) * (t ^ 2 * (‖u‖ + ‖w‖) ^ 2)) := by linarith
      _ = t ^ 2 * ε := by dsimp [M]; field_simp [huw_pos.ne']
  exact le_of_mul_le_mul_left hsq (sq_pos_of_pos ht_pos)

/-- **Rockafellar–Wets Theorem 13.2 (Self-Adjointness of the Extended Hessian)**:
`A.adjoint = A`. -/
theorem IsExtendedTwiceDiffAt.adjoint_eq
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) : A.adjoint = A := by
  ext u; refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hf.inner_hessian_comm]

/-- **Rockafellar–Wets Theorem 13.2 (First-Order Subdifferential Expansion)**:
near `xBar`, `innerLimitingSubdiff f x` is nonempty and every `v ∈ innerLimitingSubdiff f x`
satisfies `v = g + A (x - xBar) + o(‖x - xBar‖)`. -/
theorem IsExtendedTwiceDiffAt.innerLimitingSubdiff_expansion
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    (∃ U₀ ∈ 𝓝 xBar, ∀ x ∈ U₀, (innerLimitingSubdiff f x).Nonempty) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
      ∀ v ∈ innerLimitingSubdiff f x, ‖v - (g + A (x - xBar))‖ ≤ ε * ‖x - xBar‖ := by
  rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, K, hU, _, _, hfin, hLip, _, _, _⟩
  constructor
  · rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr_pos, hrU⟩
    refine ⟨Metric.ball xBar r, Metric.ball_mem_nhds xBar hr_pos, fun x hx ↦ ?_⟩
    have hball_nhds : Metric.ball xBar r ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hLip_x : IsLocallyLipschitzAt (fun z ↦ (f z).toReal) x :=
      (isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball xBar r, hball_nhds, hLip.mono hrU⟩).isLocallyLipschitzAt
    rw [innerLimitingSubdiff_congr_nhds (Filter.mem_of_superset hball_nhds fun z hz ↦
      (EReal.coe_toReal (hfin z (hrU hz)).2 (hfin z (hrU hz)).1).symm)]
    exact nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hLip_x
  · intro ε hε
    obtain ⟨δ, hδ, hfin_ball, hexp⟩ := two_point_expansion hf ε hε
    have hfrechet : ∀ x ∈ Metric.ball xBar (δ / 2), ∀ v ∈ innerFrechetSubdiff f x,
        ‖v - (g + A (x - xBar))‖ ≤ ε * ‖x - xBar‖ := by
      intro x hx v hv
      set w : H := v - (g + A (x - xBar))
      by_cases hw : w = 0
      · rw [hw, norm_zero]; positivity
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set e : H := ‖w‖⁻¹ • w
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hwe : ⟪w, e⟫_ℝ = ‖w‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hw_pos.ne']
      have hx_norm : ‖x - xBar‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_ball : x ∈ Metric.ball xBar δ := Metric.ball_subset_ball (by linarith) hx
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rcases (mem_innerFrechetSubdiff_iff_exists_pos.mp hv).2.2 (η / 2) (half_pos hη) with
        ⟨s₀, hs₀, hsub⟩
      set s : ℝ := min (s₀ / 2) (min (δ / 4) (η / (2 * (‖A‖ + ε + 1))))
      have hs_pos : 0 < s :=
        lt_min (half_pos hs₀) (lt_min (by linarith) (div_pos hη (by positivity)))
      have hs_le_δ4 : s ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hse_norm : ‖s • e‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he_norm, mul_one]
      have hxs_norm : ‖x + s • e - xBar‖ ≤ ‖x - xBar‖ + s := by
        rw [show x + s • e - xBar = (x - xBar) + s • e by abel]
        linarith [norm_add_le (x - xBar) (s • e)]
      have hxs_ball : x + s • e ∈ Metric.ball xBar δ := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hsub_s := hsub (x + s • e) (by
        rw [add_sub_cancel_left, hse_norm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀))
      rw [← EReal.coe_toReal (hfin_ball _ hxs_ball).2 (hfin_ball _ hxs_ball).1,
        EReal.coe_le_coe_iff, add_sub_cancel_left, inner_smul_right, hse_norm] at hsub_s
      have hupper := (abs_le.mp (hexp x hx_ball (x + s • e) hxs_ball)).2
      rw [add_sub_cancel_left] at hupper
      have hAse : ⟪A (s • e), s • e⟫_ℝ ≤ ‖A‖ * s ^ 2 := by
        have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (A (s • e)) (s • e))
        have h2 := A.le_opNorm (s • e); rw [hse_norm] at h1 h2; nlinarith [hs_pos]
      have hinner_split : s * ⟪v, e⟫_ℝ - ⟪g, s • e⟫_ℝ - ⟪A (x - xBar), s • e⟫_ℝ = s * ‖w‖ := by
        rw [inner_smul_right (x := g), inner_smul_right (x := A (x - xBar)), ← hwe,
          show w = v - (g + A (x - xBar)) from rfl, inner_sub_left, inner_add_left]
        ring
      have hmax_le : max ‖x - xBar‖ ‖x + s • e - xBar‖ ≤ ‖x - xBar‖ + s :=
        max_le (by linarith) hxs_norm
      have hs_ineq : s * ‖w‖ - (η / 2) * s ≤
          (1 / 2) * (‖A‖ * s ^ 2) + ε * (‖x - xBar‖ + s) * s := by
        have h1 : ε * max ‖x - xBar‖ ‖x + s • e - xBar‖ * ‖s • e‖ ≤
            ε * (‖x - xBar‖ + s) * s := by rw [hse_norm]; gcongr
        linarith
      have hs_le_η : s * (‖A‖ + ε + 1) ≤ η / 2 := by
        have hs_le : s ≤ η / (2 * (‖A‖ + ε + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 := (le_div_iff₀ (show 0 < 2 * (‖A‖ + ε + 1) by positivity)).mp hs_le
        linarith
      have hdiv : ‖w‖ - η / 2 ≤ (1 / 2) * ‖A‖ * s + ε * (‖x - xBar‖ + s) :=
        le_of_mul_le_mul_left (by linarith) hs_pos
      nlinarith [norm_nonneg A, hs_pos, hε]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds xBar (half_pos hδ)) fun x hx v hv ↦ ?_
    rcases (mem_innerLimitingSubdiff_iff_exists_seq.mp hv).2.2 with
      ⟨u, d, hd_mem, hu_lim, _, hd_lim⟩
    exact le_of_tendsto_of_tendsto
      (hd_lim.sub (tendsto_const_nhds.add
        ((A.continuous.tendsto _).comp (hu_lim.sub tendsto_const_nhds)))).norm
      (tendsto_const_nhds.mul (hu_lim.sub tendsto_const_nhds).norm)
      ((hu_lim.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun n hn ↦
        hfrechet (u n) hn (d n) (hd_mem n))

/-- **Rockafellar–Wets Theorem 13.2 (Singleton Limiting Subdifferential)**:
at a point of extended twice differentiability, `innerLimitingSubdiff f xBar = {g}`. -/
theorem IsExtendedTwiceDiffAt.innerLimitingSubdiff_eq_singleton
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : IsExtendedTwiceDiffAt f xBar g A) :
    innerLimitingSubdiff f xBar = {g} := by
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hv
    have hv_bound := mem_of_mem_nhds (hf.innerLimitingSubdiff_expansion.2 1 zero_lt_one) v hv
    simp only [sub_self, map_zero, add_zero, norm_zero, mul_zero] at hv_bound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv_bound (norm_nonneg _)))
  · intro hv
    subst hv
    rcases isExtendedTwiceDiffAt_iff.mp hf with ⟨U, _, _, hU, _, _, hfin, _, hgrad, _, _⟩
    have hcongr : f =ᶠ[𝓝 xBar] (fun z ↦ ((f z).toReal : EReal)) :=
      Filter.mem_of_superset hU fun z hz ↦
        (EReal.coe_toReal (hfin z hz).2 (hfin z hz).1).symm
    rw [innerLimitingSubdiff_congr_nhds hcongr]
    refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ ?_
    rw [mem_innerFrechetSubdiff_iff, ← toDual_eq_innerSL]
    exact (hasGradientAt_iff_hasFDerivAt.mp hgrad).mem_frechetSubdiff

end RockafellarWetsThm132

section VectorValued

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Scalarized Hessian operator associated to a continuous bilinear map
`B : H₁ →L[ℝ] H₁ →L[ℝ] H₂` and test vector `y : H₂`, defined by
`hessianComp B y w = (B w).adjoint y`, so `⟪hessianComp B y w, v⟫_ℝ = ⟪y, B w v⟫_ℝ`. -/
noncomputable def hessianComp [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) : H₁ →L[ℝ] H₁ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (B w).adjoint y
      map_add' := fun w₁ w₂ ↦ by simp
      map_smul' := fun c w ↦ by simp }
    (‖B‖ * ‖y‖)
    fun w ↦ by
      calc ‖(B w).adjoint y‖ ≤ ‖(B w).adjoint‖ * ‖y‖ := (B w).adjoint.le_opNorm y
        _ = ‖B w‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ (‖B‖ * ‖w‖) * ‖y‖ := by gcongr; exact B.le_opNorm w
        _ = ‖B‖ * ‖y‖ * ‖w‖ := by ring

/-- Pointwise evaluation formula for `hessianComp`. -/
@[simp, grind =]
theorem hessianComp_apply [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) (w : H₁) :
    hessianComp B y w = (B w).adjoint y := by
  simp [hessianComp]

/-- Definitional characterization of `hessianComp` via its action on vectors. -/
theorem hessianComp_def [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) :
    (hessianComp B y : H₁ → H₁) = fun w ↦ (B w).adjoint y := by
  ext w; exact hessianComp_apply B y w

/-- Adjoint pairing identity for `hessianComp`: `⟪hessianComp B y w, v⟫_ℝ = ⟪y, B w v⟫_ℝ`. -/
theorem inner_hessianComp_left [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) (w v : H₁) :
    ⟪hessianComp B y w, v⟫_ℝ = ⟪y, B w v⟫_ℝ := by
  rw [hessianComp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Additivity of `hessianComp` in the codomain test vector. -/
@[simp]
theorem hessianComp_add [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y₁ y₂ : H₂) :
    hessianComp B (y₁ + y₂) = hessianComp B y₁ + hessianComp B y₂ := by
  ext w; simp

/-- Homogeneity of `hessianComp` in the codomain test vector. -/
@[simp]
theorem hessianComp_smul [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (c : ℝ) (y : H₂) :
    hessianComp B (c • y) = c • hessianComp B y := by
  ext w; simp

/-- Zero test vector yields the zero operator in `hessianComp`. -/
@[simp]
theorem hessianComp_zero [CompleteSpace H₁] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) :
    hessianComp B 0 = 0 := by
  ext w; simp

/-- Vector-valued extended twice differentiability of `F : H₁ → H₂` at `xBar` with Jacobian
`DF : H₁ →L[ℝ] H₂` and second derivative `B : H₁ →L[ℝ] H₁ →L[ℝ] H₂`: every scalarization
`x ↦ ⟪y, F x⟫_ℝ` is extended twice differentiable at `xBar` with gradient `DF.adjoint y` and
extended Hessian `hessianComp B y`. -/
def IsExtendedTwiceDiffAtVec [CompleteSpace H₁] [MeasureSpace H₁] [CompleteSpace H₂]
    (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂) (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) : Prop :=
  ∀ y : H₂,
    IsExtendedTwiceDiffAt (fun x ↦ (⟪y, F x⟫_ℝ : EReal)) xBar (DF.adjoint y) (hessianComp B y)

/-- Definitional unfolding of `VariationalAnalysis.IsExtendedTwiceDiffAtVec`. -/
theorem isExtendedTwiceDiffAtVec_def [CompleteSpace H₁] [MeasureSpace H₁] [CompleteSpace H₂]
    (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂) (B : H₁ →L[ℝ] H₁ →L[ℝ] H₂) :
    IsExtendedTwiceDiffAtVec F xBar DF B ↔
      ∀ y : H₂,
        IsExtendedTwiceDiffAt (fun x ↦ (⟪y, F x⟫_ℝ : EReal)) xBar
          (DF.adjoint y) (hessianComp B y) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsExtendedTwiceDiffAtVec`. -/
@[simp, grind =]
theorem isExtendedTwiceDiffAtVec_iff [CompleteSpace H₁] [MeasureSpace H₁] [CompleteSpace H₂]
    {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {B : H₁ →L[ℝ] H₁ →L[ℝ] H₂} :
    IsExtendedTwiceDiffAtVec F xBar DF B ↔
      ∀ y : H₂,
        IsExtendedTwiceDiffAt (fun x ↦ (⟪y, F x⟫_ℝ : EReal)) xBar
          (DF.adjoint y) (hessianComp B y) := Iff.rfl

private theorem isExtendedTwiceDiffAt_const_zero [CompleteSpace H₁] [MeasureSpace H₁]
    (xBar : H₁) :
    IsExtendedTwiceDiffAt (fun _ : H₁ ↦ (0 : EReal)) xBar 0 0 := by
  have hg : gradient (fun _ : H₁ ↦ (0 : ℝ)) = fun _ ↦ (0 : H₁) := by
    ext x
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) x)).gradient
  have h := IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient
    (φ := fun _ : H₁ ↦ (0 : ℝ)) (xBar := xBar) (A := 0)
    (Eventually.of_forall fun _ ↦ differentiableAt_const _)
    (by rw [hg]; exact hasFDerivAt_const _ _)
  rw [congr_fun hg xBar] at h
  exact h

private theorem isExtendedTwiceDiffAt_finset_sum [CompleteSpace H₁] [MeasureSpace H₁]
    {ι : Type*} (s : Finset ι) {φ : ι → H₁ → ℝ} {xBar : H₁}
    {g : ι → H₁} {A : ι → H₁ →L[ℝ] H₁}
    (h : ∀ i ∈ s, IsExtendedTwiceDiffAt (fun x ↦ (φ i x : EReal)) xBar (g i) (A i)) :
    IsExtendedTwiceDiffAt (fun x ↦ ((∑ i ∈ s, φ i x : ℝ) : EReal)) xBar
      (∑ i ∈ s, g i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isExtendedTwiceDiffAt_const_zero (H₁ := H₁) xBar
  | @insert a t ha ih =>
    have hadd := (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ (φ a x : EReal) + ((∑ i ∈ t, φ i x : ℝ) : EReal)) =
        fun x ↦ ((∑ i ∈ insert a t, φ i x : ℝ) : EReal) := by
      ext x; rw [Finset.sum_insert ha, EReal.coe_add]
    rwa [hfun, ← Finset.sum_insert ha, ← Finset.sum_insert ha] at hadd

/-- Vector-valued extended twice differentiability is equivalent to extended twice
differentiability along every vector of a finite orthonormal basis of the codomain. -/
theorem isExtendedTwiceDiffAtVec_iff_forall_basis [CompleteSpace H₁] [MeasureSpace H₁]
    [CompleteSpace H₂] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H₂)
    {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {B : H₁ →L[ℝ] H₁ →L[ℝ] H₂} :
    IsExtendedTwiceDiffAtVec F xBar DF B ↔
      ∀ i : ι,
        IsExtendedTwiceDiffAt (fun x ↦ (⟪b i, F x⟫_ℝ : EReal)) xBar
          (DF.adjoint (b i)) (hessianComp B (b i)) := by
  refine ⟨fun h i ↦ h (b i), fun h y ↦ ?_⟩
  have hy : ∑ i : ι, ⟪b i, y⟫_ℝ • b i = y := b.sum_repr' y
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      IsExtendedTwiceDiffAt (fun x ↦ ((⟪b i, y⟫_ℝ * ⟪b i, F x⟫_ℝ : ℝ) : EReal)) xBar
        (⟪b i, y⟫_ℝ • DF.adjoint (b i)) (⟪b i, y⟫_ℝ • hessianComp B (b i)) := fun i _ ↦ by
    have hmul := (h i).const_mul ⟪b i, y⟫_ℝ
    have hfun : (fun x ↦ (⟪b i, y⟫_ℝ : EReal) * (⟪b i, F x⟫_ℝ : EReal)) =
        fun x ↦ ((⟪b i, y⟫_ℝ * ⟪b i, F x⟫_ℝ : ℝ) : EReal) := by
      ext x; rw [← EReal.coe_mul]
    rwa [hfun] at hmul
  have hsum := isExtendedTwiceDiffAt_finset_sum Finset.univ hterm
  have hfun : (fun x ↦ ((∑ i : ι, ⟪b i, y⟫_ℝ * ⟪b i, F x⟫_ℝ : ℝ) : EReal)) =
      fun x ↦ (⟪y, F x⟫_ℝ : EReal) := by
    ext x; congr 1
    conv_rhs => rw [← hy, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left]; simp
  have hgrad : ∑ i : ι, ⟪b i, y⟫_ℝ • DF.adjoint (b i) = DF.adjoint y := by
    conv_rhs => rw [← hy, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have hhess : ∑ i : ι, ⟪b i, y⟫_ℝ • hessianComp B (b i) = hessianComp B y := by
    ext w
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hessianComp_apply]
    conv_rhs => rw [← hy, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rwa [hfun, hgrad, hhess] at hsum

/-- On `EuclideanSpace ℝ (Fin m)`, vector-valued extended twice differentiability is equivalent
to coordinatewise extended twice differentiability. -/
theorem isExtendedTwiceDiffAtVec_euclideanSpace_iff [CompleteSpace H₁] [MeasureSpace H₁]
    {m : ℕ} {F : H₁ → EuclideanSpace ℝ (Fin m)} {xBar : H₁}
    {DF : H₁ →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {B : H₁ →L[ℝ] H₁ →L[ℝ] EuclideanSpace ℝ (Fin m)} :
    IsExtendedTwiceDiffAtVec F xBar DF B ↔
      ∀ i : Fin m,
        IsExtendedTwiceDiffAt (fun x ↦ (F x i : EReal)) xBar
          (DF.adjoint (EuclideanSpace.single i 1))
          (hessianComp B (EuclideanSpace.single i 1)) := by
  rw [isExtendedTwiceDiffAtVec_iff_forall_basis (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine forall_congr' fun i ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin m) ℝ i = EuclideanSpace.single i 1 := by
    ext j; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hinner : ∀ x, ⟪EuclideanSpace.single i (1 : ℝ), F x⟫_ℝ = F x i := fun x ↦ by
    simp [EuclideanSpace.inner_single_left]
  simp [hb, hinner]

private lemma norm_le_sum_abs_inner_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H₂) (z : H₂) :
    ‖z‖ ≤ ∑ i : ι, |⟪b i, z⟫_ℝ| := by
  conv_lhs => rw [← b.sum_repr' z]
  calc ‖∑ i : ι, ⟪b i, z⟫_ℝ • b i‖ ≤ ∑ i : ι, ‖⟪b i, z⟫_ℝ • b i‖ := norm_sum_le _ _
    _ = ∑ i : ι, |⟪b i, z⟫_ℝ| := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]

/-- Every vector-valued extended twice differentiable map into a finite-dimensional inner
product space is locally Lipschitz at `xBar`. -/
theorem IsExtendedTwiceDiffAtVec.exists_lipschitzOnWith [CompleteSpace H₁] [MeasureSpace H₁]
    [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {B : H₁ →L[ℝ] H₁ →L[ℝ] H₂}
    (hF : IsExtendedTwiceDiffAtVec F xBar DF B) :
    ∃ (K : ℝ≥0) (U : Set H₁), U ∈ 𝓝 xBar ∧ LipschitzOnWith K F U := by
  set b := stdOrthonormalBasis ℝ H₂
  choose K U hU hLip using fun i ↦ show ∃ (Ki : ℝ≥0) (Ui : Set H₁),
      Ui ∈ 𝓝 xBar ∧ LipschitzOnWith Ki (fun x ↦ ⟪b i, F x⟫_ℝ) Ui by
    rcases isExtendedTwiceDiffAt_iff.mp (hF (b i)) with ⟨Ui, _, Ki, hUi, _, _, _, hLip, _⟩
    exact ⟨Ki, Ui, hUi, by simpa [EReal.toReal_coe] using hLip⟩
  refine ⟨∑ i, K i, ⋂ i, U i, Filter.iInter_mem.mpr hU,
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, NNReal.coe_sum, Finset.sum_mul]
  calc ‖F x - F y‖ ≤ ∑ i, |⟪b i, F x - F y⟫_ℝ| := norm_le_sum_abs_inner_basis b _
    _ = ∑ i, dist ⟪b i, F x⟫_ℝ ⟪b i, F y⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sub_right, Real.dist_eq]
    _ ≤ ∑ i, (K i : ℝ) * dist x y := Finset.sum_le_sum fun i _ ↦
      lipschitzOnWith_iff_dist_le_mul.mp (hLip i) x (Set.mem_iInter.mp hx i)
        y (Set.mem_iInter.mp hy i)

private lemma isLittleO_of_forall_inner_basis {α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} {g : α → E} {f : α → H₂} [FiniteDimensional ℝ H₂]
    (h : ∀ i, (fun a ↦ ⟪stdOrthonormalBasis ℝ H₂ i, f a⟫_ℝ) =o[l] g) :
    f =o[l] g := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsum : (∑ i ∈ Finset.univ, fun a ↦ ‖⟪stdOrthonormalBasis ℝ H₂ i, f a⟫_ℝ‖) =o[l] g :=
    Asymptotics.IsLittleO.sum fun i _ ↦ (h i).norm_left
  filter_upwards [(Asymptotics.isLittleO_iff.mp hsum) hc] with a ha
  rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at ha
  have hle : ‖f a‖ ≤ ∑ i, ‖⟪stdOrthonormalBasis ℝ H₂ i, f a⟫_ℝ‖ := by
    simpa [Real.norm_eq_abs] using norm_le_sum_abs_inner_basis (stdOrthonormalBasis ℝ H₂) (f a)
  exact hle.trans ha

/-- **Strict differentiability of vector-valued extended twice differentiable maps**. -/
theorem IsExtendedTwiceDiffAtVec.hasStrictFDerivAt
    [FiniteDimensional ℝ H₁] [MeasureSpace H₁] [BorelSpace H₁]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
    [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {B : H₁ →L[ℝ] H₁ →L[ℝ] H₂}
    (hF : IsExtendedTwiceDiffAtVec F xBar DF B) :
    HasStrictFDerivAt F DF xBar := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine isLittleO_of_forall_inner_basis fun i ↦
    (hasStrictFDerivAt_iff_isLittleO.mp
      (hF (stdOrthonormalBasis ℝ H₂ i)).hasStrictFDerivAt).congr_left fun p ↦ by
      rw [EReal.toReal_coe, EReal.toReal_coe, innerSL_apply_apply,
        ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_sub_right]

/-- **Second-order quadratic expansion of vector-valued extended twice differentiable maps**. -/
theorem IsExtendedTwiceDiffAtVec.quadraticExpansion
    [FiniteDimensional ℝ H₁] [MeasureSpace H₁] [BorelSpace H₁]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
    [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {B : H₁ →L[ℝ] H₁ →L[ℝ] H₂}
    (hF : IsExtendedTwiceDiffAtVec F xBar DF B) :
    (fun x ↦ F x - F xBar - DF (x - xBar) - (1 / 2 : ℝ) • B (x - xBar) (x - xBar)) =o[𝓝 xBar]
      (fun x ↦ ‖x - xBar‖ ^ 2) :=
  isLittleO_of_forall_inner_basis fun i ↦
    (hF (stdOrthonormalBasis ℝ H₂ i)).isLittleO_quadraticExpansion.congr_left fun x ↦ by
      rw [EReal.toReal_coe, EReal.toReal_coe, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (hessianComp B (stdOrthonormalBasis ℝ H₂ i) (x - xBar)) (x - xBar),
        inner_hessianComp_left, inner_sub_right, inner_sub_right, inner_sub_right,
        inner_smul_right]

/-- Every `C²` map between complete real inner product spaces is vector-valued extended twice
differentiable. -/
theorem IsExtendedTwiceDiffAtVec.of_contDiffAt_two [CompleteSpace H₁] [MeasureSpace H₁]
    [CompleteSpace H₂] {F : H₁ → H₂} {xBar : H₁}
    (hF : ContDiffAt ℝ 2 F xBar) :
    IsExtendedTwiceDiffAtVec F xBar (fderiv ℝ F xBar) (fderiv ℝ (fderiv ℝ F) xBar) := by
  intro y
  have hdiff_F : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ F x := by
    rcases hF.contDiffOn (by decide : (1 : WithTop ℕ∞) ≤ 2) (fun h ↦ absurd h (by decide)) with
      ⟨U, hU, hC1⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hxV⟩
    exact Filter.mem_of_superset (hV_open.mem_nhds hxV) fun x hx ↦
      ((hC1.mono hVU).differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hx)
  have hdiff_φ : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ (fun z ↦ ⟪y, F z⟫_ℝ) x :=
    hdiff_F.mono fun x hx ↦ (innerSL ℝ y).differentiableAt.comp x hx
  have hgrad_ev : gradient (fun z ↦ ⟪y, F z⟫_ℝ) =ᶠ[𝓝 xBar]
      (fun x ↦ (fderiv ℝ F x).adjoint y) := hdiff_F.mono fun x hx ↦ by
    have hfd : HasFDerivAt (fun z ↦ ⟪y, F z⟫_ℝ) ((innerSL ℝ y).comp (fderiv ℝ F x)) x :=
      (innerSL ℝ y).hasFDerivAt.comp x hx.hasFDerivAt
    have hcomp : (innerSL ℝ y).comp (fderiv ℝ F x) =
        InnerProductSpace.toDual ℝ H₁ ((fderiv ℝ F x).adjoint y) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hcomp] at hfd
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hfd_fderiv : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) xBar) xBar :=
    ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt
  let L : (H₁ →L[ℝ] H₂) →L[ℝ] H₁ :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.adjoint y
        map_add' := fun T₁ T₂ ↦ by simp
        map_smul' := fun c T ↦ by simp }
      ‖y‖
      fun T ↦ by
        calc ‖T.adjoint y‖ ≤ ‖T.adjoint‖ * ‖y‖ := T.adjoint.le_opNorm y
          _ = ‖T‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
          _ = ‖y‖ * ‖T‖ := mul_comm _ _
  have hL_comp : L.comp (fderiv ℝ (fderiv ℝ F) xBar) =
      hessianComp (fderiv ℝ (fderiv ℝ F) xBar) y := by
    ext w; simp [L]
  have hgrad_fd : HasFDerivAt (gradient (fun z ↦ ⟪y, F z⟫_ℝ))
      (hessianComp (fderiv ℝ (fderiv ℝ F) xBar) y) xBar := by
    have h1 := L.hasFDerivAt.comp xBar hfd_fderiv
    rw [hL_comp] at h1
    exact h1.congr_of_eventuallyEq hgrad_ev
  simpa [hgrad_ev.eq_of_nhds] using IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient hdiff_φ hgrad_fd

end VectorValued

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive witness: `x ↦ (1 / 2) * ‖x‖²` is extended twice differentiable at every `xBar`
with gradient `xBar` and extended Hessian `id`. -/
theorem isExtendedTwiceDiffAt_half_norm_sq [CompleteSpace H] [MeasureSpace H] (xBar : H) :
    IsExtendedTwiceDiffAt (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
      xBar xBar (ContinuousLinearMap.id ℝ H) := by
  have hgrad_all : ∀ x : H, HasGradientAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := fun x ↦ by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (show 0 < 2 * c by positivity))
      fun z hz ↦ ?_
    change ‖(1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, z - x⟫_ℝ‖ ≤ c * ‖z - x‖
    have hrem : (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, z - x⟫_ℝ =
        (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by
      rw [show ‖z‖ ^ 2 = ‖x + (z - x)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]; ring
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hz_lt : ‖z - x‖ < 2 * c := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    nlinarith [norm_nonneg (z - x)]
  have hgrad_eq : gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id := by
    ext x; exact (hgrad_all x).gradient
  have h := IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient
    (φ := fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (xBar := xBar) (A := ContinuousLinearMap.id ℝ H)
    (Eventually.of_forall fun x ↦ (hgrad_all x).differentiableAt)
    (by rw [hgrad_eq]; exact hasFDerivAt_id xBar)
  rwa [congr_fun hgrad_eq xBar] at h

/-- Negative witness: `x ↦ |x|` on `ℝ` is not extended twice differentiable at `0` for any
candidate gradient and Hessian. -/
theorem not_isExtendedTwiceDiffAt_abs_zero (g : ℝ) (A : ℝ →L[ℝ] ℝ) :
    ¬ IsExtendedTwiceDiffAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 g A := fun h ↦
  not_differentiableAt_abs_zero (by simpa [EReal.toReal_coe] using h.hasGradientAt.differentiableAt)

/-- Vector-valued positive witness: the identity map `id : H → H` is extended twice
differentiable at every `xBar` with Jacobian `id` and zero second derivative. -/
theorem isExtendedTwiceDiffAtVec_id [CompleteSpace H] [MeasureSpace H] (xBar : H) :
    IsExtendedTwiceDiffAtVec (id : H → H) xBar (ContinuousLinearMap.id ℝ H) 0 := by
  have hfd1 : fderiv ℝ (id : H → H) = fun _ ↦ ContinuousLinearMap.id ℝ H := by ext x v; simp
  have hfd2 : fderiv ℝ (fderiv ℝ (id : H → H)) xBar = 0 := by
    rw [hfd1]; exact fderiv_const_apply (ContinuousLinearMap.id ℝ H)
  simpa [hfd2, congr_fun hfd1 xBar] using IsExtendedTwiceDiffAtVec.of_contDiffAt_two
    (F := (id : H → H)) (xBar := xBar) contDiff_id.contDiffAt

end Witnesses

end VariationalAnalysis
