module

public import PaperLib.Analysis.PDE.KimuraDrift.BackwardSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Measure Trajectory, Boundary Absorption, Conservation, and Asymptotics

Constructs the global measure-valued weak solution trajectory `kimuraWeakTrajectory η β f₀` for the
one-dimensional Kimura selection-drift PDE with arbitrary finite Borel initial data supported on
$[0, 1]$, proves boundary atom regularity, monotonicity, conservation laws, narrow continuity,
weak PDE satisfaction, and uniform exponential decay at rate $\lambda_0 > 0$.

## Main declarations

* `KimuraDrift.kimuraLeftAtom`, `KimuraDrift.kimuraRightAtom`, `KimuraDrift.kimuraWeakTrajectory`:
  boundary absorption weights $a(t), b(t)$ and full measure trajectory
  $f(t) = r(t, x)\,dx|_{(0,1)} + a(t)\delta_0 + b(t)\delta_1$ ($t > 0$), $f(0) = f_0$.
* `KimuraDrift.hasDerivAt_kimuraBoundary`, `KimuraDrift.continuousOn_kimuraLeftAtom`,
  `KimuraDrift.contDiffOn_kimuraLeftAtom`, `KimuraDrift.monotoneOn_kimuraLeftAtom`,
  `KimuraDrift.kimuraLeftAtom_nonneg`, `KimuraDrift.continuousOn_kimuraRightAtom`,
  `KimuraDrift.contDiffOn_kimuraRightAtom`, `KimuraDrift.monotoneOn_kimuraRightAtom`,
  `KimuraDrift.kimuraRightAtom_nonneg`: boundary flux ODEs $a'(t) = r(t, 0)$, $b'(t) = r(t, 1)$,
  smoothness on $(0, \infty)$, monotonicity, nonnegativity, and continuity on $[0, \infty)$.
* `KimuraDrift.isKimuraWeakSolution_kimuraWeakTrajectory`,
  `KimuraDrift.kimuraWeakTrajectory_exponential_decay`: weak solution verification and uniform
  exponential convergence to fixation equilibria.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/
@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff Interval

/-! ### Boundary atom weights and measure trajectory -/

/-- Positive-time left boundary atom weight
$a_+(t) = \int_{[0, 1]} (1 - \theta)\,df_0 - \int_{(0, 1)} (1 - \theta(x)) r(t, x)\,dx$. -/
def kimuraLeftAtomPos (η β : ℝ) (f₀ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ x in Icc (0 : ℝ) 1, (1 - kimuraFixationProb η β x) ∂f₀) -
    ∫ x in Ioo (0 : ℝ) 1, (1 - kimuraFixationProb η β x) * kimuraInteriorDensity η β f₀ t x

/-- Positive-time right boundary atom weight
$b_+(t) = \int_{[0, 1]} \theta\,df_0 - \int_{(0, 1)} \theta(x) r(t, x)\,dx$. -/
def kimuraRightAtomPos (η β : ℝ) (f₀ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂f₀) -
    ∫ x in Ioo (0 : ℝ) 1, kimuraFixationProb η β x * kimuraInteriorDensity η β f₀ t x

/-- Left boundary atom weight $a(t)$ extended continuously to $t = 0$ by its right-hand infimum. -/
def kimuraLeftAtom (η β : ℝ) (f₀ : Measure ℝ) (t : ℝ) : ℝ :=
  if 0 < t then kimuraLeftAtomPos η β f₀ t else sInf (kimuraLeftAtomPos η β f₀ '' Ioi 0)

/-- Right boundary atom weight $b(t)$ extended continuously to $t = 0$ by its right-hand infimum. -/
def kimuraRightAtom (η β : ℝ) (f₀ : Measure ℝ) (t : ℝ) : ℝ :=
  if 0 < t then kimuraRightAtomPos η β f₀ t else sInf (kimuraRightAtomPos η β f₀ '' Ioi 0)

lemma kimuraLeftAtom_of_pos (η β : ℝ) (f₀ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    kimuraLeftAtom η β f₀ t = kimuraLeftAtomPos η β f₀ t := by
  simp [kimuraLeftAtom, ht]

lemma kimuraRightAtom_of_pos (η β : ℝ) (f₀ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    kimuraRightAtom η β f₀ t = kimuraRightAtomPos η β f₀ t := by
  simp [kimuraRightAtom, ht]

private lemma kimuraBackwardOpWithin_one_sub_kimuraFixationProb (η β : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β (fun y ↦ 1 - kimuraFixationProb η β y) x = 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [kimuraBackwardOpWithin_def]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [kimuraBackwardOpWithin_def]
  rw [kimuraBackwardOpWithin_eq_on_Ioo η β _ ⟨hx0, hx1⟩, kimuraBackwardOp_apply]
  have h1 : deriv (fun y ↦ 1 - kimuraFixationProb η β y) =
      fun y ↦ -deriv (kimuraFixationProb η β) y := funext fun y ↦ by
    have hd := ((contDiff_kimuraFixationProb η β).differentiable (by decide) y).hasDerivAt
    exact ((hasDerivAt_const y (1 : ℝ)).fun_sub hd).deriv.trans (zero_sub _)
  have h2 : deriv (deriv (fun y ↦ 1 - kimuraFixationProb η β y)) x =
      -deriv (deriv (kimuraFixationProb η β)) x := by
    rw [h1]
    have hθ1 : ContDiff ℝ ∞ (deriv (kimuraFixationProb η β)) :=
      (contDiff_kimuraFixationProb η β).deriv'
    have hd := (hθ1.differentiable (by decide) x).hasDerivAt
    have h0 : HasDerivAt (fun y ↦ -deriv (kimuraFixationProb η β) y)
        (-deriv (deriv (kimuraFixationProb η β)) x) x := by
      convert (hasDerivAt_const x (0 : ℝ)).fun_sub hd using 1 <;> simp
    exact h0.deriv
  have hθ := kimuraBackwardOp_kimuraFixationProb η β x
  rw [kimuraBackwardOp_apply] at hθ
  rw [h2, congrFun h1 x]; linarith

private lemma kimuraLeftAtomPos_nonneg (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t : ℝ} (ht : 0 < t) :
    0 ≤ kimuraLeftAtomPos η β f₀ t := by
  dsimp only [kimuraLeftAtomPos]
  have hcd : ContDiffOn ℝ ∞ (fun x ↦ 1 - kimuraFixationProb η β x) (Icc (0 : ℝ) 1) :=
    contDiffOn_const.sub (contDiff_kimuraFixationProb η β).contDiffOn
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - kimuraFixationProb η β x :=
    fun x hx ↦ sub_nonneg.2 (kimuraFixationProb_mem_Icc η β hx).2
  have h1 := integral_harmonic_mul_kimuraInteriorDensity_le η β f₀ ht hcd
    (fun _ hx ↦ kimuraBackwardOpWithin_one_sub_kimuraFixationProb η β hx) hnn
  have h2 : ∫ x in Ioo (0 : ℝ) 1, (1 - kimuraFixationProb η β x) ∂f₀ ≤
      ∫ x in Icc (0 : ℝ) 1, (1 - kimuraFixationProb η β x) ∂f₀ :=
    setIntegral_mono_set (hcd.continuousOn.integrableOn_Icc (μ := f₀))
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hnn x hx)
      (Eventually.of_forall Ioo_subset_Icc_self)
  linarith

private lemma kimuraRightAtomPos_nonneg (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t : ℝ} (ht : 0 < t) :
    0 ≤ kimuraRightAtomPos η β f₀ t := by
  dsimp only [kimuraRightAtomPos]
  have hcd : ContDiffOn ℝ ∞ (kimuraFixationProb η β) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraFixationProb η β).contDiffOn
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ kimuraFixationProb η β x :=
    fun x hx ↦ (kimuraFixationProb_mem_Icc η β hx).1
  have h1 := integral_harmonic_mul_kimuraInteriorDensity_le η β f₀ ht hcd
    (fun _ hx ↦ kimuraBackwardOpWithin_kimuraFixationProb η β hx) hnn
  have h2 : ∫ x in Ioo (0 : ℝ) 1, kimuraFixationProb η β x ∂f₀ ≤
      ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂f₀ :=
    setIntegral_mono_set (hcd.continuousOn.integrableOn_Icc (μ := f₀))
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hnn x hx)
      (Eventually.of_forall Ioo_subset_Icc_self)
  linarith

/-- Boundary flux ODEs $a_+'(t) = r(t, 0)$ and $b_+'(t) = r(t, 1)$ for $t > 0$. -/
theorem hasDerivAt_kimuraBoundary (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (kimuraLeftAtomPos η β f₀) (kimuraInteriorDensity η β f₀ t 0) t ∧
    HasDerivAt (kimuraRightAtomPos η β f₀) (kimuraInteriorDensity η β f₀ t 1) t := by
  have hdiff_int : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) →
      HasDerivAt (fun s ↦ ∫ x in Ioo (0 : ℝ) 1, g x * kimuraInteriorDensity η β f₀ s x)
        (∫ x in Ioo (0 : ℝ) 1,
          g x * (-kimuraForwardOp (kimuraSelectionDrift η β)
            (kimuraInteriorDensity η β f₀ t) x)) t := by
    intro g hg
    let δ : ℝ := t / 2
    have hδ : 0 < δ := half_pos ht
    have hdt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        deriv (fun s ↦ kimuraInteriorDensity η β f₀ s p.2) p.1)
        (Icc δ (t + 1) ×ˢ Icc (0 : ℝ) 1) := by
      have hfd := (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn_fderivWithin
        (isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hfd.mono (Set.prod_mono (fun (s : ℝ) (hs : s ∈ Icc δ (t + 1)) ↦ hδ.trans_le hs.1)
          Subset.rfl))).congr fun ⟨s, x⟩ ⟨hs, hx⟩ ↦ ?_
      have hspos : 0 < s := hδ.trans_le hs.1
      have hhas : HasFDerivWithinAt (Function.uncurry (kimuraInteriorDensity η β f₀))
          (fderivWithin ℝ (Function.uncurry (kimuraInteriorDensity η β f₀))
            (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (s, x))
          (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (s, x) :=
        ((contDiffOn_kimuraInteriorDensity η β f₀).differentiableOn (by decide)
          (s, x) ⟨hspos, hx⟩).hasFDerivWithinAt
      have hp : HasFDerivWithinAt (fun r : ℝ ↦ (r, x))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) (Ioi (0 : ℝ)) s :=
        (hasFDerivWithinAt_id s (Ioi (0 : ℝ))).prodMk (hasFDerivWithinAt_const x s (Ioi (0 : ℝ)))
      have hcomp := HasFDerivWithinAt.comp (f := fun r : ℝ ↦ (r, x))
        (t := Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) s hhas hp (fun _ hr ↦ ⟨hr, hx⟩)
      simpa [Function.comp_def] using (hcomp.hasFDerivAt (Ioi_mem_nhds hspos)).hasDerivAt.deriv
    have hK_ne : (Icc δ (t + 1) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
      ⟨(t, 0), ⟨by dsimp [δ]; linarith, by linarith⟩, left_mem_Icc.2 zero_le_one⟩
    obtain ⟨pmax, _, hpmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
      ((hg.continuousOn.comp continuousOn_snd
        (fun (p : ℝ × ℝ) (hp : p ∈ Icc δ (t + 1) ×ˢ Icc (0 : ℝ) 1) ↦ hp.2)).mul hdt_cont).norm
    set B := ‖g pmax.2 * deriv (fun s ↦ kimuraInteriorDensity η β f₀ s pmax.2) pmax.1‖ + 1
    have hnhds : Ioo δ (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by dsimp [δ]; linarith) (by linarith)
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 1))
      (s := Ioo δ (t + 1)) (F := fun s x ↦ g x * kimuraInteriorDensity η β f₀ s x)
      (F' := fun s x ↦ g x * deriv (fun r ↦ kimuraInteriorDensity η β f₀ r x) s)
      (bound := fun _ ↦ B) (x₀ := t) hnhds
      (Filter.Eventually.mono hnhds fun s hs ↦
        ((hg.continuousOn.mono Ioo_subset_Icc_self).mul
          (((contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨hδ.trans hs.1, hy⟩)).mono
            Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
      (((hg.continuousOn.mul ((contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun _ hy ↦ ⟨ht, hy⟩))).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (((hg.continuousOn.mono Ioo_subset_Icc_self).mul
        ((hdt_cont.comp (continuousOn_const (c := t) |>.prodMk continuousOn_id)
          (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) ↦
            ⟨⟨by dsimp [δ]; linarith, by linarith⟩, hy⟩)).mono
          Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx r hr ↦ by
        have h1 : ‖g x * deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) r‖ ≤
            ‖g pmax.2 * deriv (fun s ↦ kimuraInteriorDensity η β f₀ s pmax.2) pmax.1‖ :=
          @hpmax (r, x) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hx⟩
        linarith)
      (integrableOn_const (by simp))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx s hs ↦ by
        have hcd_s : ContDiffOn ℝ ∞ (fun r ↦ kimuraInteriorDensity η β f₀ r x) (Ioi 0) :=
          (contDiffOn_kimuraInteriorDensity η β f₀).comp
            (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr ↦ ⟨hr, Ioo_subset_Icc_self hx⟩)
        exact (((hcd_s.differentiableOn (by decide) s (hδ.trans hs.1)).differentiableAt
          (Ioi_mem_nhds (hδ.trans hs.1))).hasDerivAt).const_mul (g x))
    refine hparam.2.congr_deriv (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_)
    have hpde := deriv_kimuraInteriorDensity_add_kimuraForwardOp_eq_zero η β f₀ ht hx
    congr 1; linarith
  have hρ_cd : ContDiffOn ℝ ∞ (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraInteriorDensity η β f₀).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
  have hθ_cd : ContDiffOn ℝ ∞ (kimuraFixationProb η β) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraFixationProb η β).contDiffOn
  constructor
  · have h1mθ : ContDiffOn ℝ ∞ (fun x ↦ 1 - kimuraFixationProb η β x) (Icc (0 : ℝ) 1) :=
      contDiffOn_const.sub hθ_cd
    refine ((hasDerivAt_const t _).fun_sub (hdiff_int h1mθ)).congr_deriv ?_
    have hibp := integral_kimuraBackwardOpWithin_mul_eq η β h1mθ hρ_cd
    have hzero : ∫ x in (0 : ℝ)..1,
        kimuraBackwardOpWithin η β (fun y ↦ 1 - kimuraFixationProb η β y) x *
          kimuraInteriorDensity η β f₀ t x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ by
        rw [kimuraBackwardOpWithin_one_sub_kimuraFixationProb η β (Ioc_subset_Icc_self hx),
          zero_mul]
    have hint_neg : ∫ x in Ioo (0 : ℝ) 1, (1 - kimuraFixationProb η β x) *
          (-kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ t) x) =
        -(∫ x in (0 : ℝ)..1, (1 - kimuraFixationProb η β x) *
          kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ t) x) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hzero, kimuraFixationProb_zero, kimuraFixationProb_one] at hibp
    rw [hint_neg]; linarith
  · refine ((hasDerivAt_const t _).fun_sub (hdiff_int hθ_cd)).congr_deriv ?_
    have hibp := integral_kimuraBackwardOpWithin_mul_eq η β hθ_cd hρ_cd
    have hzero : ∫ x in (0 : ℝ)..1,
        kimuraBackwardOpWithin η β (kimuraFixationProb η β) x *
          kimuraInteriorDensity η β f₀ t x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ by
        rw [kimuraBackwardOpWithin_kimuraFixationProb η β (Ioc_subset_Icc_self hx), zero_mul]
    have hint_neg : ∫ x in Ioo (0 : ℝ) 1, kimuraFixationProb η β x *
          (-kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ t) x) =
        -(∫ x in (0 : ℝ)..1, kimuraFixationProb η β x *
          kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ t) x) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hzero, kimuraFixationProb_zero, kimuraFixationProb_one] at hibp
    rw [hint_neg]; linarith

private lemma monotone_sInf_extension {uPos u' : ℝ → ℝ}
    (hu_nn : ∀ t > 0, 0 ≤ uPos t)
    (hu_deriv : ∀ t > 0, HasDerivAt uPos (u' t) t)
    (hu'_nn : ∀ t > 0, 0 ≤ u' t)
    (hu'_cd : ContDiffOn ℝ ∞ u' (Ioi 0)) :
    let u := fun t : ℝ ↦ if 0 < t then uPos t else sInf (uPos '' Ioi 0)
    ContinuousOn u (Ici 0) ∧ ContDiffOn ℝ ∞ u (Ioi 0) ∧ MonotoneOn u (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ u t := by
  intro u
  have hbdd : BddBelow (uPos '' Ioi 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hu_nn t ht⟩
  have hne : (uPos '' Ioi 0).Nonempty := ⟨uPos 1, 1, zero_lt_one, rfl⟩
  have hmono_pos : MonotoneOn uPos (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hu_deriv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hu_deriv t ht).deriv]; exact hu'_nn t ht)
  have hu_nonneg : ∀ t ≥ 0, 0 ≤ u t := fun t ht ↦ by
    dsimp only [u]
    split_ifs with hpos
    · exact hu_nn t hpos
    · exact le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact hu_nn s hs)
  have hu_mono : MonotoneOn u (Ici 0) := fun s hs t ht hst ↦ by
    dsimp only [u]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [lt_irrefl, ↓reduceIte]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · simp only [ht_pos, ↓reduceIte]; exact csInf_le hbdd ⟨t, ht_pos, rfl⟩
    · have ht_pos : 0 < t := hs_pos.trans_le hst
      simp only [hs_pos, ht_pos, ↓reduceIte]
      exact hmono_pos hs_pos ht_pos hst
  have hu_cd : ContDiffOn ℝ ∞ u (Ioi 0) := by
    have hpos_cd : ContDiffOn ℝ ∞ uPos (Ioi 0) := by
      refine contDiffOn_infty.2 fun k ↦ ?_
      have hsucc : ContDiffOn ℝ ((k : ℕ) + 1 : ℕ) uPos (Ioi 0) := by
        rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
          contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
        exact ⟨fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h,
          (hu'_cd.of_le (by simp)).congr fun t ht ↦
            (hu_deriv t ht).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn t ht)⟩
      exact hsucc.of_le (by norm_cast; exact Nat.le_succ k)
    exact hpos_cd.congr fun t ht ↦ by simp [u, ht.out]
  have hu_cont : ContinuousOn u (Ici 0) := fun t₀ ht₀ ↦ by
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨_, ⟨δ, hδ_pos, rfl⟩, hδ_lt⟩ :=
        exists_lt_of_csInf_lt hne (by linarith : sInf (uPos '' Ioi 0) < sInf (uPos '' Ioi 0) + ε)
      refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
      dsimp only [u]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [hε]
      · simp only [ht_pos, lt_irrefl, ↓reduceIte, Real.dist_eq] at hdist ⊢
        rw [sub_zero, abs_of_pos ht_pos] at hdist
        have hlow : sInf (uPos '' Ioi 0) ≤ uPos t := csInf_le hbdd ⟨t, ht_pos, rfl⟩
        have hhigh : uPos t ≤ uPos δ := hmono_pos ht_pos hδ_pos hdist.le
        rw [abs_of_nonneg (sub_nonneg.2 hlow)]; linarith
    · have hev : u =ᶠ[𝓝 t₀] uPos :=
        Filter.Eventually.mono (Ioi_mem_nhds ht₀_pos) fun s (hs : 0 < s) ↦ by simp [u, hs]
      exact ((hu_deriv t₀ ht₀_pos).continuousAt.congr hev.symm).continuousWithinAt
  exact ⟨hu_cont, hu_cd, hu_mono, hu_nonneg⟩

private lemma kimuraLeftAtom_props (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContinuousOn (kimuraLeftAtom η β f₀) (Ici 0) ∧
    ContDiffOn ℝ ∞ (kimuraLeftAtom η β f₀) (Ioi 0) ∧
    MonotoneOn (kimuraLeftAtom η β f₀) (Ici 0) ∧
    ∀ t ≥ 0, 0 ≤ kimuraLeftAtom η β f₀ t :=
  monotone_sInf_extension
    (fun _ ht ↦ kimuraLeftAtomPos_nonneg η β f₀ ht)
    (fun _ ht ↦ (hasDerivAt_kimuraBoundary η β f₀ ht).1)
    (fun _ ht ↦ kimuraInteriorDensity_nonneg η β f₀ ht (left_mem_Icc.2 zero_le_one))
    ((contDiffOn_kimuraInteriorDensity η β f₀).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ ht ↦ ⟨ht, left_mem_Icc.2 zero_le_one⟩)

private lemma kimuraRightAtom_props (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContinuousOn (kimuraRightAtom η β f₀) (Ici 0) ∧
    ContDiffOn ℝ ∞ (kimuraRightAtom η β f₀) (Ioi 0) ∧
    MonotoneOn (kimuraRightAtom η β f₀) (Ici 0) ∧
    ∀ t ≥ 0, 0 ≤ kimuraRightAtom η β f₀ t :=
  monotone_sInf_extension
    (fun _ ht ↦ kimuraRightAtomPos_nonneg η β f₀ ht)
    (fun _ ht ↦ (hasDerivAt_kimuraBoundary η β f₀ ht).2)
    (fun _ ht ↦ kimuraInteriorDensity_nonneg η β f₀ ht (right_mem_Icc.2 zero_le_one))
    ((contDiffOn_kimuraInteriorDensity η β f₀).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ ht ↦ ⟨ht, right_mem_Icc.2 zero_le_one⟩)

/-- Continuity of `kimuraLeftAtom η β f₀` on $[0, \infty)$. -/
theorem continuousOn_kimuraLeftAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContinuousOn (kimuraLeftAtom η β f₀) (Ici 0) := (kimuraLeftAtom_props η β f₀).1

/-- Smoothness of `kimuraLeftAtom η β f₀` on $(0, \infty)$. -/
theorem contDiffOn_kimuraLeftAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContDiffOn ℝ ∞ (kimuraLeftAtom η β f₀) (Ioi 0) := (kimuraLeftAtom_props η β f₀).2.1

/-- Monotonicity of `kimuraLeftAtom η β f₀` on $[0, \infty)$. -/
theorem monotoneOn_kimuraLeftAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    MonotoneOn (kimuraLeftAtom η β f₀) (Ici 0) := (kimuraLeftAtom_props η β f₀).2.2.1

/-- Nonnegativity of `kimuraLeftAtom η β f₀` on $[0, \infty)$. -/
theorem kimuraLeftAtom_nonneg (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ kimuraLeftAtom η β f₀ t := (kimuraLeftAtom_props η β f₀).2.2.2 t ht

/-- Continuity of `kimuraRightAtom η β f₀` on $[0, \infty)$. -/
theorem continuousOn_kimuraRightAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContinuousOn (kimuraRightAtom η β f₀) (Ici 0) := (kimuraRightAtom_props η β f₀).1

/-- Smoothness of `kimuraRightAtom η β f₀` on $(0, \infty)$. -/
theorem contDiffOn_kimuraRightAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContDiffOn ℝ ∞ (kimuraRightAtom η β f₀) (Ioi 0) := (kimuraRightAtom_props η β f₀).2.1

/-- Monotonicity of `kimuraRightAtom η β f₀` on $[0, \infty)$. -/
theorem monotoneOn_kimuraRightAtom (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    MonotoneOn (kimuraRightAtom η β f₀) (Ici 0) := (kimuraRightAtom_props η β f₀).2.2.1

/-- Nonnegativity of `kimuraRightAtom η β f₀` on $[0, \infty)$. -/
theorem kimuraRightAtom_nonneg (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ kimuraRightAtom η β f₀ t := (kimuraRightAtom_props η β f₀).2.2.2 t ht

/-- Global measure-valued weak solution trajectory
$f(t) = r(t, x)\,dx|_{(0,1)} + a(t)\delta_0 + b(t)\delta_1$ ($t > 0$), $f(0) = f_0$. -/
def kimuraWeakTrajectory (η β : ℝ) (f₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  if 0 < t then
    (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x)) +
      ENNReal.ofReal (kimuraLeftAtom η β f₀ t) • Measure.dirac 0 +
      ENNReal.ofReal (kimuraRightAtom η β f₀ t) • Measure.dirac 1
  else f₀

@[simp]
lemma kimuraWeakTrajectory_zero (η β : ℝ) (f₀ : Measure ℝ) :
    kimuraWeakTrajectory η β f₀ 0 = f₀ := by simp [kimuraWeakTrajectory]

lemma kimuraWeakTrajectory_of_pos (η β : ℝ) (f₀ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    kimuraWeakTrajectory η β f₀ t =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x)) +
        ENNReal.ofReal (kimuraLeftAtom η β f₀ t) • Measure.dirac 0 +
        ENNReal.ofReal (kimuraRightAtom η β f₀ t) • Measure.dirac 1 := by
  simp [kimuraWeakTrajectory, ht]

lemma restrict_Icc_eq_self_of_compl_zero {μ : Measure ℝ} (hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    μ.restrict (Icc (0 : ℝ) 1) = μ := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]; exact hsupp

/-- Support containment of `kimuraWeakTrajectory η β f₀ t` in $[0, 1]$ for $t \ge 0$. -/
theorem kimuraWeakTrajectory_compl_Icc (η β : ℝ) {f₀ : Measure ℝ}
    (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    kimuraWeakTrajectory η β f₀ t (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simpa using hf₀_supp
  · rw [kimuraWeakTrajectory_of_pos η β f₀ htpos]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hvol : ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x))) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl,
        show (Icc (0 : ℝ) 1)ᶜ ∩ Ioo (0 : ℝ) 1 = ∅ by
          ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioo, mem_empty_iff_false,
            iff_false, not_and, not_le]; intro h1 h2l h2r; linarith [h1 h2l.le] ]
      simp
    have h0 : Measure.dirac (0 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp
    have h1 : Measure.dirac (1 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp
    rw [hvol, h0, h1]; simp

/-- Finiteness of `kimuraWeakTrajectory η β f₀ t` for $t \ge 0$. -/
theorem isFiniteMeasure_kimuraWeakTrajectory (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t : ℝ} (ht : 0 ≤ t) :
    IsFiniteMeasure (kimuraWeakTrajectory η β f₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simpa using ‹IsFiniteMeasure f₀›
  · rw [kimuraWeakTrajectory_of_pos η β f₀ htpos]
    have hρ_cont : ContinuousOn (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
      (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨htpos, hx⟩)
    have hfin_int : IsFiniteMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x))) := by
      constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
        (hρ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).2
    have hfin0 : IsFiniteMeasure
        (ENNReal.ofReal (kimuraLeftAtom η β f₀ t) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
    have hfin1 : IsFiniteMeasure
        (ENNReal.ofReal (kimuraRightAtom η β f₀ t) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
    infer_instance

/-- Integration formula for `kimuraWeakTrajectory η β f₀ t` ($t > 0$) against any continuous
function on $[0, 1]$. -/
theorem integral_kimuraWeakTrajectory (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀]
    {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t) =
      (∫ x in Ioo (0 : ℝ) 1, g x * kimuraInteriorDensity η β f₀ t x) +
        g 0 * kimuraLeftAtom η β f₀ t + g 1 * kimuraRightAtom η β f₀ t := by
  have hρ_cont : ContinuousOn (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
  rw [kimuraWeakTrajectory_of_pos η β f₀ ht]
  let μ_int := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x))
  let μ_0 := ENNReal.ofReal (kimuraLeftAtom η β f₀ t) • Measure.dirac (0 : ℝ)
  let μ_1 := ENNReal.ofReal (kimuraRightAtom η β f₀ t) • Measure.dirac (1 : ℝ)
  have hfin_int : IsFiniteMeasure μ_int := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
      (hρ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).2
  have hfin_0 : IsFiniteMeasure μ_0 := ⟨by simp [μ_0]⟩
  have hfin_1 : IsFiniteMeasure μ_1 := ⟨by simp [μ_1]⟩
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) μ_int := hg.integrableOn_Icc (μ := μ_int)
  have hg_0 : IntegrableOn g (Icc (0 : ℝ) 1) μ_0 := hg.integrableOn_Icc (μ := μ_0)
  have hg_1 : IntegrableOn g (Icc (0 : ℝ) 1) μ_1 := hg.integrableOn_Icc (μ := μ_1)
  have hg_int_0 : IntegrableOn g (Icc (0 : ℝ) 1) (μ_int + μ_0) := hg.integrableOn_Icc
  rw [Measure.restrict_add, integral_add_measure hg_int_0 hg_1, Measure.restrict_add,
    integral_add_measure hg_int hg_0]
  have hI_int : ∫ x in Icc (0 : ℝ) 1, g x ∂μ_int =
      ∫ x in Ioo (0 : ℝ) 1, g x * kimuraInteriorDensity η β f₀ t x := by
    have hae_m : AEMeasurable (fun x ↦ ENNReal.ofReal (kimuraInteriorDensity η β f₀ t x))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((hρ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable.ennreal_ofReal
    rw [show μ_int.restrict (Icc (0 : ℝ) 1) = μ_int by
      rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_right.2 Ioo_subset_Icc_self] ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hae_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (kimuraInteriorDensity_nonneg η β f₀ ht (Ioo_subset_Icc_self hx)),
      mul_comm]
  have hI_0 : ∫ x in Icc (0 : ℝ) 1, g x ∂μ_0 = g 0 * kimuraLeftAtom η β f₀ t := by
    rw [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac g 0 (Icc (0 : ℝ) 1)]
    simp only [left_mem_Icc.2 zero_le_one, ↓reduceIte,
      ENNReal.toReal_ofReal (kimuraLeftAtom_nonneg η β f₀ ht.le), smul_eq_mul, mul_comm]
  have hI_1 : ∫ x in Icc (0 : ℝ) 1, g x ∂μ_1 = g 1 * kimuraRightAtom η β f₀ t := by
    rw [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac g 1 (Icc (0 : ℝ) 1)]
    simp only [right_mem_Icc.2 zero_le_one, ↓reduceIte,
      ENNReal.toReal_ofReal (kimuraRightAtom_nonneg η β f₀ ht.le), smul_eq_mul, mul_comm]
  rw [hI_int, hI_0, hI_1]

/-! ### Conservation laws, narrow continuity, weak PDE satisfaction, and asymptotics -/

/-- Exact total-mass conservation `f t Set.univ = f₀ Set.univ` for all $t \ge 0$. -/
theorem kimuraWeakTrajectory_univ (η β : ℝ) {f₀ : Measure ℝ} [IsFiniteMeasure f₀]
    (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    kimuraWeakTrajectory η β f₀ t Set.univ = f₀ Set.univ := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  have hfin_t := isFiniteMeasure_kimuraWeakTrajectory η β f₀ ht
  have hsupp_t := kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht
  have hcons : ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂(kimuraWeakTrajectory η β f₀ t) =
      ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂f₀ := by
    rw [integral_kimuraWeakTrajectory η β f₀ htpos continuousOn_const,
      kimuraLeftAtom_of_pos η β f₀ htpos, kimuraRightAtom_of_pos η β f₀ htpos]
    dsimp only [kimuraLeftAtomPos, kimuraRightAtomPos]
    have hρ_cont : ContinuousOn (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
      (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨htpos, hx⟩)
    have hθ_cont : ContinuousOn (kimuraFixationProb η β) (Icc (0 : ℝ) 1) :=
      (contDiff_kimuraFixationProb η β).continuous.continuousOn
    have h1 : ∫ x in Icc (0 : ℝ) 1, (1 - kimuraFixationProb η β x) ∂f₀ =
        (∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂f₀) -
          ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂f₀ :=
      integral_sub (integrableOn_const (by simp)) (hθ_cont.integrableOn_Icc (μ := f₀))
    have h2 : ∫ x in Ioo (0 : ℝ) 1,
          (1 - kimuraFixationProb η β x) * kimuraInteriorDensity η β f₀ t x =
        (∫ x in Ioo (0 : ℝ) 1, kimuraInteriorDensity η β f₀ t x) -
          ∫ x in Ioo (0 : ℝ) 1, kimuraFixationProb η β x * kimuraInteriorDensity η β f₀ t x := by
      have hsub_int := integral_sub
        ((hρ_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
        (((hθ_cont.mul hρ_cont).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub_int; rw [← hsub_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [h1, h2]; simp only [one_mul]; ring
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    measureReal_def, measureReal_def] at hcons
  have hu_t : kimuraWeakTrajectory η β f₀ t (Icc (0 : ℝ) 1) =
      kimuraWeakTrajectory η β f₀ t Set.univ := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) (restrict_Icc_eq_self_of_compl_zero hsupp_t)
    simpa [Measure.restrict_apply_univ] using h
  have hu_0 : f₀ (Icc (0 : ℝ) 1) = f₀ Set.univ := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
      (restrict_Icc_eq_self_of_compl_zero hf₀_supp)
    simpa [Measure.restrict_apply_univ] using h
  rw [hu_t, hu_0] at hcons
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hcons

/-- Exact conservation of $\int \theta_{\eta,\beta}\,df(t) = \int \theta_{\eta,\beta}\,df_0$
for all $t \ge 0$. -/
theorem integral_kimuraFixationProb_kimuraWeakTrajectory (η β : ℝ) {f₀ : Measure ℝ}
    [IsFiniteMeasure f₀] (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, kimuraFixationProb η β x ∂(kimuraWeakTrajectory η β f₀ t) =
      ∫ x, kimuraFixationProb η β x ∂f₀ := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  have hsupp_t := kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht
  have hL : ∫ x, kimuraFixationProb η β x ∂(kimuraWeakTrajectory η β f₀ t) =
      ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂(kimuraWeakTrajectory η β f₀ t) := by
    conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_t]
  have hR : ∫ x, kimuraFixationProb η β x ∂f₀ =
      ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂f₀ := by
    conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hf₀_supp]
  rw [hL, hR,
    integral_kimuraWeakTrajectory η β f₀ htpos
      (contDiff_kimuraFixationProb η β).continuous.continuousOn,
    kimuraFixationProb_zero, kimuraFixationProb_one, zero_mul, one_mul, add_zero,
    kimuraRightAtom_of_pos η β f₀ htpos]
  dsimp only [kimuraRightAtomPos]; ring

private lemma setIntegral_Icc_eq_Ioo_of_vanish {μ : Measure ℝ}
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫ x in Icc (0 : ℝ) 1, g x ∂μ = ∫ x in Ioo (0 : ℝ) 1, g x ∂μ := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioo]
  congr 1; ext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp [indicator_of_mem hx, indicator_of_mem (Ioo_subset_Icc_self hx)]
  · by_cases hxI : x ∈ Icc (0 : ℝ) 1
    · rcases eq_or_lt_of_le hxI.1 with rfl | hx0
      · simp [hg0]
      · rcases eq_or_lt_of_le hxI.2 with rfl | hx1
        · simp [hg1]
        · exact absurd ⟨hx0, hx1⟩ hx
    · simp [indicator_of_notMem hx, indicator_of_notMem hxI]

/-- Narrow continuity on $[0, \infty)$ of `kimuraWeakTrajectory η β f₀` against every continuous
function $\psi \colon \mathbb{R} \to \mathbb{R}$. -/
theorem continuousOn_integral_kimuraWeakTrajectory (η β : ℝ) {f₀ : Measure ℝ}
    [IsFiniteMeasure f₀] (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ContinuousOn (fun t ↦ ∫ x, ψ x ∂(kimuraWeakTrajectory η β f₀ t)) (Ici 0) := by
  have hθ_cont : ContinuousOn (kimuraFixationProb η β) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraFixationProb η β).continuous.continuousOn
  let g : ℝ → ℝ := fun x ↦ ψ x - (ψ 0 + (ψ 1 - ψ 0) * kimuraFixationProb η β x)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    hψ.continuousOn.sub (continuousOn_const.add (continuousOn_const.mul hθ_cont))
  have hmass : ∀ t ≥ 0, (kimuraWeakTrajectory η β f₀ t (Icc (0 : ℝ) 1)).toReal =
      (f₀ Set.univ).toReal := fun t ht ↦ by
    have hsupp_t := kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht
    have hu_t : kimuraWeakTrajectory η β f₀ t (Icc (0 : ℝ) 1) =
        kimuraWeakTrajectory η β f₀ t Set.univ := by
      have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
        (restrict_Icc_eq_self_of_compl_zero hsupp_t)
      simpa [Measure.restrict_apply_univ] using h
    rw [hu_t, kimuraWeakTrajectory_univ η β hf₀_supp ht]
  have hsplit : ∀ t ∈ Ici (0 : ℝ), ∫ x, ψ x ∂(kimuraWeakTrajectory η β f₀ t) =
      (∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t)) +
        (ψ 0 * (f₀ Set.univ).toReal +
          (ψ 1 - ψ 0) * ∫ x, kimuraFixationProb η β x ∂f₀) := by
    intro t ht
    have hfin_t := isFiniteMeasure_kimuraWeakTrajectory η β f₀ ht
    have hsupp_t := kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht
    have hint_eq : ∫ x, ψ x ∂(kimuraWeakTrajectory η β f₀ t) =
        ∫ x in Icc (0 : ℝ) 1, ψ x ∂(kimuraWeakTrajectory η β f₀ t) := by
      conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_t]
    rw [hint_eq]
    have hint_θ := hθ_cont.integrableOn_Icc (μ := kimuraWeakTrajectory η β f₀ t)
    have hint_aff : IntegrableOn (fun x ↦ ψ 0 + (ψ 1 - ψ 0) * kimuraFixationProb η β x)
        (Icc (0 : ℝ) 1) (kimuraWeakTrajectory η β f₀ t) :=
      (integrableOn_const (C := ψ 0) (by simp)).add (hint_θ.const_mul (ψ 1 - ψ 0))
    have hsum : ∫ x in Icc (0 : ℝ) 1, ψ x ∂(kimuraWeakTrajectory η β f₀ t) =
        (∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t)) +
        ∫ x in Icc (0 : ℝ) 1, (ψ 0 + (ψ 1 - ψ 0) * kimuraFixationProb η β x)
          ∂(kimuraWeakTrajectory η β f₀ t) := by
      calc ∫ x in Icc (0 : ℝ) 1, ψ x ∂(kimuraWeakTrajectory η β f₀ t)
          = ∫ x in Icc (0 : ℝ) 1, (g x + (ψ 0 + (ψ 1 - ψ 0) * kimuraFixationProb η β x))
              ∂(kimuraWeakTrajectory η β f₀ t) :=
            setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [g]; ring
        _ = _ := integral_add (hg_cont.integrableOn_Icc (μ := kimuraWeakTrajectory η β f₀ t))
            hint_aff
    have hθ_eq : ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x
          ∂(kimuraWeakTrajectory η β f₀ t) = ∫ x, kimuraFixationProb η β x ∂f₀ := by
      have h1 : ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x
            ∂(kimuraWeakTrajectory η β f₀ t) =
          ∫ x, kimuraFixationProb η β x ∂(kimuraWeakTrajectory η β f₀ t) := by
        conv_rhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_t]
      rw [h1, integral_kimuraFixationProb_kimuraWeakTrajectory η β hf₀_supp ht]
    rw [hsum, integral_add (integrableOn_const (C := ψ 0) (by simp))
        (hint_θ.const_mul (ψ 1 - ψ 0)),
      integral_const_mul, hθ_eq, setIntegral_const, smul_eq_mul,
      measureReal_def, hmass t ht, mul_comm (f₀ Set.univ).toReal]
  suffices hg_c : ContinuousOn
      (fun t ↦ ∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t)) (Ici 0) by
    exact (hg_c.add continuousOn_const).congr hsplit
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set M₀ := (f₀ Set.univ).toReal + 1; have hM₀ : 0 < M₀ := by positivity
  obtain ⟨φ, hφ_sc, hφ_near⟩ := exists_smoothCompactIoo_near hg_cont
    (by simp [g, kimuraFixationProb_zero])
    (by simp [g, kimuraFixationProb_one]) (ε := ε / (4 * M₀)) (by positivity)
  have happrox_t : ∀ t ≥ 0,
      |(∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t)) -
        (∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t))| ≤ ε / 4 := by
    intro t ht
    have hfin_t := isFiniteMeasure_kimuraWeakTrajectory η β f₀ ht
    rw [← integral_sub (hg_cont.integrableOn_Icc (μ := kimuraWeakTrajectory η β f₀ t))
      (hφ_sc.1.continuous.continuousOn.integrableOn_Icc (μ := kimuraWeakTrajectory η β f₀ t))]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := kimuraWeakTrajectory η β f₀ t)
      (s := Icc (0 : ℝ) 1) (f := fun x ↦ g x - φ x) (C := ε / (4 * M₀))
      (hs := measure_lt_top _ _)
      (hC := fun x hx ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hφ_near x hx)
    rw [Real.norm_eq_abs, measureReal_def, hmass t ht] at h1
    calc _ ≤ ε / (4 * M₀) * (f₀ Set.univ).toReal := h1
      _ ≤ ε / (4 * M₀) * M₀ := by gcongr; dsimp only [M₀]; linarith
      _ = ε / 4 := by field_simp [hM₀.ne']
  have hφ_eq : ∀ t ≥ 0, ∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t) =
      ∫ x in Ioo (0 : ℝ) 1, kimuraBackwardSemigroup η β φ t x ∂f₀ := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [kimuraWeakTrajectory_zero, setIntegral_Icc_eq_Ioo_of_vanish
        (hφ_sc.eq_zero_of_notMem (by simp)) (hφ_sc.eq_zero_of_notMem (by simp))]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦
        (kimuraBackwardSemigroup_zero_of_compact η β hφ_sc (Ioo_subset_Icc_self hx)).symm
    · rw [integral_kimuraWeakTrajectory η β f₀ htpos hφ_sc.1.continuous.continuousOn,
        hφ_sc.eq_zero_of_notMem (by simp), hφ_sc.eq_zero_of_notMem (by simp),
        zero_mul, zero_mul, add_zero, add_zero]
      obtain ⟨xφ, _, hxφ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
        hφ_sc.1.continuous.continuousOn.norm
      exact integral_mul_kimuraInteriorDensity_eq_backward η β f₀ htpos
        hφ_sc.1.continuous.aestronglyMeasurable (norm_nonneg (φ xφ))
        (fun _ hx ↦ by simpa [Real.norm_eq_abs] using hxφ (Ioo_subset_Icc_self hx))
  have hcont_u : ContinuousOn (Function.uncurry (kimuraBackwardSemigroup η β φ))
      (Icc (0 : ℝ) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraBackwardSemigroup_of_compact η β hφ_sc).continuousOn.mono
      (Set.prod_mono (fun _ hs ↦ hs.1) Subset.rfl)
  obtain ⟨δ₁, hδ₁, hδ₁_u⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_u)
    (ε / (4 * M₀)) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun t ht hdist ↦ ?_⟩
  have ht_in : t ∈ Icc (0 : ℝ) (t₀ + 1) := by
    have h1 : |t - t₀| < 1 := by rw [← Real.dist_eq]; exact hdist.trans_le (min_le_right _ _)
    exact ⟨ht, by linarith [(abs_lt.1 h1).2]⟩
  have hφ_diff : |(∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t)) -
      (∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t₀))| ≤ ε / 4 := by
    have ht_int : IntegrableOn (fun x ↦ kimuraBackwardSemigroup η β φ t x) (Ioo 0 1) f₀ :=
      ((hcont_u.comp (continuousOn_const (c := t) |>.prodMk continuousOn_id)
        (fun _ hx ↦ ⟨ht_in, hx⟩)).integrableOn_Icc (μ := f₀)).mono_set Ioo_subset_Icc_self
    have ht₀_int : IntegrableOn (fun x ↦ kimuraBackwardSemigroup η β φ t₀ x) (Ioo 0 1) f₀ :=
      ((hcont_u.comp (continuousOn_const (c := t₀) |>.prodMk continuousOn_id)
        (fun _ hx ↦ ⟨⟨ht₀, by linarith⟩, hx⟩)).integrableOn_Icc (μ := f₀)).mono_set
        Ioo_subset_Icc_self
    rw [hφ_eq t ht, hφ_eq t₀ ht₀, ← integral_sub ht_int ht₀_int]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := f₀) (s := Ioo (0 : ℝ) 1)
      (f := fun x ↦ kimuraBackwardSemigroup η β φ t x - kimuraBackwardSemigroup η β φ t₀ x)
      (C := ε / (4 * M₀)) (hs := measure_lt_top f₀ _) fun x hx ↦ by
        have hd : dist (t, x) (t₀, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        have hu := hδ₁_u (t, x) ⟨ht_in, Ioo_subset_Icc_self hx⟩ (t₀, x)
          ⟨⟨ht₀, by linarith⟩, Ioo_subset_Icc_self hx⟩ hd
        rw [Real.dist_eq] at hu; exact hu.le
    rw [Real.norm_eq_abs, measureReal_def] at h1
    have hle_m : (f₀ (Ioo (0 : ℝ) 1)).toReal ≤ M₀ := by
      have hm := ENNReal.toReal_mono (measure_ne_top f₀ _)
        (measure_mono (subset_univ (Ioo (0 : ℝ) 1)))
      dsimp only [M₀]; linarith
    calc _ ≤ ε / (4 * M₀) * (f₀ (Ioo (0 : ℝ) 1)).toReal := h1
      _ ≤ ε / (4 * M₀) * M₀ := by gcongr
      _ = ε / 4 := by field_simp [hM₀.ne']
  rw [Real.dist_eq]
  have h0 := happrox_t t₀ ht₀; rw [abs_sub_comm] at h0
  have hA := abs_sub_le (∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t))
    (∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t))
    (∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t₀))
  have hB := abs_sub_le (∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t))
    (∫ x in Icc (0 : ℝ) 1, φ x ∂(kimuraWeakTrajectory η β f₀ t₀))
    (∫ x in Icc (0 : ℝ) 1, g x ∂(kimuraWeakTrajectory η β f₀ t₀))
  linarith [happrox_t t ht, hφ_diff, h0, hA, hB]

private lemma contDiff_partial_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (s, p.2)) p.1) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (s, p.2)) p.1) =
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ g) := funext fun p ↦ by
    have hhas := (hg.differentiable (by decide) p).hasFDerivAt
    have hp : HasFDerivAt (fun s : ℝ ↦ (s, p.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    simpa [Function.comp_def] using (hhas.comp p.1 hp).hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd

private lemma contDiff_partial_snd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) =
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ g) := funext fun p ↦ by
    have hhas := (hg.differentiable (by decide) p).hasFDerivAt
    have hp : HasFDerivAt (fun y : ℝ ↦ (p.1, y))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    simpa [Function.comp_def] using (hhas.comp p.2 hp).hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd

/-- Verification that `kimuraWeakTrajectory η β f₀` satisfies `IsKimuraWeakSolution`. -/
theorem isKimuraWeakSolution_kimuraWeakTrajectory (η β : ℝ) {f₀ : Measure ℝ}
    [IsFiniteMeasure f₀] (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0) :
    IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ (kimuraWeakTrajectory η β f₀) := by
  refine ⟨⟨‹IsFiniteMeasure f₀›, hf₀_supp⟩,
    fun t ht ↦ ⟨isFiniteMeasure_kimuraWeakTrajectory η β f₀ ht,
      kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht⟩,
    ⟨(f₀ Set.univ).toReal, (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
      rw [kimuraWeakTrajectory_univ η β hf₀_supp ht]⟩,
    fun g hg ↦ (continuousOn_integral_kimuraWeakTrajectory η β hf₀_supp hg).aestronglyMeasurable
      measurableSet_Ici, ?_⟩
  intro φ hφ hφc
  obtain ⟨R, hR_ball⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  set T : ℝ := max R 0 + 1
  have hT : 0 < T := by positivity
  have hvanish : ∀ s > R, ∀ x : ℝ, φ (s, x) = 0 := fun s hs x ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hb := hR_ball hm
    simp only [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Real.dist_eq, sub_zero] at hb
    have hlt : |s| < R := (le_max_left _ _).trans_lt hb
    linarith [le_abs_self s]
  have hzero_ge : ∀ s ≥ T, ∀ x : ℝ,
      φ (s, x) = 0 ∧ deriv (fun u ↦ φ (u, x)) s = 0 ∧
        kimuraBackwardOp (kimuraSelectionDrift η β) (fun y ↦ φ (s, y)) x = 0 := by
    intro s hs x
    have hsR : R < s := by dsimp [T] at hs; linarith [le_max_left R 0]
    have hev_t : (fun u ↦ φ (u, x)) =ᶠ[𝓝 s] 0 :=
      Filter.Eventually.mono (Ioi_mem_nhds hsR) fun u hu ↦ hvanish u hu x
    have hfun_y : (fun y ↦ φ (s, y)) = 0 := funext fun y ↦ hvanish s hsR y
    refine ⟨hvanish s hsR x, by simpa using hev_t.deriv_eq, ?_⟩
    simp [kimuraBackwardOp_apply, hfun_y]
  have hcont_param : ∀ {ψ : ℝ × ℝ → ℝ}, Continuous ψ →
      ContinuousOn (fun s ↦ ∫ x, ψ (s, x) ∂(kimuraWeakTrajectory η β f₀ s)) (Ici 0) := by
    intro ψ hψ s₀ hs₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    set M₀ := (f₀ Set.univ).toReal + 1; have hM₀ : 0 < M₀ := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_u⟩ := Metric.uniformContinuousOn_iff.1
      (((isCompact_Icc (a := (0 : ℝ)) (b := s₀ + 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hψ.continuousOn)
      (ε / (2 * M₀)) (by positivity)
    have hψ_s₀ : Continuous (fun x ↦ ψ (s₀, x)) :=
      hψ.comp (continuous_const.prodMk continuous_id)
    obtain ⟨δ₂, hδ₂, hδ₂_n⟩ := Metric.continuousWithinAt_iff.1
      ((continuousOn_integral_kimuraWeakTrajectory η β hf₀_supp hψ_s₀) s₀ hs₀) (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) zero_lt_one, fun s hs hdist ↦ ?_⟩
    have hs_in : s ∈ Icc (0 : ℝ) (s₀ + 1) := by
      have h1 : |s - s₀| < 1 := by rw [← Real.dist_eq]; exact hdist.trans_le (min_le_right _ _)
      exact ⟨hs, by linarith [(abs_lt.1 h1).2]⟩
    have hfin_s := isFiniteMeasure_kimuraWeakTrajectory η β f₀ hs
    have hsupp_s := kimuraWeakTrajectory_compl_Icc η β hf₀_supp hs
    have hψ_s : Continuous (fun x ↦ ψ (s, x)) :=
      hψ.comp (continuous_const.prodMk continuous_id)
    have h1 : |(∫ x, ψ (s, x) ∂(kimuraWeakTrajectory η β f₀ s)) -
        (∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s))| ≤ ε / 2 := by
      have hL1 : ∫ x, ψ (s, x) ∂(kimuraWeakTrajectory η β f₀ s) =
          ∫ x in Icc (0 : ℝ) 1, ψ (s, x) ∂(kimuraWeakTrajectory η β f₀ s) := by
        conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_s]
      have hL2 : ∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s) =
          ∫ x in Icc (0 : ℝ) 1, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s) := by
        conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_s]
      rw [hL1, hL2, ← integral_sub hψ_s.continuousOn.integrableOn_Icc
        hψ_s₀.continuousOn.integrableOn_Icc]
      have hb := norm_setIntegral_le_of_norm_le_const (μ := kimuraWeakTrajectory η β f₀ s)
        (s := Icc (0 : ℝ) 1) (f := fun x ↦ ψ (s, x) - ψ (s₀, x)) (C := ε / (2 * M₀))
        (hs := measure_lt_top _ _) fun x hx ↦ by
          have hd : dist (s, x) (s₀, x) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have hu := hδ₁_u (s, x) ⟨hs_in, hx⟩ (s₀, x) ⟨⟨hs₀, by linarith⟩, hx⟩ hd
          rw [Real.dist_eq] at hu; exact hu.le
      have hm_eq : (kimuraWeakTrajectory η β f₀ s (Icc (0 : ℝ) 1)).toReal =
          (f₀ Set.univ).toReal := by
        have hu_s : kimuraWeakTrajectory η β f₀ s (Icc (0 : ℝ) 1) =
            kimuraWeakTrajectory η β f₀ s Set.univ := by
          have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
            (restrict_Icc_eq_self_of_compl_zero hsupp_s)
          simpa [Measure.restrict_apply_univ] using h
        rw [hu_s, kimuraWeakTrajectory_univ η β hf₀_supp hs]
      rw [Real.norm_eq_abs, measureReal_def, hm_eq] at hb
      calc _ ≤ ε / (2 * M₀) * (f₀ Set.univ).toReal := hb
        _ ≤ ε / (2 * M₀) * M₀ := by gcongr; dsimp only [M₀]; linarith
        _ = ε / 2 := by field_simp [hM₀.ne']
    have h2 : |(∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s)) -
        (∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s₀))| < ε / 2 := by
      rw [← Real.dist_eq]
      exact hδ₂_n hs (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq]
    have htri := abs_sub_le (∫ x, ψ (s, x) ∂(kimuraWeakTrajectory η β f₀ s))
      (∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s))
      (∫ x, ψ (s₀, x) ∂(kimuraWeakTrajectory η β f₀ s₀))
    linarith
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let Kφ : ℝ × ℝ → ℝ := fun p ↦
    kimuraBackwardOp (kimuraSelectionDrift η β) (fun y ↦ φ (p.1, y)) p.2
  have hφt_cont : Continuous φt := (contDiff_partial_fst hφ).continuous
  have hKφ_cont : Continuous Kφ := by
    have h1 := contDiff_partial_snd hφ
    have h2 := contDiff_partial_snd h1
    have hcd : ContDiff ℝ ∞ Kφ := by
      refine ((contDiff_kimuraDiffCoeff.comp contDiff_snd).mul h2).add
        (((contDiff_kimuraSelectionDrift η β).comp contDiff_snd).mul h1)
    exact hcd.continuous
  let G : ℝ → ℝ := fun s ↦ ∫ x, φ (s, x) ∂(kimuraWeakTrajectory η β f₀ s)
  let I : ℝ → ℝ := fun s ↦ ∫ x, φt (s, x) ∂(kimuraWeakTrajectory η β f₀ s)
  let J : ℝ → ℝ := fun s ↦ ∫ x, Kφ (s, x) ∂(kimuraWeakTrajectory η β f₀ s)
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) T) :=
    (hcont_param hφ.continuous).mono Icc_subset_Ici_self
  have hI_cont : ContinuousOn I (Ici (0 : ℝ)) := hcont_param hφt_cont
  have hJ_cont : ContinuousOn J (Ici (0 : ℝ)) := hcont_param hKφ_cont
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (I s + J s) s := by
    intro s hs
    have hG_ev : G =ᶠ[𝓝 s] fun r ↦
        (∫ x in Ioo (0 : ℝ) 1, φ (r, x) * kimuraInteriorDensity η β f₀ r x) +
          φ (r, 0) * kimuraLeftAtomPos η β f₀ r + φ (r, 1) * kimuraRightAtomPos η β f₀ r := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hsupp_r := kimuraWeakTrajectory_compl_Icc η β hf₀_supp hr.1.le
      have hφ_r : Continuous (fun x ↦ φ (r, x)) :=
        hφ.continuous.comp (continuous_const.prodMk continuous_id)
      dsimp only [G]
      have hGr : ∫ x, φ (r, x) ∂(kimuraWeakTrajectory η β f₀ r) =
          ∫ x in Icc (0 : ℝ) 1, φ (r, x) ∂(kimuraWeakTrajectory η β f₀ r) := by
        conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_r]
      rw [hGr, integral_kimuraWeakTrajectory η β f₀ hr.1 hφ_r.continuousOn,
        kimuraLeftAtom_of_pos η β f₀ hr.1, kimuraRightAtom_of_pos η β f₀ hr.1]
    let δ : ℝ := s / 2; have hδ : 0 < δ := half_pos hs.1
    have hdt_ρ : ContinuousOn (fun p : ℝ × ℝ ↦
        deriv (fun r ↦ kimuraInteriorDensity η β f₀ r p.2) p.1)
        (Icc δ T ×ˢ Icc (0 : ℝ) 1) := by
      have hfd := (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn_fderivWithin
        (isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hfd.mono (Set.prod_mono (fun (r : ℝ) (hr : r ∈ Icc δ T) ↦ hδ.trans_le hr.1)
          Subset.rfl))).congr fun ⟨r, x⟩ ⟨hr, hx⟩ ↦ ?_
      have hrpos : 0 < r := hδ.trans_le hr.1
      have hhas : HasFDerivWithinAt (Function.uncurry (kimuraInteriorDensity η β f₀))
          (fderivWithin ℝ (Function.uncurry (kimuraInteriorDensity η β f₀))
            (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (r, x))
          (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (r, x) :=
        ((contDiffOn_kimuraInteriorDensity η β f₀).differentiableOn (by decide)
          (r, x) ⟨hrpos, hx⟩).hasFDerivWithinAt
      have hp : HasFDerivWithinAt (fun u : ℝ ↦ (u, x))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) (Ioi (0 : ℝ)) r :=
        (hasFDerivWithinAt_id r (Ioi (0 : ℝ))).prodMk (hasFDerivWithinAt_const x r (Ioi (0 : ℝ)))
      have hcomp := HasFDerivWithinAt.comp (f := fun u : ℝ ↦ (u, x))
        (t := Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) r hhas hp (fun _ hu ↦ ⟨hu, hx⟩)
      simpa [Function.comp_def] using (hcomp.hasFDerivAt (Ioi_mem_nhds hrpos)).hasDerivAt.deriv
    have hρ_rect := (contDiffOn_kimuraInteriorDensity η β f₀).continuousOn.mono
      (Set.prod_mono (fun _ (hr : _ ∈ Icc δ T) ↦ hδ.trans_le hr.1) Subset.rfl)
    have hF'_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ φt p * kimuraInteriorDensity η β f₀ p.1 p.2 +
          φ p * deriv (fun r ↦ kimuraInteriorDensity η β f₀ r p.2) p.1)
        (Icc δ T ×ˢ Icc (0 : ℝ) 1) :=
      (hφt_cont.continuousOn.mul hρ_rect).add (hφ.continuous.continuousOn.mul hdt_ρ)
    have hKm_ne : (Icc δ T ×ˢ Icc (0 : ℝ) 1).Nonempty :=
      ⟨(s, 0), ⟨by dsimp [δ]; linarith [hs.1], hs.2.le⟩, left_mem_Icc.2 zero_le_one⟩
    obtain ⟨pm, _, hpm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hKm_ne hF'_cont.norm
    set B := ‖φt pm * kimuraInteriorDensity η β f₀ pm.1 pm.2 +
      φ pm * deriv (fun r ↦ kimuraInteriorDensity η β f₀ r pm.2) pm.1‖ + 1
    have hnhds : Ioo δ T ∈ 𝓝 s := Ioo_mem_nhds (by dsimp [δ]; linarith [hs.1]) hs.2
    have hρs_cd : ContDiffOn ℝ ∞ (kimuraInteriorDensity η β f₀ s) (Icc (0 : ℝ) 1) :=
      (contDiffOn_kimuraInteriorDensity η β f₀).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hs.1, hx⟩)
    have hφs_cd : ContDiff ℝ ∞ (fun x ↦ φ (s, x)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo 0 1))
      (s := Ioo δ T) (F := fun r x ↦ φ (r, x) * kimuraInteriorDensity η β f₀ r x)
      (F' := fun r x ↦ φt (r, x) * kimuraInteriorDensity η β f₀ r x +
        φ (r, x) * deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) r)
      (bound := fun _ ↦ B) (x₀ := s) hnhds
      (Filter.Eventually.mono hnhds fun _ hr ↦
        (((hφ.continuous.continuousOn.mul hρ_rect).comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hy ↦ ⟨Ioo_subset_Icc_self hr, hy⟩)).mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo)
      (((hφs_cd.continuous.continuousOn.mul hρs_cd.continuousOn).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self)
      (((hF'_cont.comp (continuousOn_const (c := s) |>.prodMk continuousOn_id)
        (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) ↦
          ⟨⟨by dsimp [δ]; linarith [hs.1], hs.2.le⟩, hy⟩)).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx r hr ↦ by
        have h1 : ‖φt (r, x) * kimuraInteriorDensity η β f₀ r x +
              φ (r, x) * deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) r‖ ≤
            ‖φt pm * kimuraInteriorDensity η β f₀ pm.1 pm.2 +
              φ pm * deriv (fun r ↦ kimuraInteriorDensity η β f₀ r pm.2) pm.1‖ :=
          @hpm (r, x) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hx⟩
        linarith)
      (integrableOn_const (by simp))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx r hr ↦ by
        have hφ_r : HasDerivAt (fun u ↦ φ (u, x)) (φt (r, x)) r :=
          ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) r).hasDerivAt
        have hcd_r : ContDiffOn ℝ ∞ (fun u ↦ kimuraInteriorDensity η β f₀ u x) (Ioi 0) :=
          (contDiffOn_kimuraInteriorDensity η β f₀).comp
            (contDiffOn_id.prodMk contDiffOn_const) (fun _ hu ↦ ⟨hu, Ioo_subset_Icc_self hx⟩)
        have hρ_r := ((hcd_r.differentiableOn (by decide) r (hδ.trans hr.1)).differentiableAt
          (Ioi_mem_nhds (hδ.trans hr.1))).hasDerivAt
        exact hφ_r.fun_mul hρ_r)).2
    obtain ⟨hda, hdb⟩ := hasDerivAt_kimuraBoundary η β f₀ hs.1
    have hd_φ0 : HasDerivAt (fun r ↦ φ (r, 0)) (φt (s, 0)) s :=
      ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) s).hasDerivAt
    have hd_φ1 : HasDerivAt (fun r ↦ φ (r, 1)) (φt (s, 1)) s :=
      ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) s).hasDerivAt
    have hd_sum := (hd_int.fun_add (hd_φ0.fun_mul hda)).fun_add (hd_φ1.fun_mul hdb)
    refine (hd_sum.congr_of_eventuallyEq hG_ev).congr_deriv ?_
    have hsplit_int : ∫ x in Ioo (0 : ℝ) 1,
          (φt (s, x) * kimuraInteriorDensity η β f₀ s x +
            φ (s, x) * deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) s) =
        (∫ x in Ioo (0 : ℝ) 1, φt (s, x) * kimuraInteriorDensity η β f₀ s x) -
          ∫ x in (0 : ℝ)..1,
            φ (s, x) * kimuraForwardOp (kimuraSelectionDrift η β)
              (kimuraInteriorDensity η β f₀ s) x := by
      have hint1 : IntegrableOn (fun x ↦ φt (s, x) * kimuraInteriorDensity η β f₀ s x)
          (Ioo (0 : ℝ) 1) :=
        (((hφt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          hρs_cd.continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hint2 : IntegrableOn
          (fun x ↦ φ (s, x) * deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) s)
          (Ioo (0 : ℝ) 1) :=
        ((hφs_cd.continuous.continuousOn.mul (hdt_ρ.comp
          (continuousOn_const (c := s) |>.prodMk continuousOn_id)
          (fun _ hx ↦ ⟨⟨by dsimp [δ]; linarith [hs.1], hs.2.le⟩, hx⟩))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [integral_add hint1 hint2, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, sub_eq_add_neg, ← integral_neg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hpde := deriv_kimuraInteriorDensity_add_kimuraForwardOp_eq_zero η β f₀ hs.1 hx
      have hneg : deriv (fun u ↦ kimuraInteriorDensity η β f₀ u x) s =
          -kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ s) x := by
        linarith
      rw [hneg]; ring
    have hibp := integral_kimuraBackwardOpWithin_mul_eq η β hφs_cd.contDiffOn hρs_cd
    have hK_int : ∫ x in (0 : ℝ)..1,
          kimuraBackwardOpWithin η β (fun y ↦ φ (s, y)) x * kimuraInteriorDensity η β f₀ s x =
        ∫ x in Ioo (0 : ℝ) 1, Kφ (s, x) * kimuraInteriorDensity η β f₀ s x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [kimuraBackwardOpWithin_eq_on_Ioo η β _ hx]
    have hsupp_s := kimuraWeakTrajectory_compl_Icc η β hf₀_supp hs.1.le
    have hφt_s : Continuous (fun x ↦ φt (s, x)) :=
      hφt_cont.comp (continuous_const.prodMk continuous_id)
    have hKφ_s : Continuous (fun x ↦ Kφ (s, x)) :=
      hKφ_cont.comp (continuous_const.prodMk continuous_id)
    have hIs : I s = (∫ x in Ioo (0 : ℝ) 1, φt (s, x) * kimuraInteriorDensity η β f₀ s x) +
        φt (s, 0) * kimuraLeftAtomPos η β f₀ s + φt (s, 1) * kimuraRightAtomPos η β f₀ s := by
      dsimp only [I]
      have h1 : ∫ x, φt (s, x) ∂(kimuraWeakTrajectory η β f₀ s) =
          ∫ x in Icc (0 : ℝ) 1, φt (s, x) ∂(kimuraWeakTrajectory η β f₀ s) := by
        conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_s]
      rw [h1, integral_kimuraWeakTrajectory η β f₀ hs.1 hφt_s.continuousOn,
        kimuraLeftAtom_of_pos η β f₀ hs.1, kimuraRightAtom_of_pos η β f₀ hs.1]
    have hJs : J s = ∫ x in Ioo (0 : ℝ) 1, Kφ (s, x) * kimuraInteriorDensity η β f₀ s x := by
      dsimp only [J]
      have h1 : ∫ x, Kφ (s, x) ∂(kimuraWeakTrajectory η β f₀ s) =
          ∫ x in Icc (0 : ℝ) 1, Kφ (s, x) ∂(kimuraWeakTrajectory η β f₀ s) := by
        conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hsupp_s]
      rw [h1, integral_kimuraWeakTrajectory η β f₀ hs.1 hKφ_s.continuousOn]
      have hK0 : Kφ (s, 0) = 0 := by simp [Kφ, kimuraBackwardOp_apply]
      have hK1 : Kφ (s, 1) = 0 := by simp [Kφ, kimuraBackwardOp_apply]
      rw [hK0, hK1]; ring
    rw [hsplit_int, hIs, hJs, ← hK_int, hibp]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hG_cont hG_deriv
    (((hI_cont.mono Icc_subset_Ici_self).add
      (hJ_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hT.le)
  have hsplit_IJ := intervalIntegral.integral_add
    ((hI_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT.le)
    ((hJ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT.le)
  have hGT : G T = 0 := by
    dsimp only [G]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ (hzero_ge T le_rfl x).1)
  have hG0 : G 0 = ∫ x, φ (0, x) ∂f₀ := by simp [G]
  have hI_eq : ∫ s in Ici (0 : ℝ), I s = ∫ s in (0 : ℝ)..T, I s := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ioc]
    have hcongr : (Ici (0 : ℝ)).indicator I =ᵐ[volume] (Ioc (0 : ℝ) T).indicator I := by
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff]
      filter_upwards [hne0] with s hs0
      by_cases hsI : s ∈ Ici (0 : ℝ)
      · by_cases hsT : s ≤ T
        · have hmem : s ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hsI (Ne.symm hs0), hsT⟩
          rw [indicator_of_mem hsI, indicator_of_mem hmem]
        · have hnot : s ∉ Ioc (0 : ℝ) T := fun hm ↦ hsT hm.2
          have hIs0 : I s = 0 := integral_eq_zero_of_ae
            (ae_of_all _ fun x ↦ (hzero_ge s (le_of_not_ge hsT) x).2.1)
          rw [indicator_of_mem hsI, indicator_of_notMem hnot, hIs0]
      · have hnot : s ∉ Ioc (0 : ℝ) T := fun hm ↦ hsI hm.1.le
        rw [indicator_of_notMem hsI, indicator_of_notMem hnot]
    exact integral_congr_ae hcongr
  have hJ_eq : ∫ s in Ici (0 : ℝ), J s = ∫ s in (0 : ℝ)..T, J s := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ioc]
    have hcongr : (Ici (0 : ℝ)).indicator J =ᵐ[volume] (Ioc (0 : ℝ) T).indicator J := by
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff]
      filter_upwards [hne0] with s hs0
      by_cases hsI : s ∈ Ici (0 : ℝ)
      · by_cases hsT : s ≤ T
        · have hmem : s ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hsI (Ne.symm hs0), hsT⟩
          rw [indicator_of_mem hsI, indicator_of_mem hmem]
        · have hnot : s ∉ Ioc (0 : ℝ) T := fun hm ↦ hsT hm.2
          have hJs0 : J s = 0 := integral_eq_zero_of_ae
            (ae_of_all _ fun x ↦ (hzero_ge s (le_of_not_ge hsT) x).2.2)
          rw [indicator_of_mem hsI, indicator_of_notMem hnot, hJs0]
      · have hnot : s ∉ Ioc (0 : ℝ) T := fun hm ↦ hsI hm.1.le
        rw [indicator_of_notMem hsI, indicator_of_notMem hnot]
    exact integral_congr_ae hcongr
  change -∫ t in Ici (0 : ℝ), I t = (∫ t in Ici (0 : ℝ), J t) + ∫ x, φ (0, x) ∂f₀
  linarith [hftc, hsplit_IJ, hGT, hG0, hI_eq, hJ_eq]

/-- Exponential convergence of `kimuraInteriorDensity`, `kimuraLeftAtom`, and `kimuraRightAtom`
at rate $\lambda_0 = \text{kimuraEigenval}\;\eta\;\beta\;0 > 0$ on $[1, \infty)$, together with
their `atTop` limits. -/
theorem kimuraWeakTrajectory_exponential_decay (η β : ℝ) {f₀ : Measure ℝ} [IsFiniteMeasure f₀]
    (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0) :
    Tendsto (fun t ↦ sSup ((fun x ↦ kimuraInteriorDensity η β f₀ t x) '' Icc 0 1)) atTop (𝓝 0) ∧
    Tendsto (kimuraLeftAtom η β f₀) atTop (𝓝 (∫ x, (1 - kimuraFixationProb η β x) ∂f₀)) ∧
    Tendsto (kimuraRightAtom η β f₀) atTop (𝓝 (∫ x, kimuraFixationProb η β x ∂f₀)) ∧
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
      (∀ x ∈ Icc (0 : ℝ) 1, kimuraInteriorDensity η β f₀ t x ≤ C * Real.exp (-lam * t)) ∧
      |kimuraLeftAtom η β f₀ t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤
        C * Real.exp (-lam * t) ∧
      |kimuraRightAtom η β f₀ t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤
        C * Real.exp (-lam * t) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_abs_kimuraInteriorDensity_le_exp η β f₀
  set C := C₀ + 1
  have hC_pos : 0 < C := by linarith
  set lam := kimuraEigenval η β 0
  have hlam_pos : 0 < lam := kimuraEigenval_pos η β 0
  have hbounds : ∀ t : ℝ, 1 ≤ t →
      (∀ x ∈ Icc (0 : ℝ) 1, kimuraInteriorDensity η β f₀ t x ≤ C * Real.exp (-lam * t)) ∧
      |kimuraLeftAtom η β f₀ t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤
        C * Real.exp (-lam * t) ∧
      |kimuraRightAtom η β f₀ t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤
        C * Real.exp (-lam * t) := by
    intro t ht1
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hr_le : ∀ x ∈ Icc (0 : ℝ) 1,
        kimuraInteriorDensity η β f₀ t x ≤ C * Real.exp (-lam * t) := fun x hx ↦
      (le_abs_self _).trans ((hC₀ ht1 hx).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le))
    have ha_le : |kimuraLeftAtom η β f₀ t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤
        C * Real.exp (-lam * t) := by
      rw [kimuraLeftAtom_of_pos η β f₀ ht_pos]
      dsimp only [kimuraLeftAtomPos]
      rw [restrict_Icc_eq_self_of_compl_zero hf₀_supp, sub_sub_cancel_left, abs_neg]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
        (f := fun x ↦ (1 - kimuraFixationProb η β x) * kimuraInteriorDensity η β f₀ t x)
        (C := C * Real.exp (-lam * t)) (hs := by simp [Real.volume_Ioo]) fun x hx ↦ by
          have hxI := Ioo_subset_Icc_self hx
          have hθI := kimuraFixationProb_mem_Icc η β hxI
          have hr_nn := kimuraInteriorDensity_nonneg η β f₀ ht_pos hxI
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hθI.2), abs_of_nonneg hr_nn]
          calc (1 - kimuraFixationProb η β x) * kimuraInteriorDensity η β f₀ t x
              ≤ 1 * (C * Real.exp (-lam * t)) :=
                mul_le_mul (by linarith [hθI.1]) (hr_le x hxI) hr_nn zero_le_one
            _ = C * Real.exp (-lam * t) := one_mul _
      rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo] at h1
      simpa using h1
    have hb_le : |kimuraRightAtom η β f₀ t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤
        C * Real.exp (-lam * t) := by
      rw [kimuraRightAtom_of_pos η β f₀ ht_pos]
      dsimp only [kimuraRightAtomPos]
      rw [restrict_Icc_eq_self_of_compl_zero hf₀_supp, sub_sub_cancel_left, abs_neg]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
        (f := fun x ↦ kimuraFixationProb η β x * kimuraInteriorDensity η β f₀ t x)
        (C := C * Real.exp (-lam * t)) (hs := by simp [Real.volume_Ioo]) fun x hx ↦ by
          have hxI := Ioo_subset_Icc_self hx
          have hθI := kimuraFixationProb_mem_Icc η β hxI
          have hr_nn := kimuraInteriorDensity_nonneg η β f₀ ht_pos hxI
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθI.1, abs_of_nonneg hr_nn]
          calc kimuraFixationProb η β x * kimuraInteriorDensity η β f₀ t x
              ≤ 1 * (C * Real.exp (-lam * t)) :=
                mul_le_mul hθI.2 (hr_le x hxI) hr_nn zero_le_one
            _ = C * Real.exp (-lam * t) := one_mul _
      rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioo] at h1
      simpa using h1
    exact ⟨hr_le, ha_le, hb_le⟩
  have hexp_zero : Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam_pos)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hsup_zero :
      Tendsto (fun t ↦ sSup ((fun x ↦ kimuraInteriorDensity η β f₀ t x) '' Icc 0 1))
        atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ ?_)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ ?_) hexp_zero
    · have hb_up : BddAbove ((fun x ↦ kimuraInteriorDensity η β f₀ t x) '' Icc 0 1) :=
        ⟨C * Real.exp (-lam * t), by rintro _ ⟨x, hx, rfl⟩; exact (hbounds t ht1).1 x hx⟩
      exact (kimuraInteriorDensity_nonneg η β f₀ (zero_lt_one.trans_le ht1)
        (left_mem_Icc.2 zero_le_one)).trans
        (le_csSup hb_up ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)
    · exact csSup_le ⟨kimuraInteriorDensity η β f₀ t 0, 0, left_mem_Icc.2 zero_le_one, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact (hbounds t ht1).1 x hx)
  have ha_tend : Tendsto (kimuraLeftAtom η β f₀) atTop
      (𝓝 (∫ x, (1 - kimuraFixationProb η β x) ∂f₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ by
        rw [Real.norm_eq_abs]; exact (hbounds t ht1).2.1) hexp_zero
  have hb_tend : Tendsto (kimuraRightAtom η β f₀) atTop
      (𝓝 (∫ x, kimuraFixationProb η β x ∂f₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ by
        rw [Real.norm_eq_abs]; exact (hbounds t ht1).2.2) hexp_zero
  exact ⟨hsup_zero, ha_tend, hb_tend, 1, zero_lt_one, C, hC_pos, lam, hlam_pos, hbounds⟩

end KimuraDrift
