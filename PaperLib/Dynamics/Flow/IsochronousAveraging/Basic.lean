module

public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Isochronous Averaging: Modulated Remainders, Variational Propagators, and Malkin's Map

Foundational calculus and operator theory for first-order averaging around isochronous families of
periodic trajectories on Banach spaces:

1. **Two-sided $C^2$ modulated remainder extension**: symmetrizing $\varepsilon^2 g(w, \varepsilon)$
   on $U \times [0, \varepsilon_0)$ into $P_2(w, \varepsilon) = \varepsilon^2 g(w, |\varepsilon|)$
   produces a $C^2$ map on the open strip $U \times (-\varepsilon_0, \varepsilon_0)$ that agrees
   with $\varepsilon^2 g(w, \varepsilon)$ for $\varepsilon \ge 0$, vanishes together with its first
   Fréchet derivative along $U \times \{0\}$, and preserves periodicity in time.
2. **Variational propagators and Malkin's first-order bifurcation map**: time-ordered left and
   right Dyson series defining the linearized propagator $\mathcal{M}(t)$ and its inverse
   $\mathcal{M}(t)^{-1}$, the monodromy defect $I - \mathcal{M}(T)^{-1}$ and its matrix blocks on
   $E_1 \times E_2$, variation of constants, the constant-generator exponential reduction
   $\mathcal{M}(t) = \exp(t \bullet A)$, and Malkin's bifurcation map in both product and
   full-dimensional forms (with canonical $E \times \mathrm{PUnit}$ compatibility).
3. **Monodromy defect block-zero identity and autonomous velocity degeneracy**: automatic vanishing
   of the upper-left monodromy defect block along an invariant $C^1$ graph when the upper-right
   block vanishes, the autonomous propagator cocycle relation, shift equivariance
   $\mathcal{F}(\phi_s(a)) = \mathcal{M}_a(s)\,\mathcal{F}(a)$, vanishing of
   $D\mathcal{F}(a)(v_0(a))$ at zeros of $\mathcal{F}$ on open isochronous domains, and concrete
   non-degenerate planar benchmark systems on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `PaperLib.Dynamics.modulatedQuadRemainder`,
  `PaperLib.Dynamics.contDiffOn_two_modulatedQuadRemainder`,
  `PaperLib.Dynamics.hasFDerivAt_modulatedQuadRemainder_zero_right`: symmetrized quadratic
  remainder extension and two-sided $C^2$ regularity across $\varepsilon = 0$.
- `PaperLib.Dynamics.variationalPropagator`, `PaperLib.Dynamics.variationalPropagatorInv`,
  `PaperLib.Dynamics.variationalPropagatorEquiv`: linearized variational propagator and its
  inverse.
- `PaperLib.Dynamics.hasDerivAt_variationalPropagator`,
  `PaperLib.Dynamics.eq_variationalPropagator_apply_add_integral`,
  `PaperLib.Dynamics.variationalPropagator_const_linear`: differential equation, variation of
  constants, and autonomous linear exponential reduction.
- `PaperLib.Dynamics.monodromyDefect`, `PaperLib.Dynamics.monodromyUpperRight`,
  `PaperLib.Dynamics.monodromyLowerRight`, `PaperLib.Dynamics.monodromyUpperLeft`: monodromy defect
  and its block operators on $E_1 \times E_2$.
- `PaperLib.Dynamics.malkinBifurcationMap`, `PaperLib.Dynamics.malkinFullBifurcationMap`,
  `PaperLib.Dynamics.malkinFullBifurcationMap_eq_malkinBifurcationMap_punit`: Malkin's first-order
  bifurcation map and its full-dimensional specialization.
- `PaperLib.Dynamics.monodromyUpperLeft_eq_zero`, `PaperLib.Dynamics.fst_comp_sub_symm_eq_zero`,
  `PaperLib.Dynamics.fst_comp_monodromyDefect_eq_zero`: automatic vanishing of the upper-left
  monodromy defect block and first-factor projection.
- `PaperLib.Dynamics.variationalPropagator_autonomous_cocycle`,
  `PaperLib.Dynamics.fderiv_flow_eq_variationalPropagator`,
  `PaperLib.Dynamics.malkinFullBifurcationMap_autonomous_shift`,
  `PaperLib.Dynamics.fderiv_malkinFullBifurcationMap_apply_velocity_eq_zero`: autonomous propagator
  cocycle, shift equivariance, and velocity degeneracy on open isochronous regions.
- `PaperLib.Dynamics.splitIsochronousBenchmark_spec`, `PaperLib.Dynamics.ccwPlanarHarmonicVec`,
  `PaperLib.Dynamics.ccwPlanarHarmonicFlow`,
  `PaperLib.Dynamics.stuartLandau_autonomous_degeneracy_spec`:
  concrete non-degenerate planar benchmark witnesses on $\mathbb{R} \times \mathbb{R}$.

## References

* Clara Cufí-Cabré, Jaume Llibre, *Limit cycles of linear vector fields on $(\mathbb{S}^2)^m
  \times \mathbb{R}^n$*, arXiv:2207.07006 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Asymptotics MeasureTheory intervalIntegral
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Modulated quadratic remainder extension -/

section ModulatedRemainderBasic

/-- The symmetrized modulated quadratic remainder
$P_2(w, \varepsilon) = \varepsilon^2 g(w, |\varepsilon|)$ extending a remainder
$g : W \times \mathbb{R} \to Y$ across $\varepsilon = 0$. -/
def modulatedQuadRemainder {W Y : Type*} [SMul ℝ Y] (g : W × ℝ → Y) (p : W × ℝ) : Y :=
  p.2 ^ 2 • g (p.1, |p.2|)

/-- Definitional unfolding of `PaperLib.Dynamics.modulatedQuadRemainder`. -/
theorem modulatedQuadRemainder_def {W Y : Type*} [SMul ℝ Y] (g : W × ℝ → Y) (p : W × ℝ) :
    modulatedQuadRemainder g p = p.2 ^ 2 • g (p.1, |p.2|) := by rfl

@[simp, grind =]
theorem modulatedQuadRemainder_apply {W Y : Type*} [SMul ℝ Y] (g : W × ℝ → Y) (p : W × ℝ) :
    modulatedQuadRemainder g p = p.2 ^ 2 • g (p.1, |p.2|) := by rfl

@[simp high, grind =]
theorem modulatedQuadRemainder_zero_right {W Y : Type*} [Zero Y] [SMulWithZero ℝ Y]
    (g : W × ℝ → Y) (w : W) :
    modulatedQuadRemainder g (w, 0) = 0 := by
  simp [modulatedQuadRemainder]

/-- For nonnegative $\varepsilon \ge 0$, `PaperLib.Dynamics.modulatedQuadRemainder` agrees with the
unsymmetrized quadratic remainder $\varepsilon^2 g(w, \varepsilon)$. -/
theorem modulatedQuadRemainder_of_nonneg {W Y : Type*} [SMul ℝ Y] (g : W × ℝ → Y) {p : W × ℝ}
    (hp : 0 ≤ p.2) :
    modulatedQuadRemainder g p = p.2 ^ 2 • g p := by
  rcases p with ⟨w, ε⟩
  simp [modulatedQuadRemainder, abs_of_nonneg hp]

/-- Evenness of `PaperLib.Dynamics.modulatedQuadRemainder` in the perturbation parameter
$\varepsilon$. -/
theorem modulatedQuadRemainder_neg_right {W Y : Type*} [SMul ℝ Y] (g : W × ℝ → Y) (w : W)
    (ε : ℝ) :
    modulatedQuadRemainder g (w, -ε) = modulatedQuadRemainder g (w, ε) := by
  simp [modulatedQuadRemainder]

/-- Pointwise time-shift invariance of `g` transfers directly to `modulatedQuadRemainder g`. -/
theorem modulatedQuadRemainder_periodic_fst {E Y : Type*} [SMul ℝ Y]
    {g : (ℝ × E) × ℝ → Y} {T : ℝ}
    (hg : ∀ t x ε, g ((t + T, x), ε) = g ((t, x), ε)) (t : ℝ) (x : E) (ε : ℝ) :
    modulatedQuadRemainder g ((t + T, x), ε) = modulatedQuadRemainder g ((t, x), ε) := by
  simp [modulatedQuadRemainder, hg]

/-- Preservation of `Function.Periodic` in the time coordinate by `modulatedQuadRemainder`. -/
theorem modulatedQuadRemainder_periodic {E Y : Type*} [SMul ℝ Y]
    {g : (ℝ × E) × ℝ → Y} {T : ℝ}
    (hg : ∀ x ε, Function.Periodic (fun t ↦ g ((t, x), ε)) T) (x : E) (ε : ℝ) :
    Function.Periodic (fun t ↦ modulatedQuadRemainder g ((t, x), ε)) T := fun t ↦
  modulatedQuadRemainder_periodic_fst (fun s y r ↦ hg y r s) t x ε

end ModulatedRemainderBasic

noncomputable section ModulatedRemainderSmooth

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def modLin (h : W × ℝ → Y) (p : W × ℝ) : Y :=
  p.2 • h (p.1, |p.2|)

private def modLinDeriv (U : Set W) (ε₀ : ℝ) (h : W × ℝ → Y) (p : W × ℝ) : (W × ℝ) →L[ℝ] Y :=
  let DH := fderivWithin ℝ h (U ×ˢ Ico (0 : ℝ) ε₀) (p.1, |p.2|)
  p.2 • (DH.comp ((ContinuousLinearMap.inl ℝ W ℝ).comp (ContinuousLinearMap.fst ℝ W ℝ))) +
    ((ContinuousLinearMap.snd ℝ W ℝ).smulRight (h (p.1, |p.2|)) +
      |p.2| • (DH.comp ((ContinuousLinearMap.inr ℝ W ℝ).comp (ContinuousLinearMap.snd ℝ W ℝ))))

private lemma hasFDerivAt_modLin {U : Set W} {ε₀ : ℝ} {h : W × ℝ → Y}
    (hU : IsOpen U) (hε₀ : 0 < ε₀) (hh : ContDiffOn ℝ 1 h (U ×ˢ Ico 0 ε₀))
    {p : W × ℝ} (hp : p ∈ U ×ˢ Ioo (-ε₀) ε₀) :
    HasFDerivAt (modLin h) (modLinDeriv U ε₀ h p) p := by
  let S : Set (W × ℝ) := U ×ˢ Ico (0 : ℝ) ε₀
  have hS : UniqueDiffOn ℝ S := (hU.uniqueDiffOn (𝕜 := ℝ)).prod (uniqueDiffOn_Ico 0 ε₀)
  have hh' := (contDiffOn_succ_iff_fderivWithin (n := (0 : WithTop ℕ∞)) hS).1 (by simpa using hh)
  have hdh : DifferentiableOn ℝ h S := hh'.1
  rcases p with ⟨w, ε⟩
  rcases hp with ⟨hw, hε⟩
  rcases lt_trichotomy ε 0 with hlt | rfl | hgt
  · let R : (W × ℝ) →L[ℝ] (W × ℝ) :=
      (ContinuousLinearMap.fst ℝ W ℝ).prod (-(ContinuousLinearMap.snd ℝ W ℝ))
    have hRp_open : U ×ˢ Ioo (0 : ℝ) ε₀ ∈ 𝓝 (R (w, ε)) :=
      (hU.prod isOpen_Ioo).mem_nhds ⟨hw, neg_pos.2 hlt, neg_lt.1 hε.1⟩
    have hS_nhds : S ∈ 𝓝 (R (w, ε)) :=
      mem_of_superset hRp_open (prod_mono Subset.rfl Ioo_subset_Ico_self)
    have hRp_mem : R (w, ε) ∈ S := ⟨hw, (neg_pos.2 hlt).le, neg_lt.1 hε.1⟩
    have hfR : HasFDerivAt h (fderivWithin ℝ h S (R (w, ε))) (R (w, ε)) :=
      (hdh _ hRp_mem).hasFDerivWithinAt.hasFDerivAt hS_nhds
    have hcomp := ((ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt (x := (w, ε))).smul
      (hfR.comp (w, ε) R.hasFDerivAt)
    have heq : modLin h =ᶠ[𝓝 (w, ε)]
        ((ContinuousLinearMap.snd ℝ W ℝ : W × ℝ → ℝ) • (h ∘ R)) := by
      filter_upwards [(hU.prod isOpen_Ioo).mem_nhds ⟨hw, hε.1, hlt⟩] with q hq
      simp [modLin, R, abs_of_neg hq.2.2]
    refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
    have h00 : ∀ L : (W × ℝ) →L[ℝ] Y, L (0, 0) = 0 := fun L ↦ map_zero L
    have h0neg : ∀ L : (W × ℝ) →L[ℝ] Y, L (0, -1) = -L (0, 1) := fun L ↦ by
      have : ((0 : W), (-1 : ℝ)) = -((0 : W), (1 : ℝ)) := by ext <;> simp
      rw [this, map_neg]
    ext v
    · simp [modLinDeriv, S, R, abs_of_neg hlt, h00]
    · simp [modLinDeriv, S, R, abs_of_neg hlt, h00, h0neg, add_comm]
  · have hlin : HasFDerivAt (fun q : W × ℝ ↦ q.2 • h (w, 0))
        ((ContinuousLinearMap.snd ℝ W ℝ).smulRight (h (w, 0))) (w, 0) :=
      ((ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt (x := (w, 0))).smul_const (h (w, 0))
    have hrem : HasFDerivAt (fun q : W × ℝ ↦ q.2 • (h (q.1, |q.2|) - h (w, 0)))
        (0 : (W × ℝ) →L[ℝ] Y) (w, 0) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, Prod.fst_add, Prod.snd_add, abs_zero, sub_self, zero_smul, sub_zero,
        zero_apply]
      refine isLittleO_iff.2 fun c hc ↦ ?_
      have hcont_abs : Continuous fun d : W × ℝ ↦ (w + d.1, |d.2|) :=
        (continuous_const.add continuous_fst).prodMk (continuous_abs.comp continuous_snd)
      have h_ev : ∀ᶠ d : W × ℝ in 𝓝 0, (w + d.1, |d.2|) ∈ S := by
        have hopen : IsOpen {d : W × ℝ | w + d.1 ∈ U ∧ |d.2| < ε₀} :=
          (hU.preimage (continuous_const.add continuous_fst)).inter
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by simpa using hw, by simpa using hε₀⟩] with d hd
        exact ⟨hd.1, abs_nonneg d.2, hd.2⟩
      have htend : Tendsto (fun d : W × ℝ ↦ ‖h (w + d.1, |d.2|) - h (w, 0)‖) (𝓝 0) (𝓝 0) := by
        have hc := (hh.continuousOn.continuousWithinAt ⟨hw, le_rfl, hε₀⟩).tendsto
        have hmap : Tendsto (fun d : W × ℝ ↦ (w + d.1, |d.2|)) (𝓝 0) (𝓝[S] (w, 0)) :=
          tendsto_nhdsWithin_iff.2 ⟨by simpa using hcont_abs.tendsto 0, h_ev⟩
        simpa using (hc.comp hmap).sub_const (h (w, 0)) |>.norm
      filter_upwards [htend.eventually (gt_mem_nhds hc)] with d hd
      simp only [norm_smul, Real.norm_eq_abs]
      calc |d.2| * ‖h (w + d.1, |d.2|) - h (w, 0)‖
          ≤ ‖d‖ * ‖h (w + d.1, |d.2|) - h (w, 0)‖ :=
            mul_le_mul_of_nonneg_right (norm_snd_le d) (norm_nonneg _)
        _ ≤ ‖d‖ * c := mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
        _ = c * ‖d‖ := mul_comm _ _
    have hsum := hlin.add hrem
    have hfun : ((fun q : W × ℝ ↦ q.2 • h (w, 0)) +
        fun q ↦ q.2 • (h (q.1, |q.2|) - h (w, 0))) = modLin h := by
      ext q; simp [modLin, smul_sub]
    rw [hfun] at hsum
    refine hsum.congr_fderiv ?_
    ext <;> simp [modLinDeriv]
  · have hp_open : U ×ˢ Ioo (0 : ℝ) ε₀ ∈ 𝓝 (w, ε) :=
      (hU.prod isOpen_Ioo).mem_nhds ⟨hw, hgt, hε.2⟩
    have hS_nhds : S ∈ 𝓝 (w, ε) :=
      mem_of_superset hp_open (prod_mono Subset.rfl Ioo_subset_Ico_self)
    have hf : HasFDerivAt h (fderivWithin ℝ h S (w, ε)) (w, ε) :=
      (hdh _ ⟨hw, hgt.le, hε.2⟩).hasFDerivWithinAt.hasFDerivAt hS_nhds
    have hprod := ((ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt (x := (w, ε))).smul hf
    have heq : modLin h =ᶠ[𝓝 (w, ε)] ((ContinuousLinearMap.snd ℝ W ℝ : W × ℝ → ℝ) • h) := by
      filter_upwards [hp_open] with q hq
      simp [modLin, abs_of_pos hq.2.1]
    refine (hprod.congr_of_eventuallyEq heq).congr_fderiv ?_
    have h00 : ∀ L : (W × ℝ) →L[ℝ] Y, L (0, 0) = 0 := fun L ↦ map_zero L
    ext v
    · simp [modLinDeriv, S, abs_of_pos hgt, h00]
    · simp [modLinDeriv, S, abs_of_pos hgt, h00, add_comm]

private lemma contDiffOn_one_modLin {U : Set W} {ε₀ : ℝ} {h : W × ℝ → Y}
    (hU : IsOpen U) (hε₀ : 0 < ε₀) (hh : ContDiffOn ℝ 1 h (U ×ˢ Ico 0 ε₀)) :
    ContDiffOn ℝ 1 (modLin h) (U ×ˢ Ioo (-ε₀) ε₀) := by
  let S : Set (W × ℝ) := U ×ˢ Ico (0 : ℝ) ε₀
  let Ω : Set (W × ℝ) := U ×ˢ Ioo (-ε₀) ε₀
  have hΩ : IsOpen Ω := hU.prod isOpen_Ioo
  have hS : UniqueDiffOn ℝ S := (hU.uniqueDiffOn (𝕜 := ℝ)).prod (uniqueDiffOn_Ico 0 ε₀)
  have hh' := (contDiffOn_succ_iff_fderivWithin (n := (0 : WithTop ℕ∞)) hS).1 (by simpa using hh)
  have hcDH : ContinuousOn (fderivWithin ℝ h S) S := contDiffOn_zero.1 hh'.2.2
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hΩ).2 ⟨?_, by simp, ?_⟩
  · exact fun p hp ↦ (hasFDerivAt_modLin hU hε₀ hh hp).differentiableAt.differentiableWithinAt
  · rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ fun p hp ↦ (hasFDerivAt_modLin hU hε₀ hh hp).fderiv
    have hmaps : MapsTo (fun p : W × ℝ ↦ (p.1, |p.2|)) Ω S :=
      fun p hp ↦ ⟨hp.1, abs_nonneg p.2, abs_lt.2 hp.2⟩
    have hc_abs : ContinuousOn (fun p : W × ℝ ↦ (p.1, |p.2|)) Ω :=
      (continuous_fst.prodMk (continuous_abs.comp continuous_snd)).continuousOn
    have hc_h : ContinuousOn (fun p : W × ℝ ↦ h (p.1, |p.2|)) Ω :=
      hh.continuousOn.comp hc_abs hmaps
    have hc_DH : ContinuousOn (fun p : W × ℝ ↦ fderivWithin ℝ h S (p.1, |p.2|)) Ω :=
      hcDH.comp hc_abs hmaps
    let L₁ : ((W × ℝ) →L[ℝ] Y) →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
      (ContinuousLinearMap.compL ℝ (W × ℝ) (W × ℝ) Y).flip
        ((ContinuousLinearMap.inl ℝ W ℝ).comp (ContinuousLinearMap.fst ℝ W ℝ))
    let L₂ : ((W × ℝ) →L[ℝ] Y) →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
      (ContinuousLinearMap.compL ℝ (W × ℝ) (W × ℝ) Y).flip
        ((ContinuousLinearMap.inr ℝ W ℝ).comp (ContinuousLinearMap.snd ℝ W ℝ))
    let L₃ : Y →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (W × ℝ) Y (ContinuousLinearMap.snd ℝ W ℝ)
    exact (continuous_snd.continuousOn.smul (L₁.continuous.comp_continuousOn hc_DH)).add
      ((L₃.continuous.comp_continuousOn hc_h).add
        ((continuous_abs.comp continuous_snd).continuousOn.smul
          (L₂.continuous.comp_continuousOn hc_DH)))

/-- **Two-sided $C^2$ extension of modulated quadratic remainders.** If $U \subseteq W$ is open,
$\varepsilon_0 > 0$, and $g : W \times \mathbb{R} \to Y$ is of class $C^2$ on the half-open strip
$U \times [0, \varepsilon_0)$, then $P_2(w, \varepsilon) = \varepsilon^2 g(w, |\varepsilon|)$ is
of class $C^2$ on the open strip $U \times (-\varepsilon_0, \varepsilon_0)$. -/
theorem contDiffOn_two_modulatedQuadRemainder {U : Set W} {ε₀ : ℝ} {g : W × ℝ → Y}
    (hU : IsOpen U) (hε₀ : 0 < ε₀) (hg : ContDiffOn ℝ 2 g (U ×ˢ Ico 0 ε₀)) :
    ContDiffOn ℝ 2 (modulatedQuadRemainder g) (U ×ˢ Ioo (-ε₀) ε₀) := by
  let S : Set (W × ℝ) := U ×ˢ Ico (0 : ℝ) ε₀
  let Ω : Set (W × ℝ) := U ×ˢ Ioo (-ε₀) ε₀
  have hΩ : IsOpen Ω := hU.prod isOpen_Ioo
  have hS : UniqueDiffOn ℝ S := (hU.uniqueDiffOn (𝕜 := ℝ)).prod (uniqueDiffOn_Ico 0 ε₀)
  have hg1 : ContDiffOn ℝ 1 g S := hg.of_le (by norm_num)
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by rfl
  have hg' := (contDiffOn_succ_iff_fderivWithin (n := (1 : WithTop ℕ∞)) hS).1 (h2 ▸ hg)
  have hcDG : ContDiffOn ℝ 1 (fderivWithin ℝ g S) S := hg'.2.2
  have hquad_eq : modulatedQuadRemainder g = fun p : W × ℝ ↦ p.2 • modLin g p := by
    ext p; simp [modulatedQuadRemainder, modLin, sq, mul_smul]
  let L₁ : ((W × ℝ) →L[ℝ] Y) →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ (W × ℝ) (W × ℝ) Y).flip
      ((ContinuousLinearMap.inl ℝ W ℝ).comp (ContinuousLinearMap.fst ℝ W ℝ))
  let L₂ : ((W × ℝ) →L[ℝ] Y) →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ (W × ℝ) (W × ℝ) Y).flip
      ((ContinuousLinearMap.inr ℝ W ℝ).comp (ContinuousLinearMap.snd ℝ W ℝ))
  let L₃ : Y →L[ℝ] ((W × ℝ) →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (W × ℝ) Y (ContinuousLinearMap.snd ℝ W ℝ)
  have hfderiv_quad : ∀ p ∈ Ω, HasFDerivAt (modulatedQuadRemainder g)
      (modLin (fun q ↦ L₃ (g q)) p +
        (p.2 • modLin (fun q ↦ L₁ (fderivWithin ℝ g S q)) p +
          (modLin (fun q ↦ L₃ (g q)) p +
            modLin (fun q ↦ q.2 • L₂ (fderivWithin ℝ g S q)) p))) p := by
    intro p hp
    rw [hquad_eq]
    have hd1 := ((ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt (x := p)).smul
      (hasFDerivAt_modLin hU hε₀ hg1 hp)
    refine hd1.congr_fderiv ?_
    have h00 : ∀ L : (W × ℝ) →L[ℝ] Y, L (0, 0) = 0 := fun L ↦ map_zero L
    ext v
    · simp [modLin, modLinDeriv, S, L₁, L₂, L₃, h00]
    · simp [modLin, modLinDeriv, S, L₁, L₂, L₃, h00, smul_add, smul_smul]
      abel
  rw [h2]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hΩ).2 ⟨?_, by simp, ?_⟩
  · exact fun p hp ↦ (hfderiv_quad p hp).differentiableAt.differentiableWithinAt
  · refine ContDiffOn.congr ?_ fun p hp ↦ (hfderiv_quad p hp).fderiv
    have hc_gL₃ : ContDiffOn ℝ 1 (fun q ↦ L₃ (g q)) S := L₃.contDiff.comp_contDiffOn hg1
    have hc_DGL₁ : ContDiffOn ℝ 1 (fun q ↦ L₁ (fderivWithin ℝ g S q)) S :=
      L₁.contDiff.comp_contDiffOn hcDG
    have hc_DGL₂ : ContDiffOn ℝ 1 (fun q : W × ℝ ↦ q.2 • L₂ (fderivWithin ℝ g S q)) S :=
      contDiffOn_snd.smul (L₂.contDiff.comp_contDiffOn hcDG)
    exact (contDiffOn_one_modLin hU hε₀ hc_gL₃).add
      ((contDiffOn_snd.smul (contDiffOn_one_modLin hU hε₀ hc_DGL₁)).add
        ((contDiffOn_one_modLin hU hε₀ hc_gL₃).add (contDiffOn_one_modLin hU hε₀ hc_DGL₂)))

/-- At $\varepsilon = 0$, the modulated quadratic remainder has vanishing Fréchet derivative
whenever $g$ is continuous within $U \times [0, \varepsilon_0)$ at $(w, 0)$. -/
theorem hasFDerivAt_modulatedQuadRemainder_zero_right {U : Set W} {ε₀ : ℝ} {g : W × ℝ → Y}
    {w : W} (hU : IsOpen U) (hw : w ∈ U) (hε₀ : 0 < ε₀)
    (hg : ContinuousWithinAt g (U ×ˢ Ico 0 ε₀) (w, 0)) :
    HasFDerivAt (modulatedQuadRemainder g) (0 : (W × ℝ) →L[ℝ] Y) (w, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [modulatedQuadRemainder_zero_right, sub_zero, zero_apply]
  refine isLittleO_iff.2 fun c hc ↦ ?_
  have hcont_abs : Continuous fun d : W × ℝ ↦ (w + d.1, |d.2|) :=
    (continuous_const.add continuous_fst).prodMk (continuous_abs.comp continuous_snd)
  have h_ev : ∀ᶠ d : W × ℝ in 𝓝 0, (w + d.1, |d.2|) ∈ U ×ˢ Ico 0 ε₀ := by
    have hopen : IsOpen {d : W × ℝ | w + d.1 ∈ U ∧ |d.2| < ε₀} :=
      (hU.preimage (continuous_const.add continuous_fst)).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨by simpa using hw, by simpa using hε₀⟩] with d hd
    exact ⟨hd.1, abs_nonneg d.2, hd.2⟩
  have hmap : Tendsto (fun d : W × ℝ ↦ (w + d.1, |d.2|)) (𝓝 0) (𝓝[U ×ˢ Ico 0 ε₀] (w, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hcont_abs.tendsto 0, h_ev⟩
  have hbound : ∀ᶠ d : W × ℝ in 𝓝 0, ‖g (w + d.1, |d.2|)‖ < ‖g (w, 0)‖ + 1 :=
    (hg.tendsto.comp hmap).norm.eventually (gt_mem_nhds (lt_add_one ‖g (w, 0)‖))
  have hsmall : ∀ᶠ d : W × ℝ in 𝓝 0, ‖d‖ * (‖g (w, 0)‖ + 1) < c := by
    have ht0 : Tendsto (fun d : W × ℝ ↦ ‖d‖ * (‖g (w, 0)‖ + 1)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : W × ℝ)).mul_const (‖g (w, 0)‖ + 1)
    exact ht0.eventually (gt_mem_nhds hc)
  filter_upwards [hbound, hsmall] with d hbd hsm
  simp only [modulatedQuadRemainder_apply, Prod.fst_add, Prod.snd_add, zero_add, norm_smul,
    Real.norm_eq_abs, abs_pow]
  calc |d.2| ^ 2 * ‖g (w + d.1, |d.2|)‖
      ≤ ‖d‖ ^ 2 * (‖g (w, 0)‖ + 1) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg d.2) (norm_snd_le d) 2) hbd.le
          (norm_nonneg _) (by positivity)
    _ = ‖d‖ * (‖d‖ * (‖g (w, 0)‖ + 1)) := by ring
    _ ≤ ‖d‖ * c := mul_le_mul_of_nonneg_left hsm.le (norm_nonneg d)
    _ = c * ‖d‖ := mul_comm _ _

/-- The Fréchet derivative of `modulatedQuadRemainder g` vanishes along $U \times \{0\}$. -/
theorem fderiv_modulatedQuadRemainder_zero_right {U : Set W} {ε₀ : ℝ} {g : W × ℝ → Y}
    {w : W} (hU : IsOpen U) (hw : w ∈ U) (hε₀ : 0 < ε₀)
    (hg : ContinuousWithinAt g (U ×ˢ Ico 0 ε₀) (w, 0)) :
    fderiv ℝ (modulatedQuadRemainder g) (w, 0) = 0 :=
  (hasFDerivAt_modulatedQuadRemainder_zero_right hU hw hε₀ hg).fderiv

end ModulatedRemainderSmooth

/-! ### Variational propagator, monodromy defect blocks, and Malkin's bifurcation map -/

noncomputable section VariationalPropagatorBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The variational propagator $\mathcal{M}(t) \in \mathcal{L}(E, E)$ along a reference curve
$x_0 : \mathbb{R} \to E$ for the unperturbed vector field $F_0 : \mathbb{R} \times E \to E$,
defined via the left time-ordered Dyson series of $s \mapsto D_x F_0(s, x_0(s))$. -/
def variationalPropagator (F₀ : ℝ × E → E) (x₀ : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) t

/-- Definitional unfolding of `PaperLib.Dynamics.variationalPropagator`. -/
theorem variationalPropagator_def (F₀ : ℝ × E → E) (x₀ : ℝ → E) (t : ℝ) :
    variationalPropagator F₀ x₀ t =
      TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) t := by rfl

@[simp, grind =]
theorem variationalPropagator_zero (F₀ : ℝ × E → E) (x₀ : ℝ → E) :
    variationalPropagator F₀ x₀ 0 = ContinuousLinearMap.id ℝ E :=
  TauCeti.dysonSeriesLeft_zero _

/-- The inverse variational propagator $\mathcal{M}(t)^{-1} \in \mathcal{L}(E, E)$ along $x_0$,
defined via the right time-ordered Dyson series of $s \mapsto -D_x F_0(s, x_0(s))$. -/
def variationalPropagatorInv (F₀ : ℝ × E → E) (x₀ : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  TauCeti.dysonSeries (-(fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))) t

/-- Definitional unfolding of `PaperLib.Dynamics.variationalPropagatorInv`. -/
theorem variationalPropagatorInv_def (F₀ : ℝ × E → E) (x₀ : ℝ → E) (t : ℝ) :
    variationalPropagatorInv F₀ x₀ t =
      TauCeti.dysonSeries (-(fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))) t := by rfl

@[simp, grind =]
theorem variationalPropagatorInv_zero (F₀ : ℝ × E → E) (x₀ : ℝ → E) :
    variationalPropagatorInv F₀ x₀ 0 = ContinuousLinearMap.id ℝ E :=
  TauCeti.dysonSeries_zero _

/-- The monodromy defect operator $\mathrm{id}_E - \mathcal{M}(T)^{-1}$ at period $T$. -/
def monodromyDefect (F₀ : ℝ × E → E) (x₀ : ℝ → E) (T : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - variationalPropagatorInv F₀ x₀ T

/-- Definitional unfolding of `PaperLib.Dynamics.monodromyDefect`. -/
theorem monodromyDefect_def (F₀ : ℝ × E → E) (x₀ : ℝ → E) (T : ℝ) :
    monodromyDefect F₀ x₀ T =
      ContinuousLinearMap.id ℝ E - variationalPropagatorInv F₀ x₀ T := by rfl

@[simp, grind =]
theorem monodromyDefect_zero (F₀ : ℝ × E → E) (x₀ : ℝ → E) :
    monodromyDefect F₀ x₀ 0 = 0 := by simp [monodromyDefect]

/-- Full-dimensional Malkin first-order bifurcation map
$\mathcal{F}_{\mathrm{full}}(z) = \int_0^T \mathcal{M}_z(t)^{-1} F_1(t, x_0(z, t))\,dt$. -/
def malkinFullBifurcationMap (F₀ F₁ : ℝ × E → E) (T : ℝ) (x₀ : E → ℝ → E) (z : E) : E :=
  ∫ t in (0 : ℝ)..T, variationalPropagatorInv F₀ (x₀ z) t (F₁ (t, x₀ z t))

/-- Definitional unfolding of `PaperLib.Dynamics.malkinFullBifurcationMap`. -/
theorem malkinFullBifurcationMap_def (F₀ F₁ : ℝ × E → E) (T : ℝ) (x₀ : E → ℝ → E) (z : E) :
    malkinFullBifurcationMap F₀ F₁ T x₀ z =
      ∫ t in (0 : ℝ)..T, variationalPropagatorInv F₀ (x₀ z) t (F₁ (t, x₀ z t)) := by rfl

@[simp, grind =]
theorem malkinFullBifurcationMap_zero_period (F₀ F₁ : ℝ × E → E) (x₀ : E → ℝ → E) (z : E) :
    malkinFullBifurcationMap F₀ F₁ 0 x₀ z = 0 := by simp [malkinFullBifurcationMap]

end VariationalPropagatorBasic

noncomputable section MonodromyBlocks

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The upper-right monodromy defect block
$\pi_1 \circ (\mathrm{id}_{E_1 \times E_2} - \mathcal{M}(T)^{-1}) \circ \iota_2 : E_2 \to_L E_1$. -/
def monodromyUpperRight (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    E₂ →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inr ℝ E₁ E₂))

/-- Definitional unfolding of `PaperLib.Dynamics.monodromyUpperRight`. -/
theorem monodromyUpperRight_def (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    monodromyUpperRight F₀ x₀ T =
      (ContinuousLinearMap.fst ℝ E₁ E₂).comp
        ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by rfl

@[simp, grind =]
theorem monodromyUpperRight_zero (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) :
    monodromyUpperRight F₀ x₀ 0 = 0 := by simp [monodromyUpperRight]

/-- The lower-right monodromy defect block
$\Delta(T) = \pi_2 \circ (\mathrm{id}_{E_1 \times E_2} - \mathcal{M}(T)^{-1}) \circ \iota_2 :
E_2 \to_L E_2$. -/
def monodromyLowerRight (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    E₂ →L[ℝ] E₂ :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).comp
    ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inr ℝ E₁ E₂))

/-- Definitional unfolding of `PaperLib.Dynamics.monodromyLowerRight`. -/
theorem monodromyLowerRight_def (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    monodromyLowerRight F₀ x₀ T =
      (ContinuousLinearMap.snd ℝ E₁ E₂).comp
        ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by rfl

@[simp, grind =]
theorem monodromyLowerRight_zero (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) :
    monodromyLowerRight F₀ x₀ 0 = 0 := by simp [monodromyLowerRight]

/-- The upper-left monodromy defect block
$\pi_1 \circ (\mathrm{id}_{E_1 \times E_2} - \mathcal{M}(T)^{-1}) \circ \iota_1 : E_1 \to_L E_1$. -/
def monodromyUpperLeft (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    E₁ →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inl ℝ E₁ E₂))

/-- Definitional unfolding of `PaperLib.Dynamics.monodromyUpperLeft`. -/
theorem monodromyUpperLeft_def (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) (T : ℝ) :
    monodromyUpperLeft F₀ x₀ T =
      (ContinuousLinearMap.fst ℝ E₁ E₂).comp
        ((monodromyDefect F₀ x₀ T).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) := by rfl

@[simp, grind =]
theorem monodromyUpperLeft_zero (F₀ : ℝ × (E₁ × E₂) → E₁ × E₂) (x₀ : ℝ → E₁ × E₂) :
    monodromyUpperLeft F₀ x₀ 0 = 0 := by simp [monodromyUpperLeft]

/-- Malkin's first-order bifurcation map on $E_1 \times E_2$:
$\mathcal{F}(\alpha) = \pi_1\!\left(\int_0^T \mathcal{M}_\alpha(t)^{-1}
F_1(t, x_0(\alpha, t))\,dt\right)$. -/
def malkinBifurcationMap (F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂) (T : ℝ)
    (x₀ : E₁ → ℝ → E₁ × E₂) (α : E₁) : E₁ :=
  (∫ t in (0 : ℝ)..T, variationalPropagatorInv F₀ (x₀ α) t (F₁ (t, x₀ α t))).1

/-- Definitional unfolding of `PaperLib.Dynamics.malkinBifurcationMap`. -/
theorem malkinBifurcationMap_def (F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂) (T : ℝ)
    (x₀ : E₁ → ℝ → E₁ × E₂) (α : E₁) :
    malkinBifurcationMap F₀ F₁ T x₀ α =
      (∫ t in (0 : ℝ)..T, variationalPropagatorInv F₀ (x₀ α) t (F₁ (t, x₀ α t))).1 := by rfl

@[simp, grind =]
theorem malkinBifurcationMap_zero_period (F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂)
    (x₀ : E₁ → ℝ → E₁ × E₂) (α : E₁) :
    malkinBifurcationMap F₀ F₁ 0 x₀ α = 0 := by simp [malkinBifurcationMap]

end MonodromyBlocks

noncomputable section VariationalPropagatorComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Right-inverse cancellation $\mathcal{M}(t) \circ \mathcal{M}(t)^{-1} = \mathrm{id}_E$ for a
continuous spatial linearization path. -/
theorem variationalPropagator_comp_inv {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    (variationalPropagator F₀ x₀ t).comp (variationalPropagatorInv F₀ x₀ t) =
      ContinuousLinearMap.id ℝ E :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hF₀ t

/-- Left-inverse cancellation $\mathcal{M}(t)^{-1} \circ \mathcal{M}(t) = \mathrm{id}_E$ for a
continuous spatial linearization path. -/
theorem variationalPropagatorInv_comp {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    (variationalPropagatorInv F₀ x₀ t).comp (variationalPropagator F₀ x₀ t) =
      ContinuousLinearMap.id ℝ E :=
  TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hF₀ t

/-- Pointwise right-inverse identity $\mathcal{M}(t)(\mathcal{M}(t)^{-1} v) = v$. -/
theorem variationalPropagator_apply_inv_apply {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) (v : E) :
    variationalPropagator F₀ x₀ t (variationalPropagatorInv F₀ x₀ t v) = v :=
  DFunLike.congr_fun (variationalPropagator_comp_inv hF₀ t) v

/-- Pointwise left-inverse identity $\mathcal{M}(t)^{-1}(\mathcal{M}(t) v) = v$. -/
theorem variationalPropagatorInv_apply_apply {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) (v : E) :
    variationalPropagatorInv F₀ x₀ t (variationalPropagator F₀ x₀ t v) = v :=
  DFunLike.congr_fun (variationalPropagatorInv_comp hF₀ t) v

/-- The variational propagator bundled as a continuous linear equivalence $E \simeq_L E$ when
$s \mapsto D_x F_0(s, x_0(s))$ is continuous. -/
def variationalPropagatorEquiv (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (variationalPropagator F₀ x₀ t) (variationalPropagatorInv F₀ x₀ t)
    (variationalPropagator_comp_inv hF₀ t) (variationalPropagatorInv_comp hF₀ t)

/-- Definitional unfolding of `PaperLib.Dynamics.variationalPropagatorEquiv`. -/
theorem variationalPropagatorEquiv_def (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    variationalPropagatorEquiv F₀ x₀ hF₀ t =
      ContinuousLinearEquiv.ofContinuousLinearMap
        (variationalPropagator F₀ x₀ t) (variationalPropagatorInv F₀ x₀ t)
        (variationalPropagator_comp_inv hF₀ t)
        (variationalPropagatorInv_comp hF₀ t) := by rfl

@[simp, grind =]
theorem coe_variationalPropagatorEquiv (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    (variationalPropagatorEquiv F₀ x₀ hF₀ t : E →L[ℝ] E) = variationalPropagator F₀ x₀ t := by rfl

@[simp, grind =]
theorem variationalPropagatorEquiv_apply (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) (v : E) :
    variationalPropagatorEquiv F₀ x₀ hF₀ t v = variationalPropagator F₀ x₀ t v := by rfl

@[simp, grind =]
theorem coe_variationalPropagatorEquiv_symm (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    ((variationalPropagatorEquiv F₀ x₀ hF₀ t).symm : E →L[ℝ] E) =
      variationalPropagatorInv F₀ x₀ t := by rfl

@[simp, grind =]
theorem variationalPropagatorEquiv_symm_apply (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) (v : E) :
    (variationalPropagatorEquiv F₀ x₀ hF₀ t).symm v = variationalPropagatorInv F₀ x₀ t v := by rfl

@[simp, grind =]
theorem variationalPropagatorEquiv_zero (F₀ : ℝ × E → E) (x₀ : ℝ → E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) :
    variationalPropagatorEquiv F₀ x₀ hF₀ 0 = ContinuousLinearEquiv.refl ℝ E := by ext v; simp

/-- The variational propagator solves the operator differential equation
$\dot{\mathcal{M}}(t) = D_x F_0(t, x_0(t)) \circ \mathcal{M}(t)$. -/
theorem hasDerivAt_variationalPropagator {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (t : ℝ) :
    HasDerivAt (variationalPropagator F₀ x₀)
      ((fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ t)).comp (variationalPropagator F₀ x₀ t)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft hF₀ t

/-- Applied to a fixed initial vector $v \in E$, $t \mapsto \mathcal{M}(t) v$ solves the
homogeneous variational equation $\dot{w}(t) = D_x F_0(t, x_0(t))(w(t))$. -/
theorem hasDerivAt_variationalPropagator_apply {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) (v : E) (t : ℝ) :
    HasDerivAt (fun s ↦ variationalPropagator F₀ x₀ s v)
      (fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ t) (variationalPropagator F₀ x₀ t v)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_apply hF₀ v t

/-- Continuity of $t \mapsto \mathcal{M}(t)$ when $s \mapsto D_x F_0(s, x_0(s))$ is continuous. -/
theorem continuous_variationalPropagator {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) :
    Continuous (variationalPropagator F₀ x₀) :=
  TauCeti.continuous_dysonSeriesLeft hF₀

/-- Continuity of $t \mapsto \mathcal{M}(t)^{-1}$ when $s \mapsto D_x F_0(s, x_0(s))$ is
continuous. -/
theorem continuous_variationalPropagatorInv {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) :
    Continuous (variationalPropagatorInv F₀ x₀) :=
  TauCeti.continuous_dysonSeries hF₀.neg

/-- Uniqueness for the homogeneous variational equation: every solution of
$\dot{w}(t) = D_x F_0(t, x_0(t))(w(t))$ is given by $w(t) = \mathcal{M}(t)(w(0))$. -/
theorem eq_variationalPropagator_apply {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) {w : ℝ → E}
    (hw : ∀ t, HasDerivAt w (fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ t) (w t)) t) (t : ℝ) :
    w t = variationalPropagator F₀ x₀ t (w 0) :=
  TauCeti.eq_dysonSeriesLeft_apply hF₀ hw t

/-- Forward variation of constants for the variational propagator:
$w(t) = \mathcal{M}(t)\bigl(v + \int_0^t \mathcal{M}(s)^{-1} f(s)\,ds\bigr)$ solves
$\dot{w}(t) = D_x F_0(t, x_0(t))(w(t)) + f(t)$. -/
theorem hasDerivAt_variationalPropagator_apply_add_integral {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))
    {f : ℝ → E} (hf : Continuous f) (v : E) (t : ℝ) :
    HasDerivAt
      (fun r ↦ variationalPropagator F₀ x₀ r
        (v + ∫ s in (0 : ℝ)..r, variationalPropagatorInv F₀ x₀ s (f s)))
      (fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ t)
        (variationalPropagator F₀ x₀ t
          (v + ∫ s in (0 : ℝ)..t, variationalPropagatorInv F₀ x₀ s (f s))) + f t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hF₀ hf v t

/-- **Variation of constants for the variational propagator.** Every solution of the inhomogeneous
variational equation $\dot{w}(t) = D_x F_0(t, x_0(t))(w(t)) + f(t)$ satisfies
$w(t) = \mathcal{M}(t)\bigl(w(0) + \int_0^t \mathcal{M}(s)^{-1} f(s)\,ds\bigr)$. -/
theorem eq_variationalPropagator_apply_add_integral {F₀ : ℝ × E → E} {x₀ : ℝ → E}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))
    {f : ℝ → E} (hf : Continuous f) {w : ℝ → E}
    (hw : ∀ t, HasDerivAt w (fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ t) (w t) + f t) t) (t : ℝ) :
    w t = variationalPropagator F₀ x₀ t
      (w 0 + ∫ s in (0 : ℝ)..t, variationalPropagatorInv F₀ x₀ s (f s)) :=
  TauCeti.eq_dysonSeriesLeft_apply_add_integral hF₀ hf hw t

/-- Floquet factorization $\mathcal{M}(t + T) = \mathcal{M}(t) \circ \mathcal{M}(T)$ when
$s \mapsto D_x F_0(s, x_0(s))$ has period $T$. -/
theorem variationalPropagator_add_of_periodic {F₀ : ℝ × E → E} {x₀ : ℝ → E} {T : ℝ}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))
    (hper : Function.Periodic (fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) T) (t : ℝ) :
    variationalPropagator F₀ x₀ (t + T) =
      (variationalPropagator F₀ x₀ t).comp (variationalPropagator F₀ x₀ T) :=
  TauCeti.dysonSeriesLeft_add_of_periodic hF₀ hper t

/-- **Constant-generator exponential formula.** When $D_x F_0(s, x_0(s)) = A$ for all $s$, the
variational propagator equals $\exp(t \bullet A)$. -/
theorem variationalPropagator_const_linear {F₀ : ℝ × E → E} {x₀ : ℝ → E} {A : E →L[ℝ] E}
    (hA : ∀ s, fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s) = A) (t : ℝ) :
    variationalPropagator F₀ x₀ t = NormedSpace.exp (t • A) := by
  rw [variationalPropagator, show (fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s)) = fun _ ↦ A from
    funext hA, TauCeti.dysonSeriesLeft_const]

/-- **Constant-generator inverse exponential formula.** When $D_x F_0(s, x_0(s)) = A$ for all $s$,
the inverse variational propagator equals $\exp((-t) \bullet A)$. -/
theorem variationalPropagatorInv_const_linear {F₀ : ℝ × E → E} {x₀ : ℝ → E} {A : E →L[ℝ] E}
    (hA : ∀ s, fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s) = A) (t : ℝ) :
    variationalPropagatorInv F₀ x₀ t = NormedSpace.exp ((-t) • A) := by
  have hpath : (-(fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))) = fun _ ↦ -A := by
    ext s v; simp [hA s]
  have heq := TauCeti.eq_mul_dysonSeries (p := fun _ : ℝ ↦ -A) continuous_const
    (fun s ↦ hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s) t
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at heq
  rw [variationalPropagatorInv, hpath, ← heq, neg_smul, smul_neg]

/-- For an affine-in-state vector field $F_0(t, x) = A x + b(t)$, the variational propagator along
any curve $x_0$ is $\exp(t \bullet A)$ and its inverse is $\exp((-t) \bullet A)$. -/
theorem variationalPropagator_affine (A : E →L[ℝ] E) (b : ℝ → E) (x₀ : ℝ → E) (t : ℝ) :
    variationalPropagator (fun p ↦ A p.2 + b p.1) x₀ t = NormedSpace.exp (t • A) ∧
      variationalPropagatorInv (fun p ↦ A p.2 + b p.1) x₀ t = NormedSpace.exp ((-t) • A) := by
  have hA : ∀ s, fderiv ℝ (fun x ↦ A x + b s) (x₀ s) = A := fun s ↦
    (A.hasFDerivAt.add_const (b s)).fderiv
  exact ⟨variationalPropagator_const_linear hA t, variationalPropagatorInv_const_linear hA t⟩

end VariationalPropagatorComplete

noncomputable section MalkinPUnitBridge

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def prodPUnitLIE : E ≃ₗᵢ[ℝ] E × PUnit.{v + 1} where
  toFun x := (x, PUnit.unit)
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by simp [Prod.norm_def]

private def conjPUnitLIE :
    (E →L[ℝ] E) ≃ₗᵢ[ℝ] ((E × PUnit.{v + 1}) →L[ℝ] (E × PUnit.{v + 1})) where
  toFun A := (ContinuousLinearMap.inl ℝ E PUnit.{v + 1}).comp
    (A.comp (ContinuousLinearMap.fst ℝ E PUnit.{v + 1}))
  invFun B := (ContinuousLinearMap.fst ℝ E PUnit.{v + 1}).comp
    (B.comp (ContinuousLinearMap.inl ℝ E PUnit.{v + 1}))
  left_inv A := ContinuousLinearMap.ext fun _ ↦ rfl
  right_inv B := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  map_add' _ _ := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  norm_map' A := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
      simpa [Prod.norm_def] using A.le_opNorm y.1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := ContinuousLinearMap.le_opNorm
        ((ContinuousLinearMap.inl ℝ E PUnit.{v + 1}).comp
          (A.comp (ContinuousLinearMap.fst ℝ E PUnit.{v + 1}))) (x, PUnit.unit)
      simpa [Prod.norm_def] using h

/-- Compatibility bridge between `PaperLib.Dynamics.malkinFullBifurcationMap` on an unsplit
Banach space $E$ and `PaperLib.Dynamics.malkinBifurcationMap` on the trivial product splitting
$E \times \mathrm{PUnit}$. -/
theorem malkinFullBifurcationMap_eq_malkinBifurcationMap_punit
    (F₀ F₁ : ℝ × E → E) (T : ℝ) (x₀ : E → ℝ → E) (z : E)
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ z s)) :
    malkinFullBifurcationMap F₀ F₁ T x₀ z =
      malkinBifurcationMap
        (E₂ := PUnit.{v + 1})
        (fun q ↦ (F₀ (q.1, q.2.1), PUnit.unit))
        (fun q ↦ (F₁ (q.1, q.2.1), PUnit.unit))
        T (fun α t ↦ (x₀ α t, PUnit.unit)) z := by
  let eL : E ≃ₗᵢ[ℝ] E × PUnit.{v + 1} := prodPUnitLIE
  let e : E ≃L[ℝ] E × PUnit.{v + 1} := eL.toContinuousLinearEquiv
  let Ψ : (E →L[ℝ] E) ≃ₗᵢ[ℝ] ((E × PUnit.{v + 1}) →L[ℝ] (E × PUnit.{v + 1})) := conjPUnitLIE
  let p : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ z s)
  let p' : ℝ → (E × PUnit.{v + 1}) →L[ℝ] (E × PUnit.{v + 1}) :=
    fun s ↦ fderiv ℝ (fun y : E × PUnit.{v + 1} ↦ (F₀ (s, y.1), PUnit.unit)) (x₀ z s, PUnit.unit)
  have hp' : ∀ s, p' s = Ψ (p s) := fun s ↦ by
    change fderiv ℝ (e ∘ (fun x ↦ F₀ (s, x)) ∘ e.symm) (x₀ z s, PUnit.unit) = _
    rw [e.comp_fderiv, e.symm.comp_right_fderiv]
    exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  have hp'_cont : Continuous p' := by
    rw [show p' = Ψ ∘ p from funext hp']
    exact Ψ.continuous.comp hF₀
  have hdyson : ∀ t, TauCeti.dysonSeries (-p') t = Ψ (TauCeti.dysonSeries (-p) t) := fun t ↦ by
    have hf : ∀ s, HasDerivAt (fun τ ↦ Ψ (TauCeti.dysonSeries (-p) τ))
        (Ψ (TauCeti.dysonSeries (-p) s) * (-p' s)) s := fun s ↦ by
      have hd := Ψ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s
        (TauCeti.hasDerivAt_dysonSeries hF₀.neg s)
      refine hd.congr_deriv ?_
      rw [hp' s]
      exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
    have h0 : Ψ (TauCeti.dysonSeries (-p) 0) = 1 := by
      rw [TauCeti.dysonSeries_zero]
      exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
    have heq := TauCeti.eq_mul_dysonSeries hp'_cont.neg hf t
    rw [h0, one_mul] at heq
    exact heq.symm
  have hint : ∀ t, variationalPropagatorInv
      (fun q : ℝ × (E × PUnit.{v + 1}) ↦ (F₀ (q.1, q.2.1), PUnit.unit))
      (fun s ↦ (x₀ z s, PUnit.unit)) t (F₁ (t, x₀ z t), PUnit.unit) =
      eL.toLinearIsometry (variationalPropagatorInv F₀ (x₀ z) t (F₁ (t, x₀ z t))) := fun t ↦ by
    change TauCeti.dysonSeries (-p') t (F₁ (t, x₀ z t), PUnit.unit) = _
    rw [hdyson t]
    rfl
  simp only [malkinBifurcationMap, malkinFullBifurcationMap, hint]
  rw [eL.toLinearIsometry.intervalIntegral_comp_comm]
  rfl

end MalkinPUnitBridge

/-! ### Monodromy block-zero identity and autonomous velocity degeneracy -/

section MonodromyBlockIdentity

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Differentiating a map $\Phi : E_1 \times E_2 \to E_1 \times E_2$ that fixes a differentiable
graph $\alpha' \mapsto (\alpha', \beta_0(\alpha'))$ near $\alpha$ shows that
$M = D\Phi(\alpha, \beta_0(\alpha))$ fixes every graph tangent vector $(v, B v)$. -/
theorem variationalPropagator_graph_eq {Φ : E₁ × E₂ → E₁ × E₂} {β₀ : E₁ → E₂}
    {M : (E₁ × E₂) →L[ℝ] (E₁ × E₂)} {B : E₁ →L[ℝ] E₂} {α : E₁}
    (hfix : ∀ᶠ α' in 𝓝 α, Φ (α', β₀ α') = (α', β₀ α'))
    (hβ : HasFDerivAt β₀ B α) (hΦ : HasFDerivAt Φ M (α, β₀ α)) (v : E₁) :
    M (v, B v) = (v, B v) := by
  have hlhs : HasFDerivAt (fun α' ↦ Φ (α', β₀ α'))
      (M.comp ((ContinuousLinearMap.id ℝ E₁).prod B)) α :=
    hΦ.comp α ((hasFDerivAt_id α).prodMk hβ)
  have hrhs : HasFDerivAt (fun α' ↦ (α', β₀ α')) ((ContinuousLinearMap.id ℝ E₁).prod B) α :=
    (hasFDerivAt_id α).prodMk hβ
  exact DFunLike.congr_fun ((hrhs.congr_of_eventuallyEq hfix).unique hlhs).symm v

/-- **Automatic vanishing of the upper-left monodromy defect block.** If a continuous linear
equivalence $M : (E_1 \times E_2) \simeq_L (E_1 \times E_2)$ fixes $(v, B(v))$ for every
$v \in E_1$ and its upper-right defect block
$\pi_1 \circ (\mathrm{id} - M^{-1}) \circ \iota_2$ vanishes, then its upper-left defect block
$\pi_1 \circ (\mathrm{id} - M^{-1}) \circ \iota_1$ vanishes as well. -/
theorem monodromyUpperLeft_eq_zero {M : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂)} {B : E₁ → E₂}
    (hfix : ∀ v : E₁, M (v, B v) = (v, B v))
    (hur : (ContinuousLinearMap.fst ℝ E₁ E₂).comp
      ((ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) = 0) :
    (ContinuousLinearMap.fst ℝ E₁ E₂).comp
      ((ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) = 0 := by
  ext v
  have hsymm : M.symm (v, B v) = (v, B v) := M.symm_apply_eq.2 (hfix v).symm
  have hsplit : (v, B v) = ContinuousLinearMap.inl ℝ E₁ E₂ v +
      ContinuousLinearMap.inr ℝ E₁ E₂ (B v) := by ext <;> simp
  have hsub : (ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap) (v, B v) = 0 := by
    simp [hsymm]
  rw [hsplit, map_add] at hsub
  have hfst := congrArg (ContinuousLinearMap.fst ℝ E₁ E₂) hsub
  have hur_v : (ContinuousLinearMap.fst ℝ E₁ E₂)
      ((ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap)
        (ContinuousLinearMap.inr ℝ E₁ E₂ (B v))) = 0 :=
    DFunLike.congr_fun hur (B v)
  rw [map_add, map_zero, hur_v, add_zero] at hfst
  simpa using hfst

/-- Under the hypotheses of `PaperLib.Dynamics.monodromyUpperLeft_eq_zero`, the entire first-factor
projection of the defect $\pi_1 \circ (\mathrm{id} - M^{-1})$ vanishes identically. -/
theorem fst_comp_sub_symm_eq_zero {M : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂)} {B : E₁ → E₂}
    (hfix : ∀ v : E₁, M (v, B v) = (v, B v))
    (hur : (ContinuousLinearMap.fst ℝ E₁ E₂).comp
      ((ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) = 0) :
    (ContinuousLinearMap.fst ℝ E₁ E₂).comp
      (ContinuousLinearMap.id ℝ (E₁ × E₂) - M.symm.toContinuousLinearMap) = 0 := by
  have hul := monodromyUpperLeft_eq_zero hfix hur
  ext v
  · exact DFunLike.congr_fun hul v
  · exact DFunLike.congr_fun hur v

/-- Specialization of `PaperLib.Dynamics.monodromyUpperLeft_eq_zero` to the variational propagator
`variationalPropagator F₀ x₀ T`. -/
theorem monodromyUpperLeft_variationalPropagator_eq_zero [CompleteSpace E₁] [CompleteSpace E₂]
    {F₀ : ℝ × (E₁ × E₂) → E₁ × E₂} {x₀ : ℝ → E₁ × E₂} {T : ℝ} {B : E₁ → E₂}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))
    (hfix : ∀ v : E₁, variationalPropagator F₀ x₀ T (v, B v) = (v, B v))
    (hur : monodromyUpperRight F₀ x₀ T = 0) :
    monodromyUpperLeft F₀ x₀ T = 0 :=
  monodromyUpperLeft_eq_zero (M := variationalPropagatorEquiv F₀ x₀ hF₀ T) hfix hur

/-- Specialization of `PaperLib.Dynamics.fst_comp_sub_symm_eq_zero` to `monodromyDefect F₀ x₀ T`: if
$\mathcal{M}(T)$ fixes $(v, B(v))$ for all $v \in E_1$ and `monodromyUpperRight F₀ x₀ T = 0`,
then $\pi_1 \circ \mathcal{D}(T) = 0$. -/
theorem fst_comp_monodromyDefect_eq_zero [CompleteSpace E₁] [CompleteSpace E₂]
    {F₀ : ℝ × (E₁ × E₂) → E₁ × E₂} {x₀ : ℝ → E₁ × E₂} {T : ℝ} {B : E₁ → E₂}
    (hF₀ : Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (x₀ s))
    (hfix : ∀ v : E₁, variationalPropagator F₀ x₀ T (v, B v) = (v, B v))
    (hur : monodromyUpperRight F₀ x₀ T = 0) :
    (ContinuousLinearMap.fst ℝ E₁ E₂).comp (monodromyDefect F₀ x₀ T) = 0 :=
  fst_comp_sub_symm_eq_zero (M := variationalPropagatorEquiv F₀ x₀ hF₀ T) hfix hur

end MonodromyBlockIdentity

noncomputable section AutonomousDegeneracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Autonomous propagator cocycle identity.** Along a time-shifted trajectory
$t \mapsto x_0(a, t + s)$ of an autonomous vector field $F_0$, the variational propagator factors
as $\mathcal{M}_{x_0(a, s)}(t) = \mathcal{M}_a(t + s) \circ \mathcal{M}_a(s)^{-1}$. -/
theorem variationalPropagator_autonomous_cocycle {F₀ : ℝ × E → E} {x₀ : E → ℝ → E}
    {a : E} (hF₀_aut : ∀ t x, F₀ (t, x) = F₀ (0, x))
    (hF₀_cont : Continuous fun t ↦ fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ a t))
    (s : ℝ) (hflow : ∀ t, x₀ (x₀ a s) t = x₀ a (t + s)) (t : ℝ) :
    variationalPropagator F₀ (x₀ (x₀ a s)) t =
      (variationalPropagator F₀ (x₀ a) (t + s)).comp (variationalPropagatorInv F₀ (x₀ a) s) := by
  let p : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ a τ)
  let p' : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ (x₀ a s) τ)
  have hp_eq : ∀ τ, p' τ = p (τ + s) := fun τ ↦ by
    have hfun : (fun x ↦ F₀ (τ, x)) = fun x ↦ F₀ (τ + s, x) := by
      ext x; rw [hF₀_aut τ x, hF₀_aut (τ + s) x]
    simp [p', p, hfun, hflow τ]
  have hp'_cont : Continuous p' := by
    rw [show p' = fun τ ↦ p (τ + s) from funext hp_eq]
    exact hF₀_cont.comp (continuous_id.add continuous_const)
  let f : ℝ → E →L[ℝ] E :=
    fun τ ↦ TauCeti.dysonSeriesLeft p (τ + s) * TauCeti.dysonSeries (-p) s
  have hf_deriv : ∀ τ, HasDerivAt f (p' τ * f τ) τ := fun τ ↦ by
    have hd := ((TauCeti.hasDerivAt_dysonSeriesLeft hF₀_cont (τ + s)).comp_add_const τ s).mul_const
      (TauCeti.dysonSeries (-p) s)
    simpa [f, hp_eq τ, mul_assoc] using hd
  have hf0 : f 0 = 1 := by simpa [f] using TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hF₀_cont s
  have heq := TauCeti.eq_dysonSeriesLeft_mul hp'_cont hf_deriv t
  rw [hf0, mul_one] at heq
  exact heq.symm

/-- Inverse propagator cocycle identity
$\mathcal{M}_{x_0(a, s)}(t)^{-1} = \mathcal{M}_a(s) \circ \mathcal{M}_a(t + s)^{-1}$ for an
autonomous vector field $F_0$. -/
theorem variationalPropagatorInv_autonomous_cocycle {F₀ : ℝ × E → E} {x₀ : E → ℝ → E}
    {a : E} (hF₀_aut : ∀ t x, F₀ (t, x) = F₀ (0, x))
    (hF₀_cont : Continuous fun t ↦ fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ a t))
    (s : ℝ) (hflow : ∀ t, x₀ (x₀ a s) t = x₀ a (t + s)) (t : ℝ) :
    variationalPropagatorInv F₀ (x₀ (x₀ a s)) t =
      (variationalPropagator F₀ (x₀ a) s).comp (variationalPropagatorInv F₀ (x₀ a) (t + s)) := by
  have hp'_cont : Continuous fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ (x₀ a s) τ) := by
    have hp_eq : (fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ (x₀ a s) τ)) =
        fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ + s, x)) (x₀ a (τ + s)) := by
      ext τ v
      have hfun : (fun x ↦ F₀ (τ, x)) = fun x ↦ F₀ (τ + s, x) := by
        ext x; rw [hF₀_aut τ x, hF₀_aut (τ + s) x]
      simp [hfun, hflow τ]
    rw [hp_eq]
    exact hF₀_cont.comp (continuous_id.add continuous_const)
  have hcoc := variationalPropagator_autonomous_cocycle hF₀_aut hF₀_cont s hflow t
  have hL := variationalPropagatorInv_comp hp'_cont t
  have hR : (variationalPropagator F₀ (x₀ (x₀ a s)) t).comp
      ((variationalPropagator F₀ (x₀ a) s).comp
        (variationalPropagatorInv F₀ (x₀ a) (t + s))) = ContinuousLinearMap.id ℝ E := by
    rw [hcoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (variationalPropagatorInv F₀ (x₀ a) s),
      variationalPropagatorInv_comp hF₀_cont s, ContinuousLinearMap.id_comp,
      variationalPropagator_comp_inv hF₀_cont (t + s)]
  calc variationalPropagatorInv F₀ (x₀ (x₀ a s)) t
      = (variationalPropagatorInv F₀ (x₀ (x₀ a s)) t).comp
          ((variationalPropagator F₀ (x₀ (x₀ a s)) t).comp
            ((variationalPropagator F₀ (x₀ a) s).comp
              (variationalPropagatorInv F₀ (x₀ a) (t + s)))) := by
        rw [hR, ContinuousLinearMap.comp_id]
    _ = ((variationalPropagatorInv F₀ (x₀ (x₀ a s)) t).comp
          (variationalPropagator F₀ (x₀ (x₀ a s)) t)).comp
            ((variationalPropagator F₀ (x₀ a) s).comp
              (variationalPropagatorInv F₀ (x₀ a) (t + s))) := by
        rw [← ContinuousLinearMap.comp_assoc]
    _ = (variationalPropagator F₀ (x₀ a) s).comp (variationalPropagatorInv F₀ (x₀ a) (t + s)) := by
        rw [hL, ContinuousLinearMap.id_comp]

/-- The spatial Fréchet derivative $D_z \phi_t(a)$ of a $C^2$ autonomous flow $\phi$ on an open
region $V \subseteq E$ coincides with the variational propagator along $t \mapsto \phi_t(a)$. -/
theorem fderiv_flow_eq_variationalPropagator {V : Set E} {v₀ : E → E}
    {ϕ : ℝ → E → E} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hv₀ : ContDiffOn ℝ 1 v₀ V)
    (hϕ_smooth : ContDiffOn ℝ 2 (Function.uncurry ϕ) (univ ×ˢ V))
    (hϕ_maps : ∀ t, MapsTo (ϕ t) V V)
    (hϕ_zero : ∀ z ∈ V, ϕ 0 z = z)
    (hϕ_ode : ∀ t, ∀ z ∈ V, HasDerivAt (fun τ ↦ ϕ τ z) (v₀ (ϕ t z)) t) (t : ℝ) :
    fderiv ℝ (ϕ t) a = variationalPropagator (fun p ↦ v₀ p.2) (fun s ↦ ϕ s a) t := by
  let Φ : ℝ × E → E := Function.uncurry ϕ
  have hUV : IsOpen (univ ×ˢ V : Set (ℝ × E)) := isOpen_univ.prod hV
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hΦ' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hUV).1
    (h2 ▸ hϕ_smooth)
  have hΦ_diff : ∀ s, ∀ z ∈ V, DifferentiableAt ℝ Φ (s, z) := fun s z hz ↦
    (hΦ'.1 (s, z) ⟨trivial, hz⟩).differentiableAt (hUV.mem_nhds ⟨trivial, hz⟩)
  have hDΦ_diff : ∀ s, ∀ z ∈ V, DifferentiableAt ℝ (fderiv ℝ Φ) (s, z) := fun s z hz ↦
    (hΦ'.2.2.contDiffAt (hUV.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
  have hM_cont : Continuous fun s ↦ fderiv ℝ v₀ (ϕ s a) := by
    have hv₀' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hV).1
      (by simpa using hv₀)
    have hc_orb : Continuous fun s ↦ ϕ s a :=
      continuous_iff_continuousAt.2 fun s ↦ (hϕ_ode s a ha).continuousAt
    exact (contDiffOn_zero.1 hv₀'.2.2).comp_continuous hc_orb fun s ↦ hϕ_maps s ha
  ext v
  have hw0 : fderiv ℝ (ϕ 0) a v = v := by
    have heq : ϕ 0 =ᶠ[𝓝 a] fun z ↦ z := by
      filter_upwards [hV.mem_nhds ha] with z hz using hϕ_zero z hz
    rw [heq.fderiv_eq, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hw_deriv : ∀ s, HasDerivAt (fun τ ↦ fderiv ℝ (ϕ τ) a v)
      (fderiv ℝ v₀ (ϕ s a) (fderiv ℝ (ϕ s) a v)) s := by
    intro s
    have hsymm : IsSymmSndFDerivAt ℝ Φ (s, a) :=
      (hϕ_smooth.contDiffAt (hUV.mem_nhds ⟨trivial, ha⟩)).isSymmSndFDerivAt (by simp)
    have hfderiv_ϕ : ∀ τ, ∀ z ∈ V,
        fderiv ℝ (ϕ τ) z = (fderiv ℝ Φ (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      fun τ z hz ↦ ((hΦ_diff τ z hz).hasFDerivAt.comp z
        ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))).fderiv
    have h_t : HasDerivAt (fun τ ↦ fderiv ℝ (ϕ τ) a v)
        (fderiv ℝ (fderiv ℝ Φ) (s, a) (1, 0) (0, v)) s := by
      have heq_s : (fun τ ↦ fderiv ℝ (ϕ τ) a v) =
          fun τ ↦ ContinuousLinearMap.apply ℝ E (0, v) (fderiv ℝ Φ (τ, a)) := by
        ext τ; rw [hfderiv_ϕ τ a ha]; rfl
      rw [heq_s]
      have hd2 := (hDΦ_diff s a ha).hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s a))
      exact (ContinuousLinearMap.apply ℝ E (0, v)).hasFDerivAt.comp_hasDerivAt s hd2
    have h_z_eq : (fun z ↦ v₀ (ϕ s z)) =ᶠ[𝓝 a] fun z ↦ fderiv ℝ Φ (s, z) (1, 0) := by
      filter_upwards [hV.mem_nhds ha] with z hz
      have h1 := (hΦ_diff s z hz).hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s z))
      exact (hϕ_ode s z hz).unique h1
    have h_z_lhs : HasFDerivAt (fun z ↦ fderiv ℝ Φ (s, z) (1, 0))
        (((ContinuousLinearMap.apply ℝ E (1, 0)).comp
          (fderiv ℝ (fderiv ℝ Φ) (s, a))).comp (ContinuousLinearMap.inr ℝ ℝ E)) a := by
      have hd2 := (hDΦ_diff s a ha).hasFDerivAt.comp a
        ((hasFDerivAt_const s a).prodMk (hasFDerivAt_id a))
      exact (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp a hd2
    have h_z_rhs : HasFDerivAt (fun z ↦ v₀ (ϕ s z))
        ((fderiv ℝ v₀ (ϕ s a)).comp (fderiv ℝ (ϕ s) a)) a := by
      have hv0_diff : DifferentiableAt ℝ v₀ (ϕ s a) :=
        (hv₀.contDiffAt (hV.mem_nhds (hϕ_maps s ha))).differentiableAt (by simp)
      have hϕ_diff : DifferentiableAt ℝ (ϕ s) a :=
        ((hΦ_diff s a ha).hasFDerivAt.comp a
          ((hasFDerivAt_const s a).prodMk (hasFDerivAt_id a))).differentiableAt
      exact hv0_diff.hasFDerivAt.comp a hϕ_diff.hasFDerivAt
    have h_eval := DFunLike.congr_fun ((h_z_lhs.congr_of_eventuallyEq h_z_eq).unique h_z_rhs) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.apply_apply] at h_eval
    rw [hsymm.eq (1, 0) (0, v)] at h_t
    rwa [h_eval] at h_t
  simpa [variationalPropagator, hw0] using TauCeti.eq_dysonSeriesLeft_apply hM_cont hw_deriv t

/-- On an open isochronous domain $V \subseteq E$ where $\phi_T(z) = z$ for all $z \in V$, the
monodromy operator $\mathcal{M}_a(T)$ equals $\mathrm{id}_E$ at every $a \in V$. -/
theorem variationalPropagator_period_eq_id_of_isochronous {V : Set E} {v₀ : E → E}
    {ϕ : ℝ → E → E} {T : ℝ} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hv₀ : ContDiffOn ℝ 1 v₀ V)
    (hϕ_smooth : ContDiffOn ℝ 2 (Function.uncurry ϕ) (univ ×ˢ V))
    (hϕ_maps : ∀ t, MapsTo (ϕ t) V V)
    (hϕ_zero : ∀ z ∈ V, ϕ 0 z = z)
    (hϕ_ode : ∀ t, ∀ z ∈ V, HasDerivAt (fun τ ↦ ϕ τ z) (v₀ (ϕ t z)) t)
    (hϕ_per : ∀ z ∈ V, ϕ T z = z) :
    variationalPropagator (fun p ↦ v₀ p.2) (fun s ↦ ϕ s a) T = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_flow_eq_variationalPropagator hV ha hv₀ hϕ_smooth hϕ_maps hϕ_zero hϕ_ode T]
  have heq : ϕ T =ᶠ[𝓝 a] fun z ↦ z := by
    filter_upwards [hV.mem_nhds ha] with z hz using hϕ_per z hz
  rw [heq.fderiv_eq, fderiv_fun_id]

/-- General shift-equivariance formula $\mathcal{F}(x_0(a, s)) = \mathcal{M}_a(s)\,\mathcal{F}(a)$
along a $T$-periodic trajectory of an autonomous system whose monodromy operator at $T$ is the
identity. -/
theorem malkinFullBifurcationMap_autonomous_shift_of_period_id {F₀ F₁ : ℝ × E → E}
    {x₀ : E → ℝ → E} {T : ℝ} {a : E}
    (hF₀_aut : ∀ t x, F₀ (t, x) = F₀ (0, x))
    (hF₁_aut : ∀ t x, F₁ (t, x) = F₁ (0, x))
    (hF₀_cont : Continuous fun t ↦ fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ a t))
    (hF₁_cont : Continuous fun t ↦ F₁ (t, x₀ a t))
    (hper_orb : Function.Periodic (x₀ a) T)
    (hM_id : variationalPropagator F₀ (x₀ a) T = ContinuousLinearMap.id ℝ E)
    (s : ℝ) (hflow : ∀ t, x₀ (x₀ a s) t = x₀ a (t + s)) :
    malkinFullBifurcationMap F₀ F₁ T x₀ (x₀ a s) =
      variationalPropagator F₀ (x₀ a) s (malkinFullBifurcationMap F₀ F₁ T x₀ a) := by
  have hp_per : Function.Periodic (fun t ↦ fderiv ℝ (fun x ↦ F₀ (t, x)) (x₀ a t)) T := fun t ↦ by
    have hfun : (fun x ↦ F₀ (t + T, x)) = fun x ↦ F₀ (t, x) := by
      ext x; rw [hF₀_aut (t + T) x, hF₀_aut t x]
    simp [hfun, hper_orb t]
  have hMinv_per : Function.Periodic (variationalPropagatorInv F₀ (x₀ a)) T := fun t ↦ by
    have hM_per : variationalPropagator F₀ (x₀ a) (t + T) = variationalPropagator F₀ (x₀ a) t := by
      rw [variationalPropagator_add_of_periodic hF₀_cont hp_per t, hM_id,
        ContinuousLinearMap.comp_id]
    calc variationalPropagatorInv F₀ (x₀ a) (t + T)
        = (variationalPropagatorInv F₀ (x₀ a) (t + T)).comp
            ((variationalPropagator F₀ (x₀ a) t).comp
              (variationalPropagatorInv F₀ (x₀ a) t)) := by
          rw [variationalPropagator_comp_inv hF₀_cont t, ContinuousLinearMap.comp_id]
      _ = ((variationalPropagatorInv F₀ (x₀ a) (t + T)).comp
            (variationalPropagator F₀ (x₀ a) (t + T))).comp
              (variationalPropagatorInv F₀ (x₀ a) t) := by
          rw [← hM_per, ContinuousLinearMap.comp_assoc]
      _ = variationalPropagatorInv F₀ (x₀ a) t := by
          rw [variationalPropagatorInv_comp hF₀_cont (t + T), ContinuousLinearMap.id_comp]
  let g : ℝ → E := fun u ↦ variationalPropagatorInv F₀ (x₀ a) u (F₁ (0, x₀ a u))
  have hF₁0_eq : (fun u ↦ F₁ (0, x₀ a u)) = fun u ↦ F₁ (u, x₀ a u) :=
    funext fun u ↦ (hF₁_aut u (x₀ a u)).symm
  have hg_cont : Continuous g :=
    (continuous_variationalPropagatorInv hF₀_cont).clm_apply (hF₁0_eq ▸ hF₁_cont)
  have hg_per : Function.Periodic g T := fun u ↦ by simp only [g, hMinv_per u, hper_orb u]
  have hint_shift : ∀ t, variationalPropagatorInv F₀ (x₀ (x₀ a s)) t
      (F₁ (t, x₀ (x₀ a s) t)) = variationalPropagator F₀ (x₀ a) s (g (t + s)) := fun t ↦ by
    rw [variationalPropagatorInv_autonomous_cocycle hF₀_aut hF₀_cont s hflow t, hflow t,
      hF₁_aut t]
    rfl
  have hint_base : ∀ t, variationalPropagatorInv F₀ (x₀ a) t (F₁ (t, x₀ a t)) = g t := fun t ↦ by
    rw [hF₁_aut t]
  have hgi : IntervalIntegrable (fun t ↦ g (t + s)) volume 0 T :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T
  simp only [malkinFullBifurcationMap, hint_shift, hint_base]
  rw [(variationalPropagator F₀ (x₀ a) s).intervalIntegral_comp_comm hgi]
  congr 1
  rw [intervalIntegral.integral_comp_add_right g s, zero_add, add_comm T s]
  simpa [zero_add] using hg_per.intervalIntegral_add_eq s 0

/-- **Autonomous shift equivariance on an open $C^2$ isochronous domain.** For an autonomous
perturbed system $\dot{x} = v_0(x) + \varepsilon v_1(x)$ whose unperturbed $C^2$ flow $\phi$ on an
open set $V \subseteq E$ has common period $T$, Malkin's full-dimensional bifurcation map satisfies
$\mathcal{F}(\phi_s(a)) = \mathcal{M}_a(s)\,\mathcal{F}(a)$ along every orbit in $V$. -/
theorem malkinFullBifurcationMap_autonomous_shift {V : Set E} {v₀ v₁ : E → E}
    {ϕ : ℝ → E → E} {T : ℝ} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hv₀ : ContDiffOn ℝ 1 v₀ V) (hv₁ : ContinuousOn v₁ V)
    (hϕ_smooth : ContDiffOn ℝ 2 (Function.uncurry ϕ) (univ ×ˢ V))
    (hϕ_maps : ∀ t, MapsTo (ϕ t) V V)
    (hϕ_zero : ∀ z ∈ V, ϕ 0 z = z)
    (hϕ_add : ∀ t r, ∀ z ∈ V, ϕ (t + r) z = ϕ t (ϕ r z))
    (hϕ_ode : ∀ t, ∀ z ∈ V, HasDerivAt (fun τ ↦ ϕ τ z) (v₀ (ϕ t z)) t)
    (hϕ_per : ∀ z ∈ V, ϕ T z = z) (s : ℝ) :
    malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T (Function.swap ϕ) (ϕ s a) =
      variationalPropagator (fun p ↦ v₀ p.2) (fun t ↦ ϕ t a) s
        (malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T (Function.swap ϕ) a) := by
  have hc_orb : Continuous fun t ↦ ϕ t a :=
    continuous_iff_continuousAt.2 fun t ↦ (hϕ_ode t a ha).continuousAt
  have hv₀' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hV).1
    (by simpa using hv₀)
  have hc_fv₀ : Continuous fun t ↦ fderiv ℝ v₀ (ϕ t a) :=
    (contDiffOn_zero.1 hv₀'.2.2).comp_continuous hc_orb fun t ↦ hϕ_maps t ha
  have hc_v₁ : Continuous fun t ↦ v₁ (ϕ t a) :=
    hv₁.comp_continuous hc_orb fun t ↦ hϕ_maps t ha
  have hper_orb : Function.Periodic (fun t ↦ ϕ t a) T := fun t ↦ by
    change ϕ (t + T) a = ϕ t a
    rw [hϕ_add t T a ha, hϕ_per a ha]
  have hM_id := variationalPropagator_period_eq_id_of_isochronous hV ha hv₀ hϕ_smooth hϕ_maps
    hϕ_zero hϕ_ode hϕ_per
  exact malkinFullBifurcationMap_autonomous_shift_of_period_id (x₀ := Function.swap ϕ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hc_fv₀ hc_v₁ hper_orb hM_id s
    (fun t ↦ (hϕ_add t s a ha).symm)

/-- **Autonomous velocity degeneracy.** At any zero $\mathcal{F}(a) = 0$ of the full-dimensional
Malkin bifurcation map on an open $C^2$ isochronous region $V \subseteq E$ where $\mathcal{F}$ is
Fréchet differentiable, $D\mathcal{F}(a)$ annihilates the unperturbed velocity $v_0(a)$. -/
theorem fderiv_malkinFullBifurcationMap_apply_velocity_eq_zero {V : Set E} {v₀ v₁ : E → E}
    {ϕ : ℝ → E → E} {T : ℝ} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hv₀ : ContDiffOn ℝ 1 v₀ V) (hv₁ : ContinuousOn v₁ V)
    (hϕ_smooth : ContDiffOn ℝ 2 (Function.uncurry ϕ) (univ ×ˢ V))
    (hϕ_maps : ∀ t, MapsTo (ϕ t) V V)
    (hϕ_zero : ∀ z ∈ V, ϕ 0 z = z)
    (hϕ_add : ∀ t r, ∀ z ∈ V, ϕ (t + r) z = ϕ t (ϕ r z))
    (hϕ_ode : ∀ t, ∀ z ∈ V, HasDerivAt (fun τ ↦ ϕ τ z) (v₀ (ϕ t z)) t)
    (hϕ_per : ∀ z ∈ V, ϕ T z = z)
    (hzero : malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T
      (Function.swap ϕ) a = 0)
    (hdiff : DifferentiableAt ℝ
      (malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T (Function.swap ϕ)) a) :
    fderiv ℝ (malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T
      (Function.swap ϕ)) a (v₀ a) = 0 := by
  let F := malkinFullBifurcationMap (fun p : ℝ × E ↦ v₀ p.2) (fun p : ℝ × E ↦ v₁ p.2) T
    (Function.swap ϕ)
  have hvel : HasDerivAt (fun s ↦ ϕ s a) (v₀ a) 0 := by
    simpa [hϕ_zero a ha] using hϕ_ode 0 a ha
  have hcomp : HasDerivAt (fun s ↦ F (ϕ s a)) (fderiv ℝ F a (v₀ a)) 0 := by
    have hdiff0 : HasFDerivAt F (fderiv ℝ F a) (ϕ 0 a) := by
      simpa [hϕ_zero a ha] using hdiff.hasFDerivAt
    exact hdiff0.comp_hasDerivAt 0 hvel
  have hconst : (fun s ↦ F (ϕ s a)) = fun _ ↦ 0 := by
    ext s
    have hshift := malkinFullBifurcationMap_autonomous_shift hV ha hv₀ hv₁ hϕ_smooth hϕ_maps
      hϕ_zero hϕ_add hϕ_ode hϕ_per s
    dsimp only [F]
    rw [hshift, hzero, map_zero]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (0 : E))

/-- At any non-equilibrium zero ($v_0(a) \neq 0$, $\mathcal{F}(a) = 0$) of the full-dimensional
Malkin map on an open $C^2$ isochronous region $V \subseteq E$, $D\mathcal{F}(a)$ is not
injective. -/
theorem not_injective_fderiv_malkinFullBifurcationMap_of_velocity_ne_zero {V : Set E}
    {v₀ v₁ : E → E} {ϕ : ℝ → E → E} {T : ℝ} {a : E}
    (hV : IsOpen V) (ha : a ∈ V) (hv₀ : ContDiffOn ℝ 1 v₀ V) (hv₁ : ContinuousOn v₁ V)
    (hϕ_smooth : ContDiffOn ℝ 2 (Function.uncurry ϕ) (univ ×ˢ V))
    (hϕ_maps : ∀ t, MapsTo (ϕ t) V V)
    (hϕ_zero : ∀ z ∈ V, ϕ 0 z = z)
    (hϕ_add : ∀ t r, ∀ z ∈ V, ϕ (t + r) z = ϕ t (ϕ r z))
    (hϕ_ode : ∀ t, ∀ z ∈ V, HasDerivAt (fun τ ↦ ϕ τ z) (v₀ (ϕ t z)) t)
    (hϕ_per : ∀ z ∈ V, ϕ T z = z)
    (hzero : malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T
      (Function.swap ϕ) a = 0)
    (hdiff : DifferentiableAt ℝ
      (malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T (Function.swap ϕ)) a)
    (hvel : v₀ a ≠ 0) :
    ¬ Function.Injective
      (fderiv ℝ (malkinFullBifurcationMap (fun p ↦ v₀ p.2) (fun p ↦ v₁ p.2) T
        (Function.swap ϕ)) a) := by
  intro hinj
  have h0 := fderiv_malkinFullBifurcationMap_apply_velocity_eq_zero hV ha hv₀ hv₁ hϕ_smooth
    hϕ_maps hϕ_zero hϕ_add hϕ_ode hϕ_per hzero hdiff
  exact hvel (hinj (h0.trans (map_zero _).symm))

end AutonomousDegeneracy

/-! ### Concrete non-degenerate planar benchmark systems on $\mathbb{R} \times \mathbb{R}$ -/

noncomputable section PlanarBenchmarks

/-- Unperturbed vector field $F_0(t, (\alpha, \beta)) = (0, \beta - 1)$ on
$\mathbb{R} \times \mathbb{R}$ admitting the isochronous line $\beta = 1$ with transverse
multiplier $e^{2\pi}$. -/
def splitIsochronousBenchmarkF₀ (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (0, p.2.2 - 1)

/-- Time-periodic perturbation $F_1(t, (\alpha, \beta)) = (\alpha + \cos t + \beta, \beta)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def splitIsochronousBenchmarkF₁ (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.2.1 + Real.cos p.1 + p.2.2, p.2.2)

/-- Isochronous reference family $x_0(\alpha, t) = (\alpha, 1)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def splitIsochronousBenchmarkOrbit (α : ℝ) (_ : ℝ) : ℝ × ℝ :=
  (α, 1)

/-- Joint non-degeneracy witness for the split Malkin setup on $\mathbb{R} \times \mathbb{R}$ at
period $2\pi$: the upper-right and upper-left monodromy defect blocks vanish, the lower-right
monodromy defect block evaluates on $1$ to $1 - e^{-2\pi} \neq 0$, Malkin's bifurcation map equals
$2\pi(\alpha + 1)$ with unique zero $\alpha = -1$, and its Fréchet derivative at $-1$ is
bijective. -/
theorem splitIsochronousBenchmark_spec (α : ℝ) :
    monodromyUpperRight splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) = 0 ∧
      monodromyUpperLeft splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) = 0 ∧
      monodromyLowerRight splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) 1 ≠ 0 ∧
      malkinBifurcationMap splitIsochronousBenchmarkF₀ splitIsochronousBenchmarkF₁
        (2 * Real.pi) splitIsochronousBenchmarkOrbit (-1) = 0 ∧
      Function.Bijective
        (fderiv ℝ (malkinBifurcationMap splitIsochronousBenchmarkF₀ splitIsochronousBenchmarkF₁
          (2 * Real.pi) splitIsochronousBenchmarkOrbit) (-1)) := by
  let P₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : ∀ a s, fderiv ℝ (fun x : ℝ × ℝ ↦ splitIsochronousBenchmarkF₀ (s, x))
      (splitIsochronousBenchmarkOrbit a s) = P₂ := fun a s ↦ by
    have hd := ((hasFDerivAt_const (0 : ℝ) (splitIsochronousBenchmarkOrbit a s)).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        (x := splitIsochronousBenchmarkOrbit a s)).sub_const 1))
    refine hd.fderiv.trans ?_
    exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [P₂]) (by simp [P₂])
  have hMinv : ∀ a t (u v : ℝ),
      variationalPropagatorInv splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit a) t (u, v) = (u, Real.exp (-t) * v) := by
    intro a t u v
    have hf : ∀ τ, HasDerivAt (fun r : ℝ ↦ (u, Real.exp (-r) * v))
        ((-P₂) (u, Real.exp (-τ) * v)) τ := fun τ ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-r) * v) (-(Real.exp (-τ) * v)) τ := by
        have h1 := ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg).mul_const v
        exact h1.congr_deriv (by ring)
      exact (HasDerivAt.prodMk (hasDerivAt_const τ u) hexp).congr_deriv (by simp [P₂])
    have heq := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ -P₂) continuous_const hf t
    have hleft_eq : TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ -P₂) t =
        variationalPropagatorInv splitIsochronousBenchmarkF₀
          (splitIsochronousBenchmarkOrbit a) t := by
      rw [TauCeti.dysonSeriesLeft_const, variationalPropagatorInv_const_linear (hA a) t, neg_smul,
        smul_neg]
    rw [hleft_eq] at heq
    simpa using heq.symm
  have hur : monodromyUpperRight splitIsochronousBenchmarkF₀
      (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) = 0 :=
    ContinuousLinearMap.ext fun v ↦ by simp [monodromyUpperRight, monodromyDefect, hMinv]
  have hul : monodromyUpperLeft splitIsochronousBenchmarkF₀
      (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) = 0 :=
    ContinuousLinearMap.ext fun v ↦ by simp [monodromyUpperLeft, monodromyDefect, hMinv]
  have hlr : monodromyLowerRight splitIsochronousBenchmarkF₀
      (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) 1 ≠ 0 := by
    have hexp_lt : Real.exp (-(2 * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    have hval : monodromyLowerRight splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit α) (2 * Real.pi) 1 = 1 - Real.exp (-(2 * Real.pi)) := by
      simp [monodromyLowerRight, monodromyDefect, hMinv]
    rw [hval]
    linarith
  have hmalkin : malkinBifurcationMap splitIsochronousBenchmarkF₀ splitIsochronousBenchmarkF₁
      (2 * Real.pi) splitIsochronousBenchmarkOrbit = fun a ↦ 2 * Real.pi * (a + 1) := by
    ext a
    have hint : ∀ t, variationalPropagatorInv splitIsochronousBenchmarkF₀
        (splitIsochronousBenchmarkOrbit a) t
        (splitIsochronousBenchmarkF₁ (t, splitIsochronousBenchmarkOrbit a t)) =
        (a + 1 + Real.cos t, Real.exp (-t)) := fun t ↦ by
      simp only [splitIsochronousBenchmarkF₁, splitIsochronousBenchmarkOrbit, hMinv, mul_one]
      exact Prod.ext (by ring) rfl
    have hci : IntervalIntegrable (fun t : ℝ ↦ (a + 1 + Real.cos t, Real.exp (-t)))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.add Real.continuous_cos).prodMk
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
    have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), (a + 1 + Real.cos t, Real.exp (-t))).1 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), (a + 1 + Real.cos t) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hci).symm
    rw [malkinBifurcationMap]
    simp_rw [hint]
    rw [h1, intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos,
      Real.sin_two_pi, Real.sin_zero, add_zero]
  refine ⟨hur, hul, hlr, by simp [hmalkin], ?_⟩
  rw [hmalkin]
  have hdf : HasFDerivAt (fun a : ℝ ↦ 2 * Real.pi * (a + 1))
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) (-1) := by
    simpa using (((hasFDerivAt_id (-1 : ℝ)).add_const (1 : ℝ)).const_mul (2 * Real.pi))
  rw [hdf.fderiv]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y / (2 * Real.pi), ?_⟩⟩
  · simpa [Real.pi_ne_zero] using hxy
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero]

/-- Counter-clockwise planar harmonic oscillator vector field $v_0(x, y) = (-y, x)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def ccwPlanarHarmonicVec (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2, z.1)

/-- Exact counter-clockwise $2\pi$-isochronous flow of `PaperLib.Dynamics.ccwPlanarHarmonicVec` on
$\mathbb{R} \times \mathbb{R}$. -/
def ccwPlanarHarmonicFlow (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos t - z.2 * Real.sin t, z.1 * Real.sin t + z.2 * Real.cos t)

/-- Cubic Stuart--Landau radial perturbation $v_1(x, y) = (x^2 + y^2 - 1)(x, y)$ on
$\mathbb{R} \times \mathbb{R}$ whose bifurcating limit cycle is the unit circle $x^2 + y^2 = 1$. -/
def stuartLandauPerturb (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 ^ 2 + z.2 ^ 2 - 1) * z.1, (z.1 ^ 2 + z.2 ^ 2 - 1) * z.2)

/-- Exact closed-form evaluation of Malkin's full-dimensional bifurcation map for the planar
Stuart--Landau oscillator: $\mathcal{F}_{\mathrm{full}}(x, y) = 2\pi(x^2 + y^2 - 1)(x, y)$. -/
theorem malkinFullBifurcationMap_stuartLandau_eq (z : ℝ × ℝ) :
    malkinFullBifurcationMap (fun p ↦ ccwPlanarHarmonicVec p.2) (fun p ↦ stuartLandauPerturb p.2)
        (2 * Real.pi) (Function.swap ccwPlanarHarmonicFlow) z =
      (2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2 - 1)) • z := by
  let J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA : ∀ s, fderiv ℝ ccwPlanarHarmonicVec (ccwPlanarHarmonicFlow s z) = J :=
    fun s ↦ (J.hasFDerivAt (x := ccwPlanarHarmonicFlow s z)).fderiv
  have hMinv : ∀ t (w : ℝ × ℝ),
      variationalPropagatorInv (fun p ↦ ccwPlanarHarmonicVec p.2)
        (fun s ↦ ccwPlanarHarmonicFlow s z)
        t w = ccwPlanarHarmonicFlow (-t) w := by
    intro t w
    have hf : ∀ τ, HasDerivAt (fun r ↦ ccwPlanarHarmonicFlow (-r) w)
        ((-J) (ccwPlanarHarmonicFlow (-τ) w)) τ := fun τ ↦ by
      have hc : HasDerivAt (fun r ↦ Real.cos (-r)) (Real.sin (-τ)) τ :=
        ((Real.hasDerivAt_cos (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv
          (by simp [Real.sin_neg])
      have hs : HasDerivAt (fun r ↦ Real.sin (-r)) (-Real.cos (-τ)) τ :=
        ((Real.hasDerivAt_sin (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv
          (by simp [Real.cos_neg])
      have h1 := (hc.const_mul w.1).sub (hs.const_mul w.2)
      have h2 := (hs.const_mul w.1).add (hc.const_mul w.2)
      exact (HasDerivAt.prodMk h1 h2).congr_deriv
        (Prod.ext (by simp [ccwPlanarHarmonicFlow, J])
          (by simp [ccwPlanarHarmonicFlow, J]; ring))
    have heq := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ -J) continuous_const hf t
    have hleft_eq : TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ -J) t =
        variationalPropagatorInv (fun p ↦ ccwPlanarHarmonicVec p.2)
          (fun s ↦ ccwPlanarHarmonicFlow s z) t := by
      rw [TauCeti.dysonSeriesLeft_const, variationalPropagatorInv_const_linear hA t, neg_smul,
        smul_neg]
    rw [hleft_eq] at heq
    simpa [ccwPlanarHarmonicFlow] using heq.symm
  have hint : ∀ t, variationalPropagatorInv (fun p ↦ ccwPlanarHarmonicVec p.2)
      (fun s ↦ ccwPlanarHarmonicFlow s z) t (stuartLandauPerturb (ccwPlanarHarmonicFlow t z)) =
      (z.1 ^ 2 + z.2 ^ 2 - 1) • z := fun t ↦ by
    rw [hMinv]
    have hrot : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hrad : (z.1 * Real.cos t - z.2 * Real.sin t) ^ 2 +
        (z.1 * Real.sin t + z.2 * Real.cos t) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      calc (z.1 * Real.cos t - z.2 * Real.sin t) ^ 2 +
            (z.1 * Real.sin t + z.2 * Real.cos t) ^ 2
          = (z.1 ^ 2 + z.2 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = z.1 ^ 2 + z.2 ^ 2 := by rw [hrot, mul_one]
    ext
    · simp only [ccwPlanarHarmonicFlow, stuartLandauPerturb, Real.cos_neg, Real.sin_neg,
        Prod.smul_fst, smul_eq_mul]
      rw [hrad]
      calc ((z.1 ^ 2 + z.2 ^ 2 - 1) * (z.1 * Real.cos t - z.2 * Real.sin t)) * Real.cos t -
            ((z.1 ^ 2 + z.2 ^ 2 - 1) * (z.1 * Real.sin t + z.2 * Real.cos t)) * (-Real.sin t)
          = (z.1 ^ 2 + z.2 ^ 2 - 1) * z.1 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = (z.1 ^ 2 + z.2 ^ 2 - 1) * z.1 := by rw [hrot, mul_one]
    · simp only [ccwPlanarHarmonicFlow, stuartLandauPerturb, Real.cos_neg, Real.sin_neg,
        Prod.smul_snd, smul_eq_mul]
      rw [hrad]
      calc ((z.1 ^ 2 + z.2 ^ 2 - 1) * (z.1 * Real.cos t - z.2 * Real.sin t)) * (-Real.sin t) +
            ((z.1 ^ 2 + z.2 ^ 2 - 1) * (z.1 * Real.sin t + z.2 * Real.cos t)) * Real.cos t
          = (z.1 ^ 2 + z.2 ^ 2 - 1) * z.2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = (z.1 ^ 2 + z.2 ^ 2 - 1) * z.2 := by rw [hrot, mul_one]
  simp only [malkinFullBifurcationMap, Function.swap, hint, intervalIntegral.integral_const,
    sub_zero, smul_smul]

/-- Joint non-vacuity and autonomous velocity-degeneracy witness on $\mathbb{R} \times \mathbb{R}$
at the unit-circle point $a = (1, 0)$: the velocity $v_0(1, 0) = (0, 1)$ is nonzero,
$\mathcal{F}_{\mathrm{full}}(1, 0) = 0$, the radial derivative
$D\mathcal{F}_{\mathrm{full}}(1, 0)(1, 0) = (4\pi, 0)$ is nonzero, yet the tangential derivative
$D\mathcal{F}_{\mathrm{full}}(1, 0)(v_0(1, 0))$ vanishes so $D\mathcal{F}_{\mathrm{full}}(1, 0)$ is
not injective. -/
theorem stuartLandau_autonomous_degeneracy_spec :
    let F := malkinFullBifurcationMap (fun p ↦ ccwPlanarHarmonicVec p.2)
      (fun p ↦ stuartLandauPerturb p.2) (2 * Real.pi) (Function.swap ccwPlanarHarmonicFlow)
    ccwPlanarHarmonicVec (1, 0) ≠ 0 ∧
      F (1, 0) = 0 ∧
      fderiv ℝ F (1, 0) (1, 0) = (4 * Real.pi, 0) ∧
      fderiv ℝ F (1, 0) (ccwPlanarHarmonicVec (1, 0)) = 0 ∧
      ¬ Function.Injective (fderiv ℝ F (1, 0)) := by
  intro F
  have hF_eq : F = fun z : ℝ × ℝ ↦ (2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2 - 1)) • z :=
    funext malkinFullBifurcationMap_stuartLandau_eq
  have hvel_ne : ccwPlanarHarmonicVec (1, 0) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    norm_num [ccwPlanarHarmonicVec] at this
  have hzero : F (1, 0) = 0 := by simp [hF_eq]
  have hscalar : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2 - 1))
      ((4 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) := by
    have hx : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
        ((2 * (1 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := ((1 : ℝ), (0 : ℝ)))).pow 2
    have hy : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
        ((2 * (0 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((1 : ℝ), (0 : ℝ)))).pow 2
    have hsum := ((hx.add hy).sub_const 1).const_mul (2 * Real.pi)
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
    simp; ring
  have hdF : HasFDerivAt F
      (((4 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 : ℝ), (0 : ℝ))) (1, 0) := by
    rw [hF_eq]
    refine (hscalar.smul (hasFDerivAt_id ((1 : ℝ), (0 : ℝ)))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp
  have hrad : fderiv ℝ F (1, 0) (1, 0) = (4 * Real.pi, 0) := by
    rw [hdF.fderiv]; ext <;> simp
  have htan : fderiv ℝ F (1, 0) (ccwPlanarHarmonicVec (1, 0)) = 0 := by
    rw [hdF.fderiv]; ext <;> simp [ccwPlanarHarmonicVec]
  refine ⟨hvel_ne, hzero, hrad, htan, fun hinj ↦ hvel_ne (hinj (htan.trans (map_zero _).symm))⟩

end PlanarBenchmarks

end PaperLib.Dynamics
