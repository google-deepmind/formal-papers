module

public import PaperLib.Probability.LargeDeviations.ActionFunctional.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The Freidlin–Wentzell Action Functional and Quasipotential

Admissible absolutely continuous paths on `[0, T]`, the Freidlin–Wentzell rate functional on
`EuclideanSpace ℝ (Fin d)`, structural properties ($C^1$ representation, concatenation additivity,
diffeomorphism covariance invariance, reversible gradient decomposition), the infinite-horizon
quasipotential, $C^1$-path density, local Lipschitz continuity, Lyapunov lower bounds, local minima
at competing equilibria, and the basin-boundary crossing barrier identity.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.IsACPathOn`, `PaperLib.ProbabilityTheory.fwActionWithDeriv`,
  `PaperLib.ProbabilityTheory.fwAction`, `PaperLib.ProbabilityTheory.fwActionC1`,
  `PaperLib.ProbabilityTheory.concatPath`,
  `PaperLib.ProbabilityTheory.fwQuasipotentialENNReal`,
  `PaperLib.ProbabilityTheory.fwQuasipotential`

## Main results

- `PaperLib.ProbabilityTheory.IsACPathOn.ae_eq`,
  `PaperLib.ProbabilityTheory.fwAction_eq_ofReal_fwActionWithDeriv`,
  `PaperLib.ProbabilityTheory.isACPathOn_derivWithin`,
  `PaperLib.ProbabilityTheory.fwAction_eq_ofReal_fwActionC1`,
  `PaperLib.ProbabilityTheory.fwActionC1_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.fwAction_of_isForwardOrbit`,
  `PaperLib.ProbabilityTheory.isACPathOn_concatPath`,
  `PaperLib.ProbabilityTheory.fwAction_concatPath`,
  `PaperLib.ProbabilityTheory.fwActionC1_comp_on`,
  `PaperLib.ProbabilityTheory.fwActionC1_comp_diffeo`,
  `PaperLib.ProbabilityTheory.fwActionWithDeriv_neg_gradient`,
  `PaperLib.ProbabilityTheory.fwActionC1_neg_gradient`
- `PaperLib.ProbabilityTheory.fwQuasipotential_eq_iInf_c1`,
  `PaperLib.ProbabilityTheory.fwQuasipotential_triangle`,
  `PaperLib.ProbabilityTheory.abs_fwQuasipotential_sub_le_of_convex_isCompact`,
  `PaperLib.ProbabilityTheory.locallyLipschitz_fwQuasipotential`,
  `PaperLib.ProbabilityTheory.continuous_fwQuasipotential`
- `PaperLib.ProbabilityTheory.fwQuasipotential_eq_zero_of_mem_basinOfAttraction`,
  `PaperLib.ProbabilityTheory.le_fwQuasipotential_of_lyapunov`,
  `PaperLib.ProbabilityTheory.fwQuasipotential_eq_zero_iff_of_lyapunov`,
  `PaperLib.ProbabilityTheory.isLocalMin_fwQuasipotential_of_competing_equilibrium`,
  `PaperLib.ProbabilityTheory.frontier_basinOfAttraction_nonempty`,
  `PaperLib.ProbabilityTheory.csInf_frontier_le_fwQuasipotential`,
  `PaperLib.ProbabilityTheory.fwQuasipotential_eq_csInf_frontier_basinOfAttraction`

## References

- Mark I. Freidlin and Alexander D. Wentzell, *Random Perturbations of Dynamical Systems*,
  Springer, 2012, doi:10.1007/978-3-642-25847-3.
- Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*,
  Springer, 2009, doi:10.1007/978-3-642-03311-7.
- Alexander D. Wentzell and Mark I. Freidlin, *On small random perturbations of dynamical systems*,
  Russian Math. Surveys, 1970, doi:10.1070/rm1970v025n01abeh001254.
- Detlef Dürr and Alexander Bach, *The Onsager-Machlup function as Lagrangian for the most
  probable path of a diffusion process*, Comm. Math. Phys., 1978, doi:10.1007/bf01609446.
* Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, et al., *Saddle
  avoidance of noise-induced transitions in multiscale systems*, arXiv:2311.10231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace PaperLib.ProbabilityTheory

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ

/-! ### 1. Admissible Paths and the Freidlin–Wentzell Action Functional -/

section ActionDefs
variable {d : ℕ} (T : ℝ) (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) (φ u : ℝ → Euc(d))

/-- `IsACPathOn T φ u` means `0 < T`, `u ∈ L²([0, T]; ℝ^d)`, and `φ t = φ 0 + ∫ s in 0..t, u s`
for all `t ∈ [0, T]`. -/
def IsACPathOn : Prop :=
  0 < T ∧ MemLp u 2 (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, φ t = φ 0 + ∫ s in (0 : ℝ)..t, u s

theorem isACPathOn_def : IsACPathOn T φ u = (0 < T ∧ MemLp u 2 (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, φ t = φ 0 + ∫ s in (0 : ℝ)..t, u s) := by rfl

@[grind =] theorem isACPathOn_iff : IsACPathOn T φ u ↔ 0 < T ∧
    MemLp u 2 (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, φ t = φ 0 + ∫ s in (0 : ℝ)..t, u s :=
  by rfl

/-- The Freidlin–Wentzell action `(1 / 2) ∫ t in 0..T, ‖u t - b (φ t)‖_{Q (φ t)}²` evaluated on an
explicit velocity witness `u`. -/
noncomputable def fwActionWithDeriv : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (u t - b (φ t))

theorem fwActionWithDeriv_def : fwActionWithDeriv T b Q = fun ψ v ↦
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (v t - b (ψ t)) := by rfl

@[grind =] theorem fwActionWithDeriv_apply : fwActionWithDeriv T b Q φ u =
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (u t - b (φ t)) := by rfl

@[simp, grind =] theorem fwActionWithDeriv_const_one :
    fwActionWithDeriv T b (fun _ ↦ (1 : Mat(d))) φ u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖u t - b (φ t)‖ ^ 2 := by simp [fwActionWithDeriv_apply]

/-- The extended-nonnegative Freidlin–Wentzell action functional `S_T[φ] ∈ ℝ≥0∞`, taking value `⊤`
when `φ` admits no `L²` weak-derivative witness with interval-integrable covariance-weighted
residual on `[0, T]`. -/
noncomputable def fwAction : ℝ≥0∞ :=
  ⨅ (v : ℝ → Euc(d))
    (_ : IsACPathOn T φ v ∧
      IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (v t - b (φ t))) volume 0 T),
    ENNReal.ofReal (fwActionWithDeriv T b Q φ v)

theorem fwAction_def : fwAction T b Q = fun ψ ↦
    ⨅ (v : ℝ → Euc(d))
      (_ : IsACPathOn T ψ v ∧
        IntervalIntegrable (fun t ↦ covNormSq Q (ψ t) (v t - b (ψ t))) volume 0 T),
      ENNReal.ofReal (fwActionWithDeriv T b Q ψ v) := by
  rfl

@[grind =] theorem fwAction_apply : fwAction T b Q φ =
    ⨅ (v : ℝ → Euc(d))
      (_ : IsACPathOn T φ v ∧
        IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (v t - b (φ t))) volume 0 T),
      ENNReal.ofReal (fwActionWithDeriv T b Q φ v) := by
  rfl

/-- The classical Freidlin–Wentzell action functional on `C¹([0, T]; ℝ^d)` paths, expressed via
`derivWithin φ (Set.Icc 0 T)`. -/
noncomputable def fwActionC1 : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (derivWithin φ (Icc 0 T) t - b (φ t))

theorem fwActionC1_def : fwActionC1 T b Q = fun ψ ↦
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (derivWithin ψ (Icc 0 T) t - b (ψ t)) := by
  rfl

@[grind =] theorem fwActionC1_apply : fwActionC1 T b Q φ =
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (derivWithin φ (Icc 0 T) t - b (φ t)) := by
  rfl

@[simp, grind =] theorem fwActionC1_const_one : fwActionC1 T b (fun _ ↦ (1 : Mat(d))) φ =
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖derivWithin φ (Icc 0 T) t - b (φ t)‖ ^ 2 := by
  simp [fwActionC1_apply]
end ActionDefs

section ACPathProps
variable {d : ℕ} {T : ℝ} {φ u u₁ u₂ : ℝ → Euc(d)}

private lemma memLp_two_of_continuousOn_Icc {a b : ℝ} {g : ℝ → Euc(d)}
    (hg : ContinuousOn g (Icc a b)) : MemLp g 2 (volume.restrict (Icc a b)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (memLp_top_of_bound (hg.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)).mono_exponent le_top

private lemma IsACPathOn.integrableOn (h : IsACPathOn T φ u) : IntegrableOn u (Icc 0 T) volume := by
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact h.2.1.integrable one_le_two

private lemma IsACPathOn.intervalIntegrable (h : IsACPathOn T φ u) :
    IntervalIntegrable u volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mpr h.integrableOn

/-- Every admissible path `φ` satisfying `IsACPathOn T φ u` is continuous on `[0, T]`. -/
theorem IsACPathOn.continuousOn (h : IsACPathOn T φ u) : ContinuousOn φ (Icc 0 T) := by
  have hint : IntegrableOn u (uIcc 0 T) volume := by rw [uIcc_of_le h.1.le]; exact h.integrableOn
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (Icc 0 T) := by
    rw [← uIcc_of_le h.1.le]; exact intervalIntegral.continuousOn_primitive_interval hint
  exact (continuousOn_const.add hprim).congr fun t ht ↦ h.2.2 t ht

private lemma IsACPathOn.ae_hasDerivAt_Ioo (h : IsACPathOn T φ u) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt φ (u t) t := by
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral h.intervalIntegrable] with t ht htIoo
  have hmem : t ∈ uIcc 0 T := by rw [uIcc_of_le h.1.le]; exact Ioo_subset_Icc_self htIoo
  have h0mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le h.1.le]; exact ⟨le_rfl, h.1.le⟩
  have hd : HasDerivAt (fun x ↦ φ 0 + ∫ s in (0 : ℝ)..x, u s) (u t) t := by
    simpa using (ht hmem 0 h0mem).const_add (φ 0)
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (Icc_mem_nhds htIoo.1 htIoo.2) fun x hx ↦ h.2.2 x hx)

/-- **Almost-everywhere uniqueness of weak derivatives**: any two `L²` weak derivatives of the same
admissible path `φ` on `[0, T]` coincide almost everywhere on `[0, T]`. -/
theorem IsACPathOn.ae_eq (hu₁ : IsACPathOn T φ u₁) (hu₂ : IsACPathOn T φ u₂) :
    u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂ := by
  rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu₁.ae_hasDerivAt_Ioo, hu₂.ae_hasDerivAt_Ioo] with t h₁ h₂ ht
  exact (h₁ ht).unique (h₂ ht)

/-- Whenever `IsACPathOn T φ u` holds and `t ↦ covNormSq Q (φ t) (u t - b (φ t))` is interval
integrable on `[0, T]`, `fwAction T b Q φ` equals `ENNReal.ofReal (fwActionWithDeriv T b Q φ u)`. -/
theorem fwAction_eq_ofReal_fwActionWithDeriv (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    (hu : IsACPathOn T φ u)
    (hint : IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T) :
    fwAction T b Q φ = ENNReal.ofReal (fwActionWithDeriv T b Q φ u) := by
  rw [fwAction_apply]
  refine le_antisymm (iInf₂_le u ⟨hu, hint⟩) (le_iInf₂ fun u' hu' ↦ (congrArg ENNReal.ofReal ?_).le)
  rw [fwActionWithDeriv_apply, fwActionWithDeriv_apply]; congr 1
  have hae : u =ᵐ[volume.restrict (uIoc 0 T)] u' := by
    rw [uIoc_of_le hu.1.le]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (hu.ae_eq hu'.1)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hae] with t ht ht_mem using by
    rw [ht ht_mem]

/-- Nonnegativity of `fwActionWithDeriv` when `0 ≤ T` and `Q` is pointwise positive definite. -/
theorem fwActionWithDeriv_nonneg (b : Euc(d) → Euc(d)) {Q : Euc(d) → Mat(d)} (φ u : ℝ → Euc(d))
    (hT : 0 ≤ T) (hQpos : ∀ x, (Q x).PosDef) : 0 ≤ fwActionWithDeriv T b Q φ u :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun t _ ↦ covNormSq_nonneg (hQpos (φ t)) _)

private lemma continuous_covNormSq_uncurry {Q : Euc(d) → Mat(d)} (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) : Continuous (fun p : Euc(d) × Euc(d) ↦ covNormSq Q p.1 p.2) :=
  continuousOn_univ.mp
    (by simpa using continuousOn_covNormSq (s := univ) hQ.continuousOn (fun x _ ↦ hQpos x))

/-- Interval integrability of the covariance-weighted kinetic-drift residual along any admissible
path when `b` and `Q` are continuous and `Q` is pointwise positive definite. -/
theorem intervalIntegrable_covNormSq_of_isACPathOn {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}
    (hu : IsACPathOn T φ u) (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) :
    IntervalIntegrable (fun t ↦ covNormSq Q (φ t) (u t - b (φ t))) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le]
  have hK : IsCompact (φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu.continuousOn
  obtain ⟨_, _, c₂, _, hray⟩ :=
    exists_rayleigh_bounds_covNormSq hK hQ.continuousOn (fun x _ ↦ hQpos x)
  have hv_mem := hu.2.1.sub (memLp_two_of_continuousOn_Icc (hb.comp_continuousOn hu.continuousOn))
  have hmeas := (continuous_covNormSq_uncurry hQ hQpos).comp_aestronglyMeasurable
    ((hu.continuousOn.aestronglyMeasurable measurableSet_Icc).prodMk hv_mem.aestronglyMeasurable)
  refine ((hv_mem.integrable_norm_pow two_ne_zero).const_mul c₂).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (covNormSq_nonneg (hQpos (φ t)) _)]
  exact (hray (φ t) ⟨t, ht, rfl⟩ (u t - b (φ t))).2
end ACPathProps

/-! ### 2. Fundamental Structural Identities of the Action Functional -/

section ActionC1AndForwardOrbits
variable {d : ℕ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}

private lemma continuousOn_covNormSq_c1 {T : ℝ} {φ : ℝ → Euc(d)} (hT : 0 < T)
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) :
    ContinuousOn (fun t ↦ covNormSq Q (φ t) (derivWithin φ (Icc 0 T) t - b (φ t))) (Icc 0 T) :=
  (continuous_covNormSq_uncurry hQ hQpos).comp_continuousOn <| hφ.continuousOn.prodMk
    ((hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).sub
      (hb.comp_continuousOn hφ.continuousOn))

/-- Every `C¹` path on `[0, T]` (`0 < T`) is admissible with weak derivative
`derivWithin φ (Set.Icc 0 T)`. -/
theorem isACPathOn_derivWithin {T : ℝ} {φ : ℝ → Euc(d)} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T))
    (hT : 0 < T) : IsACPathOn T φ (derivWithin φ (Icc 0 T)) := by
  refine ⟨hT, memLp_two_of_continuousOn_Icc
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl), fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  · have hftc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
      (hφ.mono (Icc_subset_Icc_right ht.2)) ht_pos.le
    have hcongr : ∫ s in (0 : ℝ)..t, derivWithin φ (Icc 0 T) s =
        ∫ s in (0 : ℝ)..t, derivWithin φ (Icc 0 t) s := by
      rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)),
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    rw [hcongr, hftc, add_sub_cancel]

/-- On `C¹([0, T]; ℝ^d)`, `fwAction T b Q φ` agrees with `ENNReal.ofReal (fwActionC1 T b Q φ)`. -/
theorem fwAction_eq_ofReal_fwActionC1 {T : ℝ} (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    {φ : ℝ → Euc(d)} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hT : 0 < T)
    (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) :
    fwAction T b Q φ = ENNReal.ofReal (fwActionC1 T b Q φ) :=
  fwAction_eq_ofReal_fwActionWithDeriv b Q (isACPathOn_derivWithin hφ hT)
    (intervalIntegrable_covNormSq_of_isACPathOn (isACPathOn_derivWithin hφ hT) hb hQ hQpos)

/-- Nonnegativity of `fwActionC1` when `0 ≤ T` and `Q` is pointwise positive definite. -/
theorem fwActionC1_nonneg {T : ℝ} (b : Euc(d) → Euc(d)) {Q : Euc(d) → Mat(d)} (φ : ℝ → Euc(d))
    (hT : 0 ≤ T) (hQpos : ∀ x, (Q x).PosDef) : 0 ≤ fwActionC1 T b Q φ :=
  fwActionWithDeriv_nonneg b φ (derivWithin φ (Icc 0 T)) hT hQpos

/-- **Zero-action characterization on `C¹([0, T]; ℝ^d)`**: `fwActionC1 T b Q φ = 0` if and only if
`derivWithin φ (Set.Icc 0 T) t = b (φ t)` for all `t ∈ [0, T]`. -/
theorem fwActionC1_eq_zero_iff {T : ℝ} {φ : ℝ → Euc(d)} (hT : 0 < T)
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) :
    fwActionC1 T b Q φ = 0 ↔ ∀ t ∈ Icc 0 T, derivWithin φ (Icc 0 T) t = b (φ t) := by
  let g : ℝ → ℝ := fun t ↦ covNormSq Q (φ t) (derivWithin φ (Icc 0 T) t - b (φ t))
  have hg_cont : ContinuousOn g (Icc 0 T) := continuousOn_covNormSq_c1 hT hφ hb hQ hQpos
  refine ⟨fun h0 t₀ ht₀ ↦ ?_, fun hode ↦ ?_⟩
  · have hint_zero : ∫ t in (0 : ℝ)..T, g t = 0 := by rw [fwActionC1_apply] at h0; linarith
    by_contra hne
    have hg_pos : 0 < g t₀ := (covNormSq_pos_iff (hQpos (φ t₀))).mpr (sub_ne_zero.mpr hne)
    obtain ⟨U, hUopen, ht₀U, hUsub⟩ :=
      mem_nhdsWithin.mp ((hg_cont t₀ ht₀).eventually (Ioi_mem_nhds hg_pos))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen t₀ ht₀U
    obtain ⟨ht₀0, ht₀T⟩ := ht₀
    let a : ℝ := max 0 (t₀ - δ / 2); let c : ℝ := min T (t₀ + δ / 2)
    have hac : a < c := by
      simp only [a, c, lt_min_iff, max_lt_iff]
      exact ⟨⟨hT, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have ha0 : 0 ≤ a := le_max_left 0 _; have hcT : c ≤ T := min_le_left T _
    have hpos_ac : 0 < ∫ t in a..c, g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hg_cont.mono (Icc_subset_Icc ha0 hcT)).intervalIntegrable_of_Icc hac.le) (fun s hs ↦ ?_)
        hac
      have hsball : s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 _).trans_lt hs.1],
          by linarith [hs.2.trans_le (min_le_right T _)]⟩
      exact hUsub ⟨hball hsball, ⟨ha0.trans hs.1.le, hs.2.le.trans hcT⟩⟩
    have hle_T := intervalIntegral.integral_mono_interval ha0 hac.le hcT
      (ae_of_all _ fun t ↦ covNormSq_nonneg (hQpos (φ t)) _)
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) hT.le)
    linarith
  · change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, g t = 0
    have hzero : ∫ t in (0 : ℝ)..T, g t = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht; simp [g, hode t ht]
    rw [hzero]; simp

/-- Every forward orbit `γ` of `b` has zero Freidlin–Wentzell action on `[0, T]` for `0 < T`. -/
theorem fwAction_of_isForwardOrbit {x₀ : Euc(d)} {γ : ℝ → Euc(d)} {T : ℝ}
    (hγ : IsForwardOrbit b x₀ γ) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hT : 0 < T) : fwAction T b Q γ = 0 := by
  obtain ⟨_, hγc, hγd⟩ := (isForwardOrbit_iff b x₀ γ).mp hγ
  have hd_on : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (b (γ t)) (Icc 0 T) t :=
    fun t ht ↦ (hγd t ht.1).mono Icc_subset_Ici_self
  have hderiv_eq : ∀ t ∈ Icc 0 T, derivWithin γ (Icc 0 T) t = b (γ t) :=
    fun t ht ↦ (hd_on t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hγ_c1 : ContDiffOn ℝ 1 γ (Icc 0 T) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
    exact ⟨fun t ht ↦ (hd_on t ht).differentiableWithinAt,
      (hb.comp_continuousOn (hγc.mono Icc_subset_Ici_self)).congr hderiv_eq⟩
  rw [fwAction_eq_ofReal_fwActionC1 b Q hγ_c1 hT hb hQ hQpos,
    (fwActionC1_eq_zero_iff hT hγ_c1 hb hQ hQpos).mpr hderiv_eq, ENNReal.ofReal_zero]
end ActionC1AndForwardOrbits

section Concatenation
variable {d : ℕ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}

/-- Concatenation `(φ₁ ⋆ φ₂)(t)` equal to `φ₁ t` for `t ≤ T₁` and `φ₂ (t - T₁)` for `T₁ < t`. -/
noncomputable def concatPath (T₁ : ℝ) (φ₁ φ₂ : ℝ → Euc(d)) (t : ℝ) : Euc(d) :=
  if t ≤ T₁ then φ₁ t else φ₂ (t - T₁)

theorem concatPath_def (T₁ : ℝ) (φ₁ φ₂ : ℝ → Euc(d)) :
    concatPath T₁ φ₁ φ₂ = fun t ↦ if t ≤ T₁ then φ₁ t else φ₂ (t - T₁) := by rfl

@[grind =] theorem concatPath_apply (T₁ : ℝ) (φ₁ φ₂ : ℝ → Euc(d)) (t : ℝ) :
    concatPath T₁ φ₁ φ₂ t = if t ≤ T₁ then φ₁ t else φ₂ (t - T₁) := by rfl

@[simp, grind =] theorem concatPath_of_le {T₁ t : ℝ} (φ₁ φ₂ : ℝ → Euc(d)) (ht : t ≤ T₁) :
    concatPath T₁ φ₁ φ₂ t = φ₁ t := by simp [concatPath, ht]

@[simp, grind =] theorem concatPath_of_gt {T₁ t : ℝ} (φ₁ φ₂ : ℝ → Euc(d)) (ht : T₁ < t) :
    concatPath T₁ φ₁ φ₂ t = φ₂ (t - T₁) := by simp [concatPath, ht.not_ge]

private lemma memLp_comp_add_on {a c shift : ℝ} {s : Set ℝ} {u : ℝ → Euc(d)} (hs : MeasurableSet s)
    (hmaps : ∀ t ∈ s, t + shift ∈ Icc a c) (hu : MemLp u 2 (volume.restrict (Icc a c))) :
    MemLp (fun t ↦ u (t + shift)) 2 (volume.restrict s) := by
  have hind := (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hu
  have hcomp := (hind.comp_measurePreserving
    (measurePreserving_add_right volume shift)).mono_measure (Measure.restrict_le_self (s := s))
  refine (memLp_congr_ae ?_).mp hcomp
  filter_upwards [ae_restrict_mem hs] with t ht using indicator_of_mem (s := Icc a c) (hmaps t ht) u

/-- Concatenation of admissible paths with matching junction `φ₁ T₁ = φ₂ 0` is admissible on
`[0, T₁ + T₂]` with weak derivative `concatPath T₁ u₁ u₂`. -/
theorem isACPathOn_concatPath {T₁ T₂ : ℝ} {φ₁ u₁ φ₂ u₂ : ℝ → Euc(d)} (hjoin : φ₁ T₁ = φ₂ 0)
    (hu₁ : IsACPathOn T₁ φ₁ u₁) (hu₂ : IsACPathOn T₂ φ₂ u₂) :
    IsACPathOn (T₁ + T₂) (concatPath T₁ φ₁ φ₂) (concatPath T₁ u₁ u₂) := by
  have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Ioc T₁ (T₁ + T₂) :=
    (Icc_union_Ioc_eq_Icc hu₁.1.le (by linarith [hu₂.1])).symm
  have hdisj : Disjoint (Icc 0 T₁) (Ioc T₁ (T₁ + T₂)) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1.not_ge h₁.2
  have hmem₁ : MemLp (concatPath T₁ u₁ u₂) 2 (volume.restrict (Icc 0 T₁)) :=
    (memLp_congr_ae <| by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using
      (concatPath_of_le u₁ u₂ ht.2).symm).mp hu₁.2.1
  have hshift₂ := memLp_comp_add_on (shift := -T₁) (s := Ioc T₁ (T₁ + T₂)) measurableSet_Ioc
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hu₂.2.1
  have hmem₂ : MemLp (concatPath T₁ u₁ u₂) 2 (volume.restrict (Ioc T₁ (T₁ + T₂))) := by
    refine (memLp_congr_ae ?_).mp hshift₂
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [sub_eq_add_neg] using (concatPath_of_gt u₁ u₂ ht.1).symm
  have hmem : MemLp (concatPath T₁ u₁ u₂) 2 (volume.restrict (Icc 0 (T₁ + T₂))) := by
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, memLp_add_measure]
    exact ⟨hmem₁, hmem₂⟩
  refine ⟨add_pos hu₁.1 hu₂.1, hmem, fun t ht ↦ ?_⟩
  rw [concatPath_of_le φ₁ φ₂ hu₁.1.le]
  by_cases hle : t ≤ T₁
  · rw [concatPath_of_le φ₁ φ₂ hle, hu₁.2.2 t ⟨ht.1, hle⟩]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact (concatPath_of_le u₁ u₂ (hs.2.trans hle)).symm
  · push Not at hle
    have hint_full : IntegrableOn (concatPath T₁ u₁ u₂) (Icc 0 (T₁ + T₂)) volume := by
      have : Fact (volume (Icc 0 (T₁ + T₂)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      exact hmem.integrable one_le_two
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hu₁.1.le).mpr
      (hint_full.mono_set (Icc_subset_Icc_right (by linarith [hu₂.1])))
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hle.le).mpr
      (hint_full.mono_set (Icc_subset_Icc hu₁.1.le ht.2))
    rw [concatPath_of_gt φ₁ φ₂ hle, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    have hc₁ : ∫ s in (0 : ℝ)..T₁, concatPath T₁ u₁ u₂ s = ∫ s in (0 : ℝ)..T₁, u₁ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu₁.1.le] at hs; exact concatPath_of_le u₁ u₂ hs.2
    have hc₂ : ∫ s in T₁..t, concatPath T₁ u₁ u₂ s = ∫ s in T₁..t, u₂ (s - T₁) := by
      rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using concatPath_of_gt u₁ u₂ hs.1
    rw [hc₁, hc₂, intervalIntegral.integral_comp_sub_right, sub_self, ← add_assoc,
      ← hu₁.2.2 T₁ ⟨hu₁.1.le, le_rfl⟩, hjoin,
      hu₂.2.2 (t - T₁) ⟨sub_nonneg.mpr hle.le, by linarith [ht.2]⟩]

/-- Explicit weak-derivative action additivity under path concatenation. -/
theorem fwActionWithDeriv_concatPath {T₁ T₂ : ℝ} {φ₁ u₁ φ₂ u₂ : ℝ → Euc(d)} (hjoin : φ₁ T₁ = φ₂ 0)
    (hu₁ : IsACPathOn T₁ φ₁ u₁) (hu₂ : IsACPathOn T₂ φ₂ u₂) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) :
    fwActionWithDeriv (T₁ + T₂) b Q (concatPath T₁ φ₁ φ₂) (concatPath T₁ u₁ u₂) =
      fwActionWithDeriv T₁ b Q φ₁ u₁ + fwActionWithDeriv T₂ b Q φ₂ u₂ := by
  have hcat := isACPathOn_concatPath hjoin hu₁ hu₂
  have hint_Icc := (intervalIntegrable_iff_integrableOn_Icc_of_le hcat.1.le).mp
    (intervalIntegrable_covNormSq_of_isACPathOn hcat hb hQ hQpos)
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hu₁.1.le).mpr
    (hint_Icc.mono_set (Icc_subset_Icc_right (by linarith [hu₂.1])))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hu₂.1])).mpr
    (hint_Icc.mono_set (Icc_subset_Icc hu₁.1.le le_rfl))
  rw [fwActionWithDeriv_apply, fwActionWithDeriv_apply, fwActionWithDeriv_apply,
    ← mul_add, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  congr 1; congr 1
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu₁.1.le] at ht; simp [concatPath_of_le _ _ ht.2]
  · have hle : T₁ ≤ T₁ + T₂ := by linarith [hu₂.1]
    have hshift : ∫ t in T₁..(T₁ + T₂), covNormSq Q (concatPath T₁ φ₁ φ₂ t)
          (concatPath T₁ u₁ u₂ t - b (concatPath T₁ φ₁ φ₂ t)) =
        ∫ t in T₁..(T₁ + T₂), covNormSq Q (φ₂ (t - T₁)) (u₂ (t - T₁) - b (φ₂ (t - T₁))) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [concatPath_of_gt _ _ ht.1]
    rw [hshift, intervalIntegral.integral_comp_sub_right
      (fun r ↦ covNormSq Q (φ₂ r) (u₂ r - b (φ₂ r))) T₁]; simp

private lemma isACPathOn_split_of_concatPath {T₁ T₂ : ℝ} {φ₁ φ₂ u : ℝ → Euc(d)}
    (hjoin : φ₁ T₁ = φ₂ 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hu : IsACPathOn (T₁ + T₂) (concatPath T₁ φ₁ φ₂) u) :
    IsACPathOn T₁ φ₁ u ∧ IsACPathOn T₂ φ₂ (fun s ↦ u (s + T₁)) := by
  have hu₁ : IsACPathOn T₁ φ₁ u := ⟨hT₁, hu.2.1.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_right (by linarith)) le_rfl), fun t ht ↦ by
      have heq := hu.2.2 t ⟨ht.1, by linarith [ht.2]⟩
      rwa [concatPath_of_le φ₁ φ₂ ht.2, concatPath_of_le φ₁ φ₂ hT₁.le] at heq⟩
  refine ⟨hu₁, hT₂, memLp_comp_add_on measurableSet_Icc
    (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hu.2.1, fun s hs ↦ ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp
  · have ht_gt : T₁ < T₁ + s := by linarith
    have heq := hu.2.2 (T₁ + s) ⟨by linarith, by linarith [hs.2]⟩
    rw [concatPath_of_gt φ₁ φ₂ ht_gt, add_sub_cancel_left, concatPath_of_le φ₁ φ₂ hT₁.le] at heq
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_gt.le).mpr
      (hu.integrableOn.mono_set (Icc_subset_Icc hT₁.le (by linarith [hs.2])))
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hu₁.intervalIntegrable hi₂,
      ← add_assoc, ← hu₁.2.2 T₁ ⟨hT₁.le, le_rfl⟩, hjoin]; congr 1
    rw [intervalIntegral.integral_comp_add_right u T₁, zero_add, add_comm T₁ s]

/-- **Concatenation additivity of the Freidlin–Wentzell action functional** on `ℝ≥0∞`. -/
theorem fwAction_concatPath {T₁ T₂ : ℝ} {φ₁ φ₂ : ℝ → Euc(d)} (hjoin : φ₁ T₁ = φ₂ 0)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) :
    fwAction (T₁ + T₂) b Q (concatPath T₁ φ₁ φ₂) = fwAction T₁ b Q φ₁ + fwAction T₂ b Q φ₂ := by
  by_cases h₁ : ∃ u₁, IsACPathOn T₁ φ₁ u₁
  · by_cases h₂ : ∃ u₂, IsACPathOn T₂ φ₂ u₂
    · obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
      have hcat := isACPathOn_concatPath hjoin hu₁ hu₂
      rw [fwAction_eq_ofReal_fwActionWithDeriv b Q hcat
          (intervalIntegrable_covNormSq_of_isACPathOn hcat hb hQ hQpos),
        fwAction_eq_ofReal_fwActionWithDeriv b Q hu₁
          (intervalIntegrable_covNormSq_of_isACPathOn hu₁ hb hQ hQpos),
        fwAction_eq_ofReal_fwActionWithDeriv b Q hu₂
          (intervalIntegrable_covNormSq_of_isACPathOn hu₂ hb hQ hQpos),
        fwActionWithDeriv_concatPath hjoin hu₁ hu₂ hb hQ hQpos,
        ENNReal.ofReal_add (fwActionWithDeriv_nonneg b φ₁ u₁ hT₁.le hQpos)
          (fwActionWithDeriv_nonneg b φ₂ u₂ hT₂.le hQpos)]
    · have htop₂ : fwAction T₂ b Q φ₂ = ⊤ :=
        iInf_eq_top.mpr fun u₂ ↦ iInf_eq_top.mpr fun hu₂ ↦ False.elim (h₂ ⟨u₂, hu₂.1⟩)
      have htop_cat : fwAction (T₁ + T₂) b Q (concatPath T₁ φ₁ φ₂) = ⊤ :=
        iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun hu ↦
          False.elim (h₂ ⟨_, (isACPathOn_split_of_concatPath hjoin hT₁ hT₂ hu.1).2⟩)
      rw [htop₂, htop_cat, add_top]
  · have htop₁ : fwAction T₁ b Q φ₁ = ⊤ :=
      iInf_eq_top.mpr fun u₁ ↦ iInf_eq_top.mpr fun hu₁ ↦ False.elim (h₁ ⟨u₁, hu₁.1⟩)
    have htop_cat : fwAction (T₁ + T₂) b Q (concatPath T₁ φ₁ φ₂) = ⊤ :=
      iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun hu ↦
        False.elim (h₁ ⟨_, (isACPathOn_split_of_concatPath hjoin hT₁ hT₂ hu.1).1⟩)
    rw [htop₁, htop_cat, top_add]
end Concatenation

section DiffeomorphismInvariance
variable {d : ℕ}

/-- `Matrix.toEuclideanLin (jacobianMatrix Ψ x)` represents `fderiv ℝ Ψ x` on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =] theorem toEuclideanLin_jacobianMatrix_apply (Ψ : Euc(d) → Euc(d)) (x v : Euc(d)) :
    toEuclideanLin (jacobianMatrix Ψ x) v = fderiv ℝ Ψ x v := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
    ext i; simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.single_apply]
  ext i; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [jacobianMatrix_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma covNormSq_pushforward_eq {Q QTilde : Euc(d) → Mat(d)} {Ψ : Euc(d) → Euc(d)}
    {x : Euc(d)} (hQ : jacobianMatrix Ψ x * Q x * (jacobianMatrix Ψ x)ᵀ = QTilde (Ψ x))
    (hdet : IsUnit (jacobianMatrix Ψ x).det) (w : Euc(d)) :
    covNormSq QTilde (Ψ x) (fderiv ℝ Ψ x w) = covNormSq Q x w := by
  let M : Mat(d) := jacobianMatrix Ψ x
  rw [← toEuclideanLin_jacobianMatrix_apply Ψ x w, covNormSq_apply, covInner_apply, ← hQ]
  change ⟪(toLpLin 2 2 M) w, (toLpLin 2 2 (M * Q x * Mᵀ)⁻¹) ((toLpLin 2 2 M) w)⟫_ℝ = covNormSq Q x w
  by_cases hQdet : IsUnit (Q x).det
  · have hinv : (M * Q x * Mᵀ)⁻¹ = (Mᵀ)⁻¹ * (Q x)⁻¹ * M⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have hMinv : M⁻¹ * M = 1 := nonsing_inv_mul M hdet
    have hMT_inv_eq : (Mᵀ)⁻¹ = (M⁻¹)ᵀ := (transpose_nonsing_inv M).symm
    have hadj : (M⁻¹)ᵀ = (M⁻¹)ᴴ := rfl
    rw [hinv, Matrix.mul_assoc, toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply (toLpLin 2 2 M⁻¹), ← toLpLin_mul_same, hMinv,
      toLpLin_one, LinearMap.id_apply, hMT_inv_eq, hadj]
    change ⟪(toLpLin 2 2 M) w, (toEuclideanLin M⁻¹ᴴ) ((toLpLin 2 2 (Q x)⁻¹) w)⟫_ℝ = _
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    change ⟪(toLpLin 2 2 M⁻¹) ((toLpLin 2 2 M) w), (toEuclideanLin (Q x)⁻¹) w⟫_ℝ = _
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hMinv, toLpLin_one, LinearMap.id_apply,
      ← covInner_apply, ← covNormSq_apply]
  · have hnot : ¬ IsUnit (M * Q x * Mᵀ).det := by
      rw [isUnit_iff_ne_zero] at hQdet
      rw [det_mul, det_mul, det_transpose, isUnit_iff_ne_zero]
      push Not at hQdet ⊢; rw [hQdet]; ring
    rw [nonsing_inv_apply_not_isUnit _ hnot, covNormSq_apply, covInner_apply,
      nonsing_inv_apply_not_isUnit _ hQdet]; simp

/-- **Domain-localized diffeomorphism covariance invariance** of `fwActionC1`: if `Ψ` is
differentiable on `U ⊇ φ '' [0, T]` with invertible Jacobian along `φ`, and `bTilde`, `QTilde`
satisfy the pushforward relations along `φ`, then
`fwActionC1 T bTilde QTilde (Ψ ∘ φ) = fwActionC1 T b Q φ`. -/
theorem fwActionC1_comp_on {T : ℝ} {b bTilde : Euc(d) → Euc(d)} {Q QTilde : Euc(d) → Mat(d)}
    {U : Set Euc(d)} {Ψ : Euc(d) → Euc(d)} {φ : ℝ → Euc(d)} (hT : 0 < T)
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hφU : φ '' Icc 0 T ⊆ U)
    (hΨ : ∀ x ∈ U, DifferentiableAt ℝ Ψ x)
    (hb : ∀ t ∈ Icc 0 T, bTilde (Ψ (φ t)) = fderiv ℝ Ψ (φ t) (b (φ t)))
    (hQ : ∀ t ∈ Icc 0 T,
      jacobianMatrix Ψ (φ t) * Q (φ t) * (jacobianMatrix Ψ (φ t))ᵀ = QTilde (Ψ (φ t)))
    (hdet : ∀ t ∈ Icc 0 T, IsUnit (jacobianMatrix Ψ (φ t)).det) :
    fwActionC1 T bTilde QTilde (Ψ ∘ φ) = fwActionC1 T b Q φ := by
  rw [fwActionC1_apply, fwActionC1_apply]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT.le] at ht
  have hd_eq : derivWithin (Ψ ∘ φ) (Icc 0 T) t = fderiv ℝ Ψ (φ t) (derivWithin φ (Icc 0 T) t) :=
    ((hΨ (φ t) (hφU ⟨t, ht, rfl⟩)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hφ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  simp only [Function.comp_apply, hd_eq, hb t ht, ← map_sub]
  exact covNormSq_pushforward_eq (hQ t ht) (hdet t ht) _

/-- **Global `C¹`-diffeomorphism covariance invariance** of `fwActionC1`: pushing forward `(b, Q)`
along a global `C¹` diffeomorphism `Ψ : ℝ^d ≃ ℝ^d` preserves `fwActionC1` on every `C¹` path. -/
theorem fwActionC1_comp_diffeo {T : ℝ} (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))
    {Ψ : Euc(d) ≃ Euc(d)} (hΨ : ContDiff ℝ 1 Ψ) (hΨ_symm : ContDiff ℝ 1 Ψ.symm)
    {φ : ℝ → Euc(d)} (hT : 0 < T) (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    fwActionC1 T (fun y ↦ fderiv ℝ Ψ (Ψ.symm y) (b (Ψ.symm y)))
      (fun y ↦ jacobianMatrix Ψ (Ψ.symm y) * Q (Ψ.symm y) * (jacobianMatrix Ψ (Ψ.symm y))ᵀ)
      (Ψ ∘ φ) = fwActionC1 T b Q φ := by
  have hdet_all (x : Euc(d)) : IsUnit (jacobianMatrix Ψ x).det := by
    have hid : HasFDerivAt (Ψ.symm ∘ Ψ) (ContinuousLinearMap.id ℝ _) x := by
      have heq : (Ψ.symm ∘ Ψ : Euc(d) → _) = id := funext Ψ.left_inv
      rw [heq]; exact hasFDerivAt_id x
    have hfderiv_eq := ((hΨ_symm.differentiable one_ne_zero (Ψ x)).hasFDerivAt.comp x
      (hΨ.differentiable one_ne_zero x).hasFDerivAt).unique hid
    have hmul_one : jacobianMatrix Ψ.symm (Ψ x) * jacobianMatrix Ψ x = 1 := by
      ext i j
      have hlin := congr_arg (fun L : Euc(d) →L[ℝ] Euc(d) ↦
        (L (EuclideanSpace.single j 1)).ofLp i) hfderiv_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hlin
      rw [← toEuclideanLin_jacobianMatrix_apply Ψ x,
        ← toEuclideanLin_jacobianMatrix_apply Ψ.symm (Ψ x), ← LinearMap.comp_apply,
        ← toLpLin_mul_same] at hlin
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using hlin
    exact IsUnit.of_mul_eq_one_right _ (by rw [← det_mul, hmul_one, det_one])
  exact fwActionC1_comp_on hT hφ (subset_univ _) (fun x _ ↦ hΨ.differentiable one_ne_zero x)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun t _ ↦ hdet_all (φ t))
end DiffeomorphismInvariance

section GradientDecomposition
variable {d : ℕ}

private lemma continuous_gradient_of_contDiff {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V) :
    Continuous (gradient V) := by
  have h := (InnerProductSpace.toDual ℝ Euc(d)).symm.continuous.comp
    (hV.continuous_fderiv one_ne_zero)
  refine h.congr fun x ↦ (InnerProductSpace.toDual ℝ Euc(d)).injective ?_
  rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, toDual_gradient]

private lemma integral_inner_gradient_eq_sub_of_isACPathOn {T : ℝ} {V : Euc(d) → ℝ}
    (hV : ContDiff ℝ 1 V) {φ u : ℝ → Euc(d)} (hu : IsACPathOn T φ u) :
    ∫ t in (0 : ℝ)..T, ⟪gradient V (φ t), u t⟫_ℝ = V (φ T) - V (φ 0) := by
  have hac_φ : AbsolutelyContinuousOnInterval φ 0 T := by
    have hac_norm := hu.intervalIntegrable.norm.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by rw [uIcc_of_le hu.1.le]; exact ⟨le_rfl, hu.1.le⟩)
    unfold AbsolutelyContinuousOnInterval at hac_norm ⊢
    refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hac_norm
    rw [eventually_inf_principal]; filter_upwards with E hE
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨ha, hb⟩ := hE.1 i hi; rw [uIcc_of_le hu.1.le] at ha hb
    have hi_a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hu.integrableOn.mono_set (Icc_subset_Icc_right ha.2))
    have hi_b := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      (hu.integrableOn.mono_set (Icc_subset_Icc_right hb.2))
    have hsub : φ (E.2 i).1 - φ (E.2 i).2 = ∫ s in (E.2 i).2..(E.2 i).1, u s := by
      rw [hu.2.2 _ ha, hu.2.2 _ hb, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_interval_sub_left hi_a hi_b]
    have hsub_norm : (∫ s in (0 : ℝ)..(E.2 i).1, ‖u s‖) - ∫ s in (0 : ℝ)..(E.2 i).2, ‖u s‖ =
        ∫ s in (E.2 i).2..(E.2 i).1, ‖u s‖ := by
      linarith [intervalIntegral.integral_interval_sub_left hi_a.norm hi_b.norm]
    rw [dist_eq_norm, hsub, Real.dist_eq, hsub_norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hK : IsCompact (φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu.continuousOn
  obtain ⟨R, hRsub⟩ := hK.isBounded.subset_closedBall (0 : Euc(d))
  obtain ⟨_, hlip⟩ := hV.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  have hmaps : MapsTo φ (uIcc 0 T) (Metric.closedBall 0 R) := by
    rw [uIcc_of_le hu.1.le]; exact fun t ht ↦ hRsub ⟨t, ht, rfl⟩
  change ∫ t in (0 : ℝ)..T, ⟪gradient V (φ t), u t⟫_ℝ = (V ∘ φ) T - (V ∘ φ) 0
  rw [← (hlip.comp_absolutelyContinuousOnInterval hmaps hac_φ).integral_deriv_eq_sub]
  have hne_T : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hu.ae_hasDerivAt_Ioo, hne_T] with t ht hne ht_uIoc
  rw [uIoc_of_le hu.1.le] at ht_uIoc
  have hd : HasDerivAt (V ∘ φ) ⟪gradient V (φ t), u t⟫_ℝ t := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    exact ((hV.differentiable one_ne_zero (φ t)).hasFDerivAt.comp_hasDerivAt t
      (ht ⟨ht_uIoc.1, ht_uIoc.2.lt_of_ne hne⟩)).congr_of_eventuallyEq Filter.EventuallyEq.rfl
  exact hd.deriv.symm

/-- **Gradient action decomposition** for admissible paths (`Q ≡ 1`, `b = -∇V`):
`S_T[φ] = (1 / 2) ∫_0^T ‖u_t - ∇V(φ_t)‖² dt + 2 (V(φ_T) - V(φ_0))`. -/
theorem fwActionWithDeriv_neg_gradient {T : ℝ} {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V)
    {φ u : ℝ → Euc(d)} (hu : IsACPathOn T φ u) :
    fwActionWithDeriv T (fun x ↦ -gradient V x) (fun _ ↦ 1) φ u =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖u t - gradient V (φ t)‖ ^ 2) +
        2 * (V (φ T) - V (φ 0)) := by
  have hg_mem : MemLp (fun t ↦ gradient V (φ t)) 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_continuousOn_Icc
      ((continuous_gradient_of_contDiff hV).comp_continuousOn hu.continuousOn)
  have hi_minus : IntervalIntegrable (fun t ↦ ‖u t - gradient V (φ t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
      ((hu.2.1.sub hg_mem).integrable_norm_pow two_ne_zero)
  have hi_plus : IntervalIntegrable (fun t ↦ ‖u t + gradient V (φ t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
      ((hu.2.1.add hg_mem).integrable_norm_pow two_ne_zero)
  have hi_inner : IntervalIntegrable (fun t ↦ 4 * ⟪gradient V (φ t), u t⟫_ℝ) volume 0 T :=
    (hi_plus.sub hi_minus).congr fun t _ ↦ by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm]; ring
  have hexpand : ∀ t, ‖u t - -gradient V (φ t)‖ ^ 2 =
      ‖u t - gradient V (φ t)‖ ^ 2 + 4 * ⟪gradient V (φ t), u t⟫_ℝ := fun t ↦ by
    rw [sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, real_inner_comm]; ring
  rw [fwActionWithDeriv_const_one]; simp_rw [hexpand]
  rw [intervalIntegral.integral_add hi_minus hi_inner, intervalIntegral.integral_const_mul,
    integral_inner_gradient_eq_sub_of_isACPathOn hV hu]; ring

/-- **Gradient action decomposition on `C¹([0, T]; ℝ^d)`** (`Q ≡ 1`, `b = -∇V`). -/
theorem fwActionC1_neg_gradient {T : ℝ} {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V) {φ : ℝ → Euc(d)}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hT : 0 < T) :
    fwActionC1 T (fun x ↦ -gradient V x) (fun _ ↦ 1) φ =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖derivWithin φ (Icc 0 T) t - gradient V (φ t)‖ ^ 2) +
        2 * (V (φ T) - V (φ 0)) :=
  fwActionWithDeriv_neg_gradient hV (isACPathOn_derivWithin hφ hT)

/-- Potential-barrier lower bound `2 * (V (φ T) - V (φ 0)) ≤ fwActionC1` on `C¹([0, T]; ℝ^d)`. -/
theorem le_fwActionC1_neg_gradient {T : ℝ} {V : Euc(d) → ℝ} (hV : ContDiff ℝ 1 V) {φ : ℝ → Euc(d)}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (hT : 0 < T) :
    2 * (V (φ T) - V (φ 0)) ≤ fwActionC1 T (fun x ↦ -gradient V x) (fun _ ↦ 1) φ := by
  rw [fwActionC1_neg_gradient hV hφ hT]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖derivWithin φ (Icc 0 T) t - gradient V (φ t)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _
  linarith
end GradientDecomposition

/-! ### 3. The Freidlin–Wentzell Quasipotential, Smooth Density, and Local Lipschitz Continuity -/

section QuasipotentialDefs
variable {d : ℕ} (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d)) (xR xF : Euc(d))

/-- The extended-nonnegative Freidlin–Wentzell quasipotential `V_{xR}(xF) ∈ ℝ≥0∞`, minimizing
`fwAction T b Q φ` over all horizons `T > 0` and paths `φ` from `xR` to `xF`. -/
noncomputable def fwQuasipotentialENNReal : ℝ≥0∞ :=
  ⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → Euc(d)) (_ : φ 0 = xR ∧ φ T = xF), fwAction T b Q φ

theorem fwQuasipotentialENNReal_def : fwQuasipotentialENNReal b Q = fun x y ↦
    ⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → Euc(d)) (_ : φ 0 = x ∧ φ T = y), fwAction T b Q φ := by rfl

@[grind =] theorem fwQuasipotentialENNReal_apply : fwQuasipotentialENNReal b Q xR xF =
    ⨅ (T : ℝ) (_ : 0 < T) (φ : ℝ → Euc(d)) (_ : φ 0 = xR ∧ φ T = xF), fwAction T b Q φ := by rfl

/-- The real-valued Freidlin–Wentzell quasipotential `V_{xR}(xF) = (V_{xR}(xF)).toReal`. -/
noncomputable def fwQuasipotential : ℝ := (fwQuasipotentialENNReal b Q xR xF).toReal

theorem fwQuasipotential_def : fwQuasipotential b Q = fun x y ↦
    (fwQuasipotentialENNReal b Q x y).toReal := by rfl

@[grind =] theorem fwQuasipotential_apply :
    fwQuasipotential b Q xR xF = (fwQuasipotentialENNReal b Q xR xF).toReal := by rfl
end QuasipotentialDefs

section QuasipotentialBasic
variable {d : ℕ} (b : Euc(d) → Euc(d)) (Q : Euc(d) → Mat(d))

private lemma contDiffOn_affine_segment {s : Set ℝ} (x y : Euc(d)) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ x + t • (y - x)) s := by
  have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  exact (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt,
    continuous_const.congr fun t ↦ ((hd t).deriv).symm⟩).contDiffOn

/-- `fwQuasipotentialENNReal b Q xR xF < ⊤` for all endpoints `xR, xF` when `b`, `Q` are
continuous and `Q` is pointwise positive definite, witnessed by the unit-time affine chord. -/
theorem fwQuasipotentialENNReal_lt_top (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) :
    fwQuasipotentialENNReal b Q xR xF < ⊤ := by
  let ψ : ℝ → Euc(d) := fun t ↦ xR + t • (xF - xR)
  exact (iInf₂_le_of_le 1 one_pos (iInf₂_le ψ ⟨by simp [ψ], by simp [ψ]⟩)).trans_lt (by
    rw [fwAction_eq_ofReal_fwActionC1 b Q (contDiffOn_affine_segment xR xF) one_pos hb hQ hQpos]
    exact ENNReal.ofReal_lt_top)

@[grind =] theorem ofReal_fwQuasipotential (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) :
    ENNReal.ofReal (fwQuasipotential b Q xR xF) = fwQuasipotentialENNReal b Q xR xF :=
  ENNReal.ofReal_toReal (fwQuasipotentialENNReal_lt_top b Q hb hQ hQpos xR xF).ne

/-- Nonnegativity `0 ≤ fwQuasipotential b Q xR xF`. -/
theorem fwQuasipotential_nonneg (xR xF : Euc(d)) : 0 ≤ fwQuasipotential b Q xR xF :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem fwQuasipotentialENNReal_self (x : Euc(d)) :
    fwQuasipotentialENNReal b Q x x = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  let C : ℝ := max (covNormSq Q x (-b x)) 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  let T : ℝ := (ε : ℝ) / C
  have hT : 0 < T := div_pos (ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)) hC
  let ψ : ℝ → Euc(d) := fun _ ↦ x
  have hu : IsACPathOn T ψ 0 :=
    ⟨hT, memLp_two_of_continuousOn_Icc continuousOn_const, fun t _ ↦ by simp [ψ]⟩
  have hint :
      IntervalIntegrable (fun t ↦ covNormSq Q (ψ t) ((0 : ℝ → Euc(d)) t - b (ψ t))) volume 0 T := by
    simp only [ψ, Pi.zero_apply, zero_sub]
    exact intervalIntegrable_const
  have hle : fwQuasipotentialENNReal b Q x x ≤ ENNReal.ofReal (fwActionWithDeriv T b Q ψ 0) := by
    rw [← fwAction_eq_ofReal_fwActionWithDeriv b Q hu hint]
    exact iInf₂_le_of_le T hT (iInf₂_le ψ ⟨rfl, rfl⟩)
  have hact : fwActionWithDeriv T b Q ψ 0 ≤ (ε : ℝ) := by
    rw [fwActionWithDeriv_apply]
    simp only [ψ, Pi.zero_apply, zero_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    nlinarith [hT.le, le_max_left (covNormSq Q x (-b x)) 1, div_mul_cancel₀ (ε : ℝ) hC.ne']
  rw [zero_add]; exact hle.trans ((ENNReal.ofReal_le_ofReal hact).trans (by simp))

/-- Zero self-cost `fwQuasipotential b Q x x = 0`. -/
@[simp, grind =] theorem fwQuasipotential_self (x : Euc(d)) : fwQuasipotential b Q x x = 0 := by
  simp [fwQuasipotential_apply]
end QuasipotentialBasic

section SmoothDensityAndLipschitz
variable {d : ℕ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}

private lemma fwQuasipotential_le_fwActionC1 (b : Euc(d) → Euc(d)) {T : ℝ} {ψ : ℝ → Euc(d)}
    {xR xF : Euc(d)} (hT : 0 < T) (hψ : ContDiffOn ℝ 1 ψ (Icc 0 T)) (h0 : ψ 0 = xR)
    (hTf : ψ T = xF) (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) :
    fwQuasipotential b Q xR xF ≤ fwActionC1 T b Q ψ := by
  rw [fwQuasipotential_apply, ← ENNReal.toReal_ofReal (fwActionC1_nonneg b ψ hT.le hQpos)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  rw [← fwAction_eq_ofReal_fwActionC1 b Q hψ hT hb hQ hQpos]
  exact iInf₂_le_of_le T hT (iInf₂_le ψ ⟨h0, hTf⟩)

private lemma sq_intervalIntegral_le {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, f s ^ 2 := by
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hf.integrable one_le_two)
  have hfsq : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
      (hf.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun s ↦ by simp [sq_abs])
  let I₁ : ℝ := ∫ s in (0 : ℝ)..T, f s; let m : ℝ := I₁ / T
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ sq_nonneg _
  have hm_const : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) volume 0 T := intervalIntegrable_const
  rw [intervalIntegral.integral_congr (g := fun s ↦ f s ^ 2 + (-2 * m * f s + m ^ 2))
      (fun s _ ↦ by ring),
    intervalIntegral.integral_add hfsq ((hfi.const_mul (-2 * m)).add hm_const),
    intervalIntegral.integral_add (hfi.const_mul (-2 * m)) hm_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hnn
  nlinarith [mul_nonneg hT.le hnn, div_mul_cancel₀ I₁ hT.ne']

private lemma covNormSq_sub_eq {y : Euc(d)} (hQy : (Q y).PosDef) (v w : Euc(d)) :
    covNormSq Q y (v - w) = covNormSq Q y v - 2 * covInner Q y v w + covNormSq Q y w := by
  have hsymm : (Q y).IsSymm := isHermitian_iff_isSymm.mp hQy.1
  rw [sub_eq_add_neg, covNormSq_apply, covInner_add_left, covInner_add_right, covInner_add_right,
    covInner_neg_left, covInner_neg_right, covInner_neg_left, covInner_neg_right, neg_neg,
    covInner_comm hsymm w v, ← covNormSq_apply, ← covNormSq_apply]; ring

private lemma covNormSq_young {y : Euc(d)} (hQy : (Q y).PosDef) {θ : ℝ} (hθ : 0 < θ)
    (v₁ v₂ : Euc(d)) :
    covNormSq Q y v₁ ≤ (1 + θ) * covNormSq Q y v₂ + (1 + θ⁻¹) * covNormSq Q y (v₁ - v₂) := by
  let s : ℝ := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hsq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  have hnn : 0 ≤ covNormSq Q y (s • v₂ - s⁻¹ • (v₁ - v₂)) := covNormSq_nonneg hQy _
  rw [covNormSq_sub_eq hQy, covNormSq_smul, covNormSq_smul, covInner_smul_left,
    covInner_smul_right, hsq, inv_pow, hsq] at hnn
  have hmul : s * (s⁻¹ * covInner Q y v₂ (v₁ - v₂)) = covInner Q y v₂ (v₁ - v₂) := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hexp₂ : covNormSq Q y v₁ =
      covNormSq Q y v₂ + 2 * covInner Q y v₂ (v₁ - v₂) + covNormSq Q y (v₁ - v₂) := by
    have hv : v₁ = v₂ - -(v₁ - v₂) := by abel
    conv_lhs => rw [hv]
    rw [covNormSq_sub_eq hQy, covInner_neg_right, covNormSq_neg]; ring
  linarith

private lemma exists_radius_covNormSq_sub_le (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef)
    {K : Set Euc(d)} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ₁ > 0, ∀ y₁ ∈ K, ∀ y₂ ∈ K, dist y₁ y₂ < ρ₁ → ∀ v : Euc(d),
      |covNormSq Q y₁ v - covNormSq Q y₂ v| ≤ κ * ‖v‖ ^ 2 := by
  obtain ⟨ρ₁, hρ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      (continuous_covNormSq_uncurry hQ hQpos).continuousOn) κ hκ
  refine ⟨ρ₁, hρ₁, fun y₁ hy₁ y₂ hy₂ hdist v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Euc(d) := ‖v‖⁻¹ • v
    have huS : u ∈ Metric.sphere (0 : Euc(d)) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    have hlt : |covNormSq Q y₁ u - covNormSq Q y₂ u| < κ := by
      simpa [Real.dist_eq] using huc (y₁, u) ⟨hy₁, huS⟩ (y₂, u) ⟨hy₂, huS⟩
        (by simp [Prod.dist_eq, hdist])
    have h1 : covNormSq Q y₁ v = ‖v‖ ^ 2 * covNormSq Q y₁ u := by
      conv_lhs => rw [hv_eq]; exact covNormSq_smul Q y₁ ‖v‖ u
    have h2 : covNormSq Q y₂ v = ‖v‖ ^ 2 * covNormSq Q y₂ u := by
      conv_lhs => rw [hv_eq]; exact covNormSq_smul Q y₂ ‖v‖ u
    rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), mul_comm]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg ‖v‖)

private lemma exists_continuous_mean_corrected_approx {T : ℝ} {φ u : ℝ → Euc(d)}
    (hu : IsACPathOn T φ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ ũ : ℝ → Euc(d), ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ Continuous ũ ∧ ψ 0 = φ 0 ∧ ψ T = φ T ∧
      (∀ t ∈ Icc 0 T, derivWithin ψ (Icc 0 T) t = ũ t) ∧
      (∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ ^ 2) ≤ 4 * δ ∧
      (∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ^ 2 ≤ 4 * T * δ) := by
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let u₀ : ℝ → Euc(d) := (Icc 0 T).indicator u
  have hu₀_mem : MemLp u₀ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hu.2.1
  obtain ⟨g, _, hg_int, hg_cont, hg_mem⟩ :=
    hu₀_mem.exists_hasCompactSupport_integral_rpow_sub_le two_pos hδ
  have hg_mem_Icc : MemLp g 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_continuousOn_Icc hg_cont.continuousOn
  have hg_err_Icc : (∫ s in (0 : ℝ)..T, ‖u s - g s‖ ^ 2) ≤ δ := by
    have hm := hu₀_mem.sub hg_mem; rw [ENNReal.ofReal_ofNat] at hm
    have htot_int : Integrable (fun s ↦ ‖u₀ s - g s‖ ^ (2 : ℝ)) volume :=
      (hm.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun s ↦ by simp)
    have hset_le := setIntegral_le_integral (s := Icc 0 T) htot_int
      (ae_of_all _ fun s ↦ by positivity)
    have heq_Icc : ∫ s in (0 : ℝ)..T, ‖u s - g s‖ ^ 2 =
        ∫ s in Icc 0 T, ‖u₀ s - g s‖ ^ (2 : ℝ) := by
      rw [intervalIntegral.integral_of_le hu.1.le, integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp [u₀]; rw [indicator_of_mem (s := Icc 0 T) (Ioc_subset_Icc_self hs) u, Real.rpow_two]
    linarith
  let c : Euc(d) := T⁻¹ • ((φ T - φ 0) - ∫ s in (0 : ℝ)..T, g s)
  let ũ : ℝ → Euc(d) := fun s ↦ g s + c
  have hũ_cont : Continuous ũ := hg_cont.add continuous_const
  have hc_norm_sq : ‖c‖ ^ 2 ≤ δ / T := by
    have hdiff_int : (φ T - φ 0) - ∫ s in (0 : ℝ)..T, g s = ∫ s in (0 : ℝ)..T, (u s - g s) := by
      have hsub_u : φ T - φ 0 = ∫ s in (0 : ℝ)..T, u s := by rw [hu.2.2 T ⟨hu.1.le, le_rfl⟩]; abel
      rw [hsub_u, ← intervalIntegral.integral_sub hu.intervalIntegrable
        (hg_cont.intervalIntegrable 0 T)]
    have hcs := sq_intervalIntegral_le (f := fun s ↦ ‖u s - g s‖) hu.1 (hu.2.1.sub hg_mem_Icc).norm
    have hsq_le : ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 ≤ (∫ s in (0 : ℝ)..T, ‖u s - g s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hu.1.le) 2
    have h1 : ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 ≤ T * δ :=
      hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_left hg_err_Icc hu.1.le))
    rw [show ‖c‖ ^ 2 = T⁻¹ ^ 2 * ‖∫ s in (0 : ℝ)..T, (u s - g s)‖ ^ 2 by
      rw [← hdiff_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), mul_pow]]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by field_simp [hu.1.ne'])
  have hũ_mem : MemLp ũ 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_continuousOn_Icc hũ_cont.continuousOn
  have hũ_err : (∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ ^ 2) ≤ 4 * δ := by
    have hi_lhs : IntervalIntegrable (fun s ↦ ‖ũ s - u s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
        ((hũ_mem.sub hu.2.1).integrable_norm_pow two_ne_zero)
    have hi_ug : IntervalIntegrable (fun s ↦ ‖u s - g s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
        ((hu.2.1.sub hg_mem_Icc).integrable_norm_pow two_ne_zero)
    have hpt : ∀ s, ‖ũ s - u s‖ ^ 2 ≤ 2 * ‖u s - g s‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun s ↦ by
      have htri : ‖ũ s - u s‖ ≤ ‖u s - g s‖ + ‖c‖ := by
        rw [show ũ s - u s = -(u s - g s) + c by dsimp [ũ]; abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u s - g s‖ - ‖c‖)]
    have hint_le := intervalIntegral.integral_mono_on hu.1.le hi_lhs
      ((hi_ug.const_mul 2).add intervalIntegrable_const) fun s _ ↦ hpt s
    rw [intervalIntegral.integral_add (hi_ug.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hint_le
    linarith [mul_le_mul_of_nonneg_left hc_norm_sq hu.1.le, mul_div_cancel₀ δ hu.1.ne']
  let ψ : ℝ → Euc(d) := fun t ↦ φ 0 + ∫ s in (0 : ℝ)..t, ũ s
  have hψ_deriv_all : ∀ t, HasDerivAt ψ (ũ t) t := fun t ↦ by
    simpa [ψ] using (hũ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (φ 0)
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Icc 0 T) := (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hψ_deriv_all t).differentiableAt,
      hũ_cont.congr fun t ↦ ((hψ_deriv_all t).deriv).symm⟩).contDiffOn
  have hψT : ψ T = φ T := by
    dsimp [ψ, ũ, c]
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_smul, mul_inv_cancel₀ hu.1.ne', one_smul]
    abel
  have hψ_unif : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ^ 2 ≤ 4 * T * δ := fun t ht ↦ by
    have hi_diff_norm : IntervalIntegrable (fun s ↦ ‖ũ s - u s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
        ((hũ_mem.sub hu.2.1).norm.integrable one_le_two)
    have hsub_eq : ψ t - φ t = ∫ s in (0 : ℝ)..t, (ũ s - u s) := by
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu.integrableOn.mono_set (Icc_subset_Icc_right ht.2))
      dsimp [ψ]; rw [hu.2.2 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hũ_cont.intervalIntegrable 0 t) hi₂]
    have h1 : ‖ψ t - φ t‖ ≤ ∫ s in (0 : ℝ)..T, ‖ũ s - u s‖ :=
      (hsub_eq ▸ intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun s ↦ norm_nonneg _) hi_diff_norm)
    have hcs := sq_intervalIntegral_le (f := fun s ↦ ‖ũ s - u s‖) hu.1 (hũ_mem.sub hu.2.1).norm
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (hcs.trans (by linarith [mul_le_mul_of_nonneg_left hũ_err hu.1.le]))
  exact ⟨ψ, ũ, hψ_c1, hũ_cont, by simp [ψ], hψT, fun t ht ↦
    (hψ_deriv_all t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu.1 t ht), hũ_err, hψ_unif⟩

private theorem exists_c1_fwActionC1_le_add_pos (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {T : ℝ} {φ u : ℝ → Euc(d)} (hu : IsACPathOn T φ u)
    {ε : ℝ} (hε : 0 < ε) : ∃ ψ : ℝ → Euc(d), ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = φ 0 ∧
      ψ T = φ T ∧ fwActionC1 T b Q ψ ≤ fwActionWithDeriv T b Q φ u + ε := by
  have hT_pos : 0 < T := hu.1
  have : Fact (volume (Icc 0 T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hK₀ : IsCompact (φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu.continuousOn
  obtain ⟨R, hRsub⟩ := hK₀.isBounded.subset_closedBall (0 : Euc(d))
  let K : Set Euc(d) := Metric.closedBall 0 (|R| + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (|R| + 1)
  have hφK : ∀ t ∈ Icc 0 T, φ t ∈ K := fun t ht ↦ by
    have hmem := Metric.mem_closedBall.mp (hRsub ⟨t, ht, rfl⟩)
    rw [Metric.mem_closedBall]; linarith [le_abs_self R]
  obtain ⟨_, _, c₂, hc₂, hray⟩ :=
    exists_rayleigh_bounds_covNormSq hK hQ.continuousOn (fun x _ ↦ hQpos x)
  let v₂ : ℝ → Euc(d) := fun t ↦ u t - b (φ t)
  have hv₂_mem : MemLp v₂ 2 (volume.restrict (Icc 0 T)) :=
    hu.2.1.sub (memLp_two_of_continuousOn_Icc (hb.comp_continuousOn hu.continuousOn))
  have hv₂_sq_int : IntervalIntegrable (fun t ↦ ‖v₂ t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
      (hv₂_mem.integrable_norm_pow two_ne_zero)
  have hcov_int := intervalIntegrable_covNormSq_of_isACPathOn hu hb hQ hQpos
  let I₀ : ℝ := ∫ t in (0 : ℝ)..T, covNormSq Q (φ t) (v₂ t)
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hT_pos.le fun t _ ↦ covNormSq_nonneg (hQpos (φ t)) _
  let N₂ : ℝ := ∫ t in (0 : ℝ)..T, ‖v₂ t‖ ^ 2
  have hN₂_nn : 0 ≤ N₂ := intervalIntegral.integral_nonneg hT_pos.le fun t _ ↦ sq_nonneg _
  let θ : ℝ := ε / (2 * (I₀ + 1)); have hθ : 0 < θ := div_pos hε (by positivity)
  have hterm₁ : (1 / 2 : ℝ) * (θ * I₀) < ε / 3 := by
    have hlt : θ * I₀ < ε / 2 := by
      dsimp [θ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  let κ : ℝ := ε / (2 * (1 + θ) * (N₂ + 1)); have hκ : 0 < κ := div_pos hε (by positivity)
  have hterm₂ : (1 / 2 : ℝ) * ((1 + θ) * (κ * N₂)) < ε / 3 := by
    have hle : (1 + θ) * (κ * N₂) ≤ ε / 2 := by
      have hden : 0 < 2 * (1 + θ) * (N₂ + 1) := by positivity
      rw [show (1 + θ) * (κ * N₂) = ε * ((1 + θ) * N₂) / (2 * (1 + θ) * (N₂ + 1)) by
        dsimp [κ]; ring, div_le_div_iff₀ hden two_pos]
      nlinarith [mul_nonneg hε.le hθ.le]
    linarith
  let C₃ : ℝ := (1 + θ⁻¹) * c₂; have hC₃ : 0 < C₃ := by positivity
  let ηb : ℝ := Real.sqrt (ε / (12 * C₃ * T))
  have hηb : 0 < ηb := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨ρ₁, hρ₁, hucQ⟩ := exists_radius_covNormSq_sub_le hQ hQpos hK hκ
  obtain ⟨ρ₂, hρ₂, hucb⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hb.continuousOn) ηb hηb
  let ρ : ℝ := min 1 (min ρ₁ ρ₂); have hρ : 0 < ρ := lt_min one_pos (lt_min hρ₁ hρ₂)
  let δ : ℝ := min (ρ ^ 2 / (8 * T)) (ε / (48 * C₃))
  obtain ⟨ψ, ũ, hψ_c1, hũ_cont, hψ0, hψT, hψ_dw, hũ_err, hψ_unif⟩ :=
    exists_continuous_mean_corrected_approx hu (lt_min (by positivity) (by positivity) : 0 < δ)
  refine ⟨ψ, hψ_c1, hψ0, hψT, ?_⟩
  have hdist_lt : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ < ρ := fun t ht ↦ by
    have h2 : 4 * T * δ ≤ ρ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity : (0 : ℝ) ≤ 4 * T)).trans_eq
        (by field_simp [hT_pos.ne']; ring)
    have hlt_sq : ‖ψ t - φ t‖ ^ 2 < ρ ^ 2 := by nlinarith [hψ_unif t ht, sq_pos_of_pos hρ]
    nlinarith [norm_nonneg (ψ t - φ t)]
  have hψK : ∀ t ∈ Icc 0 T, ψ t ∈ K := fun t ht ↦ by
    have hφ_mem : ‖φ t‖ ≤ R := by simpa [Metric.mem_closedBall] using hRsub ⟨t, ht, rfl⟩
    have hlt1 : ‖ψ t - φ t‖ < 1 := (hdist_lt t ht).trans_le (min_le_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_le_insert' (ψ t) (φ t), le_abs_self R]
  let v₁ : ℝ → Euc(d) := fun t ↦ ũ t - b (ψ t)
  have hv₁_cont : ContinuousOn v₁ (Icc 0 T) :=
    hũ_cont.continuousOn.sub (hb.comp_continuousOn hψ_c1.continuousOn)
  have hcov₁_int : IntervalIntegrable (fun t ↦ covNormSq Q (ψ t) (v₁ t)) volume 0 T :=
    ((continuous_covNormSq_uncurry hQ hQpos).comp_continuousOn
      (hψ_c1.continuousOn.prodMk hv₁_cont)).intervalIntegrable_of_Icc hT_pos.le
  have hpt_cov : ∀ t ∈ Icc 0 T, covNormSq Q (ψ t) (v₁ t) ≤
      (1 + θ) * covNormSq Q (φ t) (v₂ t) + (1 + θ) * (κ * ‖v₂ t‖ ^ 2) +
        C₃ * (2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2) := fun t ht ↦ by
    have hρ_le_ρ₂ : ρ ≤ ρ₂ := (min_le_right 1 (min ρ₁ ρ₂)).trans (min_le_right ρ₁ ρ₂)
    have hb_lt : ‖b (ψ t) - b (φ t)‖ < ηb := by
      simpa [dist_eq_norm] using hucb (ψ t) (hψK t ht) (φ t) (hφK t ht)
        (by rw [dist_eq_norm]; exact (hdist_lt t ht).trans_le hρ_le_ρ₂)
    have htri : ‖v₁ t - v₂ t‖ ≤ ‖ũ t - u t‖ + ηb := by
      rw [show v₁ t - v₂ t = (ũ t - u t) - (b (ψ t) - b (φ t)) by dsimp [v₁, v₂]; abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hv_diff : ‖v₁ t - v₂ t‖ ^ 2 ≤ 2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖ũ t - u t‖ - ηb)]
    have hρ_le_ρ₁ : ρ ≤ ρ₁ := (min_le_right 1 (min ρ₁ ρ₂)).trans (min_le_left ρ₁ ρ₂)
    have hshift_cov := (abs_le.mp (hucQ (ψ t) (hψK t ht) (φ t) (hφK t ht)
      (by rw [dist_eq_norm]; exact (hdist_lt t ht).trans_le hρ_le_ρ₁) (v₂ t))).2
    have hray_t := (hray (ψ t) (hψK t ht) (v₁ t - v₂ t)).2
    have hc₃_le : (1 + θ⁻¹) * covNormSq Q (ψ t) (v₁ t - v₂ t) ≤
        C₃ * (2 * ‖ũ t - u t‖ ^ 2 + 2 * ηb ^ 2) := by
      dsimp [C₃]
      linarith [mul_le_mul_of_nonneg_left hray_t (by positivity : (0 : ℝ) ≤ 1 + θ⁻¹),
        mul_le_mul_of_nonneg_left hv_diff hC₃.le]
    have hyoung := covNormSq_young (hQpos (ψ t)) hθ (v₁ t) (v₂ t)
    nlinarith [hθ.le]
  have hi_uerr := (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
    (((memLp_two_of_continuousOn_Icc hũ_cont.continuousOn).sub hu.2.1).integrable_norm_pow
      two_ne_zero)
  have hi_const_η : IntervalIntegrable (fun _ : ℝ ↦ 2 * ηb ^ 2) volume 0 T :=
    intervalIntegrable_const
  have hi_rhs₁ := hcov_int.const_mul (1 + θ)
  have hi_rhs₂ := (hv₂_sq_int.const_mul κ).const_mul (1 + θ)
  have hi_rhs₃ := ((hi_uerr.const_mul 2).add hi_const_η).const_mul C₃
  have hm := intervalIntegral.integral_mono_on hT_pos.le hcov₁_int
    ((hi_rhs₁.add hi_rhs₂).add hi_rhs₃) fun t ht ↦ hpt_cov t ht
  rw [intervalIntegral.integral_add (hi_rhs₁.add hi_rhs₂) hi_rhs₃,
    intervalIntegral.integral_add hi_rhs₁ hi_rhs₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi_uerr.const_mul 2) hi_const_η,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hm
  have hψ_act_eq : fwActionC1 T b Q ψ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (v₁ t) := by
    rw [fwActionC1_apply]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_pos.le] at ht; simp [v₁, hψ_dw t ht]
  have hterm₃_a : (1 / 2 : ℝ) * (C₃ * (2 * ∫ t in (0 : ℝ)..T, ‖ũ t - u t‖ ^ 2)) ≤ ε / 6 := by
    have hd2 : δ ≤ ε / (48 * C₃) := min_le_right _ _
    have h3 : C₃ * (8 * (ε / (48 * C₃))) = ε / 6 := by field_simp [hC₃.ne']; ring
    nlinarith [hC₃.le, hũ_err]
  have hterm₃_b : (1 / 2 : ℝ) * (C₃ * (T * (2 * ηb ^ 2))) = ε / 12 := by
    have hsq_η : ηb ^ 2 = ε / (12 * C₃ * T) := Real.sq_sqrt (by positivity)
    rw [hsq_η]; field_simp [hC₃.ne', hT_pos.ne']
  rw [hψ_act_eq, fwActionWithDeriv_apply]
  change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, covNormSq Q (ψ t) (v₁ t) ≤ (1 / 2 : ℝ) * I₀ + ε
  dsimp [I₀, N₂] at hm; linarith

private lemma fwQuasipotentialENNReal_eq_iInf_c1 (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) : fwQuasipotentialENNReal b Q xR xF =
      ⨅ (T : ℝ) (_ : 0 < T) (ψ : ℝ → Euc(d))
        (_ : ContDiffOn ℝ 1 ψ (Icc 0 T) ∧ ψ 0 = xR ∧ ψ T = xF),
        ENNReal.ofReal (fwActionC1 T b Q ψ) := by
  refine le_antisymm (le_iInf₂ fun T hT ↦ le_iInf₂ fun ψ ⟨hψ, h0, hTf⟩ ↦ ?_)
    (le_iInf₂ fun T hT ↦ le_iInf₂ fun φ ⟨h0, hTf⟩ ↦ ?_)
  · rw [← fwAction_eq_ofReal_fwActionC1 b Q hψ hT hb hQ hQpos]
    exact iInf₂_le_of_le T hT (iInf₂_le ψ ⟨h0, hTf⟩)
  · rw [fwAction_apply]
    refine le_iInf₂ fun u hu ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨ψ, hψ_c1, hψ0, hψT, hle⟩ :=
      exists_c1_fwActionC1_le_add_pos hb hQ hQpos hu.1
        (ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε))
    exact (iInf₂_le_of_le T hT (iInf₂_le ψ ⟨hψ_c1, hψ0.trans h0, hψT.trans hTf⟩)).trans
      ((ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans (by simp)))

/-- **`C¹`-path infimum characterization** of the real-valued Freidlin–Wentzell quasipotential over
the nonempty subtype of admissible `C¹` connecting trajectories. -/
theorem fwQuasipotential_eq_iInf_c1 (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR xF : Euc(d)) : fwQuasipotential b Q xR xF =
      ⨅ p : {p : ℝ × (ℝ → Euc(d)) //
          0 < p.1 ∧ ContDiffOn ℝ 1 p.2 (Icc 0 p.1) ∧ p.2 0 = xR ∧ p.2 p.1 = xF},
        fwActionC1 p.val.1 b Q p.val.2 := by
  let P := {p : ℝ × (ℝ → Euc(d)) //
    0 < p.1 ∧ ContDiffOn ℝ 1 p.2 (Icc 0 p.1) ∧ p.2 0 = xR ∧ p.2 p.1 = xF}
  have : Nonempty P := ⟨⟨(1, fun t ↦ xR + t • (xF - xR)), one_pos,
    contDiffOn_affine_segment xR xF, by simp, by simp⟩⟩
  have hbdd : BddBelow (range fun p : P ↦ fwActionC1 p.val.1 b Q p.val.2) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact fwActionC1_nonneg b p.val.2 p.property.1.le hQpos⟩
  refine le_antisymm (le_ciInf fun p ↦
    fwQuasipotential_le_fwActionC1 b p.property.1 p.property.2.1
      p.property.2.2.1 p.property.2.2.2 hb hQ hQpos) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices hle_enn : ENNReal.ofReal (⨅ p : P, fwActionC1 p.val.1 b Q p.val.2) ≤
      ENNReal.ofReal (fwQuasipotential b Q xR xF + ε) from
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (fwQuasipotential_nonneg b Q xR xF) hε.le)).mp hle_enn
  rw [ENNReal.ofReal_add (fwQuasipotential_nonneg b Q xR xF) hε.le,
    ofReal_fwQuasipotential b Q hb hQ hQpos, fwQuasipotentialENNReal_eq_iInf_c1 hb hQ hQpos]
  refine (le_iInf₂ fun T hT ↦ le_iInf₂ fun ψ ⟨hψ, h0, hTf⟩ ↦ ?_).trans le_self_add
  exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd ⟨(T, ψ), hT, hψ, h0, hTf⟩)

private lemma le_fwQuasipotential_iff_forall_c1 (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {xR xF : Euc(d)} {c : ℝ} :
    c ≤ fwQuasipotential b Q xR xF ↔ ∀ T > 0, ∀ ψ : ℝ → Euc(d),
      ContDiffOn ℝ 1 ψ (Icc 0 T) → ψ 0 = xR → ψ T = xF → c ≤ fwActionC1 T b Q ψ := by
  have : Nonempty {p : ℝ × (ℝ → Euc(d)) //
      0 < p.1 ∧ ContDiffOn ℝ 1 p.2 (Icc 0 p.1) ∧ p.2 0 = xR ∧ p.2 p.1 = xF} :=
    ⟨⟨(1, fun t ↦ xR + t • (xF - xR)), one_pos, contDiffOn_affine_segment xR xF, by simp, by simp⟩⟩
  rw [fwQuasipotential_eq_iInf_c1 hb hQ hQpos xR xF, le_ciInf_iff]
  · exact ⟨fun h T hT ψ hψ h0 hTf ↦ h ⟨(T, ψ), hT, hψ, h0, hTf⟩,
      fun h p ↦ h p.val.1 p.property.1 p.val.2 p.property.2.1
        p.property.2.2.1 p.property.2.2.2⟩
  · exact ⟨0, by rintro _ ⟨p, rfl⟩; exact fwActionC1_nonneg b p.val.2 p.property.1.le hQpos⟩

/-- **Triangle inequality** for the Freidlin–Wentzell quasipotential:
`V_{x₁}(x₃) ≤ V_{x₁}(x₂) + V_{x₂}(x₃)`. -/
theorem fwQuasipotential_triangle (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (x₁ x₂ x₃ : Euc(d)) :
    fwQuasipotential b Q x₁ x₃ ≤ fwQuasipotential b Q x₁ x₂ + fwQuasipotential b Q x₂ x₃ := by
  have henn : fwQuasipotentialENNReal b Q x₁ x₃ ≤
      fwQuasipotentialENNReal b Q x₁ x₂ + fwQuasipotentialENNReal b Q x₂ x₃ := by
    rw [fwQuasipotentialENNReal_apply b Q x₁ x₂]; simp_rw [ENNReal.iInf_add]
    refine le_iInf₂ fun T₁ hT₁ ↦ le_iInf₂ fun φ₁ ⟨h₁0, h₁T⟩ ↦ ?_
    rw [fwQuasipotentialENNReal_apply b Q x₂ x₃]; simp_rw [ENNReal.add_iInf]
    refine le_iInf₂ fun T₂ hT₂ ↦ le_iInf₂ fun φ₂ ⟨h₂0, h₂T⟩ ↦ ?_
    rw [← fwAction_concatPath (h₁T.trans h₂0.symm) hT₁ hT₂ hb hQ hQpos]
    exact iInf₂_le_of_le (T₁ + T₂) (add_pos hT₁ hT₂) (iInf₂_le (concatPath T₁ φ₁ φ₂)
      ⟨by rw [concatPath_of_le φ₁ φ₂ hT₁.le, h₁0],
        by rw [concatPath_of_gt φ₁ φ₂ (by linarith), add_sub_cancel_left, h₂T]⟩)
  have h12 := (fwQuasipotentialENNReal_lt_top b Q hb hQ hQpos x₁ x₂).ne
  have h23 := (fwQuasipotentialENNReal_lt_top b Q hb hQ hQpos x₂ x₃).ne
  rw [fwQuasipotential_apply, fwQuasipotential_apply, fwQuasipotential_apply,
    ← ENNReal.toReal_add h12 h23]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) henn

private lemma fwQuasipotential_le_on_convex_isCompact (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {K : Set Euc(d)} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) :
    ∃ L > 0, ∀ {y z : Euc(d)}, y ∈ K → z ∈ K → fwQuasipotential b Q y z ≤ L * ‖z - y‖ := by
  obtain ⟨M₀, hM₀⟩ := hKcomp.exists_bound_of_continuousOn hb.continuousOn
  let M : ℝ := max M₀ 0
  obtain ⟨_, _, c₂, hc₂, hray⟩ :=
    exists_rayleigh_bounds_covNormSq hKcomp hQ.continuousOn (fun x _ ↦ hQpos x)
  let L : ℝ := (1 / 2 : ℝ) * c₂ * (1 + M) ^ 2
  refine ⟨L, by positivity, fun {y z} hy hz ↦ ?_⟩
  rcases eq_or_ne y z with rfl | hyz
  · simp
  · let τ : ℝ := ‖z - y‖; have hτ : 0 < τ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz.symm)
    let ψ : ℝ → Euc(d) := fun s ↦ y + (s / τ) • (z - y)
    have hψ_deriv : ∀ s, HasDerivAt ψ (τ⁻¹ • (z - y)) s := fun s ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ r / τ) τ⁻¹ s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const τ⁻¹
      simpa [ψ] using (hd.smul_const (z - y)).const_add y
    have hψ_c1 : ContDiffOn ℝ 1 ψ (Icc 0 τ) := (contDiff_one_iff_deriv.mpr
      ⟨fun s ↦ (hψ_deriv s).differentiableAt,
        continuous_const.congr fun s ↦ ((hψ_deriv s).deriv).symm⟩).contDiffOn
    have hψ_K : ∀ s ∈ Icc 0 τ, ψ s ∈ K := fun s hs ↦ by
      rw [show ψ s = (1 - s / τ) • y + (s / τ) • z by
        dsimp [ψ]; rw [sub_smul, one_smul, smul_sub]; abel]
      exact hKconv hy hz (sub_nonneg.mpr ((div_le_one hτ).mpr hs.2)) (div_nonneg hs.1 hτ.le)
        (by ring)
    refine (fwQuasipotential_le_fwActionC1 b hτ hψ_c1 (by simp [ψ])
      (by simp [ψ, div_self hτ.ne']) hb hQ hQpos).trans ?_
    rw [fwActionC1_apply]
    have hpt : ∀ s ∈ Icc 0 τ,
        covNormSq Q (ψ s) (derivWithin ψ (Icc 0 τ) s - b (ψ s)) ≤ c₂ * (1 + M) ^ 2 := fun s hs ↦ by
      have hdw := (hψ_deriv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hτ s hs)
      have hnorm_dw : ‖derivWithin ψ (Icc 0 τ) s‖ = 1 := by
        rw [hdw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), inv_mul_cancel₀ hτ.ne']
      have hb_le : ‖b (ψ s)‖ ≤ M := (hM₀ (ψ s) (hψ_K s hs)).trans (le_max_left M₀ 0)
      have hres_le : ‖derivWithin ψ (Icc 0 τ) s - b (ψ s)‖ ≤ 1 + M :=
        (norm_sub_le _ _).trans (by linarith)
      exact (hray (ψ s) (hψ_K s hs) _).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hres_le 2) hc₂.le)
    have hint_le := intervalIntegral.integral_mono_on hτ.le
      ((continuousOn_covNormSq_c1 hτ hψ_c1 hb hQ hQpos).intervalIntegrable_of_Icc (μ := volume)
        hτ.le) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    dsimp [L, τ] at hint_le ⊢; linarith

/-- **Local Lipschitz bound on compact convex sets**: for every compact convex `K ⊆ ℝ^d`, there
exists `L > 0` uniformly in the reference point `xR` such that
`|V_{xR}(y) - V_{xR}(z)| ≤ L * ‖y - z‖` for all `y, z ∈ K`. -/
theorem abs_fwQuasipotential_sub_le_of_convex_isCompact (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {K : Set Euc(d)} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) :
    ∃ L > 0, ∀ (xR : Euc(d)) {y z : Euc(d)},
      y ∈ K → z ∈ K → |fwQuasipotential b Q xR y - fwQuasipotential b Q xR z| ≤ L * ‖y - z‖ := by
  obtain ⟨L, hL, hseg⟩ := fwQuasipotential_le_on_convex_isCompact hb hQ hQpos hKconv hKcomp
  refine ⟨L, hL, fun xR {y z} hy hz ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [fwQuasipotential_triangle hb hQ hQpos xR z y, hseg hz hy]
  · linarith [fwQuasipotential_triangle hb hQ hQpos xR y z, norm_sub_rev z y ▸ hseg hy hz]

/-- `y ↦ fwQuasipotential b Q xR y` is locally Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem locallyLipschitz_fwQuasipotential (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR : Euc(d)) : LocallyLipschitz (fwQuasipotential b Q xR) :=
  fun x₀ ↦ by
  obtain ⟨L, hL, hlip⟩ := abs_fwQuasipotential_sub_le_of_convex_isCompact hb hQ hQpos
    (convex_closedBall x₀ 1) (isCompact_closedBall x₀ 1)
  refine ⟨L.toNNReal, Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ one_pos,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm]; exact hlip xR hy hz

/-- Continuity of `y ↦ fwQuasipotential b Q xR y`. -/
theorem continuous_fwQuasipotential (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR : Euc(d)) : Continuous (fwQuasipotential b Q xR) :=
  (locallyLipschitz_fwQuasipotential hb hQ hQpos xR).continuous
end SmoothDensityAndLipschitz

/-! ### 4. Strict Lyapunov Positivity, Competing Minima, and Basin-Boundary Barrier -/

section MinimaAndBarrier
variable {d : ℕ} {b : Euc(d) → Euc(d)} {Q : Euc(d) → Mat(d)}

/-- **Zero-cost attraction**: every point `x` in the basin of attraction of `xStar` satisfies
`fwQuasipotential b Q x xStar = 0`. -/
theorem fwQuasipotential_eq_zero_of_mem_basinOfAttraction (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) {x xStar : Euc(d)} (hx : x ∈ basinOfAttraction b xStar) :
    fwQuasipotential b Q x xStar = 0 := by
  obtain ⟨γ, hγ, htend⟩ := (mem_basinOfAttraction_iff b xStar x).mp hx
  have hγ0 : γ 0 = x := ((isForwardOrbit_iff b x γ).mp hγ).1
  have hle_γ : ∀ t > (0 : ℝ), fwQuasipotential b Q x xStar ≤ fwQuasipotential b Q (γ t) xStar := by
    intro t ht
    have h0 : fwQuasipotentialENNReal b Q x (γ t) = 0 := le_antisymm
      ((iInf₂_le_of_le t ht (iInf₂_le γ ⟨hγ0, rfl⟩)).trans
        (fwAction_of_isForwardOrbit hγ hb hQ hQpos ht).le) zero_le
    have hx_γ : fwQuasipotential b Q x (γ t) = 0 := by simp [fwQuasipotential_apply, h0]
    linarith [fwQuasipotential_triangle hb hQ hQpos x (γ t) xStar]
  obtain ⟨L, _, hseg⟩ := fwQuasipotential_le_on_convex_isCompact hb hQ hQpos
    (convex_closedBall xStar 1) (isCompact_closedBall xStar 1)
  have htend_V : Tendsto (fun t ↦ fwQuasipotential b Q (γ t) xStar) atTop (nhds 0) :=
    squeeze_zero' (.of_forall fun t ↦ fwQuasipotential_nonneg b Q (γ t) xStar)
      ((htend.eventually (Metric.closedBall_mem_nhds xStar one_pos)).mono fun t ht ↦
        hseg ht (Metric.mem_closedBall_self zero_le_one))
      (by simpa using ((tendsto_const_nhds (x := xStar)).sub htend).norm.const_mul L)
  exact le_antisymm (ge_of_tendsto htend_V
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ hle_γ t ht))
    (fwQuasipotential_nonneg b Q x xStar)

/-- Monotonicity along basins: if `x ∈ basinOfAttraction b xStar`, then
`fwQuasipotential b Q xR xStar ≤ fwQuasipotential b Q xR x` for every reference point `xR`. -/
theorem fwQuasipotential_le_of_mem_basinOfAttraction (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (xR : Euc(d)) {x xStar : Euc(d)}
    (hx : x ∈ basinOfAttraction b xStar) :
    fwQuasipotential b Q xR xStar ≤ fwQuasipotential b Q xR x := by
  have htri := fwQuasipotential_triangle hb hQ hQpos xR x xStar
  rwa [fwQuasipotential_eq_zero_of_mem_basinOfAttraction hb hQ hQpos hx, add_zero] at htri

private lemma covInner_smul_toEuclideanLin {y : Euc(d)} (hQy : (Q y).PosDef) (α : ℝ)
    (v g : Euc(d)) : covInner Q y v (α • toEuclideanLin (Q y) g) = α * ⟪v, g⟫_ℝ := by
  have hinv_mul : (Q y)⁻¹ * Q y = 1 :=
    nonsing_inv_mul (Q y) (isUnit_iff_ne_zero.mpr hQy.det_pos.ne')
  rw [covInner_smul_right, covInner_apply]; congr 1
  change ⟪v, (toLpLin 2 2 (Q y)⁻¹) ((toLpLin 2 2 (Q y)) g)⟫_ℝ = ⟪v, g⟫_ℝ
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hinv_mul, toLpLin_one, LinearMap.id_apply]

private lemma exists_first_entry_Icc {T : ℝ} {S : Set ℝ} (hSsub : S ⊆ Icc 0 T)
    (hSclosed : IsClosed S) (h0 : (0 : ℝ) ∉ S) (hTS : T ∈ S) :
    ∃ τ ∈ Ioc 0 T, τ ∈ S ∧ (∀ s ∈ Ico 0 τ, s ∉ S) ∧ Filter.NeBot (nhdsWithin τ (Ioo 0 τ)) := by
  have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ (hSsub ht).1⟩
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S := hSclosed.csInf_mem ⟨T, hTS⟩ hSbdd
  have hτ_Icc := hSsub hτ_mem
  have hτ_pos : 0 < τ := hτ_Icc.1.lt_of_ne' fun h ↦ h0 (h ▸ hτ_mem)
  refine ⟨τ, ⟨hτ_pos, hτ_Icc.2⟩, hτ_mem, fun s hs hsS ↦ hs.2.not_ge (csInf_le hSbdd hsS), ?_⟩
  exact mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hτ_pos.ne]; exact ⟨hτ_pos.le, le_rfl⟩)

private lemma fwActionC1_mono_horizon {τ T : ℝ} {ψ : ℝ → Euc(d)} (hτ : 0 < τ) (hτT : τ ≤ T)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 T)) (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) : fwActionC1 τ b Q ψ ≤ fwActionC1 T b Q ψ := by
  have hT : 0 < T := hτ.trans_le hτT
  rw [fwActionC1_apply, fwActionC1_apply]
  have hcongr : ∫ t in (0 : ℝ)..τ, covNormSq Q (ψ t) (derivWithin ψ (Icc 0 τ) t - b (ψ t)) =
      ∫ t in (0 : ℝ)..τ, covNormSq Q (ψ t) (derivWithin ψ (Icc 0 T) t - b (ψ t)) := by
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hτT))]
  have hmono := intervalIntegral.integral_mono_interval le_rfl hτ.le hτT
    (ae_of_all _ fun t ↦ covNormSq_nonneg (hQpos (ψ t)) _)
    ((continuousOn_covNormSq_c1 hT hψ hb hQ hQpos).intervalIntegrable_of_Icc (μ := volume) hT.le)
  rw [hcongr]; linarith

/-- **Strict Lyapunov lower bound** on the Freidlin–Wentzell quasipotential: if `W` is a strict
local `C¹` subsolution of the Hamilton–Jacobi inequality on `{y | W y ≤ r₀}` around `xR`, then
`α * min (W x) r₀ ≤ fwQuasipotential b Q xR x` for all `x`. -/
theorem le_fwQuasipotential_of_lyapunov {W : Euc(d) → ℝ} {xR : Euc(d)} {r₀ α : ℝ}
    (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ y, (Q y).PosDef) (hW : ContDiff ℝ 1 W)
    (hW0 : W xR = 0) (hWpos : ∀ y ≠ xR, 0 < W y) (hr₀ : 0 < r₀) (hα : 0 < α)
    (hlyap : ∀ y, W y ≤ r₀ →
      ⟪gradient W y, b y⟫_ℝ + (α / 2) * ⟪gradient W y, toEuclideanLin (Q y) (gradient W y)⟫_ℝ ≤ 0)
    (x : Euc(d)) : α * min (W x) r₀ ≤ fwQuasipotential b Q xR x := by
  rw [le_fwQuasipotential_iff_forall_c1 hb hQ hQpos]
  intro T hT ψ hψ hψ0 hψT
  rcases eq_or_ne x xR with rfl | hx_ne
  · rw [hW0, min_eq_left hr₀.le, mul_zero]; exact fwActionC1_nonneg b ψ hT.le hQpos
  · let m : ℝ := min (W x) r₀
    have hm_pos : 0 < m := lt_min (hWpos x hx_ne) hr₀; have hm_r₀ : m ≤ r₀ := min_le_right _ _
    have hWψ_cont : ContinuousOn (fun t ↦ W (ψ t)) (Icc 0 T) :=
      hW.continuous.comp_continuousOn hψ.continuousOn
    obtain ⟨τ, ⟨hτ_pos, hτT⟩, hτ_mem, hnot_before, hneBot⟩ := exists_first_entry_Icc
      (S := Icc 0 T ∩ (fun t ↦ W (ψ t)) ⁻¹' Ici m) inter_subset_left
      (hWψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (fun h0 ↦ by have : m ≤ W (ψ 0) := h0.2; rw [hψ0, hW0] at this; linarith)
      ⟨⟨hT.le, le_rfl⟩, by change m ≤ W (ψ T); rw [hψT]; exact min_le_left _ _⟩
    have hlt_before : ∀ s ∈ Ico 0 τ, W (ψ s) < m := fun s hs ↦
      lt_of_not_ge fun hge ↦ hnot_before s hs ⟨⟨hs.1, hs.2.le.trans hτT⟩, hge⟩
    have hWτ_le : W (ψ τ) ≤ m := le_of_tendsto
      ((hWψ_cont τ hτ_mem.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτT)))
      ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun s hs ↦
        (hlt_before s ⟨hs.1.le, hs.2⟩).le)
    have hWτ_eq : W (ψ τ) = m := le_antisymm hWτ_le hτ_mem.2
    have hW_sub : ∀ t ∈ Icc 0 τ, W (ψ t) ≤ r₀ := fun t ht ↦
      ht.2.eq_or_lt.elim (fun h ↦ h ▸ hWτ_eq.le.trans hm_r₀)
        fun h ↦ (hlt_before t ⟨ht.1, h⟩).le.trans hm_r₀
    have hψ_τ := hψ.mono (Icc_subset_Icc_right hτT)
    have hftc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
      (hW.contDiffOn.comp hψ_τ (mapsTo_univ _ _)) hτ_pos.le
    have hchain_ae : ∫ t in (0 : ℝ)..τ, derivWithin (W ∘ ψ) (Icc 0 τ) t =
        ∫ t in (0 : ℝ)..τ, ⟪gradient W (ψ t), derivWithin ψ (Icc 0 τ) t⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hτ_pos.le, intervalIntegral.integral_of_le hτ_pos.le,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hψ_at := (((hψ_τ t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt
        one_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hcomp_at : HasDerivAt (W ∘ ψ) ⟪gradient W (ψ t), derivWithin ψ (Icc 0 τ) t⟫_ℝ t := by
        rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
        exact ((hW.differentiable one_ne_zero (ψ t)).hasFDerivAt.comp_hasDerivAt t
          hψ_at).congr_of_eventuallyEq Filter.EventuallyEq.rfl
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hcomp_at.deriv]
    have hpt_hjb : ∀ t ∈ Icc 0 τ, α * ⟪gradient W (ψ t), derivWithin ψ (Icc 0 τ) t⟫_ℝ ≤
        (1 / 2 : ℝ) * covNormSq Q (ψ t) (derivWithin ψ (Icc 0 τ) t - b (ψ t)) := fun t ht ↦ by
      let y := ψ t; let u_res := derivWithin ψ (Icc 0 τ) t - b y
      let g := gradient W y; let w := α • toEuclideanLin (Q y) g
      have hQy := hQpos y; have hnn : 0 ≤ covNormSq Q y (u_res - w) := covNormSq_nonneg hQy _
      have hw_sq : covNormSq Q y w = α ^ 2 * ⟪g, toEuclideanLin (Q y) g⟫_ℝ := by
        rw [covNormSq_apply, covInner_smul_toEuclideanLin hQy α w g]
        dsimp [w]; rw [real_inner_smul_left, real_inner_comm]; ring
      have h1 : ⟪u_res, g⟫_ℝ = ⟪g, derivWithin ψ (Icc 0 τ) t⟫_ℝ - ⟪g, b y⟫_ℝ := by
        dsimp [u_res]; rw [real_inner_comm, inner_sub_right]
      rw [covNormSq_sub_eq hQy, covInner_smul_toEuclideanLin hQy α u_res g, hw_sq, h1] at hnn
      have hmul_lyap :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le) (hlyap y (hW_sub t ht))
      dsimp [y, u_res, g] at hnn hmul_lyap ⊢; linarith
    have hlhs_cont : ContinuousOn
        (fun t ↦ α * ⟪gradient W (ψ t), derivWithin ψ (Icc 0 τ) t⟫_ℝ) (Icc 0 τ) :=
      continuousOn_const.mul <| ContinuousOn.inner
        ((continuous_gradient_of_contDiff hW).comp_continuousOn hψ_τ.continuousOn)
        (hψ_τ.continuousOn_derivWithin (uniqueDiffOn_Icc hτ_pos) le_rfl)
    have hint_τ := intervalIntegral.integral_mono_on hτ_pos.le
      (hlhs_cont.intervalIntegrable_of_Icc (μ := volume) hτ_pos.le)
      (((continuousOn_covNormSq_c1 hτ_pos hψ_τ hb hQ hQpos).intervalIntegrable_of_Icc
        (μ := volume) hτ_pos.le).const_mul (1 / 2)) hpt_hjb
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hchain_ae,
      hftc, ← fwActionC1_apply] at hint_τ
    simp only [Function.comp_apply, hWτ_eq, hψ0, hW0, sub_zero] at hint_τ
    exact hint_τ.trans (fwActionC1_mono_horizon hτ_pos hτT hψ hb hQ hQpos)

/-- **Strict Lyapunov zero characterization**: under the local Lyapunov hypothesis around `xR`,
`fwQuasipotential b Q xR x = 0 ↔ x = xR`. -/
theorem fwQuasipotential_eq_zero_iff_of_lyapunov {W : Euc(d) → ℝ} {xR : Euc(d)} {r₀ α : ℝ}
    (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ y, (Q y).PosDef) (hW : ContDiff ℝ 1 W)
    (hW0 : W xR = 0) (hWpos : ∀ y ≠ xR, 0 < W y) (hr₀ : 0 < r₀) (hα : 0 < α)
    (hlyap : ∀ y, W y ≤ r₀ →
      ⟪gradient W y, b y⟫_ℝ + (α / 2) * ⟪gradient W y, toEuclideanLin (Q y) (gradient W y)⟫_ℝ ≤ 0)
    {x : Euc(d)} : fwQuasipotential b Q xR x = 0 ↔ x = xR := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ fwQuasipotential_self b Q xR⟩
  by_contra hne
  linarith [mul_pos hα (lt_min (hWpos x hne) hr₀),
    le_fwQuasipotential_of_lyapunov hb hQ hQpos hW hW0 hWpos hr₀ hα hlyap x]

/-- **Positive local minima at competing stable equilibria**: under the local Lyapunov hypothesis
at `xR`, any `xL ≠ xR` whose basin of attraction is a neighborhood of `xL` satisfies
`0 < fwQuasipotential b Q xR xL` and is a local minimum of `fwQuasipotential b Q xR`. -/
theorem isLocalMin_fwQuasipotential_of_competing_equilibrium {W : Euc(d) → ℝ} {xR xL : Euc(d)}
    {r₀ α : ℝ} (hb : Continuous b) (hQ : Continuous Q) (hQpos : ∀ y, (Q y).PosDef)
    (hW : ContDiff ℝ 1 W) (hW0 : W xR = 0) (hWpos : ∀ y ≠ xR, 0 < W y) (hr₀ : 0 < r₀) (hα : 0 < α)
    (hlyap : ∀ y, W y ≤ r₀ →
      ⟪gradient W y, b y⟫_ℝ + (α / 2) * ⟪gradient W y, toEuclideanLin (Q y) (gradient W y)⟫_ℝ ≤ 0)
    (hxL_ne : xL ≠ xR) (hnhds : basinOfAttraction b xL ∈ nhds xL) :
    0 < fwQuasipotential b Q xR xL ∧ IsLocalMin (fwQuasipotential b Q xR) xL :=
  ⟨(mul_pos hα (lt_min (hWpos xL hxL_ne) hr₀)).trans_le
    (le_fwQuasipotential_of_lyapunov hb hQ hQpos hW hW0 hWpos hr₀ hα hlyap xL),
    Filter.Eventually.mono hnhds fun _ hy ↦
      fwQuasipotential_le_of_mem_basinOfAttraction hb hQ hQpos xR hy⟩

/-- Nonemptiness of the basin boundary `frontier (basinOfAttraction b xR)` whenever
`xR ∈ basinOfAttraction b xR` and `xL ∉ basinOfAttraction b xR`. -/
theorem frontier_basinOfAttraction_nonempty {xR xL : Euc(d)}
    (hxR : xR ∈ basinOfAttraction b xR) (hxL : xL ∉ basinOfAttraction b xR) :
    (frontier (basinOfAttraction b xR)).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, frontier, sdiff_eq_empty] at hemp
  have hclopen : IsClopen (basinOfAttraction b xR) :=
    ⟨isClosed_of_closure_subset (hemp.trans interior_subset),
      interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (subset_closure.trans hemp))⟩
  exact (isClopen_iff.mp hclopen).elim (fun h ↦ notMem_empty xR (h ▸ hxR))
    fun h ↦ hxL (h.symm ▸ mem_univ xL)

/-- **Basin-boundary crossing lower bound**: if `basinOfAttraction b xR` is open, contains `xR`,
and excludes `xL`, then `sInf (V_R '' ∂B(xR)) ≤ V_R(xL)`. -/
theorem csInf_frontier_le_fwQuasipotential {xR xL : Euc(d)} (hb : Continuous b) (hQ : Continuous Q)
    (hQpos : ∀ x, (Q x).PosDef) (hopen : IsOpen (basinOfAttraction b xR))
    (hxR : xR ∈ basinOfAttraction b xR) (hxL : xL ∉ basinOfAttraction b xR) :
    sInf (fwQuasipotential b Q xR '' frontier (basinOfAttraction b xR)) ≤
      fwQuasipotential b Q xR xL := by
  rw [le_fwQuasipotential_iff_forall_c1 hb hQ hQpos]
  intro T hT ψ hψ hψ0 hψT
  let B := basinOfAttraction b xR
  obtain ⟨τ, ⟨hτ_pos, hτT⟩, hτ_mem, hnot_before, hneBot⟩ := exists_first_entry_Icc
    (S := Icc 0 T ∩ ψ ⁻¹' Bᶜ) inter_subset_left
    (hψ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl)
    (fun h0 ↦ h0.2 (hψ0.symm ▸ hxR)) ⟨⟨hT.le, le_rfl⟩, by change ψ T ∉ B; rwa [hψT]⟩
  have hψτ_clos : ψ τ ∈ closure B := mem_closure_of_tendsto
    ((hψ.continuousOn τ hτ_mem.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτT)))
    ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun s hs ↦
      by_contra fun hnot ↦ hnot_before s ⟨hs.1.le, hs.2⟩ ⟨⟨hs.1.le, hs.2.le.trans hτT⟩, hnot⟩)
  have hψτ_front : ψ τ ∈ frontier B := by
    rw [frontier, hopen.interior_eq]; exact ⟨hψτ_clos, hτ_mem.2⟩
  have hbdd_im : BddBelow (fwQuasipotential b Q xR '' frontier B) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact fwQuasipotential_nonneg b Q xR z⟩
  have hle_τ := fwQuasipotential_le_fwActionC1 b hτ_pos
    (hψ.mono (Icc_subset_Icc_right hτT)) hψ0 rfl hb hQ hQpos
  exact (csInf_le hbdd_im ⟨ψ τ, hψτ_front, rfl⟩).trans
    (hle_τ.trans (fwActionC1_mono_horizon hτ_pos hτT hψ hb hQ hQpos))

/-- **Basin-boundary crossing barrier identity**: when `frontier (basinOfAttraction b xR) ⊆
closure (basinOfAttraction b xL)`, the transition quasipotential `V_R(xL)` equals
`sInf (V_R '' ∂B(xR))`. -/
theorem fwQuasipotential_eq_csInf_frontier_basinOfAttraction {xR xL : Euc(d)} (hb : Continuous b)
    (hQ : Continuous Q) (hQpos : ∀ x, (Q x).PosDef) (hopen : IsOpen (basinOfAttraction b xR))
    (hxR : xR ∈ basinOfAttraction b xR) (hxL : xL ∉ basinOfAttraction b xR)
    (hsub : frontier (basinOfAttraction b xR) ⊆ closure (basinOfAttraction b xL)) :
    fwQuasipotential b Q xR xL =
      sInf (fwQuasipotential b Q xR '' frontier (basinOfAttraction b xR)) := by
  refine le_antisymm ?_ (csInf_frontier_le_fwQuasipotential hb hQ hQpos hopen hxR hxL)
  refine le_csInf ((frontier_basinOfAttraction_nonempty hxR hxL).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hclosed : IsClosed {w | fwQuasipotential b Q xR xL ≤ fwQuasipotential b Q xR w} :=
    isClosed_le continuous_const (continuous_fwQuasipotential hb hQ hQpos xR)
  exact hclosed.closure_subset_iff.mpr
    (fun w hw ↦ fwQuasipotential_le_of_mem_basinOfAttraction hb hQ hQpos xR hw) (hsub hz)

end MinimaAndBarrier

end PaperLib.ProbabilityTheory
