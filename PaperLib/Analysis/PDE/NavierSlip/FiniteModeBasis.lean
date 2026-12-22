module

public import PaperLib.Analysis.PDE.NavierSlip.HorizFourier
public import PaperLib.Analysis.PDE.NavierSlip.VerticalModes

import PaperLib.Analysis.PDE.NavierSlip.EnergyEstimates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Finite-Mode Divergence-Free Orthonormal Basis on Periodic Channel Slabs

Smooth, horizontally $2\pi L$-periodic, divergence-free, vertically compactly supported velocity
modes constructed via $\nabla^\perp = (-\partial_2, \partial_1)$ applied to stream-function
profiles with a smooth vertical cutoff, Gram–Schmidt orthonormalization on the period cell
$(0, 2\pi L) \times (-1, 1)$, divergence-free horizontal Fourier identities, and quantitative
low-frequency cutoff bounds on the orthogonal complement (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.exists_orthonormal_divFree_mode_bounds`: existence of a finite orthonormal
  family of smooth, horizontally periodic, divergence-free, vertically compactly supported modes
  together with quantitative low-frequency Fourier-mode and cutoff bounds for orthogonal $C^1$
  impermeable divergence-free fields.

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open NavierSlip

namespace PaperLib.NavierSlip

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def coord0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

private def coord1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

@[simp] private theorem coord0_apply (x : E2) : coord0 x = x 0 := rfl

@[simp] private theorem coord1_apply (x : E2) : coord1 x = x 1 := rfl

private def pt2CLM : ℝ × ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁

private theorem pt2CLM_apply (p : ℝ × ℝ) : pt2CLM p = pt2 p.1 p.2 := by
  ext i; fin_cases i <;> simp [pt2CLM]

private theorem pt2_zero_zero : pt2 (0 : ℝ) 0 = 0 := by
  ext i; fin_cases i <;> simp

private def cellInner (L : ℝ) (u v : E2 → E2) : ℝ :=
  ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ⟪u (pt2 x₁ x₂), v (pt2 x₁ x₂)⟫_ℝ

/-! ### Smooth divergence-free stream-function modes and raw basis -/

private def curlPerp (Φ : E2 → ℝ) (x : E2) : E2 :=
  pt2 (-(fderiv ℝ Φ x e₁)) (fderiv ℝ Φ x e₀)

private theorem curlPerp_contDiff {Φ : E2 → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (curlPerp Φ) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) :=
    hΦ.fderiv_right (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))
  exact contDiff_pt2_uncurry.comp
    ((((ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp hfd).neg).prodMk
      ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp hfd))

private theorem curlPerp_isHorizPeriodic {L : ℝ} {Φ : E2 → ℝ} (hΦ : IsHorizPeriodic L Φ) :
    IsHorizPeriodic L (curlPerp Φ) := by
  rw [isHorizPeriodic_iff]
  intro x₁ x₂
  simp only [curlPerp, isHorizPeriodic_iff.1 hΦ.fderiv x₁ x₂]

private theorem curlPerp_fderiv_apply {Φ : E2 → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (x v : E2) :
    fderiv ℝ (curlPerp Φ) x v =
      pt2 (-(fderiv ℝ (fderiv ℝ Φ) x v e₁)) (fderiv ℝ (fderiv ℝ Φ) x v e₀) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) :=
    hΦ.fderiv_right (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ Φ) x := (hfd.differentiable (by decide)) x
  let L0 : E2 →L[ℝ] ℝ := -((ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ Φ) x))
  let L1 : E2 →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e₀).comp (fderiv ℝ (fderiv ℝ Φ) x)
  have h0 : HasFDerivAt (fun z ↦ -(fderiv ℝ Φ z e₁)) L0 x :=
    ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x hdiff.hasFDerivAt).neg
  have h1 : HasFDerivAt (fun z ↦ fderiv ℝ Φ z e₀) L1 x :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp x hdiff.hasFDerivAt
  have hfun : curlPerp Φ = fun z ↦ pt2CLM (-(fderiv ℝ Φ z e₁), fderiv ℝ Φ z e₀) := by
    ext z i; simp [curlPerp, pt2CLM_apply]
  have hpair : HasFDerivAt (curlPerp Φ) (pt2CLM.comp (L0.prod L1)) x := by
    rw [hfun]; exact pt2CLM.hasFDerivAt.comp x (h0.prodMk h1)
  rw [hpair.fderiv]
  simp [pt2CLM_apply, L0, L1]

private theorem curlPerp_isClassicalDivergenceFreeOn {Φ : E2 → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    IsClassicalDivergenceFreeOn Set.univ (curlPerp Φ) := by
  rw [isClassicalDivergenceFreeOn_iff]
  refine ⟨(curlPerp_contDiff hΦ).differentiable (by decide) |>.differentiableOn, fun x _ ↦ ?_⟩
  rw [pointwiseDiv_eq_coord_sum, curlPerp_fderiv_apply hΦ x e₀, curlPerp_fderiv_apply hΦ x e₁,
    pt2_apply_zero, pt2_apply_one]
  have hsym := (hΦ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq e₀ e₁
  linarith

private theorem isClassicalDivergenceFreeOn_sum_smul {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    {f : ι → E2 → E2} (hf_cd : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k))
    (hf_div : ∀ k ∈ s, IsClassicalDivergenceFreeOn Set.univ (f k)) :
    IsClassicalDivergenceFreeOn Set.univ (fun x ↦ ∑ k ∈ s, c k • f k x) := by
  rw [isClassicalDivergenceFreeOn_iff]
  have hdiff : ∀ k ∈ s, Differentiable ℝ (f k) := fun k hk ↦
    (hf_cd k hk).differentiable (by decide)
  refine ⟨(Differentiable.fun_sum fun k hk ↦ (hdiff k hk).const_smul (c k)).differentiableOn,
    fun x _ ↦ ?_⟩
  rw [pointwiseDiv_eq_coord_sum]
  have hfd : fderiv ℝ (fun z ↦ ∑ k ∈ s, c k • f k z) x =
      ∑ k ∈ s, c k • fderiv ℝ (f k) x :=
    (HasFDerivAt.fun_sum fun k hk ↦ (hdiff k hk x).hasFDerivAt.const_smul (c k)).fderiv
  rw [hfd]
  have h0 : coord0 ((∑ k ∈ s, c k • fderiv ℝ (f k) x) e₀) =
      ∑ k ∈ s, c k * (fderiv ℝ (f k) x e₀) 0 := by rw [sum_apply, map_sum]; rfl
  have h1 : coord1 ((∑ k ∈ s, c k • fderiv ℝ (f k) x) e₁) =
      ∑ k ∈ s, c k * (fderiv ℝ (f k) x e₁) 1 := by rw [sum_apply, map_sum]; rfl
  change coord0 ((∑ k ∈ s, c k • fderiv ℝ (f k) x) e₀) +
      coord1 ((∑ k ∈ s, c k • fderiv ℝ (f k) x) e₁) = 0
  rw [h0, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 := (isClassicalDivergenceFreeOn_iff.1 (hf_div k hk)).2 x (Set.mem_univ x)
  rw [pointwiseDiv_eq_coord_sum] at hk0
  dsimp only [e₀, e₁]
  linear_combination c k * hk0

private def vertCutSin (δ : ℝ) (m : ℕ) (y : ℝ) : ℝ := vertCutoff δ y * vertSinMode m y

private theorem vertCutSin_contDiff (δ : ℝ) (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vertCutSin δ m) :=
  (vertCutoff_contDiff δ).mul (vertSinMode_contDiff m)

private theorem deriv_vertCutSin (δ : ℝ) (m : ℕ) (y : ℝ) :
    deriv (vertCutSin δ m) y =
      deriv (vertCutoff δ) y * vertSinMode m y +
        vertCutoff δ y * ((((m : ℝ) + 1) * Real.pi / 2) * vertCosMode (m + 1) y) :=
  (((vertCutoff_contDiff δ).differentiable (by decide) y).hasDerivAt.mul
    (hasDerivAt_vertSinMode m y)).deriv

private def streamZeroMode (δ : ℝ) (m : ℕ) (x : E2) : ℝ := vertCutSin δ m (x 1)

private def streamCosMode (L δ : ℝ) (n m : ℕ) (x : E2) : ℝ :=
  Real.cos (horizFreq L ((n : ℤ) + 1) * x 0) * vertCutSin δ m (x 1)

private def streamSinMode (L δ : ℝ) (n m : ℕ) (x : E2) : ℝ :=
  Real.sin (horizFreq L ((n : ℤ) + 1) * x 0) * vertCutSin δ m (x 1)

private theorem streamZeroMode_contDiff (δ : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamZeroMode δ m) :=
  (vertCutSin_contDiff δ m).comp coord1.contDiff

private theorem streamCosMode_contDiff (L δ : ℝ) (n m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamCosMode L δ n m) :=
  (Real.contDiff_cos.comp (contDiff_const.mul coord0.contDiff)).mul
    ((vertCutSin_contDiff δ m).comp coord1.contDiff)

private theorem streamSinMode_contDiff (L δ : ℝ) (n m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamSinMode L δ n m) :=
  (Real.contDiff_sin.comp (contDiff_const.mul coord0.contDiff)).mul
    ((vertCutSin_contDiff δ m).comp coord1.contDiff)

private theorem streamCosMode_isHorizPeriodic {L : ℝ} (hL : 0 < L) (δ : ℝ) (n m : ℕ) :
    IsHorizPeriodic L (streamCosMode L δ n m) := by
  rw [isHorizPeriodic_iff]; intro x₁ x₂
  simp only [streamCosMode, pt2_apply_zero, pt2_apply_one]
  have harg : horizFreq L ((n : ℤ) + 1) * (x₁ + 2 * Real.pi * L) =
      horizFreq L ((n : ℤ) + 1) * x₁ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [horizFreq_apply]; push_cast; field_simp [hL.ne']
  rw [harg, (Real.cos_periodic.nat_mul (n + 1)) (horizFreq L ((n : ℤ) + 1) * x₁)]

private theorem streamSinMode_isHorizPeriodic {L : ℝ} (hL : 0 < L) (δ : ℝ) (n m : ℕ) :
    IsHorizPeriodic L (streamSinMode L δ n m) := by
  rw [isHorizPeriodic_iff]; intro x₁ x₂
  simp only [streamSinMode, pt2_apply_zero, pt2_apply_one]
  have harg : horizFreq L ((n : ℤ) + 1) * (x₁ + 2 * Real.pi * L) =
      horizFreq L ((n : ℤ) + 1) * x₁ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [horizFreq_apply]; push_cast; field_simp [hL.ne']
  rw [harg, (Real.sin_periodic.nat_mul (n + 1)) (horizFreq L ((n : ℤ) + 1) * x₁)]

private theorem fderiv_pt2_eq_of_hasDerivAt {Φ : E2 → ℝ} (hΦ : Differentiable ℝ Φ)
    (x₁ y d₀ d₁ : ℝ) (h0 : HasDerivAt (fun t ↦ Φ (pt2 t y)) d₀ x₁)
    (h1 : HasDerivAt (fun t ↦ Φ (pt2 x₁ t)) d₁ y) :
    fderiv ℝ Φ (pt2 x₁ y) e₀ = d₀ ∧ fderiv ℝ Φ (pt2 x₁ y) e₁ = d₁ :=
  ⟨((hΦ (pt2 x₁ y)).hasFDerivAt.comp_hasDerivAt x₁ (hasDerivAt_pt2_left x₁ y)).unique h0,
   ((hΦ (pt2 x₁ y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pt2_right x₁ y)).unique h1⟩

private theorem curlPerp_streamZeroMode_apply (δ : ℝ) (m : ℕ) (x₁ y : ℝ) :
    curlPerp (streamZeroMode δ m) (pt2 x₁ y) = pt2 (-(deriv (vertCutSin δ m) y)) 0 := by
  obtain ⟨e0, e1⟩ := fderiv_pt2_eq_of_hasDerivAt
    ((streamZeroMode_contDiff δ m).differentiable (by decide)) x₁ y 0 (deriv (vertCutSin δ m) y)
    (by simpa [streamZeroMode] using hasDerivAt_const x₁ (vertCutSin δ m y))
    (by simpa [streamZeroMode] using
      ((vertCutSin_contDiff δ m).differentiable (by decide) y).hasDerivAt)
  simp [curlPerp, e0, e1]

private theorem curlPerp_streamCosMode_apply (L δ : ℝ) (n m : ℕ) (x₁ y : ℝ) :
    curlPerp (streamCosMode L δ n m) (pt2 x₁ y) =
      pt2 (-(Real.cos (horizFreq L ((n : ℤ) + 1) * x₁) * deriv (vertCutSin δ m) y))
        (-(horizFreq L ((n : ℤ) + 1) *
          Real.sin (horizFreq L ((n : ℤ) + 1) * x₁) * vertCutSin δ m y)) := by
  let k := horizFreq L ((n : ℤ) + 1)
  have h0 : HasDerivAt (fun t ↦ streamCosMode L δ n m (pt2 t y))
      (-(k * Real.sin (k * x₁) * vertCutSin δ m y)) x₁ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k x₁ := by
      simpa using (hasDerivAt_id x₁).const_mul k
    exact (((Real.hasDerivAt_cos (k * x₁)).comp x₁ hlin).mul_const
      (vertCutSin δ m y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [streamCosMode, k]) |>.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t ↦ streamCosMode L δ n m (pt2 x₁ t))
      (Real.cos (k * x₁) * deriv (vertCutSin δ m) y) y :=
    (((vertCutSin_contDiff δ m).differentiable (by decide) y).hasDerivAt.const_mul
      (Real.cos (k * x₁))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [streamCosMode, k])
  obtain ⟨e0, e1⟩ := fderiv_pt2_eq_of_hasDerivAt
    ((streamCosMode_contDiff L δ n m).differentiable (by decide)) x₁ y _ _ h0 h1
  simp [curlPerp, e0, e1, k]

private theorem curlPerp_streamSinMode_apply (L δ : ℝ) (n m : ℕ) (x₁ y : ℝ) :
    curlPerp (streamSinMode L δ n m) (pt2 x₁ y) =
      pt2 (-(Real.sin (horizFreq L ((n : ℤ) + 1) * x₁) * deriv (vertCutSin δ m) y))
        (horizFreq L ((n : ℤ) + 1) *
          Real.cos (horizFreq L ((n : ℤ) + 1) * x₁) * vertCutSin δ m y) := by
  let k := horizFreq L ((n : ℤ) + 1)
  have h0 : HasDerivAt (fun t ↦ streamSinMode L δ n m (pt2 t y))
      (k * Real.cos (k * x₁) * vertCutSin δ m y) x₁ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k x₁ := by
      simpa using (hasDerivAt_id x₁).const_mul k
    exact (((Real.hasDerivAt_sin (k * x₁)).comp x₁ hlin).mul_const
      (vertCutSin δ m y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [streamSinMode, k]) |>.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t ↦ streamSinMode L δ n m (pt2 x₁ t))
      (Real.sin (k * x₁) * deriv (vertCutSin δ m) y) y :=
    (((vertCutSin_contDiff δ m).differentiable (by decide) y).hasDerivAt.const_mul
      (Real.sin (k * x₁))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [streamSinMode, k])
  obtain ⟨e0, e1⟩ := fderiv_pt2_eq_of_hasDerivAt
    ((streamSinMode_contDiff L δ n m).differentiable (by decide)) x₁ y _ _ h0 h1
  simp [curlPerp, e0, e1, k]

private theorem curlPerp_zero_of_vert_support {Φ : E2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x : E2, 1 - δ / 2 ≤ |x 1| → Φ x = 0)
    {x : E2} (hx : 1 - δ / 4 ≤ |x 1|) : curlPerp Φ x = 0 := by
  have hopen : IsOpen {z : E2 | 1 - δ / 2 < |z 1|} :=
    isOpen_lt continuous_const (continuous_abs.comp coord1.continuous)
  have hev : Φ =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds (show 1 - δ / 2 < |x 1| by linarith))
      fun z hz ↦ hzero z hz.le
  have hfd : fderiv ℝ Φ x = 0 := by rw [hev.fderiv_eq]; simp
  simp [curlPerp, hfd, pt2_zero_zero]

private abbrev ModeIdx (N M₀ : ℕ) := Unit ⊕ Fin M₀ ⊕ (Fin N × Fin M₀ × Fin 2)

private def rawMode (L : ℝ) (N M₀ : ℕ) (δ : ℝ) : ModeIdx N M₀ → E2 → E2
  | .inl () => fun x ↦ pt2 (vertCutoff δ (x 1)) 0
  | .inr (.inl m) => curlPerp (streamZeroMode δ m.val)
  | .inr (.inr (n, m, 0)) => curlPerp (streamCosMode L δ n.val m.val)
  | .inr (.inr (n, m, 1)) => curlPerp (streamSinMode L δ n.val m.val)

private theorem rawMode_contDiff (L : ℝ) (N M₀ : ℕ) (δ : ℝ) (k : ModeIdx N M₀) :
    ContDiff ℝ (⊤ : ℕ∞) (rawMode L N M₀ δ k) := by
  rcases k with ⟨⟩ | m | ⟨n, m, b⟩
  · exact contDiff_pt2_uncurry.comp
      (((vertCutoff_contDiff δ).comp coord1.contDiff).prodMk contDiff_const)
  · exact curlPerp_contDiff (streamZeroMode_contDiff δ m.val)
  · fin_cases b
    · exact curlPerp_contDiff (streamCosMode_contDiff L δ n.val m.val)
    · exact curlPerp_contDiff (streamSinMode_contDiff L δ n.val m.val)

private theorem rawMode_isHorizPeriodic {L : ℝ} (hL : 0 < L) (N M₀ : ℕ) (δ : ℝ)
    (k : ModeIdx N M₀) : IsHorizPeriodic L (rawMode L N M₀ δ k) := by
  rcases k with ⟨⟩ | m | ⟨n, m, b⟩
  · rw [isHorizPeriodic_iff]; intro x₁ x₂; simp [rawMode]
  · exact curlPerp_isHorizPeriodic (isHorizPeriodic_iff.2 fun _ _ ↦ by simp [streamZeroMode])
  · fin_cases b
    · exact curlPerp_isHorizPeriodic (streamCosMode_isHorizPeriodic hL δ n.val m.val)
    · exact curlPerp_isHorizPeriodic (streamSinMode_isHorizPeriodic hL δ n.val m.val)

private theorem rawMode_isClassicalDivergenceFreeOn (L : ℝ) (N M₀ : ℕ) (δ : ℝ)
    (k : ModeIdx N M₀) : IsClassicalDivergenceFreeOn Set.univ (rawMode L N M₀ δ k) := by
  rcases k with ⟨⟩ | m | ⟨n, m, b⟩
  · have heq : rawMode L N M₀ δ (.inl ()) = planarShearVelocity (vertCutoff δ) := by
      ext x i; fin_cases i <;> simp [rawMode, planarShearVelocity_apply_zero,
        planarShearVelocity_apply_one]
    rw [heq]
    exact isClassicalDivergenceFreeOn_planarShearVelocity (vertCutoff_contDiff δ) Set.univ
  · exact curlPerp_isClassicalDivergenceFreeOn (streamZeroMode_contDiff δ m.val)
  · fin_cases b
    · exact curlPerp_isClassicalDivergenceFreeOn (streamCosMode_contDiff L δ n.val m.val)
    · exact curlPerp_isClassicalDivergenceFreeOn (streamSinMode_contDiff L δ n.val m.val)

private theorem rawMode_zero_of_abs_ge (L : ℝ) (N M₀ : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (k : ModeIdx N M₀) {x₁ y : ℝ} (hy : 1 - δ / 4 ≤ |y|) :
    rawMode L N M₀ δ k (pt2 x₁ y) = 0 := by
  rcases k with ⟨⟩ | m | ⟨n, m, b⟩
  · have hy2 : 1 - δ / 2 ≤ |y| := by linarith
    simp only [rawMode, pt2_apply_one, vertCutoff_zero_of_abs_ge hδ hy2, pt2_zero_zero]
  · refine curlPerp_zero_of_vert_support hδ (fun z hz ↦ ?_) (by simpa using hy)
    simp only [streamZeroMode, vertCutSin, vertCutoff_zero_of_abs_ge hδ hz, zero_mul]
  · fin_cases b
    · refine curlPerp_zero_of_vert_support hδ (fun z hz ↦ ?_) (by simpa using hy)
      simp only [streamCosMode, vertCutSin, vertCutoff_zero_of_abs_ge hδ hz, zero_mul, mul_zero]
    · refine curlPerp_zero_of_vert_support hδ (fun z hz ↦ ?_) (by simpa using hy)
      simp only [streamSinMode, vertCutSin, vertCutoff_zero_of_abs_ge hδ hz, zero_mul, mul_zero]

private theorem memLp_periodicCell_of_continuousOn (L : ℝ) {v : E2 → E2}
    (hv : ContinuousOn v closedChannelStrip) :
    MemLp v 2 (volume.restrict (periodicCell L : Set E2)) := by
  by_cases hL : 0 < L
  · obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image
      contDiff_pt2_uncurry.continuous).bddAbove_image
      ((hv.mono (by rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩
                    exact mem_closedChannelStrip_iff.2 (by simpa using h))).norm)
    have : IsFiniteMeasure (volume.restrict (periodicCell L : Set E2)) :=
      isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
    exact MemLp.of_bound
      ((hv.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
        (periodicCell L).isOpen.measurableSet) M ((ae_restrict_iff'
        (periodicCell L).isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ by
          rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
          exact hM ⟨x, ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩,
            pt2_coords x⟩, rfl⟩))
  · rw [coe_channelSlice_eq_empty (by nlinarith [Real.pi_pos, not_lt.1 hL]),
      Measure.restrict_empty]
    simp [MemLp]

private theorem coeFn_sum_smul {ι : Type*} {μ : Measure E2} (s : Finset ι) (c : ι → ℝ)
    (f : ι → E2 → E2) (hf : ∀ k, MemLp (f k) 2 μ) :
    (↑(∑ k ∈ s, c k • (hf k).toLp (f k)) : E2 → E2) =ᵐ[μ]
      fun x ↦ ∑ k ∈ s, c k • f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E2 2 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (hf a).toLp (f a))
          (∑ k ∈ s, c k • (hf k).toLp (f k)),
        Lp.coeFn_smul (c a) ((hf a).toLp (f a)), (hf a).coeFn_toLp, ih] with x h1 h2 h3 h4
      simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply] at h1 h2 h4 ⊢
      rw [h1, h2, h3, h4]

private theorem orthonormalize_rawMode {L : ℝ} (hL : 0 < L) (N M₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (φ : Fin M → E2 → E2),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) ∧
      (∀ j, IsHorizPeriodic L (φ j)) ∧
      (∀ j, IsClassicalDivergenceFreeOn Set.univ (φ j)) ∧
      (∀ j x₁ y, 1 - δ / 4 ≤ |y| → φ j (pt2 x₁ y) = 0) ∧
      (∀ j k, cellInner L (φ j) (φ k) = if j = k then 1 else 0) ∧
      (∀ {w : E2 → E2}, ContinuousOn w closedChannelStrip →
        (∀ j, cellInner L w (φ j) = 0) →
        ∀ idx : ModeIdx N M₀, cellInner L w (rawMode L N M₀ δ idx) = 0) := by
  classical
  let μL : Measure E2 := volume.restrict (periodicCell L : Set E2)
  let H := Lp E2 2 μL
  let f := rawMode L N M₀ δ
  have hf_cont : ∀ k : ModeIdx N M₀, ContinuousOn (f k) closedChannelStrip := fun k ↦
    ((rawMode_contDiff L N M₀ δ k).continuous).continuousOn
  have hf_mem : ∀ k : ModeIdx N M₀, MemLp (f k) 2 μL := fun k ↦
    memLp_periodicCell_of_continuousOn L (hf_cont k)
  let fLp : ModeIdx N M₀ → H := fun k ↦ (hf_mem k).toLp (f k)
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range fLp)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range fLp)
  let b := stdOrthonormalBasis ℝ S
  let M := Module.finrank ℝ S
  have hc : ∀ j : Fin M, ∃ c : ModeIdx N M₀ → ℝ, ∑ k, c k • fLp k = (b j : H) := fun j ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (b j).property
  let c : Fin M → ModeIdx N M₀ → ℝ := fun j ↦ Classical.choose (hc j)
  have hc_spec : ∀ j : Fin M, ∑ k, c j k • fLp k = (b j : H) := fun j ↦
    Classical.choose_spec (hc j)
  let φ : Fin M → E2 → E2 := fun j x ↦ ∑ k, c j k • f k x
  have hφ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) := fun j ↦
    ContDiff.sum fun k _ ↦ (rawMode_contDiff L N M₀ δ k).const_smul (c j k)
  have hφ_per : ∀ j, IsHorizPeriodic L (φ j) := fun j ↦ by
    rw [isHorizPeriodic_iff]; intro x₁ x₂
    dsimp [φ, f]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [isHorizPeriodic_iff.1 (rawMode_isHorizPeriodic hL N M₀ δ k) x₁ x₂]
  have hφ_div : ∀ j, IsClassicalDivergenceFreeOn Set.univ (φ j) := fun j ↦
    isClassicalDivergenceFreeOn_sum_smul Finset.univ
      (fun k _ ↦ rawMode_contDiff L N M₀ δ k)
      (fun k _ ↦ rawMode_isClassicalDivergenceFreeOn L N M₀ δ k)
  have hφ_supp : ∀ j x₁ y, 1 - δ / 4 ≤ |y| → φ j (pt2 x₁ y) = 0 := fun j x₁ y hy ↦ by
    dsimp [φ, f]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [rawMode_zero_of_abs_ge L N M₀ hδ k hy, smul_zero]
  have hφ_cont : ∀ j, ContinuousOn (φ j) closedChannelStrip := fun j ↦
    (hφ_cd j).continuous.continuousOn
  have hφ_mem : ∀ j, MemLp (φ j) 2 μL := fun j ↦
    memLp_periodicCell_of_continuousOn L (hφ_cont j)
  have hφ_toLp : ∀ j, (hφ_mem j).toLp (φ j) = (b j : H) := fun j ↦ by
    have hae : ((∑ k, c j k • fLp k : H) : E2 → E2) =ᵐ[μL] φ j :=
      coeFn_sum_smul (Finset.univ : Finset (ModeIdx N M₀)) (c j) f hf_mem
    rw [← hc_spec j]
    exact Lp.ext ((hφ_mem j).coeFn_toLp.trans hae.symm)
  have hint_eq : ∀ {u v : E2 → E2}, ContinuousOn u closedChannelStrip →
      ContinuousOn v closedChannelStrip → (hmu : MemLp u 2 μL) → (hmv : MemLp v 2 μL) →
      ⟪hmu.toLp u, hmv.toLp v⟫_ℝ = cellInner L u v := fun {u v} hu hv hmu hmv ↦ by
    have hint : IntegrableOn (fun x ↦ ⟪u x, v x⟫_ℝ) (periodicCell L : Set E2) volume :=
      integrableOn_periodicCell_of_continuousOn L (hu.inner hv)
    have hae : (fun x ↦ ⟪(hmu.toLp u : E2 → E2) x, (hmv.toLp v : E2 → E2) x⟫_ℝ) =ᵐ[μL]
        fun x ↦ ⟪u x, v x⟫_ℝ := by
      filter_upwards [hmu.coeFn_toLp, hmv.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2]
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hae]
    exact (setIntegral_channelSlice_eq_iterated (by positivity) hint).1
  refine ⟨M, φ, hφ_cd, hφ_per, hφ_div, hφ_supp, ?_, ?_⟩
  · intro j k
    rw [← hint_eq (hφ_cont j) (hφ_cont k) (hφ_mem j) (hφ_mem k), hφ_toLp j, hφ_toLp k]
    exact (orthonormal_iff_ite.1 b.orthonormal) j k
  · intro w hw hw_orth idx
    have hw_mem : MemLp w 2 μL := memLp_periodicCell_of_continuousOn L hw
    have hwb : ∀ j : Fin M, ⟪hw_mem.toLp w, (b j : H)⟫_ℝ = 0 := fun j ↦ by
      rw [← hφ_toLp j, hint_eq hw (hφ_cont j) hw_mem (hφ_mem j)]; exact hw_orth j
    have hrepr : fLp idx = ∑ j : Fin M, ⟪b j, ⟨fLp idx, Submodule.subset_span ⟨idx, rfl⟩⟩⟫_ℝ •
        (b j : H) := by
      simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using
        congrArg S.subtype (b.sum_repr' ⟨fLp idx, Submodule.subset_span ⟨idx, rfl⟩⟩).symm
    rw [← hint_eq hw (hf_cont idx) hw_mem (hf_mem idx)]
    change ⟪hw_mem.toLp w, fLp idx⟫_ℝ = 0
    rw [hrepr, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, hwb j, mul_zero]

/-! ### Divergence-free Fourier identities and cutoff error estimates -/

private theorem pointwiseDiv_eq_zero_on_closedChannelStrip {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) :
    ∀ x ∈ closedChannelStrip, pointwiseDiv w x = 0 := fun x hx ↦ by
  let seq : ℕ → E2 := fun n ↦ pt2 (x 0) ((1 - 1 / ((n : ℝ) + 2)) * x 1)
  have hseq_val : ∀ n : ℕ, pointwiseDiv w (seq n) = 0 := fun n ↦
    (isClassicalDivergenceFreeOn_iff.1 hdiv).2 (seq n) (seq_interior_mem_channelStrip hx n)
  have hcont : ContinuousOn (pointwiseDiv w) U := by
    have hfd : ContinuousOn (fderiv ℝ w) U := hw.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((coord0.continuous.comp_continuousOn (hfd.clm_apply continuousOn_const)).add
      (coord1.continuous.comp_continuousOn (hfd.clm_apply continuousOn_const))).congr
      fun z _ ↦ pointwiseDiv_eq_coord_sum
  have hca : ContinuousAt (pointwiseDiv w) x := hcont.continuousAt (hU.mem_nhds (hstrip hx))
  have hseq_lim : Tendsto (fun n ↦ pointwiseDiv w (seq n)) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hseq_val]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hca.tendsto.comp (tendsto_interior_pt2 x)) hseq_lim

private theorem fderiv_coord_eq {U : Set E2} (hU : IsOpen U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 1 w U) (i : Fin 2) {x : E2} (hx : x ∈ U) (v : E2) :
    fderiv ℝ (fun z ↦ w z i) x v = (fderiv ℝ w x v) i := by
  have hdw := (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hfd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdw.hasFDerivAt
  exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hfd.fderiv

private theorem intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private theorem horizFourierCoeff_div_eq_zero {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (n : ℤ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (horizFourierCoeff L (fun x ↦ w x 1) n)
      (-(Complex.I * horizFreq L n) * horizFourierCoeff L (fun x ↦ w x 0) n y) y := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  have hw₀ : ContDiffOn ℝ 1 w₀ U := coord0.contDiff.comp_contDiffOn hw
  have hw₁ : ContDiffOn ℝ 1 w₁ U := coord1.contDiff.comp_contDiffOn hw
  have hw₀_per : IsHorizPeriodic L w₀ := isHorizPeriodic_iff.2 fun x₁ x₂ ↦
    congrArg (fun z : E2 ↦ z 0) (isHorizPeriodic_iff.1 hw_per x₁ x₂)
  have hd0 := horizFourierCoeff_horizDeriv hL hU hstrip hw₀ hw₀_per n hy
  have hd1 := hasDerivAt_horizFourierCoeff hL hU hstrip hw₁ n hy
  have hsum_coeff : horizFourierCoeff L (fun x ↦ fderiv ℝ w₀ x e₀) n y +
      horizFourierCoeff L (fun x ↦ fderiv ℝ w₁ x e₁) n y = 0 := by
    have hpt : ∀ x₁ : ℝ, fderiv ℝ w₀ (pt2 x₁ y) e₀ + fderiv ℝ w₁ (pt2 x₁ y) e₁ = 0 := fun x₁ ↦ by
      have hmem : pt2 x₁ y ∈ closedChannelStrip :=
        mem_closedChannelStrip_iff.2 (by simpa using hy)
      have hdiv0 := pointwiseDiv_eq_zero_on_closedChannelStrip hU hstrip hw hdiv _ hmem
      rw [pointwiseDiv_eq_coord_sum] at hdiv0
      rw [fderiv_coord_eq hU hw 0 (hstrip hmem) e₀, fderiv_coord_eq hU hw 1 (hstrip hmem) e₁]
      exact hdiv0
    simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
      Complex.real_smul, smul_eq_mul]
    have hc0 : ContinuousOn (fun x ↦ fderiv ℝ w₀ x e₀) closedChannelStrip :=
      ((hw₀.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hstrip
    have hc1 : ContinuousOn (fun x ↦ fderiv ℝ w₁ x e₁) closedChannelStrip :=
      ((hw₁.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hstrip
    have hi0 := (intervalIntegrable_ofReal
      (intervalIntegrable_horizSlice_of_continuousOn L hc0 hy)).fourier_smul (2 * Real.pi * L) (-n)
    have hi1 := (intervalIntegrable_ofReal
      (intervalIntegrable_horizSlice_of_continuousOn L hc1 hy)).fourier_smul (2 * Real.pi * L) (-n)
    simp_rw [smul_eq_mul, AddCircle.fourier_coe_apply] at hi0 hi1
    simp_rw [AddCircle.fourier_coe_apply, sub_zero]
    rw [← mul_add, ← intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun x₁ _ ↦ by
        rw [← mul_add, ← Complex.ofReal_add, hpt x₁, Complex.ofReal_zero, mul_zero]),
      intervalIntegral.integral_zero, mul_zero]
  have heq : horizFourierCoeff L (fun x ↦ fderiv ℝ w₁ x e₁) n y =
      -(Complex.I * horizFreq L n) * horizFourierCoeff L w₀ n y := by
    rw [hd0] at hsum_coeff; linear_combination hsum_coeff
  exact heq ▸ hd1

private theorem horizFourierCoeff_v1_eq_zero_of_bdry {L : ℝ} (hL : 0 < L)
    {w : E2 → E2} (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) (n : ℤ) :
    horizFourierCoeff L (fun x ↦ w x 1) n (-1) = 0 ∧
      horizFourierCoeff L (fun x ↦ w x 1) n 1 = 0 := by
  simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    Complex.real_smul, smul_eq_mul]
  constructor
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
        (fun x₁ _ ↦ by simp [(hw_bdry x₁).2]),
      intervalIntegral.integral_zero, mul_zero]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
        (fun x₁ _ ↦ by simp [(hw_bdry x₁).1]),
      intervalIntegral.integral_zero, mul_zero]

private theorem horizFourierCoeff_v1_zero_mode {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    horizFourierCoeff L (fun x ↦ w x 1) 0 y = 0 := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) y,
      HasDerivAt (horizFourierCoeff L (fun x ↦ w x 1) 0) 0 t := fun t ht ↦ by
    rw [uIcc_of_le hy.1] at ht
    simpa [horizFreq_apply] using horizFourierCoeff_div_eq_zero hL hU hstrip hw hw_per hdiv 0
      ⟨ht.1, ht.2.trans hy.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_const.intervalIntegrable (-1) y)
  rw [intervalIntegral.integral_zero,
    (horizFourierCoeff_v1_eq_zero_of_bdry hL hw_bdry 0).1, sub_zero] at hftc
  exact hftc.symm

private theorem vertCosCoeff_zero_v0_eq_zero {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0)
    {n : ℤ} (hn : n ≠ 0) :
    vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) n) 0 = 0 := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  have hk_ne : (horizFreq L n : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 ?_
    rw [horizFreq_apply]
    exact div_ne_zero (show (n : ℝ) ≠ 0 from Int.cast_ne_zero.2 hn) hL.ne'
  have hd : ∀ y ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ (Complex.I / (horizFreq L n : ℂ)) * horizFourierCoeff L w₁ n t)
        (horizFourierCoeff L w₀ n y) y := fun y hy ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have h0 := (horizFourierCoeff_div_eq_zero hL hU hstrip hw hw_per hdiv n hy).const_mul
      (Complex.I / (horizFreq L n : ℂ))
    have hcoeff : (Complex.I / (horizFreq L n : ℂ)) *
        (-(Complex.I * horizFreq L n) * horizFourierCoeff L w₀ n y) =
        horizFourierCoeff L w₀ n y := by
      calc _ = (-(Complex.I * Complex.I)) * ((horizFreq L n : ℂ) / (horizFreq L n : ℂ)) *
              horizFourierCoeff L w₀ n y := by ring
        _ = horizFourierCoeff L w₀ n y := by rw [Complex.I_mul_I, neg_neg, div_self hk_ne]; ring
    rwa [hcoeff] at h0
  have hint : IntervalIntegrable (horizFourierCoeff L w₀ n) volume (-1) 1 :=
    (continuousOn_horizFourierCoeff hL (coord0.continuous.comp_continuousOn
      (hw.continuousOn.mono hstrip)) n).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [(horizFourierCoeff_v1_eq_zero_of_bdry hL hw_bdry n).2,
    (horizFourierCoeff_v1_eq_zero_of_bdry hL hw_bdry n).1, mul_zero, sub_zero] at hftc
  rw [vertCosCoeff_apply]
  simpa [vertCosMode_apply] using hftc

private theorem vertSinCoeff_v1_eq_mul_vertCosCoeff_v0 {L : ℝ} (hL : 0 < L) {U : Set E2}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) (n : ℤ) (m : ℕ) :
    vertSinCoeff (horizFourierCoeff L (fun x ↦ w x 1) n) m =
      (-(Complex.I * horizFreq L n) / ((((m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)) *
        vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) n) (m + 1) := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip :=
    coord0.continuous.comp_continuousOn (hw.continuousOn.mono hstrip)
  let k : ℝ := horizFreq L n
  let α : ℝ := ((m : ℝ) + 1) * Real.pi / 2
  have hα_pos : 0 < α := by positivity
  have hg' : ContinuousOn (fun y ↦ -(Complex.I * k) * horizFourierCoeff L w₀ n y) (Icc (-1) 1) :=
    continuousOn_const.mul (continuousOn_horizFourierCoeff hL hw₀_cont n)
  have hderiv : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (horizFourierCoeff L w₁ n) (-(Complex.I * k) * horizFourierCoeff L w₀ n y) y :=
    fun y hy ↦ horizFourierCoeff_div_eq_zero hL hU hstrip hw hw_per hdiv n hy
  have hbdry := horizFourierCoeff_v1_eq_zero_of_bdry hL hw_bdry n
  have hvs := vertSinCoeff_eq_of_bdry_zero hg' hderiv hbdry.1 hbdry.2 m
  have hsmul : vertCosCoeff (fun y ↦ -(Complex.I * k) * horizFourierCoeff L w₀ n y) (m + 1) =
      -(Complex.I * k) * vertCosCoeff (horizFourierCoeff L w₀ n) (m + 1) := by
    simpa using vertCosCoeff_smul (-(Complex.I * k)) (horizFourierCoeff L w₀ n) (m + 1)
  rw [hvs, hsmul]
  dsimp only [w₀, k, α]
  have hαc : ((((m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hα_pos.ne'
  push_cast
  field_simp [hαc]

private theorem vertSinMode_abs_le (m : ℕ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |vertSinMode m y| ≤ (((m : ℝ) + 1) * Real.pi / 2) * (1 - |y|) := by
  let α : ℝ := ((m : ℝ) + 1) * Real.pi / 2
  have hα : 0 ≤ α := by positivity
  have hcont : Continuous (fun t : ℝ ↦ α * vertCosMode (m + 1) t) :=
    continuous_const.mul (vertCosMode_contDiff (m + 1)).continuous
  have hbd : ∀ t : ℝ, ‖α * vertCosMode (m + 1) t‖ ≤ α := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα, vertCosMode_apply]
    exact mul_le_of_le_one_right hα (Real.abs_cos_le_one _)
  by_cases hy0 : 0 ≤ y
  · have hftc : vertSinMode m 1 - vertSinMode m y = ∫ t in y..1, α * vertCosMode (m + 1) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vertSinMode m t)
        (hcont.intervalIntegrable y 1)).symm
    rw [vertSinMode_one, zero_sub] at hftc
    rw [show |vertSinMode m y| = ‖∫ t in y..1, α * vertCosMode (m + 1) t‖ by
      rw [← hftc, norm_neg, Real.norm_eq_abs]]
    calc ‖∫ t in y..1, α * vertCosMode (m + 1) t‖
        ≤ α * |1 - y| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hbd t
      _ = α * (1 - |y|) := by rw [abs_of_nonneg hy0, abs_of_nonneg (by linarith [hy.2])]
  · have hy_neg : y < 0 := lt_of_not_ge hy0
    have hftc : vertSinMode m y - vertSinMode m (-1) =
        ∫ t in (-1 : ℝ)..y, α * vertCosMode (m + 1) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vertSinMode m t)
        (hcont.intervalIntegrable (-1) y)).symm
    rw [vertSinMode_neg_one, sub_zero] at hftc
    rw [show |vertSinMode m y| = ‖∫ t in (-1 : ℝ)..y, α * vertCosMode (m + 1) t‖ by
      rw [← hftc, Real.norm_eq_abs]]
    calc ‖∫ t in (-1 : ℝ)..y, α * vertCosMode (m + 1) t‖
        ≤ α * |y - (-1)| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hbd t
      _ = α * (1 - |y|) := by rw [abs_of_neg hy_neg, abs_of_nonneg (by linarith [hy.1])]; ring

private theorem deriv_vertCutoff_zero_of_abs_lt {δ y : ℝ} (hδ : 0 < δ) (hy : |y| < 1 - δ) :
    deriv (vertCutoff δ) y = 0 := by
  have hev : vertCutoff δ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (abs_lt.1 hy)) fun z hz ↦
      vertCutoff_one_of_abs_le hδ (abs_lt.2 hz).le
  rw [hev.deriv_eq]; simp

private theorem intervalIntegral_sq_le_length_mul_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ y in a..b, f y) ^ 2 ≤ (b - a) * ∫ y in a..b, f y ^ 2 := by
  have hf1 := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hf2 : IntervalIntegrable (fun y ↦ f y ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  let t : ℝ := (∫ y in a..b, f y) / (b - a)
  have hnn : 0 ≤ ∫ y in a..b, (t - f y) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  rw [show (fun y : ℝ ↦ (t - f y) ^ 2) = fun y : ℝ ↦ t ^ 2 * 1 - 2 * t * f y + f y ^ 2 from
      funext fun y ↦ by ring,
    intervalIntegral.integral_add ((hc.const_mul (t ^ 2)).sub (hf1.const_mul (2 * t))) hf2,
    intervalIntegral.integral_sub (hc.const_mul (t ^ 2)) (hf1.const_mul (2 * t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at hnn
  have hmul := mul_nonneg (sub_pos.2 hab).le hnn
  have hid : (b - a) * (t ^ 2 * (b - a) - 2 * t * (∫ y in a..b, f y) + ∫ y in a..b, f y ^ 2) =
      (b - a) * (∫ y in a..b, f y ^ 2) - (∫ y in a..b, f y) ^ 2 := by
    dsimp [t]; field_simp [(sub_pos.2 hab).ne']; ring
  linarith

private theorem intervalIntegral_sub_le_total {a b : ℝ} (hab : a ≤ b)
    (ha : (-1 : ℝ) ≤ a) (hb : b ≤ 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hf_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ f y) :
    ∫ y in a..b, f y ≤ ∫ y in (-1 : ℝ)..1, f y := by
  have h1 := (hf.mono (Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc
    (μ := volume) ha
  have h2 := (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hab
  have h3 := (hf.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hb
  have hsum : (∫ y in (-1 : ℝ)..a, f y) + (∫ y in a..b, f y) + (∫ y in b..1, f y) =
      ∫ y in (-1 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hn1 : 0 ≤ ∫ y in (-1 : ℝ)..a, f y := intervalIntegral.integral_nonneg ha fun y hy ↦
    hf_nn y ⟨hy.1, hy.2.trans (hab.trans hb)⟩
  have hn3 : 0 ≤ ∫ y in b..1, f y := intervalIntegral.integral_nonneg hb fun y hy ↦
    hf_nn y ⟨(ha.trans hab).trans hy.1, hy.2⟩
  linarith

private theorem intervalIntegral_cutoff_error_sq_le {δ B₁ B₂ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ)) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {E₁ E₂ g₁ g₂ : ℝ → ℂ}
    (hE₁_cont : ContinuousOn E₁ (Icc (-1) 1)) (hE₂_cont : ContinuousOn E₂ (Icc (-1) 1))
    (hg₁_cont : ContinuousOn g₁ (Icc (-1) 1)) (hg₂_cont : ContinuousOn g₂ (Icc (-1) 1))
    (hE₁_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₁ y = 0)
    (hE₂_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₂ y = 0)
    (hE₁_bd : ∀ y ∈ Icc (-1) 1, ‖E₁ y‖ ≤ B₁)
    (hE₂_bd : ∀ y ∈ Icc (-1) 1, ‖E₂ y‖ ≤ B₂) :
    ‖∫ y in (-1 : ℝ)..1, (E₁ y * g₁ y + E₂ y * g₂ y)‖ ^ 2 ≤
      4 * δ * (B₁ ^ 2 + B₂ ^ 2) *
        ((∫ y in (-1 : ℝ)..1, ‖g₁ y‖ ^ 2) + ∫ y in (-1 : ℝ)..1, ‖g₂ y‖ ^ 2) := by
  have hδ0 : 0 < δ := hδ.1
  have hδ12 : δ < 1 / 2 := hδ.2
  have ha : (-1 : ℝ) < -(1 - δ) := by linarith
  have hm : -(1 - δ) ≤ 1 - δ := by linarith
  have hb : 1 - δ < 1 := by linarith
  let F : ℝ → ℂ := fun y ↦ E₁ y * g₁ y + E₂ y * g₂ y
  have hF_cont : ContinuousOn F (Icc (-1) 1) :=
    (hE₁_cont.mul hg₁_cont).add (hE₂_cont.mul hg₂_cont)
  have hI1 := (hF_cont.mono (Icc_subset_Icc le_rfl (hm.trans hb.le))).intervalIntegrable_of_Icc
    (μ := volume) ha.le
  have hI2 := (hF_cont.mono (Icc_subset_Icc ha.le hb.le)).intervalIntegrable_of_Icc
    (μ := volume) hm
  have hI3 := (hF_cont.mono (Icc_subset_Icc (ha.le.trans hm) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hb.le
  have hsplit : ∫ y in (-1 : ℝ)..1, F y =
      (∫ y in (-1 : ℝ)..(-(1 - δ)), F y) + (∫ y in (-(1 - δ))..(1 - δ), F y) +
        (∫ y in (1 - δ)..1, F y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have hmid : ∫ y in (-(1 - δ))..(1 - δ), F y = 0 := by
    have hae : ∀ᵐ y ∂volume, y ∈ uIoc (-(1 - δ)) (1 - δ) → F y = 0 := by
      filter_upwards [mem_ae_iff.2 (by simp : volume {y : ℝ | y ≠ 1 - δ}ᶜ = 0)] with y hy1 hy_mem
      rw [uIoc_of_le hm] at hy_mem
      have hy_ioo : y ∈ Ioo (-(1 - δ)) (1 - δ) := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy1⟩
      simp [F, hE₁_zero y hy_ioo, hE₂_zero y hy_ioo]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  let G₁ := ∫ y in (-1 : ℝ)..1, ‖g₁ y‖ ^ 2
  let G₂ := ∫ y in (-1 : ℝ)..1, ‖g₂ y‖ ^ 2
  have hG₁_nn : 0 ≤ G₁ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hG₂_nn : 0 ≤ G₂ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hsub : ∀ {a b : ℝ}, a < b → (-1 : ℝ) ≤ a → b ≤ 1 → b - a = δ →
      ‖∫ y in a..b, F y‖ ≤ Real.sqrt δ * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) :=
    fun {a b} hab ha' hb' hlen ↦ by
      have hF_sub := (hF_cont.mono (Icc_subset_Icc ha' hb')).intervalIntegrable_of_Icc
        (μ := volume) hab.le
      have hbound_int : IntervalIntegrable (fun y ↦ B₁ * ‖g₁ y‖ + B₂ * ‖g₂ y‖) volume a b :=
        ((continuousOn_const.mul (hg₁_cont.mono (Icc_subset_Icc ha' hb')).norm).add
          (continuousOn_const.mul (hg₂_cont.mono (Icc_subset_Icc ha' hb')).norm)
        ).intervalIntegrable_of_Icc hab.le
      have hpt : ∀ y ∈ Icc a b, ‖F y‖ ≤ B₁ * ‖g₁ y‖ + B₂ * ‖g₂ y‖ := fun y hy ↦ by
        have hyI : y ∈ Icc (-1 : ℝ) 1 := ⟨ha'.trans hy.1, hy.2.trans hb'⟩
        calc ‖E₁ y * g₁ y + E₂ y * g₂ y‖ ≤ ‖E₁ y * g₁ y‖ + ‖E₂ y * g₂ y‖ := norm_add_le _ _
          _ = ‖E₁ y‖ * ‖g₁ y‖ + ‖E₂ y‖ * ‖g₂ y‖ := by rw [norm_mul, norm_mul]
          _ ≤ B₁ * ‖g₁ y‖ + B₂ * ‖g₂ y‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hE₁_bd y hyI) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (hE₂_bd y hyI) (norm_nonneg _))
      have h1 := (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
        (intervalIntegral.integral_mono_on hab.le hF_sub.norm hbound_int hpt)
      have hg1_int := (hg₁_cont.mono (Icc_subset_Icc ha' hb')).norm.intervalIntegrable_of_Icc
        (μ := volume) hab.le
      have hg2_int := (hg₂_cont.mono (Icc_subset_Icc ha' hb')).norm.intervalIntegrable_of_Icc
        (μ := volume) hab.le
      rw [intervalIntegral.integral_add (hg1_int.const_mul B₁) (hg2_int.const_mul B₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      have hcs : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc (-1) 1) →
          ∫ y in a..b, ‖g y‖ ≤ Real.sqrt δ * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) :=
        fun {g} hg_cont ↦ by
          have hsq := intervalIntegral_sq_le_length_mul_sq hab
            ((hg_cont.mono (Icc_subset_Icc ha' hb')).norm)
          rw [hlen] at hsq
          have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (intervalIntegral_sub_le_total hab.le
            ha' hb' (hg_cont.norm.pow 2) fun _ _ ↦ sq_nonneg _) hδ0.le)
          calc ∫ y in a..b, ‖g y‖ ≤ |∫ y in a..b, ‖g y‖| := le_abs_self _
            _ = Real.sqrt ((∫ y in a..b, ‖g y‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (δ * ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := Real.sqrt_le_sqrt hsq'
            _ = Real.sqrt δ * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := Real.sqrt_mul hδ0.le _
      calc ‖∫ y in a..b, F y‖
          ≤ B₁ * (∫ y in a..b, ‖g₁ y‖) + B₂ * (∫ y in a..b, ‖g₂ y‖) := h1
        _ ≤ B₁ * (Real.sqrt δ * Real.sqrt G₁) + B₂ * (Real.sqrt δ * Real.sqrt G₂) :=
            add_le_add (mul_le_mul_of_nonneg_left (hcs hg₁_cont) hB₁)
              (mul_le_mul_of_nonneg_left (hcs hg₂_cont) hB₂)
        _ = Real.sqrt δ * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) := by ring
  have hnorm_tot : ‖∫ y in (-1 : ℝ)..1, F y‖ ≤
      2 * Real.sqrt δ * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) := by
    rw [hsplit, hmid, add_zero]
    exact (norm_add_le _ _).trans (by
      have hl := hsub ha le_rfl (hm.trans hb.le) (by ring)
      have hr := hsub hb (ha.le.trans hm) le_rfl (by ring)
      linarith)
  have hcs_alg : (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) ^ 2 ≤ (B₁ ^ 2 + B₂ ^ 2) * (G₁ + G₂) := by
    have h1 : (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) ^ 2 ≤
        (B₁ ^ 2 + B₂ ^ 2) * ((Real.sqrt G₁) ^ 2 + (Real.sqrt G₂) ^ 2) := by
      nlinarith [sq_nonneg (B₁ * Real.sqrt G₂ - B₂ * Real.sqrt G₁)]
    rwa [Real.sq_sqrt hG₁_nn, Real.sq_sqrt hG₂_nn] at h1
  calc ‖∫ y in (-1 : ℝ)..1, F y‖ ^ 2
      ≤ (2 * Real.sqrt δ * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_tot 2
    _ = 4 * (Real.sqrt δ) ^ 2 * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) ^ 2 := by ring
    _ = 4 * δ * (B₁ * Real.sqrt G₁ + B₂ * Real.sqrt G₂) ^ 2 := by rw [Real.sq_sqrt hδ0.le]
    _ ≤ 4 * δ * ((B₁ ^ 2 + B₂ ^ 2) * (G₁ + G₂)) :=
        mul_le_mul_of_nonneg_left hcs_alg (by positivity)
    _ = 4 * δ * (B₁ ^ 2 + B₂ ^ 2) * (G₁ + G₂) := by ring

private theorem intervalIntegral_cutoff_error_sq_le_one {δ B₁ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ)) (hB₁ : 0 ≤ B₁) {E₁ g₁ : ℝ → ℂ}
    (hE₁_cont : ContinuousOn E₁ (Icc (-1) 1)) (hg₁_cont : ContinuousOn g₁ (Icc (-1) 1))
    (hE₁_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₁ y = 0)
    (hE₁_bd : ∀ y ∈ Icc (-1) 1, ‖E₁ y‖ ≤ B₁) :
    ‖∫ y in (-1 : ℝ)..1, E₁ y * g₁ y‖ ^ 2 ≤
      4 * δ * B₁ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖g₁ y‖ ^ 2 := by
  have h := intervalIntegral_cutoff_error_sq_le hδ hB₁ le_rfl hE₁_cont
    (continuousOn_const (c := (0 : ℂ))) hg₁_cont (continuousOn_const (c := (0 : ℂ)))
    hE₁_zero (fun _ _ ↦ rfl) hE₁_bd (fun _ _ ↦ by simp)
  simpa using h

/-! ### Inner product identities connecting raw modes to Fourier and vertical coefficients -/

private theorem horizFourierCoeff_eq_integral_div {L : ℝ} (hL : 0 < L) (f : E2 → ℝ) (n : ℤ)
    (y : ℝ) :
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        AddCircle.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L)) * (f (pt2 x₁ y) : ℂ) =
      ((2 * Real.pi * L : ℝ) : ℂ) * horizFourierCoeff L f n y := by
  have hint_eq :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
          AddCircle.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L - 0)) * (f (pt2 x₁ y) : ℂ)) =
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
          AddCircle.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L)) * (f (pt2 x₁ y) : ℂ) := by
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    simp only [AddCircle.fourier_coe_apply, sub_zero]
  rw [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [hint_eq, ← mul_assoc]
  push_cast
  simp only [sub_zero]
  field_simp [Complex.ofReal_ne_zero.2 hL.ne', Complex.ofReal_ne_zero.2 Real.pi_pos.ne']

private theorem continuousOn_horizIntegral_of_continuousOn {L : ℝ} (hL : 0 ≤ L) {g : E2 → ℝ}
    (hg : ContinuousOn g closedChannelStrip) :
    ContinuousOn (fun y : ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), g (pt2 x₁ y)) (Icc (-1) 1) := by
  have hP : (0 : ℝ) ≤ 2 * Real.pi * L := by positivity
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  let pX := Set.projIcc (0 : ℝ) (2 * Real.pi * L) hP
  let pY := Set.projIcc (-1 : ℝ) 1 hI
  have hG : Continuous (fun y x₁ ↦ g (pt2 (pX x₁).val (pY y).val)).uncurry :=
    hg.comp_continuous (contDiff_pt2_uncurry.continuous.comp
      ((continuous_subtypeVal.comp ((continuous_projIcc (h := hP)).comp continuous_snd)).prodMk
       (continuous_subtypeVal.comp ((continuous_projIcc (h := hI)).comp continuous_fst))))
      fun p ↦ mem_closedChannelStrip_iff.2 (by
        simpa only [pt2_apply_one] using Set.mem_Icc.1 (pY p.1).property)
  refine (continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) (2 * Real.pi * L)) hG isCompact_Icc).continuousOn.congr fun y hy ↦ ?_
  rw [intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ ↦ by
    dsimp [pX, pY]; rw [Set.projIcc_of_mem hP hx₁, Set.projIcc_of_mem hI hy]

private theorem vertCosCoeff_zero_bound_of_orth {L : ℝ} (hL : 0 < L) (N M₀ : ℕ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ))
    {w : E2 → E2} (hw_cont : ContinuousOn w closedChannelStrip)
    (horth : cellInner L w (rawMode L N M₀ δ (.inl ())) = 0) :
    ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) 0‖ ^ 2 ≤
      4 * δ * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2 := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hprod_cont : ContinuousOn (fun x ↦ ⟪w x, rawMode L N M₀ δ (.inl ()) x⟫_ℝ)
      closedChannelStrip :=
    hw_cont.inner ((rawMode_contDiff L N M₀ δ (.inl ())).continuous.continuousOn)
  have hfub := setIntegral_channelSlice_eq_iterated (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)
    (integrableOn_periodicCell_of_continuousOn L hprod_cont)
  have hzero : ∫ y in (-1 : ℝ)..1, (vertCutoff δ y : ℂ) * horizFourierCoeff L w₀ 0 y = 0 := by
    have hcell : cellInner L w (rawMode L N M₀ δ (.inl ())) =
        ∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
          w₀ (pt2 x₁ y) * vertCutoff δ y := by
      rw [cellInner, ← hfub.1, hfub.2]
      refine intervalIntegral.integral_congr fun y _ ↦
        intervalIntegral.integral_congr fun x₁ _ ↦ ?_
      rw [rawMode, PiLp.inner_apply, Fin.sum_univ_two]
      simp [w₀]; ring
    rw [horth] at hcell
    have hcmplx : ((∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        w₀ (pt2 x₁ y) * vertCutoff δ y : ℝ) : ℂ) = 0 := by rw [← hcell]; simp
    have hy_eq : (fun y : ℝ ↦ ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        w₀ (pt2 x₁ y) * vertCutoff δ y : ℝ) : ℂ)) =
        fun y : ℝ ↦ ((2 * Real.pi * L : ℝ) : ℂ) *
          ((vertCutoff δ y : ℂ) * horizFourierCoeff L w₀ 0 y) := by
      ext y
      rw [intervalIntegral.integral_mul_const, Complex.ofReal_mul,
        ← intervalIntegral.integral_ofReal]
      have h0 := horizFourierCoeff_eq_integral_div hL w₀ 0 y
      simp only [neg_zero, AddCircle.fourier_zero, one_mul] at h0
      rw [h0]; ring
    rw [← intervalIntegral.integral_ofReal, hy_eq, intervalIntegral.integral_const_mul] at hcmplx
    exact (mul_eq_zero.1 hcmplx).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
  have hdiff_eq : vertCosCoeff (horizFourierCoeff L w₀ 0) 0 =
      ∫ y in (-1 : ℝ)..1, ((1 - vertCutoff δ y : ℝ) : ℂ) * horizFourierCoeff L w₀ 0 y := by
    have h1 : IntervalIntegrable (horizFourierCoeff L w₀ 0) volume (-1) 1 :=
      (continuousOn_horizFourierCoeff hL hw₀_cont 0).intervalIntegrable_of_Icc (by norm_num)
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (vertCutoff δ y : ℂ) * horizFourierCoeff L w₀ 0 y)
        volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp (vertCutoff_contDiff δ).continuous).continuousOn.mul
        (continuousOn_horizFourierCoeff hL hw₀_cont 0)).intervalIntegrable_of_Icc (by norm_num)
    have hsub := intervalIntegral.integral_sub h1 h2
    rw [hzero, sub_zero] at hsub
    rw [vertCosCoeff_apply]
    have hlhs : (∫ y in (-1 : ℝ)..1, (vertCosMode 0 y : ℂ) * horizFourierCoeff L w₀ 0 y) =
        ∫ y in (-1 : ℝ)..1, horizFourierCoeff L w₀ 0 y :=
      intervalIntegral.integral_congr fun y _ ↦ by
        simp only [vertCosMode_apply, CharP.cast_eq_zero, zero_mul, zero_div, Real.cos_zero,
          Complex.ofReal_one, one_mul]
    rw [hlhs, ← hsub]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [hdiff_eq]
  have hE₁_cont : ContinuousOn (fun y : ℝ ↦ ((1 - vertCutoff δ y : ℝ) : ℂ)) (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.sub (vertCutoff_contDiff δ).continuous)).continuousOn
  have hE₁_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), ((1 - vertCutoff δ y : ℝ) : ℂ) = 0 := fun y hy ↦ by
    rw [vertCutoff_one_of_abs_le hδ.1 (abs_lt.2 hy).le]; simp
  have hE₁_bd : ∀ y ∈ Icc (-1 : ℝ) 1, ‖((1 - vertCutoff δ y : ℝ) : ℂ)‖ ≤ 1 := fun y _ ↦ by
    have hc := vertCutoff_mem_Icc δ y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.2])]
    linarith [hc.1]
  simpa [w₀] using intervalIntegral_cutoff_error_sq_le_one hδ (by norm_num : (0 : ℝ) ≤ 1) hE₁_cont
    (continuousOn_horizFourierCoeff hL hw₀_cont 0) hE₁_zero hE₁_bd

private theorem vertCosCoeff_succ_bound_of_orth {L : ℝ} (hL : 0 < L) (N M₀ : ℕ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ))
    {C_cut : ℝ} (hC_cut_pos : 0 < C_cut)
    (hC_cut : ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ)
    {w : E2 → E2} (hw_cont : ContinuousOn w closedChannelStrip)
    (m : Fin M₀) (horth : cellInner L w (rawMode L N M₀ δ (.inr (.inl m))) = 0) :
    ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) (m.val + 1)‖ ^ 2 ≤
      4 * δ * (C_cut + 1) ^ 2 *
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2 := by
  have hδ0 : 0 < δ := hδ.1
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let α : ℝ := ((m.val : ℝ) + 1) * Real.pi / 2
  have hα_pos : 0 < α := by positivity
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hprod_cont : ContinuousOn (fun x ↦ ⟪w x, rawMode L N M₀ δ (.inr (.inl m)) x⟫_ℝ)
      closedChannelStrip :=
    hw_cont.inner ((rawMode_contDiff L N M₀ δ (.inr (.inl m))).continuous.continuousOn)
  have hfub := setIntegral_channelSlice_eq_iterated (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)
    (integrableOn_periodicCell_of_continuousOn L hprod_cont)
  have hzero : ∫ y in (-1 : ℝ)..1,
      ((deriv (vertCutSin δ m.val) y : ℝ) : ℂ) * horizFourierCoeff L w₀ 0 y = 0 := by
    have hcell : cellInner L w (rawMode L N M₀ δ (.inr (.inl m))) =
        -(∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
          w₀ (pt2 x₁ y) * deriv (vertCutSin δ m.val) y) := by
      rw [cellInner, ← hfub.1, hfub.2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
        rw [rawMode, curlPerp_streamZeroMode_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [w₀]; ring
    rw [horth] at hcell
    have hcmplx : ((∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        w₀ (pt2 x₁ y) * deriv (vertCutSin δ m.val) y : ℝ) : ℂ) = 0 := by
      have h0 : ∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
          w₀ (pt2 x₁ y) * deriv (vertCutSin δ m.val) y = 0 := by linarith
      rw [h0]; simp
    have hy_eq : (fun y : ℝ ↦ ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        w₀ (pt2 x₁ y) * deriv (vertCutSin δ m.val) y : ℝ) : ℂ)) =
        fun y : ℝ ↦ ((2 * Real.pi * L : ℝ) : ℂ) *
          (((deriv (vertCutSin δ m.val) y : ℝ) : ℂ) * horizFourierCoeff L w₀ 0 y) := by
      ext y
      rw [intervalIntegral.integral_mul_const, Complex.ofReal_mul,
        ← intervalIntegral.integral_ofReal]
      have h0 := horizFourierCoeff_eq_integral_div hL w₀ 0 y
      simp only [neg_zero, AddCircle.fourier_zero, one_mul] at h0
      rw [h0]; ring
    rw [← intervalIntegral.integral_ofReal, hy_eq, intervalIntegral.integral_const_mul] at hcmplx
    exact (mul_eq_zero.1 hcmplx).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
  let E₁ : ℝ → ℂ := fun y ↦
    (((1 - vertCutoff δ y) * vertCosMode (m.val + 1) y -
      (deriv (vertCutoff δ) y / α) * vertSinMode m.val y : ℝ) : ℂ)
  have hE₁_eq : vertCosCoeff (horizFourierCoeff L w₀ 0) (m.val + 1) =
      ∫ y in (-1 : ℝ)..1, E₁ y * horizFourierCoeff L w₀ 0 y := by
    have hdiv_zero : ∫ y in (-1 : ℝ)..1, ((deriv (vertCutSin δ m.val) y / α : ℝ) : ℂ) *
        horizFourierCoeff L w₀ 0 y = 0 := by
      have hfact : (fun y : ℝ ↦ ((deriv (vertCutSin δ m.val) y / α : ℝ) : ℂ) *
          horizFourierCoeff L w₀ 0 y) = fun y : ℝ ↦
          ((1 / α : ℝ) : ℂ) *
            (((deriv (vertCutSin δ m.val) y : ℝ) : ℂ) * horizFourierCoeff L w₀ 0 y) := by
        ext y; simp only [Complex.ofReal_div, Complex.ofReal_one]; ring
      rw [hfact, intervalIntegral.integral_const_mul, hzero, mul_zero]
    have h1 : IntervalIntegrable
        (fun y : ℝ ↦ (vertCosMode (m.val + 1) y : ℂ) * horizFourierCoeff L w₀ 0 y)
        volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp
        (vertCosMode_contDiff (m.val + 1)).continuous).continuousOn.mul
        (continuousOn_horizFourierCoeff hL hw₀_cont 0)).intervalIntegrable_of_Icc (by norm_num)
    have h2 : IntervalIntegrable
        (fun y : ℝ ↦ ((deriv (vertCutSin δ m.val) y / α : ℝ) : ℂ) * horizFourierCoeff L w₀ 0 y)
        volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp
        (((vertCutSin_contDiff δ m.val).continuous_deriv (by simp)).div_const α)).continuousOn.mul
        (continuousOn_horizFourierCoeff hL hw₀_cont 0)).intervalIntegrable_of_Icc (by norm_num)
    have hsub := intervalIntegral.integral_sub h1 h2
    rw [hdiv_zero, sub_zero, ← vertCosCoeff_apply] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [E₁, α]
    rw [deriv_vertCutSin δ m.val y]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hα_pos.ne']
    ring
  have hE₁_cont : ContinuousOn E₁ (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp
      (((continuous_const.sub (vertCutoff_contDiff δ).continuous).mul
        (vertCosMode_contDiff (m.val + 1)).continuous).sub
        ((((vertCutoff_contDiff δ).continuous_deriv (by simp)).div_const α).mul
          (vertSinMode_contDiff m.val).continuous))).continuousOn
  have hE₁_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₁ y = 0 := fun y hy ↦ by
    rw [show E₁ y = (((1 - vertCutoff δ y) * vertCosMode (m.val + 1) y -
        (deriv (vertCutoff δ) y / α) * vertSinMode m.val y : ℝ) : ℂ) from rfl,
      vertCutoff_one_of_abs_le hδ0 (abs_lt.2 hy).le,
      deriv_vertCutoff_zero_of_abs_lt hδ0 (abs_lt.2 hy)]
    simp
  have hE₁_bd : ∀ y ∈ Icc (-1 : ℝ) 1, ‖E₁ y‖ ≤ C_cut + 1 := fun y hy ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hy_in : |y| < 1 - δ
    · rw [show (1 - vertCutoff δ y) * vertCosMode (m.val + 1) y -
          deriv (vertCutoff δ) y / α * vertSinMode m.val y = 0 by
        rw [vertCutoff_one_of_abs_le hδ0 hy_in.le, deriv_vertCutoff_zero_of_abs_lt hδ0 hy_in]
        ring, abs_zero]
      linarith
    · have h1my : 1 - |y| ≤ δ := by linarith [not_lt.1 hy_in]
      have hs : |vertSinMode m.val y| ≤ α * δ :=
        (vertSinMode_abs_le m.val hy).trans (mul_le_mul_of_nonneg_left h1my hα_pos.le)
      have hc := vertCutoff_mem_Icc δ y
      have ht1 : |(1 - vertCutoff δ y) * vertCosMode (m.val + 1) y| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith [hc.2]), vertCosMode_apply]
        exact (mul_le_mul (by linarith [hc.1]) (Real.abs_cos_le_one _) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      have ht2 : |(deriv (vertCutoff δ) y / α) * vertSinMode m.val y| ≤ C_cut := by
        rw [abs_mul, abs_div, abs_of_pos hα_pos]
        exact (mul_le_mul (div_le_div_of_nonneg_right (hC_cut y) hα_pos.le) hs
          (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hδ0.ne', hα_pos.ne'])
      exact (abs_sub _ _).trans (by linarith)
  rw [hE₁_eq]
  simpa [w₀] using intervalIntegral_cutoff_error_sq_le_one hδ (by positivity : 0 ≤ C_cut + 1)
    hE₁_cont (continuousOn_horizFourierCoeff hL hw₀_cont 0) hE₁_zero hE₁_bd

private theorem nonzero_mode_coeffs_bound_of_orth {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0)
    (N M₀ : ℕ) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ))
    {C_cut : ℝ} (hC_cut_pos : 0 < C_cut)
    (hC_cut : ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ)
    (n : Fin N) (m : Fin M₀)
    (horth_c : cellInner L w (rawMode L N M₀ δ (.inr (.inr (n, m, 0)))) = 0)
    (horth_s : cellInner L w (rawMode L N M₀ δ (.inr (.inr (n, m, 1)))) = 0) :
    let nZ : ℤ := (n.val : ℤ) + 1
    let α : ℝ := ((m.val : ℝ) + 1) * Real.pi / 2
    let k : ℝ := horizFreq L nZ
    ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) nZ) (m.val + 1)‖ ^ 2 +
      ‖vertSinCoeff (horizFourierCoeff L (fun x ↦ w x 1) nZ) m.val‖ ^ 2 ≤
      8 * δ * ((C_cut + 1) ^ 2 * α ^ 2 + k ^ 2) *
        ((∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) nZ y‖ ^ 2) +
          ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 1) nZ y‖ ^ 2) := by
  intro nZ α k
  have hδ0 : 0 < δ := hδ.1
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  have hw_cont : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hw₁_cont : ContinuousOn w₁ closedChannelStrip := coord1.continuous.comp_continuousOn hw_cont
  have hα_pos : 0 < α := by positivity
  have hk_pos : 0 < k := by dsimp [k, nZ]; rw [horizFreq_apply]; positivity
  let gc : E2 → ℝ := fun x ↦ ⟪w x, rawMode L N M₀ δ (.inr (.inr (n, m, 0))) x⟫_ℝ
  let gs : E2 → ℝ := fun x ↦ ⟪w x, rawMode L N M₀ δ (.inr (.inr (n, m, 1))) x⟫_ℝ
  have hc_cont : ContinuousOn gc closedChannelStrip :=
    hw_cont.inner ((rawMode_contDiff L N M₀ δ (.inr (.inr (n, m, 0)))).continuous.continuousOn)
  have hs_cont : ContinuousOn gs closedChannelStrip :=
    hw_cont.inner ((rawMode_contDiff L N M₀ δ (.inr (.inr (n, m, 1)))).continuous.continuousOn)
  have hfub_c := setIntegral_channelSlice_eq_iterated (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)
    (integrableOn_periodicCell_of_continuousOn L hc_cont)
  have hfub_s := setIntegral_channelSlice_eq_iterated (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)
    (integrableOn_periodicCell_of_continuousOn L hs_cont)
  let u : ℝ → ℝ := vertCutSin δ m.val
  let u' : ℝ → ℝ := deriv (vertCutSin δ m.val)
  have hzero_cmplx :
      ∫ y in (-1 : ℝ)..1, ((u' y : ℂ) * horizFourierCoeff L w₀ nZ y +
        Complex.I * (k : ℂ) * (u y : ℂ) * horizFourierCoeff L w₁ nZ y) = 0 := by
    have hIc : (∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gc (pt2 x₁ y)) = 0 := by
      rw [← hfub_c.2, hfub_c.1]; exact horth_c
    have hIs : (∫ y in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gs (pt2 x₁ y)) = 0 := by
      rw [← hfub_s.2, hfub_s.1]; exact horth_s
    have hsub_y : ∫ y in (-1 : ℝ)..1,
        (((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gc (pt2 x₁ y) : ℝ) : ℂ) -
          Complex.I * ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gs (pt2 x₁ y) : ℝ) : ℂ)) = 0 := by
      have hii_c : IntervalIntegrable
          (fun y : ℝ ↦ ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gc (pt2 x₁ y) : ℝ) : ℂ))
          volume (-1) 1 :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_horizIntegral_of_continuousOn hL.le hc_cont)).intervalIntegrable_of_Icc
          (by norm_num)
      have hii_s : IntervalIntegrable
          (fun y : ℝ ↦ Complex.I *
            ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gs (pt2 x₁ y) : ℝ) : ℂ))
          volume (-1) 1 :=
        ((continuousOn_const (c := Complex.I)).mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_horizIntegral_of_continuousOn hL.le hs_cont))).intervalIntegrable_of_Icc
          (by norm_num)
      rw [intervalIntegral.integral_sub hii_c hii_s, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hIc, hIs]
      simp
    have hy_slice : ∀ y ∈ Icc (-1 : ℝ) 1,
        (((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gc (pt2 x₁ y) : ℝ) : ℂ) -
          Complex.I * ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), gs (pt2 x₁ y) : ℝ) : ℂ)) =
        -((2 * Real.pi * L : ℝ) : ℂ) * ((u' y : ℂ) * horizFourierCoeff L w₀ nZ y +
          Complex.I * (k : ℂ) * (u y : ℂ) * horizFourierCoeff L w₁ nZ y) := fun y hy ↦ by
      have hi_c := intervalIntegrable_ofReal
        (intervalIntegrable_horizSlice_of_continuousOn L hc_cont hy)
      have hi_s := (intervalIntegrable_ofReal
        (intervalIntegrable_horizSlice_of_continuousOn L hs_cont hy)).const_mul Complex.I
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_c hi_s]
      have hintegrand : (fun x₁ : ℝ ↦ (gc (pt2 x₁ y) : ℂ) - Complex.I * (gs (pt2 x₁ y) : ℂ)) =
          fun x₁ : ℝ ↦
            -(u' y : ℂ) * (AddCircle.fourier (-nZ) (x₁ : AddCircle (2 * Real.pi * L)) * (w₀
                (pt2 x₁ y) : ℂ)) -
            (Complex.I * (k : ℂ) * (u y : ℂ)) *
              (AddCircle.fourier (-nZ) (x₁ : AddCircle (2 * Real.pi * L)) * (w₁
                  (pt2 x₁ y) : ℂ)) := by
        ext x₁
        have hgc : gc (pt2 x₁ y) = -(w₀ (pt2 x₁ y) * Real.cos (k * x₁) * u' y) -
            w₁ (pt2 x₁ y) * (k * Real.sin (k * x₁) * u y) := by
          dsimp [gc, w₀, w₁, u, u', k, nZ]
          rw [rawMode, curlPerp_streamCosMode_apply, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [pt2_apply_zero, pt2_apply_one, RCLike.inner_apply, conj_trivial]; ring
        have hgs : gs (pt2 x₁ y) = -(w₀ (pt2 x₁ y) * Real.sin (k * x₁) * u' y) +
            w₁ (pt2 x₁ y) * (k * Real.cos (k * x₁) * u y) := by
          dsimp [gs, w₀, w₁, u, u', k, nZ]
          rw [rawMode, curlPerp_streamSinMode_apply, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [pt2_apply_zero, pt2_apply_one, RCLike.inner_apply, conj_trivial]; ring
        have hf_exp : AddCircle.fourier (-nZ) (x₁ : AddCircle (2 * Real.pi * L)) =
            (Real.cos (k * x₁) : ℂ) - Complex.I * (Real.sin (k * x₁) : ℂ) := by
          rw [AddCircle.fourier_coe_apply]
          have harg : 2 * Real.pi * Complex.I * ((-nZ : ℤ) : ℂ) * (x₁ : ℂ) /
              ((2 * Real.pi * L : ℝ) : ℂ) = ((-(k * x₁) : ℝ) : ℂ) * Complex.I := by
            dsimp [k, nZ]; rw [horizFreq_apply]; push_cast
            field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne',
              Complex.ofReal_ne_zero.2 hL.ne']
          rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          push_cast; ring
        rw [hgc, hgs, hf_exp]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      have hi_0 := ((intervalIntegrable_ofReal
        (intervalIntegrable_horizSlice_of_continuousOn L hw₀_cont hy)).fourier_smul
        (2 * Real.pi * L) (-nZ)).const_mul (-(u' y : ℂ))
      have hi_1 := ((intervalIntegrable_ofReal
        (intervalIntegrable_horizSlice_of_continuousOn L hw₁_cont hy)).fourier_smul
        (2 * Real.pi * L) (-nZ)).const_mul (Complex.I * (k : ℂ) * (u y : ℂ))
      simp_rw [smul_eq_mul] at hi_0 hi_1
      rw [hintegrand, intervalIntegral.integral_sub hi_0 hi_1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, horizFourierCoeff_eq_integral_div hL w₀ nZ y,
        horizFourierCoeff_eq_integral_div hL w₁ nZ y]
      ring
    rw [intervalIntegral.integral_congr (fun y hy ↦
        hy_slice y (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy)),
      intervalIntegral.integral_const_mul] at hsub_y
    exact (mul_eq_zero.1 hsub_y).resolve_left
      (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by positivity)))
  let J : ℂ := -(((α : ℝ) : ℂ)) * vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) -
    Complex.I * (k : ℂ) * vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val
  have hrel := vertSinCoeff_v1_eq_mul_vertCosCoeff_v0 hL hU hstrip hw hw_per hdiv hw_bdry nZ m.val
  change vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val =
    (-(Complex.I * (k : ℂ)) / (α : ℂ)) * vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val +
        1) at hrel
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα_pos.ne'
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
  have hJ_rel1 : J = -((((α ^ 2 + k ^ 2) / α : ℝ) : ℂ)) *
      vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) := by
    dsimp [J]; rw [hrel]; push_cast
    calc -(α : ℂ) * vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) -
          Complex.I * (k : ℂ) * (-(Complex.I * (k : ℂ)) / (α : ℂ) *
            vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1))
        = (-(α : ℂ) + (Complex.I * Complex.I) * (k : ℂ) ^ 2 / (α : ℂ)) *
            vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) := by ring
      _ = -(((α : ℂ) ^ 2 + (k : ℂ) ^ 2) / (α : ℂ)) *
            vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) := by
          rw [Complex.I_mul_I]; field_simp [hαc]; ring
  have hJ_rel2 : J = -Complex.I * ((((α ^ 2 + k ^ 2) / k : ℝ) : ℂ)) *
      vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val := by
    have hcos_eq : vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1) =
        (Complex.I * (α : ℂ) / (k : ℂ)) * vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val := by
      have h1 := congrArg (fun z : ℂ ↦ (Complex.I * (α : ℂ) / (k : ℂ)) * z) hrel
      rw [← mul_assoc] at h1
      have hcoef : (Complex.I * (α : ℂ) / (k : ℂ)) * (-(Complex.I * (k : ℂ)) / (α : ℂ)) = 1 := by
        calc _ = -(Complex.I * Complex.I) * ((α : ℂ) / (α : ℂ)) * ((k : ℂ) / (k : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg, div_self hαc, div_self hkc]; ring
      rw [hcoef, one_mul] at h1; exact h1.symm
    dsimp [J]; rw [hcos_eq]; push_cast; field_simp [hkc]; ring
  have hcos_le_J : ‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1)‖ ^ 2 ≤ ‖J‖ ^ 2 := by
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hα1 : 1 ≤ α := by dsimp [α]; nlinarith [show (1 : ℝ) ≤ (m.val : ℝ) + 1 by linarith]
    have hgt : 1 ≤ (α ^ 2 + k ^ 2) / α :=
      hα1.trans ((le_div_iff₀ hα_pos).2 (by nlinarith [sq_nonneg k]))
    have hnormJ : ‖J‖ = ((α ^ 2 + k ^ 2) / α) *
        ‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1)‖ := by
      rw [hJ_rel1, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnormJ]; exact pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) hgt) 2
  have hsin_le_J : ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val‖ ^ 2 ≤ ‖J‖ ^ 2 := by
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hα1 : 1 ≤ 2 * α := by dsimp [α]; nlinarith [show (1 : ℝ) ≤ (m.val : ℝ) + 1 by linarith]
    have hgt : 1 ≤ (α ^ 2 + k ^ 2) / k :=
      hα1.trans ((le_div_iff₀ hk_pos).2 (by nlinarith [sq_nonneg (α - k)]))
    have hnormJ : ‖J‖ = ((α ^ 2 + k ^ 2) / k) *
        ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val‖ := by
      rw [hJ_rel2, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hnormJ]; exact pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) hgt) 2
  let E₁ : ℝ → ℂ := fun y ↦
    ((deriv (vertCutoff δ) y * vertSinMode m.val y +
      (vertCutoff δ y - 1) * α * vertCosMode (m.val + 1) y : ℝ) : ℂ)
  let E₂ : ℝ → ℂ := fun y ↦
    Complex.I * (k : ℂ) * (((vertCutoff δ y - 1) * vertSinMode m.val y : ℝ) : ℂ)
  have hJ_int : J = ∫ y in (-1 : ℝ)..1,
      (E₁ y * horizFourierCoeff L w₀ nZ y + E₂ y * horizFourierCoeff L w₁ nZ y) := by
    have h1 : IntervalIntegrable
        (fun y : ℝ ↦ -((α : ℂ) * (vertCosMode (m.val + 1) y : ℂ)) * horizFourierCoeff L w₀ nZ y)
        volume (-1) 1 :=
      ((((continuousOn_const (c := (α : ℂ))).mul (Complex.continuous_ofReal.comp
        (vertCosMode_contDiff (m.val + 1)).continuous).continuousOn).neg).mul
        (continuousOn_horizFourierCoeff hL hw₀_cont nZ)).intervalIntegrable_of_Icc (by norm_num)
    have h2 : IntervalIntegrable
        (fun y : ℝ ↦ -(Complex.I * (k : ℂ) * (vertSinMode m.val y : ℂ)) *
          horizFourierCoeff L w₁ nZ y) volume (-1) 1 :=
      ((((continuousOn_const (c := Complex.I * (k : ℂ))).mul (Complex.continuous_ofReal.comp
        (vertSinMode_contDiff m.val).continuous).continuousOn).neg).mul
        (continuousOn_horizFourierCoeff hL hw₁_cont nZ)).intervalIntegrable_of_Icc (by norm_num)
    have hJ_comb : J = ∫ y in (-1 : ℝ)..1,
        (-((α : ℂ) * (vertCosMode (m.val + 1) y : ℂ)) * horizFourierCoeff L w₀ nZ y +
          -(Complex.I * (k : ℂ) * (vertSinMode m.val y : ℂ)) * horizFourierCoeff L w₁ nZ y) := by
      dsimp only [J]
      rw [intervalIntegral.integral_add h1 h2, vertCosCoeff_apply, vertSinCoeff_apply]
      have hi1 : ∫ y in (-1 : ℝ)..1, -((α : ℂ) * (vertCosMode (m.val + 1) y : ℂ)) *
          horizFourierCoeff L w₀ nZ y =
          -(α : ℂ) * ∫ y in (-1 : ℝ)..1, (vertCosMode (m.val + 1) y : ℂ) *
            horizFourierCoeff L w₀ nZ y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      have hi2 : ∫ y in (-1 : ℝ)..1, -(Complex.I * (k : ℂ) * (vertSinMode m.val y : ℂ)) *
          horizFourierCoeff L w₁ nZ y =
          -(Complex.I * (k : ℂ)) * ∫ y in (-1 : ℝ)..1, (vertSinMode m.val y : ℂ) *
            horizFourierCoeff L w₁ nZ y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hi1, hi2]; ring
    have hu_int : IntervalIntegrable (fun y ↦ (u' y : ℂ) * horizFourierCoeff L w₀ nZ y +
        Complex.I * (k : ℂ) * (u y : ℂ) * horizFourierCoeff L w₁ nZ y) volume (-1) 1 :=
      (((Complex.continuous_ofReal.comp
        ((vertCutSin_contDiff δ m.val).continuous_deriv (by simp))).continuousOn.mul
        (continuousOn_horizFourierCoeff hL hw₀_cont nZ)).add
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp
          (vertCutSin_contDiff δ m.val).continuous).continuousOn).mul
          (continuousOn_horizFourierCoeff hL hw₁_cont nZ))).intervalIntegrable_of_Icc
        (μ := volume) (by norm_num)
    rw [hJ_comb, ← add_zero (∫ y in (-1 : ℝ)..1, _), ← hzero_cmplx,
      ← intervalIntegral.integral_add (h1.add h2) hu_int]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [E₁, E₂, u, u', α, vertCutSin]; rw [deriv_vertCutSin δ m.val y]; push_cast; ring
  have hE₁_cont : ContinuousOn E₁ (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp
      ((((vertCutoff_contDiff δ).continuous_deriv (by simp)).mul
        (vertSinMode_contDiff m.val).continuous).add
        ((((vertCutoff_contDiff δ).continuous.sub continuous_const).mul continuous_const).mul
          (vertCosMode_contDiff (m.val + 1)).continuous))).continuousOn
  have hE₂_cont : ContinuousOn E₂ (Icc (-1) 1) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp
      (((vertCutoff_contDiff δ).continuous.sub continuous_const).mul
        (vertSinMode_contDiff m.val).continuous)).continuousOn
  have hE₁_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₁ y = 0 := fun y hy ↦ by
    rw [show E₁ y = ((deriv (vertCutoff δ) y * vertSinMode m.val y +
        (vertCutoff δ y - 1) * α * vertCosMode (m.val + 1) y : ℝ) : ℂ) from rfl,
      vertCutoff_one_of_abs_le hδ0 (abs_lt.2 hy).le,
      deriv_vertCutoff_zero_of_abs_lt hδ0 (abs_lt.2 hy)]
    simp
  have hE₂_zero : ∀ y ∈ Ioo (-(1 - δ)) (1 - δ), E₂ y = 0 := fun y hy ↦ by
    rw [show E₂ y = Complex.I * (k : ℂ) *
        (((vertCutoff δ y - 1) * vertSinMode m.val y : ℝ) : ℂ) from rfl,
      vertCutoff_one_of_abs_le hδ0 (abs_lt.2 hy).le]
    simp
  have hE₁_bd : ∀ y ∈ Icc (-1 : ℝ) 1, ‖E₁ y‖ ≤ (C_cut + 1) * α := fun y hy ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hy_in : |y| < 1 - δ
    · rw [show deriv (vertCutoff δ) y * vertSinMode m.val y +
          (vertCutoff δ y - 1) * α * vertCosMode (m.val + 1) y = 0 by
        rw [vertCutoff_one_of_abs_le hδ0 hy_in.le, deriv_vertCutoff_zero_of_abs_lt hδ0 hy_in]
        ring, abs_zero]; positivity
    · have h1my : 1 - |y| ≤ δ := by linarith [not_lt.1 hy_in]
      have hs : |vertSinMode m.val y| ≤ α * δ :=
        (vertSinMode_abs_le m.val hy).trans (mul_le_mul_of_nonneg_left h1my hα_pos.le)
      have hc := vertCutoff_mem_Icc δ y
      have hcut1 : |vertCutoff δ y - 1| ≤ 1 :=
        abs_sub_le_iff.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
      have ht1 : |deriv (vertCutoff δ) y * vertSinMode m.val y| ≤ C_cut * α := by
        rw [abs_mul]
        exact (mul_le_mul (hC_cut y) hs (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [hδ0.ne'])
      have ht2 : |(vertCutoff δ y - 1) * α * vertCosMode (m.val + 1) y| ≤ α := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos, vertCosMode_apply]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hcut1 hα_pos.le)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
  have hE₂_bd : ∀ y ∈ Icc (-1 : ℝ) 1, ‖E₂ y‖ ≤ k := fun y _ ↦ by
    have hc := vertCutoff_mem_Icc δ y
    have hcut1 : |vertCutoff δ y - 1| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hk_pos.le, Real.norm_eq_abs, abs_mul, vertSinMode_apply]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hcut1 (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one) hk_pos.le).trans_eq (by ring)
  have hJ_sq : ‖J‖ ^ 2 ≤ 4 * δ * ((C_cut + 1) ^ 2 * α ^ 2 + k ^ 2) *
      ((∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ nZ y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₁ nZ y‖ ^ 2) := by
    rw [hJ_int]
    simpa [w₀, w₁, mul_pow] using intervalIntegral_cutoff_error_sq_le hδ (by positivity) hk_pos.le
      hE₁_cont hE₂_cont (continuousOn_horizFourierCoeff hL hw₀_cont nZ)
      (continuousOn_horizFourierCoeff hL hw₁_cont nZ) hE₁_zero hE₂_zero hE₁_bd hE₂_bd
  linarith [hcos_le_J, hsin_le_J]

/-- Existence of a finite $L^2((0, 2\pi L) \times (-1, 1))$-orthonormal family of smooth,
horizontally $2\pi L$-periodic, divergence-free vector fields supported in $|y| < 1 - \delta / 4$
whose orthogonal complement among $C^1$ impermeable divergence-free periodic fields satisfies
quantitative low-frequency Fourier-mode and cutoff error bounds. -/
theorem exists_orthonormal_divFree_mode_bounds {L : ℝ} (hL : 0 < L) (N M₀ : ℕ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ))
    {C_cut : ℝ} (hC_cut_pos : 0 < C_cut)
    (hC_cut : ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ) :
    ∃ (M : ℕ) (φ : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) ∧
      (∀ j, IsHorizPeriodic L (φ j)) ∧
      (∀ j, IsClassicalDivergenceFreeOn Set.univ (φ j)) ∧
      (∀ j x₁ y, 1 - δ / 4 ≤ |y| → φ j (pt2 x₁ y) = 0) ∧
      (∀ j k, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪φ j (pt2 x₁ x₂), φ k (pt2 x₁ x₂)⟫_ℝ = if j = k then 1 else 0) ∧
      (∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsOpen U → closedChannelStrip ⊆ U →
        ContDiffOn ℝ 1 w U →
        IsHorizPeriodic L w →
        IsClassicalDivergenceFreeOn channelStrip w →
        (∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) →
        (∀ j : Fin M, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ = 0) →
        (∀ y ∈ Icc (-1 : ℝ) 1, horizFourierCoeff L (fun x ↦ w x 1) 0 y = 0) ∧
        (∀ {n : ℤ}, n ≠ 0 → vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) n) 0 = 0) ∧
        (‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) 0‖ ^ 2 ≤
          4 * δ * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2) ∧
        (∀ m : Fin M₀,
          ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) (m.val + 1)‖ ^ 2 ≤
            4 * δ * (C_cut + 1) ^ 2 *
              ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2) ∧
        (∀ (n : Fin N) (m : Fin M₀),
          ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) ((n.val : ℤ) + 1)) (m.val + 1)‖ ^ 2 +
            ‖vertSinCoeff (horizFourierCoeff L (fun x ↦ w x 1) ((n.val : ℤ) + 1)) m.val‖ ^ 2 ≤
            8 * δ * ((C_cut + 1) ^ 2 * (((m.val : ℝ) + 1) * Real.pi / 2) ^ 2 +
              horizFreq L ((n.val : ℤ) + 1) ^ 2) *
              ((∫ y in (-1 : ℝ)..1,
                  ‖horizFourierCoeff L (fun x ↦ w x 0) ((n.val : ℤ) + 1) y‖ ^ 2) +
                ∫ y in (-1 : ℝ)..1,
                  ‖horizFourierCoeff L (fun x ↦ w x 1) ((n.val : ℤ) + 1) y‖ ^ 2))) := by
  obtain ⟨M, φ, hφ_cd, hφ_per, hφ_div, hφ_supp, hφ_orth, hφ_raw⟩ :=
    orthonormalize_rawMode hL N M₀ hδ.1
  refine ⟨M, φ, hφ_cd, hφ_per, hφ_div, hφ_supp, hφ_orth, ?_⟩
  intro U w hU hstrip hw hw_per hdiv hw_bdry hw_orth
  have hw_cont : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hraw : ∀ idx : ModeIdx N M₀, cellInner L w (rawMode L N M₀ δ idx) = 0 :=
    hφ_raw hw_cont hw_orth
  refine ⟨fun y hy ↦ horizFourierCoeff_v1_zero_mode hL hU hstrip hw hw_per hdiv hw_bdry hy,
    fun {n} hn ↦ vertCosCoeff_zero_v0_eq_zero hL hU hstrip hw hw_per hdiv hw_bdry hn,
    vertCosCoeff_zero_bound_of_orth hL N M₀ hδ hw_cont (hraw (.inl ())),
    fun m ↦ vertCosCoeff_succ_bound_of_orth hL N M₀ hδ hC_cut_pos hC_cut hw_cont m
      (hraw (.inr (.inl m))),
    fun n m ↦ nonzero_mode_coeffs_bound_of_orth hL hU hstrip hw hw_per hdiv hw_bdry
      N M₀ hδ hC_cut_pos hC_cut n m (hraw (.inr (.inr (n, m, 0))))
      (hraw (.inr (.inr (n, m, 1))))⟩

end PaperLib.NavierSlip

end

end
