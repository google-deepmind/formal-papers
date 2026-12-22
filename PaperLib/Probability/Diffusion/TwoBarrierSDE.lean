module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import PaperLib.Topology.ConstrainedRoughPaths.TwoBarrierSkorokhod
public import Mathlib.Order.Interval.Set.ProjIcc
public import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Two-Barrier Reflected Brownian SDEs: Definition and Stieltjes Identities

Solution predicate, fixed-point characterization against the two-barrier Skorokhod reflection
operators `RoughPath.twoBarrierReflect`, `twoBarrierRegPos`, and `twoBarrierRegNeg`, coefficient
clamping invariance on $[\alpha, \beta]$, and Stieltjes boundary-support integration identities
for one-dimensional two-barrier reflected Brownian SDEs on a nondegenerate compact interval
$[\alpha, \beta]$ ($\alpha < \beta$), proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsTwoBarrierReflectedSDESolution`,
  `ProbabilityTheory.isTwoBarrierReflectedSDESolution_iff`,
  `ProbabilityTheory.isTwoBarrierReflectedSDESolution_def`: solution predicate and API.
* `ProbabilityTheory.isTwoBarrierReflectedSDESolution_iff_eq_twoBarrierReflect`,
  `ProbabilityTheory.isTwoBarrierReflectedSDESolution_clamp`: fixed-point characterization via
  `RoughPath.twoBarrierReflect` and clamping invariance on $[\alpha, \beta]$.
* `ProbabilityTheory.ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_pos`,
  `ProbabilityTheory.ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_neg`,
  `ProbabilityTheory.ae_setIntegral_indicator_singleton_isTwoBarrierReflectedSDESolution_pos`,
  `ProbabilityTheory.ae_setIntegral_indicator_singleton_isTwoBarrierReflectedSDESolution_neg`:
  almost-sure boundary-support Stieltjes integration identities on $(0, T]$.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real RoughPath TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section Predicate

/-- A quadruple `(X, Y, ℓPos, ℓNeg)` is a solution of the two-barrier reflected Brownian SDE on
`[α, β]` (`α < β`) driven by `(b, σ)` from pre-jump initial value `x` if `X, ℓPos, ℓNeg` are
strongly `ℱ`-adapted, `Y` is a continuous Itô process starting `P`-a.s. at `x` with drift `b ∘ X`
and diffusion `σ ∘ X`, and `P`-almost every path `(Y(·, ω), X(·, ω), ℓPos(·, ω), ℓNeg(·, ω))` is
continuous and solves the two-barrier Skorokhod problem on `[α, β]` over every `[0, T]`. -/
def IsTwoBarrierReflectedSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α β : ℝ) (b σ : ℝ → ℝ) (x : ℝ)
    (X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ) : Prop :=
  α < β ∧
    StronglyAdapted ℱ X ∧ StronglyAdapted ℱ ℓPos ∧ StronglyAdapted ℱ ℓNeg ∧
    IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
    Y 0 =ᵐ[P] (fun _ ↦ x) ∧
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ Continuous (fun t ↦ ℓPos t ω) ∧
      Continuous (fun t ↦ ℓNeg t ω) ∧
      ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
        (fun t : ℝ ↦ Y t.toNNReal ω) (fun t ↦ X t.toNNReal ω)
        (fun t ↦ ℓPos t.toNNReal ω) (fun t ↦ ℓNeg t.toNNReal ω) α β 0 T

/-- Logical characterization of `ProbabilityTheory.IsTwoBarrierReflectedSDESolution`. -/
@[simp, grind =]
theorem isTwoBarrierReflectedSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ}
    {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ} :
    IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg ↔
      α < β ∧
        StronglyAdapted ℱ X ∧ StronglyAdapted ℱ ℓPos ∧ StronglyAdapted ℱ ℓNeg ∧
        IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        Y 0 =ᵐ[P] (fun _ ↦ x) ∧
        ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ Continuous (fun t ↦ ℓPos t ω) ∧
          Continuous (fun t ↦ ℓNeg t ω) ∧
          ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
            (fun t : ℝ ↦ Y t.toNNReal ω) (fun t ↦ X t.toNNReal ω)
            (fun t ↦ ℓPos t.toNNReal ω) (fun t ↦ ℓNeg t.toNNReal ω) α β 0 T := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.IsTwoBarrierReflectedSDESolution`. -/
theorem isTwoBarrierReflectedSDESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α β : ℝ) (b σ : ℝ → ℝ) (x : ℝ)
    (X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ) :
    IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg =
      (α < β ∧
        StronglyAdapted ℱ X ∧ StronglyAdapted ℱ ℓPos ∧ StronglyAdapted ℱ ℓNeg ∧
        IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        Y 0 =ᵐ[P] (fun _ ↦ x) ∧
        ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ Continuous (fun t ↦ ℓPos t ω) ∧
          Continuous (fun t ↦ ℓNeg t ω) ∧
          ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
            (fun t : ℝ ↦ Y t.toNNReal ω) (fun t ↦ X t.toNNReal ω)
            (fun t ↦ ℓPos t.toNNReal ω) (fun t ↦ ℓNeg t.toNNReal ω) α β 0 T) :=
  propext isTwoBarrierReflectedSDESolution_iff

namespace IsTwoBarrierReflectedSDESolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}

/-- Strict ordering `α < β` of the reflecting barriers. -/
protected theorem lt (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    α < β := h.1

/-- Strong adaptedness of the reflected state process `X`. -/
protected theorem stronglyAdapted_X
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    StronglyAdapted ℱ X := h.2.1

/-- Strong adaptedness of the lower-barrier regulator `ℓPos`. -/
protected theorem stronglyAdapted_ℓPos
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    StronglyAdapted ℱ ℓPos := h.2.2.1

/-- Strong adaptedness of the upper-barrier regulator `ℓNeg`. -/
protected theorem stronglyAdapted_ℓNeg
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    StronglyAdapted ℱ ℓNeg := h.2.2.2.1

/-- Underlying Itô-process semimartingale condition for `Y`. -/
protected theorem isItoProcess
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) := h.2.2.2.2.1

/-- Filtered pre-Brownian property of `(ℱ, W, P)` extracted from the Itô-process hypothesis. -/
protected theorem isFilteredPreBrownian
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    IsFilteredPreBrownianReal ℱ W P := h.isItoProcess.isFilteredPreBrownian

/-- Almost-sure initial condition `Y 0 =ᵐ[P] fun _ ↦ x`. -/
protected theorem y_zero_ae_eq
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    Y 0 =ᵐ[P] (fun _ ↦ x) := h.2.2.2.2.2.1

/-- Almost-sure sample-path continuity of the driving Itô process `Y`. -/
protected theorem ae_continuous_Y
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := h.isItoProcess.ae_continuous_X

/-- Almost-sure sample-path continuity of the reflected state `X`. -/
protected theorem ae_continuous_X
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := h.2.2.2.2.2.2.mono fun _ hω ↦ hω.1

/-- Almost-sure sample-path continuity of the lower regulator `ℓPos`. -/
protected theorem ae_continuous_ℓPos
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ℓPos t ω) := h.2.2.2.2.2.2.mono fun _ hω ↦ hω.2.1

/-- Almost-sure sample-path continuity of the upper regulator `ℓNeg`. -/
protected theorem ae_continuous_ℓNeg
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ℓNeg t ω) := h.2.2.2.2.2.2.mono fun _ hω ↦ hω.2.2.1

/-- Almost-sure two-barrier Skorokhod problem on `[0, T]` for all `T : ℝ≥0`. -/
protected theorem ae_isTwoBarrierSkorokhodOn
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
      (fun t : ℝ ↦ Y t.toNNReal ω) (fun t ↦ X t.toNNReal ω)
      (fun t ↦ ℓPos t.toNNReal ω) (fun t ↦ ℓNeg t.toNNReal ω) α β 0 T :=
  h.2.2.2.2.2.2.mono fun _ hω ↦ hω.2.2.2

/-- Almost-sure Skorokhod additive decomposition `X t ω = Y t ω + ℓPos t ω - ℓNeg t ω`. -/
protected theorem ae_eq_add_sub
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω + ℓPos t ω - ℓNeg t ω :=
  h.ae_isTwoBarrierSkorokhodOn.mono fun _ hω t ↦ by
    simpa using (hω t).1 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

/-- Almost-sure state confinement `X t ω ∈ [α, β]` for all `t : ℝ≥0`. -/
protected theorem ae_mem_Icc
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Icc α β :=
  h.ae_isTwoBarrierSkorokhodOn.mono fun _ hω t ↦ by
    simpa using (hω t).2.1 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

/-- Almost-sure initial reflected value `X 0 ω = min β (max α x)`. -/
protected theorem ae_X_zero_eq
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    X 0 =ᵐ[P] fun _ ↦ min β (max α x) := by
  filter_upwards [h.ae_isTwoBarrierSkorokhodOn, h.y_zero_ae_eq] with ω hω h0
  have hz := (hω 0).z_left_eq h.lt.le le_rfl
  simpa [h0] using hz

/-- Almost-sure initial lower regulator jump `ℓPos 0 ω = max 0 (α - x)`. -/
protected theorem ae_ℓPos_zero_eq
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ℓPos 0 =ᵐ[P] fun _ ↦ max 0 (α - x) := by
  filter_upwards [h.ae_isTwoBarrierSkorokhodOn, h.y_zero_ae_eq] with ω hω h0
  simpa [h0] using (hω 0).2.2.1

/-- Almost-sure initial upper regulator jump `ℓNeg 0 ω = max 0 (x - β)`. -/
protected theorem ae_ℓNeg_zero_eq
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ℓNeg 0 =ᵐ[P] fun _ ↦ max 0 (x - β) := by
  filter_upwards [h.ae_isTwoBarrierSkorokhodOn, h.y_zero_ae_eq] with ω hω h0
  simpa [h0] using (hω 0).2.2.2.1

/-- Almost-sure monotonicity of `ℓPos`. -/
protected theorem ae_monotone_ℓPos
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ ℓPos t ω) :=
  h.ae_isTwoBarrierSkorokhodOn.mono fun _ hω s t hst ↦ by
    simpa using (hω t).2.2.2.2.1 ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩
      ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr hst)

/-- Almost-sure monotonicity of `ℓNeg`. -/
protected theorem ae_monotone_ℓNeg
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ ℓNeg t ω) :=
  h.ae_isTwoBarrierSkorokhodOn.mono fun _ hω s t hst ↦ by
    simpa using (hω t).2.2.2.2.2.1 ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩
      ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr hst)

/-- Pathwise identification of `X` with `RoughPath.twoBarrierReflect α β (Y · ω)`. -/
protected theorem ae_eq_twoBarrierReflect
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    X ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) t := by
  filter_upwards [h.ae_continuous_Y, h.ae_continuous_X, h.ae_continuous_ℓPos,
    h.ae_continuous_ℓNeg, h.ae_isTwoBarrierSkorokhodOn] with ω hY hX hPos hNeg hsk t
  rw [twoBarrierReflect_eq_twoBarrierReflectOn h.lt hY (le_rfl : t ≤ t)]
  simpa using (hsk t).eq_twoBarrierReflectOn h.lt (hY.comp continuous_real_toNNReal).continuousOn
    (hPos.comp continuous_real_toNNReal).continuousOn
    (hNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

/-- Pathwise identification of `ℓPos` with `RoughPath.twoBarrierRegPos α β (Y · ω)`. -/
protected theorem ae_eq_twoBarrierRegPos
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ℓPos ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ Y s ω) t := by
  filter_upwards [h.ae_continuous_Y, h.ae_continuous_ℓPos, h.ae_continuous_ℓNeg,
    h.ae_isTwoBarrierSkorokhodOn] with ω hY hPos hNeg hsk t
  rw [twoBarrierRegPos_eq_twoBarrierRegPosOn h.lt hY (le_rfl : t ≤ t)]
  simpa using (hsk t).eq_twoBarrierRegPosOn h.lt (hY.comp continuous_real_toNNReal).continuousOn
    (hPos.comp continuous_real_toNNReal).continuousOn
    (hNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

/-- Pathwise identification of `ℓNeg` with `RoughPath.twoBarrierRegNeg α β (Y · ω)`. -/
protected theorem ae_eq_twoBarrierRegNeg
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ℓNeg ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ Y s ω) t := by
  filter_upwards [h.ae_continuous_Y, h.ae_continuous_ℓPos, h.ae_continuous_ℓNeg,
    h.ae_isTwoBarrierSkorokhodOn] with ω hY hPos hNeg hsk t
  rw [twoBarrierRegNeg_eq_twoBarrierRegNegOn h.lt hY (le_rfl : t ≤ t)]
  simpa using (hsk t).eq_twoBarrierRegNegOn h.lt (hY.comp continuous_real_toNNReal).continuousOn
    (hPos.comp continuous_real_toNNReal).continuousOn
    (hNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

end IsTwoBarrierReflectedSDESolution

/-- Equivalence between `ProbabilityTheory.IsTwoBarrierReflectedSDESolution` and the fixed-point
Skorokhod reflection representation via `RoughPath.twoBarrierReflect`, `twoBarrierRegPos`, and
`twoBarrierRegNeg`. -/
theorem isTwoBarrierReflectedSDESolution_iff_eq_twoBarrierReflect
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α β : ℝ) (b σ : ℝ → ℝ) (x : ℝ) (X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ) :
    IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg ↔
      α < β ∧
        StronglyAdapted ℱ X ∧ StronglyAdapted ℱ ℓPos ∧ StronglyAdapted ℱ ℓNeg ∧
        IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        Y 0 =ᵐ[P] (fun _ ↦ x) ∧
        X ≡ᵐ[P] (fun t ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) t) ∧
        ℓPos ≡ᵐ[P] (fun t ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ Y s ω) t) ∧
        ℓNeg ≡ᵐ[P] (fun t ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ Y s ω) t) := by
  constructor
  · intro h
    exact ⟨h.lt, h.stronglyAdapted_X, h.stronglyAdapted_ℓPos, h.stronglyAdapted_ℓNeg,
      h.isItoProcess, h.y_zero_ae_eq, h.ae_eq_twoBarrierReflect,
      h.ae_eq_twoBarrierRegPos, h.ae_eq_twoBarrierRegNeg⟩
  · rintro ⟨hαβ, hXa, hPa, hNa, hIto, hY0, hX, hP, hN⟩
    refine ⟨hαβ, hXa, hPa, hNa, hIto, hY0, ?_⟩
    filter_upwards [hIto.ae_continuous_X, hX, hP, hN] with ω hYω hXω hPω hNω
    have hX_eq : (fun t ↦ X t ω) = RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) :=
      funext hXω
    have hP_eq : (fun t ↦ ℓPos t ω) = RoughPath.twoBarrierRegPos α β (fun s ↦ Y s ω) :=
      funext hPω
    have hN_eq : (fun t ↦ ℓNeg t ω) = RoughPath.twoBarrierRegNeg α β (fun s ↦ Y s ω) :=
      funext hNω
    refine ⟨hX_eq ▸ continuous_twoBarrierReflect hαβ hYω,
      hP_eq ▸ continuous_twoBarrierRegPos hαβ hYω,
      hN_eq ▸ continuous_twoBarrierRegNeg hαβ hYω, fun T ↦ ?_⟩
    rcases isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
        (hYω.comp continuous_real_toNNReal).continuousOn (a := 0) (b := (T : ℝ)) with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have href : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        twoBarrierReflectOn α β 0 (T : ℝ) (fun s ↦ Y s.toNNReal ω) t = X t.toNNReal ω :=
      fun t ht ↦ by
        have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
        have hle := Real.toNNReal_le_iff_le_coe.mpr ht.2
        have h1' := twoBarrierReflect_eq_twoBarrierReflectOn hαβ hYω hle
        rw [ht_coe] at h1'; rw [← h1', ← hXω t.toNNReal]
    have hpos : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        twoBarrierRegPosOn α β 0 (T : ℝ) (fun s ↦ Y s.toNNReal ω) t = ℓPos t.toNNReal ω :=
      fun t ht ↦ by
        have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
        have hle := Real.toNNReal_le_iff_le_coe.mpr ht.2
        have h1' := twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hYω hle
        rw [ht_coe] at h1'; rw [← h1', ← hPω t.toNNReal]
    have hneg : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        twoBarrierRegNegOn α β 0 (T : ℝ) (fun s ↦ Y s.toNNReal ω) t = ℓNeg t.toNNReal ω :=
      fun t ht ↦ by
        have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
        have hle := Real.toNNReal_le_iff_le_coe.mpr ht.2
        have h1' := twoBarrierRegNeg_eq_twoBarrierRegNegOn hαβ hYω hle
        rw [ht_coe] at h1'; rw [← h1', ← hNω t.toNNReal]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [← href t ht, ← hpos t ht, ← hneg t ht]; exact h1 t ht
    · dsimp only; rw [← href t ht]; exact h2 t ht
    · dsimp only; rw [← hpos 0 ⟨le_rfl, T.coe_nonneg⟩]; exact h3
    · dsimp only; rw [← hneg 0 ⟨le_rfl, T.coe_nonneg⟩]; exact h4
    · intro s hs r hr hsr; dsimp only; rw [← hpos s hs, ← hpos r hr]; exact h5 hs hr hsr
    · intro s hs r hr hsr; dsimp only; rw [← hneg s hs, ← hneg r hr]; exact h6 hs hr hsr
    · intro s r hs hr hsr hgt; dsimp only; rw [← hpos s hs, ← hpos r hr]
      exact h7 hs hr hsr fun u hu ↦ by
        dsimp only [Function.comp_def]
        rw [href u ⟨hs.1.trans hu.1, hu.2.trans hr.2⟩]; exact hgt u hu
    · intro s r hs hr hsr hlt; dsimp only; rw [← hneg s hs, ← hneg r hr]
      exact h8 hs hr hsr fun u hu ↦ by
        dsimp only [Function.comp_def]
        rw [href u ⟨hs.1.trans hu.1, hu.2.trans hr.2⟩]; exact hlt u hu

/-- Invariance of `ProbabilityTheory.IsTwoBarrierReflectedSDESolution` under clamping the
coefficients `b` and `σ` to `[α, β]` via `Set.projIcc α β hαβ.le` whenever `X` takes values
everywhere in `[α, β]`. -/
theorem isTwoBarrierReflectedSDESolution_clamp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    {α β : ℝ} (hαβ : α < β) (b σ : ℝ → ℝ)
    (x : ℝ) {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ} (hX_mem : ∀ t ω, X t ω ∈ Icc α β) :
    IsTwoBarrierReflectedSDESolution ℱ W P α β
        (fun y ↦ b (Set.projIcc α β hαβ.le y : ℝ))
        (fun y ↦ σ (Set.projIcc α β hαβ.le y : ℝ)) x X Y ℓPos ℓNeg ↔
      IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg := by
  have hb_eq : (fun t ω ↦ b (Set.projIcc α β hαβ.le (X t ω) : ℝ)) = fun t ω ↦ b (X t ω) := by
    ext t ω; rw [Set.projIcc_of_mem hαβ.le (hX_mem t ω)]
  have hσ_eq : (fun t ω ↦ σ (Set.projIcc α β hαβ.le (X t ω) : ℝ)) = fun t ω ↦ σ (X t ω) := by
    ext t ω; rw [Set.projIcc_of_mem hαβ.le (hX_mem t ω)]
  simp only [isTwoBarrierReflectedSDESolution_iff, hb_eq, hσ_eq]

private lemma ext_measure_nnreal_of_Iic {μ ν : Measure ℝ≥0}
    (hfin : ∀ t : ℝ≥0, μ (Iic t) < ⊤) (heq : ∀ t : ℝ≥0, μ (Iic t) = ν (Iic t)) :
    μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ≥0 → Set ℝ≥0))
    (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (by rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic])
    (by rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _; exact ⟨min r₁ r₂, by ext s; simp⟩)
    (by ext s; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge s)
    (fun n ↦ ⟨(n : ℝ≥0), rfl⟩)
    (fun n ↦ (hfin n).ne)
    (by rintro _ ⟨r, rfl⟩; exact heq r)

private lemma stieltjes_measure_Iic_nnreal (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure (Iic t) = ENNReal.ofReal (f t - f 0) := by
  have hset : Iic t = Icc (0 : ℝ≥0) t := by ext s; simp
  have hbot : IsBot (0 : ℝ≥0) := isBot_bot
  rw [hset, StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot]

private lemma stieltjes_measure_eq_of_sub_zero_eq {f g : StieltjesFunction ℝ≥0}
    (hfg : ∀ t : ℝ≥0, f t - f 0 = g t - g 0) : f.measure = g.measure :=
  ext_measure_nnreal_of_Iic
    (fun t ↦ by rw [stieltjes_measure_Iic_nnreal]; exact ENNReal.ofReal_lt_top)
    fun t ↦ by rw [stieltjes_measure_Iic_nnreal, stieltjes_measure_Iic_nnreal, hfg t]

/-- Almost surely, any Stieltjes function representing `ℓPos · ω` concentrates on
`{s | X s ω = α}` and satisfies
`∫ s in Ioc 0 T, g (X s ω) ∂L.measure = g α * (ℓPos T ω - max 0 (α - x))`. -/
theorem ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ (L : StieltjesFunction ℝ≥0), (∀ t, L t = ℓPos t ω) →
      (∀ᵐ s ∂L.measure, X s ω = α) ∧
      ∀ (g : ℝ → ℝ) (T : ℝ≥0),
        ∫ s in Ioc 0 T, g (X s ω) ∂L.measure = g α * (ℓPos T ω - max 0 (α - x)) := by
  filter_upwards [h.ae_continuous_Y, h.ae_eq_twoBarrierReflect, h.ae_eq_twoBarrierRegPos,
    h.ae_ℓPos_zero_eq] with ω hYω hXω hPω hP0 L hL
  have hL_eq : L.measure =
      (RoughPath.twoBarrierStieltjesPos α β h.lt (fun s ↦ Y s ω) hYω).measure :=
    stieltjes_measure_eq_of_sub_zero_eq fun t ↦ by
      rw [hL t, hL 0, hPω t, hPω 0, RoughPath.twoBarrierStieltjesPos_apply,
        RoughPath.twoBarrierStieltjesPos_apply]
  refine ⟨?_, fun g T ↦ ?_⟩
  · rw [hL_eq]
    filter_upwards [RoughPath.ae_eq_alpha_twoBarrierStieltjesPos h.lt hYω] with s hs
    exact (hXω s).trans hs
  · rw [hL_eq]
    have hcongr : ∫ s in Ioc (0 : ℝ≥0) T, g (X s ω)
        ∂(RoughPath.twoBarrierStieltjesPos α β h.lt (fun s ↦ Y s ω) hYω).measure =
        ∫ s in Ioc (0 : ℝ≥0) T, g (RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) s)
        ∂(RoughPath.twoBarrierStieltjesPos α β h.lt (fun s ↦ Y s ω) hYω).measure :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrArg g (hXω s)
    rw [hcongr, RoughPath.setIntegral_comp_twoBarrierReflect_pos h.lt hYω g T,
      ← hPω T, ← hPω 0, hP0]

/-- Almost surely, any Stieltjes function representing `ℓNeg · ω` concentrates on
`{s | X s ω = β}` and satisfies
`∫ s in Ioc 0 T, g (X s ω) ∂L.measure = g β * (ℓNeg T ω - max 0 (x - β))`. -/
theorem ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_neg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ (L : StieltjesFunction ℝ≥0), (∀ t, L t = ℓNeg t ω) →
      (∀ᵐ s ∂L.measure, X s ω = β) ∧
      ∀ (g : ℝ → ℝ) (T : ℝ≥0),
        ∫ s in Ioc 0 T, g (X s ω) ∂L.measure = g β * (ℓNeg T ω - max 0 (x - β)) := by
  filter_upwards [h.ae_continuous_Y, h.ae_eq_twoBarrierReflect, h.ae_eq_twoBarrierRegNeg,
    h.ae_ℓNeg_zero_eq] with ω hYω hXω hNω hN0 L hL
  have hL_eq : L.measure =
      (RoughPath.twoBarrierStieltjesNeg α β h.lt (fun s ↦ Y s ω) hYω).measure :=
    stieltjes_measure_eq_of_sub_zero_eq fun t ↦ by
      rw [hL t, hL 0, hNω t, hNω 0, RoughPath.twoBarrierStieltjesNeg_apply,
        RoughPath.twoBarrierStieltjesNeg_apply]
  refine ⟨?_, fun g T ↦ ?_⟩
  · rw [hL_eq]
    filter_upwards [RoughPath.ae_eq_beta_twoBarrierStieltjesNeg h.lt hYω] with s hs
    exact (hXω s).trans hs
  · rw [hL_eq]
    have hcongr : ∫ s in Ioc (0 : ℝ≥0) T, g (X s ω)
        ∂(RoughPath.twoBarrierStieltjesNeg α β h.lt (fun s ↦ Y s ω) hYω).measure =
        ∫ s in Ioc (0 : ℝ≥0) T, g (RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) s)
        ∂(RoughPath.twoBarrierStieltjesNeg α β h.lt (fun s ↦ Y s ω) hYω).measure :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrArg g (hXω s)
    rw [hcongr, RoughPath.setIntegral_comp_twoBarrierReflect_neg h.lt hYω g T,
      ← hNω T, ← hNω 0, hN0]

/-- Boundary-indicator Stieltjes integral at the lower barrier `α` for
`ProbabilityTheory.IsTwoBarrierReflectedSDESolution`. -/
theorem ae_setIntegral_indicator_singleton_isTwoBarrierReflectedSDESolution_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ (L : StieltjesFunction ℝ≥0), (∀ t, L t = ℓPos t ω) →
      ∀ T : ℝ≥0, ∫ s in Ioc 0 T, ({α} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (X s ω) ∂L.measure =
        ℓPos T ω - max 0 (α - x) :=
  (ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_pos h).mono fun _ hω L hL T ↦ by
    simpa using (hω L hL).2 (({α} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) T

/-- Boundary-indicator Stieltjes integral at the upper barrier `β` for
`ProbabilityTheory.IsTwoBarrierReflectedSDESolution`. -/
theorem ae_setIntegral_indicator_singleton_isTwoBarrierReflectedSDESolution_neg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} {b σ : ℝ → ℝ} {x : ℝ} {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ}
    (h : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg) :
    ∀ᵐ ω ∂P, ∀ (L : StieltjesFunction ℝ≥0), (∀ t, L t = ℓNeg t ω) →
      ∀ T : ℝ≥0, ∫ s in Ioc 0 T, ({β} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (X s ω) ∂L.measure =
        ℓNeg T ω - max 0 (x - β) :=
  (ae_setIntegral_comp_isTwoBarrierReflectedSDESolution_neg h).mono fun _ hω L hL T ↦ by
    simpa using (hω L hL).2 (({β} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) T

end Predicate

end ProbabilityTheory
