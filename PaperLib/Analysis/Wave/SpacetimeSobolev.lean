module

public import PaperLib.Analysis.Wave.CausalGeometry
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# Bochner-Sobolev Spacetime Spaces, Restriction, Zero Extension, and Continuous Representatives

This module constructs the genuine Bochner-Sobolev spacetime hierarchy
$$\mathscr{H}^s(\Omega, T) = \bigcap_{k = 0}^s C^k([0, T]; H^{s - k}(\Omega))$$
over open spatial domains `Ω : Opens (EuclideanSpace ℝ (Fin 3))` using `TauCeti.Wkp`:

1. **Spatial Ball Open Domains and Iterated Lower-Order `Wkp` Projections**:
   `spatialBallOpens ρ`, `Wkp.lowerOrderIterL`, and `Wkp.lowerOrderIter`, together with norm
   contraction (`Wkp.norm_lowerOrderIter_le`) and commutation with spatial restriction
   (`Wkp.restrictL_lowerOrderIter`).
2. **Bochner-Sobolev Carrier `SpacetimeSobolev Ω s T` and Normed-Space Structure**:
   `SpacetimeSobolev`, its `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, and `NormedSpace ℝ`
   instances under the norm `∑_{k = 0}^s sup_{t ∈ [0, max 0 T]} ‖∂_t^k u(t)‖_{H^{s - k}(Ω)}`,
   together with time-slice evaluation (`evalTime`, `dt1`, `dt2`), interior Fréchet time
   differentiation (`hasDerivAt_evalTime_of_mem_Ioo`, `hasDerivAt_dt1_of_mem_Ioo`), and uniqueness
   from time-zero-order slices (`SpacetimeSobolev.ext_evalTime`).
3. **Spatial Restriction, Compact-Support Zero Extension, and `C⁰` Representatives**:
   `SpacetimeSobolev.restrictSpatial`, isometric extension by zero
   `SpacetimeSobolev.extendByZeroSpatial` across compactly contained spatial supports via open-cover
   gluing (`TauCeti.Wkp.exists_glue_of_restrictL_eq`), and the jointly continuous whole-space
   representative `SpacetimeSobolev.continuousRep` for `s ≥ 2` via Morrey's embedding
   `TauCeti.Wkp.toZeroAtInfty` ($2 \cdot 2 > 3$).

## Main declarations

* `TauCeti.spatialBallOpens`
* `TauCeti.Wkp.lowerOrderIterL`, `TauCeti.Wkp.lowerOrderIter`
* `TauCeti.SpacetimeSobolev`, `TauCeti.SpacetimeSobolev.evalTime`,
  `TauCeti.SpacetimeSobolev.dt1`, `TauCeti.SpacetimeSobolev.dt2`,
  `TauCeti.SpacetimeSobolev.const`
* `TauCeti.SpacetimeSobolev.restrictSpatial`,
  `TauCeti.SpacetimeSobolev.extendByZeroSpatial`,
  `TauCeti.SpacetimeSobolev.norm_extendByZeroSpatial`,
  `TauCeti.SpacetimeSobolev.value_evalTime_extendByZeroSpatial`,
  `TauCeti.SpacetimeSobolev.restrictSpatial_extendByZeroSpatial`
* `TauCeti.SpacetimeSobolev.continuousRep`,
  `TauCeti.SpacetimeSobolev.continuous_continuousRep`,
  `TauCeti.SpacetimeSobolev.abs_continuousRep_le`,
  `TauCeti.SpacetimeSobolev.evalTime_ae_eq_continuousRep`,
  `TauCeti.exists_nonzero_spacetimeSobolev_ball`

## References

* Xi Chen, Shuai Lu, Ruochong Zhang, *Stable inversion of potential in nonlinear wave equations
  with cubic nonlinearity*, arXiv:2501.00748 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology WithLp
open scoped ENNReal ContDiff Pointwise

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Spatial ball open domains -/

section SpatialBallOpens

/-- The open spatial ball `B(0, ρ) ⊆ ℝ³` bundled as an element of
`Opens (EuclideanSpace ℝ (Fin 3))`. -/
def spatialBallOpens (ρ : ℝ) : Opens E3 := ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩

/-- Definitional unfolding of `TauCeti.spatialBallOpens`. -/
theorem spatialBallOpens_def (ρ : ℝ) :
    spatialBallOpens ρ = ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩ := (rfl)

/-- Carrier set of `spatialBallOpens ρ`. -/
@[simp, grind =]
theorem coe_spatialBallOpens (ρ : ℝ) :
    (spatialBallOpens ρ : Set E3) = Metric.ball 0 ρ := (rfl)

/-- Membership in `spatialBallOpens ρ` is `‖x‖ < ρ`. -/
@[simp, grind =]
theorem mem_spatialBallOpens_iff {ρ : ℝ} {x : E3} :
    x ∈ spatialBallOpens ρ ↔ ‖x‖ < ρ := by simp [spatialBallOpens]

/-- Monotonicity of `spatialBallOpens` in the radius `ρ`. -/
theorem spatialBallOpens_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    spatialBallOpens ρ₁ ≤ spatialBallOpens ρ₂ :=
  Metric.ball_subset_ball h

end SpatialBallOpens

/-! ### 2. Iterated lower-order `Wkp` projection and compact-support zero extension -/

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Continuous linear projection `Wkp mu Omega p s →L[ℝ] Wkp mu Omega p j` for `j ≤ s`,
forgetting weak derivatives of order strictly above `j`. -/
def lowerOrderIterL (j : ℕ) :
    ∀ {s : ℕ} (_ : j ≤ s), Wkp mu Omega p s →L[ℝ] Wkp mu Omega p j
  | 0, h =>
    (Nat.le_zero.mp h).symm ▸ ContinuousLinearMap.id ℝ (Wkp mu Omega p 0)
  | s' + 1, h =>
    if hjs : j = s' + 1 then
      hjs.symm ▸ ContinuousLinearMap.id ℝ (Wkp mu Omega p (s' + 1))
    else
      (lowerOrderIterL j (Nat.le_of_lt_succ (lt_of_le_of_ne h hjs))).comp
        (lowerOrderL s')

/-- Unbundled iterated lower-order projection `Wkp mu Omega p s → Wkp mu Omega p j` for `j ≤ s`. -/
def lowerOrderIter {j s : ℕ} (h : j ≤ s) (u : Wkp mu Omega p s) : Wkp mu Omega p j :=
  lowerOrderIterL j h u

/-- Definitional unfolding of `TauCeti.Wkp.lowerOrderIter`. -/
theorem lowerOrderIter_def {j s : ℕ} (h : j ≤ s) (u : Wkp mu Omega p s) :
    lowerOrderIter h u = lowerOrderIterL j h u := (rfl)

/-- Applying `lowerOrderIterL` evaluates `lowerOrderIter`. -/
@[simp, grind =]
theorem lowerOrderIterL_apply {j s : ℕ} (h : j ≤ s) (u : Wkp mu Omega p s) :
    lowerOrderIterL j h u = lowerOrderIter h u := (rfl)

/-- At `j = s`, `lowerOrderIterL` is the identity continuous linear map. -/
@[simp]
theorem lowerOrderIterL_self (s : ℕ) (h : s ≤ s := le_rfl) :
    lowerOrderIterL (mu := mu) (Omega := Omega) (p := p) s h =
      ContinuousLinearMap.id ℝ (Wkp mu Omega p s) := by
  cases s with
  | zero =>
    have h0 : Nat.le_zero.mp h = rfl := Subsingleton.elim _ _
    simp [lowerOrderIterL]
  | succ s' => simp [lowerOrderIterL]

/-- At `j = s`, `lowerOrderIter` is the identity map. -/
@[simp]
theorem lowerOrderIter_self {s : ℕ} (h : s ≤ s) (u : Wkp mu Omega p s) :
    lowerOrderIter h u = u := by
  rw [← lowerOrderIterL_apply, lowerOrderIterL_self]
  rfl

/-- Successor recursion for `lowerOrderIterL` when `j ≤ s`. -/
theorem lowerOrderIterL_succ {j s : ℕ} (h : j ≤ s) (h' : j ≤ s + 1 := Nat.le_succ_of_le h) :
    lowerOrderIterL (mu := mu) (Omega := Omega) (p := p) j h' =
      (lowerOrderIterL j h).comp (lowerOrderL s) := by
  have hne : j ≠ s + 1 := by omega
  simp [lowerOrderIterL, hne]

/-- Successor recursion for `lowerOrderIter` when `j ≤ s`. -/
theorem lowerOrderIter_succ {j s : ℕ} (h : j ≤ s) (h' : j ≤ s + 1)
    (u : Wkp mu Omega p (s + 1)) :
    lowerOrderIter h' u = lowerOrderIter h (lowerOrder s u) := by
  rw [← lowerOrderIterL_apply, lowerOrderIterL_succ h h', ContinuousLinearMap.comp_apply,
    lowerOrderIterL_apply, lowerOrderL_apply]

/-- Single-step specialization `lowerOrderIter (Nat.le_succ k) u = lowerOrder k u`. -/
theorem lowerOrderIter_step (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    lowerOrderIter (Nat.le_succ k) u = lowerOrder k u := by
  rw [lowerOrderIter_succ le_rfl (Nat.le_succ k), lowerOrderIter_self]

/-- `lowerOrderIter` preserves the underlying `L^p` value component. -/
@[simp, grind =]
theorem value_lowerOrderIter {j s : ℕ} (h : j ≤ s) (u : Wkp mu Omega p s) :
    value j (lowerOrderIter h u) = value s u := by
  induction s with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp h; rw [lowerOrderIter_self]
  | succ s' ih =>
    by_cases hjs : j = s' + 1
    · subst hjs; rw [lowerOrderIter_self]
    · have hj : j ≤ s' := by omega
      rw [lowerOrderIter_succ hj h, ih hj, value_succ]

/-- `lowerOrderIter` produces zero when applied to `0`. -/
@[simp]
theorem lowerOrderIter_zero {j s : ℕ} (h : j ≤ s) :
    lowerOrderIter (mu := mu) (Omega := Omega) (p := p) h 0 = 0 :=
  (lowerOrderIterL j h).map_zero

/-- `lowerOrderIter` is norm-nonincreasing. -/
theorem norm_lowerOrderIter_le {j s : ℕ} (h : j ≤ s) (u : Wkp mu Omega p s) :
    ‖lowerOrderIter h u‖ ≤ ‖u‖ := by
  induction s with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp h; rw [lowerOrderIter_self]
  | succ s' ih =>
    by_cases hjs : j = s' + 1
    · subst hjs; rw [lowerOrderIter_self]
    · have hj : j ≤ s' := by omega
      rw [lowerOrderIter_succ hj h]
      exact (ih hj _).trans (norm_lowerOrder_le s' u)

/-- Operator norm bound `‖lowerOrderIterL j h‖ ≤ 1`. -/
theorem norm_lowerOrderIterL_le_one {j s : ℕ} (h : j ≤ s) :
    ‖lowerOrderIterL (mu := mu) (Omega := Omega) (p := p) j h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul, lowerOrderIterL_apply] using norm_lowerOrderIter_le h u

/-- Spatial restriction commutes with `lowerOrderIter`. -/
theorem restrictL_lowerOrderIter (hU : U ≤ Omega) {j s : ℕ} (h : j ≤ s)
    (u : Wkp mu Omega p s) :
    restrictL hU j (lowerOrderIter h u) = lowerOrderIter h (restrictL hU s u) := by
  apply ext j
  rw [value_restrictL, value_lowerOrderIter, value_lowerOrderIter, value_restrictL]

end Wkp

section WkpExtendByZeroKer

/-- Exterior open complement `(Kᶜ ∩ V)` bundled as an element of `Opens E`. -/
def extComplOpens {E : Type*} [TopologicalSpace E] (V : Opens E) {K : Set E}
    (hK : IsClosed K) : Opens E :=
  ⟨Kᶜ, hK.isOpen_compl⟩ ⊓ V

/-- Inclusion `extComplOpens V hK ≤ V`. -/
theorem extComplOpens_le {E : Type*} [TopologicalSpace E] (V : Opens E) {K : Set E}
    (hK : IsClosed K) : extComplOpens V hK ≤ V :=
  inf_le_right

/-- Underlying set `(Kᶜ ∩ V)` of `TauCeti.extComplOpens`. -/
@[simp, grind =]
theorem coe_extComplOpens {E : Type*} [TopologicalSpace E] (V : Opens E) {K : Set E}
    (hK : IsClosed K) : (extComplOpens V hK : Set E) = Kᶜ ∩ (V : Set E) := (rfl)

private lemma extComplCover_le {E : Type*} [TopologicalSpace E] {U Omega : Opens E} {K : Set E}
    (hU : U ≤ Omega) (hK : IsClosed K) :
    ∀ b : Bool, (if b then U else extComplOpens Omega hK) ≤ Omega
  | true => hU
  | false => extComplOpens_le Omega hK

private lemma extComplCover_iSup {E : Type*} [TopologicalSpace E] {U Omega : Opens E} {K : Set E}
    (hK : IsClosed K) (hK_sub : K ⊆ U) :
    Omega ≤ ⨆ b : Bool, (if b then U else extComplOpens Omega hK) := by
  rw [Opens.le_iSup_iff_subset_iUnion]
  intro x hx
  by_cases hxK : x ∈ K
  · exact Set.mem_iUnion.mpr ⟨true, hK_sub hxK⟩
  · exact Set.mem_iUnion.mpr ⟨false, hxK, hx⟩

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U Omega : Opens E} {K : Set E} {p : ENNReal} [Fact (1 ≤ p)]

private lemma mem_ker_restrictL_extComplOpens_iff (hK : IsClosed K) (k : ℕ)
    (u : Wkp mu U p k) :
    u ∈ LinearMap.ker
        (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap ↔
      ∀ᵐ x ∂mu.restrict (U : Set E), x ∉ K → Wkp.value k u x = 0 := by
  let W : Opens E := extComplOpens U hK
  have hW : W ≤ U := extComplOpens_le U hK
  have hKmeas : MeasurableSet (Kᶜ : Set E) := hK.isOpen_compl.measurableSet
  have hcoe : (W : Set E) = Kᶜ ∩ (U : Set E) := coe_extComplOpens U hK
  have hmeas_eq : mu.restrict (W : Set E) = (mu.restrict (U : Set E)).restrict Kᶜ := by
    rw [hcoe, Measure.restrict_restrict hKmeas]
  constructor
  · intro hker
    have hzero : Wkp.restrictL hW k u = 0 := hker
    have hval : Wkp.value k (Wkp.restrictL hW k u) = 0 := by
      rw [hzero, ← Wkp.valueL_apply, map_zero]
    have haeW : ∀ᵐ x ∂mu.restrict (W : Set E), Wkp.value k u x = 0 := by
      filter_upwards [(Wkp.value_restrictL_ae hW k u).symm,
        Lp.coeFn_zero ℝ p (mu.restrict (W : Set E))] with x hx h0
      rw [hx, hval, h0]
      rfl
    rwa [hmeas_eq, ae_restrict_iff' hKmeas] at haeW
  · intro hsupp
    change Wkp.restrictL hW k u = 0
    apply Wkp.ext k
    rw [← Wkp.valueL_apply k 0, map_zero]
    apply Lp.ext
    have haeW : ∀ᵐ x ∂mu.restrict (W : Set E), Wkp.value k u x = 0 := by
      rwa [hmeas_eq, ae_restrict_iff' hKmeas]
    filter_upwards [Wkp.value_restrictL_ae hW k u, haeW,
      Lp.coeFn_zero ℝ p (mu.restrict (W : Set E))] with x h1 h2 h0
    rw [h1, h2, h0]
    rfl

/-- Gluing existence and norm bound on the 2-set open cover `{U, extComplOpens Omega hK}`. -/
theorem exists_unique_glue_extCompl (hU : U ≤ Omega) (hK : IsClosed K) (hK_sub : K ⊆ U)
    (k : ℕ)
    (u : LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap) :
    ∃ v : Wkp mu Omega p k,
      Wkp.restrictL hU k v = u.val ∧
      Wkp.restrictL (extComplOpens_le Omega hK) k v = 0 ∧
      ‖v‖ ≤ ‖(u.val : Wkp mu U p k)‖ := by
  let V : Bool → Opens E := fun b ↦ if b then U else extComplOpens Omega hK
  let w : ∀ b, Wkp mu (V b) p k := fun b ↦ Bool.rec 0 u.val b
  have hcompat : ∀ i j : Bool,
      Wkp.restrictL (inf_le_left : V i ⊓ V j ≤ V i) k (w i) =
        Wkp.restrictL (inf_le_right : V i ⊓ V j ≤ V j) k (w j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · simp only [V, w, map_zero]
      symm
      have hleW : extComplOpens Omega hK ⊓ U ≤ extComplOpens U hK := by
        intro x hx
        change x ∈ (extComplOpens U hK : Set E)
        rw [coe_extComplOpens]
        exact ⟨((coe_extComplOpens Omega hK).subset hx.1).1, hx.2⟩
      rw [← Wkp.restrictL_restrictL (extComplOpens_le U hK) hleW]
      have hu0 : Wkp.restrictL (extComplOpens_le U hK) k u.val = 0 := u.property
      rw [hu0, map_zero]
    · simp only [V, w, map_zero]
      have hleW : U ⊓ extComplOpens Omega hK ≤ extComplOpens U hK := by
        intro x hx
        change x ∈ (extComplOpens U hK : Set E)
        rw [coe_extComplOpens]
        exact ⟨((coe_extComplOpens Omega hK).subset hx.2).1, hx.1⟩
      rw [← Wkp.restrictL_restrictL (extComplOpens_le U hK) hleW]
      have hu0 : Wkp.restrictL (extComplOpens_le U hK) k u.val = 0 := u.property
      rw [hu0, map_zero]
    · rfl
  obtain ⟨v, hv, hvn⟩ :=
    Wkp.exists_glue_of_restrictL_eq (extComplCover_le hU hK) (extComplCover_iSup hK hK_sub) k w
      hcompat
  refine ⟨v, hv true, hv false, ?_⟩
  have hsum : (∑ b : Bool, ‖w b‖) = ‖(u.val : Wkp mu U p k)‖ := by
    simp [w]
  exact hvn.trans_eq hsum

/-- Isometric linear extension by zero on the closed subspace of `Wkp mu U p k` vanishing outside
`K`. -/
def wkpExtendByZeroKerₗᵢ (hU : U ≤ Omega) (hK : IsClosed K) (hK_sub : K ⊆ U) (k : ℕ) :
    LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap
        →ₗᵢ[ℝ] Wkp mu Omega p k where
  toFun u := (exists_unique_glue_extCompl hU hK hK_sub k u).choose
  map_add' u₁ u₂ := by
    have h₁ := (exists_unique_glue_extCompl hU hK hK_sub k u₁).choose_spec
    have h₂ := (exists_unique_glue_extCompl hU hK hK_sub k u₂).choose_spec
    have h₁₂ := (exists_unique_glue_extCompl hU hK hK_sub k (u₁ + u₂)).choose_spec
    refine Wkp.ext_of_restrictL_eq (extComplCover_le hU hK) (extComplCover_iSup hK hK_sub) k ?_
    intro b
    cases b
    · simp [h₁.2.1, h₂.2.1, h₁₂.2.1]
    · simp [h₁.1, h₂.1, h₁₂.1]
  map_smul' c u := by
    have hu := (exists_unique_glue_extCompl hU hK hK_sub k u).choose_spec
    have hcu := (exists_unique_glue_extCompl hU hK hK_sub k (c • u)).choose_spec
    refine Wkp.ext_of_restrictL_eq (extComplCover_le hU hK) (extComplCover_iSup hK hK_sub) k ?_
    intro b
    cases b
    · simp [hu.2.1, hcu.2.1]
    · simp [hu.1, hcu.1]
  norm_map' u := by
    have hu := (exists_unique_glue_extCompl hU hK hK_sub k u).choose_spec
    refine le_antisymm hu.2.2 ?_
    have heq : ‖u‖ = ‖(u.val : Wkp mu U p k)‖ := rfl
    rw [heq, ← hu.1]
    exact Wkp.norm_restrictL_le hU k _

private lemma restrictL_wkpExtendByZeroKerₗᵢ_dom (hU : U ≤ Omega) (hK : IsClosed K)
    (hK_sub : K ⊆ U) (k : ℕ)
    (u : LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap) :
    Wkp.restrictL hU k (wkpExtendByZeroKerₗᵢ hU hK hK_sub k u) = u.val :=
  (exists_unique_glue_extCompl hU hK hK_sub k u).choose_spec.1

private lemma restrictL_wkpExtendByZeroKerₗᵢ_compl (hU : U ≤ Omega) (hK : IsClosed K)
    (hK_sub : K ⊆ U) (k : ℕ)
    (u : LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap) :
    Wkp.restrictL (extComplOpens_le Omega hK) k
      (wkpExtendByZeroKerₗᵢ hU hK hK_sub k u) = 0 :=
  (exists_unique_glue_extCompl hU hK hK_sub k u).choose_spec.2.1

private lemma value_wkpExtendByZeroKerₗᵢ (hU : U ≤ Omega) (hK : IsClosed K) (hK_sub : K ⊆ U)
    (k : ℕ)
    (u : LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) k).toLinearMap) :
    Wkp.value k (wkpExtendByZeroKerₗᵢ hU hK hK_sub k u) =
      extendByZeroLpₗᵢ ℝ mu U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
        (Wkp.value k u.val) := by
  symm
  let v := wkpExtendByZeroKerₗᵢ hU hK hK_sub k u
  let h : E → ℝ := K.indicator (Wkp.value k u.val)
  have hsupp_h : Function.support h ⊆ (U : Set E) := by
    intro x hx
    by_contra hxU
    apply hx
    exact Set.indicator_of_notMem (fun hxK ↦ hxU (hK_sub hxK)) _
  have hu_ae : ∀ᵐ x ∂mu.restrict (U : Set E), Wkp.value k u.val x = h x := by
    filter_upwards [(mem_ker_restrictL_extComplOpens_iff hK k u.val).mp u.property] with x hx
    by_cases hxK : x ∈ K
    · simp [h, hxK]
    · simp [h, hxK, hx hxK]
  have hv_ae : ∀ᵐ x ∂mu.restrict (Omega : Set E), Wkp.value k v x = h x := by
    let V : Bool → Opens E := fun b ↦ if b then U else extComplOpens Omega hK
    refine ae_restrict_of_subset_iUnion_isOpen (fun b ↦ (V b).isOpen)
      (Opens.le_iSup_iff_subset_iUnion.mp (extComplCover_iSup hK hK_sub)) ?_
    intro b
    cases b
    · have h0 : Wkp.restrictL (extComplOpens_le Omega hK) k v = 0 :=
        restrictL_wkpExtendByZeroKerₗᵢ_compl hU hK hK_sub k u
      have hval0 : Wkp.value k
          (Wkp.restrictL (extComplOpens_le Omega hK) k v) = 0 := by
        rw [h0, ← Wkp.valueL_apply, map_zero]
      filter_upwards [Wkp.value_restrictL_ae (extComplOpens_le Omega hK) k v,
        Lp.coeFn_zero ℝ p (mu.restrict (extComplOpens Omega hK : Set E)),
        ae_restrict_mem (extComplOpens Omega hK).isOpen.measurableSet] with x hx1 hx0 hxmem
      rw [← hx1, hval0, hx0]
      exact (Set.indicator_of_notMem ((coe_extComplOpens Omega hK).subset hxmem).1 _).symm
    · have hdom : Wkp.restrictL hU k v = u.val :=
        restrictL_wkpExtendByZeroKerₗᵢ_dom hU hK hK_sub k u
      filter_upwards [Wkp.value_restrictL_ae hU k v, hu_ae] with x hx1 hx2
      rw [← hx1, hdom, hx2]
  exact extendByZeroLpₗᵢ_eq_of_ae_eq ℝ U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
    hsupp_h hu_ae hv_ae

/-- `lowerOrderIter` preserves membership in the exterior-complement kernel. -/
theorem lowerOrderIter_mem_ker_extCompl (hK : IsClosed K) {j m : ℕ} (h : j ≤ m)
    {u : Wkp mu U p m}
    (hu : u ∈ LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) m).toLinearMap) :
    Wkp.lowerOrderIter h u ∈
      LinearMap.ker
        (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) j).toLinearMap := by
  change Wkp.restrictL (extComplOpens_le U hK) j (Wkp.lowerOrderIter h u) = 0
  have hu0 : Wkp.restrictL (extComplOpens_le U hK) m u = 0 := hu
  rw [Wkp.restrictL_lowerOrderIter, hu0, Wkp.lowerOrderIter_zero]

private lemma lowerOrderIter_wkpExtendByZeroKerₗᵢ (hU : U ≤ Omega) (hK : IsClosed K)
    (hK_sub : K ⊆ U) {j m : ℕ} (h : j ≤ m)
    (u : LinearMap.ker
      (Wkp.restrictL (mu := mu) (p := p) (extComplOpens_le U hK) m).toLinearMap) :
    Wkp.lowerOrderIter h (wkpExtendByZeroKerₗᵢ hU hK hK_sub m u) =
      wkpExtendByZeroKerₗᵢ hU hK hK_sub j ⟨Wkp.lowerOrderIter h u.val,
        lowerOrderIter_mem_ker_extCompl hK h u.property⟩ := by
  apply Wkp.ext j
  rw [Wkp.value_lowerOrderIter, value_wkpExtendByZeroKerₗᵢ, value_wkpExtendByZeroKerₗᵢ,
    Wkp.value_lowerOrderIter]

end WkpExtendByZeroKer

/-! ### 3. Bochner-Sobolev carrier `SpacetimeSobolev Ω s T` and normed-space structure -/

section SpacetimeSobolevCarrier

/-- An element of the Bochner-Sobolev hierarchy
`mathscr{H}^s(Ω, T) = ⋂_{k = 0}^s C^k([0, T]; H^{s - k}(Ω))`, storing the time-derivative slices
`∂_t^k u : ℝ → Wkp volume Ω 2 (s - k)` (`0 ≤ k ≤ s`), clamped to their endpoint values outside
`[0, max 0 T]`, continuous on `[0, max 0 T]`, and coupled by Fréchet differentiation within
`[0, max 0 T]` via `Wkp.lowerOrderIter`. -/
structure SpacetimeSobolev (Ω : Opens E3) (s : ℕ) (T : ℝ) : Type where
  /-- The `k`-th time-derivative slice `t ↦ ∂_t^k u(t)` valued in `H^{s - k}(Ω)`. -/
  slice : ∀ (k : ℕ), k ≤ s → ℝ → Wkp (volume : Measure E3) Ω 2 (s - k)
  /-- Continuity of each `k`-th slice on `[0, max 0 T]`. -/
  continuousOn_slice :
    ∀ (k : ℕ) (hk : k ≤ s), ContinuousOn (slice k hk) (Set.Icc 0 (max 0 T))
  /-- Canonical left-endpoint clamping for `t < 0`. -/
  slice_of_lt_zero :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), t < 0 → slice k hk t = slice k hk 0
  /-- Canonical right-endpoint clamping for `max 0 T < t`. -/
  slice_of_gt_top :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), max 0 T < t → slice k hk t = slice k hk (max 0 T)
  /-- Coupling between consecutive time-derivative slices on `[0, max 0 T]`. -/
  hasDerivWithinAt_slice :
    ∀ (k : ℕ) (hk : k + 1 ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      HasDerivWithinAt
        (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (slice k (Nat.le_of_succ_le hk) τ))
        (slice (k + 1) hk t) (Set.Icc 0 (max 0 T)) t

namespace SpacetimeSobolev

variable {Ω U : Opens E3} {s : ℕ} {T : ℝ}

/-- Extensionality for `SpacetimeSobolev`: two fields are equal when all slices agree. -/
@[ext]
theorem ext {u v : SpacetimeSobolev Ω s T}
    (h : ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), u.slice k hk t = v.slice k hk t) : u = v := by
  cases u
  cases v
  congr
  funext k hk t
  exact h k hk t

/-- Two `SpacetimeSobolev` fields agree everywhere as soon as their slices agree on
`[0, max 0 T]`. -/
theorem ext_on_timeDom {u v : SpacetimeSobolev Ω s T}
    (h : ∀ (k : ℕ) (hk : k ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      u.slice k hk t = v.slice k hk t) : u = v := by
  refine ext fun k hk t ↦ ?_
  rcases lt_trichotomy t 0 with ht0 | rfl | ht_pos
  · rw [u.slice_of_lt_zero k hk t ht0, v.slice_of_lt_zero k hk t ht0]
    exact h k hk 0 ⟨le_rfl, le_max_left 0 T⟩
  · exact h k hk 0 ⟨le_rfl, le_max_left 0 T⟩
  · by_cases htT : t ≤ max 0 T
    · exact h k hk t ⟨ht_pos.le, htT⟩
    · push Not at htT
      rw [u.slice_of_gt_top k hk t htT, v.slice_of_gt_top k hk t htT]
      exact h k hk (max 0 T) ⟨le_max_left 0 T, le_rfl⟩

/-- Every slice `t ↦ u.slice k hk t` is continuous on all of `ℝ`. -/
theorem continuous_slice (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) :
    Continuous (u.slice k hk) := by
  have h1 : ContinuousOn (u.slice k hk) (Set.Iic (max 0 T)) := by
    have hunion : Set.Iic (max 0 T) = Set.Iic 0 ∪ Set.Icc 0 (max 0 T) := by
      ext t
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun ht ↦ le_or_gt t 0 |>.imp_right fun hpos ↦ ⟨hpos.le, ht⟩,
        fun h ↦ h.elim (fun ht ↦ ht.trans (le_max_left 0 T)) And.right⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ (u.continuousOn_slice k hk) isClosed_Iic isClosed_Icc
    have hconst : Set.EqOn (u.slice k hk) (fun _ ↦ u.slice k hk 0) (Set.Iic 0) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · exact u.slice_of_lt_zero k hk t hlt
    exact continuousOn_const.congr hconst
  have huniv : (Set.univ : Set ℝ) = Set.Iic (max 0 T) ∪ Set.Ici (max 0 T) :=
    (Set.Iic_union_Ici).symm
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed h1 ?_ isClosed_Iic isClosed_Ici
  have hconst : Set.EqOn (u.slice k hk) (fun _ ↦ u.slice k hk (max 0 T)) (Set.Ici (max 0 T)) := by
    intro t ht
    rcases eq_or_lt_of_le (show max 0 T ≤ t from ht) with heq | hgt
    · rw [heq]
    · exact u.slice_of_gt_top k hk t hgt
  exact continuousOn_const.congr hconst

instance : Zero (SpacetimeSobolev Ω s T) where
  zero :=
    { slice := fun _ _ _ ↦ 0
      continuousOn_slice := fun _ _ ↦ continuousOn_const
      slice_of_lt_zero := fun _ _ _ _ ↦ rfl
      slice_of_gt_top := fun _ _ _ _ ↦ rfl
      hasDerivWithinAt_slice := fun k _ t _ ↦ by
        simpa only [Wkp.lowerOrderIter_zero] using
          hasDerivWithinAt_const t (Set.Icc 0 (max 0 T))
            (0 : Wkp (volume : Measure E3) Ω 2 (s - (k + 1))) }

/-- Zero element slice evaluation. -/
@[simp, grind =]
theorem zero_slice (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (0 : SpacetimeSobolev Ω s T).slice k hk t = 0 := (rfl)

instance : Add (SpacetimeSobolev Ω s T) where
  add u v :=
    { slice := fun k hk t ↦ u.slice k hk t + v.slice k hk t
      continuousOn_slice := fun k hk ↦ (u.continuousOn_slice k hk).add (v.continuousOn_slice k hk)
      slice_of_lt_zero := fun k hk t ht ↦ by
        rw [u.slice_of_lt_zero k hk t ht, v.slice_of_lt_zero k hk t ht]
      slice_of_gt_top := fun k hk t ht ↦ by
        rw [u.slice_of_gt_top k hk t ht, v.slice_of_gt_top k hk t ht]
      hasDerivWithinAt_slice := fun k hk t ht ↦ by
        have hd := (u.hasDerivWithinAt_slice k hk t ht).add (v.hasDerivWithinAt_slice k hk t ht)
        have hfun : ∀ τ : ℝ, Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (u.slice k (Nat.le_of_succ_le hk) τ + v.slice k (Nat.le_of_succ_le hk) τ) =
            Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (u.slice k (Nat.le_of_succ_le hk) τ) +
            Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (v.slice k (Nat.le_of_succ_le hk) τ) :=
          fun _ ↦ by simp only [← Wkp.lowerOrderIterL_apply, map_add]
        exact hd.congr (fun τ _ ↦ hfun τ) (hfun t) }

/-- Pointwise addition of slices. -/
@[simp, grind =]
theorem add_slice (u v : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (u + v).slice k hk t = u.slice k hk t + v.slice k hk t := (rfl)

instance : Neg (SpacetimeSobolev Ω s T) where
  neg u :=
    { slice := fun k hk t ↦ -u.slice k hk t
      continuousOn_slice := fun k hk ↦ (u.continuousOn_slice k hk).neg
      slice_of_lt_zero := fun k hk t ht ↦ by rw [u.slice_of_lt_zero k hk t ht]
      slice_of_gt_top := fun k hk t ht ↦ by rw [u.slice_of_gt_top k hk t ht]
      hasDerivWithinAt_slice := fun k hk t ht ↦ by
        have hd := (u.hasDerivWithinAt_slice k hk t ht).neg
        have hfun : ∀ τ : ℝ, Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (-u.slice k (Nat.le_of_succ_le hk) τ) =
            -Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (u.slice k (Nat.le_of_succ_le hk) τ) :=
          fun _ ↦ by simp only [← Wkp.lowerOrderIterL_apply, map_neg]
        exact hd.congr (fun τ _ ↦ hfun τ) (hfun t) }

/-- Pointwise negation of slices. -/
@[simp, grind =]
theorem neg_slice (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (-u).slice k hk t = -u.slice k hk t := (rfl)

instance : Sub (SpacetimeSobolev Ω s T) where
  sub u v :=
    { slice := fun k hk t ↦ u.slice k hk t - v.slice k hk t
      continuousOn_slice := fun k hk ↦ (u.continuousOn_slice k hk).sub (v.continuousOn_slice k hk)
      slice_of_lt_zero := fun k hk t ht ↦ by
        rw [u.slice_of_lt_zero k hk t ht, v.slice_of_lt_zero k hk t ht]
      slice_of_gt_top := fun k hk t ht ↦ by
        rw [u.slice_of_gt_top k hk t ht, v.slice_of_gt_top k hk t ht]
      hasDerivWithinAt_slice := fun k hk t ht ↦ by
        have hd := (u.hasDerivWithinAt_slice k hk t ht).sub (v.hasDerivWithinAt_slice k hk t ht)
        have hfun : ∀ τ : ℝ, Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (u.slice k (Nat.le_of_succ_le hk) τ - v.slice k (Nat.le_of_succ_le hk) τ) =
            Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (u.slice k (Nat.le_of_succ_le hk) τ) -
            Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (v.slice k (Nat.le_of_succ_le hk) τ) :=
          fun _ ↦ by simp only [← Wkp.lowerOrderIterL_apply, map_sub]
        exact hd.congr (fun τ _ ↦ hfun τ) (hfun t) }

/-- Pointwise subtraction of slices. -/
@[simp, grind =]
theorem sub_slice (u v : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (u - v).slice k hk t = u.slice k hk t - v.slice k hk t := (rfl)

instance : SMul ℝ (SpacetimeSobolev Ω s T) where
  smul c u :=
    { slice := fun k hk t ↦ c • u.slice k hk t
      continuousOn_slice := fun k hk ↦ continuousOn_const.smul (u.continuousOn_slice k hk)
      slice_of_lt_zero := fun k hk t ht ↦ by rw [u.slice_of_lt_zero k hk t ht]
      slice_of_gt_top := fun k hk t ht ↦ by rw [u.slice_of_gt_top k hk t ht]
      hasDerivWithinAt_slice := fun k hk t ht ↦ by
        have hd := (u.hasDerivWithinAt_slice k hk t ht).const_smul c
        have hfun : ∀ τ : ℝ, Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (c • u.slice k (Nat.le_of_succ_le hk) τ) =
            c • Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
              (u.slice k (Nat.le_of_succ_le hk) τ) :=
          fun _ ↦ by simp only [← Wkp.lowerOrderIterL_apply, map_smul]
        exact hd.congr (fun τ _ ↦ hfun τ) (hfun t) }

/-- Scalar multiplication of slices. -/
@[simp, grind =]
theorem smul_slice (c : ℝ) (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (c • u).slice k hk t = c • u.slice k hk t := (rfl)

instance : SMul ℕ (SpacetimeSobolev Ω s T) where
  smul n u := (n : ℝ) • u

private lemma nsmul_slice (n : ℕ) (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (n • u).slice k hk t = n • u.slice k hk t := by
  change ((n : ℝ) • u).slice k hk t = n • u.slice k hk t
  rw [smul_slice, Nat.cast_smul_eq_nsmul]

instance : SMul ℤ (SpacetimeSobolev Ω s T) where
  smul z u := (z : ℝ) • u

private lemma zsmul_slice (z : ℤ) (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (z • u).slice k hk t = z • u.slice k hk t := by
  change ((z : ℝ) • u).slice k hk t = z • u.slice k hk t
  rw [smul_slice, Int.cast_smul_eq_zsmul]

instance : AddCommGroup (SpacetimeSobolev Ω s T) where
  add_assoc a b c := ext fun _ _ _ ↦ by simp only [add_slice, add_assoc]
  zero_add a := ext fun _ _ _ ↦ by simp only [add_slice, zero_slice, zero_add]
  add_zero a := ext fun _ _ _ ↦ by simp only [add_slice, zero_slice, add_zero]
  nsmul n a := n • a
  nsmul_zero a := ext fun _ _ _ ↦ by simp only [nsmul_slice, zero_smul, zero_slice]
  nsmul_succ n a := ext fun _ _ _ ↦ by simp only [nsmul_slice, add_slice, succ_nsmul]
  zsmul z a := z • a
  zsmul_zero' a := ext fun _ _ _ ↦ by simp only [zsmul_slice, zero_smul, zero_slice]
  zsmul_succ' n a := ext fun _ _ _ ↦ by
    simp only [zsmul_slice, add_slice, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_zsmul,
      one_zsmul]
  zsmul_neg' n a := ext fun _ _ _ ↦ by
    simp only [zsmul_slice, neg_slice, Int.negSucc_eq, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one, neg_zsmul]
  neg_add_cancel a := ext fun _ _ _ ↦ by
    simp only [add_slice, neg_slice, zero_slice, neg_add_cancel]
  sub_eq_add_neg a b := ext fun _ _ _ ↦ by
    simp only [sub_slice, add_slice, neg_slice, sub_eq_add_neg]
  add_comm a b := ext fun _ _ _ ↦ by simp only [add_slice, add_comm]

instance : Module ℝ (SpacetimeSobolev Ω s T) where
  one_smul a := ext fun _ _ _ ↦ by simp only [smul_slice, one_smul]
  mul_smul r₁ r₂ a := ext fun _ _ _ ↦ by simp only [smul_slice, mul_smul]
  smul_zero r := ext fun _ _ _ ↦ by simp only [smul_slice, zero_slice, smul_zero]
  smul_add r a b := ext fun _ _ _ ↦ by simp only [smul_slice, add_slice, smul_add]
  add_smul r₁ r₂ a := ext fun _ _ _ ↦ by simp only [smul_slice, add_slice, add_smul]
  zero_smul a := ext fun _ _ _ ↦ by simp only [smul_slice, zero_slice, zero_smul]

/-- Bochner-Sobolev norm `∑_{k = 0}^s sup_{t ∈ [0, max 0 T]} ‖∂_t^k u(t)‖_{H^{s - k}(Ω)}`. -/
instance : Norm (SpacetimeSobolev Ω s T) where
  norm u :=
    ∑ k : Fin (s + 1),
      sSup ((fun t ↦ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T))

/-- Definitional unfolding of the norm on `SpacetimeSobolev Ω s T`. -/
theorem norm_def (u : SpacetimeSobolev Ω s T) :
    ‖u‖ =
      ∑ k : Fin (s + 1),
        sSup ((fun t ↦ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T)) :=
  (rfl)

/-- For `0 ≤ T`, the `SpacetimeSobolev` norm equals
`∑_{k = 0}^s sup_{t ∈ [0, T]} ‖∂_t^k u(t)‖_{H^{s - k}(Ω)}`. -/
theorem norm_eq_sum_Icc (hT : 0 ≤ T) (u : SpacetimeSobolev Ω s T) :
    ‖u‖ =
      ∑ k : Fin (s + 1),
        sSup ((fun t ↦ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 T) := by
  rw [norm_def, max_eq_right hT]

private lemma sliceNormSet_nonempty (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) :
    ((fun t ↦ ‖u.slice k hk t‖) '' Set.Icc 0 (max 0 T)).Nonempty :=
  ⟨‖u.slice k hk 0‖, 0, ⟨le_rfl, le_max_left 0 T⟩, rfl⟩

private lemma sliceNormSet_bddAbove (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) :
    BddAbove ((fun t ↦ ‖u.slice k hk t‖) '' Set.Icc 0 (max 0 T)) :=
  (isCompact_Icc.image_of_continuousOn (u.continuousOn_slice k hk).norm).bddAbove

private lemma le_sSup_sliceNorm (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖u.slice k hk t‖ ≤ sSup ((fun τ ↦ ‖u.slice k hk τ‖) '' Set.Icc 0 (max 0 T)) :=
  le_csSup (sliceNormSet_bddAbove u k hk) ⟨t, ht, rfl⟩

private lemma sSup_sliceNorm_nonneg (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) :
    0 ≤ sSup ((fun τ ↦ ‖u.slice k hk τ‖) '' Set.Icc 0 (max 0 T)) :=
  (norm_nonneg (u.slice k hk 0)).trans
    (le_sSup_sliceNorm u k hk ⟨le_rfl, le_max_left 0 T⟩)

/-- `NormedSpace.Core` witness for `SpacetimeSobolev Ω s T`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (SpacetimeSobolev Ω s T) where
  norm_nonneg u := by
    rw [norm_def]
    exact Finset.sum_nonneg fun k _ ↦ sSup_sliceNorm_nonneg u k (Nat.lt_succ_iff.mp k.isLt)
  norm_smul c u := by
    rw [norm_def, norm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have himg : ((fun t ↦ ‖(c • u).slice k (Nat.lt_succ_iff.mp k.isLt) t‖) ''
        Set.Icc 0 (max 0 T)) =
        ‖c‖ • ((fun t ↦ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T)) := by
      ext y
      simp [Set.mem_smul_set, norm_smul]
    rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c)]
    rfl
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine csSup_le ⟨‖(u + v).slice k (Nat.lt_succ_iff.mp k.isLt) 0‖, 0,
      ⟨le_rfl, le_max_left 0 T⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    calc
      ‖(u + v).slice k (Nat.lt_succ_iff.mp k.isLt) t‖
        ≤ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) t‖ +
            ‖v.slice k (Nat.lt_succ_iff.mp k.isLt) t‖ := by
          rw [add_slice]
          exact norm_add_le _ _
      _ ≤ sSup ((fun τ ↦ ‖u.slice k (Nat.lt_succ_iff.mp k.isLt) τ‖) '' Set.Icc 0 (max 0 T)) +
            sSup ((fun τ ↦ ‖v.slice k (Nat.lt_succ_iff.mp k.isLt) τ‖) '' Set.Icc 0 (max 0 T)) :=
        add_le_add (le_sSup_sliceNorm u k (Nat.lt_succ_iff.mp k.isLt) ht)
          (le_sSup_sliceNorm v k (Nat.lt_succ_iff.mp k.isLt) ht)
  norm_eq_zero_iff u := by
    constructor
    · intro h0
      rw [norm_def] at h0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun (k : Fin (s + 1)) _ ↦
        sSup_sliceNorm_nonneg u k.val (Nat.lt_succ_iff.mp k.isLt)).mp h0
      refine ext_on_timeDom fun k hk t ht ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      have hfin : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (s + 1)) ∈ Finset.univ := Finset.mem_univ _
      exact (le_sSup_sliceNorm u k hk ht).trans_eq (hall ⟨k, Nat.lt_succ_of_le hk⟩ hfin)
    · rintro rfl
      rw [norm_def]
      refine Finset.sum_eq_zero fun (k : Fin (s + 1)) _ ↦
        le_antisymm ?_ (sSup_sliceNorm_nonneg 0 k.val (Nat.lt_succ_iff.mp k.isLt))
      refine csSup_le ⟨‖(0 : SpacetimeSobolev Ω s T).slice k.val (Nat.lt_succ_iff.mp k.isLt) 0‖, 0,
        ⟨le_rfl, le_max_left 0 T⟩, rfl⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      simp

instance : NormedAddCommGroup (SpacetimeSobolev Ω s T) :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance : NormedSpace ℝ (SpacetimeSobolev Ω s T) where
  norm_smul_le c u := (normedSpaceCore.norm_smul c u).le

/-- Uniform bound `‖u.slice k hk t‖ ≤ ‖u‖` for every `k ≤ s` and every `t : ℝ`. -/
theorem norm_slice_le (u : SpacetimeSobolev Ω s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    ‖u.slice k hk t‖ ≤ ‖u‖ := by
  have hmem_le : ∀ τ ∈ Set.Icc (0 : ℝ) (max 0 T), ‖u.slice k hk τ‖ ≤ ‖u‖ := by
    intro τ hτ
    rw [norm_def]
    let idx : Fin (s + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin (s + 1) ↦
        sSup ((fun t ↦ ‖u.slice j.val (Nat.lt_succ_iff.mp j.isLt) t‖) '' Set.Icc 0 (max 0 T)))
      (fun (j : Fin (s + 1)) _ ↦ sSup_sliceNorm_nonneg u j.val (Nat.lt_succ_iff.mp j.isLt))
      (Finset.mem_univ idx)
    exact (le_sSup_sliceNorm u k hk hτ).trans hsingle
  rcases lt_trichotomy t 0 with ht0 | rfl | ht_pos
  · rw [u.slice_of_lt_zero k hk t ht0]
    exact hmem_le 0 ⟨le_rfl, le_max_left 0 T⟩
  · exact hmem_le 0 ⟨le_rfl, le_max_left 0 T⟩
  · by_cases htT : t ≤ max 0 T
    · exact hmem_le t ⟨ht_pos.le, htT⟩
    · push Not at htT
      rw [u.slice_of_gt_top k hk t htT]
      exact hmem_le (max 0 T) ⟨le_max_left 0 T, le_rfl⟩

/-- Time-slice evaluation `u(t) ∈ H^s(Ω)` (`k = 0`). -/
def evalTime (u : SpacetimeSobolev Ω s T) (t : ℝ) : Wkp (volume : Measure E3) Ω 2 s :=
  u.slice 0 (Nat.zero_le s) t

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.evalTime`. -/
theorem evalTime_def (u : SpacetimeSobolev Ω s T) (t : ℝ) :
    u.evalTime t = u.slice 0 (Nat.zero_le s) t := (rfl)

/-- `evalTime` on the zero element. -/
@[simp, grind =]
theorem zero_evalTime (t : ℝ) : (0 : SpacetimeSobolev Ω s T).evalTime t = 0 := by
  rw [evalTime_def, zero_slice]

/-- `evalTime` commutes with addition. -/
@[simp, grind =]
theorem add_evalTime (u v : SpacetimeSobolev Ω s T) (t : ℝ) :
    (u + v).evalTime t = u.evalTime t + v.evalTime t := by simp only [evalTime_def, add_slice]

/-- `evalTime` commutes with negation. -/
@[simp, grind =]
theorem neg_evalTime (u : SpacetimeSobolev Ω s T) (t : ℝ) :
    (-u).evalTime t = -u.evalTime t := by simp only [evalTime_def, neg_slice]

/-- `evalTime` commutes with subtraction. -/
@[simp, grind =]
theorem sub_evalTime (u v : SpacetimeSobolev Ω s T) (t : ℝ) :
    (u - v).evalTime t = u.evalTime t - v.evalTime t := by simp only [evalTime_def, sub_slice]

/-- `evalTime` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_evalTime (c : ℝ) (u : SpacetimeSobolev Ω s T) (t : ℝ) :
    (c • u).evalTime t = c • u.evalTime t := by simp only [evalTime_def, smul_slice]

/-- Norm bound `‖u.evalTime t‖ ≤ ‖u‖` for every `t : ℝ`. -/
theorem norm_evalTime_le (u : SpacetimeSobolev Ω s T) (t : ℝ) : ‖u.evalTime t‖ ≤ ‖u‖ :=
  u.norm_slice_le 0 (Nat.zero_le s) t

/-- First time-derivative slice `∂_t u(t) ∈ H^{s - 1}(Ω)` when `1 ≤ s`. -/
def dt1 (u : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) :
    Wkp (volume : Measure E3) Ω 2 (s - 1) := u.slice 1 hs t

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.dt1`. -/
theorem dt1_def (u : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) :
    u.dt1 hs t = u.slice 1 hs t := (rfl)

/-- `dt1` on the zero element. -/
@[simp, grind =]
theorem zero_dt1 (hs : 1 ≤ s) (t : ℝ) : (0 : SpacetimeSobolev Ω s T).dt1 hs t = 0 := by
  rw [dt1_def, zero_slice]

/-- `dt1` commutes with addition. -/
@[simp, grind =]
theorem add_dt1 (u v : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) :
    (u + v).dt1 hs t = u.dt1 hs t + v.dt1 hs t := by simp only [dt1_def, add_slice]

/-- `dt1` commutes with subtraction. -/
@[simp, grind =]
theorem sub_dt1 (u v : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) :
    (u - v).dt1 hs t = u.dt1 hs t - v.dt1 hs t := by simp only [dt1_def, sub_slice]

/-- `dt1` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_dt1 (c : ℝ) (u : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) :
    (c • u).dt1 hs t = c • u.dt1 hs t := by simp only [dt1_def, smul_slice]

/-- Norm bound `‖u.dt1 hs t‖ ≤ ‖u‖` for every `t : ℝ`. -/
theorem norm_dt1_le (u : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) (t : ℝ) : ‖u.dt1 hs t‖ ≤ ‖u‖ :=
  u.norm_slice_le 1 hs t

/-- Second time-derivative slice `∂_t^2 u(t) ∈ H^{s - 2}(Ω)` when `2 ≤ s`. -/
def dt2 (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    Wkp (volume : Measure E3) Ω 2 (s - 2) := u.slice 2 hs t

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.dt2`. -/
theorem dt2_def (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    u.dt2 hs t = u.slice 2 hs t := (rfl)

/-- `dt2` on the zero element. -/
@[simp, grind =]
theorem zero_dt2 (hs : 2 ≤ s) (t : ℝ) : (0 : SpacetimeSobolev Ω s T).dt2 hs t = 0 := by
  rw [dt2_def, zero_slice]

/-- `dt2` commutes with addition. -/
@[simp, grind =]
theorem add_dt2 (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u + v).dt2 hs t = u.dt2 hs t + v.dt2 hs t := by simp only [dt2_def, add_slice]

/-- `dt2` commutes with subtraction. -/
@[simp, grind =]
theorem sub_dt2 (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u - v).dt2 hs t = u.dt2 hs t - v.dt2 hs t := by simp only [dt2_def, sub_slice]

/-- `dt2` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_dt2 (c : ℝ) (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (c • u).dt2 hs t = c • u.dt2 hs t := by simp only [dt2_def, smul_slice]

/-- Norm bound `‖u.dt2 hs t‖ ≤ ‖u‖` for every `t : ℝ`. -/
theorem norm_dt2_le (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) : ‖u.dt2 hs t‖ ≤ ‖u‖ :=
  u.norm_slice_le 2 hs t

/-- At any interior time `t ∈ (0, T)`, `u.dt1 hs t` is the genuine Fréchet time derivative of
`τ ↦ Wkp.lowerOrderIter _ (u.evalTime τ)`. -/
theorem hasDerivAt_evalTime_of_mem_Ioo (u : SpacetimeSobolev Ω s T) (hs : 1 ≤ s) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le s 1) (u.evalTime τ)) (u.dt1 hs t) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hmax : max 0 T = T := max_eq_right hT.le
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
  have hnhds : Set.Icc (0 : ℝ) (max 0 T) ∈ 𝓝 t := by
    rw [hmax]
    exact Icc_mem_nhds ht.1 ht.2
  exact (u.hasDerivWithinAt_slice 0 hs t ht_mem).hasDerivAt hnhds

/-- At any interior time `t ∈ (0, T)`, `u.dt2 hs t` is the genuine Fréchet time derivative of
`τ ↦ Wkp.lowerOrderIter _ (u.dt1 _ τ)`. -/
theorem hasDerivAt_dt1_of_mem_Ioo (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 1) s)
        (u.dt1 (Nat.le_of_succ_le hs) τ))
      (u.dt2 hs t) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hmax : max 0 T = T := max_eq_right hT.le
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
  have hnhds : Set.Icc (0 : ℝ) (max 0 T) ∈ 𝓝 t := by
    rw [hmax]
    exact Icc_mem_nhds ht.1 ht.2
  exact (u.hasDerivWithinAt_slice 1 hs t ht_mem).hasDerivAt hnhds

/-- **Uniqueness of time-derivative slices**: when `0 < T`, two elements of
`SpacetimeSobolev Ω s T` are equal if and only if their order-zero time evaluations agree on
`[0, T]`. -/
theorem ext_evalTime (hT : 0 < T) {u v : SpacetimeSobolev Ω s T}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, u.evalTime t = v.evalTime t) : u = v := by
  have hmax : max 0 T = T := max_eq_right hT.le
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (max 0 T)) := by
    rw [hmax]
    exact uniqueDiffOn_Icc hT
  refine ext_on_timeDom fun k hk ↦ ?_
  induction k with
  | zero =>
    intro t ht
    rw [hmax] at ht
    exact h t ht
  | succ k ih =>
    intro t ht
    have hk0 : k ≤ s := Nat.le_of_succ_le hk
    have heq_on : Set.EqOn
        (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s) (v.slice k hk0 τ))
        (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s) (u.slice k hk0 τ))
        (Set.Icc 0 (max 0 T)) := by
      intro τ hτ
      dsimp only
      rw [ih hk0 τ hτ]
    have hdu := (u.hasDerivWithinAt_slice k hk t ht).congr heq_on (heq_on ht)
    exact (hdu.derivWithin (huniq t ht)).symm.trans
      ((v.hasDerivWithinAt_slice k hk t ht).derivWithin (huniq t ht))

/-- Time-independent embedding `H^s(Ω) → SpacetimeSobolev Ω s T` sending `w` to the constant wave
`t ↦ w` with vanishing positive-order time derivatives. -/
def const (w : Wkp (volume : Measure E3) Ω 2 s) : SpacetimeSobolev Ω s T where
  slice | 0, _, _ => w | _ + 1, _, _ => 0
  continuousOn_slice | 0, _ => continuousOn_const | _ + 1, _ => continuousOn_const
  slice_of_lt_zero | 0, _, _, _ => rfl | _ + 1, _, _, _ => rfl
  slice_of_gt_top | 0, _, _, _ => rfl | _ + 1, _, _, _ => rfl
  hasDerivWithinAt_slice
    | 0, _, t, _ =>
      hasDerivWithinAt_const t (Set.Icc 0 (max 0 T)) (Wkp.lowerOrderIter (Nat.sub_le s 1) w)
    | k + 1, _, t, _ => by
      simpa only [Wkp.lowerOrderIter_zero] using
        hasDerivWithinAt_const t (Set.Icc 0 (max 0 T))
          (0 : Wkp (volume : Measure E3) Ω 2 (s - (k + 2)))

private lemma const_slice_zero (w : Wkp (volume : Measure E3) Ω 2 s) (hk : 0 ≤ s) (t : ℝ) :
    (const (T := T) w).slice 0 hk t = w := (rfl)

private lemma const_slice_succ (w : Wkp (volume : Measure E3) Ω 2 s) (k : ℕ) (hk : k + 1 ≤ s)
    (t : ℝ) :
    (const (T := T) w).slice (k + 1) hk t = 0 := (rfl)

/-- `const w` evaluates to `w` at every time `t`. -/
@[simp, grind =]
theorem const_evalTime (w : Wkp (volume : Measure E3) Ω 2 s) (t : ℝ) :
    (const (T := T) w).evalTime t = w := by
  rw [evalTime_def, const_slice_zero]

/-- First time derivative of `const w` vanishes. -/
@[simp, grind =]
theorem const_dt1 (w : Wkp (volume : Measure E3) Ω 2 s) (hs : 1 ≤ s) (t : ℝ) :
    (const (T := T) w).dt1 hs t = 0 := by
  rw [dt1_def, const_slice_succ w 0]

/-- Second time derivative of `const w` vanishes. -/
@[simp, grind =]
theorem const_dt2 (w : Wkp (volume : Measure E3) Ω 2 s) (hs : 2 ≤ s) (t : ℝ) :
    (const (T := T) w).dt2 hs t = 0 := by
  rw [dt2_def, const_slice_succ w 1]

/-- The `SpacetimeSobolev` norm of a time-independent element `const w` equals `‖w‖`. -/
@[simp]
theorem norm_const (w : Wkp (volume : Measure E3) Ω 2 s) :
    ‖const (T := T) w‖ = ‖w‖ := by
  have hnonempty : (Set.Icc (0 : ℝ) (max 0 T)).Nonempty := ⟨0, le_rfl, le_max_left 0 T⟩
  rw [norm_def, Fin.sum_univ_succ]
  have h0 :
      sSup ((fun t ↦ ‖(const (T := T) w).slice (0 : Fin (s + 1)).val
        (Nat.lt_succ_iff.mp (0 : Fin (s + 1)).isLt) t‖) '' Set.Icc 0 (max 0 T)) = ‖w‖ := by
    have hfun : (fun t : ℝ ↦ ‖(const (T := T) w).slice (0 : Fin (s + 1)).val
        (Nat.lt_succ_iff.mp (0 : Fin (s + 1)).isLt) t‖) = fun _ ↦ ‖w‖ := by
      ext t
      exact congrArg norm (const_slice_zero w (Nat.zero_le s) t)
    rw [hfun, hnonempty.image_const, csSup_singleton]
  have htail : ∑ i : Fin s,
      sSup ((fun t ↦ ‖(const (T := T) w).slice i.succ (Nat.lt_succ_iff.mp i.succ.isLt) t‖) ''
        Set.Icc 0 (max 0 T)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfun : (fun t : ℝ ↦
        ‖(const (T := T) w).slice i.succ (Nat.lt_succ_iff.mp i.succ.isLt) t‖) = fun _ ↦ 0 := by
      ext t
      exact (congrArg norm
        (const_slice_succ w i.val (Nat.lt_succ_iff.mp i.succ.isLt) t)).trans norm_zero
    rw [hfun, hnonempty.image_const, csSup_singleton]
  rw [h0, htail, add_zero]

/-! ### 4. Restriction, compact-support zero extension, and whole-space `C⁰` representative -/

/-- Underlying spatial-restriction function on `SpacetimeSobolev`. -/
def restrictSpatialFun (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T) : SpacetimeSobolev U s T where
  slice k hk t := Wkp.restrictL hU (s - k) (u.slice k hk t)
  continuousOn_slice k hk :=
    (Wkp.restrictL hU (s - k)).continuous.comp_continuousOn (u.continuousOn_slice k hk)
  slice_of_lt_zero k hk t ht := by rw [u.slice_of_lt_zero k hk t ht]
  slice_of_gt_top k hk t ht := by rw [u.slice_of_gt_top k hk t ht]
  hasDerivWithinAt_slice k hk t ht := by
    have hd :=
      (Wkp.restrictL (mu := volume) (p := 2) hU
        (s - (k + 1))).hasFDerivAt.comp_hasDerivWithinAt
        t (u.hasDerivWithinAt_slice k hk t ht)
    have hfun : ∀ τ : ℝ,
        ((Wkp.restrictL (mu := volume) (p := 2) hU (s - (k + 1))) ∘ fun τ ↦
          Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (u.slice k (Nat.le_of_succ_le hk) τ)) τ =
        Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (Wkp.restrictL hU (s - k) (u.slice k (Nat.le_of_succ_le hk) τ)) :=
      fun τ ↦ Wkp.restrictL_lowerOrderIter hU _ _
    exact hd.congr (fun τ _ ↦ (hfun τ).symm) (hfun t).symm

private lemma restrictSpatialFun_slice (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T)
    (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (restrictSpatialFun hU u).slice k hk t = Wkp.restrictL hU (s - k) (u.slice k hk t) := (rfl)

private lemma norm_restrictSpatialFun_le (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T) :
    ‖restrictSpatialFun hU u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul, norm_def, norm_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine csSup_le ⟨‖(restrictSpatialFun hU u).slice k (Nat.lt_succ_iff.mp k.isLt) 0‖, 0,
    ⟨le_rfl, le_max_left 0 T⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [restrictSpatialFun_slice]
  exact (Wkp.norm_restrictL_le hU (s - k) (u.slice k (Nat.lt_succ_iff.mp k.isLt) t)).trans
    (le_sSup_sliceNorm u k (Nat.lt_succ_iff.mp k.isLt) ht)

/-- Continuous linear spatial restriction `SpacetimeSobolev Ω s T →L[ℝ] SpacetimeSobolev U s T`
for any open spatial subdomain `U ≤ Ω`. -/
def restrictSpatial (hU : U ≤ Ω) :
    SpacetimeSobolev Ω s T →L[ℝ] SpacetimeSobolev U s T :=
  LinearMap.mkContinuous
    { toFun := restrictSpatialFun hU
      map_add' := fun u v ↦ ext fun _ _ _ ↦ by
        simp only [restrictSpatialFun_slice, add_slice, map_add]
      map_smul' := fun c u ↦ ext fun _ _ _ ↦ by
        simp only [restrictSpatialFun_slice, smul_slice, map_smul]; rfl }
    1 (norm_restrictSpatialFun_le hU)

/-- Slice action of `restrictSpatial`. -/
@[simp, grind =]
theorem restrictSpatial_slice (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T)
    (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (restrictSpatial hU u).slice k hk t = Wkp.restrictL hU (s - k) (u.slice k hk t) := (rfl)

/-- Order-zero time evaluation of `restrictSpatial`. -/
@[simp, grind =]
theorem restrictSpatial_evalTime (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T) (t : ℝ) :
    (restrictSpatial hU u).evalTime t = Wkp.restrictL hU s (u.evalTime t) := by
  rw [evalTime_def, evalTime_def, restrictSpatial_slice]; simp

/-- Spatial restriction does not increase the `SpacetimeSobolev` norm. -/
theorem norm_restrictSpatial_le (hU : U ≤ Ω) (u : SpacetimeSobolev Ω s T) :
    ‖restrictSpatial hU u‖ ≤ ‖u‖ := by
  rw [norm_def, norm_def]
  refine Finset.sum_le_sum fun k _ ↦
    csSup_le ⟨‖(restrictSpatial hU u).slice k (Nat.lt_succ_iff.mp k.isLt) 0‖, 0,
      ⟨le_rfl, le_max_left 0 T⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [restrictSpatial_slice]
  exact (Wkp.norm_restrictL_le hU (s - k) (u.slice k (Nat.lt_succ_iff.mp k.isLt) t)).trans
    (le_sSup_sliceNorm u k (Nat.lt_succ_iff.mp k.isLt) ht)

private lemma slice_mem_ker_extCompl_of_evalTime (hT : 0 < T) {K : Set E3} (hK : IsCompact K)
    (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    ∀ (k : ℕ) (hk : k ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      f.slice k hk t ∈
        LinearMap.ker
          (Wkp.restrictL (mu := volume) (p := 2)
            (extComplOpens_le U hK.isClosed) (s - k)).toLinearMap := by
  have hmax : max 0 T = T := max_eq_right hT.le
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (max 0 T)) := by
    rw [hmax]
    exact uniqueDiffOn_Icc hT
  intro k
  induction k with
  | zero =>
    intro hk t ht
    rw [hmax] at ht
    simpa only [Nat.sub_zero, evalTime_def] using
      (mem_ker_restrictL_extComplOpens_iff hK.isClosed s (f.evalTime t)).mpr (hsupp t ht)
  | succ k ih =>
    intro hk t ht
    have hk0 : k ≤ s := Nat.le_of_succ_le hk
    let R := Wkp.restrictL (mu := volume) (p := 2)
      (extComplOpens_le U hK.isClosed) (s - (k + 1))
    have hd1 : HasDerivWithinAt
        (fun τ ↦ R (Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (f.slice k hk0 τ)))
        (R (f.slice (k + 1) hk t)) (Set.Icc 0 (max 0 T)) t :=
      R.hasFDerivAt.comp_hasDerivWithinAt t (f.hasDerivWithinAt_slice k hk t ht)
    have hzero_on : Set.EqOn
        (fun τ ↦ R (Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (f.slice k hk0 τ)))
        (fun _ ↦ (0 : Wkp (volume : Measure E3) (extComplOpens U hK.isClosed) 2 (s - (k + 1))))
        (Set.Icc 0 (max 0 T)) := by
      intro τ hτ
      exact lowerOrderIter_mem_ker_extCompl hK.isClosed _ (ih hk0 τ hτ)
    have hd0 : HasDerivWithinAt
        (fun τ ↦ R (Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (f.slice k hk0 τ)))
        0 (Set.Icc 0 (max 0 T)) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 (max 0 T))
        (0 : Wkp (volume : Measure E3) (extComplOpens U hK.isClosed) 2 (s - (k + 1)))).congr
        hzero_on (hzero_on ht)
    exact (hd1.derivWithin (huniq t ht)).symm.trans (hd0.derivWithin (huniq t ht))

/-- Every slice of `f` vanishes outside `K` when its order-zero slice vanishes outside `K` on
`[0, T]`. -/
theorem slice_mem_ker_extCompl_all (hT : 0 < T) {K : Set E3} (hK : IsCompact K)
    (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0)
    (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    f.slice k hk t ∈
      LinearMap.ker
        (Wkp.restrictL (mu := volume) (p := 2)
          (extComplOpens_le U hK.isClosed) (s - k)).toLinearMap := by
  have hmem := slice_mem_ker_extCompl_of_evalTime hT hK f hsupp k hk
  rcases lt_trichotomy t 0 with ht0 | rfl | ht_pos
  · rw [f.slice_of_lt_zero k hk t ht0]
    exact hmem 0 ⟨le_rfl, le_max_left 0 T⟩
  · exact hmem 0 ⟨le_rfl, le_max_left 0 T⟩
  · by_cases htT : t ≤ max 0 T
    · exact hmem t ⟨ht_pos.le, htT⟩
    · push Not at htT
      rw [f.slice_of_gt_top k hk t htT]
      exact hmem (max 0 T) ⟨le_max_left 0 T, le_rfl⟩

/-- **Isometric spatial extension by zero** `SpacetimeSobolev U s T → SpacetimeSobolev Ω s T` for
fields whose time slices on `[0, T]` vanish `volume`-almost everywhere outside a compact subset
`K ⊆ U` (`U ≤ Ω`). -/
def extendByZeroSpatial (hT : 0 < T) (hU : U ≤ Ω) {K : Set E3} (hK : IsCompact K)
    (hK_sub : K ⊆ U) (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    SpacetimeSobolev Ω s T where
  slice k hk t :=
    wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - k)
      ⟨f.slice k hk t, slice_mem_ker_extCompl_all hT hK f hsupp k hk t⟩
  continuousOn_slice k hk := by
    let E_li := wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - k)
    have hsub_cont : ContinuousOn
        (fun t : ℝ ↦ (⟨f.slice k hk t,
          slice_mem_ker_extCompl_all hT hK f hsupp k hk t⟩ : LinearMap.ker _))
        (Set.Icc 0 (max 0 T)) :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (f.continuousOn_slice k hk)
    exact E_li.continuous.comp_continuousOn hsub_cont
  slice_of_lt_zero k hk t ht := by
    congr 1
    exact Subtype.ext (f.slice_of_lt_zero k hk t ht)
  slice_of_gt_top k hk t ht := by
    congr 1
    exact Subtype.ext (f.slice_of_gt_top k hk t ht)
  hasDerivWithinAt_slice k hk t ht := by
    let hk0 := Nat.le_of_succ_le hk
    let E_next :=
      wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - (k + 1))
    have hker_curve : ∀ τ : ℝ,
        Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s) (f.slice k hk0 τ) ∈
          LinearMap.ker
            (Wkp.restrictL (mu := volume) (p := 2)
              (extComplOpens_le U hK.isClosed) (s - (k + 1))).toLinearMap :=
      fun τ ↦ lowerOrderIter_mem_ker_extCompl hK.isClosed _
        (slice_mem_ker_extCompl_all hT hK f hsupp k hk0 τ)
    let gSub : ℝ → LinearMap.ker
        (Wkp.restrictL (mu := volume) (p := 2)
          (extComplOpens_le U hK.isClosed) (s - (k + 1))).toLinearMap :=
      fun τ ↦ ⟨Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s) (f.slice k hk0 τ),
        hker_curve τ⟩
    let dSub : LinearMap.ker
        (Wkp.restrictL (mu := volume) (p := 2)
          (extComplOpens_le U hK.isClosed) (s - (k + 1))).toLinearMap :=
      ⟨f.slice (k + 1) hk t, slice_mem_ker_extCompl_all hT hK f hsupp (k + 1) hk t⟩
    have hd_sub : HasDerivWithinAt gSub dSub (Set.Icc 0 (max 0 T)) t := by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      exact (Asymptotics.isLittleO_iff.mp
        (hasDerivWithinAt_iff_isLittleO.mp (f.hasDerivWithinAt_slice k hk t ht)) hc)
    have hd_ext := E_next.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd_sub
    have hfun : ∀ τ : ℝ,
        Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - k)
            ⟨f.slice k hk0 τ, slice_mem_ker_extCompl_all hT hK f hsupp k hk0 τ⟩) =
          (E_next.toContinuousLinearMap ∘ gSub) τ := by
      intro τ
      simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, E_next, gSub]
      exact lowerOrderIter_wkpExtendByZeroKerₗᵢ hU hK.isClosed hK_sub
        (Nat.sub_le_sub_left (Nat.le_succ k) s)
        ⟨f.slice k hk0 τ, slice_mem_ker_extCompl_all hT hK f hsupp k hk0 τ⟩
    exact hd_ext.congr (fun τ _ ↦ hfun τ) (hfun t)

/-- Slice action of `extendByZeroSpatial`. -/
theorem extendByZeroSpatial_slice (hT : 0 < T) (hU : U ≤ Ω) {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ U) (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0)
    (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (f.extendByZeroSpatial hT hU hK hK_sub hsupp).slice k hk t =
      wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - k)
        ⟨f.slice k hk t, slice_mem_ker_extCompl_all hT hK f hsupp k hk t⟩ := (rfl)

/-- Restricting `extendByZeroSpatial` back to `U` recovers the original field `f`. -/
@[simp]
theorem restrictSpatial_extendByZeroSpatial (hT : 0 < T) (hU : U ≤ Ω) {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ U) (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    restrictSpatial hU (f.extendByZeroSpatial hT hU hK hK_sub hsupp) = f := by
  refine ext fun k hk t ↦ ?_
  rw [restrictSpatial_slice, extendByZeroSpatial_slice]
  exact restrictL_wkpExtendByZeroKerₗᵢ_dom hU hK.isClosed hK_sub (s - k) _

/-- At every `t ∈ ℝ`, the `L²` value of `(f.extendByZeroSpatial ...).evalTime t` equals
`extendByZeroLpₗᵢ` of `Wkp.value s (f.evalTime t)`. -/
theorem value_evalTime_extendByZeroSpatial (hT : 0 < T) (hU : U ≤ Ω) {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ U) (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0)
    (t : ℝ) :
    Wkp.value s ((f.extendByZeroSpatial hT hU hK hK_sub hsupp).evalTime t) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
        (Wkp.value s (f.evalTime t)) := by
  rw [evalTime_def, extendByZeroSpatial_slice]
  simpa only [Nat.sub_zero, evalTime_def] using
    value_wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub s
      ⟨f.slice 0 (Nat.zero_le s) t, slice_mem_ker_extCompl_all hT hK f hsupp 0 (Nat.zero_le s) t⟩

/-- `extendByZeroSpatial` is an exact norm isometry:
`‖f.extendByZeroSpatial hT hU hK hK_sub hsupp‖ = ‖f‖`. -/
@[simp]
theorem norm_extendByZeroSpatial (hT : 0 < T) (hU : U ≤ Ω) {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ U) (f : SpacetimeSobolev U s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (U : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    ‖f.extendByZeroSpatial hT hU hK hK_sub hsupp‖ = ‖f‖ := by
  rw [norm_def, norm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [extendByZeroSpatial_slice]
  have hiso := (wkpExtendByZeroKerₗᵢ (mu := volume) (p := 2) hU hK.isClosed hK_sub (s - k)).norm_map
    ⟨f.slice k (Nat.lt_succ_iff.mp k.isLt) t,
      slice_mem_ker_extCompl_all hT hK f hsupp k (Nat.lt_succ_iff.mp k.isLt) t⟩
  rw [hiso]; rfl

/-- Dimension witness `finrank ℝ (ℝ³) = 3 < 2 * 2` for Morrey's `H²(ℝ³) ↪ C₀(ℝ³)` embedding. -/
theorem finrank_E3_lt_four : Module.finrank ℝ E3 < 2 * 2 := by simp

/-- The canonical jointly continuous spacetime representative on `Spacetime3` of a whole-space
field `u : SpacetimeSobolev ⊤ s T` for `2 ≤ s`, obtained via Morrey's whole-space Sobolev
embedding `TauCeti.Wkp.toZeroAtInfty` ($2 \cdot 2 > \dim \mathbb{R}^3 = 3$). -/
def continuousRep (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) (z : Spacetime3) : ℝ :=
  Wkp.toZeroAtInfty (E := E3) (k := 2) finrank_E3_lt_four
    (Wkp.lowerOrderIter hs (u.evalTime z.snd)) z.fst

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.continuousRep`. -/
theorem continuousRep_def (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) (z : Spacetime3) :
    u.continuousRep hs z =
      Wkp.toZeroAtInfty (E := E3) (k := 2) finrank_E3_lt_four
        (Wkp.lowerOrderIter hs (u.evalTime z.snd)) z.fst := (rfl)

/-- Joint spacetime continuity of `u.continuousRep hs` on `Spacetime3`. -/
theorem continuous_continuousRep (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) :
    Continuous (u.continuousRep hs) := by
  let L : Wkp (volume : Measure E3) ⊤ 2 s →L[ℝ] ZeroAtInftyContinuousMap E3 ℝ :=
    (Wkp.toZeroAtInfty (E := E3) (k := 2) finrank_E3_lt_four).comp (Wkp.lowerOrderIterL 2 hs)
  have hmap : Continuous (fun z : Spacetime3 ↦
      ZeroAtInftyContinuousMap.toBCF (L (u.evalTime z.snd))) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
      (L.continuous.comp ((u.continuous_slice 0 (Nat.zero_le s)).comp
        (WithLp.sndL 2 ℝ E3 ℝ).continuous))
  exact continuous_eval.comp (hmap.prodMk (WithLp.fstL 2 ℝ E3 ℝ).continuous)

/-- `continuousRep` of the zero element is zero. -/
@[simp, grind =]
theorem zero_continuousRep (hs : 2 ≤ s) :
    (0 : SpacetimeSobolev ⊤ s T).continuousRep hs = 0 := by ext z; simp [continuousRep]

/-- `continuousRep` commutes with addition. -/
@[simp, grind =]
theorem add_continuousRep (u v : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) :
    (u + v).continuousRep hs = u.continuousRep hs + v.continuousRep hs := by
  ext z; simp [continuousRep, ← Wkp.lowerOrderIterL_apply]

/-- `continuousRep` commutes with subtraction. -/
@[simp, grind =]
theorem sub_continuousRep (u v : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) :
    (u - v).continuousRep hs = u.continuousRep hs - v.continuousRep hs := by
  ext z; simp [continuousRep, ← Wkp.lowerOrderIterL_apply]

/-- `continuousRep` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_continuousRep (c : ℝ) (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) :
    (c • u).continuousRep hs = c • u.continuousRep hs := by
  ext z; simp [continuousRep, ← Wkp.lowerOrderIterL_apply]

/-- Uniform pointwise supremum bound
`|u.continuousRep hs z| ≤ ‖Wkp.toZeroAtInfty _‖ * ‖u‖` across all `z : Spacetime3`. -/
theorem abs_continuousRep_le (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) (z : Spacetime3) :
    |u.continuousRep hs z| ≤
      ‖Wkp.toZeroAtInfty (E := E3) (k := 2) finrank_E3_lt_four‖ * ‖u‖ := by
  let emb := Wkp.toZeroAtInfty (E := E3) (k := 2) finrank_E3_lt_four
  let w2 := Wkp.lowerOrderIter hs (u.evalTime z.snd)
  have h1 : |u.continuousRep hs z| ≤ ‖emb w2‖ := by
    rw [continuousRep_def, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (emb w2).toBCF z.fst
  have h2 : ‖emb w2‖ ≤ ‖emb‖ * ‖w2‖ := emb.le_opNorm w2
  have h3 : ‖w2‖ ≤ ‖u‖ := (Wkp.norm_lowerOrderIter_le hs _).trans (u.norm_evalTime_le z.snd)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg emb)))

/-- At every time `t : ℝ`, the `L²(ℝ³)` slice `Wkp.value s (u.evalTime t)` agrees `volume`-almost
everywhere with `x ↦ u.continuousRep hs (mkSpacetime t x)`. -/
theorem evalTime_ae_eq_continuousRep (u : SpacetimeSobolev ⊤ s T) (hs : 2 ≤ s) (t : ℝ) :
    (Wkp.value s (u.evalTime t) : E3 → ℝ) =ᵐ[volume]
      fun x ↦ u.continuousRep hs (mkSpacetime t x) := by
  rw [← Wkp.value_lowerOrderIter hs (u.evalTime t)]
  have hae :=
    Wkp.value_ae_eq_toZeroAtInfty finrank_E3_lt_four (Wkp.lowerOrderIter hs (u.evalTime t))
  filter_upwards [hae] with x hx
  rw [hx, continuousRep_def, mkSpacetime_snd, mkSpacetime_fst]

end SpacetimeSobolev

/-- **Non-vacuity witness**: for any spatial radius `0 < ρ`, temporal horizon `0 < T`, and Sobolev
order `s : ℕ`, there exists a nonzero field `f : SpacetimeSobolev (spatialBallOpens ρ) s T`
supported in `Metric.closedBall 0 (ρ / 2) ⊆ spatialBallOpens ρ`; moreover, when `2 ≤ s`, its
whole-space zero extension evaluates to `1` at `mkSpacetime (T / 2) 0`. -/
theorem exists_nonzero_spacetimeSobolev_ball {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (s : ℕ) :
    ∃ f : SpacetimeSobolev (spatialBallOpens ρ) s T,
      f ≠ 0 ∧
      (∃ hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
            x ∉ Metric.closedBall (0 : E3) (ρ / 2) → Wkp.value s (f.evalTime t) x = 0,
        ∀ hs : 2 ≤ s,
          (f.extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤)
            (isCompact_closedBall 0 (ρ / 2))
            (by rw [coe_spatialBallOpens]; exact Metric.closedBall_subset_ball (by linarith))
            hsupp).continuousRep hs
            (mkSpacetime (T / 2) 0) = 1) := by
  have hK_sub : Metric.closedBall (0 : E3) (ρ / 2) ⊆ (spatialBallOpens ρ : Set E3) := by
    rw [coe_spatialBallOpens]
    exact Metric.closedBall_subset_ball (by linarith)
  let bump : ContDiffBump (0 : E3) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hbump_cont : ContDiff ℝ ∞ (bump : E3 → ℝ) := bump.contDiff
  have hbump_supp : HasCompactSupport (bump : E3 → ℝ) := bump.hasCompactSupport
  have hmemLp : ∀ i ≤ s,
      MemLp (iteratedFDeriv ℝ i (bump : E3 → ℝ)) 2
        ((volume : Measure E3).restrict (spatialBallOpens ρ : Set E3)) := fun i _ ↦
    ((hbump_cont.continuous_iteratedFDeriv (mod_cast le_top)).memLp_of_hasCompactSupport
      (hbump_supp.iteratedFDeriv i)).restrict _
  obtain ⟨w, hw_ae⟩ :=
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := spatialBallOpens ρ) (p := 2) s
      (hbump_cont.of_le (mod_cast le_top)).contDiffOn hmemLp
  let f : SpacetimeSobolev (spatialBallOpens ρ) s T := SpacetimeSobolev.const w
  have htsupp : tsupport (bump : E3 → ℝ) = Metric.closedBall 0 (ρ / 2) := bump.tsupport_eq
  have hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ Metric.closedBall (0 : E3) (ρ / 2) → Wkp.value s (f.evalTime t) x = 0 := by
    intro t _
    filter_upwards [hw_ae] with x hx hx_not
    rw [SpacetimeSobolev.const_evalTime, hx]
    rw [← htsupp] at hx_not
    exact image_eq_zero_of_notMem_tsupport hx_not
  have hbump0 : (bump : E3 → ℝ) 0 = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hval0 : Wkp.value s w = 0 := by rw [hw0, ← Wkp.valueL_apply, map_zero]
    have hae0 : ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        (bump : E3 → ℝ) x = 0 := by
      let μρ := (volume : Measure E3).restrict (spatialBallOpens ρ : Set E3)
      filter_upwards [hw_ae.symm, Lp.coeFn_zero ℝ 2 μρ] with x hx h0
      rw [hx, hval0, h0]; rfl
    have hball_sub : Metric.ball (0 : E3) (ρ / 4) ⊆ (spatialBallOpens ρ : Set E3) := by
      rw [coe_spatialBallOpens]; exact Metric.ball_subset_ball (by linarith)
    have hae_quarter : ∀ᵐ x ∂(volume : Measure E3).restrict (Metric.ball 0 (ρ / 4)),
        (bump : E3 → ℝ) x = 0 := ae_restrict_of_ae_restrict_of_subset hball_sub hae0
    have hae_false : ∀ᵐ _x ∂(volume : Measure E3).restrict (Metric.ball 0 (ρ / 4)), False := by
      filter_upwards [hae_quarter, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx0 hxm
      have hx1 : (bump : E3 → ℝ) x = 1 :=
        bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hxm)
      linarith
    rw [eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot,
      Measure.restrict_eq_zero] at hae_false
    exact (Metric.measure_ball_pos volume (0 : E3) (by positivity)).ne' hae_false
  have hf_ne : f ≠ 0 := fun hf0 ↦
    hw_ne (by simpa [f] using congrArg (fun g ↦ g.evalTime 0) hf0)
  refine ⟨f, hf_ne, hsupp, fun hs ↦ ?_⟩
  let fExt := f.extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤)
    (isCompact_closedBall 0 (ρ / 2)) hK_sub hsupp
  have hval_ext :=
    SpacetimeSobolev.value_evalTime_extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤)
      (isCompact_closedBall 0 (ρ / 2)) hK_sub f hsupp (T / 2)
  have hae_bump : (Wkp.value s (fExt.evalTime (T / 2)) : E3 → ℝ) =ᵐ[volume] (bump : E3 → ℝ) := by
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) (spatialBallOpens ρ).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
      (Wkp.value s (f.evalTime (T / 2)))
    have h2 : ((spatialBallOpens ρ : Set E3).indicator
        (Wkp.value s (f.evalTime (T / 2)) : E3 → ℝ)) =ᵐ[volume] (bump : E3 → ℝ) := by
      have hind := (ae_eq_restrict_iff_indicator_ae_eq
        (spatialBallOpens ρ).isOpen.measurableSet).mp hw_ae
      refine hind.trans (.of_eq (Set.indicator_eq_self.mpr ?_))
      exact (subset_tsupport _).trans (htsupp.trans_subset hK_sub)
    have h1' : (extendByZeroLpₗᵢ ℝ volume (spatialBallOpens ρ).isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
        (Wkp.value s (f.evalTime (T / 2))) : E3 → ℝ) =ᵐ[volume]
        (spatialBallOpens ρ : Set E3).indicator (Wkp.value s (f.evalTime (T / 2)) : E3 → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    rw [hval_ext]; exact h1'.trans h2
  have hae_rep := fExt.evalTime_ae_eq_continuousRep hs (T / 2)
  have hmk : (fun x : E3 ↦ mkSpacetime (T / 2) x) =
      fun x ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (x, T / 2) :=
    funext fun x ↦ mkSpacetime_def (T / 2) x
  have hcont_rep : Continuous (fun x : E3 ↦ fExt.continuousRep hs (mkSpacetime (T / 2) x)) := by
    have hmk_cont : Continuous (fun x : E3 ↦ mkSpacetime (T / 2) x) := by
      rw [hmk]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (fExt.continuous_continuousRep hs).comp hmk_cont
  have heq_all : (fun x : E3 ↦ fExt.continuousRep hs (mkSpacetime (T / 2) x)) = (bump : E3 → ℝ) :=
    (hcont_rep.ae_eq_iff_eq volume hbump_cont.continuous).mp (hae_rep.symm.trans hae_bump)
  exact (congrFun heq_all 0).trans hbump0

end SpacetimeSobolevCarrier

end TauCeti
