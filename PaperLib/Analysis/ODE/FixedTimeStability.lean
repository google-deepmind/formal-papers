module

public import PaperLib.Analysis.ODE.PeanoDissipative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Autonomous Fixed-Time and Predefined-Time ODE Stability

Autonomous forward ODE stability predicates, scalar fixed-time and predefined-time differential
comparison bounds, vector-space Lyapunov fixed-time and predefined-time stability theorems
(Polyakov 2012, Zheng et al. 2024), global well-posedness for continuous dissipative vector fields
locally Lipschitz away from equilibrium, and active/sharpness witnesses:

1. **Stability predicates**: `ODE.IsGlobalAutoODESol`, `ODE.IsEquilibriumPt`,
   `ODE.IsGlobalLyapunovStable`, `ODE.IsGloballyFiniteTimeStable`,
   `ODE.IsGloballyFixedTimeStableWithin`, and `ODE.IsPredefinedTimeStable` on real inner
   product spaces.
2. **Scalar comparison inequalities**: two-term power dissipation (`ODE.scalar_fixedTime_le_add`,
   `ODE.scalar_fixedTime_le_pi_div`), tangent envelope bounds (`ODE.scalar_fixedTime_tan_bound`,
   `ODE.scalar_fixedTime_tan_bound_of_le`), and three-term predefined-time logarithmic comparison
   (`ODE.scalar_predefinedTime_le`).
3. **Vector-space Lyapunov theorems**:
   `ODE.globalLyapunovStable_of_radiallyUnbounded_nonincreasing`,
   `ODE.polyakov_fixedTime_stability`, `ODE.polyakov_fixedTime_stability_refined`,
   `ODE.zheng_predefinedTime_stability`, and `ODE.isPredefinedTimeStable_zheng`.
4. **Global well-posedness**: `ODE.exists_globalAutoODESol_of_continuous_dissipative`,
   `ODE.eqOn_Ici_of_dissipative_of_locallyLipschitz_off`, and
   `ODE.existsUnique_globalAutoODESol_of_continuous_dissipative`.
5. **Active and sharpness witnesses**: `ODE.polyakovField`,
   `ODE.isGloballyFixedTimeStableWithin_polyakovField`,
   `ODE.existsUnique_globalAutoODESol_polyakovField`, `ODE.zhengUnitField`,
   `ODE.isPredefinedTimeStable_zhengUnitField`,
   `ODE.not_isGloballyFixedTimeStableWithin_neg_id`, `ODE.sublinearDampingField`, and
   `ODE.not_isGloballyFixedTimeStableWithin_sublinearDampingField`.

## References

* Nam Van Tran, *A novel neural network with predefined-time stability for solving generalized
  monotone inclusion problems with applications*, arXiv:2601.20338 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace ODE

/-! ## 1. Autonomous Forward ODE Solutions and Stability Predicates -/

section StabilityPredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A curve `z : ℝ → H` is a **global autonomous forward ODE solution** of `z' = f(z)` on
`Set.Ici 0` if `z` is continuous on `Set.Ici 0` and has derivative `f (z t)` within `Set.Ici 0`
at every `t ≥ 0`. -/
def IsGlobalAutoODESol (f : H → H) (z : ℝ → H) : Prop :=
  ContinuousOn z (Ici 0) ∧ ∀ t ≥ 0, HasDerivWithinAt z (f (z t)) (Ici 0) t

/-- Defining equality for `ODE.IsGlobalAutoODESol`. -/
theorem isGlobalAutoODESol_def (f : H → H) (z : ℝ → H) : IsGlobalAutoODESol f z =
    (ContinuousOn z (Ici 0) ∧ ∀ t ≥ 0, HasDerivWithinAt z (f (z t)) (Ici 0) t) := rfl

/-- Equivalence unfolding `ODE.IsGlobalAutoODESol`. -/
@[simp, grind =]
theorem isGlobalAutoODESol_iff {f : H → H} {z : ℝ → H} : IsGlobalAutoODESol f z ↔
    ContinuousOn z (Ici 0) ∧ ∀ t ≥ 0, HasDerivWithinAt z (f (z t)) (Ici 0) t := Iff.rfl

/-- Continuity on `Set.Ici 0` of a global autonomous forward ODE solution. -/
theorem IsGlobalAutoODESol.continuousOn {f : H → H} {z : ℝ → H} (hz : IsGlobalAutoODESol f z) :
    ContinuousOn z (Ici 0) := hz.1

/-- Derivative within `Set.Ici 0` at `t ≥ 0` of a global autonomous forward ODE solution. -/
theorem IsGlobalAutoODESol.hasDerivWithinAt {f : H → H} {z : ℝ → H} (hz : IsGlobalAutoODESol f z)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt z (f (z t)) (Ici 0) t := hz.2 t ht

/-- Right-hand derivative within `Set.Ici t` at `t ≥ 0` of a global autonomous forward ODE
solution. -/
theorem IsGlobalAutoODESol.hasDerivWithinAt_Ici {f : H → H} {z : ℝ → H}
    (hz : IsGlobalAutoODESol f z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt z (f (z t)) (Ici t) t := (hz.2 t ht).mono (Ici_subset_Ici.mpr ht)

/-- At any strictly positive time `t > 0`, a global autonomous forward ODE solution has two-sided
ordinary derivative `f (z t)`. -/
theorem IsGlobalAutoODESol.hasDerivAt_of_pos {f : H → H} {z : ℝ → H} (hz : IsGlobalAutoODESol f z)
    {t : ℝ} (ht : 0 < t) : HasDerivAt z (f (z t)) t := (hz.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time-translation invariance on `Set.Ici 0` for autonomous forward ODE solutions. -/
theorem IsGlobalAutoODESol.shift {f : H → H} {z : ℝ → H}
    (hz : IsGlobalAutoODESol f z) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsGlobalAutoODESol f (fun t ↦ z (t + t₀)) := by
  refine ⟨hz.1.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
    mem_Ici.mpr (by linarith [mem_Ici.mp ht]), fun t ht ↦ ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ u + t₀) (Ici 0) (Ici 0) :=
    fun u hu ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hu])
  simpa only [one_smul, Function.comp_def] using
    (hz.2 (t + t₀) (by linarith)).scomp t ((hasDerivAt_id' t).add_const t₀).hasDerivWithinAt hmaps

/-- A constant trajectory at an equilibrium point `zStar` (`f zStar = 0`) is a global autonomous
forward ODE solution. -/
theorem isGlobalAutoODESol_const {f : H → H} {zStar : H} (hz : f zStar = 0) :
    IsGlobalAutoODESol f (fun _ ↦ zStar) :=
  ⟨continuousOn_const, fun t _ ↦ (hasDerivWithinAt_const t (Ici 0) zStar).congr_deriv hz.symm⟩

/-- A point `zStar : H` is an **equilibrium point** of `f : H → H` if `f zStar = 0`. -/
def IsEquilibriumPt (f : H → H) (zStar : H) : Prop := f zStar = 0

omit [InnerProductSpace ℝ H] in
/-- Defining equality for `ODE.IsEquilibriumPt`. -/
theorem isEquilibriumPt_def (f : H → H) (zStar : H) : IsEquilibriumPt f zStar = (f zStar = 0) := rfl

omit [InnerProductSpace ℝ H] in
/-- Equivalence unfolding `ODE.IsEquilibriumPt`. -/
@[simp, grind =]
theorem isEquilibriumPt_iff {f : H → H} {zStar : H} : IsEquilibriumPt f zStar ↔ f zStar = 0 :=
  Iff.rfl

/-- An equilibrium `zStar : H` of `f : H → H` is **globally Lyapunov stable** if for every
`ε > 0` there exists `δ > 0` such that every global autonomous forward ODE solution `z` with
`‖z 0 - zStar‖ < δ` satisfies `‖z t - zStar‖ < ε` for all `t ≥ 0`. -/
def IsGlobalLyapunovStable (f : H → H) (zStar : H) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → H, IsGlobalAutoODESol f z → ‖z 0 - zStar‖ < δ →
    ∀ t ≥ 0, ‖z t - zStar‖ < ε

/-- Defining equality for `ODE.IsGlobalLyapunovStable`. -/
theorem isGlobalLyapunovStable_def (f : H → H) (zStar : H) : IsGlobalLyapunovStable f zStar =
    (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → H, IsGlobalAutoODESol f z → ‖z 0 - zStar‖ < δ →
      ∀ t ≥ 0, ‖z t - zStar‖ < ε) := rfl

/-- Equivalence unfolding `ODE.IsGlobalLyapunovStable`. -/
@[simp, grind =]
theorem isGlobalLyapunovStable_iff {f : H → H} {zStar : H} : IsGlobalLyapunovStable f zStar ↔
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → H, IsGlobalAutoODESol f z → ‖z 0 - zStar‖ < δ →
      ∀ t ≥ 0, ‖z t - zStar‖ < ε := Iff.rfl

/-- An equilibrium `zStar : H` of `f : H → H` is **globally finite-time stable** if it is an
equilibrium, globally Lyapunov stable, and every global autonomous forward ODE solution reaches
`zStar` in some finite time `T ≥ 0` and stays at `zStar` thereafter. -/
def IsGloballyFiniteTimeStable (f : H → H) (zStar : H) : Prop :=
  IsEquilibriumPt f zStar ∧ IsGlobalLyapunovStable f zStar ∧
    ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∃ T ≥ 0, ∀ t ≥ T, z t = zStar

/-- Defining equality for `ODE.IsGloballyFiniteTimeStable`. -/
theorem isGloballyFiniteTimeStable_def (f : H → H) (zStar : H) :
    IsGloballyFiniteTimeStable f zStar = (IsEquilibriumPt f zStar ∧ IsGlobalLyapunovStable f zStar ∧
      ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∃ T ≥ 0, ∀ t ≥ T, z t = zStar) := rfl

/-- Equivalence unfolding `ODE.IsGloballyFiniteTimeStable`. -/
@[simp, grind =]
theorem isGloballyFiniteTimeStable_iff {f : H → H} {zStar : H} :
    IsGloballyFiniteTimeStable f zStar ↔ IsEquilibriumPt f zStar ∧ IsGlobalLyapunovStable f zStar ∧
      ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∃ T ≥ 0, ∀ t ≥ T, z t = zStar := Iff.rfl

/-- An equilibrium `zStar : H` of `f : H → H` is **globally fixed-time stable** with settling-time
bound `Tmax ≥ 0` if it is an equilibrium, globally Lyapunov stable, and every global autonomous
forward ODE solution satisfies `z t = zStar` for all `t ≥ Tmax`. -/
def IsGloballyFixedTimeStableWithin (f : H → H) (zStar : H) (Tmax : ℝ) : Prop :=
  IsEquilibriumPt f zStar ∧ IsGlobalLyapunovStable f zStar ∧ 0 ≤ Tmax ∧
    ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∀ t ≥ Tmax, z t = zStar

/-- Defining equality for `ODE.IsGloballyFixedTimeStableWithin`. -/
theorem isGloballyFixedTimeStableWithin_def (f : H → H) (zStar : H) (Tmax : ℝ) :
    IsGloballyFixedTimeStableWithin f zStar Tmax = (IsEquilibriumPt f zStar ∧
      IsGlobalLyapunovStable f zStar ∧ 0 ≤ Tmax ∧ ∀ z : ℝ → H, IsGlobalAutoODESol f z →
      ∀ t ≥ Tmax, z t = zStar) := rfl

/-- Equivalence unfolding `ODE.IsGloballyFixedTimeStableWithin`. -/
@[simp, grind =]
theorem isGloballyFixedTimeStableWithin_iff {f : H → H} {zStar : H} {Tmax : ℝ} :
    IsGloballyFixedTimeStableWithin f zStar Tmax ↔ IsEquilibriumPt f zStar ∧
      IsGlobalLyapunovStable f zStar ∧ 0 ≤ Tmax ∧ ∀ z : ℝ → H, IsGlobalAutoODESol f z →
      ∀ t ≥ Tmax, z t = zStar := Iff.rfl

/-- Global fixed-time stability implies equilibrium. -/
theorem IsGloballyFixedTimeStableWithin.isEquilibriumPt {f : H → H} {zStar : H} {Tmax : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) : IsEquilibriumPt f zStar := h.1

/-- Global fixed-time stability implies global Lyapunov stability. -/
theorem IsGloballyFixedTimeStableWithin.isGlobalLyapunovStable {f : H → H} {zStar : H} {Tmax : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) : IsGlobalLyapunovStable f zStar := h.2.1

/-- Nonnegativity of the settling-time bound in `ODE.IsGloballyFixedTimeStableWithin`. -/
theorem IsGloballyFixedTimeStableWithin.nonneg {f : H → H} {zStar : H} {Tmax : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) : 0 ≤ Tmax := h.2.2.1

/-- Any global solution equals `zStar` for all `t ≥ Tmax` under global fixed-time stability. -/
theorem IsGloballyFixedTimeStableWithin.eq_of_ge {f : H → H} {zStar : H} {Tmax : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) {z : ℝ → H} (hz : IsGlobalAutoODESol f z)
    {t : ℝ} (ht : Tmax ≤ t) : z t = zStar := h.2.2.2 z hz t ht

/-- Global fixed-time stability implies global finite-time stability. -/
theorem IsGloballyFixedTimeStableWithin.isGloballyFiniteTimeStable
    {f : H → H} {zStar : H} {Tmax : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) : IsGloballyFiniteTimeStable f zStar :=
  ⟨h.1, h.2.1, fun z hz ↦ ⟨Tmax, h.2.2.1, fun t ht ↦ h.2.2.2 z hz t ht⟩⟩

/-- Monotonicity of `ODE.IsGloballyFixedTimeStableWithin` in the settling-time bound `Tmax`. -/
theorem IsGloballyFixedTimeStableWithin.mono {f : H → H} {zStar : H} {Tmax Tmax' : ℝ}
    (h : IsGloballyFixedTimeStableWithin f zStar Tmax) (hle : Tmax ≤ Tmax') :
    IsGloballyFixedTimeStableWithin f zStar Tmax' :=
  ⟨h.1, h.2.1, h.2.2.1.trans hle, fun z hz t ht ↦ h.2.2.2 z hz t (hle.trans ht)⟩

/-- A family `f : ℝ → H → H` with gain schedule `gain : ℝ → ℝ` is **predefined-time stable** at
`zStar : H` if for every prescribed time `Tp > 0`, `f (gain Tp)` is globally fixed-time stable
at `zStar` with settling-time bound `Tp`. -/
def IsPredefinedTimeStable (gain : ℝ → ℝ) (f : ℝ → H → H) (zStar : H) : Prop :=
  ∀ Tp > 0, IsGloballyFixedTimeStableWithin (f (gain Tp)) zStar Tp

/-- Defining equality for `ODE.IsPredefinedTimeStable`. -/
theorem isPredefinedTimeStable_def (gain : ℝ → ℝ) (f : ℝ → H → H) (zStar : H) :
    IsPredefinedTimeStable gain f zStar =
      (∀ Tp > 0, IsGloballyFixedTimeStableWithin (f (gain Tp)) zStar Tp) := rfl

/-- Equivalence unfolding `ODE.IsPredefinedTimeStable`. -/
@[simp, grind =]
theorem isPredefinedTimeStable_iff {gain : ℝ → ℝ} {f : ℝ → H → H} {zStar : H} :
    IsPredefinedTimeStable gain f zStar ↔
      ∀ Tp > 0, IsGloballyFixedTimeStableWithin (f (gain Tp)) zStar Tp := Iff.rfl

end StabilityPredicates

/-! ## 2. Scalar Fixed-Time and Predefined-Time Comparison Theorems -/

section ScalarComparison

private lemma antitoneOn_of_pos_hasDerivAt_nonpos {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_nonpos : ∀ t > 0, 0 < V t → ∃ d : ℝ, HasDerivAt V d t ∧ d ≤ 0) :
    AntitoneOn V (Ici 0) := by
  intro a ha b hb hab; by_contra hlt; push Not at hlt
  have ha0 : 0 ≤ a := mem_Ici.mp ha; let S : Set ℝ := Icc a b ∩ V ⁻¹' Iic (V a)
  have hS_closed : IsClosed S := (hV_cont.mono fun _ (hx : _ ∈ Icc a b) ↦
    ha0.trans hx.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩; let c : ℝ := sSup S
  have hc_mem : c ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, le_rfl⟩ hS_bdd
  have hac : a ≤ c := hc_mem.1.1
  have hcb : c < b := lt_of_le_of_ne hc_mem.1.2 fun h ↦ by
    have hVb : V b ≤ V a := h ▸ hc_mem.2; linarith
  have hV_pos_Ioo : ∀ t ∈ Ioo c b, 0 < V t := fun t ht ↦ by
    have ht_not : t ∉ S := fun h ↦ absurd (le_csSup hS_bdd h) (not_le.mpr ht.1)
    have hVa_lt : V a < V t := by
      by_contra hle; exact ht_not ⟨⟨hac.trans ht.1.le, ht.2.le⟩, not_lt.mp hle⟩
    exact (hV_nonneg a ha0).trans_lt hVa_lt
  have hex : ∀ t : ℝ, ∃ d : ℝ, t ∈ Ioo c b → HasDerivAt V d t ∧ d ≤ 0 := fun t ↦
    if ht : t ∈ Ioo c b then
      let ⟨d, hd, hle⟩ := hV_nonpos t (by linarith [ht.1]) (hV_pos_Ioo t ht); ⟨d, fun _ ↦ ⟨hd, hle⟩⟩
    else ⟨0, fun h ↦ absurd h ht⟩
  choose d hd using hex
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope V d hcb
    (hV_cont.mono fun _ (hx : _ ∈ Icc c b) ↦ (ha0.trans hac).trans hx.1) (fun t ht ↦ (hd t ht).1)
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  have h1 : V b - V c ≤ 0 := by
    rw [← div_mul_cancel₀ (V b - V c) hbc_pos.ne', ← hslope]
    exact mul_nonpos_of_nonpos_of_nonneg (hd ξ hξ).2 hbc_pos.le
  have h2 : V c ≤ V a := hc_mem.2; linarith

private lemma eq_zero_of_eq_zero_of_antitoneOn {V : ℝ → ℝ} {T : ℝ}
    (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t) (hV_anti : AntitoneOn V (Ici 0))
    (hT : 0 ≤ T) (hVT : V T = 0) : ∀ t ≥ T, V t = 0 :=
  fun t ht ↦ le_antisymm
    ((hV_anti (mem_Ici.mpr hT) (mem_Ici.mpr (hT.trans ht)) ht).trans_eq hVT)
    (hV_nonneg t (hT.trans ht))

private lemma barrier_comp_of_deriv_le {V F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn V (Icc a b)) (hV_pos : ∀ t ∈ Icc a b, 0 < V t)
    (hV_deriv : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt V d t ∧ F' (V t) * d ≤ -1)
    (hF_cont : ContinuousOn F (Ioi 0)) (hF_deriv : ∀ x ∈ Ioi 0, HasDerivAt F (F' x) x) :
    F (V b) ≤ F (V a) - (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hex : ∀ t : ℝ, ∃ d : ℝ, t ∈ Ioo a b → HasDerivAt V d t ∧ F' (V t) * d ≤ -1 := fun t ↦
      if ht : t ∈ Ioo a b then ⟨(hV_deriv t ht).choose, fun _ ↦ (hV_deriv t ht).choose_spec⟩
      else ⟨0, fun h ↦ absurd h ht⟩
    choose d hd using hex
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F ∘ V) (fun t ↦ F' (V t) * d t) hlt
      (hF_cont.comp hV_cont fun t ht ↦ hV_pos t ht)
      (fun t ht ↦ (hF_deriv (V t) (hV_pos t (Ioo_subset_Icc_self ht))).comp t (hd t ht).1)
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have h1 : (F ∘ V) b - (F ∘ V) a ≤ (-1) * (b - a) := by
      rw [← div_mul_cancel₀ ((F ∘ V) b - (F ∘ V) a) hba_pos.ne', ← hslope]
      exact mul_le_mul_of_nonneg_right (hd c hc).2 hba_pos.le
    dsimp only [Function.comp_def] at h1; linarith

private lemma inv_power_barrier_comp {V : ℝ → ℝ} {M k : ℝ} {s t : ℝ} (hst : s ≤ t)
    (hM : 0 < M) (hk : k ≠ 1) (hV_cont : ContinuousOn V (Ici 0))
    (hV_pos : ∀ u ∈ Icc s t, 0 < V u) (hs0 : 0 ≤ s)
    (hV_deriv : ∀ u ∈ Ioo s t, ∃ d : ℝ, HasDerivAt V d u ∧ d ≤ -(M * (V u) ^ k)) :
    (V t) ^ (1 - k) / (M * (1 - k)) ≤ (V s) ^ (1 - k) / (M * (1 - k)) - (t - s) := by
  let H : ℝ → ℝ := fun ξ ↦ ξ ^ (1 - k) / (M * (1 - k)); let H' : ℝ → ℝ := fun ξ ↦ ξ ^ (-k) / M
  have hH_cont : ContinuousOn H (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).div_const _
  have hH_deriv : ∀ ξ ∈ Ioi 0, HasDerivAt H (H' ξ) ξ := fun ξ (hξ : 0 < ξ) ↦ by
    have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
    refine ((Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).div_const (M * (1 - k))).congr_deriv ?_
    dsimp only [H']
    rw [show (1 - k) - 1 = -k by ring, mul_comm M (1 - k), ← div_div, mul_div_cancel_left₀ _ h1k]
  refine barrier_comp_of_deriv_le hst (hV_cont.mono fun _ (hx : _ ∈ Icc s t) ↦ hs0.trans hx.1)
    hV_pos (fun u hu ↦ ?_) hH_cont hH_deriv
  have hVu : 0 < V u := hV_pos u (Ioo_subset_Icc_self hu); obtain ⟨d, hd, hle⟩ := hV_deriv u hu
  refine ⟨d, hd, ?_⟩
  calc H' (V u) * d ≤ H' (V u) * -(M * (V u) ^ k) :=
      mul_le_mul_of_nonneg_left hle (div_pos (rpow_pos_of_pos hVu _) hM).le
    _ = -((V u) ^ (-k) * (V u) ^ k) := by dsimp only [H']; field_simp
    _ = -1 := by rw [← Real.rpow_add hVu, neg_add_cancel, Real.rpow_zero]

private lemma scalar_fixedTime_add_core {V : ℝ → ℝ} {M₁ M₂ k₁ k₂ : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t > 0, 0 < V t →
      ∃ d : ℝ, HasDerivAt V d t ∧ d ≤ -(M₁ * (V t) ^ k₁ + M₂ * (V t) ^ k₂))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hk₁_lt : k₁ < 1) (hk₂_gt : 1 < k₂) :
    ∀ t ≥ 1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1)), V t = 0 := by
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_pos_hasDerivAt_nonpos hV_cont hV_nonneg fun t ht hVt ↦ by
      obtain ⟨d, hd, hle⟩ := hV_deriv t ht hVt
      have hsum : 0 ≤ M₁ * (V t) ^ k₁ + M₂ * (V t) ^ k₂ := by positivity
      exact ⟨d, hd, hle.trans (by linarith)⟩
  let T₂ : ℝ := 1 / (M₂ * (k₂ - 1)); let T₁ : ℝ := 1 / (M₁ * (1 - k₁))
  have hT₂_pos : 0 < T₂ := div_pos one_pos (mul_pos hM₂ (sub_pos.mpr hk₂_gt))
  have hT₁_pos : 0 < T₁ := div_pos one_pos (mul_pos hM₁ (sub_pos.mpr hk₁_lt))
  have hVT₂_le_one : V T₂ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hV_pos_Icc : ∀ t ∈ Icc 0 T₂, 0 < V t := fun t ht ↦ lt_of_lt_of_le
      (zero_lt_one.trans hgt) (hV_anti (mem_Ici.mpr ht.1) (mem_Ici.mpr hT₂_pos.le) ht.2)
    have hcomp := inv_power_barrier_comp hT₂_pos.le hM₂ hk₂_gt.ne' hV_cont hV_pos_Icc le_rfl
      fun u hu ↦ by
        have hVu := hV_pos_Icc u (Ioo_subset_Icc_self hu)
        obtain ⟨d, hd, hle⟩ := hV_deriv u hu.1 hVu
        exact ⟨d, hd, hle.trans (by linarith [show 0 ≤ M₁ * (V u) ^ k₁ by positivity])⟩
    have hneg_rew : ∀ x : ℝ, x / (M₂ * (1 - k₂)) = -(x / (M₂ * (k₂ - 1))) := fun x ↦ by
      rw [show M₂ * (1 - k₂) = -(M₂ * (k₂ - 1)) by ring, div_neg]
    rw [hneg_rew, hneg_rew, sub_zero] at hcomp
    have hVT₂_rpow : (V T₂) ^ (1 - k₂) < 1 := by
      simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hgt (sub_neg.mpr hk₂_gt)
    have hb1 : 0 < (1 - (V T₂) ^ (1 - k₂)) / (M₂ * (k₂ - 1)) :=
      div_pos (sub_pos.mpr hVT₂_rpow) (mul_pos hM₂ (sub_pos.mpr hk₂_gt))
    have hb2 : 0 < (V 0) ^ (1 - k₂) / (M₂ * (k₂ - 1)) :=
      div_pos (rpow_pos_of_pos (hV_pos_Icc 0 ⟨le_rfl, hT₂_pos.le⟩) _)
        (mul_pos hM₂ (sub_pos.mpr hk₂_gt))
    have hT₂_sub : T₂ - (V T₂) ^ (1 - k₂) / (M₂ * (k₂ - 1)) =
        (1 - (V T₂) ^ (1 - k₂)) / (M₂ * (k₂ - 1)) := by dsimp only [T₂]; rw [sub_div]
    linarith
  have hV_sum_zero : V (T₂ + T₁) = 0 := by
    by_contra hne
    have hpos : 0 < V (T₂ + T₁) := lt_of_le_of_ne (hV_nonneg _ (by linarith)) (Ne.symm hne)
    have hV_pos_Icc : ∀ t ∈ Icc T₂ (T₂ + T₁), 0 < V t := fun t ht ↦ lt_of_lt_of_le hpos
      (hV_anti (mem_Ici.mpr (by linarith [ht.1])) (mem_Ici.mpr (by linarith)) ht.2)
    have hcomp := inv_power_barrier_comp (by linarith : T₂ ≤ T₂ + T₁) hM₁ hk₁_lt.ne
      hV_cont hV_pos_Icc hT₂_pos.le fun u hu ↦ by
        have hVu := hV_pos_Icc u (Ioo_subset_Icc_self hu)
        obtain ⟨d, hd, hle⟩ := hV_deriv u (by linarith [hu.1]) hVu
        exact ⟨d, hd, hle.trans (by linarith [show 0 ≤ M₂ * (V u) ^ k₂ by positivity])⟩
    have hH₁_pos : 0 < (V (T₂ + T₁)) ^ (1 - k₁) / (M₁ * (1 - k₁)) :=
      div_pos (rpow_pos_of_pos hpos _) (mul_pos hM₁ (sub_pos.mpr hk₁_lt))
    have hVT₂_pos : 0 < V T₂ := hV_pos_Icc T₂ ⟨le_rfl, by linarith⟩
    have hVT₂_rpow : (V T₂) ^ (1 - k₁) ≤ 1 := by
      simpa using Real.rpow_le_rpow hVT₂_pos.le hVT₂_le_one (sub_pos.mpr hk₁_lt).le
    have hH₁_VT₂_le := div_le_div_of_nonneg_right hVT₂_rpow (mul_pos hM₁ (sub_pos.mpr hk₁_lt)).le
    linarith
  rw [show 1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1)) = T₂ + T₁ from add_comm T₁ T₂]
  exact eq_zero_of_eq_zero_of_antitoneOn hV_nonneg hV_anti (by linarith) hV_sum_zero

/-- **Scalar fixed-time comparison theorem (two-term power dissipation)**: if `V : ℝ → ℝ` is
continuous and nonnegative on `Set.Ici 0`, has derivative `V' t` within `Set.Ici 0` for `t ≥ 0`,
and satisfies `V' t ≤ -(M₁ * (V t) ^ k₁ + M₂ * (V t) ^ k₂)` whenever `V t > 0` with `0 < M₁`,
`0 < M₂`, `0 < k₁ < 1 < k₂`, then `V t = 0` for all
`t ≥ 1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1))`. -/
theorem scalar_fixedTime_le_add {V V' : ℝ → ℝ} {M₁ M₂ k₁ k₂ : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t)
    (hV_ineq : ∀ t ≥ 0, 0 < V t → V' t ≤ -(M₁ * (V t) ^ k₁ + M₂ * (V t) ^ k₂))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hk₁_lt : k₁ < 1) (hk₂_gt : 1 < k₂) :
    ∀ t ≥ 1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1)), V t = 0 :=
  scalar_fixedTime_add_core hV_cont hV_nonneg
    (fun t ht hVt ↦ ⟨V' t, (hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht), hV_ineq t ht.le hVt⟩)
    hM₁ hM₂ hk₁_lt hk₂_gt

private lemma hasDerivAt_arctan_barrier {M₁ M₂ p : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp : 0 < p)
    {ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt (fun x : ℝ ↦
      (1 / (p * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * x ^ p))
      (1 / (M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p))) ξ := by
  let c₁ : ℝ := 1 / (p * Real.sqrt (M₁ * M₂)); let c₂ : ℝ := Real.sqrt (M₂ / M₁)
  have hu : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ p) (c₂ * (p * ξ ^ (p - 1))) ξ :=
    (Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).const_mul c₂
  refine (((Real.hasDerivAt_arctan (c₂ * ξ ^ p)).comp ξ hu).const_mul c₁).congr_deriv ?_
  have hs₁ : 0 < Real.sqrt M₁ := Real.sqrt_pos.mpr hM₁
  have hs₂ : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂
  have hpref : c₁ * c₂ * p = 1 / M₁ := by
    dsimp only [c₁, c₂]; rw [Real.sqrt_mul hM₁.le M₂, Real.sqrt_div hM₂.le M₁]
    field_simp; rw [Real.sq_sqrt hM₁.le]
  have hsq : (c₂ * ξ ^ p) ^ 2 = (M₂ / M₁) * ξ ^ (2 * p) := by
    dsimp only [c₂]; rw [mul_pow, Real.sq_sqrt (div_pos hM₂ hM₁).le,
      ← Real.rpow_two, ← Real.rpow_mul hξ.le, mul_comm p 2]
  have hscale : 0 < M₁ * ξ ^ (1 - p) := mul_pos hM₁ (rpow_pos_of_pos hξ _)
  have hnum : ((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p)) = 1 := by
    calc ((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p))
      _ = (M₁ / M₁) * (ξ ^ (p - 1) * ξ ^ (1 - p)) := by ring
      _ = 1 := by rw [div_self hM₁.ne', ← Real.rpow_add hξ,
        show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  have hden : (1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p)) =
      M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p) := by
    calc (1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p))
      _ = M₁ * ξ ^ (1 - p) + M₂ * ((M₁ / M₁) * (ξ ^ (2 * p) * ξ ^ (1 - p))) := by ring
      _ = M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p) := by
        rw [div_self hM₁.ne', ← Real.rpow_add hξ, show 2 * p + (1 - p) = 1 + p by ring, one_mul]
  calc c₁ * (1 / (1 + (c₂ * ξ ^ p) ^ 2) * (c₂ * (p * ξ ^ (p - 1))))
    _ = ((c₁ * c₂ * p) * ξ ^ (p - 1)) / (1 + (c₂ * ξ ^ p) ^ 2) := by ring
    _ = ((1 / M₁) * ξ ^ (p - 1)) / (1 + (M₂ / M₁) * ξ ^ (2 * p)) := by rw [hpref, hsq]
    _ = (((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p))) /
          ((1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p))) :=
      (mul_div_mul_right _ _ hscale.ne').symm
    _ = 1 / (M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p)) := by rw [hnum, hden]

private lemma scalar_fixedTime_arctan_core {V : ℝ → ℝ} {M₁ M₂ p : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t > 0, 0 < V t →
      ∃ d : ℝ, HasDerivAt V d t ∧ d ≤ -(M₁ * (V t) ^ (1 - p) + M₂ * (V t) ^ (1 + p)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp : 0 < p) :
    let F : ℝ → ℝ := fun ξ ↦
      (1 / (p * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * ξ ^ p)
    let Tmax : ℝ := Real.pi / (2 * p * Real.sqrt (M₁ * M₂))
    AntitoneOn V (Ici 0) ∧
    (∀ t ≥ 0, 0 < V t → F (V t) ≤ F (V 0) - t) ∧
    (∀ t ≥ Tmax, V t = 0) := by
  intro F Tmax
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_pos_hasDerivAt_nonpos hV_cont hV_nonneg fun t ht hVt ↦ by
      obtain ⟨d, hd, hle⟩ := hV_deriv t ht hVt
      have hsum : 0 ≤ M₁ * (V t) ^ (1 - p) + M₂ * (V t) ^ (1 + p) := by positivity
      exact ⟨d, hd, hle.trans (by linarith)⟩
  have hF_cont : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    (continuous_arctan.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))))
  have hF_bound : ∀ t ≥ 0, 0 < V t → F (V t) ≤ F (V 0) - t := fun t ht hVt ↦ by
    have hV_pos_Icc : ∀ s ∈ Icc 0 t, 0 < V s := fun s hs ↦
      lt_of_lt_of_le hVt (hV_anti (mem_Ici.mpr hs.1) (mem_Ici.mpr ht) hs.2)
    simpa only [sub_zero] using barrier_comp_of_deriv_le ht (hV_cont.mono Icc_subset_Ici_self)
      hV_pos_Icc (fun s hs ↦ by
        have hVs : 0 < V s := hV_pos_Icc s (Ioo_subset_Icc_self hs)
        obtain ⟨d, hd, hle⟩ := hV_deriv s hs.1 hVs
        have hD_pos : 0 < M₁ * (V s) ^ (1 - p) + M₂ * (V s) ^ (1 + p) := by positivity
        refine ⟨d, hd, ?_⟩
        calc (1 / (M₁ * (V s) ^ (1 - p) + M₂ * (V s) ^ (1 + p))) * d
          _ ≤ (1 / (M₁ * (V s) ^ (1 - p) + M₂ * (V s) ^ (1 + p))) *
                -(M₁ * (V s) ^ (1 - p) + M₂ * (V s) ^ (1 + p)) :=
            mul_le_mul_of_nonneg_left hle (div_pos one_pos hD_pos).le
          _ = -1 := by field_simp)
      hF_cont (fun ξ hξ ↦ hasDerivAt_arctan_barrier hM₁ hM₂ hp hξ)
  have hTmax_pos : 0 < Tmax := div_pos Real.pi_pos (by positivity)
  have hVT_zero : V Tmax = 0 := by
    by_contra hne
    have hVT_pos : 0 < V Tmax := lt_of_le_of_ne (hV_nonneg Tmax hTmax_pos.le) (Ne.symm hne)
    have hle := hF_bound Tmax hTmax_pos.le hVT_pos
    have hF_VT_pos : 0 < F (V Tmax) := mul_pos (by positivity) (Real.arctan_pos.mpr
      (mul_pos (Real.sqrt_pos.mpr (div_pos hM₂ hM₁)) (rpow_pos_of_pos hVT_pos _)))
    have hF_V0_lt : F (V 0) < Tmax := by
      calc F (V 0) < (1 / (p * Real.sqrt (M₁ * M₂))) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (by positivity)
        _ = Tmax := by dsimp only [Tmax]; ring
    linarith
  exact ⟨hV_anti, hF_bound,
    eq_zero_of_eq_zero_of_antitoneOn hV_nonneg hV_anti hTmax_pos.le hVT_zero⟩

/-- Sharper `1 / 2 < α` version of `ODE.scalar_fixedTime_le_pi_div`. -/
theorem scalar_fixedTime_le_pi_div_of_half_lt {V V' : ℝ → ℝ} {M₁ M₂ α : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hV_ineq : ∀ t ≥ 0, 0 < V t →
      V' t ≤ -(M₁ * (V t) ^ (1 - 1 / (2 * α)) + M₂ * (V t) ^ (1 + 1 / (2 * α))))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 / 2 < α) :
    ∀ t ≥ Real.pi * α / Real.sqrt (M₁ * M₂), V t = 0 := by
  have hp : 0 < 1 / (2 * α) := div_pos one_pos (by linarith)
  have hcore := (scalar_fixedTime_arctan_core hV_cont hV_nonneg
    (fun t ht hVt ↦ ⟨V' t, (hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht), hV_ineq t ht.le hVt⟩)
    hM₁ hM₂ hp).2.2
  have hT : Real.pi / (2 * (1 / (2 * α)) * Real.sqrt (M₁ * M₂)) =
      Real.pi * α / Real.sqrt (M₁ * M₂) := by have hα_ne : α ≠ 0 := by linarith
                                              field_simp
  rwa [hT] at hcore

/-- **Refined scalar fixed-time comparison theorem (`π`-bound)**: under two-term power dissipation
with exponents `k₁ = 1 - 1 / (2 * α)` and `k₂ = 1 + 1 / (2 * α)` (`1 < α`), any nonnegative
solution vanishes for all `t ≥ Real.pi * α / Real.sqrt (M₁ * M₂)`. -/
theorem scalar_fixedTime_le_pi_div {V V' : ℝ → ℝ} {M₁ M₂ α : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hV_ineq : ∀ t ≥ 0, 0 < V t →
      V' t ≤ -(M₁ * (V t) ^ (1 - 1 / (2 * α)) + M₂ * (V t) ^ (1 + 1 / (2 * α))))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) :
    ∀ t ≥ Real.pi * α / Real.sqrt (M₁ * M₂), V t = 0 :=
  scalar_fixedTime_le_pi_div_of_half_lt hV_cont hV_nonneg hV_deriv hV_ineq hM₁ hM₂ (by linarith)

private lemma tan_envelope_of_barrier_le {M₁ M₂ α y θ B : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hα : 0 < α) (hy_nn : 0 ≤ y) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hθ_eq : (Real.sqrt (M₁ * M₂) / α) * B = θ) (hB : 0 < y →
      (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) ≤ B) :
    y ≤ (Real.sqrt (M₁ / M₂) * Real.tan θ) ^ α := by
  rcases eq_or_lt_of_le hy_nn with rfl | hy_pos
  · exact rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt).le) _
  · let ω : ℝ := Real.sqrt (M₁ * M₂) / α
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα
    have hatan_le : Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) ≤ θ := by
      have hmul := mul_le_mul_of_nonneg_left (hB hy_pos) hω_pos.le
      have hleft : ω * ((1 / ((1 / α) * Real.sqrt (M₁ * M₂))) *
          Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α))) =
          Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) := by dsimp only [ω]; field_simp
      linarith
    have htan_le : Real.sqrt (M₂ / M₁) * y ^ (1 / α) ≤ Real.tan θ := by
      have h := Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan _, hatan_le.trans_lt hθ_lt⟩
        ⟨by linarith [Real.pi_pos], hθ_lt⟩ hatan_le
      rwa [Real.tan_arctan] at h
    have hs_pos : 0 < Real.sqrt (M₂ / M₁) := Real.sqrt_pos.mpr (div_pos hM₂ hM₁)
    have hrpow_le : y ^ (1 / α) ≤ Real.sqrt (M₁ / M₂) * Real.tan θ := by
      calc y ^ (1 / α)
        _ = (Real.sqrt (M₂ / M₁))⁻¹ * (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) := by
          rw [inv_mul_cancel_left₀ hs_pos.ne']
        _ ≤ (Real.sqrt (M₂ / M₁))⁻¹ * Real.tan θ :=
          mul_le_mul_of_nonneg_left htan_le (inv_pos.mpr hs_pos).le
        _ = Real.sqrt (M₁ / M₂) * Real.tan θ := by rw [← Real.sqrt_inv, inv_div]
    have hpow := Real.rpow_le_rpow (rpow_nonneg hy_pos.le _) hrpow_le hα.le
    rwa [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow

/-- **Scalar fixed-time tangent comparison bound**: under two-term power dissipation with
exponents `k₁ = 1 - 1 / α` and `k₂ = 1 + 1 / α` (`1 < α`), `V(t)` obeys the explicit tangent
decay envelope on `(0, α * π / (2 √(M₁ * M₂)))` and vanishes for all
`t ≥ α * π / (2 √(M₁ * M₂))`. -/
theorem scalar_fixedTime_tan_bound {V V' : ℝ → ℝ} {M₁ M₂ α : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hV_ineq : ∀ t ≥ 0, 0 < V t →
      V' t ≤ -(M₁ * (V t) ^ (1 - 1 / α) + M₂ * (V t) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) :
    (∀ t, 0 < t → t < α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) →
      V t ≤ (Real.sqrt (M₁ / M₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * t)) ^ α) ∧
    (∀ t ≥ α * Real.pi / (2 * Real.sqrt (M₁ * M₂)), V t = 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hp : 0 < 1 / α := div_pos one_pos hα_pos
  have hcore := scalar_fixedTime_arctan_core hV_cont hV_nonneg
    (fun t ht hVt ↦ ⟨V' t, (hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht), hV_ineq t ht.le hVt⟩)
    hM₁ hM₂ hp
  have hTmax_eq : Real.pi / (2 * (1 / α) * Real.sqrt (M₁ * M₂)) =
      α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) := by field_simp
  refine ⟨fun t ht_pos ht_lt ↦ ?_, fun t ht ↦ hcore.2.2 t (hTmax_eq ▸ ht)⟩
  let ω : ℝ := Real.sqrt (M₁ * M₂) / α
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα_pos
  have hω_prod : ω * (α * Real.pi / (2 * Real.sqrt (M₁ * M₂))) = Real.pi / 2 := by
    dsimp only [ω]; field_simp
  refine tan_envelope_of_barrier_le hM₁ hM₂ hα_pos (hV_nonneg t ht_pos.le)
    (by linarith [mul_lt_mul_of_pos_left ht_lt hω_pos]) (by linarith [mul_pos hω_pos ht_pos])
    (by change ω * (α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) - t) = Real.pi / 2 - ω * t
        rw [mul_sub, hω_prod])
    (fun hVt_pos ↦ ?_)
  have hF_le := hcore.2.1 t ht_pos.le hVt_pos; dsimp only at hF_le
  have hF_V0_lt : (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) *
      Real.arctan (Real.sqrt (M₂ / M₁) * (V 0) ^ (1 / α)) <
      α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) := by
    rw [show (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) = α / Real.sqrt (M₁ * M₂) by field_simp,
      show α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) =
        (α / Real.sqrt (M₁ * M₂)) * (Real.pi / 2) by ring]
    exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (by positivity)
  linarith

/-- Tighter initial-value refinement of `ODE.scalar_fixedTime_tan_bound` when `V 0 ≤ Vmax`. -/
theorem scalar_fixedTime_tan_bound_of_le {V V' : ℝ → ℝ} {M₁ M₂ α Vmax : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hV_ineq : ∀ t ≥ 0, 0 < V t →
      V' t ≤ -(M₁ * (V t) ^ (1 - 1 / α) + M₂ * (V t) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) (hV₀ : V 0 ≤ Vmax) :
    let tReach : ℝ := (α / Real.sqrt (M₁ * M₂)) * Real.arctan (Real.sqrt (M₂ / M₁) * Vmax ^ (1 / α))
    tReach < α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) ∧ (∀ t, 0 < t → t ≤ tReach →
      V t ≤ (Real.sqrt (M₁ / M₂) * Real.tan (Real.arctan (Real.sqrt (M₂ / M₁) * Vmax ^ (1 / α)) -
        (Real.sqrt (M₁ * M₂) / α) * t)) ^ α) ∧ (∀ t ≥ tReach, V t = 0) := by
  intro tReach
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hp : 0 < 1 / α := div_pos one_pos hα_pos
  have hcore := scalar_fixedTime_arctan_core hV_cont hV_nonneg
    (fun t ht hVt ↦ ⟨V' t, (hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht), hV_ineq t ht.le hVt⟩)
    hM₁ hM₂ hp
  have hVmax_nn : 0 ≤ Vmax := (hV_nonneg 0 le_rfl).trans hV₀
  let θ₀ : ℝ := Real.arctan (Real.sqrt (M₂ / M₁) * Vmax ^ (1 / α))
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have htReach_nn : 0 ≤ tReach := mul_nonneg (by positivity)
    (Real.arctan_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg hVmax_nn _)))
  have htReach_lt : tReach < α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) := by
    rw [show α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) =
      (α / Real.sqrt (M₁ * M₂)) * (Real.pi / 2) by ring]
    exact mul_lt_mul_of_pos_left hθ₀_lt (by positivity)
  have hF_V0_le : (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) *
      Real.arctan (Real.sqrt (M₂ / M₁) * (V 0) ^ (1 / α)) ≤ tReach := by
    rw [show (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) = α / Real.sqrt (M₁ * M₂) by field_simp]
    exact mul_le_mul_of_nonneg_left (Real.arctan_mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hV_nonneg 0 le_rfl) hV₀ hp.le) (Real.sqrt_nonneg _))) (by positivity)
  have hVtReach_zero : V tReach = 0 := by
    by_contra hne
    have hpos : 0 < V tReach := lt_of_le_of_ne (hV_nonneg tReach htReach_nn) (Ne.symm hne)
    have hF_le := hcore.2.1 tReach htReach_nn hpos; dsimp only at hF_le
    have hF_pos : 0 < (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) *
        Real.arctan (Real.sqrt (M₂ / M₁) * (V tReach) ^ (1 / α)) :=
      mul_pos (by positivity) (Real.arctan_pos.mpr
        (mul_pos (Real.sqrt_pos.mpr (div_pos hM₂ hM₁)) (rpow_pos_of_pos hpos _)))
    linarith
  refine ⟨htReach_lt, fun t ht_pos ht_le ↦ ?_,
    eq_zero_of_eq_zero_of_antitoneOn hV_nonneg hcore.1 htReach_nn hVtReach_zero⟩
  rcases eq_or_lt_of_le ht_le with rfl | ht_lt
  · have harg : Real.arctan (Real.sqrt (M₂ / M₁) * Vmax ^ (1 / α)) -
        (Real.sqrt (M₁ * M₂) / α) * tReach = 0 := by dsimp only [tReach]; field_simp; ring
    rw [hVtReach_zero, harg, Real.tan_zero, mul_zero]; exact rpow_nonneg le_rfl _
  · let ω : ℝ := Real.sqrt (M₁ * M₂) / α
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα_pos
    have hω_prod : ω * tReach = θ₀ := by dsimp only [ω, tReach, θ₀]; field_simp
    refine tan_envelope_of_barrier_le hM₁ hM₂ hα_pos (hV_nonneg t ht_pos.le)
      (by linarith [mul_lt_mul_of_pos_left ht_lt hω_pos]) (by linarith [mul_pos hω_pos ht_pos])
      (by change ω * (tReach - t) = θ₀ - ω * t; rw [mul_sub, hω_prod])
      (fun hVt_pos ↦ by have hF_le := hcore.2.1 t ht_pos.le hVt_pos; dsimp only at hF_le; linarith)

private lemma hasDerivAt_log_power_barrier {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 0)
    {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + (b / a) * x ^ q) / (b * q))
      (1 / (a * ξ ^ (1 - q) + b * ξ)) ξ := by
  have harg : 0 < 1 + (b / a) * ξ ^ q :=
    add_pos one_pos (mul_pos (div_pos hb ha) (rpow_pos_of_pos hξ _))
  have hpow : HasDerivAt (fun x : ℝ ↦ 1 + (b / a) * x ^ q) ((b / a) * (q * ξ ^ (q - 1))) ξ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).const_mul (b / a)).const_add 1
  refine ((hpow.log harg.ne').div_const (b * q)).congr_deriv ?_
  have hscale : 0 < a * ξ ^ (1 - q) := mul_pos ha (rpow_pos_of_pos hξ _)
  have htop : ((b / a) * (q * ξ ^ (q - 1)) / (1 + (b / a) * ξ ^ q)) / (b * q) =
      (ξ ^ (q - 1) / a) / (1 + (b / a) * ξ ^ q) := by field_simp
  have hnum : (ξ ^ (q - 1) / a) * (a * ξ ^ (1 - q)) = 1 := by
    calc (ξ ^ (q - 1) / a) * (a * ξ ^ (1 - q))
      _ = (a / a) * (ξ ^ (q - 1) * ξ ^ (1 - q)) := by ring
      _ = 1 := by rw [div_self ha.ne', ← Real.rpow_add hξ,
        show (q - 1) + (1 - q) = 0 by ring, Real.rpow_zero, one_mul]
  have hden : (1 + (b / a) * ξ ^ q) * (a * ξ ^ (1 - q)) = a * ξ ^ (1 - q) + b * ξ := by
    calc (1 + (b / a) * ξ ^ q) * (a * ξ ^ (1 - q))
      _ = a * ξ ^ (1 - q) + b * ((a / a) * (ξ ^ q * ξ ^ (1 - q))) := by ring
      _ = a * ξ ^ (1 - q) + b * ξ := by
        rw [div_self ha.ne', ← Real.rpow_add hξ, add_sub_cancel, Real.rpow_one, one_mul]
  rw [htop, ← mul_div_mul_right _ _ hscale.ne', hnum, hden]

private lemma log_barrier_comp {V : ℝ → ℝ} {a b c q scale : ℝ} {s t : ℝ} (hst : s ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 0) (hc : 0 < c) (hscale : 0 < scale)
    (hV_cont : ContinuousOn V (Ici 0)) (hV_pos : ∀ u ∈ Icc s t, 0 < V u) (hs0 : 0 ≤ s)
    (hV_deriv : ∀ u ∈ Ioo s t, ∃ d : ℝ, HasDerivAt V d u ∧
      d ≤ -(c / scale) * (a * (V u) ^ (1 - q) + b * V u)) :
    (scale / c) * (Real.log (1 + (b / a) * (V t) ^ q) / (b * q)) ≤
      (scale / c) * (Real.log (1 + (b / a) * (V s) ^ q) / (b * q)) - (t - s) := by
  let F : ℝ → ℝ := fun ξ ↦ (scale / c) * (Real.log (1 + (b / a) * ξ ^ q) / (b * q))
  let F' : ℝ → ℝ := fun ξ ↦ (scale / c) / (a * ξ ^ (1 - q) + b * ξ)
  have hF_cont : ContinuousOn F (Ioi 0) :=
    continuousOn_const.mul ((ContinuousOn.log (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))))
      (fun ξ (hξ : 0 < ξ) ↦
        (add_pos one_pos (mul_pos (div_pos hb ha) (rpow_pos_of_pos hξ _))).ne')).div_const _)
  have hF_deriv : ∀ ξ ∈ Ioi 0, HasDerivAt F (F' ξ) ξ := fun ξ (hξ : 0 < ξ) ↦
    ((hasDerivAt_log_power_barrier ha hb hq hξ).const_mul (scale / c)).congr_deriv
      (by dsimp only [F']; ring)
  refine barrier_comp_of_deriv_le hst (hV_cont.mono fun _ (hx : _ ∈ Icc s t) ↦ hs0.trans hx.1)
    hV_pos (fun u hu ↦ ?_) hF_cont hF_deriv
  have hVu : 0 < V u := hV_pos u (Ioo_subset_Icc_self hu); obtain ⟨d, hd, hle⟩ := hV_deriv u hu
  have hF'_pos : 0 < F' (V u) := div_pos (div_pos hscale hc)
    (add_pos (mul_pos ha (rpow_pos_of_pos hVu _)) (mul_pos hb hVu))
  refine ⟨d, hd, ?_⟩
  calc F' (V u) * d ≤ F' (V u) * (-(c / scale) * (a * (V u) ^ (1 - q) + b * V u)) :=
      mul_le_mul_of_nonneg_left hle hF'_pos.le
    _ = -1 := by dsimp only [F']; field_simp

private lemma scalar_predefinedTime_core {V : ℝ → ℝ} {a₁ a₂ a₃ k₁ k₂ Kp Tp : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t > 0, 0 < V t →
      ∃ d : ℝ, HasDerivAt V d t ∧
        d ≤ -(Kp / Tp) * (a₁ * (V t) ^ k₁ + a₂ * (V t) ^ k₂ + a₃ * V t))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hk₁_lt : k₁ < 1) (hk₂_gt : 1 < k₂) (hTp : 0 < Tp)
    (hKp : Kp = (1 / (a₃ * (1 - k₁))) * Real.log (1 + a₃ / a₁) +
      (1 / (a₃ * (k₂ - 1))) * Real.log (1 + a₃ / a₂)) :
    ∀ t ≥ Tp, V t = 0 := by
  have hlog₁_pos : 0 < Real.log (1 + a₃ / a₁) := Real.log_pos (by linarith [div_pos ha₃ ha₁])
  have hlog₂_pos : 0 < Real.log (1 + a₃ / a₂) := Real.log_pos (by linarith [div_pos ha₃ ha₂])
  have hKp_pos : 0 < Kp := by rw [hKp]; positivity
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_pos_hasDerivAt_nonpos hV_cont hV_nonneg fun t ht hVt ↦ by
      obtain ⟨d, hd, hle⟩ := hV_deriv t ht hVt
      have hkp_nn : 0 ≤ Kp / Tp := (div_pos hKp_pos hTp).le
      have hsum : 0 ≤ a₁ * (V t) ^ k₁ + a₂ * (V t) ^ k₂ + a₃ * V t := by positivity
      exact ⟨d, hd, hle.trans (by nlinarith)⟩
  let T₂ : ℝ := (Tp / Kp) * (Real.log (1 + a₃ / a₂) / (a₃ * (k₂ - 1)))
  let T₁ : ℝ := (Tp / Kp) * (Real.log (1 + a₃ / a₁) / (a₃ * (1 - k₁)))
  have hT₂_pos : 0 < T₂ :=
    mul_pos (div_pos hTp hKp_pos) (div_pos hlog₂_pos (mul_pos ha₃ (sub_pos.mpr hk₂_gt)))
  have hT₁_pos : 0 < T₁ :=
    mul_pos (div_pos hTp hKp_pos) (div_pos hlog₁_pos (mul_pos ha₃ (sub_pos.mpr hk₁_lt)))
  have hT_sum : T₂ + T₁ = Tp := by
    dsimp only [T₂, T₁]
    rw [← mul_add, show Real.log (1 + a₃ / a₂) / (a₃ * (k₂ - 1)) +
      Real.log (1 + a₃ / a₁) / (a₃ * (1 - k₁)) = Kp by rw [hKp]; ring,
      div_mul_cancel₀ _ hKp_pos.ne']
  have hVT₂_le_one : V T₂ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hV_pos_Icc : ∀ t ∈ Icc 0 T₂, 0 < V t := fun t ht ↦ lt_of_lt_of_le
      (zero_lt_one.trans hgt) (hV_anti (mem_Ici.mpr ht.1) (mem_Ici.mpr hT₂_pos.le) ht.2)
    have hcomp := log_barrier_comp (q := 1 - k₂) hT₂_pos.le ha₂ ha₃ (sub_ne_zero.mpr hk₂_gt.ne)
      hKp_pos hTp hV_cont hV_pos_Icc le_rfl fun u hu ↦ by
        have hVu : 0 < V u := hV_pos_Icc u (Ioo_subset_Icc_self hu)
        obtain ⟨d, hd, hle⟩ := hV_deriv u hu.1 hVu
        have hkp_nn : 0 ≤ Kp / Tp := (div_pos hKp_pos hTp).le
        have ha₁_nn : 0 ≤ a₁ * (V u) ^ k₁ := by positivity
        rw [show 1 - (1 - k₂) = k₂ by ring]; exact ⟨d, hd, hle.trans (by nlinarith)⟩
    have hVT₂_rpow : (V T₂) ^ (1 - k₂) < 1 := by
      simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hgt (sub_neg.mpr hk₂_gt)
    have hlog_lt : Real.log (1 + (a₃ / a₂) * (V T₂) ^ (1 - k₂)) < Real.log (1 + a₃ / a₂) :=
      Real.log_lt_log (by have := rpow_pos_of_pos (zero_lt_one.trans hgt) (1 - k₂); positivity)
        (by linarith [mul_lt_mul_of_pos_left hVT₂_rpow (div_pos ha₃ ha₂)])
    have hV0_pos : 0 < V 0 := hV_pos_Icc 0 ⟨le_rfl, hT₂_pos.le⟩
    have hlog_V0_pos : 0 < Real.log (1 + (a₃ / a₂) * (V 0) ^ (1 - k₂)) := Real.log_pos
      (by linarith [mul_pos (div_pos ha₃ ha₂) (rpow_pos_of_pos hV0_pos (1 - k₂))])
    have hneg_rew : ∀ x : ℝ, (Tp / Kp) * (x / (a₃ * (1 - k₂))) =
        -((Tp / Kp) * (x / (a₃ * (k₂ - 1)))) := fun x ↦ by
      rw [show a₃ * (1 - k₂) = -(a₃ * (k₂ - 1)) by ring, div_neg, mul_neg]
    rw [hneg_rew, hneg_rew, sub_zero] at hcomp
    have hb1 := mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right hlog_lt (mul_pos ha₃ (sub_pos.mpr hk₂_gt))) (div_pos hTp hKp_pos)
    have hb2 : 0 < (Tp / Kp) * (Real.log (1 + (a₃ / a₂) * (V 0) ^ (1 - k₂)) / (a₃ * (k₂ - 1))) :=
      by positivity
    linarith
  have hVTp_zero : V (T₂ + T₁) = 0 := by
    by_contra hne
    have hpos : 0 < V (T₂ + T₁) := lt_of_le_of_ne (hV_nonneg _ (by linarith)) (Ne.symm hne)
    have hV_pos_Icc : ∀ t ∈ Icc T₂ (T₂ + T₁), 0 < V t := fun t ht ↦ lt_of_lt_of_le hpos
      (hV_anti (mem_Ici.mpr (by linarith [ht.1])) (mem_Ici.mpr (by linarith)) ht.2)
    have hcomp := log_barrier_comp (q := 1 - k₁) (by linarith : T₂ ≤ T₂ + T₁) ha₁ ha₃
      (sub_ne_zero.mpr hk₁_lt.ne') hKp_pos hTp hV_cont hV_pos_Icc hT₂_pos.le fun u hu ↦ by
        have hVu : 0 < V u := hV_pos_Icc u (Ioo_subset_Icc_self hu)
        obtain ⟨d, hd, hle⟩ := hV_deriv u (by linarith [hu.1]) hVu
        have hkp_nn : 0 ≤ Kp / Tp := (div_pos hKp_pos hTp).le
        have ha₂_nn : 0 ≤ a₂ * (V u) ^ k₂ := by positivity
        rw [show 1 - (1 - k₁) = k₁ by ring]; exact ⟨d, hd, hle.trans (by nlinarith)⟩
    have hlog_pos : 0 < Real.log (1 + (a₃ / a₁) * (V (T₂ + T₁)) ^ (1 - k₁)) :=
      Real.log_pos (by linarith [mul_pos (div_pos ha₃ ha₁) (rpow_pos_of_pos hpos (1 - k₁))])
    have hF₁_pos : 0 < (Tp / Kp) *
        (Real.log (1 + (a₃ / a₁) * (V (T₂ + T₁)) ^ (1 - k₁)) / (a₃ * (1 - k₁))) := by positivity
    have hVT₂_pos : 0 < V T₂ := hV_pos_Icc T₂ ⟨le_rfl, by linarith⟩
    have hlog_le : Real.log (1 + (a₃ / a₁) * (V T₂) ^ (1 - k₁)) ≤ Real.log (1 + a₃ / a₁) :=
      Real.log_le_log (by have := rpow_pos_of_pos hVT₂_pos (1 - k₁); positivity) (by
        have hVT₂_rpow : (V T₂) ^ (1 - k₁) ≤ 1 := by
          simpa using Real.rpow_le_rpow hVT₂_pos.le hVT₂_le_one (sub_pos.mpr hk₁_lt).le
        linarith [mul_le_mul_of_nonneg_left hVT₂_rpow (div_pos ha₃ ha₁).le])
    have hF₁_VT₂_le := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le
      (mul_pos ha₃ (sub_pos.mpr hk₁_lt)).le) (div_pos hTp hKp_pos).le
    linarith
  rw [← hT_sum]; exact eq_zero_of_eq_zero_of_antitoneOn hV_nonneg hV_anti (by linarith) hVTp_zero

/-- **Scalar predefined-time comparison theorem (Zheng et al.)**: under three-term dissipation
`V' t ≤ -(Kp / Tp) * (a₁ * (V t) ^ k₁ + a₂ * (V t) ^ k₂ + a₃ * V t)` (`0 < k₁ < 1 < k₂`) with
`Kp = (1 / (a₃ * (1 - k₁))) * log (1 + a₃ / a₁) + (1 / (a₃ * (k₂ - 1))) * log (1 + a₃ / a₂)`,
any nonnegative solution satisfies `V t = 0` for all `t ≥ Tp`. -/
theorem scalar_predefinedTime_le {V V' : ℝ → ℝ} {a₁ a₂ a₃ k₁ k₂ Kp Tp : ℝ}
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hV_ineq : ∀ t ≥ 0, 0 < V t →
      V' t ≤ -(Kp / Tp) * (a₁ * (V t) ^ k₁ + a₂ * (V t) ^ k₂ + a₃ * V t))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hk₁_lt : k₁ < 1)
    (hk₂_gt : 1 < k₂) (hTp : 0 < Tp) (hKp : Kp = (1 / (a₃ * (1 - k₁))) * Real.log (1 + a₃ / a₁) +
      (1 / (a₃ * (k₂ - 1))) * Real.log (1 + a₃ / a₂)) : ∀ t ≥ Tp, V t = 0 :=
  scalar_predefinedTime_core hV_cont hV_nonneg
    (fun t ht hVt ↦ ⟨V' t, (hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht), hV_ineq t ht.le hVt⟩)
    ha₁ ha₂ ha₃ hk₁_lt hk₂_gt hTp hKp

end ScalarComparison

/-! ## 3. Vector-Space Lyapunov Fixed-Time and Predefined-Time Theorems -/

section LyapunovFixedPredefined

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Global Lyapunov stability from a continuous, positive-definite, radially unbounded Lyapunov
function** nonincreasing along global autonomous forward ODE solutions on a proper (e.g.
finite-dimensional) real inner product space. -/
theorem globalLyapunovStable_of_radiallyUnbounded_nonincreasing [ProperSpace H] {f : H → H}
    {zStar : H} {Ξ : H → ℝ} (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_noninc : ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∀ t ≥ 0, Ξ (z t) ≤ Ξ (z 0)) :
    IsGlobalLyapunovStable f zStar := by
  intro ε hε; obtain ⟨r, _, hrad⟩ := hΞ_rad 1
  let K : Set H := closedBall zStar (max ε r) ∩ (ball zStar ε)ᶜ
  have hK : IsCompact K :=
    (isCompact_closedBall zStar (max ε r)).inter_right isOpen_ball.isClosed_compl
  obtain ⟨m, hm_pos, hm_lo⟩ : ∃ m > 0, ∀ z : H, ε ≤ ‖z - zStar‖ → m ≤ Ξ z := by
    by_cases hne : K.Nonempty
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hΞ_cont.continuousOn
      refine ⟨min 1 (Ξ w), lt_min one_pos (hΞ_pos w fun h ↦ hw.2 (h ▸ mem_ball_self hε)),
        fun z hz ↦ ?_⟩
      by_cases hle : ‖z - zStar‖ ≤ max ε r
      · exact (min_le_right _ _).trans (hmin ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),
          fun hb ↦ not_lt.mpr hz (by rwa [mem_ball, dist_eq_norm] at hb)⟩)
      · exact (min_le_left _ _).trans (hrad z ((le_max_right ε r).trans (not_le.mp hle).le))
    · rw [not_nonempty_iff_eq_empty] at hne; refine ⟨1, one_pos, fun z hz ↦ ?_⟩
      have hnot : ¬ (‖z - zStar‖ ≤ max ε r) := fun hle ↦ (hne ▸ notMem_empty z)
        ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),
          fun hb ↦ not_lt.mpr hz (by rwa [mem_ball, dist_eq_norm] at hb)⟩
      exact hrad z ((le_max_right ε r).trans (not_le.mp hnot).le)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΞ_cont.continuousAt m hm_pos
  refine ⟨δ, hδ_pos, fun z hz hz0 t ht ↦ ?_⟩
  have hlt : Ξ (z t) < m := (hΞ_noninc z hz t ht).trans_lt (by
    have hd : dist (Ξ (z 0)) (Ξ zStar) < m := hδ (by rwa [dist_eq_norm])
    rw [hΞ_zero, Real.dist_eq, sub_zero] at hd; exact (le_abs_self (Ξ (z 0))).trans_lt hd)
  by_contra hge; linarith [hm_lo (z t) (not_lt.mp hge)]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma lyapunov_comp_nonneg {zStar : H} {Ξ : H → ℝ} (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z) (z : H) : 0 ≤ Ξ z := by
  classical
  exact if h : z = zStar then by rw [h, hΞ_zero] else (hΞ_pos z h).le

private lemma lyapunov_comp_hasDerivAt {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ}
    (hΞ_zero : Ξ zStar = 0) (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z)
    {z : ℝ → H} (hz : IsGlobalAutoODESol f z) {t : ℝ} (ht : 0 < t) (hVt : 0 < Ξ (z t)) :
    z t ≠ zStar ∧ HasDerivAt (fun s ↦ Ξ (z s)) (Ξ' (z t) (f (z t))) t := by
  have hne : z t ≠ zStar := fun h ↦ by rw [h, hΞ_zero] at hVt; exact lt_irrefl 0 hVt
  exact ⟨hne, (hΞ_deriv (z t) hne).comp_hasDerivAt t (hz.hasDerivAt_of_pos ht)⟩

private lemma lyapunov_noninc_of_deriv_nonpos {f : H → H} {zStar : H}
    {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z) (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z)
    (hnonpos : ∀ z ≠ zStar, Ξ' z (f z) ≤ 0) :
    ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∀ t ≥ 0, Ξ (z t) ≤ Ξ (z 0) := fun z hz t ht ↦
  (antitoneOn_of_pos_hasDerivAt_nonpos (hΞ_cont.comp_continuousOn hz.1)
    (fun s _ ↦ lyapunov_comp_nonneg hΞ_zero hΞ_pos (z s)) fun s hs hVs ↦ by
      obtain ⟨hne, hd⟩ := lyapunov_comp_hasDerivAt hΞ_zero hΞ_deriv hz hs hVs
      exact ⟨Ξ' (z s) (f (z s)), hd, hnonpos (z s) hne⟩)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

private lemma lyapunov_fixedTime_of_scalar [ProperSpace H] {f : H → H} {zStar : H} {Ξ : H → ℝ}
    {Ξ' : H → H →L[ℝ] ℝ} {Tmax : ℝ} (hf_eq : IsEquilibriumPt f zStar) (hΞ_cont : Continuous Ξ)
    (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z) (hnonpos : ∀ z ≠ zStar, Ξ' z (f z) ≤ 0)
    (hT : 0 ≤ Tmax) (hscalar : ∀ V : ℝ → ℝ, ContinuousOn V (Ici 0) → (∀ t ≥ 0, 0 ≤ V t) →
      (∀ t > 0, 0 < V t → ∃ d : ℝ, HasDerivAt V d t ∧
        ∃ z : H, z ≠ zStar ∧ V t = Ξ z ∧ d = Ξ' z (f z)) →
      ∀ t ≥ Tmax, V t = 0) :
    IsGloballyFixedTimeStableWithin f zStar Tmax := by
  refine ⟨hf_eq, globalLyapunovStable_of_radiallyUnbounded_nonincreasing hΞ_cont hΞ_zero hΞ_pos
    hΞ_rad (lyapunov_noninc_of_deriv_nonpos hΞ_cont hΞ_zero hΞ_pos hΞ_deriv hnonpos), hT,
    fun z hz t ht ↦ ?_⟩
  have hV0 := hscalar (fun s ↦ Ξ (z s)) (hΞ_cont.comp_continuousOn hz.1)
    (fun s _ ↦ lyapunov_comp_nonneg hΞ_zero hΞ_pos (z s))
    (fun s hs hVs ↦ let ⟨hne, hd⟩ := lyapunov_comp_hasDerivAt hΞ_zero hΞ_deriv hz hs hVs
      ⟨Ξ' (z s) (f (z s)), hd, z s, hne, rfl, rfl⟩) t ht
  by_contra hne; exact absurd hV0 (ne_of_gt (hΞ_pos (z t) hne))

/-- **Polyakov's global fixed-time Lyapunov stability theorem**: if `f zStar = 0` and `Ξ : H → ℝ`
is continuous, positive definite, radially unbounded, Fréchet differentiable on `H \ {zStar}`, and
satisfies `Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ k₁ + M₂ * (Ξ z) ^ k₂)` (`0 < M₁, M₂`, `k₁ < 1 < k₂`)
for all `z ≠ zStar`, then `f` is globally fixed-time stable at `zStar` with settling-time bound
`1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1))`. -/
theorem polyakov_fixedTime_stability [ProperSpace H]
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {M₁ M₂ k₁ k₂ : ℝ}
    (hf_eq : IsEquilibriumPt f zStar) (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z)
    (hΞ_ineq : ∀ z ≠ zStar, Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ k₁ + M₂ * (Ξ z) ^ k₂))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hk₁_lt : k₁ < 1) (hk₂_gt : 1 < k₂) :
    IsGloballyFixedTimeStableWithin f zStar (1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1))) :=
  lyapunov_fixedTime_of_scalar hf_eq hΞ_cont hΞ_zero hΞ_pos hΞ_rad hΞ_deriv
    (fun z hz ↦ by
      have := (hΞ_pos z hz).le
      linarith [hΞ_ineq z hz, show 0 ≤ M₁ * (Ξ z) ^ k₁ + M₂ * (Ξ z) ^ k₂ by positivity])
    (add_pos (div_pos one_pos (mul_pos hM₁ (sub_pos.mpr hk₁_lt)))
      (div_pos one_pos (mul_pos hM₂ (sub_pos.mpr hk₂_gt)))).le
    fun _ hVc hVnn hVd ↦ scalar_fixedTime_add_core hVc hVnn
      (fun t ht hVt ↦ let ⟨d, hd, z, hne, hVeq, hdeq⟩ := hVd t ht hVt
        ⟨d, hd, hdeq ▸ hVeq ▸ hΞ_ineq z hne⟩) hM₁ hM₂ hk₁_lt hk₂_gt

/-- `C¹` corollary of `ODE.polyakov_fixedTime_stability` when `Ξ` is Fréchet differentiable
everywhere on `H`. -/
theorem polyakov_fixedTime_stability_of_hasFDerivAt [ProperSpace H]
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {M₁ M₂ k₁ k₂ : ℝ}
    (hf_eq : IsEquilibriumPt f zStar) (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z, HasFDerivAt Ξ (Ξ' z) z)
    (hΞ_ineq : ∀ z ≠ zStar, Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ k₁ + M₂ * (Ξ z) ^ k₂))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hk₁_lt : k₁ < 1) (hk₂_gt : 1 < k₂) :
    IsGloballyFixedTimeStableWithin f zStar (1 / (M₁ * (1 - k₁)) + 1 / (M₂ * (k₂ - 1))) :=
  polyakov_fixedTime_stability hf_eq (continuous_iff_continuousAt.mpr fun z ↦
    (hΞ_deriv z).continuousAt) hΞ_zero hΞ_pos hΞ_rad (fun z _ ↦ hΞ_deriv z)
    hΞ_ineq hM₁ hM₂ hk₁_lt hk₂_gt

/-- **Polyakov's refined global fixed-time Lyapunov stability theorem (`π`-bound)**: under
two-term power dissipation with exponents `1 - 1 / (2 * α)` and `1 + 1 / (2 * α)` (`1 < α`),
`f` is globally fixed-time stable at `zStar` with settling-time bound
`Real.pi * α / Real.sqrt (M₁ * M₂)`. -/
theorem polyakov_fixedTime_stability_refined [ProperSpace H]
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {M₁ M₂ α : ℝ}
    (hf_eq : IsEquilibriumPt f zStar) (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z) (hΞ_ineq : ∀ z ≠ zStar,
      Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ (1 - 1 / (2 * α)) + M₂ * (Ξ z) ^ (1 + 1 / (2 * α))))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) :
    IsGloballyFixedTimeStableWithin f zStar (Real.pi * α / Real.sqrt (M₁ * M₂)) := by
  have hp : 0 < 1 / (2 * α) := div_pos one_pos (by linarith)
  have hT : Real.pi / (2 * (1 / (2 * α)) * Real.sqrt (M₁ * M₂)) =
      Real.pi * α / Real.sqrt (M₁ * M₂) := by have hα_ne : α ≠ 0 := by linarith
                                              field_simp
  refine lyapunov_fixedTime_of_scalar hf_eq hΞ_cont hΞ_zero hΞ_pos hΞ_rad hΞ_deriv
    (fun z hz ↦ by
      have := (hΞ_pos z hz).le
      have hsum : 0 ≤ M₁ * (Ξ z) ^ (1 - 1 / (2 * α)) + M₂ * (Ξ z) ^ (1 + 1 / (2 * α)) := by
        positivity
      linarith [hΞ_ineq z hz])
    (div_pos (mul_pos Real.pi_pos (by linarith)) (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂))).le
    fun _ hVc hVnn hVd t ht ↦ (scalar_fixedTime_arctan_core hVc hVnn
      (fun s hs hVs ↦ let ⟨d, hd, z, hne, hVeq, hdeq⟩ := hVd s hs hVs
        ⟨d, hd, hdeq ▸ hVeq ▸ hΞ_ineq z hne⟩) hM₁ hM₂ hp).2.2 t (hT ▸ ht)

/-- `C¹` corollary of `ODE.polyakov_fixedTime_stability_refined` when `Ξ` is Fréchet
differentiable everywhere on `H`. -/
theorem polyakov_fixedTime_stability_refined_of_hasFDerivAt [ProperSpace H]
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {M₁ M₂ α : ℝ}
    (hf_eq : IsEquilibriumPt f zStar) (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z, HasFDerivAt Ξ (Ξ' z) z)
    (hΞ_ineq : ∀ z ≠ zStar,
      Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ (1 - 1 / (2 * α)) + M₂ * (Ξ z) ^ (1 + 1 / (2 * α))))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) :
    IsGloballyFixedTimeStableWithin f zStar (Real.pi * α / Real.sqrt (M₁ * M₂)) :=
  polyakov_fixedTime_stability_refined hf_eq (continuous_iff_continuousAt.mpr fun z ↦
    (hΞ_deriv z).continuousAt) hΞ_zero hΞ_pos hΞ_rad (fun z _ ↦ hΞ_deriv z) hΞ_ineq hM₁ hM₂ hα

/-- Finite-time settling at `zStar` for all `t ≥ Tp` under Zheng et al.'s three-term Lyapunov
dissipation inequality (without requiring properness or radial unboundedness). -/
theorem zheng_predefinedTime_eq_of_ge
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {a₁ a₂ a₃ k₁ k₂ Kp Tp : ℝ}
    (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z) (hΞ_ineq : ∀ z ≠ zStar,
      Ξ' z (f z) ≤ -(Kp / Tp) * (a₁ * (Ξ z) ^ k₁ + a₂ * (Ξ z) ^ k₂ + a₃ * Ξ z))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hk₁_lt : k₁ < 1)
    (hk₂_gt : 1 < k₂) (hTp : 0 < Tp) (hKp : Kp = (1 / (a₃ * (1 - k₁))) * Real.log (1 + a₃ / a₁) +
      (1 / (a₃ * (k₂ - 1))) * Real.log (1 + a₃ / a₂)) :
    ∀ z : ℝ → H, IsGlobalAutoODESol f z → ∀ t ≥ Tp, z t = zStar := by
  intro z hz t ht
  have hV0 := scalar_predefinedTime_core (hΞ_cont.comp_continuousOn hz.1)
    (fun s _ ↦ lyapunov_comp_nonneg hΞ_zero hΞ_pos (z s))
    (fun s hs hVs ↦ let ⟨hne, hd⟩ := lyapunov_comp_hasDerivAt hΞ_zero hΞ_deriv hz hs hVs
      ⟨Ξ' (z s) (f (z s)), hd, hΞ_ineq (z s) hne⟩) ha₁ ha₂ ha₃ hk₁_lt hk₂_gt hTp hKp t ht
  by_contra hne; exact absurd hV0 (ne_of_gt (hΞ_pos (z t) hne))

/-- **Zheng et al.'s predefined-time Lyapunov stability theorem**: under three-term Lyapunov
dissipation with gain `Kp / Tp`, `f` is globally fixed-time stable at `zStar` with settling-time
bound `Tp`. -/
theorem zheng_predefinedTime_stability [ProperSpace H]
    {f : H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} {a₁ a₂ a₃ k₁ k₂ Kp Tp : ℝ}
    (hf_eq : IsEquilibriumPt f zStar) (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z) (hΞ_ineq : ∀ z ≠ zStar,
      Ξ' z (f z) ≤ -(Kp / Tp) * (a₁ * (Ξ z) ^ k₁ + a₂ * (Ξ z) ^ k₂ + a₃ * Ξ z))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hk₁_pos : 0 < k₁) (hk₁_lt : k₁ < 1)
    (hk₂_gt : 1 < k₂) (hTp : 0 < Tp) (hKp : Kp = (1 / (a₃ * (1 - k₁))) * Real.log (1 + a₃ / a₁) +
      (1 / (a₃ * (k₂ - 1))) * Real.log (1 + a₃ / a₂)) :
    IsGloballyFixedTimeStableWithin f zStar Tp := by
  have hlog₁_pos : 0 < Real.log (1 + a₃ / a₁) := Real.log_pos (by linarith [div_pos ha₃ ha₁])
  have hlog₂_pos : 0 < Real.log (1 + a₃ / a₂) := Real.log_pos (by linarith [div_pos ha₃ ha₂])
  have hKp_pos : 0 < Kp := by rw [hKp]; positivity
  refine lyapunov_fixedTime_of_scalar hf_eq hΞ_cont hΞ_zero hΞ_pos hΞ_rad hΞ_deriv
    (fun z hz ↦ by
      have := (hΞ_pos z hz).le
      have hsum : 0 ≤ a₁ * (Ξ z) ^ k₁ + a₂ * (Ξ z) ^ k₂ + a₃ * Ξ z := by positivity
      have hkp : 0 ≤ Kp / Tp := (div_pos hKp_pos hTp).le
      exact (hΞ_ineq z hz).trans (by nlinarith))
    hTp.le fun _ hVc hVnn hVd ↦ scalar_predefinedTime_core hVc hVnn
      (fun t ht hVt ↦ let ⟨d, hd, z, hne, hVeq, hdeq⟩ := hVd t ht hVt
        ⟨d, hd, hdeq ▸ hVeq ▸ hΞ_ineq z hne⟩) ha₁ ha₂ ha₃ hk₁_lt hk₂_gt hTp hKp

/-- Parameterized family formulation of Zheng et al.'s predefined-time stability theorem yielding
`ODE.IsPredefinedTimeStable gain f zStar`. -/
theorem isPredefinedTimeStable_zheng [ProperSpace H]
    {gain : ℝ → ℝ} {f : ℝ → H → H} {zStar : H} {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ}
    {a₁ a₂ a₃ k₁ k₂ Kp : ℝ} (hf_eq : ∀ Tp > 0, IsEquilibriumPt (f (gain Tp)) zStar)
    (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z ≠ zStar, HasFDerivAt Ξ (Ξ' z) z) (hΞ_ineq : ∀ Tp > 0, ∀ z ≠ zStar,
      Ξ' z (f (gain Tp) z) ≤ -(Kp / Tp) * (a₁ * (Ξ z) ^ k₁ + a₂ * (Ξ z) ^ k₂ + a₃ * Ξ z))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hk₁_pos : 0 < k₁) (hk₁_lt : k₁ < 1)
    (hk₂_gt : 1 < k₂) (hKp : Kp = (1 / (a₃ * (1 - k₁))) * Real.log (1 + a₃ / a₁) +
      (1 / (a₃ * (k₂ - 1))) * Real.log (1 + a₃ / a₂)) :
    IsPredefinedTimeStable gain f zStar :=
  fun Tp hTp ↦ zheng_predefinedTime_stability (hf_eq Tp hTp) hΞ_cont hΞ_zero hΞ_pos hΞ_rad
    hΞ_deriv (hΞ_ineq Tp hTp) ha₁ ha₂ ha₃ hk₁_pos hk₁_lt hk₂_gt hTp hKp

end LyapunovFixedPredefined

/-! ## 4. Global Existence and Uniqueness for Continuous Dissipative Vector Fields -/

section GlobalWellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_le_of_dissipative_on_Icc {f : H → H} {zStar : H}
    (hf_diss : ∀ z : H, ⟪z - zStar, f z⟫ ≤ 0) {a b : ℝ} {z : ℝ → H}
    (hz_cont : ContinuousOn z (Icc a b)) (hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (f (z t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖z t - zStar‖ ≤ ‖z a - zStar‖ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact le_rfl
  · let φ : ℝ → ℝ := fun s ↦ ‖z s - zStar‖ ^ 2
    have hφ_cont : ContinuousOn φ (Icc a t) := (continuous_norm.comp_continuousOn
      ((hz_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)).pow 2
    have hφ_deriv : ∀ s ∈ Ioo a t, HasDerivAt φ (2 * ⟪z s - zStar, f (z s)⟫) s := fun s hs ↦ by
      have hinner := ((hz_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).sub_const zStar).inner ℝ
        ((hz_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).sub_const zStar)
      rw [show (fun u ↦ ⟪z u - zStar, z u - zStar⟫) = φ from
        funext fun u ↦ real_inner_self_eq_norm_sq (z u - zStar)] at hinner
      exact hinner.congr_deriv (by rw [real_inner_comm (f (z s)) (z s - zStar), two_mul])
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun s ↦ 2 * ⟪z s - zStar, f (z s)⟫) hat hφ_cont hφ_deriv
    have hta_pos : 0 < t - a := sub_pos.mpr hat
    have hφ_le : φ t ≤ φ a := by
      rw [← sub_nonpos, ← div_mul_cancel₀ (φ t - φ a) hta_pos.ne', ← hslope]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hf_diss (z c)]) hta_pos.le
    simpa [φ, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hφ_le

private lemma glue_globalAutoODESol {f : H → H} {δ : ℝ} (hδ_pos : 0 < δ)
    (seg : ℕ → ℝ → H) (hseg_glue : ∀ n, seg (n + 1) 0 = seg n δ)
    (hseg_deriv : ∀ n, ∀ s ∈ Icc 0 δ, HasDerivWithinAt (seg n) (f (seg n s)) (Icc 0 δ) s) :
    ∃ z : ℝ → H, IsGlobalAutoODESol f z ∧ z 0 = seg 0 0 := by
  let z : ℝ → H := fun t ↦ seg ⌊t / δ⌋₊ (t - (⌊t / δ⌋₊ : ℝ) * δ)
  have hz_on_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      z t = seg n (t - (n : ℝ) * δ) := fun n t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(((n + 1 : ℕ) : ℝ) * δ) / δ⌋₊ = n + 1 := by
        rw [mul_div_cancel_right₀ _ hδ_pos.ne']; exact Nat.floor_natCast (n + 1)
      simp only [z, hfl, sub_self, hseg_glue,
        show (((n + 1 : ℕ) : ℝ) * δ) - (n : ℝ) * δ = δ by push_cast; ring]
    · have hdiv_lo : (n : ℝ) ≤ t / δ := (le_div_iff₀ hδ_pos).mpr ht.1
      simp only [z, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hdiv_lo)).mpr
        ⟨hdiv_lo, by simpa using (div_lt_iff₀ hδ_pos).mpr hlt⟩]
  have hz_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt z (f (z t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := fun n t ht ↦ by
    have hs : t - (n : ℝ) * δ ∈ Icc 0 δ :=
      ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
    have hcomp : HasDerivWithinAt (fun r ↦ seg n (r - (n : ℝ) * δ))
        (f (seg n (t - (n : ℝ) * δ))) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
      simpa only [Function.comp_def, one_smul] using
        (hseg_deriv n (t - (n : ℝ) * δ) hs).scomp t
          ((hasDerivAt_id' t).sub_const ((n : ℝ) * δ)).hasDerivWithinAt
          (fun r (hr : r ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) ↦
            (⟨by linarith [hr.1], by push_cast at hr; linarith [hr.2]⟩ : r - (n : ℝ) * δ ∈ Icc 0 δ))
    rw [hz_on_Icc n t ht]; exact hcomp.congr (fun r hr ↦ hz_on_Icc n r hr) (hz_on_Icc n t ht)
  have hz_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt z (f (z t)) (Ici 0) t := fun t ht ↦ by
    let n : ℕ := ⌊t / δ⌋₊
    have ht_lt_hi : t < (((n + 1 : ℕ) : ℝ) * δ) :=
      (div_lt_iff₀ hδ_pos).mp (by simpa using Nat.lt_floor_add_one (t / δ))
    have ht_Icc : t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) :=
      ⟨(le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht hδ_pos.le)), ht_lt_hi.le⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · exact (hz_deriv_Icc 0 0 ⟨by simp, by simp [hδ_pos.le]⟩).mono_of_mem_nhdsWithin (by
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ_pos))
          fun r hr ↦ ⟨hr.1, hr.2.le⟩)
    · rcases eq_or_lt_of_le ht_Icc.1 with hEq | hgt
      · have hn_pos : 0 < n := by
          by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, Nat.cast_zero, zero_mul] at hEq; linarith
        let m : ℕ := n - 1; have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
        have hleft : HasDerivWithinAt z (f (z t)) (Iic t) t := by
          have ht_m : t ∈ Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) := by
            rw [hm_succ]; exact ⟨by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1)], hEq.ge⟩
          have hmlt : (m : ℝ) * δ < t := by
            rw [← hEq]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hδ_pos
          exact (hz_deriv_Icc m t ht_m).mono_of_mem_nhdsWithin (by
            rw [hm_succ, hEq]
            exact mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hmlt))
              fun r hr ↦ ⟨hr.2.le, hr.1⟩)
        have hright : HasDerivWithinAt z (f (z t)) (Ici t) t :=
          (hz_deriv_Icc n t ht_Icc).mono_of_mem_nhdsWithin (mem_of_superset
            (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht_lt_hi))
            fun r hr ↦ ⟨ht_Icc.1.trans hr.1, hr.2.le⟩)
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; exact hunion.hasDerivWithinAt
      · exact ((hz_deriv_Icc n t ht_Icc).hasDerivAt (Icc_mem_nhds hgt ht_lt_hi)).hasDerivWithinAt
  exact ⟨z, ⟨fun t ht ↦ (hz_deriv_Ici t ht).continuousWithinAt, hz_deriv_Ici⟩,
    by simpa using hz_on_Icc 0 0 ⟨by simp, by simp [hδ_pos.le]⟩⟩

/-- **Global forward existence for continuous dissipative vector fields** on a proper (in
particular finite-dimensional) real inner product space: if `f : H → H` is continuous on `H` and
dissipative at `zStar` (`⟪z - zStar, f z⟫ ≤ 0` for all `z`), then every initial state `z₀ : H`
admits a global autonomous forward ODE solution `z` on `Set.Ici 0` with `z 0 = z₀`. -/
theorem exists_globalAutoODESol_of_continuous_dissipative [ProperSpace H]
    {f : H → H} {zStar : H} (hf_cont : Continuous f)
    (hf_diss : ∀ z : H, ⟪z - zStar, f z⟫ ≤ 0) (z₀ : H) :
    ∃ z : ℝ → H, IsGlobalAutoODESol f z ∧ z 0 = z₀ := by
  let R : ℝ := ‖z₀ - zStar‖
  obtain ⟨M, hM⟩ := (isCompact_closedBall zStar (R + 1)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  let M' : ℝ := max M 0; have hM'_nn : 0 ≤ M' := le_max_right M 0
  let δ : ℝ := 1 / (M' + 1); have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
  have hmul : M' * max (δ - 0) (0 - 0) ≤ 1 := by
    rw [sub_zero, sub_zero, max_eq_left hδ_pos.le]
    dsimp only [δ]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have mkSeg : ∀ x : H, ‖x - zStar‖ ≤ R →
      ∃ α : ℝ → H, Continuous α ∧ α 0 = x ∧ (∀ s ∈ Icc 0 δ, ‖α s - zStar‖ ≤ R) ∧
        ∀ s ∈ Icc 0 δ, HasDerivWithinAt α (f (α s)) (Icc 0 δ) s := fun x hx ↦ by
    have hsub : closedBall x 1 ⊆ closedBall zStar (R + 1) := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      calc ‖y - zStar‖ = ‖(y - x) + (x - zStar)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - zStar‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
    obtain ⟨α, hα_cont, hα0, _, hα_deriv⟩ :=
      exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        (f := fun _ : ℝ ↦ f) (tmin := 0) (tmax := δ) (t₀ := 0) (a := 1) (L := M') (x₀ := x)
        ⟨le_rfl, hδ_pos.le⟩ zero_le_one hM'_nn hmul (hf_cont.comp_continuousOn continuousOn_snd)
        fun _ _ y hy ↦ (hM y (hsub hy)).trans (le_max_left M 0)
    refine ⟨α, hα_cont, hα0, fun s hs ↦ (norm_sub_le_of_dissipative_on_Icc hf_diss
      hα_cont.continuousOn (fun u hu ↦
        (hα_deriv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)) hs).trans
      (by rwa [hα0]), hα_deriv⟩
  let step : ℕ → { x : H // ‖x - zStar‖ ≤ R } := Nat.rec ⟨z₀, le_rfl⟩ fun _ p ↦
    ⟨(mkSeg p.val p.property).choose δ,
        (mkSeg p.val p.property).choose_spec.2.2.1 δ ⟨hδ_pos.le, le_rfl⟩⟩
  obtain ⟨z, hz, hz0⟩ :=
      glue_globalAutoODESol hδ_pos (fun n ↦ (mkSeg (step n).val (step n).property).choose)
    (fun n ↦ (mkSeg (step (n + 1)).val (step (n + 1)).property).choose_spec.2.1)
    (fun n ↦ (mkSeg (step n).val (step n).property).choose_spec.2.2.2)
  exact ⟨z, hz, hz0.trans (mkSeg (step 0).val (step 0).property).choose_spec.2.1⟩

/-- **Forward uniqueness for dissipative vector fields locally Lipschitz away from `zStar`**:
if `f : H → H` is dissipative at `zStar` (`⟪z - zStar, f z⟫ ≤ 0`) and locally Lipschitz on
open balls in `H \ {zStar}`, then any two global autonomous forward ODE solutions `z₁, z₂` with
`z₁ 0 = z₂ 0` agree on `Set.Ici 0`. -/
theorem eqOn_Ici_of_dissipative_of_locallyLipschitz_off {f : H → H} {zStar : H}
    (hf_diss : ∀ z : H, ⟪z - zStar, f z⟫ ≤ 0)
    (hf_lip : ∀ z ≠ zStar, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball z r))
    {z₁ z₂ : ℝ → H} (hz₁ : IsGlobalAutoODESol f z₁) (hz₂ : IsGlobalAutoODESol f z₂)
    (hz₀ : z₁ 0 = z₂ 0) : EqOn z₁ z₂ (Ici 0) := by
  by_contra hne; rw [EqOn] at hne; push Not at hne; obtain ⟨T, hT0, hTz⟩ := hne
  let B : Set ℝ := {t ∈ Icc 0 T | z₁ t ≠ z₂ t}; have hB_ne : B.Nonempty := ⟨T, ⟨hT0, le_rfl⟩, hTz⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩; let t₀ : ℝ := sInf B
  have ht₀_nn : 0 ≤ t₀ := le_csInf hB_ne fun _ ht ↦ ht.1.1
  have ht₀_eq : z₁ t₀ = z₂ t₀ := by
    rcases eq_or_lt_of_le ht₀_nn with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero, hz₀]
    · have hagree_Ico : ∀ s ∈ Ico 0 t₀, z₁ s = z₂ s := fun s hs ↦ by
        by_contra hs_ne
        exact absurd (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans (csInf_le hB_bdd ⟨⟨hT0, le_rfl⟩, hTz⟩)⟩,
          hs_ne⟩) (not_le.mpr hs.2)
      have hnhds : Ico 0 t₀ ∈ 𝓝[<] t₀ := by
        rw [← Ici_inter_Iio]
        exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht₀_pos)) self_mem_nhdsWithin
      have hnhds_eq : 𝓝[Ici (0 : ℝ)] t₀ = 𝓝 t₀ := nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht₀_pos)
      exact tendsto_nhds_unique
        (((hz₁.1 t₀ (mem_Ici.mpr ht₀_nn)).tendsto.mono_left
          (hnhds_eq ▸ nhdsWithin_le_nhds)).congr' (eventually_of_mem hnhds hagree_Ico))
        ((hz₂.1 t₀ (mem_Ici.mpr ht₀_nn)).tendsto.mono_left (hnhds_eq ▸ nhdsWithin_le_nhds))
  have hnot_eqOn : ∀ ε > 0, ¬ EqOn z₁ z₂ (Icc t₀ (t₀ + ε)) := fun ε hε heqOn ↦ by
    linarith [le_csInf hB_ne fun t ht ↦ by
      by_contra hlt; push Not at hlt; exact ht.2 (heqOn ⟨csInf_le hB_bdd ht, hlt.le⟩)]
  by_cases hw : z₁ t₀ = zStar
  · have hstay : ∀ z : ℝ → H, IsGlobalAutoODESol f z → z t₀ = zStar →
        ∀ t ∈ Icc t₀ (t₀ + 1), z t = zStar := fun z hz hzt₀ t ht ↦ by
      have hle := norm_sub_le_of_dissipative_on_Icc hf_diss
        (hz.1.mono (fun s hs ↦ ht₀_nn.trans hs.1))
        (fun s hs ↦ hz.hasDerivAt_of_pos (by linarith [hs.1])) ht
      rw [hzt₀, sub_self, norm_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    refine hnot_eqOn 1 one_pos fun t ht ↦ ?_
    rw [hstay z₁ hz₁ hw t ht, hstay z₂ hz₂ (ht₀_eq.symm.trans hw) t ht]
  · obtain ⟨r, hr, L, hlip⟩ := hf_lip (z₁ t₀) hw
    have hball_mem : ∀ z : ℝ → H, IsGlobalAutoODESol f z → z t₀ = z₁ t₀ →
        ∃ ε > 0, ∀ t ∈ Icc t₀ (t₀ + ε), z t ∈ ball (z₁ t₀) r := fun z hz hzt₀ ↦ by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hz.1 t₀ (mem_Ici.mpr ht₀_nn)).preimage_mem_nhdsWithin
          (isOpen_ball.mem_nhds (by rw [hzt₀]; exact mem_ball_self hr)))
      refine ⟨δ / 2, half_pos hδ, fun t ht ↦ hsub ⟨?_, mem_Ici.mpr (ht₀_nn.trans ht.1)⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    obtain ⟨ε₁, hε₁, hb₁⟩ := hball_mem z₁ hz₁ rfl
    obtain ⟨ε₂, hε₂, hb₂⟩ := hball_mem z₂ hz₂ ht₀_eq.symm
    exact hnot_eqOn (min ε₁ ε₂) (lt_min hε₁ hε₂)
      (solution_unique_of_isOneSidedLipschitzOn (v := fun _ ↦ f) (s := fun _ ↦ ball (z₁ t₀) r)
        (L := (L : ℝ)) (a := t₀) (b := t₀ + min ε₁ ε₂) (fun _ _ ↦ hlip.isOneSidedLipschitzOn)
        (hz₁.1.mono (fun s hs ↦ ht₀_nn.trans hs.1))
        (fun t ht ↦ hz₁.hasDerivWithinAt_Ici (ht₀_nn.trans ht.1))
        (fun t ht ↦ hb₁ t ⟨ht.1, ht.2.le.trans (by linarith [min_le_left ε₁ ε₂])⟩)
        (hz₂.1.mono (fun s hs ↦ ht₀_nn.trans hs.1))
        (fun t ht ↦ hz₂.hasDerivWithinAt_Ici (ht₀_nn.trans ht.1))
        (fun t ht ↦ hb₂ t ⟨ht.1, ht.2.le.trans (by linarith [min_le_right ε₁ ε₂])⟩) ht₀_eq)

/-- **Global existence and uniqueness for continuous dissipative vector fields locally Lipschitz
away from the equilibrium** on finite-dimensional real inner product spaces. -/
theorem existsUnique_globalAutoODESol_of_continuous_dissipative [FiniteDimensional ℝ H]
    {f : H → H} {zStar : H} (hf_cont : Continuous f)
    (hf_diss : ∀ z : H, ⟪z - zStar, f z⟫ ≤ 0)
    (hf_lip : ∀ z ≠ zStar, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball z r)) (z₀ : H) :
    (∃ z : ℝ → H, IsGlobalAutoODESol f z ∧ z 0 = z₀) ∧ ∀ z₁ z₂ : ℝ → H,
      IsGlobalAutoODESol f z₁ → z₁ 0 = z₀ → IsGlobalAutoODESol f z₂ → z₂ 0 = z₀ →
        EqOn z₁ z₂ (Ici 0) :=
  ⟨exists_globalAutoODESol_of_continuous_dissipative hf_cont hf_diss z₀, fun _ _ hz₁ h1 hz₂ h2 ↦
    eqOn_Ici_of_dissipative_of_locallyLipschitz_off hf_diss hf_lip hz₁ hz₂ (h1.trans h2.symm)⟩

end GlobalWellPosedness

/-! ## 5. Active Fixed-Time, Predefined-Time, and Sharpness Witnesses -/

section Witnesses

/-- Canonical scalar Polyakov fixed-time stabilizing vector field
`f(x) = -(|x|^(-1/2) + |x|^(1/2)) * x` (agreeing with `-(|x|^(1/2) + |x|^(3/2)) * sign x`). -/
def polyakovField (x : ℝ) : ℝ := -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x

/-- Defining equality for `ODE.polyakovField`. -/
theorem polyakovField_def (x : ℝ) :
    polyakovField x = -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x := rfl

/-- Evaluation lemma for `ODE.polyakovField`. -/
@[simp, grind =]
theorem polyakovField_apply (x : ℝ) :
    polyakovField x = -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x := rfl

/-- `ODE.polyakovField` vanishes at the origin. -/
theorem polyakovField_zero : polyakovField 0 = 0 := by simp

private lemma polyakovField_neg (x : ℝ) : polyakovField (-x) = -polyakovField x := by
  simp only [polyakovField_apply, abs_neg]; ring

private lemma polyakovField_eq_of_pos {x : ℝ} (hx : 0 < x) :
    polyakovField x = -(x ^ (1 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) := by
  rw [polyakovField_apply, abs_of_pos hx, show -((x ^ (-1 / 2 : ℝ) + x ^ (1 / 2 : ℝ))) * x =
    -(x ^ (-1 / 2 : ℝ) * x + x ^ (1 / 2 : ℝ) * x) by ring,
    show x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) by
      conv_rhs => rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one],
    show x ^ (1 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) by
      conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]]

private lemma norm_polyakovField (x : ℝ) :
    ‖polyakovField x‖ = |x| ^ (1 / 2 : ℝ) + |x| ^ (3 / 2 : ℝ) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hpos : 0 < -x := neg_pos.mpr hx_neg
    conv_lhs => rw [← neg_neg x, polyakovField_neg (-x)]
    rw [norm_neg, Real.norm_eq_abs, polyakovField_eq_of_pos hpos, abs_neg,
      abs_of_nonneg (by positivity), abs_of_neg hx_neg]
  · simp
  · rw [Real.norm_eq_abs, polyakovField_eq_of_pos hx_pos, abs_of_pos hx_pos, abs_neg,
      abs_of_nonneg (by positivity)]

/-- `ODE.polyakovField` is continuous on `ℝ`. -/
theorem continuous_polyakovField : Continuous polyakovField := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : polyakovField =ᶠ[𝓝 x] fun y : ℝ ↦ (-y) ^ (1 / 2 : ℝ) + (-y) ^ (3 / 2 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      rw [← neg_neg y, polyakovField_neg (-y), polyakovField_eq_of_pos (neg_pos.mpr hy)]
      simp only [neg_add, neg_neg]
    exact ((continuous_id.neg.continuousAt.rpow_const (Or.inr (by norm_num))).add
      (continuous_id.neg.continuousAt.rpow_const (Or.inr (by norm_num)))).congr hev.symm
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min 1 ((ε / 2) ^ 2), lt_min one_pos (sq_pos_of_pos (half_pos hε)), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy; rw [Real.dist_eq, polyakovField_zero, sub_zero]
    change ‖polyakovField y‖ < ε; rw [norm_polyakovField]
    have h1 : |y| ^ (1 / 2 : ℝ) < ε / 2 := by
      calc |y| ^ (1 / 2 : ℝ) < ((ε / 2) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (abs_nonneg y) (hy.trans_le (min_le_right _ _)) (by norm_num)
        _ = ε / 2 := by rw [← Real.rpow_two, ← Real.rpow_mul (half_pos hε).le]; norm_num
    have h2 : |y| ^ (3 / 2 : ℝ) ≤ |y| ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
      · rw [← hy0]; norm_num
      · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hy_pos, Real.rpow_one]
        exact mul_le_of_le_one_right (rpow_nonneg hy_pos.le _) (hy.le.trans (min_le_left _ _))
    linarith
  · exact ((continuous_id.continuousAt.rpow_const (Or.inl hx_pos.ne')).add
      (continuous_id.continuousAt.rpow_const (Or.inl hx_pos.ne'))).neg.congr
      (by filter_upwards [Ioi_mem_nhds hx_pos] with y hy; exact (polyakovField_eq_of_pos hy).symm)

/-- `ODE.polyakovField` is globally dissipative at the origin: `⟪x - 0, polyakovField x⟫ ≤ 0`. -/
theorem isDissipativeAt_polyakovField (x : ℝ) : ⟪x - 0, polyakovField x⟫ ≤ 0 := by
  rw [sub_zero, RCLike.inner_apply, conj_trivial, mul_comm, polyakovField_apply,
    show x * (-(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x) =
      -((|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x ^ 2) by ring]
  exact neg_nonpos.mpr (by positivity)

private lemma polyakovField_lipschitzOn_pos {x : ℝ} (hx : 0 < x) :
    ∃ L : ℝ≥0, LipschitzOnWith L polyakovField (ball x (x / 2)) := by
  let r : ℝ := x / 2; have hr : 0 < r := half_pos hx
  let bound : ℝ := (1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ) + (3 / 2 : ℝ) * (3 * r) ^ (1 / 2 : ℝ)
  let f' : ℝ → ℝ := fun y ↦ -((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) + (3 / 2 : ℝ) * y ^ (1 / 2 : ℝ))
  refine ⟨⟨bound, by positivity⟩, (convex_ball x r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := f') (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · rw [mem_ball, Real.dist_eq] at hy; dsimp only [r] at hy
    have hy_pos : 0 < y := by linarith [(abs_lt.mp hy).1]
    have hd1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hy_pos.ne')
    have hd2 := Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hy_pos.ne')
    have hev : polyakovField =ᶠ[𝓝 y] fun u : ℝ ↦ -(u ^ (1 / 2 : ℝ) + u ^ (3 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hy_pos] with u hu; exact polyakovField_eq_of_pos hu
    refine ((hd1.fun_add hd2).fun_neg.congr_of_eventuallyEq hev).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [f']
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  · rw [mem_ball, Real.dist_eq] at hy
    have hr_eq : r = x / 2 := rfl; have hy_pos : 0 < y := by linarith [(abs_lt.mp hy).1]
    have hy_lo : r < y := by linarith [(abs_lt.mp hy).1]
    have hy_hi : y < 3 * r := by linarith [(abs_lt.mp hy).2]
    change (‖f' y‖ : ℝ) ≤ bound
    rw [Real.norm_eq_abs, abs_of_nonpos (neg_nonpos.mpr (by positivity))]
    have h1 := Real.rpow_le_rpow_of_nonpos hr hy_lo.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have h2 := Real.rpow_le_rpow hy_pos.le hy_hi.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [f', bound]; linarith

/-- `ODE.polyakovField` is locally Lipschitz on open balls away from `0`. -/
theorem locallyLipschitzOn_polyakovField_compl_zero (x : ℝ) (hx : x ≠ 0) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L polyakovField (ball x r) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · obtain ⟨L, hL⟩ := polyakovField_lipschitzOn_pos (neg_pos.mpr hx_neg)
    refine ⟨|x| / 2, half_pos (abs_pos.mpr hx), L, ?_⟩; rw [abs_of_neg hx_neg]
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    have hy' : -y ∈ ball (-x) (-x / 2) := by
      rw [mem_ball, Real.dist_eq] at hy ⊢; rwa [show -y - -x = -(y - x) by ring, abs_neg]
    have hz' : -z ∈ ball (-x) (-x / 2) := by
      rw [mem_ball, Real.dist_eq] at hz ⊢; rwa [show -z - -x = -(z - x) by ring, abs_neg]
    have hd := hL.dist_le_mul (-y) hy' (-z) hz'
    rwa [polyakovField_neg, polyakovField_neg, dist_neg_neg, dist_neg_neg] at hd
  · obtain ⟨L, hL⟩ := polyakovField_lipschitzOn_pos hx_pos
    exact ⟨|x| / 2, half_pos (abs_pos.mpr hx), L, by rwa [abs_of_pos hx_pos]⟩

/-- Global existence and uniqueness of forward solutions for `ODE.polyakovField` from every
initial condition `x₀ : ℝ`. -/
theorem existsUnique_globalAutoODESol_polyakovField (x₀ : ℝ) :
    (∃ z : ℝ → ℝ, IsGlobalAutoODESol polyakovField z ∧ z 0 = x₀) ∧
      ∀ z₁ z₂ : ℝ → ℝ, IsGlobalAutoODESol polyakovField z₁ → z₁ 0 = x₀ →
        IsGlobalAutoODESol polyakovField z₂ → z₂ 0 = x₀ → EqOn z₁ z₂ (Ici 0) :=
  existsUnique_globalAutoODESol_of_continuous_dissipative continuous_polyakovField
    isDissipativeAt_polyakovField locallyLipschitzOn_polyakovField_compl_zero x₀

private lemma quad_lyapunov_setup :
    let Ξ : ℝ → ℝ := fun x ↦ x ^ 2
    let Ξ' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)
    Continuous Ξ ∧ Ξ 0 = 0 ∧ (∀ x ≠ 0, 0 < Ξ x) ∧
    (∀ R : ℝ, ∃ r > 0, ∀ x : ℝ, r ≤ ‖x - 0‖ → R ≤ Ξ x) ∧ (∀ x : ℝ, HasFDerivAt Ξ (Ξ' x) x) := by
  refine ⟨continuous_pow 2, by norm_num, fun x hx ↦ sq_pos_of_ne_zero hx, fun R ↦ ?_,
    fun x ↦ (by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).hasFDerivAt⟩
  refine ⟨max 1 (Real.sqrt (max R 0)), lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  rw [sub_zero, Real.norm_eq_abs] at hx
  have h1 : Real.sqrt (max R 0) ≤ |x| := (le_max_right _ _).trans hx
  exact (le_max_left R 0).trans
    (by simpa [Real.sqrt_sq_eq_abs, sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)

private lemma quad_lyapunov_term {x p q : ℝ} (hx : x ≠ 0) (hpq : 2 * p = q + 2) :
    (x ^ 2) ^ p = |x| ^ (q + 2) ∧ |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  have hx_sq : x ^ 2 = |x| ^ (2 : ℝ) := by rw [← sq_abs, ← Real.rpow_two]
  exact ⟨by rw [hx_sq, ← Real.rpow_mul (abs_nonneg x), hpq],
    by rw [hx_sq, ← Real.rpow_add (abs_pos.mpr hx)]⟩

/-- `ODE.polyakovField` is globally fixed-time stable at `0` with refined settling-time bound
`Real.pi` (via `Ξ(x) = x ^ 2` and `α = 2`). -/
theorem isGloballyFixedTimeStableWithin_polyakovField :
    IsGloballyFixedTimeStableWithin polyakovField 0 Real.pi := by
  obtain ⟨_, hΞ0, hΞpos, hΞrad, hΞderiv⟩ := quad_lyapunov_setup
  let Ξ : ℝ → ℝ := fun x ↦ x ^ 2
  let Ξ' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)
  have hΞ_ineq : ∀ x ≠ 0, Ξ' x (polyakovField x) ≤
      -(2 * (Ξ x) ^ (1 - 1 / (2 * (2 : ℝ))) + 2 * (Ξ x) ^ (1 + 1 / (2 * (2 : ℝ)))) := by
    intro x hx
    obtain ⟨hp1, hm1⟩ := quad_lyapunov_term (p := 3 / 4) (q := -1 / 2) hx (by norm_num)
    obtain ⟨hp2, hm2⟩ := quad_lyapunov_term (p := 5 / 4) (q := 1 / 2) hx (by norm_num)
    simp only [Ξ', Ξ, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [show (1 - 1 / (2 * (2 : ℝ))) = 3 / 4 by norm_num,
      show (1 + 1 / (2 * (2 : ℝ))) = 5 / 4 by norm_num, hp1, hp2]
    have hmul : polyakovField x * (2 * x) =
        -(2 * |x| ^ (-1 / 2 + 2 : ℝ) + 2 * |x| ^ (1 / 2 + 2 : ℝ)) := by
      rw [polyakovField_apply, show -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x * (2 * x) =
        -2 * (|x| ^ (-1 / 2 : ℝ) * x ^ 2 + |x| ^ (1 / 2 : ℝ) * x ^ 2) by ring, hm1, hm2]; ring
    exact hmul.le
  have hstab := polyakov_fixedTime_stability_refined_of_hasFDerivAt (f := polyakovField)
    (zStar := 0) (Ξ := Ξ) (Ξ' := Ξ') (M₁ := 2) (M₂ := 2) (α := 2) polyakovField_zero hΞ0 hΞpos
    hΞrad hΞderiv hΞ_ineq two_pos two_pos one_lt_two
  rwa [show Real.pi * 2 / Real.sqrt (2 * 2) = Real.pi by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; ring] at hstab

/-- Unit predefined-time vector field `x ↦ -(|x|^(-1/2) + |x|^(1/2) + 1) * x` on `ℝ`. -/
def zhengUnitField (x : ℝ) : ℝ := -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ) + 1) * x

/-- Predefined-time stability witness for `fun u x ↦ u * zhengUnitField x` (`Tp ↦ 4 log 2 / Tp`). -/
theorem isPredefinedTimeStable_zhengUnitField :
    IsPredefinedTimeStable (fun Tp ↦ (4 * Real.log 2) / Tp) (fun u x ↦ u * zhengUnitField x) 0 := by
  obtain ⟨hΞcont, hΞ0, hΞpos, hΞrad, hΞderiv⟩ := quad_lyapunov_setup
  let Ξ : ℝ → ℝ := fun x ↦ x ^ 2
  let Ξ' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)
  let Kp : ℝ := (1 / (2 * (1 - 3 / 4))) * Real.log (1 + 2 / 2) +
    (1 / (2 * (5 / 4 - 1))) * Real.log (1 + 2 / 2)
  have hKp_eq : Kp = 4 * Real.log 2 := by dsimp only [Kp]; norm_num; ring
  refine isPredefinedTimeStable_zheng (Ξ := Ξ) (Ξ' := Ξ') (a₁ := 2) (a₂ := 2) (a₃ := 2)
    (k₁ := 3 / 4) (k₂ := 5 / 4) (Kp := Kp) (fun Tp _ ↦ by simp [IsEquilibriumPt, zhengUnitField])
    hΞcont hΞ0 hΞpos hΞrad (fun x _ ↦ hΞderiv x)
    (fun Tp _ x hx ↦ ?_) two_pos two_pos two_pos (by norm_num) (by norm_num) (by norm_num) rfl
  obtain ⟨hp1, hm1⟩ := quad_lyapunov_term (p := 3 / 4) (q := -1 / 2) hx (by norm_num)
  obtain ⟨hp2, hm2⟩ := quad_lyapunov_term (p := 5 / 4) (q := 1 / 2) hx (by norm_num)
  simp only [Ξ', Ξ, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; rw [hKp_eq, hp1, hp2]
  have hmul : (((4 * Real.log 2) / Tp) * zhengUnitField x) * (2 * x) =
      -((4 * Real.log 2) / Tp) *
        (2 * |x| ^ (-1 / 2 + 2 : ℝ) + 2 * |x| ^ (1 / 2 + 2 : ℝ) + 2 * x ^ 2) := by
    dsimp only [zhengUnitField]
    rw [show (((4 * Real.log 2) / Tp) * (-(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ) + 1) * x)) *
      (2 * x) = -((4 * Real.log 2) / Tp) * (2 * (|x| ^ (-1 / 2 : ℝ) * x ^ 2) +
        2 * (|x| ^ (1 / 2 : ℝ) * x ^ 2) + 2 * x ^ 2) by ring, hm1, hm2]
  exact hmul.le

/-- **Sharpness witness (linear exponential damping)**: on any nontrivial real inner product space
`H`, the linear dissipative vector field `f(x) = -x` is globally Lyapunov stable at `0`, yet fails
`ODE.IsGloballyFixedTimeStableWithin (fun x : H ↦ -x) 0 Tmax` for every `Tmax : ℝ`. -/
theorem not_isGloballyFixedTimeStableWithin_neg_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (Tmax : ℝ) :
    IsGlobalLyapunovStable (fun x : H ↦ -x) 0 ∧
      ¬ IsGloballyFixedTimeStableWithin (fun x : H ↦ -x) 0 Tmax := by
  have hstab : IsGlobalLyapunovStable (fun x : H ↦ -x) 0 :=
    fun ε hε ↦ ⟨ε, hε, fun z hz hz0 t ht ↦ by
      have h1lip : IsOneSidedLipschitzOn (fun x : H ↦ -x) (-1) univ := by
        have h := (isOneSidedLipschitzOn_id (E := H) univ).sub_smul_id (μ := 2)
        rwa [show (fun x : H ↦ id x - (2 : ℝ) • x) = fun x : H ↦ -x from
          funext fun x ↦ by simp [two_smul], show (1 - 2 : ℝ) = -1 by norm_num] at h
      have hbound := norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn
        h1lip neg_zero hz.1 (fun s hs ↦ hz.hasDerivWithinAt_Ici (mem_Ici.mp hs)) ht
      calc ‖z t - 0‖ ≤ ‖z 0 - 0‖ * Real.exp (-1 * (t - 0)) := hbound
        _ ≤ ‖z 0 - 0‖ * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith)) (norm_nonneg _)
        _ < ε := by simpa using hz0⟩
  refine ⟨hstab, fun hfix ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_ne (0 : H); let z : ℝ → H := fun t ↦ Real.exp (-t) • e
  have hz_sol : IsGlobalAutoODESol (fun x : H ↦ -x) z :=
    ⟨(Real.continuous_exp.comp continuous_neg).smul continuous_const |>.continuousOn, fun t _ ↦
      ((hasDerivAt_id' t).neg.exp.smul_const e).congr_deriv
        (by simp [z, neg_smul]) |>.hasDerivWithinAt⟩
  exact he ((smul_eq_zero_iff_right (Real.exp_pos (-Tmax)).ne').mp (hfix.eq_of_ge hz_sol le_rfl))

/-- Purely sublinear finite-time damping vector field `x ↦ -|x|^(-1/2) * x` on `ℝ` (agreeing with
`x ↦ -|x|^(1/2) * sign x`, missing the superlinear growth term `M₂ V^{k₂}` with `k₂ > 1`). -/
def sublinearDampingField (x : ℝ) : ℝ := -|x| ^ (-1 / 2 : ℝ) * x

/-- **Sharpness witness (finite-time vs. fixed-time stability)**: the sublinear field
`ODE.sublinearDampingField` (`x ↦ -|x|^(-1/2) * x`) fails
`ODE.IsGloballyFixedTimeStableWithin ODE.sublinearDampingField 0 Tmax` for every `Tmax : ℝ`. -/
theorem not_isGloballyFixedTimeStableWithin_sublinearDampingField (Tmax : ℝ) :
    ¬ IsGloballyFixedTimeStableWithin sublinearDampingField 0 Tmax := by
  intro hfix; let T₁ : ℝ := max Tmax 0 + 1
  have hT₁_gt : Tmax < T₁ := by dsimp only [T₁]; linarith [le_max_left Tmax 0]
  let z : ℝ → ℝ := fun t ↦ if t ≤ T₁ then (T₁ - t) ^ 2 / 4 else 0
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (sublinearDampingField (z t)) t := fun t ↦ by
    rcases lt_trichotomy t T₁ with hlt | rfl | hgt
    · have hev : z =ᶠ[𝓝 t] fun s ↦ (T₁ - s) ^ 2 / 4 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs; simp only [z, hs.le, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ (T₁ - s) ^ 2 / 4) (-(T₁ - t) / 2) t :=
        (((hasDerivAt_id' t).const_sub T₁).pow 2).div_const 4 |>.congr_deriv (by ring)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have hzt_pos : 0 < z t := by
        simp only [z, hlt.le, ↓reduceIte]
        exact div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (by norm_num)
      have hzt_eq : z t = ((T₁ - t) / 2) ^ 2 := by simp only [z, hlt.le, ↓reduceIte]; ring
      have hsqrt : |z t| ^ (-1 / 2 : ℝ) = 2 / (T₁ - t) := by
        rw [abs_of_pos hzt_pos, hzt_eq, ← Real.rpow_two, ← Real.rpow_mul (by linarith)]
        norm_num; rw [Real.rpow_neg_one, inv_div]
      have hne : T₁ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [sublinearDampingField, hsqrt, hzt_eq]; field_simp
    · have hleft : HasDerivWithinAt z 0 (Iic T₁) T₁ := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ (T₁ - s) ^ 2 / 4) 0 (Iic T₁) T₁ :=
          ((((hasDerivAt_id' T₁).const_sub T₁).pow 2).div_const 4 |>.congr_deriv
            (by ring) |>.hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
        exact hd.congr (fun s hs ↦ by have hs' : s ≤ T₁ := hs; simp only [z, hs', ↓reduceIte])
          (by simp only [z, le_rfl, ↓reduceIte])
      have hright : HasDerivWithinAt z 0 (Ici T₁) T₁ :=
        (hasDerivWithinAt_const T₁ (Ici T₁) 0).congr (fun s hs ↦ by
          rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
          · simp [z]
          · simp only [z, not_le.mpr hgt, ↓reduceIte]) (by simp [z])
      have hunion := hleft.union hright; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [sublinearDampingField, show z T₁ = 0 by simp [z]] using hunion
    · have hev : z =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs; simp only [z, not_le.mpr hs, ↓reduceIte]
      simpa [sublinearDampingField, show z t = 0 by simp only [z, not_le.mpr hgt, ↓reduceIte]] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hz_sol : IsGlobalAutoODESol sublinearDampingField z :=
    ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt).continuousOn,
      fun t _ ↦ (hz_deriv t).hasDerivWithinAt⟩
  have heq : z Tmax = 0 := hfix.eq_of_ge hz_sol le_rfl
  simp only [z, hT₁_gt.le, ↓reduceIte] at heq
  linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hT₁_gt)) (by norm_num : (0 : ℝ) < 4)]

end Witnesses

end ODE
