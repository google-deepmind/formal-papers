module

public import PaperLib.Dynamics.Flow.DissipativeSystem.Basic

/-!
# Stationary State Behaviors and Willems' Available Storage

This module develops Willems' variational theory of available storage on stationary Markov state
behaviors (*Archive for Rational Mechanics and Analysis* 45(5), 321–351, 1972; Hill and Moylan,
*Journal of the Franklin Institute* 309(5), 327–357, 1980; van der Schaft, *L₂-Gain and Passivity
Techniques in Nonlinear Control*, 3rd ed., Springer, 2017).

Given a state-external behavior `B : Set ((ℝ → X) × (ℝ → W))` and a real-valued supply rate
`s : W → ℝ`, Willems' available storage `availableStorage B s x : ENNReal` measures the supremal
energy `-∫ t in 0..T, s (xw.2 t)` extractable from initial state `xw.1 0 = x` over all finite
future horizons `0 ≤ T`. When `B` is initial-state complete, time-shift invariant, and closed under
Markov state concatenation (`IsStationaryStateBehavior B`), dynamic programming shows that `B` is
dissipative with respect to `s` if and only if `availableStorage B s x ≠ ⊤` for every `x : X`, in
which case `realAvailableStorage B s` is the minimal nonnegative storage function for `(B, s)`.

## Main declarations

- `PaperLib.Dynamics.shiftTraj`, `PaperLib.Dynamics.concatTraj`: time translation `t ↦ f (t + τ)`
  and piecewise trajectory concatenation at horizon `T`, together with Lebesgue
  interval-integrability and adjacent-interval integral splitting laws
  (`PaperLib.Dynamics.intervalIntegrable_shiftTraj`, `PaperLib.Dynamics.integral_shiftTraj`,
  `PaperLib.Dynamics.intervalIntegrable_concatTraj`,
  `PaperLib.Dynamics.integral_concatTraj_of_nonneg`).
- `PaperLib.Dynamics.IsStationaryStateBehavior`: stationary Markov state behaviors satisfying
  initial-state completeness, time-shift invariance, and Markov concatenation at matching
  intermediate states, with projection helpers `.exists_init`, `.shift_mem`, and `.concat_mem`.
- `PaperLib.Dynamics.availableStorage`, `PaperLib.Dynamics.realAvailableStorage`,
  `PaperLib.Dynamics.extractedEnergySet`: extended-nonnegative-real and real available storage
  functionals and the set of finite-horizon extracted energies from a state `x : X`, together with
  the `BddAbove` and `sSup` bridges (`PaperLib.Dynamics.availableStorage_ne_top_iff_bddAbove`,
  `PaperLib.Dynamics.realAvailableStorage_eq_sSup`).
- `PaperLib.Dynamics.availableStorage_le_of_isStorageFunction`,
  `PaperLib.Dynamics.realAvailableStorage_le_of_isStorageFunction`: universal lower-bound property
  showing that every nonnegative storage function dominates available storage pointwise.
- `PaperLib.Dynamics.isStorageFunction_realAvailableStorage`,
  `PaperLib.Dynamics.isDissipativeBehavior_iff_availableStorage_ne_top`: Willems' dynamic
  programming theorem establishing that finite available storage is a nonnegative storage function
  and characterizes dissipativity on stationary state behaviors.
- `PaperLib.Dynamics.availableStorage_eq_zero_of_isMin`,
  `PaperLib.Dynamics.sInf_range_realAvailableStorage_eq_zero`: tight grounding of available
  storage at global minima of storage functions and zero global infimum of `realAvailableStorage`
  on nonempty dissipative stationary state behaviors.

## References

- J. C. Willems, *Dissipative dynamical systems part I: General theory*, Archive for Rational
  Mechanics and Analysis (1972), DOI `10.1007/bf00276493`.
- J. C. Willems, *Dissipative dynamical systems part II: Linear systems with quadratic supply
  rates*, Archive for Rational Mechanics and Analysis (1972), DOI `10.1007/bf00276494`.
- A. van der Schaft, *Cyclo-Dissipativity Revisited*, IEEE Transactions on Automatic Control
  (2020), DOI `10.1109/tac.2020.3013941`.
- J. K. Hale, *Asymptotic Behavior of Dissipative Systems*, American Mathematical Society (2010),
  DOI `10.1090/surv/025`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag (2001),
  DOI `10.1007/978-1-4613-0003-8`.
* Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*, arXiv:2210.14057
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Time shift, piecewise trajectory concatenation, and interval integrals -/

section TrajectoryOperations

/-- Time-shifted trajectory `t ↦ f (t + τ)`. -/
def shiftTraj {α : Type*} (f : ℝ → α) (τ : ℝ) (t : ℝ) : α :=
  f (t + τ)

/-- Definitional equality for `PaperLib.Dynamics.shiftTraj`. -/
theorem shiftTraj_def {α : Type*} (f : ℝ → α) (τ : ℝ) :
    shiftTraj f τ = fun t ↦ f (t + τ) := by
  rfl

@[grind =]
theorem shiftTraj_apply {α : Type*} (f : ℝ → α) (τ t : ℝ) :
    shiftTraj f τ t = f (t + τ) := by
  rfl

/-- Shifting a trajectory by `0` is the identity. -/
@[simp]
theorem shiftTraj_zero {α : Type*} (f : ℝ → α) :
    shiftTraj f 0 = f := by
  ext t
  simp [shiftTraj_apply]

/-- Iterated time shifts add their shift parameters. -/
theorem shiftTraj_shiftTraj {α : Type*} (f : ℝ → α) (τ₁ τ₂ : ℝ) :
    shiftTraj (shiftTraj f τ₁) τ₂ = shiftTraj f (τ₂ + τ₁) := by
  ext t
  simp [shiftTraj_apply, add_assoc]

/-- Piecewise concatenation of two trajectories `f₁, f₂ : ℝ → α` at switching time `T : ℝ`,
following `f₁ t` for `t ≤ T` and `f₂ (t - T)` for `T < t`. -/
noncomputable def concatTraj {α : Type*} (f₁ f₂ : ℝ → α) (T : ℝ) (t : ℝ) : α :=
  if t ≤ T then f₁ t else f₂ (t - T)

/-- Definitional equality for `PaperLib.Dynamics.concatTraj`. -/
theorem concatTraj_def {α : Type*} (f₁ f₂ : ℝ → α) (T : ℝ) :
    concatTraj f₁ f₂ T = fun t ↦ if t ≤ T then f₁ t else f₂ (t - T) := by
  rfl

@[grind =]
theorem concatTraj_apply {α : Type*} (f₁ f₂ : ℝ → α) (T t : ℝ) :
    concatTraj f₁ f₂ T t = if t ≤ T then f₁ t else f₂ (t - T) := by
  rfl

/-- Evaluation of `concatTraj` on `(-∞, T]`. -/
theorem concatTraj_of_le {α : Type*} {f₁ f₂ : ℝ → α} {T t : ℝ} (ht : t ≤ T) :
    concatTraj f₁ f₂ T t = f₁ t := by
  simp only [concatTraj_apply, ht, ↓reduceIte]

/-- Evaluation of `concatTraj` on `(T, ∞)`. -/
theorem concatTraj_of_lt {α : Type*} {f₁ f₂ : ℝ → α} {T t : ℝ} (ht : T < t) :
    concatTraj f₁ f₂ T t = f₂ (t - T) := by
  simp only [concatTraj_apply, not_le.mpr ht, ↓reduceIte]

/-- At `t = 0`, `concatTraj f₁ f₂ T 0 = f₁ 0` whenever `0 ≤ T`. -/
theorem concatTraj_zero_of_nonneg {α : Type*} {f₁ f₂ : ℝ → α} {T : ℝ} (hT : 0 ≤ T) :
    concatTraj f₁ f₂ T 0 = f₁ 0 :=
  concatTraj_of_le hT

/-- Composing a pointwise map with `concatTraj` commutes with `concatTraj`. -/
theorem comp_concatTraj {α β : Type*} (h : α → β) (f₁ f₂ : ℝ → α) (T : ℝ) :
    (fun t ↦ h (concatTraj f₁ f₂ T t)) = concatTraj (fun t ↦ h (f₁ t)) (fun t ↦ h (f₂ t)) T := by
  ext t
  simp only [concatTraj_apply]
  exact apply_ite h (t ≤ T) (f₁ t) (f₂ (t - T))

/-- Interval integrability of a time-shifted real signal `shiftTraj g τ` on `[t₁, t₂]` from
interval integrability of `g` on `[t₁ + τ, t₂ + τ]`. -/
theorem intervalIntegrable_shiftTraj {g : ℝ → ℝ} {τ t₁ t₂ : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume (t₁ + τ) (t₂ + τ)) :
    IntervalIntegrable (shiftTraj g τ) MeasureTheory.volume t₁ t₂ := by
  simpa only [shiftTraj_def, add_sub_cancel_right] using hg.comp_add_right τ eNorm_ne_top

/-- Translation identity for interval integrals along `shiftTraj`. -/
theorem integral_shiftTraj (g : ℝ → ℝ) (τ t₁ t₂ : ℝ) :
    (∫ t in t₁..t₂, shiftTraj g τ t) = ∫ t in (t₁ + τ)..(t₂ + τ), g t :=
  intervalIntegral.integral_comp_add_right g τ

private theorem intervalIntegrable_sub_right {g : ℝ → ℝ} {T a b : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume (a - T) (b - T)) :
    IntervalIntegrable (fun t ↦ g (t - T)) MeasureTheory.volume a b := by
  simpa only [sub_add_cancel] using hg.comp_sub_right T eNorm_ne_top

private theorem intervalIntegrable_concatTraj_of_le {g₁ g₂ : ℝ → ℝ} (T : ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hg₁ : ∀ t₁ t₂ : ℝ, IntervalIntegrable g₁ MeasureTheory.volume t₁ t₂)
    (hg₂ : ∀ t₁ t₂ : ℝ, IntervalIntegrable g₂ MeasureTheory.volume t₁ t₂) :
    IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume a b := by
  rcases le_or_gt b T with hbT | hTb
  · refine (hg₁ a b).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    exact (concatTraj_of_le (ht.2.trans hbT)).symm
  · rcases le_or_gt T a with hTa | haT
    · refine (intervalIntegrable_sub_right (hg₂ (a - T) (b - T))).congr ?_
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      exact (concatTraj_of_lt (hTa.trans_lt ht.1)).symm
    · have hleft : IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume a T := by
        refine (hg₁ a T).congr ?_
        intro t ht
        rw [Set.uIoc_of_le haT.le] at ht
        exact (concatTraj_of_le ht.2).symm
      have hright : IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume T b := by
        refine (intervalIntegrable_sub_right (hg₂ (T - T) (b - T))).congr ?_
        intro t ht
        rw [Set.uIoc_of_le hTb.le] at ht
        exact (concatTraj_of_lt ht.1).symm
      exact hleft.trans hright

/-- Concatenation of two locally interval-integrable real signals remains interval-integrable on
every oriented compact interval `[t₁, t₂]`. -/
theorem intervalIntegrable_concatTraj {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ t₁ t₂ : ℝ, IntervalIntegrable g₁ MeasureTheory.volume t₁ t₂)
    (hg₂ : ∀ t₁ t₂ : ℝ, IntervalIntegrable g₂ MeasureTheory.volume t₁ t₂)
    (T t₁ t₂ : ℝ) :
    IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume t₁ t₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · exact intervalIntegrable_concatTraj_of_le T hle hg₁ hg₂
  · exact (intervalIntegrable_concatTraj_of_le T hle hg₁ hg₂).symm

/-- Splitting formula for the interval integral of `concatTraj g₁ g₂ T` over `[0, T + τ]` with
`0 ≤ T` and `0 ≤ τ`. -/
theorem integral_concatTraj_of_nonneg {g₁ g₂ : ℝ → ℝ} {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 T)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 τ) :
    (∫ t in (0 : ℝ)..(T + τ), concatTraj g₁ g₂ T t) =
      (∫ t in (0 : ℝ)..T, g₁ t) + ∫ t in (0 : ℝ)..τ, g₂ t := by
  have hT_le : T ≤ T + τ := le_add_of_nonneg_right hτ
  have heq₁ : Set.EqOn (concatTraj g₁ g₂ T) g₁ (Set.uIoc 0 T) := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    exact concatTraj_of_le ht.2
  have heq₂ : Set.EqOn (concatTraj g₁ g₂ T) (fun t ↦ g₂ (t - T)) (Set.uIoc T (T + τ)) := by
    intro t ht
    rw [Set.uIoc_of_le hT_le] at ht
    exact concatTraj_of_lt ht.1
  have hint₁ : IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume 0 T :=
    hg₁.congr heq₁.symm
  have hg₂_shift : IntervalIntegrable (fun t ↦ g₂ (t - T)) MeasureTheory.volume T (T + τ) :=
    intervalIntegrable_sub_right (by simpa only [sub_self, add_sub_cancel_left] using hg₂)
  have hint₂ : IntervalIntegrable (concatTraj g₁ g₂ T) MeasureTheory.volume T (T + τ) :=
    hg₂_shift.congr heq₂.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ heq₁ ht),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ heq₂ ht),
    intervalIntegral.integral_comp_sub_right g₂ T, sub_self, add_sub_cancel_left]

end TrajectoryOperations

/-! ### Stationary Markov state behaviors -/

section StationaryStateBehavior

variable {X W : Type*}

/-- A state-external behavior `B : Set ((ℝ → X) × (ℝ → W))` is a stationary (Markov) state
behavior if every state `x₀ : X` is realized at `t = 0` by at least one trajectory in `B`, `B` is
invariant under all real time shifts, and `B` is closed under Markov trajectory concatenation at
matching states `xw₁.1 T = xw₂.1 0` for all `0 ≤ T`. -/
def IsStationaryStateBehavior (B : Set ((ℝ → X) × (ℝ → W))) : Prop :=
  (∀ x₀ : X, ∃ xw ∈ B, xw.1 0 = x₀) ∧
    (∀ xw ∈ B, ∀ τ : ℝ, (shiftTraj xw.1 τ, shiftTraj xw.2 τ) ∈ B) ∧
    ∀ xw₁ ∈ B, ∀ xw₂ ∈ B, ∀ T : ℝ, 0 ≤ T → xw₁.1 T = xw₂.1 0 →
      (concatTraj xw₁.1 xw₂.1 T, concatTraj xw₁.2 xw₂.2 T) ∈ B

/-- Definitional equality for `PaperLib.Dynamics.IsStationaryStateBehavior`. -/
theorem isStationaryStateBehavior_def (B : Set ((ℝ → X) × (ℝ → W))) :
    IsStationaryStateBehavior B =
      ((∀ x₀ : X, ∃ xw ∈ B, xw.1 0 = x₀) ∧
        (∀ xw ∈ B, ∀ τ : ℝ, (shiftTraj xw.1 τ, shiftTraj xw.2 τ) ∈ B) ∧
        ∀ xw₁ ∈ B, ∀ xw₂ ∈ B, ∀ T : ℝ, 0 ≤ T → xw₁.1 T = xw₂.1 0 →
          (concatTraj xw₁.1 xw₂.1 T, concatTraj xw₁.2 xw₂.2 T) ∈ B) := by
  rfl

@[grind =]
theorem isStationaryStateBehavior_iff {B : Set ((ℝ → X) × (ℝ → W))} :
    IsStationaryStateBehavior B ↔
      (∀ x₀ : X, ∃ xw ∈ B, xw.1 0 = x₀) ∧
        (∀ xw ∈ B, ∀ τ : ℝ, (shiftTraj xw.1 τ, shiftTraj xw.2 τ) ∈ B) ∧
        ∀ xw₁ ∈ B, ∀ xw₂ ∈ B, ∀ T : ℝ, 0 ≤ T → xw₁.1 T = xw₂.1 0 →
          (concatTraj xw₁.1 xw₂.1 T, concatTraj xw₁.2 xw₂.2 T) ∈ B :=
  Iff.rfl

/-- Initial-state completeness of a stationary state behavior: every `x₀ : X` is the initial state
at `t = 0` of some trajectory in `B`. -/
theorem IsStationaryStateBehavior.exists_init {B : Set ((ℝ → X) × (ℝ → W))}
    (h : IsStationaryStateBehavior B) (x₀ : X) :
    ∃ xw ∈ B, xw.1 0 = x₀ :=
  h.1 x₀

/-- Time-shift invariance of a stationary state behavior. -/
theorem IsStationaryStateBehavior.shift_mem {B : Set ((ℝ → X) × (ℝ → W))}
    (h : IsStationaryStateBehavior B) {xw : (ℝ → X) × (ℝ → W)} (hxw : xw ∈ B) (τ : ℝ) :
    (shiftTraj xw.1 τ, shiftTraj xw.2 τ) ∈ B :=
  h.2.1 xw hxw τ

/-- Markov state-concatenation closure of a stationary state behavior. -/
theorem IsStationaryStateBehavior.concat_mem {B : Set ((ℝ → X) × (ℝ → W))}
    (h : IsStationaryStateBehavior B) {xw₁ xw₂ : (ℝ → X) × (ℝ → W)}
    (hxw₁ : xw₁ ∈ B) (hxw₂ : xw₂ ∈ B) {T : ℝ} (hT : 0 ≤ T) (hmatch : xw₁.1 T = xw₂.1 0) :
    (concatTraj xw₁.1 xw₂.1 T, concatTraj xw₁.2 xw₂.2 T) ∈ B :=
  h.2.2 xw₁ hxw₁ xw₂ hxw₂ T hT hmatch

/-- On a nonempty state space `X`, every stationary state behavior is nonempty. -/
theorem IsStationaryStateBehavior.nonempty {B : Set ((ℝ → X) × (ℝ → W))}
    (h : IsStationaryStateBehavior B) [Nonempty X] :
    B.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨xw, hxw, -⟩ := h.exists_init x₀
  exact ⟨xw, hxw⟩

end StationaryStateBehavior

/-! ### Willems' available storage and dynamic programming characterization -/

section AvailableStorage

variable {X W : Type*}

/-- Willems' available storage `S_a(x) ∈ [0, ∞]` for a behavior `B` and supply rate `s : W → ℝ`,
defined as the extended-nonnegative-real supremum of extracted energy
`ENNReal.ofReal (-∫ t in 0..T, s (xw.2 t))` over all trajectories `xw ∈ B` starting at
`xw.1 0 = x` and all finite future horizons `0 ≤ T`. -/
noncomputable def availableStorage
    (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) : ENNReal :=
  ⨆ (xw : (ℝ → X) × (ℝ → W)) (_ : xw ∈ B) (_ : xw.1 0 = x) (T : ℝ) (_ : 0 ≤ T),
    ENNReal.ofReal (-∫ t in (0 : ℝ)..T, s (xw.2 t))

/-- Definitional equality for `PaperLib.Dynamics.availableStorage`. -/
theorem availableStorage_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) :
    availableStorage B s x =
      ⨆ (xw : (ℝ → X) × (ℝ → W)) (_ : xw ∈ B) (_ : xw.1 0 = x) (T : ℝ) (_ : 0 ≤ T),
        ENNReal.ofReal (-∫ t in (0 : ℝ)..T, s (xw.2 t)) := by
  rfl

/-- Real-valued available storage `(availableStorage B s x).toReal`, yielding the minimal
nonnegative storage function whenever `availableStorage B s x ≠ ⊤` for all `x : X`. -/
noncomputable def realAvailableStorage
    (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) : ℝ :=
  (availableStorage B s x).toReal

/-- Definitional equality for `PaperLib.Dynamics.realAvailableStorage`. -/
theorem realAvailableStorage_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) :
    realAvailableStorage B s x = (availableStorage B s x).toReal := by
  rfl

/-- Real available storage is everywhere nonnegative. -/
theorem realAvailableStorage_nonneg (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) :
    0 ≤ realAvailableStorage B s x :=
  ENNReal.toReal_nonneg

/-- Set of finite-horizon extracted energies `-∫ t in 0..T, s (xw.2 t)` (`0 ≤ T`) along
trajectories `xw ∈ B` initialized at `xw.1 0 = x`. -/
def extractedEnergySet (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) : Set ℝ :=
  {E : ℝ | ∃ xw ∈ B, xw.1 0 = x ∧ ∃ T : ℝ, 0 ≤ T ∧ E = -∫ t in (0 : ℝ)..T, s (xw.2 t)}

/-- Definitional equality for `PaperLib.Dynamics.extractedEnergySet`. -/
theorem extractedEnergySet_def (B : Set ((ℝ → X) × (ℝ → W))) (s : W → ℝ) (x : X) :
    extractedEnergySet B s x =
      {E : ℝ | ∃ xw ∈ B, xw.1 0 = x ∧ ∃ T : ℝ, 0 ≤ T ∧ E = -∫ t in (0 : ℝ)..T, s (xw.2 t)} := by
  rfl

@[grind =]
theorem mem_extractedEnergySet_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X} {E : ℝ} :
    E ∈ extractedEnergySet B s x ↔
      ∃ xw ∈ B, xw.1 0 = x ∧ ∃ T : ℝ, 0 ≤ T ∧ E = -∫ t in (0 : ℝ)..T, s (xw.2 t) :=
  Iff.rfl

/-- Whenever `x` is realized as `xw.1 0 = x` for some `xw ∈ B`, `0` belongs to
`extractedEnergySet B s x` via the zero-length horizon `T = 0`. -/
theorem zero_mem_extractedEnergySet {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    {xw : (ℝ → X) × (ℝ → W)} (hxw : xw ∈ B) (hx : xw.1 0 = x) :
    (0 : ℝ) ∈ extractedEnergySet B s x :=
  ⟨xw, hxw, hx, 0, le_rfl, by simp⟩

/-- Behavioral inclusion monotonicity for `availableStorage`. -/
theorem availableStorage_mono {B B' : Set ((ℝ → X) × (ℝ → W))}
    (hB : B' ⊆ B) (s : W → ℝ) (x : X) :
    availableStorage B' s x ≤ availableStorage B s x := by
  rw [availableStorage_def, availableStorage_def]
  refine iSup_le fun xw ↦ iSup_le fun hxw ↦ iSup_le fun hx ↦ iSup_le fun T ↦ iSup_le fun hT ↦ ?_
  exact le_iSup_of_le xw (le_iSup_of_le (hB hxw)
    (le_iSup_of_le hx (le_iSup_of_le T (le_iSup_of_le hT le_rfl))))

/-- Every finite-horizon extracted energy from `x` is bounded in `ENNReal` by
`availableStorage B s x`. -/
theorem ofReal_neg_integral_le_availableStorage
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    {xw : (ℝ → X) × (ℝ → W)} (hxw : xw ∈ B) (hx : xw.1 0 = x) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (-∫ t in (0 : ℝ)..T, s (xw.2 t)) ≤ availableStorage B s x := by
  rw [availableStorage_def]
  exact le_iSup_of_le xw (le_iSup_of_le hxw
    (le_iSup_of_le hx (le_iSup_of_le T (le_iSup_of_le hT le_rfl))))

/-- Universal upper-bound characterization of `availableStorage B s x ≤ c`. -/
theorem availableStorage_le_iff {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    {c : ENNReal} :
    availableStorage B s x ≤ c ↔
      ∀ xw ∈ B, xw.1 0 = x → ∀ T : ℝ, 0 ≤ T →
        ENNReal.ofReal (-∫ t in (0 : ℝ)..T, s (xw.2 t)) ≤ c := by
  rw [availableStorage_def]
  simp only [iSup_le_iff]

/-- When `availableStorage B s x ≠ ⊤`, every finite-horizon extracted energy from `x` is bounded
above in `ℝ` by `realAvailableStorage B s x`. -/
theorem neg_integral_le_realAvailableStorage
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    (hfin : availableStorage B s x ≠ ⊤)
    {xw : (ℝ → X) × (ℝ → W)} (hxw : xw ∈ B) (hx : xw.1 0 = x) {T : ℝ} (hT : 0 ≤ T) :
    -∫ t in (0 : ℝ)..T, s (xw.2 t) ≤ realAvailableStorage B s x := by
  rcases le_or_gt (-∫ t in (0 : ℝ)..T, s (xw.2 t)) 0 with hle | hgt
  · exact hle.trans (realAvailableStorage_nonneg B s x)
  · rw [realAvailableStorage_def]
    have hbound := ofReal_neg_integral_le_availableStorage (s := s) hxw hx hT
    have hmono := ENNReal.toReal_mono hfin hbound
    rwa [ENNReal.toReal_ofReal hgt.le] at hmono

/-- Real upper-bound criterion for `realAvailableStorage B s x ≤ c` when `0 ≤ c` and
`availableStorage B s x ≠ ⊤`. -/
theorem realAvailableStorage_le_iff
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    (hfin : availableStorage B s x ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) :
    realAvailableStorage B s x ≤ c ↔
      ∀ xw ∈ B, xw.1 0 = x → ∀ T : ℝ, 0 ≤ T → -∫ t in (0 : ℝ)..T, s (xw.2 t) ≤ c := by
  constructor
  · intro hle xw hxw hx T hT
    exact (neg_integral_le_realAvailableStorage hfin hxw hx hT).trans hle
  · intro hbound
    rw [realAvailableStorage_def]
    refine ENNReal.toReal_le_of_le_ofReal hc ?_
    rw [availableStorage_le_iff]
    intro xw hxw hx T hT
    exact ENNReal.ofReal_le_ofReal (hbound xw hxw hx T hT)

/-- `availableStorage B s x` is finite if and only if the real extracted-energy set
`extractedEnergySet B s x` is bounded above in `ℝ`. -/
theorem availableStorage_ne_top_iff_bddAbove
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X} :
    availableStorage B s x ≠ ⊤ ↔ BddAbove (extractedEnergySet B s x) := by
  constructor
  · intro hfin
    refine ⟨realAvailableStorage B s x, ?_⟩
    rintro E ⟨xw, hxw, hx, T, hT, rfl⟩
    exact neg_integral_le_realAvailableStorage hfin hxw hx hT
  · rintro ⟨M, hM⟩
    have hle : availableStorage B s x ≤ ENNReal.ofReal (max M 0) := by
      rw [availableStorage_le_iff]
      intro xw hxw hx T hT
      have hmem : -∫ t in (0 : ℝ)..T, s (xw.2 t) ∈ extractedEnergySet B s x :=
        ⟨xw, hxw, hx, T, hT, rfl⟩
      exact ENNReal.ofReal_le_ofReal ((hM hmem).trans (le_max_left M 0))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Whenever `x` is realized at `t = 0` by at least one trajectory in `B` and
`availableStorage B s x ≠ ⊤`, `realAvailableStorage B s x` coincides with the real supremum
`sSup (extractedEnergySet B s x)`. -/
theorem realAvailableStorage_eq_sSup
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {x : X}
    (hex : ∃ xw ∈ B, xw.1 0 = x)
    (hfin : availableStorage B s x ≠ ⊤) :
    realAvailableStorage B s x = sSup (extractedEnergySet B s x) := by
  obtain ⟨xw₀, hxw₀, hx₀⟩ := hex
  have h0_mem : (0 : ℝ) ∈ extractedEnergySet B s x :=
    zero_mem_extractedEnergySet hxw₀ hx₀
  have hbdd : BddAbove (extractedEnergySet B s x) :=
    availableStorage_ne_top_iff_bddAbove.mp hfin
  have hsSup_nonneg : 0 ≤ sSup (extractedEnergySet B s x) :=
    le_csSup hbdd h0_mem
  apply le_antisymm
  · rw [realAvailableStorage_le_iff hfin hsSup_nonneg]
    intro xw hxw hx T hT
    exact le_csSup hbdd ⟨xw, hxw, hx, T, hT, rfl⟩
  · refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro E ⟨xw, hxw, hx, T, hT, rfl⟩
    exact neg_integral_le_realAvailableStorage hfin hxw hx hT

/-- Every nonnegative storage function `S` dominates `availableStorage B s` pointwise in
`ENNReal`. -/
theorem availableStorage_le_of_isStorageFunction
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x) (x : X) :
    availableStorage B s x ≤ ENNReal.ofReal (S x) := by
  rw [availableStorage_le_iff]
  intro xw hxw hx T hT
  have hdiss : S (xw.1 T) - S (xw.1 0) ≤ ∫ t in (0 : ℝ)..T, s (xw.2 t) :=
    ((isStorageFunction_iff.mp hS) xw hxw 0 T hT).2
  have hST : 0 ≤ S (xw.1 T) := hS₀ (xw.1 T)
  rw [hx] at hdiss
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Existence of a nonnegative storage function implies finiteness of `availableStorage` at every
state `x : X`. -/
theorem availableStorage_ne_top_of_isStorageFunction
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x) (x : X) :
    availableStorage B s x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (availableStorage_le_of_isStorageFunction hS hS₀ x)

/-- Universal minimality lower bound: every nonnegative storage function `S` satisfies
`realAvailableStorage B s x ≤ S x` for all `x : X`. -/
theorem realAvailableStorage_le_of_isStorageFunction
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x) (x : X) :
    realAvailableStorage B s x ≤ S x := by
  rw [realAvailableStorage_def]
  exact ENNReal.toReal_le_of_le_ofReal (hS₀ x) (availableStorage_le_of_isStorageFunction hS hS₀ x)

/-- Willems' dynamic programming theorem: on a stationary Markov state behavior `B` with locally
integrable supply rate `s`, if `availableStorage B s x ≠ ⊤` for every `x : X`, then
`realAvailableStorage B s` is a storage function for `B` with respect to `s`. -/
theorem isStorageFunction_realAvailableStorage
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (hstat : IsStationaryStateBehavior B)
    (hloc : HasLocallyIntegrableSupply B s)
    (hfin : ∀ x, availableStorage B s x ≠ ⊤) :
    IsStorageFunction B s (realAvailableStorage B s) := by
  rw [isStorageFunction_iff]
  intro xw hxw t₁ t₂ hle
  have hloc' := hasLocallyIntegrableSupply_iff.mp hloc
  refine ⟨hloc' xw hxw t₁ t₂, ?_⟩
  let Δ : ℝ := t₂ - t₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hle
  let xw₁ : (ℝ → X) × (ℝ → W) := (shiftTraj xw.1 t₁, shiftTraj xw.2 t₁)
  have hxw₁ : xw₁ ∈ B := hstat.shift_mem hxw t₁
  have hx₁_zero : xw₁.1 0 = xw.1 t₁ := by simp [xw₁, shiftTraj_apply]
  have hx₁_Δ : xw₁.1 Δ = xw.1 t₂ := by simp [xw₁, Δ, shiftTraj_apply]
  have hint_shift : (∫ t in (0 : ℝ)..Δ, s (xw₁.2 t)) = ∫ t in t₁..t₂, s (xw.2 t) := by
    dsimp only [xw₁]
    have htr := integral_shiftTraj (fun t ↦ s (xw.2 t)) t₁ 0 Δ
    simpa only [shiftTraj_apply, zero_add, Δ, sub_add_cancel] using htr
  let M : ℝ := realAvailableStorage B s (xw.1 t₁) + ∫ t in t₁..t₂, s (xw.2 t)
  have hM_nonneg : 0 ≤ M := by
    have hstep := neg_integral_le_realAvailableStorage (hfin (xw.1 t₁)) hxw₁ hx₁_zero hΔ
    rw [hint_shift] at hstep
    dsimp only [M]
    linarith
  suffices realAvailableStorage B s (xw.1 t₂) ≤ M by
    dsimp only [M] at this
    linarith
  rw [realAvailableStorage_le_iff (hfin (xw.1 t₂)) hM_nonneg]
  intro xw₂ hxw₂ hx₂_zero T hT
  have hmatch : xw₁.1 Δ = xw₂.1 0 := hx₁_Δ.trans hx₂_zero.symm
  let xwc : (ℝ → X) × (ℝ → W) := (concatTraj xw₁.1 xw₂.1 Δ, concatTraj xw₁.2 xw₂.2 Δ)
  have hxwc : xwc ∈ B := hstat.concat_mem hxw₁ hxw₂ hΔ hmatch
  have hxwc_zero : xwc.1 0 = xw.1 t₁ := by
    change concatTraj xw₁.1 xw₂.1 Δ 0 = xw.1 t₁
    rw [concatTraj_zero_of_nonneg hΔ, hx₁_zero]
  have hsplit : (∫ t in (0 : ℝ)..(Δ + T), s (xwc.2 t)) =
      (∫ t in (0 : ℝ)..Δ, s (xw₁.2 t)) + ∫ t in (0 : ℝ)..T, s (xw₂.2 t) := by
    have hcomp : (fun t ↦ s (xwc.2 t)) =
        concatTraj (fun t ↦ s (xw₁.2 t)) (fun t ↦ s (xw₂.2 t)) Δ :=
      comp_concatTraj s xw₁.2 xw₂.2 Δ
    rw [hcomp]
    exact integral_concatTraj_of_nonneg hΔ hT (hloc' xw₁ hxw₁ 0 Δ) (hloc' xw₂ hxw₂ 0 T)
  have hbound :=
    neg_integral_le_realAvailableStorage (hfin (xw.1 t₁)) hxwc hxwc_zero (add_nonneg hΔ hT)
  rw [hsplit, hint_shift] at hbound
  dsimp only [M]
  linarith

/-- Willems' available-storage equivalence: a stationary Markov state behavior `B` with locally
integrable supply rate `s` is dissipative with respect to `s` if and only if
`availableStorage B s x ≠ ⊤` for every state `x : X`. -/
theorem isDissipativeBehavior_iff_availableStorage_ne_top
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (hstat : IsStationaryStateBehavior B)
    (hloc : HasLocallyIntegrableSupply B s) :
    IsDissipativeBehavior B s ↔ ∀ x : X, availableStorage B s x ≠ ⊤ := by
  rw [isDissipativeBehavior_iff]
  constructor
  · rintro ⟨S, hS₀, hS⟩ x
    exact availableStorage_ne_top_of_isStorageFunction hS hS₀ x
  · intro hfin
    exact ⟨realAvailableStorage B s, realAvailableStorage_nonneg B s,
      isStorageFunction_realAvailableStorage hstat hloc hfin⟩

/-! ### Grounding at global minima and zero global infimum -/

/-- If a storage function `S` attains its global minimum on `X` at `x₀`, then
`availableStorage B s x ≤ ENNReal.ofReal (S x - S x₀)` for every `x : X`. -/
theorem availableStorage_le_sub_of_isMin
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hmin : ∀ x, S x₀ ≤ S x) (x : X) :
    availableStorage B s x ≤ ENNReal.ofReal (S x - S x₀) :=
  availableStorage_le_of_isStorageFunction (hS.sub_const (S x₀))
    (fun z ↦ sub_nonneg.mpr (hmin z)) x

/-- If a storage function `S` attains its global minimum on `X` at `x₀`, then
`realAvailableStorage B s x ≤ S x - S x₀` for every `x : X`. -/
theorem realAvailableStorage_le_sub_of_isMin
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hmin : ∀ x, S x₀ ≤ S x) (x : X) :
    realAvailableStorage B s x ≤ S x - S x₀ :=
  realAvailableStorage_le_of_isStorageFunction (hS.sub_const (S x₀))
    (fun z ↦ sub_nonneg.mpr (hmin z)) x

/-- Available storage vanishes at any global minimum `x₀` of a storage function `S`. -/
theorem availableStorage_eq_zero_of_isMin
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hmin : ∀ x, S x₀ ≤ S x) :
    availableStorage B s x₀ = 0 := by
  have hle := availableStorage_le_sub_of_isMin hS hmin x₀
  rw [sub_self, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle zero_le

/-- Real available storage vanishes at any global minimum `x₀` of a storage function `S`. -/
theorem realAvailableStorage_eq_zero_of_isMin
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hmin : ∀ x, S x₀ ≤ S x) :
    realAvailableStorage B s x₀ = 0 := by
  rw [realAvailableStorage_def, availableStorage_eq_zero_of_isMin hS hmin, ENNReal.toReal_zero]

/-- Available storage vanishes at any state `x₀` where a nonnegative storage function `S` is
grounded (`S x₀ = 0`). -/
theorem availableStorage_eq_zero_of_grounded
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x) (hx₀ : S x₀ = 0) :
    availableStorage B s x₀ = 0 :=
  availableStorage_eq_zero_of_isMin hS fun x ↦ hx₀.symm ▸ hS₀ x

/-- Real available storage vanishes at any state `x₀` where a nonnegative storage function `S` is
grounded (`S x₀ = 0`). -/
theorem realAvailableStorage_eq_zero_of_grounded
    {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ} {S : X → ℝ} {x₀ : X}
    (hS : IsStorageFunction B s S) (hS₀ : ∀ x, 0 ≤ S x) (hx₀ : S x₀ = 0) :
    realAvailableStorage B s x₀ = 0 :=
  realAvailableStorage_eq_zero_of_isMin hS fun x ↦ hx₀.symm ▸ hS₀ x

/-- Tight grounding of available storage: on a nonempty state space `X`, the real available
storage of any dissipative stationary state behavior has global infimum `0`. -/
theorem sInf_range_realAvailableStorage_eq_zero
    [Nonempty X] {B : Set ((ℝ → X) × (ℝ → W))} {s : W → ℝ}
    (hstat : IsStationaryStateBehavior B)
    (hdiss : IsDissipativeBehavior B s) :
    sInf (Set.range (realAvailableStorage B s)) = 0 := by
  have hloc : HasLocallyIntegrableSupply B s := hdiss.hasLocallyIntegrableSupply
  have hfin : ∀ x, availableStorage B s x ≠ ⊤ :=
    (isDissipativeBehavior_iff_availableStorage_ne_top hstat hloc).mp hdiss
  have hSa_stor : IsStorageFunction B s (realAvailableStorage B s) :=
    isStorageFunction_realAvailableStorage hstat hloc hfin
  let m : ℝ := sInf (Set.range (realAvailableStorage B s))
  have h0_lb : (0 : ℝ) ∈ lowerBounds (Set.range (realAvailableStorage B s)) := by
    rintro y ⟨x, rfl⟩
    exact realAvailableStorage_nonneg B s x
  have hm_nonneg : 0 ≤ m :=
    le_csInf (Set.range_nonempty (realAvailableStorage B s)) h0_lb
  have hm_le : ∀ x : X, m ≤ realAvailableStorage B s x :=
    fun x ↦ csInf_le ⟨0, h0_lb⟩ (Set.mem_range_self x)
  have hshift_stor : IsStorageFunction B s (fun x ↦ realAvailableStorage B s x - m) :=
    hSa_stor.sub_const m
  have hshift_nonneg : ∀ x : X, 0 ≤ realAvailableStorage B s x - m :=
    fun x ↦ sub_nonneg.mpr (hm_le x)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hmin := realAvailableStorage_le_of_isStorageFunction hshift_stor hshift_nonneg x₀
  change m = 0
  linarith

end AvailableStorage

end PaperLib.Dynamics
