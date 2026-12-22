module

public import PaperLib.Analysis.ODE.GlobalRay

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Autonomous Locally Lipschitz ODEs on Open Domains and the Compact-Exit Theorem

Local-to-global theory for autonomous ordinary differential equations $\dot{x} = v(x)$ of a locally
Lipschitz vector field `v : E → E` on an open subset `Ω : Set E` of a real Banach space `E`:

1. **Forward solution predicates**: `ODE.IsLocalForwardODESol` on `[0, T]`, `ODE.IsForwardODESolIco`
   on `[0, T)`, and `ODE.IsGlobalForwardODESol` on `[0, ∞)` inside `Ω`, with `_def`/`_iff`,
   continuity, interior `HasDerivAt`, right-derivative, restriction, time-shift, and exact bridge
   to `ODE.IsGlobalODESolutionIci (fun _ ↦ v) x₀ x`.
2. **Interval gluing**: `ODE.glueForward` and `ODE.IsLocalForwardODESol.glue` concatenate adjacent
   local forward solutions across a matching junction `x₂ 0 = x₁ T₁`.
3. **Locally Lipschitz uniqueness**: without completeness of `E` or openness of `Ω`, trajectories
   with the same initial state coincide on `[0, T]`, `[0, min T₁ T₂]`, `[0, T)`, and `[0, ∞)`.
4. **Local Picard–Lindelöf existence & uniform compact step**: uniform-ball existence, pointwise
   local existence, and a uniform existence step `δ > 0` across any compact `K ⊆ Ω` (staying inside
   a closed bounded neighborhood `U ⊆ Ω` with `K ⊆ interior U`, compact when `[ProperSpace E]`).
5. **Compact-Exit Theorem & Lyapunov trapping**: via `ODE.forwardExistenceSet`, either a unique
   global forward solution exists in `Ω`, or there is a finite maximal time `T_max > 0` carrying a
   unique maximal solution on `[0, T_max)` that eventually permanently exits every compact `K ⊆ Ω`
   (and blows up in norm on proper spaces when `Ω = Set.univ`). Corollaries give global existence
   and uniqueness under compact trapping and Lyapunov sublevel confinement (monotone,
   right-derivative, and Fréchet-derivative forms).
6. **Active and sharpness witnesses**: open-domain affine damping `v(z) = 1 - z` on `(0, ∞)`,
   bounded boundary exit `v(z) = 1` on `(-∞, 1)`, and Riccati blow-up `v(z) = z ^ 2` on `ℝ`.

## Main declarations

* `ODE.IsLocalForwardODESol`, `ODE.IsForwardODESolIco`, `ODE.IsGlobalForwardODESol`,
  `ODE.isGlobalForwardODESol_iff_isGlobalODESolutionIci`, `ODE.isGlobalForwardODESol_univ_iff`
* `ODE.glueForward`, `ODE.IsLocalForwardODESol.glue`
* `ODE.eqOn_Icc_of_locallyLipschitzOn`, `ODE.eqOn_Icc_min_of_locallyLipschitzOn`,
  `ODE.eqOn_Ico_of_locallyLipschitzOn`, `ODE.eqOn_Ici_of_locallyLipschitzOn`
* `ODE.exists_ball_localForwardODESol`, `ODE.exists_localForwardODESol`,
  `ODE.exists_uniform_step_of_isCompact`, `ODE.exists_uniform_step_of_isCompact_proper`
* `ODE.forwardExistenceSet`, `ODE.exists_globalForwardODESol_or_compact_exit`,
  `ODE.eventually_not_mem_of_compact_exit`, `ODE.tendsto_norm_atTop_of_compact_exit`
* `ODE.exists_globalForwardODESol_of_compact_trap`,
  `ODE.existsUnique_globalForwardODESol_of_compact_trap`
* `ODE.exists_globalForwardODESol_of_lyapunov_sublevel`,
  `ODE.exists_globalForwardODESol_of_lyapunov_deriv_nonpos`,
  `ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt`
* `ODE.exists_globalForwardODESol_affine_Ioi`, `ODE.not_exists_globalForwardODESol_const_Iio`,
  `ODE.isForwardODESolIco_riccati_sq`, `ODE.forwardExistenceSet_riccati_sq`,
  `ODE.not_exists_globalForwardODESol_riccati_sq`

## References

* Rajan Puri, *Non-uniqueness for the ab family of equations in periodic case*, arXiv:2003.09250
  (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace ODE

private lemma icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma icc_mem_nhdsWithin_Ico {a b t c : ℝ} (ht : t < c) : Icc a c ∈ 𝓝[Ico a b] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ico a b) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩

private lemma icc_left_mem_nhdsWithin_Icc {a b c t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩

private lemma icc_right_mem_nhdsWithin_Icc {a b c t : ℝ} (ht : b < t) : Icc b c ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds ht)) fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩

private lemma hasDerivWithinAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {d : E} {I J : Set ℝ} {s t : ℝ} (hmaps : MapsTo (fun u : ℝ ↦ u + s) I J)
    (hd : HasDerivWithinAt x d J (t + s)) : HasDerivWithinAt (fun u ↦ x (u + s)) d I t := by
  simpa only [one_smul, Function.comp_def] using
    hd.scomp t ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps

/-! ## 1. Autonomous Forward ODE Solution Predicates -/

section SolutionPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **local forward ODE solution** of $\dot{x} = v(x)$ on `[0, T]` inside
`Ω` with initial value `x₀` if `0 ≤ T`, `x 0 = x₀`, `x t ∈ Ω`, and
`HasDerivWithinAt x (v (x t)) (Set.Icc 0 T) t` for all `t ∈ [0, T]`. -/
def IsLocalForwardODESol (v : E → E) (Ω : Set E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v (x t)) (Icc 0 T) t

/-- Defining equality for `ODE.IsLocalForwardODESol`. -/
theorem isLocalForwardODESol_def (v : E → E) (Ω : Set E) (x₀ : E) (T : ℝ) (x : ℝ → E) :
    IsLocalForwardODESol v Ω x₀ T x = (0 ≤ T ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v (x t)) (Icc 0 T) t) := rfl

@[grind =]
theorem isLocalForwardODESol_iff {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x : ℝ → E} :
    IsLocalForwardODESol v Ω x₀ T x ↔ 0 ≤ T ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v (x t)) (Icc 0 T) t := Iff.rfl

/-- A curve `x : ℝ → E` is a **half-open forward ODE solution** of $\dot{x} = v(x)$ on `[0, T)`
inside `Ω` with initial value `x₀` if `0 < T`, `x 0 = x₀`, `x t ∈ Ω`, and
`HasDerivWithinAt x (v (x t)) (Set.Ico 0 T) t` for all `t ∈ [0, T)`. -/
def IsForwardODESolIco (v : E → E) (Ω : Set E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  0 < T ∧ x 0 = x₀ ∧ (∀ t ∈ Ico 0 T, x t ∈ Ω) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ico 0 T) t

/-- Defining equality for `ODE.IsForwardODESolIco`. -/
theorem isForwardODESolIco_def (v : E → E) (Ω : Set E) (x₀ : E) (T : ℝ) (x : ℝ → E) :
    IsForwardODESolIco v Ω x₀ T x = (0 < T ∧ x 0 = x₀ ∧ (∀ t ∈ Ico 0 T, x t ∈ Ω) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ico 0 T) t) := rfl

@[grind =]
theorem isForwardODESolIco_iff {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x : ℝ → E} :
    IsForwardODESolIco v Ω x₀ T x ↔ 0 < T ∧ x 0 = x₀ ∧ (∀ t ∈ Ico 0 T, x t ∈ Ω) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ico 0 T) t := Iff.rfl

/-- A curve `x : ℝ → E` is a **global forward ODE solution** of $\dot{x} = v(x)$ on `[0, ∞)` inside
`Ω` with initial value `x₀` if `x 0 = x₀`, `x t ∈ Ω`, and
`HasDerivWithinAt x (v (x t)) (Set.Ici 0) t` for all `t ≥ 0`. -/
def IsGlobalForwardODESol (v : E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧ ∀ t ∈ Ici 0, HasDerivWithinAt x (v (x t)) (Ici 0) t

/-- Defining equality for `ODE.IsGlobalForwardODESol`. -/
theorem isGlobalForwardODESol_def (v : E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) :
    IsGlobalForwardODESol v Ω x₀ x = (x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt x (v (x t)) (Ici 0) t) := rfl

@[grind =]
theorem isGlobalForwardODESol_iff {v : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E} :
    IsGlobalForwardODESol v Ω x₀ x ↔ x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt x (v (x t)) (Ici 0) t := Iff.rfl

variable {v : E → E} {Ω Ω' : Set E} {x₀ : E} {T T' : ℝ} {x y : ℝ → E}

namespace IsLocalForwardODESol
theorem nonneg (hx : IsLocalForwardODESol v Ω x₀ T x) : 0 ≤ T := hx.1

theorem apply_zero (hx : IsLocalForwardODESol v Ω x₀ T x) : x 0 = x₀ := hx.2.1

theorem mem_domain (hx : IsLocalForwardODESol v Ω x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ Ω := hx.2.2.1 t ht

theorem hasDerivWithinAt (hx : IsLocalForwardODESol v Ω x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt x (v (x t)) (Icc 0 T) t := hx.2.2.2 t ht

theorem continuousOn (hx : IsLocalForwardODESol v Ω x₀ T x) : ContinuousOn x (Icc 0 T) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

theorem hasDerivWithinAt_Ici (hx : IsLocalForwardODESol v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (v (x t)) (Ici t) t :=
  ((hx.hasDerivWithinAt (Ico_subset_Icc_self ht)).mono
    (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici ht.2)

theorem hasDerivAt (hx : IsLocalForwardODESol v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (v (x t)) t :=
  (hx.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem mono_domain (hx : IsLocalForwardODESol v Ω x₀ T x) (hsub : Ω ⊆ Ω') :
    IsLocalForwardODESol v Ω' x₀ T x :=
  ⟨hx.nonneg, hx.apply_zero, fun _ ht ↦ hsub (hx.mem_domain ht), hx.2.2.2⟩

theorem congr (hx : IsLocalForwardODESol v Ω x₀ T x) (hxy : EqOn y x (Icc 0 T)) :
    IsLocalForwardODESol v Ω x₀ T y :=
  ⟨hx.nonneg, (hxy ⟨le_rfl, hx.nonneg⟩).trans hx.apply_zero,
    fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht).congr hxy (hxy ht)⟩

theorem restrict_Icc (hx : IsLocalForwardODESol v Ω x₀ T x) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsLocalForwardODESol v Ω x₀ T' x :=
  ⟨h0, hx.apply_zero, fun _ ht ↦ hx.mem_domain ⟨ht.1, ht.2.trans hT'⟩,
    fun _ ht ↦ (hx.hasDerivWithinAt ⟨ht.1, ht.2.trans hT'⟩).mono (Icc_subset_Icc_right hT')⟩

theorem shift (hx : IsLocalForwardODESol v Ω x₀ T x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsLocalForwardODESol v Ω (x s) (T - s) (fun t ↦ x (t + s)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Icc 0 (T - s)) (Icc 0 T) :=
    fun _ hu ↦ ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩
  exact ⟨sub_nonneg.mpr hs.2, by simp, fun _ ht ↦ hx.mem_domain (hmaps ht),
    fun _ ht ↦ hasDerivWithinAt_shift_add hmaps (hx.hasDerivWithinAt (hmaps ht))⟩

/-- Any curve passing through `x₀ ∈ Ω` at `t = 0` is a degenerate local forward solution on
`[0, 0]`. -/
theorem of_zero (h0 : x 0 = x₀) (hx₀ : x₀ ∈ Ω) : IsLocalForwardODESol v Ω x₀ 0 x := by
  refine ⟨le_rfl, h0, fun t ht ↦ by rw [le_antisymm ht.2 ht.1, h0]; exact hx₀, fun t ht ↦ ?_⟩
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1
  rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
end IsLocalForwardODESol

namespace IsForwardODESolIco
theorem pos (hx : IsForwardODESolIco v Ω x₀ T x) : 0 < T := hx.1

theorem apply_zero (hx : IsForwardODESolIco v Ω x₀ T x) : x 0 = x₀ := hx.2.1

theorem mem_domain (hx : IsForwardODESolIco v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t ∈ Ω := hx.2.2.1 t ht

theorem hasDerivWithinAt (hx : IsForwardODESolIco v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (v (x t)) (Ico 0 T) t := hx.2.2.2 t ht

theorem continuousOn (hx : IsForwardODESolIco v Ω x₀ T x) : ContinuousOn x (Ico 0 T) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

theorem hasDerivWithinAt_Ici (hx : IsForwardODESolIco v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (v (x t)) (Ici t) t :=
  ((hx.hasDerivWithinAt ht).mono (Ico_subset_Ico_left ht.1)).mono_of_mem_nhdsWithin <|
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1, hs.2⟩

theorem hasDerivAt (hx : IsForwardODESolIco v Ω x₀ T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (v (x t)) t :=
  (hx.hasDerivWithinAt (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

theorem mono_domain (hx : IsForwardODESolIco v Ω x₀ T x) (hsub : Ω ⊆ Ω') :
    IsForwardODESolIco v Ω' x₀ T x :=
  ⟨hx.pos, hx.apply_zero, fun _ ht ↦ hsub (hx.mem_domain ht), hx.2.2.2⟩

theorem congr (hx : IsForwardODESolIco v Ω x₀ T x) (hxy : EqOn y x (Ico 0 T)) :
    IsForwardODESolIco v Ω x₀ T y :=
  ⟨hx.pos, (hxy ⟨le_rfl, hx.pos⟩).trans hx.apply_zero,
    fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht).congr hxy (hxy ht)⟩

theorem restrict_Icc (hx : IsForwardODESolIco v Ω x₀ T x) (h0 : 0 ≤ T') (hT' : T' < T) :
    IsLocalForwardODESol v Ω x₀ T' x :=
  ⟨h0, hx.apply_zero, fun _ ht ↦ hx.mem_domain ⟨ht.1, ht.2.trans_lt hT'⟩,
    fun _ ht ↦ (hx.hasDerivWithinAt ⟨ht.1, ht.2.trans_lt hT'⟩).mono
      (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT'⟩)⟩

theorem shift (hx : IsForwardODESolIco v Ω x₀ T x) {s : ℝ} (hs : s ∈ Ico 0 T) :
    IsForwardODESolIco v Ω (x s) (T - s) (fun t ↦ x (t + s)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ico 0 (T - s)) (Ico 0 T) :=
    fun _ hu ↦ ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩
  exact ⟨sub_pos.mpr hs.2, by simp, fun _ ht ↦ hx.mem_domain (hmaps ht),
    fun _ ht ↦ hasDerivWithinAt_shift_add hmaps (hx.hasDerivWithinAt (hmaps ht))⟩
end IsForwardODESolIco

namespace IsGlobalForwardODESol
theorem apply_zero (hx : IsGlobalForwardODESol v Ω x₀ x) : x 0 = x₀ := hx.1

theorem mem_domain (hx : IsGlobalForwardODESol v Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Ω := hx.2.1 t ht

theorem hasDerivWithinAt (hx : IsGlobalForwardODESol v Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (v (x t)) (Ici 0) t := hx.2.2 t ht

theorem continuousOn (hx : IsGlobalForwardODESol v Ω x₀ x) : ContinuousOn x (Ici 0) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

theorem hasDerivWithinAt_Ici (hx : IsGlobalForwardODESol v Ω x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (v (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)

theorem hasDerivAt (hx : IsGlobalForwardODESol v Ω x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (v (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem mono_domain (hx : IsGlobalForwardODESol v Ω x₀ x) (hsub : Ω ⊆ Ω') :
    IsGlobalForwardODESol v Ω' x₀ x :=
  ⟨hx.apply_zero, fun _ ht ↦ hsub (hx.mem_domain ht), hx.2.2⟩

theorem congr (hx : IsGlobalForwardODESol v Ω x₀ x) (hxy : EqOn y x (Ici 0)) :
    IsGlobalForwardODESol v Ω x₀ y :=
  ⟨(hxy le_rfl).trans hx.apply_zero, fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht).congr hxy (hxy ht)⟩

theorem restrict_Icc (hx : IsGlobalForwardODESol v Ω x₀ x) (hT : 0 ≤ T) :
    IsLocalForwardODESol v Ω x₀ T x :=
  ⟨hT, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht.1,
    fun _ ht ↦ (hx.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self⟩

theorem restrict_Ico (hx : IsGlobalForwardODESol v Ω x₀ x) (hT : 0 < T) :
    IsForwardODESolIco v Ω x₀ T x :=
  ⟨hT, hx.apply_zero, fun _ ht ↦ hx.mem_domain ht.1,
    fun _ ht ↦ (hx.hasDerivWithinAt ht.1).mono Ico_subset_Ici_self⟩

theorem shift (hx : IsGlobalForwardODESol v Ω x₀ x) {s : ℝ} (hs : 0 ≤ s) :
    IsGlobalForwardODESol v Ω (x s) (fun t ↦ x (t + s)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ici 0) (Ici 0) := fun _ hu ↦ add_nonneg hu hs
  exact ⟨by simp, fun _ ht ↦ hx.mem_domain (hmaps ht),
    fun _ ht ↦ hasDerivWithinAt_shift_add hmaps (hx.hasDerivWithinAt (hmaps ht))⟩

/-- Bridge from `ODE.IsGlobalForwardODESol` to `ODE.IsGlobalODESolutionIci`. -/
theorem to_isGlobalODESolutionIci (hx : IsGlobalForwardODESol v Ω x₀ x) :
    IsGlobalODESolutionIci (fun _ ↦ v) x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, hx.2.2⟩
end IsGlobalForwardODESol

/-- Equivalence between `ODE.IsGlobalForwardODESol` and `ODE.IsGlobalODESolutionIci` for an
autonomous vector field constrained to `Ω`. -/
theorem isGlobalForwardODESol_iff_isGlobalODESolutionIci :
    IsGlobalForwardODESol v Ω x₀ x ↔
      IsGlobalODESolutionIci (fun _ ↦ v) x₀ x ∧ ∀ t ∈ Ici 0, x t ∈ Ω :=
  ⟨fun hx ↦ ⟨hx.to_isGlobalODESolutionIci, hx.2.1⟩, fun ⟨h, hm⟩ ↦ ⟨h.apply_zero, hm, h.2.2⟩⟩

/-- On `Set.univ`, `ODE.IsGlobalForwardODESol` is equivalent to
`ODE.IsGlobalODESolutionIci (fun _ ↦ v)`. -/
@[simp]
theorem isGlobalForwardODESol_univ_iff :
    IsGlobalForwardODESol v univ x₀ x ↔ IsGlobalODESolutionIci (fun _ ↦ v) x₀ x := by
  rw [isGlobalForwardODESol_iff_isGlobalODESolutionIci]; simp

end SolutionPredicates

/-! ## 2. Gluing Adjacent Local Forward Solutions -/

section GlueDefs

variable {E : Type*}

/-- Concatenation of two forward trajectories `x₁` (on `[0, T₁]`) and `x₂` (on `[0, T₂]`, shifted
to `[T₁, T₁ + T₂]`). -/
noncomputable def glueForward (T₁ : ℝ) (x₁ x₂ : ℝ → E) (t : ℝ) : E :=
  if t ≤ T₁ then x₁ t else x₂ (t - T₁)

/-- Defining equality for `ODE.glueForward`. -/
theorem glueForward_def (T₁ : ℝ) (x₁ x₂ : ℝ → E) (t : ℝ) :
    glueForward T₁ x₁ x₂ t = if t ≤ T₁ then x₁ t else x₂ (t - T₁) := rfl

@[simp, grind =]
theorem glueForward_of_le {T₁ t : ℝ} (x₁ x₂ : ℝ → E) (ht : t ≤ T₁) :
    glueForward T₁ x₁ x₂ t = x₁ t := ite_eq_left ht

@[simp, grind =]
theorem glueForward_of_gt {T₁ t : ℝ} (x₁ x₂ : ℝ → E) (ht : T₁ < t) :
    glueForward T₁ x₁ x₂ t = x₂ (t - T₁) := ite_eq_right (not_le.mpr ht)

/-- On `[T₁, ∞)`, `glueForward T₁ x₁ x₂` agrees with the shifted curve `t ↦ x₂ (t - T₁)` when
`x₂ 0 = x₁ T₁`. -/
theorem glueForward_eq_right {T₁ t : ℝ} {x₁ x₂ : ℝ → E} (hmatch : x₂ 0 = x₁ T₁) (ht : T₁ ≤ t) :
    glueForward T₁ x₁ x₂ t = x₂ (t - T₁) :=
  ht.eq_or_lt.elim (fun h ↦ by rw [← h, glueForward_of_le _ _ le_rfl, sub_self, hmatch])
    (glueForward_of_gt _ _)

end GlueDefs

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gluing lemma**: concatenating a local forward solution `x₁` on `[0, T₁]` with a local
forward solution `x₂` on `[0, T₂]` anchored at `x₂ 0 = x₁ T₁` yields a local forward solution on
`[0, T₁ + T₂]`. Left and right derivatives agree at the junction `T₁`. -/
theorem IsLocalForwardODESol.glue {v : E → E} {Ω : Set E} {x₀ : E} {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsLocalForwardODESol v Ω x₀ T₁ x₁) (hx₂ : IsLocalForwardODESol v Ω (x₁ T₁) T₂ x₂) :
    IsLocalForwardODESol v Ω x₀ (T₁ + T₂) (glueForward T₁ x₁ x₂) := by
  let g := glueForward T₁ x₁ x₂
  have hT₁ := hx₁.nonneg; have hT₂ := hx₂.nonneg
  have hg₁ : EqOn g x₁ (Icc 0 T₁) := fun _ hs ↦ glueForward_of_le x₁ x₂ hs.2
  have hg₂ : EqOn g (fun s ↦ x₂ (s - T₁)) (Icc T₁ (T₁ + T₂)) :=
    fun _ hs ↦ glueForward_eq_right hx₂.apply_zero hs.1
  have hd_left : ∀ t ∈ Icc 0 T₁, HasDerivWithinAt g (v (g t)) (Icc 0 T₁) t := fun _ ht ↦ by
    rw [hg₁ ht]; exact (hx₁.hasDerivWithinAt ht).congr hg₁ (hg₁ ht)
  have hd_right : ∀ t ∈ Icc T₁ (T₁ + T₂),
      HasDerivWithinAt g (v (g t)) (Icc T₁ (T₁ + T₂)) t := fun t ht ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ u - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
      fun _ hu ↦ ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
    have hd : HasDerivWithinAt (fun u ↦ x₂ (u - T₁)) (v (x₂ (t - T₁))) (Icc T₁ (T₁ + T₂)) t := by
      simpa only [one_smul, Function.comp_def] using
        (hx₂.hasDerivWithinAt (hmaps ht)).scomp t
          ((hasDerivAt_id' t).sub_const T₁).hasDerivWithinAt hmaps
    rw [hg₂ ht]; exact hd.congr hg₂ (hg₂ ht)
  refine ⟨add_nonneg hT₁ hT₂, by rw [glueForward_of_le x₁ x₂ hT₁, hx₁.apply_zero],
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hle : t ≤ T₁
    · rw [glueForward_of_le x₁ x₂ hle]; exact hx₁.mem_domain ⟨ht.1, hle⟩
    · have hgt : T₁ < t := not_le.mp hle
      rw [glueForward_of_gt x₁ x₂ hgt]; exact hx₂.mem_domain ⟨by linarith, by linarith [ht.2]⟩
  · rcases lt_trichotomy t T₁ with hlt | heq | hgt
    · exact (hd_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (icc_left_mem_nhdsWithin_Icc hlt)
    · subst heq; rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
      exact (hd_left t ⟨hT₁, le_rfl⟩).union (hd_right t ⟨le_rfl, le_add_of_nonneg_right hT₂⟩)
    · exact (hd_right t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (icc_right_mem_nhdsWithin_Icc hgt)

end Gluing

/-! ## 3. Uniqueness for Locally Lipschitz Vector Fields -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-interval uniqueness**: if `v` is locally Lipschitz on `Ω` (without requiring `Ω` to
be open or `E` to be complete), any two local forward solutions on `[0, T]` in `Ω` with the same
initial value `x₀` coincide on `[0, T]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hy : IsLocalForwardODESol v Ω x₀ T y) :
    EqOn x y (Icc 0 T) := by
  let K : Set E := (x '' Icc 0 T) ∪ (y '' Icc 0 T)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn)
  have hK_sub : K ⊆ Ω := union_subset
    (by rintro _ ⟨_, ht, rfl⟩; exact hx.mem_domain ht)
    (by rintro _ ⟨_, ht, rfl⟩; exact hy.mem_domain ht)
  obtain ⟨L, hL⟩ := (hv.mono hK_sub).exists_lipschitzOnWith_of_compact hK_comp
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ v) (s := fun _ ↦ K)
    (fun _ _ ↦ hL) hx.continuousOn (fun _ ht ↦ hx.hasDerivWithinAt_Ici ht)
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hy.continuousOn (fun _ ht ↦ hy.hasDerivWithinAt_Ici ht)
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) (hx.apply_zero.trans hy.apply_zero.symm)

/-- Two local forward solutions on `[0, T₁]` and `[0, T₂]` with the same initial state coincide on
the overlap `[0, min T₁ T₂]`. -/
theorem eqOn_Icc_min_of_locallyLipschitzOn {v : E → E} {Ω : Set E} {x₀ : E} {T₁ T₂ : ℝ}
    {x y : ℝ → E} (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalForwardODESol v Ω x₀ T₁ x) (hy : IsLocalForwardODESol v Ω x₀ T₂ y) :
    EqOn x y (Icc 0 (min T₁ T₂)) :=
  eqOn_Icc_of_locallyLipschitzOn hv
    (hx.restrict_Icc (le_min hx.nonneg hy.nonneg) (min_le_left _ _))
    (hy.restrict_Icc (le_min hx.nonneg hy.nonneg) (min_le_right _ _))

/-- **Half-open uniqueness**: two forward solutions on `[0, T)` in `Ω` with the same initial state
coincide on `[0, T)`. -/
theorem eqOn_Ico_of_locallyLipschitzOn {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsForwardODESolIco v Ω x₀ T x) (hy : IsForwardODESolIco v Ω x₀ T y) :
    EqOn x y (Ico 0 T) := fun _ ht ↦
  eqOn_Icc_of_locallyLipschitzOn hv (hx.restrict_Icc ht.1 ht.2) (hy.restrict_Icc ht.1 ht.2)
    ⟨ht.1, le_rfl⟩

/-- **Global forward uniqueness**: two global forward solutions on `[0, ∞)` in `Ω` with the same
initial state coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_locallyLipschitzOn {v : E → E} {Ω : Set E} {x₀ : E} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsGlobalForwardODESol v Ω x₀ x) (hy : IsGlobalForwardODESol v Ω x₀ y) :
    EqOn x y (Ici 0) := fun _ ht ↦
  eqOn_Icc_of_locallyLipschitzOn hv (hx.restrict_Icc ht) (hy.restrict_Icc ht) ⟨ht, le_rfl⟩

end Uniqueness

/-! ## 4. Local Picard–Lindelöf Existence and Uniform Compact Step -/

section LocalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniform-ball local existence**: for a locally Lipschitz vector field `v` on an open subset
`Ω` of a real Banach space and any `z ∈ Ω`, there exist `r > 0` and `δ > 0` such that
`closedBall z (2 * r) ⊆ Ω` and every initial state `y ∈ closedBall z r` admits a local forward
solution on `[0, δ]` staying inside `closedBall z (2 * r)`. -/
theorem exists_ball_localForwardODESol {v : E → E} {Ω : Set E} {z : E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hz : z ∈ Ω) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), closedBall z (2 * r) ⊆ Ω ∧
      ∀ y ∈ closedBall z r, ∃ x : ℝ → E, IsLocalForwardODESol v (closedBall z (2 * r)) y δ x := by
  obtain ⟨K, s, hs, hlip⟩ := hv hz
  rw [hΩ.nhdsWithin_eq hz] at hs
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs (hΩ.mem_nhds hz))
  let r_val : ℝ := ρ / 2
  have hr_pos : 0 < r_val := half_pos hρ
  have h2r : 2 * r_val = ρ := by dsimp [r_val]; ring
  let a : ℝ≥0 := ⟨ρ, hρ.le⟩; let r : ℝ≥0 := ⟨r_val, hr_pos.le⟩
  let L : ℝ≥0 := K * a + ⟨‖v z‖, norm_nonneg _⟩ + 1
  have hL_pos : (0 : ℝ) < L := by positivity
  let δ : ℝ := r_val / L
  have hδ_pos : 0 < δ := div_pos hr_pos hL_pos
  have hlip_ball : LipschitzOnWith K v (closedBall z a) :=
    hlip.mono (hρ_sub.trans inter_subset_left)
  have hbound : ∀ w ∈ closedBall z a, ‖v w‖ ≤ (L : ℝ) := fun w hw ↦ by
    have hns : ‖v w - v z‖ ≤ K * ‖w - z‖ := by
      simpa only [dist_eq_norm] using hlip_ball.dist_le_mul w hw z (mem_closedBall_self hρ.le)
    have hdw : ‖w - z‖ ≤ ρ := mem_closedBall_iff_norm.mp hw
    have hL_eq : (L : ℝ) = (K : ℝ) * ρ + ‖v z‖ + 1 := rfl
    calc ‖v w‖ ≤ ‖v w - v z‖ + ‖v z‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖w - z‖ + ‖v z‖ := by linarith
      _ ≤ (K : ℝ) * ρ + ‖v z‖ := by gcongr
      _ ≤ (L : ℝ) := by linarith
  have hmul : (L : ℝ) * max (δ - 0) (0 - 0) ≤ (a : ℝ) - r := by
    rw [sub_zero, sub_self, max_eq_left hδ_pos.le, mul_div_cancel₀ r_val hL_pos.ne']
    change r_val ≤ ρ - ρ / 2; dsimp [r_val]; linarith
  let t₀ : Icc (0 : ℝ) δ := ⟨0, le_rfl, hδ_pos.le⟩
  have hpl := IsPicardLindelof.of_time_independent (t₀ := t₀) hbound hlip_ball hmul
  refine ⟨r_val, hr_pos, δ, hδ_pos, by rw [h2r]; exact hρ_sub.trans inter_subset_right,
    fun y hy ↦ ?_⟩
  have hy' : y ∈ closedBall z (r : ℝ) := hy
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hpl hy'
  refine ⟨α.compProj, hδ_pos.le, ?_, fun _ _ ↦ by
    rw [h2r]; exact α.compProj_mem_closedBall hpl.mul_max_le, fun t ht ↦ ?_⟩
  · change α.compProj t₀.val = y; rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  · refine (hasDerivWithinAt_picard_Icc t₀.property hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le)
      y ht).congr_of_mem (fun t' ht' ↦ ?_) ht
    nth_rw 1 [← hα]; rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

/-- **Local Picard–Lindelöf existence on an open domain**: if `Ω` is open, `v` is locally Lipschitz
on `Ω`, and `x₀ ∈ Ω`, then there exist `δ > 0` and a local forward solution on `[0, δ]` in `Ω`. -/
theorem exists_localForwardODESol {v : E → E} {Ω : Set E} {x₀ : E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hx₀ : x₀ ∈ Ω) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → E, IsLocalForwardODESol v Ω x₀ δ x := by
  obtain ⟨r, hr, δ, hδ, hsub, hex⟩ := exists_ball_localForwardODESol hΩ hv hx₀
  obtain ⟨x, hx⟩ := hex x₀ (mem_closedBall_self hr.le)
  exact ⟨δ, hδ, x, hx.mono_domain hsub⟩

/-- **Uniform existence step on a compact set**: given compact `K ⊆ Ω` in open `Ω` and
`LocallyLipschitzOn Ω v` on a real Banach space, there exist a uniform step size `δ > 0` and a
closed bounded neighborhood `U ⊆ Ω` of `K` (`K ⊆ interior U`) such that every `y ∈ K` admits a
local forward solution on `[0, δ]` staying inside `U`. -/
theorem exists_uniform_step_of_isCompact {v : E → E} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ > (0 : ℝ), ∃ U : Set E, IsClosed U ∧ Bornology.IsBounded U ∧ U ⊆ Ω ∧ K ⊆ interior U ∧
      ∀ y ∈ K, ∃ x : ℝ → E, IsLocalForwardODESol v U y δ x := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, zero_lt_one, ∅, isClosed_empty, Bornology.isBounded_empty, empty_subset _,
      empty_subset _, fun _ hy ↦ hy.elim⟩
  choose r hr δ hδ hsub hex using
    fun z : K ↦ exists_ball_localForwardODESol hΩ hv (hKΩ z.property)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.val (r z))
    (fun _ ↦ isOpen_ball) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hs_cov hy₀); exact ⟨z, hz⟩
  let δ₀ : ℝ := s.inf' hs_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hδ z
  let U : Set E := ⋃ z ∈ s, closedBall z.val (2 * r z)
  have hK_int : K ⊆ interior U := subset_interior_iff_mem_nhdsSet.mpr <|
    Filter.mem_of_superset ((isOpen_biUnion fun _ _ ↦ isOpen_ball).mem_nhdsSet.mpr hs_cov) <|
      iUnion₂_subset fun z hz ↦ subset_iUnion₂_of_subset z hz <|
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr z]))
  refine ⟨δ₀, hδ₀_pos, U, isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall,
    (Bornology.isBounded_biUnion_finset s).mpr fun _ _ ↦ isBounded_closedBall,
    iUnion₂_subset fun z _ ↦ hsub z, hK_int, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hs_cov hy)
  obtain ⟨x, hx⟩ := hex z y (ball_subset_closedBall hyz)
  exact ⟨x, (hx.restrict_Icc hδ₀_pos.le (Finset.inf'_le δ hz)).mono_domain
    (subset_iUnion₂_of_subset z hz Subset.rfl)⟩

/-- On a proper Banach space (in particular, any finite-dimensional real normed space), the
enlarged uniform-step neighborhood `U` in `ODE.exists_uniform_step_of_isCompact` is compact. -/
theorem exists_uniform_step_of_isCompact_proper [ProperSpace E] {v : E → E} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ > (0 : ℝ), ∃ U : Set E, IsCompact U ∧ U ⊆ Ω ∧ K ⊆ interior U ∧
      ∀ y ∈ K, ∃ x : ℝ → E, IsLocalForwardODESol v U y δ x := by
  obtain ⟨δ, hδ, U, hcl, hbdd, hsub, hint, hex⟩ := exists_uniform_step_of_isCompact hΩ hv hK hKΩ
  exact ⟨δ, hδ, U, Metric.isCompact_of_isClosed_isBounded hcl hbdd, hsub, hint, hex⟩

end LocalExistence

/-! ## 5. Maximal Forward Existence, Compact-Exit Theorem, and Lyapunov Corollaries -/

section ExitFilter

variable {E : Type*}

/-- **Permanent compact exit in filter form**: if `x` avoids `K` on `[t₀, T_max)` for some
`t₀ ∈ [0, T_max)`, then `x t ∉ K` eventually as `t → T_max⁻`. -/
theorem eventually_not_mem_of_compact_exit {T_max : ℝ} {x : ℝ → E} {K : Set E}
    (h : ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K) : ∀ᶠ t in 𝓝[<] T_max, x t ∉ K :=
  let ⟨_, ht₀, hout⟩ := h
  Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀.2) fun t ht ↦ hout t ⟨ht.1.le, ht.2⟩

end ExitFilter

section CompactExit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **forward existence set** `forwardExistenceSet v Ω x₀` of all horizons `T : ℝ` admitting a
local forward ODE solution of $\dot{x} = v(x)$ on `[0, T]` inside `Ω` starting at `x₀`. -/
def forwardExistenceSet (v : E → E) (Ω : Set E) (x₀ : E) : Set ℝ :=
  {T : ℝ | ∃ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x}

/-- Defining equality for `ODE.forwardExistenceSet`. -/
theorem forwardExistenceSet_def (v : E → E) (Ω : Set E) (x₀ : E) :
    forwardExistenceSet v Ω x₀ = {T : ℝ | ∃ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x} := rfl

@[simp, grind =]
theorem mem_forwardExistenceSet_iff {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} :
    T ∈ forwardExistenceSet v Ω x₀ ↔ ∃ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x := Iff.rfl

/-- Every element of `ODE.forwardExistenceSet` is nonnegative. -/
theorem nonneg_of_mem_forwardExistenceSet {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ}
    (hT : T ∈ forwardExistenceSet v Ω x₀) : 0 ≤ T := let ⟨_, hx⟩ := hT; hx.nonneg

/-- Whenever `x₀ ∈ Ω`, `0` belongs to `ODE.forwardExistenceSet v Ω x₀`. -/
theorem zero_mem_forwardExistenceSet {v : E → E} {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    (0 : ℝ) ∈ forwardExistenceSet v Ω x₀ := ⟨fun _ ↦ x₀, IsLocalForwardODESol.of_zero rfl hx₀⟩

/-- `ODE.forwardExistenceSet v Ω x₀` is downward-closed on `[0, ∞)`. -/
theorem icc_subset_forwardExistenceSet {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ}
    (hT : T ∈ forwardExistenceSet v Ω x₀) : Icc 0 T ⊆ forwardExistenceSet v Ω x₀ :=
  let ⟨x, hx⟩ := hT; fun _ ht ↦ ⟨x, hx.restrict_Icc ht.1 ht.2⟩

/-- **Open-endedness**: on an open set `Ω` in a Banach space with `LocallyLipschitzOn Ω v`, any
finite horizon `T ∈ forwardExistenceSet v Ω x₀` can be strictly extended to some `T' > T`. -/
theorem exists_gt_mem_forwardExistenceSet [CompleteSpace E] {v : E → E} {Ω : Set E} {x₀ : E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) {T : ℝ}
    (hT : T ∈ forwardExistenceSet v Ω x₀) : ∃ T' > T, T' ∈ forwardExistenceSet v Ω x₀ := by
  obtain ⟨x₁, hx₁⟩ := hT
  obtain ⟨δ, hδ, x₂, hx₂⟩ :=
    exists_localForwardODESol hΩ hv (hx₁.mem_domain ⟨hx₁.nonneg, le_rfl⟩)
  exact ⟨T + δ, lt_add_of_pos_right T hδ, glueForward T x₁ x₂, hx₁.glue hx₂⟩

private lemma exists_global_of_not_bddAbove {v : E → E} {Ω : Set E} {x₀ : E}
    (hv : LocallyLipschitzOn Ω v) (hunb : ¬ BddAbove (forwardExistenceSet v Ω x₀)) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x := by
  classical
  have hex_nat : ∀ n : ℕ, ∃ x : ℝ → E, IsLocalForwardODESol v Ω x₀ n x := fun n ↦ by
    obtain ⟨T, ⟨x, hx⟩, hTn⟩ := not_bddAbove_iff.mp hunb (n : ℝ)
    exact ⟨x, hx.restrict_Icc (Nat.cast_nonneg n) hTn.le⟩
  choose xN hxN using hex_nat
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (xN m) (xN n) (Icc 0 (m : ℝ)) := fun {m n} hmn ↦
    eqOn_Icc_of_locallyLipschitzOn hv (hxN m)
      ((hxN n).restrict_Icc (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn))
  let x : ℝ → E := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) n → x t = xN n t := fun n t ht ↦ by
    let m : ℕ := ⌈max t 0⌉₊ + 1
    have htm : t ∈ Icc (0 : ℝ) m :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    exact (le_total m n).elim (fun h ↦ hagree h htm) (fun h ↦ (hagree h ht).symm)
  have hlt : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  refine ⟨x, by rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, (hxN 0).apply_zero],
    fun t ht ↦ by
      rw [hx_eq (⌈t⌉₊ + 1) ⟨ht, (hlt t).le⟩]; exact (hxN _).mem_domain ⟨ht, (hlt t).le⟩,
    fun t ht ↦ ?_⟩
  let n : ℕ := ⌈t⌉₊ + 1
  have hxt : x t = xN n t := hx_eq n ⟨ht, (hlt t).le⟩
  rw [hxt]
  exact ((hxN n).hasDerivWithinAt ⟨ht, (hlt t).le⟩ |>.congr (fun _ hs ↦ hx_eq n hs)
    hxt).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici (hlt t))

/-- **Maximal forward existence and Compact-Exit Dichotomy**: on a real Banach space `E`, given
open `Ω`, `LocallyLipschitzOn Ω v`, and `x₀ ∈ Ω`, either:
1. a unique global forward solution `x` exists on `[0, ∞)` staying in `Ω`, or
2. there exist a finite maximal time `T_max > 0` (`= sSup (forwardExistenceSet v Ω x₀)`) and a
   unique maximal forward solution `x` on `[0, T_max)` in `Ω` such that
   `forwardExistenceSet v Ω x₀ = Ico 0 T_max` and for every compact `K ⊆ Ω`, `x` eventually
   permanently exits `K` before `T_max` (`∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K`). -/
theorem exists_globalForwardODESol_or_compact_exit [CompleteSpace E] {v : E → E} {Ω : Set E}
    {x₀ : E} (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hx₀ : x₀ ∈ Ω) :
    (∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v Ω x₀ y → EqOn y x (Ici 0)) ∨
    (∃ T_max > (0 : ℝ), ∃ x : ℝ → E, forwardExistenceSet v Ω x₀ = Ico 0 T_max ∧
      IsForwardODESolIco v Ω x₀ T_max x ∧
      (∀ y : ℝ → E, IsForwardODESolIco v Ω x₀ T_max y → EqOn y x (Ico 0 T_max)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω →
        ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K) := by
  classical
  by_cases hbdd : BddAbove (forwardExistenceSet v Ω x₀)
  · right
    let S := forwardExistenceSet v Ω x₀
    let T_max : ℝ := sSup S
    have h0S : (0 : ℝ) ∈ S := zero_mem_forwardExistenceSet hx₀
    obtain ⟨δ₀, hδ₀, hδ₀S⟩ := exists_gt_mem_forwardExistenceSet hΩ hv h0S
    have hT_pos : 0 < T_max := hδ₀.trans_le (le_csSup hbdd hδ₀S)
    have hS_eq : S = Ico 0 T_max := by
      ext T
      refine ⟨fun hT ↦ ⟨nonneg_of_mem_forwardExistenceSet hT, ?_⟩, fun ⟨hT0, hTlt⟩ ↦ ?_⟩
      · obtain ⟨T', hTT', hT'S⟩ := exists_gt_mem_forwardExistenceSet hΩ hv hT
        exact hTT'.trans_le (le_csSup hbdd hT'S)
      · obtain ⟨U, hUS, hTU⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hTlt
        exact icc_subset_forwardExistenceSet hUS ⟨hT0, hTU.le⟩
    choose xT hxT using fun T : Ico (0 : ℝ) T_max ↦ show T.val ∈ S by rw [hS_eq]; exact T.property
    let x : ℝ → E := fun t ↦ if ht : t ∈ Ico 0 T_max then xT ⟨t, ht⟩ t else x₀
    have hx_eq : ∀ (T : Ico (0 : ℝ) T_max) {t : ℝ}, t ∈ Icc 0 T.val → x t = xT T t :=
        fun T t ht ↦ by
      have ht_ico : t ∈ Ico 0 T_max := ⟨ht.1, ht.2.trans_lt T.property.2⟩
      simp only [x, dite_eq_left ht_ico]
      exact eqOn_Icc_min_of_locallyLipschitzOn hv (hxT ⟨t, ht_ico⟩) (hxT T)
        ⟨ht.1, le_min le_rfl ht.2⟩
    have hx_sol : IsForwardODESolIco v Ω x₀ T_max x := by
      refine ⟨hT_pos, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have h0 : (0 : ℝ) ∈ Ico 0 T_max := ⟨le_rfl, hT_pos⟩
        rw [hx_eq ⟨0, h0⟩ ⟨le_rfl, le_rfl⟩, (hxT ⟨0, h0⟩).apply_zero]
      · rw [hx_eq ⟨t, ht⟩ ⟨ht.1, le_rfl⟩]; exact (hxT ⟨t, ht⟩).mem_domain ⟨ht.1, le_rfl⟩
      · let Tm : Ico (0 : ℝ) T_max :=
          ⟨(t + T_max) / 2, by linarith [ht.1, ht.2], by linarith [ht.2]⟩
        have ht_lt : t < Tm.val := by dsimp [Tm]; linarith [ht.2]
        have hxt : x t = xT Tm t := hx_eq Tm ⟨ht.1, ht_lt.le⟩
        rw [hxt]
        exact ((hxT Tm).hasDerivWithinAt ⟨ht.1, ht_lt.le⟩ |>.congr (fun _ hs ↦ hx_eq Tm hs)
          hxt).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ico ht_lt)
    refine ⟨T_max, hT_pos, x, hS_eq, hx_sol,
      fun y hy ↦ eqOn_Ico_of_locallyLipschitzOn hv hy hx_sol, fun K hK hKΩ ↦ ?_⟩
    obtain ⟨δ, hδ, U, _, _, hUΩ, _, hstep⟩ := exists_uniform_step_of_isCompact hΩ hv hK hKΩ
    refine ⟨max 0 (T_max - δ / 2), ⟨le_max_left _ _, max_lt hT_pos (by linarith)⟩,
      fun t ht htK ↦ ?_⟩
    obtain ⟨x₂, hx₂⟩ := hstep (x t) htK
    have hmem : t + δ ∈ S := ⟨glueForward t x x₂,
      (hx_sol.restrict_Icc ((le_max_left _ _).trans ht.1) ht.2).glue (hx₂.mono_domain hUΩ)⟩
    have hle : t + δ ≤ T_max := le_csSup hbdd hmem
    have : T_max - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
    linarith
  · left
    obtain ⟨x, hx⟩ := exists_global_of_not_bddAbove hv hbdd
    exact ⟨x, hx, fun y hy ↦ eqOn_Ici_of_locallyLipschitzOn hv hy hx⟩

end CompactExit

section ProperBlowUp

variable {E : Type*} [NormedAddCommGroup E]

/-- **Finite-time norm blow-up on proper spaces**: on a proper real Banach space (`Ω = Set.univ`),
any curve `x` that permanently exits every compact set before `T_max` blows up in norm as
`t → T_max⁻`. -/
theorem tendsto_norm_atTop_of_compact_exit [ProperSpace E] {T_max : ℝ} {x : ℝ → E}
    (hexit : ∀ K : Set E, IsCompact K → ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K) :
    Tendsto (fun t ↦ ‖x t‖) (𝓝[<] T_max) atTop := by
  rw [Filter.tendsto_atTop]; intro R
  filter_upwards [eventually_not_mem_of_compact_exit (hexit _ (isCompact_closedBall 0 (max R 0)))]
    with t ht
  rw [mem_closedBall_zero_iff, not_le] at ht
  exact (le_max_left R 0).trans ht.le

end ProperBlowUp

section CompactTrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-Exit Theorem (trapped-in-compact global existence)**: given open `Ω`, compact
`K ⊆ Ω`, `x₀ ∈ K`, and `LocallyLipschitzOn Ω v` on a real Banach space `E`, if every local forward
solution starting at `x₀` in `Ω` remains in `K`, then there exists a global forward solution `x`
on `[0, ∞)` staying in `K` (hence in `Ω`). -/
theorem exists_globalForwardODESol_of_compact_trap [CompleteSpace E] {v : E → E} {Ω K : Set E}
    {x₀ : E} (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ K)
    (htrap : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ ∀ t ∈ Ici 0, x t ∈ K := by
  rcases exists_globalForwardODESol_or_compact_exit hΩ hv (hKΩ hx₀) with
    ⟨x, hx, _⟩ | ⟨_, _, x, _, hx, _, hexit⟩
  · exact ⟨x, hx, fun t ht ↦ htrap t ht x (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩
  · obtain ⟨t₀, ht₀, hout⟩ := hexit K hK hKΩ
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩
      (htrap t₀ ht₀.1 x (hx.restrict_Icc ht₀.1 ht₀.2) t₀ ⟨ht₀.1, le_rfl⟩))

/-- **Compact-Exit Theorem (global existence and uniqueness under compact trapping)**: under the
hypotheses of `ODE.exists_globalForwardODESol_of_compact_trap`, the trapped global forward solution
exists and is unique on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_of_compact_trap [CompleteSpace E] {v : E → E}
    {Ω K : Set E} {x₀ : E} (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ K)
    (htrap : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ K) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v Ω x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, hxK⟩ := exists_globalForwardODESol_of_compact_trap hΩ hv hK hKΩ hx₀ htrap
  exact ⟨x, hx, hxK, fun y hy ↦ eqOn_Ici_of_locallyLipschitzOn hv hy hx⟩

/-- **Lyapunov sublevel global existence (monotone form)**: if `{z ∈ Ω | V z ≤ V x₀} ⊆ K` for
compact `K ⊆ Ω` and `V ∘ x` is antitone along every local forward solution `x` starting at `x₀` in
`Ω`, then a unique global forward solution exists in `K ⊆ Ω` with `V (x t) ≤ V x₀` for `t ≥ 0`. -/
theorem exists_globalForwardODESol_of_lyapunov_sublevel [CompleteSpace E] {v : E → E}
    {Ω K : Set E} {x₀ : E} {V : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ Ω) (hsub : {z ∈ Ω | V z ≤ V x₀} ⊆ K)
    (hmono : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x →
      AntitoneOn (V ∘ x) (Icc 0 T)) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ K) ∧
      (∀ t ∈ Ici 0, V (x t) ≤ V x₀) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v Ω x₀ y → EqOn y x (Ici 0) := by
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ K := fun T hT x hx t ht ↦
    hsub ⟨hx.mem_domain ht, by simpa [hx.apply_zero] using hmono T hT x hx ⟨le_rfl, hT⟩ ht ht.1⟩
  obtain ⟨x, hx, hxK, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    hΩ hv hK hKΩ (hsub ⟨hx₀, le_rfl⟩) htrap
  exact ⟨x, hx, hxK, fun t ht ↦ by
    simpa [hx.apply_zero] using hmono t ht x (hx.restrict_Icc ht) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht,
    huniq⟩

/-- **Lyapunov sublevel global existence (right-derivative form)**: if `V` is continuous on `Ω`,
`{z ∈ Ω | V z ≤ V x₀} ⊆ K` for compact `K ⊆ Ω`, and `V ∘ x` has a nonpositive right-hand
derivative along every local forward solution, then a unique global forward solution exists in
`K ⊆ Ω` with `V (x t) ≤ V x₀` for all `t ≥ 0`. -/
theorem exists_globalForwardODESol_of_lyapunov_deriv_nonpos [CompleteSpace E] {v : E → E}
    {Ω K : Set E} {x₀ : E} {V : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ Ω)
    (hV_cont : ContinuousOn V Ω) (hsub : {z ∈ Ω | V z ≤ V x₀} ⊆ K)
    (hVd : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω x₀ T x →
      ∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧ d ≤ 0) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ K) ∧
      (∀ t ∈ Ici 0, V (x t) ≤ V x₀) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v Ω x₀ y → EqOn y x (Ici 0) := by
  classical
  refine exists_globalForwardODESol_of_lyapunov_sublevel hΩ hv hK hKΩ hx₀ hsub ?_
  intro T hT x hx a ha b hb hab
  have hcomp : ContinuousOn (V ∘ x) (Icc a b) :=
    hV_cont.comp (hx.continuousOn.mono fun _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
      fun _ hs ↦ hx.mem_domain ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hex_d : ∀ s : ℝ, ∃ d : ℝ, s ∈ Ico a b → HasDerivWithinAt (V ∘ x) d (Ici s) s ∧ d ≤ 0 := by
    intro s
    by_cases hs : s ∈ Ico a b
    · obtain ⟨d, hd, hle⟩ := hVd T hT x hx s ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩
      exact ⟨d, fun _ ↦ ⟨hd, hle⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose d hd using hex_d
  simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using
    le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x) (V' := d) (lam := 0) hcomp
      (fun s hs ↦ (hd s hs).1) (fun s hs ↦ by simpa using (hd s hs).2) ⟨hab, le_rfl⟩

/-- **Lyapunov sublevel global existence (Fréchet-differentiable form)**: if `V : E → ℝ` has
Fréchet derivative `V' z` at every `z ∈ Ω` satisfying `V' z (v z) ≤ 0`, and `{z ∈ Ω | V z ≤ V x₀}`
is contained in a compact `K ⊆ Ω`, then a unique global forward solution exists in `K ⊆ Ω`. -/
theorem exists_globalForwardODESol_of_lyapunov_hasFDerivAt [CompleteSpace E] {v : E → E}
    {Ω K : Set E} {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hx₀ : x₀ ∈ Ω) (hsub : {z ∈ Ω | V z ≤ V x₀} ⊆ K)
    (hV' : ∀ z ∈ Ω, HasFDerivAt V (V' z) z) (hdiss : ∀ z ∈ Ω, V' z (v z) ≤ 0) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ K) ∧
      (∀ t ∈ Ici 0, V (x t) ≤ V x₀) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v Ω x₀ y → EqOn y x (Ici 0) :=
  exists_globalForwardODESol_of_lyapunov_deriv_nonpos hΩ hv hK hKΩ hx₀
    (fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt) hsub
    (fun _ _ x hx t ht ↦ ⟨V' (x t) (v (x t)),
      (hV' (x t) (hx.mem_domain (Ico_subset_Icc_self ht))).comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt_Ici ht), hdiss (x t) (hx.mem_domain (Ico_subset_Icc_self ht))⟩)

end CompactTrap

/-! ## 6. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- **Active open-domain Lyapunov witness**: for `v(z) = 1 - z` on `(0, ∞)` with `x₀ = 3 / 2`,
`V(z) = (z - 1) ^ 2` traps trajectories in `[1 / 2, 3 / 2] ⊂ (0, ∞)`, yielding a unique global
forward solution coinciding on `[0, ∞)` with `t ↦ 1 + (1 / 2) * exp (-t)`. -/
theorem exists_globalForwardODESol_affine_Ioi :
    ∃ x : ℝ → ℝ, IsGlobalForwardODESol (fun z ↦ 1 - z) (Ioi 0) (3 / 2) x ∧
      (∀ t ∈ Ici 0, x t ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
      EqOn x (fun t ↦ 1 + (1 / 2) * Real.exp (-t)) (Ici 0) := by
  have hv_lip : LocallyLipschitzOn (Ioi (0 : ℝ)) (fun z : ℝ ↦ 1 - z) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]).locallyLipschitz.locallyLipschitzOn
  let V : ℝ → ℝ := fun z ↦ (z - 1) ^ 2
  let V' : ℝ → ℝ →L[ℝ] ℝ := fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * (z - 1))
  have hsub : {z ∈ Ioi (0 : ℝ) | V z ≤ V (3 / 2)} ⊆ Icc (1 / 2 : ℝ) (3 / 2) := fun z hz ↦ by
    have hsq : (z - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have : V (3 / 2) = (1 / 2 : ℝ) ^ 2 := by dsimp [V]; norm_num
      linarith [hz.2]
    have habs : |z - 1| ≤ 1 / 2 := by
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        using Real.sqrt_le_sqrt hsq
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hV' : ∀ z ∈ Ioi (0 : ℝ), HasFDerivAt V (V' z) z := fun z _ ↦
    ((((hasDerivAt_id' z).sub_const 1).pow 2).congr_deriv (by ring)).hasFDerivAt
  have hdiss : ∀ z ∈ Ioi (0 : ℝ), V' z (1 - z) ≤ 0 := fun z _ ↦ by
    simp only [V', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    nlinarith [sq_nonneg (z - 1)]
  obtain ⟨x, hx, hxK, _, huniq⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_Ioi
    hv_lip isCompact_Icc (fun _ hz ↦ show 0 < _ by linarith [hz.1])
    (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) hsub hV' hdiss
  let y : ℝ → ℝ := fun t ↦ 1 + (1 / 2) * Real.exp (-t)
  have hy : IsGlobalForwardODESol (fun z ↦ 1 - z) (Ioi 0) (3 / 2) y :=
    ⟨by simp [y]; norm_num, fun _ _ ↦ show 0 < _ by dsimp [y]; positivity, fun t _ ↦
      ((((hasDerivAt_id' t).neg.exp).const_mul (1 / 2 : ℝ)).const_add 1).congr_deriv
        (by dsimp [y]; ring) |>.hasDerivWithinAt⟩
  exact ⟨x, hx, hxK, (huniq y hy).symm⟩

/-- **Boundary-exit sharpness witness**: the globally `0`-Lipschitz field `v(z) = 1` on `(-∞, 1)`
starting at `0` admits no global forward solution in `(-∞, 1)`, even though `x(t) = t` is bounded
on `[0, 1)`. Thus compactness inside `Ω` (not mere boundedness in `E`) is necessary. -/
theorem not_exists_globalForwardODESol_const_Iio :
    ¬ ∃ x : ℝ → ℝ, IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) (Iio 1) 0 x := by
  rintro ⟨x, hx⟩
  have hv_lip : LocallyLipschitzOn (Iio (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) :=
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz.locallyLipschitzOn
  have heq : EqOn x id (Ico 0 1) := eqOn_Ico_of_locallyLipschitzOn hv_lip
    (hx.restrict_Ico zero_lt_one)
    ⟨zero_lt_one, rfl, fun _ ht ↦ ht.2, fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt⟩
  have hlim_x : Tendsto x (𝓝[Ioo 0 1] 1) (𝓝 (x 1)) :=
    (hx.continuousOn 1 (by norm_num)).mono_left (nhdsWithin_mono 1 fun _ hs ↦ hs.1.le)
  have hlim_id : Tendsto x (𝓝[Ioo 0 1] 1) (𝓝 1) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq (Ioo_subset_Ico_self ht)).symm
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]; infer_instance
  have hx1 : x 1 = 1 := tendsto_nhds_unique hlim_x hlim_id
  have hlt : x 1 < 1 := hx.mem_domain (by norm_num)
  linarith

/-- Explicit half-open Riccati solution `t ↦ (1 - t)⁻¹` of $\dot{x} = x^2$ on `[0, 1)` starting at
`x(0) = 1`. -/
theorem isForwardODESolIco_riccati_sq :
    IsForwardODESolIco (fun z : ℝ ↦ z ^ 2) univ 1 1 (fun t ↦ (1 - t)⁻¹) := by
  refine ⟨zero_lt_one, by norm_num, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
  exact ((((hasDerivAt_id' t).const_sub (1 : ℝ)).inv hne).congr_deriv
    (by field_simp [hne])).hasDerivWithinAt

/-- The maximal forward existence set of the Riccati ODE $\dot{x} = x^2$ on `ℝ` with initial state
`x(0) = 1` is exactly `[0, 1)`. -/
theorem forwardExistenceSet_riccati_sq :
    forwardExistenceSet (fun z : ℝ ↦ z ^ 2) univ (1 : ℝ) = Ico 0 1 := by
  have hv_lip : LocallyLipschitzOn univ (fun z : ℝ ↦ z ^ 2) := fun z _ ↦ by
    refine ⟨⟨2 * (|z| + 1), by positivity⟩, ball z 1,
      nhdsWithin_univ (a := z) ▸ ball_mem_nhds z zero_lt_one,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have ha' : |a| ≤ |z| + 1 := by
      have := abs_sub_abs_le_abs_sub a z; rw [mem_ball, Real.dist_eq] at ha; linarith
    have hb' : |b| ≤ |z| + 1 := by
      have := abs_sub_abs_le_abs_sub b z; rw [mem_ball, Real.dist_eq] at hb; linarith
    calc |a ^ 2 - b ^ 2| = |a + b| * |a - b| := by rw [sq_sub_sq, abs_mul]
      _ ≤ (2 * (|z| + 1)) * |a - b| :=
          mul_le_mul_of_nonneg_right ((abs_add_le a b).trans (by linarith)) (abs_nonneg _)
  ext T
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨hx.nonneg, ?_⟩, fun ⟨hT0, hT1⟩ ↦
    ⟨fun t ↦ (1 - t)⁻¹, isForwardODESolIco_riccati_sq.restrict_Icc hT0 hT1⟩⟩
  by_contra hge
  have hx1 := hx.restrict_Icc zero_le_one (not_lt.mp hge)
  have heq : EqOn x (fun t ↦ (1 - t)⁻¹) (Ico 0 1) := fun _ ht ↦
    eqOn_Icc_of_locallyLipschitzOn hv_lip (hx1.restrict_Icc ht.1 ht.2.le)
      (isForwardODESolIco_riccati_sq.restrict_Icc ht.1 ht.2) ⟨ht.1, le_rfl⟩
  have hlim_x : Tendsto x (𝓝[Ioo 0 1] 1) (𝓝 (x 1)) :=
    (hx1.continuousOn 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have hsub_pos : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[Ioo 0 1] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by have hc : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht.2⟩
  have hblow : Tendsto x (𝓝[Ioo 0 1] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub_pos).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq (Ioo_subset_Ico_self ht)).symm
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]; infer_instance
  exact not_tendsto_atTop_of_tendsto_nhds hlim_x hblow

/-- **Finite-time blow-up sharpness witness**: the locally Lipschitz Riccati ODE $\dot{x} = x^2$
on `ℝ` with initial value `x(0) = 1` admits no global forward solution on `[0, ∞)`. -/
theorem not_exists_globalForwardODESol_riccati_sq :
    ¬ ∃ x : ℝ → ℝ, IsGlobalForwardODESol (fun z : ℝ ↦ z ^ 2) univ 1 x := by
  rintro ⟨x, hx⟩
  have hmem : (1 : ℝ) ∈ forwardExistenceSet (fun z : ℝ ↦ z ^ 2) univ 1 :=
    ⟨x, hx.restrict_Icc zero_le_one⟩
  rw [forwardExistenceSet_riccati_sq] at hmem
  exact lt_irrefl (1 : ℝ) hmem.2

end Witnesses

end ODE
