module

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Mazur Intersection Properties, Weak-Star Semidenting, and Isometric Invariance

This module defines the classical Mazur intersection property (MIP), uniform Mazur intersection
property (UMIP), hyperplane Mazur intersection property (H-MIP), uniform weak-star semidenting of
the dual unit ball, and uniformly quasicontinuous duality selections on real seminormed spaces,
together with their basic reformulations, implications, and `LinearIsometryEquiv` invariance:

* `NormedSpace.HasMazurIntersectionProperty` and
  `NormedSpace.hasMazurIntersectionProperty_iff_sInter`: separation of points outside nonempty
  closed bounded convex sets by positive-radius closed balls, and the ball-intersection formula.
* `NormedSpace.HasUniformMazurIntersectionProperty`,
  `NormedSpace.hasUniformMazurIntersectionProperty_iff_infDist`, and
  `NormedSpace.HasUniformMazurIntersectionProperty.hasMazurIntersectionProperty`: uniform radius
  and distance-halving separation, its `Metric.infDist` reformulation, and MIP implication.
* `NormedSpace.HasHyperplaneMazurIntersectionProperty` and
  `NormedSpace.HasHyperplaneMazurIntersectionProperty.hasMazurIntersectionProperty`: hyperplane MIP
  and its implication to MIP.
* `NormedSpace.IsUniformlyWeakStarSemidenting` and
  `NormedSpace.IsUniformlyQuasicontinuousDuality`: dual weak-star slice and support-selection
  conditions.
* `LinearIsometryEquiv.hasMazurIntersectionProperty_iff`,
  `LinearIsometryEquiv.hasUniformMazurIntersectionProperty_iff`, and
  `LinearIsometryEquiv.hasHyperplaneMazurIntersectionProperty_iff`: linear isometric invariance.

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Bornology

namespace NormedSpace

private lemma isClosed_translate_neg {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC : IsClosed C) (p : E) : IsClosed ((fun y ↦ -p + y) '' C) := by
  have heq : (fun y ↦ -p + y) '' C = (fun z ↦ p + z) ⁻¹' C := by
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy, fun hz ↦ ⟨p + z, hz, by simp⟩⟩
  rw [heq]
  exact hC.preimage (continuous_const.add continuous_id)

private lemma isBounded_translate_neg {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC : IsBounded C) (p : E) : IsBounded ((fun y ↦ -p + y) '' C) := by
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖ + R, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact (norm_add_le (-p) y).trans (by rw [norm_neg]; exact add_le_add le_rfl (hR y hy))

private lemma exists_strongDual_norm_eq_one_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hDne : D.Nonempty) (hDcv : Convex ℝ D) {r : ℝ} (hr : 0 < r)
    (hDr : ∀ z ∈ D, r ≤ ‖z‖) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∀ z ∈ D, r ≤ f z := by
  have hdisj : Disjoint (ball (0 : E) r) D :=
    disjoint_left.mpr fun z hz hzD ↦ not_le_of_gt (mem_ball_zero_iff.mp hz) (hDr z hzD)
  obtain ⟨f₀, u, hf₀ball, hf₀D⟩ :=
    geometric_hahn_banach_open (convex_ball 0 r) isOpen_ball hDcv hdisj
  have hu_pos : 0 < u := by simpa using hf₀ball 0 (mem_ball_self hr)
  obtain ⟨z₀, hz₀⟩ := hDne
  have hf₀ne : f₀ ≠ 0 := fun h0 ↦ by
    have := hf₀D z₀ hz₀
    simp only [h0, zero_apply] at this
    linarith
  have hf₀_pos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ hf₀ne <| by
    ext z; simpa [← h] using f₀.le_opNorm z
  have hru : r * ‖f₀‖ ≤ u := by
    by_contra! hlt
    set s : ℝ := (u / ‖f₀‖ + r) / 2
    have hlt_div : u / ‖f₀‖ < r := (div_lt_iff₀ hf₀_pos).mpr hlt
    have hs_lt : s < r := by dsimp [s]; linarith
    have hle := (StrongDual.re_apply_add_mul_norm_le_iff (f := f₀) (x := 0) (by positivity)).mpr
      fun y hy ↦ (hf₀ball y (closedBall_subset_ball hs_lt hy)).le
    simp only [map_zero, zero_add] at hle
    have hlt2 : u < s * ‖f₀‖ := (div_lt_iff₀ hf₀_pos).mp (by dsimp [s]; linarith)
    linarith
  refine ⟨‖f₀‖⁻¹ • f₀, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le), inv_mul_cancel₀ hf₀_pos.ne']
  · simp only [smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hf₀_pos]
    exact hru.trans (hf₀D z hz)

section Definitions

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` has the **Mazur intersection property** (MIP) if every nonempty
closed bounded convex set `C ⊆ E` can be separated from any point `p ∉ C` by a closed ball of
positive radius containing `C` and excluding `p`. -/
def HasMazurIntersectionProperty : Prop :=
  ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
    ∀ p : E, p ∉ C → ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ C ⊆ closedBall x₀ r₀ ∧ p ∉ closedBall x₀ r₀

/-- A real seminormed space `E` has the **uniform Mazur intersection property** (UMIP) if for
every `ε > 0` there is `K > 0` such that any nonempty closed bounded convex set `C ⊆ E` with
`diam C < 1 / ε` and any point `p` at distance `≥ ε` from `C` admit a closed ball `closedBall x₀ r₀`
with `0 < r₀ ≤ K`, `C ⊆ closedBall x₀ r₀`, and `ε / 2 ≤ dist p y` for all `y ∈ closedBall x₀ r₀`.
-/
def HasUniformMazurIntersectionProperty : Prop :=
  ∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
    diam C < 1 / ε → ∀ p : E, (∀ y ∈ C, ε ≤ dist p y) →
    ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ K ∧ C ⊆ closedBall x₀ r₀ ∧
      ∀ y ∈ closedBall x₀ r₀, ε / 2 ≤ dist p y

/-- `E` has the **hyperplane Mazur intersection property** (H-MIP) if every nonempty closed bounded
convex set `C ⊆ E` strictly separated from `0` by a unit functional `f ∈ S(E*)` (`∃ m > 0`,
`∀ x ∈ C, m ≤ f x`) lies in a positive-radius closed ball on which `f` remains bounded below by
some `m' > 0`. -/
def HasHyperplaneMazurIntersectionProperty : Prop :=
  ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
    ∀ f : StrongDual ℝ E, ‖f‖ = 1 → (∃ m : ℝ, 0 < m ∧ ∀ x ∈ C, m ≤ f x) →
    ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ C ⊆ closedBall x₀ r₀ ∧
      ∃ m' : ℝ, 0 < m' ∧ ∀ x ∈ closedBall x₀ r₀, m' ≤ f x

/-- The dual unit ball of `E` is **uniformly weak-star semidenting** if every `ε > 0` admits
`α ∈ (0, 1)` such that every `f ∈ S(E*)` lies within `ε` of some weak-star slice
`weakStarUnitBallSlice E x α` with `‖x‖ = 1` contained in `ball f ε`. -/
def IsUniformlyWeakStarSemidenting : Prop :=
  ∀ ε > 0, ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
    ∃ x : E, ‖x‖ = 1 ∧ weakStarUnitBallSlice E x α ⊆ ball f ε

/-- `E` has **uniformly quasicontinuous duality** if every `ε > 0` admits `δ > 0` such that
every `f ∈ S(E*)` admits `x ∈ S(E)` for which `‖f - g‖ < ε` whenever `y ∈ S(E)` has `‖x - y‖ < δ`
and `g ∈ unitSupportSet E y`. -/
def IsUniformlyQuasicontinuousDuality : Prop :=
  ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
    ∃ x : E, ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖x - y‖ < δ →
      ∀ g ∈ unitSupportSet E y, ‖f - g‖ < ε

variable {E}

/-- Definitional unfolding of `NormedSpace.HasMazurIntersectionProperty`. -/
theorem hasMazurIntersectionProperty_def :
    HasMazurIntersectionProperty E =
      (∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
        ∀ p : E, p ∉ C → ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧
          C ⊆ closedBall x₀ r₀ ∧ p ∉ closedBall x₀ r₀) := by rfl

/-- Definitional unfolding of `NormedSpace.HasUniformMazurIntersectionProperty`. -/
theorem hasUniformMazurIntersectionProperty_def :
    HasUniformMazurIntersectionProperty E =
      (∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C →
        Convex ℝ C → diam C < 1 / ε → ∀ p : E, (∀ y ∈ C, ε ≤ dist p y) →
        ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ K ∧ C ⊆ closedBall x₀ r₀ ∧
          ∀ y ∈ closedBall x₀ r₀, ε / 2 ≤ dist p y) := by rfl

/-- Definitional unfolding of `NormedSpace.HasHyperplaneMazurIntersectionProperty`. -/
theorem hasHyperplaneMazurIntersectionProperty_def :
    HasHyperplaneMazurIntersectionProperty E =
      (∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
        ∀ f : StrongDual ℝ E, ‖f‖ = 1 → (∃ m : ℝ, 0 < m ∧ ∀ x ∈ C, m ≤ f x) →
        ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ C ⊆ closedBall x₀ r₀ ∧
          ∃ m' : ℝ, 0 < m' ∧ ∀ x ∈ closedBall x₀ r₀, m' ≤ f x) := by rfl

/-- Definitional unfolding of `NormedSpace.IsUniformlyWeakStarSemidenting`. -/
theorem isUniformlyWeakStarSemidenting_def :
    IsUniformlyWeakStarSemidenting E =
      (∀ ε > 0, ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ weakStarUnitBallSlice E x α ⊆ ball f ε) := by rfl

/-- Definitional unfolding of `NormedSpace.IsUniformlyQuasicontinuousDuality`. -/
theorem isUniformlyQuasicontinuousDuality_def :
    IsUniformlyQuasicontinuousDuality E =
      (∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ ∀ y : E, ‖y‖ = 1 → ‖x - y‖ < δ →
          ∀ g ∈ unitSupportSet E y, ‖f - g‖ < ε) := by rfl

@[simp]
theorem hasMazurIntersectionProperty_of_subsingleton [Subsingleton E] :
    HasMazurIntersectionProperty E :=
  fun _ ⟨y, hy⟩ _ _ _ p hp ↦ (hp (Subsingleton.elim p y ▸ hy)).elim

@[simp]
theorem hasUniformMazurIntersectionProperty_of_subsingleton [Subsingleton E] :
    HasUniformMazurIntersectionProperty E := by
  intro _ _
  refine ⟨1, zero_lt_one, fun _ ⟨y, hy⟩ _ _ _ _ p hp ↦ ?_⟩
  have hle := hp y hy
  rw [Subsingleton.elim p y, dist_self] at hle
  linarith

@[simp]
theorem hasHyperplaneMazurIntersectionProperty_of_subsingleton [Subsingleton E] :
    HasHyperplaneMazurIntersectionProperty E := by
  intro _ _ _ _ _ f hf _
  have hf0 : f = 0 := by ext x; simp [Subsingleton.elim x 0]
  simp [hf0] at hf

@[simp]
theorem isUniformlyWeakStarSemidenting_of_subsingleton [Subsingleton E] :
    IsUniformlyWeakStarSemidenting E := by
  intro _ _
  refine ⟨1 / 2, by norm_num, by norm_num, fun f hf ↦ ?_⟩
  have hf0 : f = 0 := by ext x; simp [Subsingleton.elim x 0]
  simp [hf0] at hf

@[simp]
theorem isUniformlyQuasicontinuousDuality_of_subsingleton [Subsingleton E] :
    IsUniformlyQuasicontinuousDuality E := by
  intro _ _
  refine ⟨1, zero_lt_one, fun f hf ↦ ?_⟩
  have hf0 : f = 0 := by ext x; simp [Subsingleton.elim x 0]
  simp [hf0] at hf

/-- `E` has the Mazur intersection property if and only if every nonempty closed bounded convex
subset equals the intersection of all positive-radius closed balls containing it. -/
theorem hasMazurIntersectionProperty_iff_sInter :
    HasMazurIntersectionProperty E ↔
      ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C → Convex ℝ C →
        ⋂₀ {B : Set E | (∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ B = closedBall x₀ r₀) ∧ C ⊆ B} = C := by
  rw [hasMazurIntersectionProperty_def]
  constructor
  · intro h C hne hcl hbd hcv
    refine Subset.antisymm (fun p hp ↦ ?_) (subset_sInter fun _ hB ↦ hB.2)
    by_contra hpC
    obtain ⟨x₀, r₀, hr₀, hCB, hpB⟩ := h C hne hcl hbd hcv p hpC
    exact hpB (hp _ ⟨⟨x₀, r₀, hr₀, rfl⟩, hCB⟩)
  · intro h C hne hcl hbd hcv p hpC
    have hEq := h C hne hcl hbd hcv
    rw [← hEq] at hpC
    simp only [mem_sInter, not_forall] at hpC
    obtain ⟨B, ⟨⟨x₀, r₀, hr₀, rfl⟩, hCB⟩, hpB⟩ := hpC
    exact ⟨x₀, r₀, hr₀, hCB, hpB⟩

/-- Reformulation of the uniform Mazur intersection property using `Metric.infDist`. -/
theorem hasUniformMazurIntersectionProperty_iff_infDist :
    HasUniformMazurIntersectionProperty E ↔
      ∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ C : Set E, C.Nonempty → IsClosed C → IsBounded C →
        Convex ℝ C → diam C < 1 / ε → ∀ p : E, ε ≤ infDist p C →
        ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ K ∧ C ⊆ closedBall x₀ r₀ ∧
          ε / 2 ≤ infDist p (closedBall x₀ r₀) := by
  rw [hasUniformMazurIntersectionProperty_def]
  constructor <;> intro h ε hε <;> obtain ⟨K, hK, hU⟩ := h ε hε <;>
    refine ⟨K, hK, fun C hne hcl hbd hcv hdiam p hp ↦ ?_⟩
  · obtain ⟨x₀, r₀, hr₀, hr₀K, hCB, hdist⟩ :=
      hU C hne hcl hbd hcv hdiam p fun y hy ↦ (Metric.le_infDist hne).mp hp hy
    exact ⟨x₀, r₀, hr₀, hr₀K, hCB, (Metric.le_infDist (nonempty_closedBall.mpr hr₀.le)).mpr hdist⟩
  · obtain ⟨x₀, r₀, hr₀, hr₀K, hCB, hinf⟩ :=
      hU C hne hcl hbd hcv hdiam p ((Metric.le_infDist hne).mpr hp)
    exact ⟨x₀, r₀, hr₀, hr₀K, hCB, fun y hy ↦
      (Metric.le_infDist (nonempty_closedBall.mpr hr₀.le)).mp hinf hy⟩

/-- The uniform Mazur intersection property implies the Mazur intersection property. -/
theorem HasUniformMazurIntersectionProperty.hasMazurIntersectionProperty
    (h : HasUniformMazurIntersectionProperty E) : HasMazurIntersectionProperty E := by
  rw [hasUniformMazurIntersectionProperty_def] at h
  rw [hasMazurIntersectionProperty_def]
  intro C hne hcl hbd hcv p hpC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p hpC
  set ε : ℝ := min δ (1 / (diam C + 2))
  have hdiam0 : 0 ≤ diam C := diam_nonneg
  have hε_pos : 0 < ε := lt_min hδ (by positivity)
  have hε_diam : diam C < 1 / ε := by
    have h1 : ε ≤ 1 / (diam C + 2) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : diam C + 2 ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    linarith
  obtain ⟨K, -, hU⟩ := h ε hε_pos
  have hε_dist : ∀ y ∈ C, ε ≤ dist p y := fun y hy ↦ (min_le_left _ _).trans (by
    by_contra! hlt; exact hball (mem_ball'.mpr hlt) hy)
  obtain ⟨x₀, r₀, hr₀, -, hCB, hdist⟩ := hU C hne hcl hbd hcv hε_diam p hε_dist
  refine ⟨x₀, r₀, hr₀, hCB, fun hpB ↦ ?_⟩
  have := hdist p hpB
  rw [dist_self] at this
  linarith

/-- H-MIP implies MIP. -/
theorem HasHyperplaneMazurIntersectionProperty.hasMazurIntersectionProperty
    (h : HasHyperplaneMazurIntersectionProperty E) : HasMazurIntersectionProperty E := by
  rw [hasHyperplaneMazurIntersectionProperty_def] at h
  rw [hasMazurIntersectionProperty_def]
  intro C ⟨y₀, hy₀⟩ hcl hbd hcv p hpC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p hpC
  let D : Set E := (fun y ↦ -p + y) '' C
  have hDne : D.Nonempty := ⟨-p + y₀, y₀, hy₀, rfl⟩
  have hDr : ∀ z ∈ D, δ ≤ ‖z‖ := by
    rintro z ⟨y, hy, rfl⟩
    by_contra! hlt
    exact hball
      (by rw [mem_ball', dist_eq_norm, show p - y = -(-p + y) by abel, norm_neg]; exact hlt) hy
  obtain ⟨f, hf1, hfD⟩ := exists_strongDual_norm_eq_one_le hDne (hcv.translate (-p)) hδ hDr
  obtain ⟨x₁, r₁, hr₁, hDB, m', hm', hm'B⟩ := h D hDne (isClosed_translate_neg hcl p)
    (isBounded_translate_neg hbd p) (hcv.translate (-p)) f hf1 ⟨δ, hδ, hfD⟩
  refine ⟨p + x₁, r₁, hr₁, fun y hy ↦ ?_, fun hpB ↦ ?_⟩
  · simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_assoc] using
      hDB ⟨y, hy, rfl⟩
  · have h0B : (0 : E) ∈ closedBall x₁ r₁ := by
      simpa [mem_closedBall, dist_eq_norm, sub_add_cancel_left] using hpB
    have := hm'B 0 h0B
    rw [map_zero] at this
    linarith

end Definitions

end NormedSpace

namespace LinearIsometryEquiv

open Metric Set Bornology NormedSpace

private lemma norm_comp_toContinuousLinearMap {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (f : StrongDual ℝ F) :
    ‖f.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
    simpa [e.norm_map] using f.le_opNorm (e x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    simpa [e.symm.norm_map] using
      (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm y)

private lemma isBounded_preimage {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {C : Set F}
    (hC : IsBounded C) : IsBounded (e ⁻¹' C) := by
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ by rw [← e.norm_map x]; exact hR (e x) hx⟩

private lemma subset_image_closedBall {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {C : Set F} {x₀ : E} {r₀ : ℝ}
    (h : e ⁻¹' C ⊆ closedBall x₀ r₀) : C ⊆ closedBall (e x₀) r₀ := fun y hy ↦ by
  rw [mem_closedBall, ← e.symm.isometry.dist_eq, e.symm_apply_apply]
  exact h (by simpa using hy)

private lemma hasMazurIntersectionProperty_of_equiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (h : HasMazurIntersectionProperty E) :
    HasMazurIntersectionProperty F := by
  rw [hasMazurIntersectionProperty_def] at h ⊢
  intro C ⟨y₀, hy₀⟩ hcl hbd hcv p hpC
  obtain ⟨x₀, r₀, hr₀, hsub, hpB⟩ :=
    h (e ⁻¹' C) ⟨e.symm y₀, by simpa using hy₀⟩ (hcl.preimage e.continuous)
      (isBounded_preimage e hbd) (hcv.linear_preimage e.toLinearMap) (e.symm p)
      (by simpa using hpC)
  refine ⟨e x₀, r₀, hr₀, subset_image_closedBall e hsub, fun hp ↦ hpB ?_⟩
  rw [mem_closedBall, ← e.isometry.dist_eq, e.apply_symm_apply]
  exact mem_closedBall.mp hp

private lemma hasUniformMazurIntersectionProperty_of_equiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (h : HasUniformMazurIntersectionProperty E) :
    HasUniformMazurIntersectionProperty F := by
  rw [hasUniformMazurIntersectionProperty_def] at h ⊢
  intro ε hε
  obtain ⟨K, hK, hU⟩ := h ε hε
  refine ⟨K, hK, fun C ⟨y₀, hy₀⟩ hcl hbd hcv hdiam p hp ↦ ?_⟩
  have hdiam' : diam (e ⁻¹' C) = diam C := by
    rw [show e ⁻¹' C = e.symm '' C by ext x; simp [e.symm_apply_eq]]
    exact e.symm.isometry.diam_image C
  have hp' : ∀ z ∈ e ⁻¹' C, ε ≤ dist (e.symm p) z := fun z hz ↦ by
    rw [← e.isometry.dist_eq, e.apply_symm_apply]; exact hp (e z) hz
  obtain ⟨x₀, r₀, hr₀, hr₀K, hsub, hdist⟩ :=
    hU (e ⁻¹' C) ⟨e.symm y₀, by simpa using hy₀⟩ (hcl.preimage e.continuous)
      (isBounded_preimage e hbd) (hcv.linear_preimage e.toLinearMap) (hdiam'.trans_lt hdiam)
      (e.symm p) hp'
  refine ⟨e x₀, r₀, hr₀, hr₀K, subset_image_closedBall e hsub, fun y hy ↦ ?_⟩
  rw [← e.symm.isometry.dist_eq]
  refine hdist (e.symm y) ?_
  rw [mem_closedBall, ← e.isometry.dist_eq, e.apply_symm_apply]
  exact mem_closedBall.mp hy

private lemma hasHyperplaneMazurIntersectionProperty_of_equiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (h : HasHyperplaneMazurIntersectionProperty E) :
    HasHyperplaneMazurIntersectionProperty F := by
  rw [hasHyperplaneMazurIntersectionProperty_def] at h ⊢
  intro C ⟨y₀, hy₀⟩ hcl hbd hcv f hf ⟨m, hm, hmC⟩
  let f' : StrongDual ℝ E := f.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨x₀, r₀, hr₀, hsub, m', hm', hm'B⟩ :=
    h (e ⁻¹' C) ⟨e.symm y₀, by simpa using hy₀⟩ (hcl.preimage e.continuous)
      (isBounded_preimage e hbd) (hcv.linear_preimage e.toLinearMap) f'
      ((norm_comp_toContinuousLinearMap e f).trans hf) ⟨m, hm, fun x hx ↦ hmC (e x) hx⟩
  refine ⟨e x₀, r₀, hr₀, subset_image_closedBall e hsub, m', hm', fun y hy ↦ ?_⟩
  have := hm'B (e.symm y) (by
    rw [mem_closedBall, ← e.isometry.dist_eq, e.apply_symm_apply]; exact mem_closedBall.mp hy)
  simpa [f'] using this

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Mazur intersection property is invariant under linear isometric equivalence. -/
theorem hasMazurIntersectionProperty_iff (e : E ≃ₗᵢ[ℝ] F) :
    HasMazurIntersectionProperty E ↔ HasMazurIntersectionProperty F :=
  ⟨hasMazurIntersectionProperty_of_equiv e, hasMazurIntersectionProperty_of_equiv e.symm⟩

/-- The uniform Mazur intersection property is invariant under linear isometric equivalence. -/
theorem hasUniformMazurIntersectionProperty_iff (e : E ≃ₗᵢ[ℝ] F) :
    HasUniformMazurIntersectionProperty E ↔ HasUniformMazurIntersectionProperty F :=
  ⟨hasUniformMazurIntersectionProperty_of_equiv e,
    hasUniformMazurIntersectionProperty_of_equiv e.symm⟩

/-- The hyperplane Mazur intersection property is invariant under linear isometric equivalence. -/
theorem hasHyperplaneMazurIntersectionProperty_iff (e : E ≃ₗᵢ[ℝ] F) :
    HasHyperplaneMazurIntersectionProperty E ↔ HasHyperplaneMazurIntersectionProperty F :=
  ⟨hasHyperplaneMazurIntersectionProperty_of_equiv e,
    hasHyperplaneMazurIntersectionProperty_of_equiv e.symm⟩

end LinearIsometryEquiv

end
