module

public import PaperLib.Optimization.Control.DiscreteISpS.Comparison

/-!
# Regional Input-to-State Practical Stability and Lyapunov Theorems

Discrete-time regional Input-to-State Practical Stability (ISpS) and Input-to-State Stability (ISS)
Lyapunov theory in the sense of Jiang–Wang (2001) and Limón–Alamo–Salas–Camacho (2006), built on
`Dynamics.IsDiscreteClassKL`, `Dynamics.uncertainRollout`, `Dynamics.disturbancePrefixSup`,
`Dynamics.invClassKInf`, and `Dynamics.IsRobustPositiveInvariantSet`:

1. **Regional and indexed ISpS predicates**: `Dynamics.IsRegionalISpS`,
   `Dynamics.IsISpSLyapunovFun`, `Dynamics.IsISpSTrajectoryBound`, and
   `Dynamics.HasIndexedISpSLyapunovAlong` with `_def` and `@[simp]` `_iff` characterizations.
2. **Interior-to-domain upper-bound extension and trajectory-indexed ISpS Lyapunov theorems**:
   `Dynamics.exists_isClassKInf_upperBound_of_interior`,
   `Dynamics.exists_uniform_isps_bound_of_indexedLyapunov`,
   `Dynamics.isISpSTrajectoryBound_of_indexedLyapunov`, and
   `Dynamics.exists_uniform_isps_bound_of_regional_indexedLyapunov`.
3. **Regional ISpS and zero-offset ISS Lyapunov theorems**:
   `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_bddAbove`,
   `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_isCompact_continuousOn`,
   `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_eq`, and
   `Dynamics.exists_regional_iss_bound_of_bddAbove`.
4. **Planar `EuclideanSpace ℝ (Fin 2)` positive and sharpness witnesses**: contractive affine
   regional ISpS witness on `closedBall 0 2`, non-tautology witnesses, and an unbounded Lyapunov
   counterexample (`Θ ≠ Γ`, `c₁ = c₂ = 0`) refuting the uniform `c = 0` ISS bound near `∂Γ`.

## Main declarations

- `Dynamics.IsRegionalISpS`, `Dynamics.IsISpSLyapunovFun`, `Dynamics.IsISpSTrajectoryBound`,
  `Dynamics.HasIndexedISpSLyapunovAlong`.
- `Dynamics.exists_isClassKInf_upperBound_of_interior`,
  `Dynamics.exists_uniform_isps_bound_of_indexedLyapunov`,
  `Dynamics.isISpSTrajectoryBound_of_indexedLyapunov`,
  `Dynamics.exists_uniform_isps_bound_of_regional_indexedLyapunov`.
- `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_bddAbove`,
  `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_isCompact_continuousOn`,
  `Dynamics.IsISpSLyapunovFun.isRegionalISpS_of_eq`,
  `Dynamics.exists_regional_iss_bound_of_bddAbove`.
- `Dynamics.exists_isISpSLyapunovFun_and_isRegionalISpS_witness_fin_two`,
  `Dynamics.exists_not_isRegionalISpS_witness_fin_two`,
  `Dynamics.exists_not_isISpSLyapunovFun_witness_fin_two`,
  `Dynamics.exists_unbounded_isISpSLyapunovFun_not_iss_fin_two`.

## References

* Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke, *Stability Properties of the Adaptive
  Horizon Multi-Stage MPC*, arXiv:2305.19448 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

/-! ## 1. Regional ISpS and Lyapunov Certificate Predicates -/

section RegionalISpSDefs

variable {E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]

/-- **Regional Input-to-State Practical Stability (ISpS)** of `x⁺ = F x d` on `Γ` relative to
nominal disturbance `d₀ ∈ Ω`: `0 ∈ Γ`, `Γ` is robust positive invariant under `Ω`, and there exist
`β ∈ IsDiscreteClassKL`, `γ ∈ ODE.IsClassK`, and `0 ≤ c` bounding every trajectory starting in
`Γ` under disturbances in `Ω`. -/
def IsRegionalISpS (F : E → D → E) (Γ : Set E) (d₀ : D) (Ω : Set D) : Prop :=
  0 ∈ Γ ∧ d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧
    ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ), IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
      ∀ x₀ ∈ Γ, ∀ d : ℕ → D, (∀ j, d j ∈ Ω) → ∀ k : ℕ,
        ‖uncertainRollout F x₀ d k‖ ≤ β ‖x₀‖ k + γ (disturbancePrefixSup d d₀ k) + c

/-- Definitional characterization of `Dynamics.IsRegionalISpS`. -/
theorem isRegionalISpS_def (F : E → D → E) (Γ : Set E) (d₀ : D) (Ω : Set D) :
    IsRegionalISpS F Γ d₀ Ω = (0 ∈ Γ ∧ d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧
      ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ), IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
        ∀ x₀ ∈ Γ, ∀ d : ℕ → D, (∀ j, d j ∈ Ω) → ∀ k : ℕ,
          ‖uncertainRollout F x₀ d k‖ ≤ β ‖x₀‖ k + γ (disturbancePrefixSup d d₀ k) + c) := by
  rfl

@[simp, grind =] theorem isRegionalISpS_iff {F : E → D → E} {Γ : Set E} {d₀ : D} {Ω : Set D} :
    IsRegionalISpS F Γ d₀ Ω ↔ 0 ∈ Γ ∧ d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧
      ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ), IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
        ∀ x₀ ∈ Γ, ∀ d : ℕ → D, (∀ j, d j ∈ Ω) → ∀ k : ℕ,
          ‖uncertainRollout F x₀ d k‖ ≤ β ‖x₀‖ k + γ (disturbancePrefixSup d d₀ k) + c := Iff.rfl

/-- **ISpS Lyapunov function in `Γ`** (Limón–Alamo–Salas–Camacho, 2006): `d₀ ∈ Ω`, `Γ` is robust
positive invariant under `Ω`, `Θ ⊆ Γ` is compact with `(0 : E) ∈ interior Θ`, and `V` satisfies
a `K_∞` lower bound on `Γ`, a `K_∞ + c₁` upper bound on `Θ`, and an ISpS descent bound on
`Γ × Ω`. -/
def IsISpSLyapunovFun (F : E → D → E) (Γ Θ : Set E) (d₀ : D) (Ω : Set D) (V : E → ℝ) : Prop :=
  d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧ Θ ⊆ Γ ∧ IsCompact Θ ∧
    (0 : E) ∈ interior Θ ∧ ∃ (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ : ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖ + c₁) ∧
      (∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - d₀‖ + c₂)

/-- Definitional characterization of `Dynamics.IsISpSLyapunovFun`. -/
theorem isISpSLyapunovFun_def (F : E → D → E) (Γ Θ : Set E) (d₀ : D) (Ω : Set D) (V : E → ℝ) :
    IsISpSLyapunovFun F Γ Θ d₀ Ω V =
      (d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧ Θ ⊆ Γ ∧ IsCompact Θ ∧
        (0 : E) ∈ interior Θ ∧ ∃ (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ : ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
          0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖ + c₁) ∧
          (∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - d₀‖ + c₂)) := by rfl

@[simp, grind =] theorem isISpSLyapunovFun_iff {F : E → D → E} {Γ Θ : Set E} {d₀ : D}
    {Ω : Set D} {V : E → ℝ} :
    IsISpSLyapunovFun F Γ Θ d₀ Ω V ↔
      d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet F univ Ω Γ ∧ Θ ⊆ Γ ∧ IsCompact Θ ∧
        (0 : E) ∈ interior Θ ∧ ∃ (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ : ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
          0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖ + c₁) ∧
          (∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - d₀‖ + c₂) := Iff.rfl

/-- Trajectory-level ISpS bound for a single discrete-time state/disturbance pair `(x, d)` relative
to nominal disturbance `d₀`. -/
def IsISpSTrajectoryBound (x : ℕ → E) (d : ℕ → D) (d₀ : D) : Prop :=
  ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ), IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
    ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c

/-- Definitional characterization of `Dynamics.IsISpSTrajectoryBound`. -/
theorem isISpSTrajectoryBound_def (x : ℕ → E) (d : ℕ → D) (d₀ : D) :
    IsISpSTrajectoryBound x d d₀ = (∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
      ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c) := by rfl

@[simp, grind =] theorem isISpSTrajectoryBound_iff {x : ℕ → E} {d : ℕ → D} {d₀ : D} :
    IsISpSTrajectoryBound x d d₀ ↔ ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧
      ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c := Iff.rfl

/-- Indexed ISpS Lyapunov certificate along a trajectory `(x, d)` with time-indexed Lyapunov values
`V : ℕ → ℝ` (e.g. `V_k = V_{N_k}(x_k)` in adaptive-horizon MPC). -/
def HasIndexedISpSLyapunovAlong (x : ℕ → E) (d : ℕ → D) (d₀ : D) (V : ℕ → ℝ)
    (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ M : ℝ) : Prop :=
  ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ k : ℕ, α₁ ‖x k‖ ≤ V k) ∧ (∀ k : ℕ, V k ≤ min M (α₂ ‖x k‖ + c₁)) ∧
    (∀ k : ℕ, V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂)

/-- Definitional characterization of `Dynamics.HasIndexedISpSLyapunovAlong`. -/
theorem hasIndexedISpSLyapunovAlong_def (x : ℕ → E) (d : ℕ → D) (d₀ : D) (V : ℕ → ℝ)
    (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ M : ℝ) :
    HasIndexedISpSLyapunovAlong x d d₀ V α₁ α₂ α₃ σ c₁ c₂ M =
      (ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ k : ℕ, α₁ ‖x k‖ ≤ V k) ∧ (∀ k : ℕ, V k ≤ min M (α₂ ‖x k‖ + c₁)) ∧
        (∀ k : ℕ, V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂)) := by rfl

@[simp, grind =] theorem hasIndexedISpSLyapunovAlong_iff {x : ℕ → E} {d : ℕ → D} {d₀ : D}
    {V : ℕ → ℝ} {α₁ α₂ α₃ σ : ℝ → ℝ} {c₁ c₂ M : ℝ} :
    HasIndexedISpSLyapunovAlong x d d₀ V α₁ α₂ α₃ σ c₁ c₂ M ↔
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ k : ℕ, α₁ ‖x k‖ ≤ V k) ∧ (∀ k : ℕ, V k ≤ min M (α₂ ‖x k‖ + c₁)) ∧
        (∀ k : ℕ, V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂) := Iff.rfl

end RegionalISpSDefs

/-! ## 2. Interior Extension and Regional / Trajectory-Indexed ISpS Lyapunov Theorems -/

section RegionalISpSTheorems

private lemma exists_isClassKInf_add_linear_of_interior {E : Type*} [NormedAddCommGroup E]
    {Θ : Set E} {α₂ : ℝ → ℝ} (hα₂ : ODE.IsClassKInf α₂) (h0 : (0 : E) ∈ interior Θ) (M : ℝ) :
    ∃ α₂' : ℝ → ℝ, ODE.IsClassKInf α₂' ∧
      ∀ (x : E) (v c₁ : ℝ), 0 ≤ c₁ → (x ∈ Θ → v ≤ α₂ ‖x‖ + c₁) → v ≤ M → v ≤ α₂' ‖x‖ + c₁ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let slope : ℝ := max M 1 / r
  have hslope : 0 < slope := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hr
  refine ⟨fun s ↦ α₂ s + slope * s, hα₂.add (ODE.isClassKInf_mul_left hslope),
    fun x v c₁ hc₁ hΘ hM ↦ ?_⟩
  by_cases hxr : ‖x‖ < r
  · have hxΘ : x ∈ Θ := hball (by simpa [Metric.mem_ball, dist_zero_right] using hxr)
    linarith [hΘ hxΘ, mul_nonneg hslope.le (norm_nonneg x)]
  · have hrx : r ≤ ‖x‖ := not_lt.mp hxr
    have h1_le : max M 1 ≤ slope * ‖x‖ := by
      calc max M 1 = slope * r := by dsimp [slope]; field_simp [hr.ne']
        _ ≤ slope * ‖x‖ := mul_le_mul_of_nonneg_left hrx hslope.le
    linarith [hM, le_max_left M 1, hα₂.isClassK.nonneg (norm_nonneg x)]

/-- **Interior-to-domain upper-bound extension**: a local upper bound `V x ≤ α₂ ‖x‖ + c₁` on a
set `Θ` with `0 ∈ interior Θ` together with a global ceiling `V x ≤ M` on `Γ` yields an upgraded
`ODE.IsClassKInf` function `α₂'` satisfying `V x ≤ α₂' ‖x‖ + c₁` for all `x ∈ Γ` (preserving the
offset `c₁`). -/
theorem exists_isClassKInf_upperBound_of_interior {E : Type*} [NormedAddCommGroup E]
    {Γ Θ : Set E} {V : E → ℝ} {α₂ : ℝ → ℝ} {c₁ M : ℝ}
    (hα₂ : ODE.IsClassKInf α₂) (h0 : (0 : E) ∈ interior Θ) (hc₁ : 0 ≤ c₁)
    (hΘ : ∀ x ∈ Θ, V x ≤ α₂ ‖x‖ + c₁) (hM : ∀ x ∈ Γ, V x ≤ M) :
    ∃ α₂' : ℝ → ℝ, ODE.IsClassKInf α₂' ∧ ∀ x ∈ Γ, V x ≤ α₂' ‖x‖ + c₁ := by
  obtain ⟨α₂', hα₂', hbd⟩ := exists_isClassKInf_add_linear_of_interior hα₂ h0 M
  exact ⟨α₂', hα₂', fun x hx ↦ hbd x (V x) c₁ hc₁ (hΘ x) (hM x hx)⟩

/-! ### Private contraction-envelope construction for discrete ISpS Lyapunov descent -/

private noncomputable def ispsRawStep (α₄ : ℝ → ℝ) (s : ℝ) : ℝ :=
  s - (1 / 2) * min (α₄ s) s

private noncomputable def ispsSupStep (α₄ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (ispsRawStep α₄ '' Icc 0 s)

private noncomputable def ispsEnvelope (α₄ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (ispsSupStep α₄ s + s) / 2

private lemma ispsRawStep_continuousOn {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    ContinuousOn (ispsRawStep α₄) (Ici 0) :=
  continuousOn_id.sub
    (continuousOn_const.mul fun x hx ↦ (hα₄.isClassK.continuousOn x hx).min (continuousOn_id x hx))

private lemma ispsRawStep_zero {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    ispsRawStep α₄ 0 = 0 := by simp [ispsRawStep, hα₄.isClassK.map_zero]

private lemma ispsRawStep_lt_self {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) {s : ℝ} (hs : 0 < s) :
    ispsRawStep α₄ s < s := by
  have hm : 0 < min (α₄ s) s := lt_min (hα₄.isClassK.pos hs) hs
  dsimp only [ispsRawStep]; linarith

private lemma ispsSupStep_attained {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u ∈ Icc 0 s, ispsSupStep α₄ s = ispsRawStep α₄ u ∧
      ∀ t ∈ Icc 0 s, ispsRawStep α₄ t ≤ ispsSupStep α₄ s := by
  have hg_cont : ContinuousOn (ispsRawStep α₄) (Icc 0 s) :=
    (ispsRawStep_continuousOn hα₄).mono Icc_subset_Ici_self
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs⟩ hg_cont
  have hne : (ispsRawStep α₄ '' Icc 0 s).Nonempty := ⟨ispsRawStep α₄ 0, 0, ⟨le_rfl, hs⟩, rfl⟩
  have hbdd : BddAbove (ispsRawStep α₄ '' Icc 0 s) :=
    (isCompact_Icc.image_of_continuousOn hg_cont).isBounded.bddAbove
  have heq : ispsSupStep α₄ s = ispsRawStep α₄ u :=
    le_antisymm (csSup_le hne fun _ ⟨t, ht, h⟩ ↦ h ▸ hmax ht) (le_csSup hbdd ⟨u, hu, rfl⟩)
  exact ⟨u, hu, heq, fun t ht ↦ heq ▸ hmax ht⟩

private lemma ispsSupStep_zero {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    ispsSupStep α₄ 0 = 0 := by
  obtain ⟨u, hu, heq, _⟩ := ispsSupStep_attained hα₄ le_rfl
  rw [heq, le_antisymm hu.2 hu.1, ispsRawStep_zero hα₄]

private lemma ispsSupStep_monotoneOn {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    MonotoneOn (ispsSupStep α₄) (Ici 0) := fun a ha b _ hab ↦ by
  obtain ⟨u, hu, heq, _⟩ := ispsSupStep_attained hα₄ ha
  obtain ⟨_, _, _, hmax_b⟩ := ispsSupStep_attained hα₄ (ha.trans hab)
  rw [heq]; exact hmax_b u ⟨hu.1, hu.2.trans hab⟩

private lemma ispsSupStep_continuousOn {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    ContinuousOn (ispsSupStep α₄) (Ici 0) := fun s₀ hs₀ ↦ by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hunif : UniformContinuousOn (ispsRawStep α₄) (Icc 0 (s₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((ispsRawStep_continuousOn hα₄).mono Icc_subset_Ici_self)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  have hgap : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ s₀ + 1 → b - a < δ →
      ispsSupStep α₄ b - ispsSupStep α₄ a < ε := fun {a b} ha hab hb hba ↦ by
    obtain ⟨u, hu, heq_b, _⟩ := ispsSupStep_attained hα₄ (ha.trans hab)
    obtain ⟨_, _, _, hmax_a⟩ := ispsSupStep_attained hα₄ ha
    let v : ℝ := min u a
    have hv : v ∈ Icc 0 a := ⟨le_min hu.1 ha, min_le_right _ _⟩
    have huv_dist : dist u v < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total u a with hua | hau
      · simp [v, hua, hδ]
      · simp [v, hau]; linarith [hu.2]
    have hdiff := hδ_unif u ⟨hu.1, hu.2.trans hb⟩ v ⟨hv.1, hv.2.trans (hab.trans hb)⟩ huv_dist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith [hmax_a v hv]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hdist ↦ ?_⟩
  have h1 : |s - s₀| < min δ 1 := by simpa [Real.dist_eq] using hdist
  have hs_le : s ≤ s₀ + 1 := by linarith [(abs_lt.mp h1).2, min_le_right δ 1]
  have hs_diff : |s - s₀| < δ := h1.trans_le (min_le_left δ 1)
  rw [Real.dist_eq]
  rcases le_total s s₀ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr ((ispsSupStep_monotoneOn hα₄) hs hs₀ hle)), neg_sub]
    exact hgap hs hle (by linarith) (by linarith [(abs_lt.mp hs_diff).1])
  · rw [abs_of_nonneg (sub_nonneg.mpr ((ispsSupStep_monotoneOn hα₄) hs₀ hs hle))]
    exact hgap hs₀ hle hs_le (by linarith [(abs_lt.mp hs_diff).2])

private lemma ispsEnvelope_props {α₄ : ℝ → ℝ} (hα₄ : ODE.IsClassKInf α₄) :
    ContinuousOn (ispsEnvelope α₄) (Ici 0) ∧ ispsEnvelope α₄ 0 = 0 ∧
      StrictMonoOn (ispsEnvelope α₄) (Ici 0) ∧ (∀ s : ℝ, 0 < s → ispsEnvelope α₄ s < s) ∧
      (∀ s : ℝ, 0 ≤ s → s - (1 / 2) * α₄ s ≤ ispsEnvelope α₄ s) := by
  refine ⟨((ispsSupStep_continuousOn hα₄).add continuousOn_id).div_const 2,
    by simp [ispsEnvelope, ispsSupStep_zero hα₄], fun a ha b hb hab ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · have hm : ispsSupStep α₄ a ≤ ispsSupStep α₄ b := (ispsSupStep_monotoneOn hα₄) ha hb hab.le
    dsimp only [ispsEnvelope]; linarith
  · obtain ⟨u, hu, heq, _⟩ := ispsSupStep_attained hα₄ hs.le
    have hsup_lt : ispsSupStep α₄ s < s := by
      rw [heq]
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · rwa [ispsRawStep_zero hα₄]
      · exact (ispsRawStep_lt_self hα₄ hu_pos).trans_le hu.2
    dsimp only [ispsEnvelope]; linarith
  · obtain ⟨_, _, _, hmax⟩ := ispsSupStep_attained hα₄ hs
    have hraw_sup : ispsRawStep α₄ s ≤ ispsSupStep α₄ s := hmax s ⟨hs, le_rfl⟩
    have hmin_nn : 0 ≤ min (α₄ s) s := le_min (hα₄.isClassK.nonneg hs) hs
    have hraw_self : ispsRawStep α₄ s ≤ s := by dsimp only [ispsRawStep]; linarith
    have hmin_le : min (α₄ s) s ≤ α₄ s := min_le_left _ _
    dsimp only [ispsEnvelope, ispsRawStep] at hraw_sup hraw_self ⊢
    linarith

private lemma exists_isps_bound_of_seq {E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]
    {d₀ : D} {α₁ α₂ α₃ σ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hα₃ : ODE.IsClassKInf α₃)
    (hσ : ODE.IsClassK σ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧ (c₁ = 0 → c₂ = 0 → c = 0) ∧
      ∀ (x : ℕ → E) (d : ℕ → D) (V : ℕ → ℝ),
        (∀ k : ℕ, α₁ ‖x k‖ ≤ V k) → (∀ k : ℕ, V k ≤ α₂ ‖x k‖ + c₁) →
        (∀ k : ℕ, V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂) →
        ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c := by
  let α₄ : ℝ → ℝ := α₃ ∘ invClassKInf α₂ hα₂
  have hα₄ : ODE.IsClassKInf α₄ := hα₃.comp (isClassKInf_invClassKInf hα₂)
  obtain ⟨hη_cont, hη_zero, hη_mono, hη_dec, hη_lb⟩ := ispsEnvelope_props hα₄
  let η : ℝ → ℝ := ispsEnvelope α₄
  have hη_KL : IsDiscreteClassKL (fun r (k : ℕ) ↦ η^[k] r) :=
    isDiscreteClassKL_of_iterate hη_cont hη_zero hη_mono hη_dec
  let ψ : ℝ → ℝ := fun s ↦ invClassKInf α₄ hα₄ (2 * s) + s
  have hψ : ODE.IsClassKInf ψ :=
    ((isClassKInf_invClassKInf hα₄).comp (ODE.isClassKInf_mul_left two_pos)).add ODE.isClassKInf_id
  let β : ℝ → ℕ → ℝ := fun r k ↦ invClassKInf α₁ hα₁ (3 * η^[k] (α₂ r))
  let γ : ℝ → ℝ := fun s ↦ invClassKInf α₁ hα₁ (3 * ψ (2 * σ s))
  let c : ℝ := invClassKInf α₁ hα₁ (3 * (ψ (2 * c₂) + c₁))
  have hβ_KL : IsDiscreteClassKL β :=
    ((hη_KL.comp_left hα₂.isClassK).const_mul (by norm_num)).comp_outer
      (isClassKInf_invClassKInf hα₁).isClassK
  have hγ_K : ODE.IsClassK γ :=
    (isClassKInf_invClassKInf hα₁).isClassK.comp
      ((hψ.isClassK.comp ((ODE.isClassK_mul_left two_pos).comp hσ)).const_mul (by norm_num))
  have hc_nn : 0 ≤ c :=
    (isClassKInf_invClassKInf hα₁).isClassK.nonneg
      (mul_nonneg (by norm_num) (add_nonneg (hψ.isClassK.nonneg (by linarith)) hc₁))
  have hc_zero : c₁ = 0 → c₂ = 0 → c = 0 := fun hc₁0 hc₂0 ↦ by
    simp [c, ψ, hc₁0, hc₂0, invClassKInf_zero]
  refine ⟨β, γ, c, hβ_KL, hγ_K, hc_nn, hc_zero, fun x d V hlow hup hdesc k ↦ ?_⟩
  let Δ : ℝ := σ (disturbancePrefixSup d d₀ k) + c₂
  have hΔ_nn : 0 ≤ Δ := add_nonneg (hσ.nonneg (disturbancePrefixSup_nonneg d d₀ k)) hc₂
  let B : ℝ := ψ Δ
  have hB_nn : 0 ≤ B := hψ.isClassK.nonneg hΔ_nn
  let W : ℕ → ℝ := fun j ↦ max (V j - c₁) 0
  have hW_nn : ∀ j : ℕ, 0 ≤ W j := fun j ↦ le_max_right _ _
  have hW_step : ∀ j < k, W (j + 1) ≤ max (η (W j)) B := fun j hjk ↦ by
    have hα₄_le : α₄ (W j) ≤ α₃ ‖x j‖ := by
      have hinv : invClassKInf α₂ hα₂ (W j) ≤ ‖x j‖ := by
        simpa [invClassKInf_apply hα₂ (norm_nonneg (x j))] using
          (invClassKInf_strictMonoOn hα₂).monotoneOn (hW_nn j) (hα₂.isClassK.nonneg (norm_nonneg _))
            (max_le (sub_le_iff_le_add.mpr (hup j)) (hα₂.isClassK.nonneg (norm_nonneg _)))
      exact hα₃.isClassK.monotoneOn (invClassKInf_mem_Ici hα₂ (hW_nn j)) (norm_nonneg _) hinv
    have hσ_le : σ ‖d j - d₀‖ ≤ σ (disturbancePrefixSup d d₀ k) :=
      hσ.monotoneOn (norm_nonneg _) (disturbancePrefixSup_nonneg d d₀ k)
        (norm_sub_le_disturbancePrefixSup d d₀ hjk)
    have hV_diff : V (j + 1) - c₁ ≤ W j - α₄ (W j) + Δ := by
      linarith [hdesc j, le_max_left (V j - c₁) 0]
    refine max_le ?_ (le_max_of_le_right hB_nn)
    rcases le_or_gt (W j) (invClassKInf α₄ hα₄ (2 * Δ)) with hle | hgt
    · have h1 : V (j + 1) - c₁ ≤ B := by
        have hα₄_nn : 0 ≤ α₄ (W j) := hα₄.isClassK.nonneg (hW_nn j)
        dsimp only [B, ψ]; linarith
      exact le_max_of_le_right h1
    · have h2Δ : 2 * Δ < α₄ (W j) := by
        simpa [apply_invClassKInf hα₄ (by linarith : (0 : ℝ) ≤ 2 * Δ)] using
          hα₄.isClassK.strictMonoOn (invClassKInf_mem_Ici hα₄ (by linarith)) (hW_nn j) hgt
      exact le_max_of_le_left (hV_diff.trans (by linarith [hη_lb (W j) (hW_nn j)]))
  have hW_bound : ∀ j ≤ k, W j ≤ max (η^[j] (W 0)) B := fun j hjk ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hjk
      have hη_mono' : η (W j) ≤ η (max (η^[j] (W 0)) B) :=
        hη_mono.monotoneOn (hW_nn j) (le_max_of_le_right hB_nn) (ih hj_le)
      have hη_max : η (max (η^[j] (W 0)) B) = max (η (η^[j] (W 0))) (η B) :=
        hη_mono.monotoneOn.map_max (hη_KL.nonneg (hW_nn 0) j) hB_nn
      have hηB : η B ≤ B := by
        rcases eq_or_lt_of_le hB_nn with h0 | hpos
        · rw [← h0]; exact hη_zero.le
        · exact (hη_dec B hpos).le
      calc W (j + 1) ≤ max (η (W j)) B := hW_step j hjk
        _ ≤ max (max (η (η^[j] (W 0))) (η B)) B := max_le_max_right B (hη_mono'.trans_eq hη_max)
        _ ≤ max (max (η^[j + 1] (W 0)) B) B := by
            rw [Function.iterate_succ_apply']; exact max_le_max_right B (max_le_max_left _ hηB)
        _ = max (η^[j + 1] (W 0)) B := by rw [max_assoc, max_self]
  have hW0_le : W 0 ≤ α₂ ‖x 0‖ :=
    max_le (sub_le_iff_le_add.mpr (hup 0)) (hα₂.isClassK.nonneg (norm_nonneg _))
  have hη_W0 : η^[k] (W 0) ≤ η^[k] (α₂ ‖x 0‖) := hη_KL.mono_left (hW_nn 0) hW0_le k
  have hB_le : B ≤ ψ (2 * σ (disturbancePrefixSup d d₀ k)) + ψ (2 * c₂) :=
    hψ.apply_add_le (hσ.nonneg (disturbancePrefixSup_nonneg d d₀ k)) hc₂
  have hV_k : α₁ ‖x k‖ ≤ η^[k] (α₂ ‖x 0‖) + ψ (2 * σ (disturbancePrefixSup d d₀ k)) +
      (ψ (2 * c₂) + c₁) := by
    have hk_bound := hW_bound k le_rfl
    have hmax_sum : max (η^[k] (W 0)) B ≤ η^[k] (W 0) + B :=
      max_le (le_add_of_nonneg_right hB_nn) (le_add_of_nonneg_left (hη_KL.nonneg (hW_nn 0) k))
    linarith [hlow k, le_max_left (V k - c₁) 0]
  have hinv_k : ‖x k‖ ≤ invClassKInf α₁ hα₁
      (η^[k] (α₂ ‖x 0‖) + ψ (2 * σ (disturbancePrefixSup d d₀ k)) + (ψ (2 * c₂) + c₁)) :=
    le_invClassKInf_of_le hα₁ (norm_nonneg _)
      (add_nonneg (add_nonneg (hη_KL.nonneg (hα₂.isClassK.nonneg (norm_nonneg _)) k)
        (hψ.isClassK.nonneg (by linarith [hσ.nonneg (disturbancePrefixSup_nonneg d d₀ k)])))
        (add_nonneg (hψ.isClassK.nonneg (by linarith)) hc₁)) hV_k
  exact hinv_k.trans ((isClassKInf_invClassKInf hα₁).apply_add_add_le
    (hη_KL.nonneg (hα₂.isClassK.nonneg (norm_nonneg _)) k)
    (hψ.isClassK.nonneg (by linarith [hσ.nonneg (disturbancePrefixSup_nonneg d d₀ k)]))
    (add_nonneg (hψ.isClassK.nonneg (by linarith)) hc₁))

/-- **Uniform indexed ISpS Lyapunov theorem**: any family of trajectories `(x, d, V)` satisfying
`HasIndexedISpSLyapunovAlong` with fixed `(α₁, α₂, α₃, σ, c₁, c₂)` obeys a uniform ISpS bound
with `(β, γ, c)` depending solely on `(α₁, α₂, α₃, σ, c₁, c₂)` (and `c = 0` when `c₁ = c₂ = 0`). -/
theorem exists_uniform_isps_bound_of_indexedLyapunov {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D] {d₀ : D}
    {α₁ α₂ α₃ σ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hα₃ : ODE.IsClassKInf α₃)
    (hσ : ODE.IsClassK σ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧ (c₁ = 0 → c₂ = 0 → c = 0) ∧
      ∀ (x : ℕ → E) (d : ℕ → D) (V : ℕ → ℝ) (M : ℝ),
        HasIndexedISpSLyapunovAlong x d d₀ V α₁ α₂ α₃ σ c₁ c₂ M →
        ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c := by
  obtain ⟨β, γ, c, hβ, hγ, hc, hc0, hbd⟩ :=
    exists_isps_bound_of_seq (E := E) (D := D) (d₀ := d₀) hα₁ hα₂ hα₃ hσ hc₁ hc₂
  exact ⟨β, γ, c, hβ, hγ, hc, hc0, fun x d V M hV k ↦
    hbd x d V hV.2.2.2.2.2.2.1 (fun j ↦ (hV.2.2.2.2.2.2.2.1 j).trans (min_le_right _ _))
      hV.2.2.2.2.2.2.2.2 k⟩

/-- **Single-trajectory indexed ISpS Lyapunov theorem**: `HasIndexedISpSLyapunovAlong` implies
`Dynamics.IsISpSTrajectoryBound`. -/
theorem isISpSTrajectoryBound_of_indexedLyapunov {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D] {x : ℕ → E} {d : ℕ → D} {d₀ : D}
    {V : ℕ → ℝ} {α₁ α₂ α₃ σ : ℝ → ℝ} {c₁ c₂ M : ℝ}
    (hV : HasIndexedISpSLyapunovAlong x d d₀ V α₁ α₂ α₃ σ c₁ c₂ M) :
    IsISpSTrajectoryBound x d d₀ := by
  obtain ⟨β, γ, c, hβ, hγ, hc, _, hbd⟩ :=
    exists_uniform_isps_bound_of_indexedLyapunov (E := E) (D := D) (d₀ := d₀)
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1
  exact ⟨β, γ, c, hβ, hγ, hc, hbd x d V M hV⟩

/-- **Regional indexed ISpS Lyapunov theorem for time-varying/adaptive-horizon families**:
if `0 ∈ interior Θ` and a family of trajectories `(x, d, V)` satisfies uniform `α₁ ‖x k‖ ≤ V k`,
local upper bound `x k ∈ Θ → V k ≤ α₂ ‖x k‖ + c₁`, uniform ceiling `V k ≤ M`, and ISpS descent
`V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂`, then the entire family satisfies a single
uniform ISpS trajectory bound (with `c = 0` when `c₁ = c₂ = 0`). -/
theorem exists_uniform_isps_bound_of_regional_indexedLyapunov {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D] {Θ : Set E} {d₀ : D}
    {α₁ α₂ α₃ σ : ℝ → ℝ} {c₁ c₂ M : ℝ}
    (h0 : (0 : E) ∈ interior Θ)
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hα₃ : ODE.IsClassKInf α₃)
    (hσ : ODE.IsClassK σ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧ 0 ≤ c ∧ (c₁ = 0 → c₂ = 0 → c = 0) ∧
      ∀ (x : ℕ → E) (d : ℕ → D) (V : ℕ → ℝ),
        (∀ k : ℕ, α₁ ‖x k‖ ≤ V k) → (∀ k : ℕ, x k ∈ Θ → V k ≤ α₂ ‖x k‖ + c₁) →
        (∀ k : ℕ, V k ≤ M) → (∀ k : ℕ, V (k + 1) - V k ≤ -α₃ ‖x k‖ + σ ‖d k - d₀‖ + c₂) →
        ∀ k : ℕ, ‖x k‖ ≤ β ‖x 0‖ k + γ (disturbancePrefixSup d d₀ k) + c := by
  obtain ⟨α₂', hα₂', hlin⟩ := exists_isClassKInf_add_linear_of_interior hα₂ h0 M
  obtain ⟨β, γ, c, hβ, hγ, hc, hc0, hbd⟩ :=
    exists_uniform_isps_bound_of_indexedLyapunov (E := E) (D := D) (d₀ := d₀)
      hα₁ hα₂' hα₃ hσ hc₁ hc₂
  exact ⟨β, γ, c, hβ, hγ, hc, hc0, fun x d V hlow hΘ hM hdesc k ↦
    hbd x d V M ⟨hα₁, hα₂', hα₃, hσ, hc₁, hc₂, hlow,
      fun j ↦ le_min (hM j) (hlin (x j) (V j) c₁ hc₁ (hΘ j) (hM j)), hdesc⟩ k⟩

/-- **Regional ISpS Lyapunov theorem (bounded `V` on `Γ`)**: any `IsISpSLyapunovFun` bounded
above on `Γ` implies `Dynamics.IsRegionalISpS F Γ d₀ Ω`. -/
theorem IsISpSLyapunovFun.isRegionalISpS_of_bddAbove {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D]
    {F : E → D → E} {Γ Θ : Set E} {d₀ : D} {Ω : Set D} {V : E → ℝ}
    (hV : IsISpSLyapunovFun F Γ Θ d₀ Ω V) (hbdd : BddAbove (V '' Γ)) :
    IsRegionalISpS F Γ d₀ Ω := by
  rcases hV with ⟨hd₀, hinv, hΘΓ, _, h0int, α₁, α₂, α₃, σ, c₁, c₂,
    hα₁, hα₂, hα₃, hσ, hc₁, hc₂, hlow, hup, hdesc⟩
  obtain ⟨M, hM_mem⟩ := hbdd
  have hM : ∀ x ∈ Γ, V x ≤ M := fun x hx ↦ hM_mem ⟨x, hx, rfl⟩
  obtain ⟨α₂', hα₂', hup'⟩ := exists_isClassKInf_upperBound_of_interior hα₂ h0int hc₁ hup hM
  obtain ⟨β, γ, c, hβ, hγ, hc, _, hbd⟩ :=
    exists_uniform_isps_bound_of_indexedLyapunov (E := E) (D := D) (d₀ := d₀)
      hα₁ hα₂' hα₃ hσ hc₁ hc₂
  refine ⟨hΘΓ (interior_subset h0int), hd₀, hinv, β, γ, c, hβ, hγ, hc, fun x₀ hx₀ d hd k ↦ ?_⟩
  have hmem : ∀ j : ℕ, uncertainRollout F x₀ d j ∈ Γ := fun j ↦
    uncertainRollout_mem_of_isRobustPositiveInvariantSet hinv hx₀ fun m _ ↦ hd m
  have hle := hbd (uncertainRollout F x₀ d) d (fun j ↦ V (uncertainRollout F x₀ d j)) M
    ⟨hα₁, hα₂', hα₃, hσ, hc₁, hc₂, fun j ↦ hlow _ (hmem j),
      fun j ↦ le_min (hM _ (hmem j)) (hup' _ (hmem j)),
      fun j ↦ by simpa only [uncertainRollout_succ] using hdesc _ (hmem j) (d j) (hd j)⟩ k
  simpa only [uncertainRollout_zero] using hle

/-- **Regional ISpS Lyapunov theorem (compact domain, continuous `V`)**: if `Γ` is compact and
`ContinuousOn V Γ`, then any `IsISpSLyapunovFun` implies `Dynamics.IsRegionalISpS F Γ d₀ Ω`. -/
theorem IsISpSLyapunovFun.isRegionalISpS_of_isCompact_continuousOn {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D]
    {F : E → D → E} {Γ Θ : Set E} {d₀ : D} {Ω : Set D} {V : E → ℝ}
    (hV : IsISpSLyapunovFun F Γ Θ d₀ Ω V) (hΓ : IsCompact Γ) (hcont : ContinuousOn V Γ) :
    IsRegionalISpS F Γ d₀ Ω :=
  hV.isRegionalISpS_of_bddAbove (hΓ.image_of_continuousOn hcont).isBounded.bddAbove

/-- **Regional ISpS Lyapunov theorem (`Θ = Γ`)**: when the local upper-bound domain `Θ` equals `Γ`,
any `IsISpSLyapunovFun` implies `Dynamics.IsRegionalISpS F Γ d₀ Ω` without extra continuity or
boundedness hypotheses. -/
theorem IsISpSLyapunovFun.isRegionalISpS_of_eq {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D]
    {F : E → D → E} {Γ Θ : Set E} {d₀ : D} {Ω : Set D} {V : E → ℝ}
    (hV : IsISpSLyapunovFun F Γ Θ d₀ Ω V) (hΘ : Θ = Γ) :
    IsRegionalISpS F Γ d₀ Ω := by
  have hΓ_comp : IsCompact Γ := hΘ ▸ hV.2.2.2.1
  obtain ⟨R, hR⟩ := hΓ_comp.isBounded.subset_closedBall (0 : E)
  rcases hV with ⟨hd₀, hinv, hΘΓ, hcomp, h0int, α₁, α₂, α₃, σ, c₁, c₂,
    hα₁, hα₂, hα₃, hσ, hc₁, hc₂, hlow, hup, hdesc⟩
  have hbdd : BddAbove (V '' Γ) := by
    refine ⟨α₂ (max R 0) + c₁, fun y ⟨x, hx, hy⟩ ↦ ?_⟩
    subst hy
    have hx_ball : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hmono :=
      hα₂.isClassK.monotoneOn (norm_nonneg x) (le_max_right R 0) (hx_ball.trans (le_max_left R 0))
    linarith [hup x (hΘ ▸ hx)]
  exact IsISpSLyapunovFun.isRegionalISpS_of_bddAbove
    ⟨hd₀, hinv, hΘΓ, hcomp, h0int, α₁, α₂, α₃, σ, c₁, c₂,
      hα₁, hα₂, hα₃, hσ, hc₁, hc₂, hlow, hup, hdesc⟩ hbdd

/-- **Zero-offset regional ISS Lyapunov theorem**: when `c₁ = 0`, `c₂ = 0`, and `V` is bounded
above on `Γ`, an ISpS Lyapunov function yields a uniform `c = 0` regional ISS bound. -/
theorem exists_regional_iss_bound_of_bddAbove {E D : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup D]
    {F : E → D → E} {Γ Θ : Set E} {d₀ : D} {Ω : Set D} {V : E → ℝ}
    {α₁ α₂ α₃ σ : ℝ → ℝ}
    (hinv : IsRobustPositiveInvariantSet F univ Ω Γ) (h0 : (0 : E) ∈ interior Θ)
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hα₃ : ODE.IsClassKInf α₃)
    (hσ : ODE.IsClassK σ) (hlow : ∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) (hup : ∀ x ∈ Θ, V x ≤ α₂ ‖x‖)
    (hdesc : ∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - d₀‖)
    (hbdd : BddAbove (V '' Γ)) :
    ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ),
      IsDiscreteClassKL β ∧ ODE.IsClassK γ ∧
      ∀ x₀ ∈ Γ, ∀ d : ℕ → D, (∀ j, d j ∈ Ω) → ∀ k : ℕ,
        ‖uncertainRollout F x₀ d k‖ ≤ β ‖x₀‖ k + γ (disturbancePrefixSup d d₀ k) := by
  obtain ⟨M, hM_mem⟩ := hbdd
  have hM : ∀ x ∈ Γ, V x ≤ M := fun x hx ↦ hM_mem ⟨x, hx, rfl⟩
  obtain ⟨α₂', hα₂', hup'⟩ := exists_isClassKInf_upperBound_of_interior hα₂ h0 le_rfl
    (fun x hx ↦ by simpa only [add_zero] using hup x hx) hM
  obtain ⟨β, γ, c, hβ, hγ, _, hc0, hbd⟩ :=
    exists_uniform_isps_bound_of_indexedLyapunov (E := E) (D := D) (d₀ := d₀)
      hα₁ hα₂' hα₃ hσ le_rfl le_rfl
  refine ⟨β, γ, hβ, hγ, fun x₀ hx₀ d hd k ↦ ?_⟩
  have hmem : ∀ j : ℕ, uncertainRollout F x₀ d j ∈ Γ := fun j ↦
    uncertainRollout_mem_of_isRobustPositiveInvariantSet hinv hx₀ fun m _ ↦ hd m
  have hcert : HasIndexedISpSLyapunovAlong (uncertainRollout F x₀ d) d d₀
      (fun j ↦ V (uncertainRollout F x₀ d j)) α₁ α₂' α₃ σ 0 0 M := by
    refine ⟨hα₁, hα₂', hα₃, hσ, le_rfl, le_rfl, fun j ↦ hlow _ (hmem j),
      fun j ↦ le_min (hM _ (hmem j)) (by simpa only [add_zero] using hup' _ (hmem j)), fun j ↦ ?_⟩
    simpa only [uncertainRollout_succ, add_zero] using
      hdesc (uncertainRollout F x₀ d j) (hmem j) (d j) (hd j)
  have hle := hbd (uncertainRollout F x₀ d) d (fun j ↦ V (uncertainRollout F x₀ d j)) M hcert k
  simpa only [uncertainRollout_zero, hc0 rfl rfl, add_zero] using hle

end RegionalISpSTheorems

/-! ## 3. Concrete `EuclideanSpace ℝ (Fin 2)` Positive and Sharpness Witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma norm_smul_e0 {r : ℝ} (hr : 0 ≤ r) : ‖r • e0‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, e0, PiLp.norm_single, norm_one, mul_one]

/-- **Positive `EuclideanSpace ℝ (Fin 2)` witness**: `F x d = (1 / 2) • x + d` with
`Γ = closedBall 0 2`, `Θ = closedBall 0 1`, `Ω = closedBall 0 (1 / 2)`, and `V x = ‖x‖ ^ 2`
satisfies `Dynamics.IsISpSLyapunovFun` (with `c₁ = c₂ = 0`), `BddAbove (V '' Γ)`, and
`Dynamics.IsRegionalISpS`. -/
theorem exists_isISpSLyapunovFun_and_isRegionalISpS_witness_fin_two :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x d ↦ (1 / 2 : ℝ) • x + d
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (1 / 2)
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsISpSLyapunovFun F Γ Θ 0 Ω V ∧ BddAbove (V '' Γ) ∧ IsRegionalISpS F Γ 0 Ω := by
  intro F Γ Θ Ω V
  have hinv : IsRobustPositiveInvariantSet F univ Ω Γ := by
    refine ⟨subset_univ _, fun x hx d hd ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right] at hx hd ⊢
    calc ‖F x d‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖d‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 2 + 1 / 2 := by linarith
      _ ≤ 2 := by norm_num
  have hV : IsISpSLyapunovFun F Γ Θ 0 Ω V := by
    refine ⟨by simp [Ω], hinv, closedBall_subset_closedBall (by norm_num),
      isCompact_closedBall 0 1, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball,
        by simp⟩,
      fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ (1 / 2 : ℝ) * r ^ 2, fun r ↦ 2 * r ^ 2, 0, 0,
      ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero,
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassK_pow two_ne_zero).const_mul (by norm_num), le_rfl, le_rfl,
      fun x _ ↦ le_rfl, fun x _ ↦ by simp [V], fun x _ d _ ↦ ?_⟩
    have hnorm : ‖F x d‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖d‖ := by
      calc ‖(1 / 2 : ℝ) • x + d‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖d‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x‖ + ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsq : ‖F x d‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖ + ‖d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcross : 0 ≤ ((1 / 2 : ℝ) * ‖x‖ - ‖d‖) ^ 2 := sq_nonneg _
    dsimp only [V]; rw [sub_zero]; linarith
  have hbdd : BddAbove (V '' Γ) := by
    refine ⟨4, fun _ ⟨x, hx, hy⟩ ↦ ?_⟩
    have hx2 : ‖x‖ ≤ 2 := by simpa [Γ, mem_closedBall, dist_zero_right] using hx
    simpa [V, ← hy] using (pow_le_pow_left₀ (norm_nonneg _) hx2 2).trans_eq (by norm_num)
  exact ⟨hV, hbdd, hV.isRegionalISpS_of_bddAbove hbdd⟩

/-- Negative witness for `Dynamics.IsRegionalISpS` on `EuclideanSpace ℝ (Fin 2)`: the identity map
`F x _ = x` on `Γ = Set.univ`, `Ω = {0}` fails `IsRegionalISpS`. -/
theorem exists_not_isRegionalISpS_witness_fin_two :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Γ : Set (EuclideanSpace ℝ (Fin 2))) (d₀ : EuclideanSpace ℝ (Fin 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))), ¬ IsRegionalISpS F Γ d₀ Ω := by
  let F : E2 → E2 → E2 := fun x _ ↦ x
  refine ⟨F, univ, 0, {0}, fun h ↦ ?_⟩
  obtain ⟨_, _, _, β, γ, c, hβ, hγ, hc, hbd⟩ := h
  let x₀ : E2 := (c + 1) • e0
  have hx₀_norm : ‖x₀‖ = c + 1 := norm_smul_e0 (by linarith)
  have hroll : ∀ k : ℕ, uncertainRollout F x₀ (fun _ ↦ 0) k = x₀ := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [F, ih]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right (by linarith : 0 ≤ c + 1)) (1 / 2)
    (by norm_num)
  have hβ_lt : β (c + 1) K < 1 / 2 := by
    have h1 := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (by linarith) K)] at h1
  have hle := hbd x₀ (mem_univ _) (fun _ ↦ 0) (fun _ ↦ rfl) K
  rw [hroll K, hx₀_norm, disturbancePrefixSup_const, hγ.map_zero, add_zero] at hle
  linarith

/-- Negative witness for `Dynamics.IsISpSLyapunovFun` on `EuclideanSpace ℝ (Fin 2)`: expansive
dynamics `F x _ = 2 • x` with `V x = ‖x‖ ^ 2` fails `IsISpSLyapunovFun`. -/
theorem exists_not_isISpSLyapunovFun_witness_fin_two :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Γ Θ : Set (EuclideanSpace ℝ (Fin 2))) (d₀ : EuclideanSpace ℝ (Fin 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      ¬ IsISpSLyapunovFun F Γ Θ d₀ Ω V := by
  let F : E2 → E2 → E2 := fun x _ ↦ (2 : ℝ) • x
  let V : E2 → ℝ := fun x ↦ ‖x‖ ^ 2
  refine ⟨F, univ, closedBall 0 1, 0, {0}, V, fun h ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, α₃, σ, _, c₂, _, _, hα₃, hσ, _, hc₂, _, _, hdesc⟩ := h
  let x : E2 := (c₂ + 1) • e0
  have hx_norm : ‖x‖ = c₂ + 1 := norm_smul_e0 (by linarith)
  have hV_step : V (F x 0) - V x = 3 * ‖x‖ ^ 2 := by
    dsimp only [V, F]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have h1 := hdesc x (mem_univ _) 0 rfl
  rw [sub_self, norm_zero, hσ.map_zero, add_zero, hV_step, hx_norm] at h1
  nlinarith [hα₃.isClassK.nonneg (by linarith : 0 ≤ c₂ + 1)]

/-- **Sharpness counterexample (`BddAbove (V '' Γ)` is essential)**: on `EuclideanSpace ℝ (Fin 2)`,
`F x _ = (‖x‖ / (1 - ‖x‖ + ‖x‖ ^ 2)) • x` and `V x = ‖x‖ / (1 - ‖x‖)` on `Γ = ball 0 1`,
`Θ = closedBall 0 (1 / 2)`, `Ω = {0}` satisfy `Dynamics.IsISpSLyapunovFun` with `c₁ = c₂ = 0`
and `Θ ≠ Γ`, yet `V` is unbounded on `Γ` and the uniform `c = 0` ISS bound fails on `Γ`. -/
theorem exists_unbounded_isISpSLyapunovFun_not_iss_fin_two :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Γ Θ : Set (EuclideanSpace ℝ (Fin 2))) (d₀ : EuclideanSpace ℝ (Fin 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsISpSLyapunovFun F Γ Θ d₀ Ω V ∧
      (∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
        (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖) ∧
        (∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - d₀‖)) ∧
      Θ ≠ Γ ∧ ¬ BddAbove (V '' Γ) ∧
      ¬ ∃ β : ℝ → ℕ → ℝ, IsDiscreteClassKL β ∧
        ∀ x₀ ∈ Γ, ∀ k : ℕ, ‖uncertainRollout F x₀ (fun _ ↦ d₀) k‖ ≤ β ‖x₀‖ k := by
  let F : E2 → E2 → E2 := fun x _ ↦ (‖x‖ / (1 - ‖x‖ + ‖x‖ ^ 2)) • x
  let Γ : Set E2 := ball 0 1
  let Θ : Set E2 := closedBall 0 (1 / 2)
  let Ω : Set E2 := {(0 : E2)}
  let V : E2 → ℝ := fun x ↦ ‖x‖ / (1 - ‖x‖)
  have hden_pos : ∀ r : ℝ, 0 < 1 - r + r ^ 2 := fun r ↦ by nlinarith
  have hnorm_step : ∀ x : E2, ‖x‖ < 1 →
      ‖F x 0‖ = ‖x‖ ^ 2 / (1 - ‖x‖ + ‖x‖ ^ 2) ∧ ‖F x 0‖ < 1 := fun x hx ↦ by
    have hd : 0 < 1 - ‖x‖ + ‖x‖ ^ 2 := hden_pos ‖x‖
    have hEq : ‖F x 0‖ = ‖x‖ ^ 2 / (1 - ‖x‖ + ‖x‖ ^ 2) := by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg x) hd.le),
        div_mul_eq_mul_div, sq]
    exact ⟨hEq, by rw [hEq, div_lt_one hd]; linarith⟩
  have hV_step : ∀ x : E2, ‖x‖ < 1 → ∀ d : E2, V (F x d) - V x = -‖x‖ := fun x hx d ↦ by
    have hF_eq : F x d = F x 0 := rfl
    obtain ⟨hFn, _⟩ := hnorm_step x hx
    have h1r : 0 < 1 - ‖x‖ := sub_pos.mpr hx
    have hd : 0 < 1 - ‖x‖ + ‖x‖ ^ 2 := hden_pos ‖x‖
    have h1Fn : 1 - ‖F x 0‖ = (1 - ‖x‖) / (1 - ‖x‖ + ‖x‖ ^ 2) := by
      rw [hFn]; field_simp [hd.ne']; ring
    have hV_F : V (F x 0) = ‖x‖ ^ 2 / (1 - ‖x‖) := by
      dsimp only [V]; rw [h1Fn, hFn]; field_simp [hd.ne', h1r.ne']
    rw [hF_eq, hV_F]; dsimp only [V]; field_simp [h1r.ne']; ring
  have hinv : IsRobustPositiveInvariantSet F univ Ω Γ :=
    ⟨subset_univ _, fun x hx _ _ ↦ by
      rw [mem_ball, dist_zero_right] at hx ⊢; exact (hnorm_step x hx).2⟩
  have hΘΓ : Θ ⊆ Γ := closedBall_subset_ball (by norm_num)
  have h0int : (0 : E2) ∈ interior Θ :=
    mem_interior.mpr ⟨ball 0 (1 / 2), ball_subset_closedBall, isOpen_ball, by simp⟩
  have hlow : ∀ x ∈ Γ, ‖x‖ ≤ V x := fun x hx ↦ by
    rw [mem_ball, dist_zero_right] at hx
    dsimp only [V]; rw [le_div_iff₀ (sub_pos.mpr hx)]
    exact mul_le_of_le_one_right (norm_nonneg x) (sub_le_self 1 (norm_nonneg x))
  have hup : ∀ x ∈ Θ, V x ≤ 2 * ‖x‖ := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right] at hx
    dsimp only [V]; rw [div_le_iff₀ (by linarith : 0 < 1 - ‖x‖)]; nlinarith [norm_nonneg x]
  have hdesc : ∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -‖x‖ + ‖d - (0 : E2)‖ := fun x hx d _ ↦ by
    rw [mem_ball, dist_zero_right] at hx; rw [hV_step x hx d]; linarith [norm_nonneg (d - (0 : E2))]
  have hL_data : ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
      (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖) ∧
      (∀ x ∈ Γ, ∀ d ∈ Ω, V (F x d) - V x ≤ -α₃ ‖x‖ + σ ‖d - (0 : E2)‖) :=
    ⟨id, fun r ↦ 2 * r, id, id, ODE.isClassKInf_id, ODE.isClassKInf_mul_left two_pos,
      ODE.isClassKInf_id, ODE.isClassK_id, hlow, hup, hdesc⟩
  have hL : IsISpSLyapunovFun F Γ Θ 0 Ω V := by
    rcases hL_data with ⟨α₁, α₂, α₃, σ, hα₁, hα₂, hα₃, hσ, h1, h2, h3⟩
    exact ⟨rfl, hinv, hΘΓ, isCompact_closedBall 0 (1 / 2), h0int, α₁, α₂, α₃, σ, 0, 0,
      hα₁, hα₂, hα₃, hσ, le_rfl, le_rfl, h1, fun x hx ↦ by simpa using h2 x hx,
      fun x hx d hd ↦ by simpa using h3 x hx d hd⟩
  have hΘ_ne_Γ : Θ ≠ Γ := fun heq ↦ by
    let p : E2 := (3 / 4 : ℝ) • e0
    have hp_norm : ‖p‖ = 3 / 4 := norm_smul_e0 (by norm_num)
    have hpΓ : p ∈ Γ := by rw [mem_ball, dist_zero_right, hp_norm]; norm_num
    have hpΘ : p ∈ Θ := heq.symm ▸ hpΓ
    rw [mem_closedBall, dist_zero_right, hp_norm] at hpΘ; norm_num at hpΘ
  have hnot_bdd : ¬ BddAbove (V '' Γ) := fun ⟨B, hB⟩ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let x : E2 := ((n + 1 : ℝ) / (n + 2 : ℝ)) • e0
    have hx_norm : ‖x‖ = (n + 1 : ℝ) / (n + 2 : ℝ) := norm_smul_e0 (by positivity)
    have hxΓ : x ∈ Γ := by
      rw [mem_ball, dist_zero_right, hx_norm, div_lt_one (by positivity)]; linarith
    have hVx : V x = n + 1 := by
      dsimp only [V]; rw [hx_norm]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp [hpos.ne']; ring
    linarith [hB ⟨x, hxΓ, rfl⟩]
  have hnot_iss : ¬ ∃ β : ℝ → ℕ → ℝ, IsDiscreteClassKL β ∧
      ∀ x₀ ∈ Γ, ∀ k : ℕ, ‖uncertainRollout F x₀ (fun _ ↦ 0) k‖ ≤ β ‖x₀‖ k := by
    rintro ⟨β, hβ, hbd⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right zero_le_one) (1 / 2) (by norm_num)
    have hβ_lt : β 1 K < 1 / 2 := by
      have h1 := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg zero_le_one K)] at h1
    let x₀ : E2 := (((K : ℝ) + 2) / ((K : ℝ) + 3)) • e0
    have hx₀_norm : ‖x₀‖ = ((K : ℝ) + 2) / ((K : ℝ) + 3) := norm_smul_e0 (by positivity)
    have hx₀Γ : x₀ ∈ Γ := by
      rw [mem_ball, dist_zero_right, hx₀_norm, div_lt_one (by positivity)]; linarith
    have hx₀_le1 : ‖x₀‖ ≤ 1 := hx₀_norm.symm ▸ (div_le_one (by positivity)).mpr (by linarith)
    have hVx₀ : V x₀ = (K : ℝ) + 2 := by
      dsimp only [V]; rw [hx₀_norm]
      have hpos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
      field_simp [hpos.ne']; ring
    have hroll_mem : ∀ j : ℕ, uncertainRollout F x₀ (fun _ ↦ 0) j ∈ Γ := fun j ↦
      uncertainRollout_mem_of_isRobustPositiveInvariantSet hinv hx₀Γ fun _ _ ↦ rfl
    have hV_drop : ∀ j : ℕ, V x₀ - (j : ℝ) ≤ V (uncertainRollout F x₀ (fun _ ↦ 0) j) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hmem_j : ‖uncertainRollout F x₀ (fun _ ↦ 0) j‖ < 1 := by
          simpa [Γ, mem_ball, dist_zero_right] using hroll_mem j
        have hstep := hV_step _ hmem_j 0
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [uncertainRollout_succ, hcast]; linarith
    have hVK : (2 : ℝ) ≤ V (uncertainRollout F x₀ (fun _ ↦ 0) K) := by linarith [hV_drop K]
    have hnormK_lt : ‖uncertainRollout F x₀ (fun _ ↦ 0) K‖ < 1 := by
      simpa [Γ, mem_ball, dist_zero_right] using hroll_mem K
    have hnormK_ge : (2 / 3 : ℝ) ≤ ‖uncertainRollout F x₀ (fun _ ↦ 0) K‖ := by
      dsimp only [V] at hVK; rw [le_div_iff₀ (sub_pos.mpr hnormK_lt)] at hVK; linarith
    have hnormK_le : ‖uncertainRollout F x₀ (fun _ ↦ 0) K‖ ≤ β 1 K :=
      (hbd x₀ hx₀Γ K).trans (hβ.mono_left (norm_nonneg x₀) hx₀_le1 K)
    linarith
  exact ⟨F, Γ, Θ, 0, Ω, V, hL, hL_data, hΘ_ne_Γ, hnot_bdd, hnot_iss⟩

end Witnesses

end Dynamics
