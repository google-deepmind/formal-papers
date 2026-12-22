module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

/-!
# Direct Transcription, Epigraph Minimax, and Monotone Cost Transformations

This module develops foundational mathematical infrastructure for direct transcription of
continuous-time optimal control problems, exact Riemann-sum integration of piecewise-constant
controls, epigraph minimax and $\varepsilon$-constraint reductions, and monotone objective
transformations on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved under standard
Lean axioms without synthetic bundled system structures.

## Main declarations

- `isMinOn_comp_iff_of_strictMonoOn`, `isMinOn_comp_iff_of_strictAntiOn`,
  `isMaxOn_comp_iff_of_strictMonoOn`, `isMaxOn_comp_iff_of_strictAntiOn`,
  `isMinOn_comp_iff_of_strictMono`, `isMinOn_comp_iff_of_strictAnti`,
  `isMaxOn_comp_iff_of_strictMono`, `isMaxOn_comp_iff_of_strictAnti`: monotone and antitone
  objective transformation equivalences.
- `isMinOn_finset_sup'_iff_epigraph`, `isMinOn_epigraph_iff_finset_sup'`,
  `isMinOn_sSup_image_iff_epigraph`, `isMinOn_sublevel_ge_of_isMinOn`,
  `lt_of_isMinOn_sublevel_lt`, `isMinOn_le_of_mem_sublevel`, `nonempty_sublevel_iff_of_isMinOn`,
  `epsilonConstraintValue`, `epsilonConstraintValue_antitone_on`,
  `epsilonConstraintValue_eq_of_isMinOn`, `sInf_image_le_epsilonConstraintValue`:
  epigraph minimax reductions and $\varepsilon$-constraint trade-off monotonicity.
- `Dynamics.timeGridStep`, `Dynamics.timeGridNode`, `Dynamics.gridNodesFinset`,
  `Dynamics.piecewiseConstFun`, `Dynamics.clampedPiecewiseConstFun`,
  `Dynamics.intervalIntegrable_comp_piecewiseConstFun`,
  `Dynamics.intervalIntegrable_comp_clampedPiecewiseConstFun`,
  `Dynamics.integral_comp_piecewiseConstFun`, `Dynamics.integral_comp_clampedPiecewiseConstFun`:
  uniform grids, piecewise-constant controls, and exact Riemann-sum integrals.
- `Dynamics.IsRKControlledSeq`, `Dynamics.IsNonautonomousRKControlledSeq`,
  `Dynamics.discreteControlledRollout`, `Dynamics.discreteRKSum`, `Dynamics.piecewiseLinearCurve`,
  `Dynamics.isPiecewiseC1On_piecewiseLinearCurve`,
  `Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh`,
  `Dynamics.bolzaCost_piecewiseLinearCurve_zoh`,
  `Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_controlOnly`,
  `Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_perturbed`: Runge–Kutta rollouts
  and continuous piecewise-linear Euler direct-transcription bridges.

## References

- J. T. Betts, *Practical Methods for Optimal Control and Estimation Using Nonlinear Programming*,
  2nd ed., SIAM, 2010, DOI `10.1137/1.9780898718577`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- S. Kameswaran and L. T. Biegler, "Convergence rates for direct transcription of optimal control
  problems using collocation at Radau points", *Computational Optimization and Applications* 41
  (2008), 81–126, DOI `10.1007/s10589-007-9098-9`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  DOI `10.1007/978-0-387-40065-5`.
- T. H. Tsang, D. M. Himmelblau, and T. F. Edgar, "Optimal control via collocation and non-linear
  programming", *International Journal of Control* 21 (1975), 763–768,
  DOI `10.1080/00207177508922030`.
-/

public section

open MeasureTheory Set

/-! ### Monotone and antitone cost transformations -/

section MonotoneCostTransformations

/-- **Strict-monotone invariance of constrained minimization.** If `φ : β → γ` is strictly
increasing on `t`, `J` maps `s` into `t`, and `J x ∈ t`, then `x` minimizes `φ ∘ J` on `s` if
and only if `x` minimizes `J` on `s`. -/
theorem isMinOn_comp_iff_of_strictMonoOn {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {t : Set β} {x : α}
    (hφ : StrictMonoOn φ t) (hMaps : MapsTo J s t) (hx : J x ∈ t) :
    IsMinOn (φ ∘ J) s x ↔ IsMinOn J s x :=
  ⟨fun h _ hy ↦ (hφ.le_iff_le hx (hMaps hy)).mp (h hy),
   fun h _ hy ↦ (hφ.le_iff_le hx (hMaps hy)).mpr (h hy)⟩

/-- **Strict-antitone duality for constrained minimization.** If `φ : β → γ` is strictly
decreasing on `t`, `J` maps `s` into `t`, and `J x ∈ t`, then `x` minimizes `φ ∘ J` on `s` if
and only if `x` maximizes `J` on `s`. -/
theorem isMinOn_comp_iff_of_strictAntiOn {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {t : Set β} {x : α}
    (hφ : StrictAntiOn φ t) (hMaps : MapsTo J s t) (hx : J x ∈ t) :
    IsMinOn (φ ∘ J) s x ↔ IsMaxOn J s x :=
  ⟨fun h _ hy ↦ (hφ.le_iff_ge hx (hMaps hy)).mp (h hy),
   fun h _ hy ↦ (hφ.le_iff_ge hx (hMaps hy)).mpr (h hy)⟩

/-- **Strict-monotone invariance of constrained maximization.** -/
theorem isMaxOn_comp_iff_of_strictMonoOn {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {t : Set β} {x : α}
    (hφ : StrictMonoOn φ t) (hMaps : MapsTo J s t) (hx : J x ∈ t) :
    IsMaxOn (φ ∘ J) s x ↔ IsMaxOn J s x :=
  ⟨fun h _ hy ↦ (hφ.le_iff_le (hMaps hy) hx).mp (h hy),
   fun h _ hy ↦ (hφ.le_iff_le (hMaps hy) hx).mpr (h hy)⟩

/-- **Strict-antitone duality for constrained maximization.** -/
theorem isMaxOn_comp_iff_of_strictAntiOn {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {t : Set β} {x : α}
    (hφ : StrictAntiOn φ t) (hMaps : MapsTo J s t) (hx : J x ∈ t) :
    IsMaxOn (φ ∘ J) s x ↔ IsMinOn J s x :=
  ⟨fun h _ hy ↦ (hφ.le_iff_ge (hMaps hy) hx).mp (h hy),
   fun h _ hy ↦ (hφ.le_iff_ge (hMaps hy) hx).mpr (h hy)⟩

/-- Global strict-monotone invariance of constrained minimization on `s`. -/
theorem isMinOn_comp_iff_of_strictMono {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {x : α} (hφ : StrictMono φ) :
    IsMinOn (φ ∘ J) s x ↔ IsMinOn J s x :=
  isMinOn_comp_iff_of_strictMonoOn (hφ.strictMonoOn univ) (mapsTo_univ J s) (mem_univ _)

/-- Global strict-antitone duality between minimization of `φ ∘ J` and maximization of `J`. -/
theorem isMinOn_comp_iff_of_strictAnti {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {x : α} (hφ : StrictAnti φ) :
    IsMinOn (φ ∘ J) s x ↔ IsMaxOn J s x :=
  isMinOn_comp_iff_of_strictAntiOn (hφ.strictAntiOn univ) (mapsTo_univ J s) (mem_univ _)

/-- Global strict-monotone invariance of constrained maximization on `s`. -/
theorem isMaxOn_comp_iff_of_strictMono {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {x : α} (hφ : StrictMono φ) :
    IsMaxOn (φ ∘ J) s x ↔ IsMaxOn J s x :=
  isMaxOn_comp_iff_of_strictMonoOn (hφ.strictMonoOn univ) (mapsTo_univ J s) (mem_univ _)

/-- Global strict-antitone duality between maximization of `φ ∘ J` and minimization of `J`. -/
theorem isMaxOn_comp_iff_of_strictAnti {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {φ : β → γ} {J : α → β} {s : Set α} {x : α} (hφ : StrictAnti φ) :
    IsMaxOn (φ ∘ J) s x ↔ IsMinOn J s x :=
  isMaxOn_comp_iff_of_strictAntiOn (hφ.strictAntiOn univ) (mapsTo_univ J s) (mem_univ _)

end MonotoneCostTransformations

/-! ### Epigraph minimax reduction and ε-constraint monotonicity -/

section EpigraphAndEpsilonConstraint

/-- **Epigraph minimax reduction over a nonempty finite index set.** Minimizing
`x ↦ F.sup' hF (f x)` over `s` at `x₀` is equivalent to minimizing the epigraph scalar `p.2` at
`(x₀, F.sup' hF (f x₀))` over `{p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2}`. -/
theorem isMinOn_finset_sup'_iff_epigraph {α β ι : Type*} [SemilatticeSup β]
    {f : α → ι → β} {F : Finset ι} (hF : F.Nonempty) {s : Set α} {x₀ : α} :
    IsMinOn (fun x ↦ F.sup' hF (f x)) s x₀ ↔
      IsMinOn Prod.snd {p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2}
        (x₀, F.sup' hF (f x₀)) := by
  refine ⟨fun h p hp ↦ (h hp.1).trans (Finset.sup'_le hF _ hp.2), fun h x hx ↦ ?_⟩
  have hp : (x, F.sup' hF (f x)) ∈ {p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2} :=
    ⟨hx, fun _ hi ↦ Finset.le_sup' (f x) hi⟩
  exact h hp

/-- **Full `(x₀, y₀)` feasibility-and-optimality epigraph characterization.** A feasible pair
`(x₀, y₀)` with `x₀ ∈ s` minimizes `Prod.snd` on
`{p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2}` iff `y₀ = F.sup' hF (f x₀)` and
`x₀` minimizes `fun x ↦ F.sup' hF (f x)` on `s`. -/
theorem isMinOn_epigraph_iff_finset_sup' {α β ι : Type*} [SemilatticeSup β]
    {f : α → ι → β} {F : Finset ι} (hF : F.Nonempty) {s : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ s) {y₀ : β} :
    ((x₀, y₀) ∈ {p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2} ∧
      IsMinOn Prod.snd {p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2} (x₀, y₀)) ↔
      (y₀ = F.sup' hF (f x₀) ∧ IsMinOn (fun x ↦ F.sup' hF (f x)) s x₀) := by
  let E : Set (α × β) := {p : α × β | p.1 ∈ s ∧ ∀ i ∈ F, f p.1 i ≤ p.2}
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, fun ⟨hy₀, hmin⟩ ↦ ?_⟩
  · have hmem₀ : (x₀, F.sup' hF (f x₀)) ∈ E :=
      ⟨hx₀, fun _ hi ↦ Finset.le_sup' (f x₀) hi⟩
    have hy_eq : y₀ = F.sup' hF (f x₀) :=
      le_antisymm (hmin hmem₀) (Finset.sup'_le hF _ hmem.2)
    refine ⟨hy_eq, (isMinOn_finset_sup'_iff_epigraph hF).mpr ?_⟩; rwa [← hy_eq]
  · subst hy₀
    exact ⟨⟨hx₀, fun _ hi ↦ Finset.le_sup' (f x₀) hi⟩,
      (isMinOn_finset_sup'_iff_epigraph hF).mp hmin⟩

/-- **Epigraph minimax reduction over an arbitrary nonempty index set `I`** in a conditionally
complete lattice under explicit boundedness-above guards `∀ x ∈ s, BddAbove ((f x) '' I)`. -/
theorem isMinOn_sSup_image_iff_epigraph {α β ι : Type*} [ConditionallyCompleteLattice β]
    {f : α → ι → β} {I : Set ι} (hI : I.Nonempty) {s : Set α}
    (hbdd : ∀ x ∈ s, BddAbove ((f x) '' I)) {x₀ : α} :
    IsMinOn (fun x ↦ sSup ((f x) '' I)) s x₀ ↔
      IsMinOn Prod.snd {p : α × β | p.1 ∈ s ∧ ∀ i ∈ I, f p.1 i ≤ p.2}
        (x₀, sSup ((f x₀) '' I)) := by
  refine ⟨fun h p hp ↦ (h hp.1).trans (csSup_le (hI.image (f p.1))
    (forall_mem_image.mpr hp.2)), fun h x hx ↦ ?_⟩
  have hp :
      (x, sSup ((f x) '' I)) ∈ {p : α × β | p.1 ∈ s ∧ ∀ i ∈ I, f p.1 i ≤ p.2} :=
    ⟨hx, fun _ hi ↦ le_csSup (hbdd x hx) (mem_image_of_mem (f x) hi)⟩
  exact h hp

/-- **$\varepsilon$-constraint monotonicity (witness form).** If `ε₁ ≤ ε₂`, `x₁` is
feasible at level `ε₁`, and `x₂` minimizes `J` on `{x ∈ s | g x ≤ ε₂}`,
then `J x₂ ≤ J x₁`. -/
theorem isMinOn_sublevel_ge_of_isMinOn {α β γ : Type*} [Preorder β] [Preorder γ]
    {J : α → β} {g : α → γ} {s : Set α} {ε₁ ε₂ : γ} (hε : ε₁ ≤ ε₂)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ {x ∈ s | g x ≤ ε₁})
    (hmin₂ : IsMinOn J {x ∈ s | g x ≤ ε₂} x₂) :
    J x₂ ≤ J x₁ :=
  hmin₂ ⟨hx₁.1, hx₁.2.trans hε⟩

/-- **Strict Pareto trade-off under $\varepsilon$-constraints.** If `x₁` minimizes `J` at
constraint level `ε₁`, and `x₂ ∈ s` with `g x₂ ≤ ε₂` achieves `J x₂ < J x₁`, then
`ε₁ < g x₂`. -/
theorem lt_of_isMinOn_sublevel_lt {α β γ : Type*} [Preorder β] [LinearOrder γ]
    {J : α → β} {g : α → γ} {s : Set α} {ε₁ ε₂ : γ} {x₁ x₂ : α}
    (hmin₁ : IsMinOn J {x ∈ s | g x ≤ ε₁} x₁)
    (hx₂ : x₂ ∈ {x ∈ s | g x ≤ ε₂}) (hJ : J x₂ < J x₁) : ε₁ < g x₂ := by
  by_contra hle; push Not at hle; exact hJ.not_ge (hmin₁ ⟨hx₂.1, hle⟩)

/-- Every unconstrained minimizer `x₀` of `J` on `s` bounds any $\varepsilon$-constrained feasible
objective `J x₁` from below. -/
theorem isMinOn_le_of_mem_sublevel {α β γ : Type*} [Preorder β] [Preorder γ]
    {J : α → β} {g : α → γ} {s : Set α} {ε : γ} {x₀ x₁ : α}
    (hmin : IsMinOn J s x₀) (hx₁ : x₁ ∈ {x ∈ s | g x ≤ ε}) : J x₀ ≤ J x₁ :=
  hmin hx₁.1

/-- **Sublevel feasibility criterion via minimum constraint level.** If `x_g ∈ s` minimizes `g`
on `s`, then `{x ∈ s | g x ≤ ε}` is nonempty iff `g x_g ≤ ε`. -/
theorem nonempty_sublevel_iff_of_isMinOn {α γ : Type*} [Preorder γ]
    {g : α → γ} {s : Set α} {ε : γ} {x_g : α} (hx_g : x_g ∈ s) (hmin : IsMinOn g s x_g) :
    {x ∈ s | g x ≤ ε}.Nonempty ↔ g x_g ≤ ε :=
  ⟨fun ⟨_, hxs, hgx⟩ ↦ (hmin hxs).trans hgx, fun h ↦ ⟨x_g, hx_g, h⟩⟩

/-- The **$\varepsilon$-constraint optimal value function** `sInf (J '' {x ∈ s | g x ≤ ε})`. -/
@[expose] noncomputable def epsilonConstraintValue {α γ : Type*} (J : α → ℝ) (g : α → γ)
    [LE γ] (s : Set α) (ε : γ) : ℝ := sInf (J '' {x ∈ s | g x ≤ ε})

lemma epsilonConstraintValue_def {α γ : Type*} (J : α → ℝ) (g : α → γ) [LE γ]
    (s : Set α) (ε : γ) :
    epsilonConstraintValue J g s ε = sInf (J '' {x ∈ s | g x ≤ ε}) := rfl

@[simp, grind =] lemma epsilonConstraintValue_apply {α γ : Type*} (J : α → ℝ) (g : α → γ)
    [LE γ] (s : Set α) (ε : γ) :
    epsilonConstraintValue J g s ε = sInf (J '' {x ∈ s | g x ≤ ε}) := rfl

/-- **Monotonicity of the $\varepsilon$-constraint trade-off curve** on bounded-below feasible
regimes: if `BddBelow (J '' s)`, `{x ∈ s | g x ≤ ε₁}.Nonempty`, and `ε₁ ≤ ε₂`, then
`epsilonConstraintValue J g s ε₂ ≤ epsilonConstraintValue J g s ε₁`. -/
theorem epsilonConstraintValue_antitone_on {α γ : Type*} [Preorder γ]
    {J : α → ℝ} {g : α → γ} {s : Set α} (hbdd : BddBelow (J '' s))
    {ε₁ ε₂ : γ} (hne : {x ∈ s | g x ≤ ε₁}.Nonempty) (hε : ε₁ ≤ ε₂) :
    epsilonConstraintValue J g s ε₂ ≤ epsilonConstraintValue J g s ε₁ :=
  csInf_le_csInf (hbdd.mono (image_mono fun _ hx ↦ hx.1)) (hne.image J)
    (image_mono fun _ hx ↦ ⟨hx.1, hx.2.trans hε⟩)

/-- When `x₀ ∈ {x ∈ s | g x ≤ ε}` minimizes `J` on `{x ∈ s | g x ≤ ε}`,
`epsilonConstraintValue` equals `J x₀`. -/
theorem epsilonConstraintValue_eq_of_isMinOn {α γ : Type*} [LE γ]
    {J : α → ℝ} {g : α → γ} {s : Set α} {ε : γ} {x₀ : α}
    (hx₀ : x₀ ∈ {x ∈ s | g x ≤ ε}) (hmin : IsMinOn J {x ∈ s | g x ≤ ε} x₀) :
    epsilonConstraintValue J g s ε = J x₀ :=
  (hmin.isGLB hx₀).sInf_eq

/-- Comparison with unconstrained infimum: `sInf (J '' s) ≤ epsilonConstraintValue J g s ε` when
`BddBelow (J '' s)` and `{x ∈ s | g x ≤ ε}.Nonempty`. -/
theorem sInf_image_le_epsilonConstraintValue {α γ : Type*} [LE γ]
    {J : α → ℝ} {g : α → γ} {s : Set α} {ε : γ}
    (hbdd : BddBelow (J '' s)) (hne : {x ∈ s | g x ≤ ε}.Nonempty) :
    sInf (J '' s) ≤ epsilonConstraintValue J g s ε :=
  csInf_le_csInf hbdd (hne.image J) (image_mono fun _ hx ↦ hx.1)

end EpigraphAndEpsilonConstraint

/-! ### Uniform time grids, piecewise-constant controls, and exact Riemann sums -/

namespace Dynamics

section UniformTimeGrid

/-- The uniform time-grid step size `(b - a) / N` partitioning `[a, b]` into `N` steps. -/
@[expose] noncomputable def timeGridStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

lemma timeGridStep_def (a b : ℝ) (N : ℕ) : timeGridStep a b N = (b - a) / (N : ℝ) := rfl

@[simp, grind =] lemma timeGridStep_apply (a b : ℝ) (N : ℕ) :
    timeGridStep a b N = (b - a) / (N : ℝ) := rfl

/-- When `a < b` and `0 < N`, `timeGridStep a b N` is strictly positive. -/
theorem timeGridStep_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < timeGridStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- When `a ≤ b`, `timeGridStep a b N` is nonnegative for every `N : ℕ`. -/
theorem timeGridStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ timeGridStep a b N :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)

/-- For `N ≠ 0`, `N` grid steps span the total horizon
`(N : ℝ) * timeGridStep a b N = b - a`. -/
theorem nat_mul_timeGridStep (a b : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * timeGridStep a b N = b - a :=
  mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hN)

/-- The `k`-th uniform grid node `a + k * timeGridStep a b N`. -/
@[expose] noncomputable def timeGridNode (a b : ℝ) (N k : ℕ) : ℝ :=
  a + (k : ℝ) * timeGridStep a b N

lemma timeGridNode_def (a b : ℝ) (N k : ℕ) :
    timeGridNode a b N k = a + (k : ℝ) * timeGridStep a b N := rfl

@[simp, grind =] lemma timeGridNode_apply (a b : ℝ) (N k : ℕ) :
    timeGridNode a b N k = a + (k : ℝ) * timeGridStep a b N := rfl

/-- At `k = 0`, `timeGridNode a b N 0 = a`. -/
theorem timeGridNode_zero (a b : ℝ) (N : ℕ) : timeGridNode a b N 0 = a := by
  simp [timeGridNode_apply]

/-- For `N ≠ 0`, the terminal grid node `timeGridNode a b N N` equals `b`. -/
theorem timeGridNode_eq_right (a b : ℝ) {N : ℕ} (hN : N ≠ 0) : timeGridNode a b N N = b := by
  rw [timeGridNode_apply, nat_mul_timeGridStep a b hN, add_sub_cancel]

/-- Consecutive grid nodes differ by `timeGridStep a b N`. -/
theorem timeGridNode_succ_sub (a b : ℝ) (N k : ℕ) :
    timeGridNode a b N (k + 1) - timeGridNode a b N k = timeGridStep a b N := by
  simp only [timeGridNode_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Distance from the left endpoint: `timeGridNode a b N k - a = k * timeGridStep a b N`. -/
theorem timeGridNode_sub_left (a b : ℝ) (N k : ℕ) :
    timeGridNode a b N k - a = (k : ℝ) * timeGridStep a b N := by simp [timeGridNode_apply]

/-- For `a ≤ b` and `k ≤ N`, `timeGridNode a b N k` lies in `Icc a b`. -/
theorem timeGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k ≤ N) :
    timeGridNode a b N k ∈ Icc a b := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [hab]
  · refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (timeGridStep_nonneg hab N)),
      ?_⟩
    calc
      timeGridNode a b N k = a + (k : ℝ) * timeGridStep a b N := rfl
      _ ≤ a + (N : ℝ) * timeGridStep a b N := by gcongr; exact timeGridStep_nonneg hab N
      _ = b := timeGridNode_eq_right a b hN

/-- When `a < b` and `0 < N`, `timeGridNode a b N` is strictly increasing. -/
theorem strictMono_timeGridNode {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    StrictMono (timeGridNode a b N) := fun i j hij ↦ by
  simp only [timeGridNode_apply, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (timeGridStep_pos hab hN)

/-- When `a ≤ b`, `timeGridNode a b N` is monotone for every `N : ℕ`. -/
theorem monotone_timeGridNode {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (timeGridNode a b N) := fun i j hij ↦ by
  simp only [timeGridNode_apply, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (timeGridStep_nonneg hab N)

/-- The finite set of all `N + 1` grid nodes `{timeGridNode a b N k | k ≤ N}`. -/
@[expose] noncomputable def gridNodesFinset (a b : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (timeGridNode a b N)

lemma gridNodesFinset_def (a b : ℝ) (N : ℕ) :
    gridNodesFinset a b N = (Finset.range (N + 1)).image (timeGridNode a b N) := rfl

@[simp, grind =] lemma mem_gridNodesFinset_iff {a b : ℝ} {N : ℕ} {t : ℝ} :
    t ∈ gridNodesFinset a b N ↔ ∃ k ≤ N, timeGridNode a b N k = t := by
  simp [gridNodesFinset]

/-- **Unclamped half-open piecewise-constant function**
`t ↦ u ⌊(t - a) / timeGridStep a b N⌋₊`. At `t = b` (`a ≠ b`, `N ≠ 0`) this evaluates
`u N`; use `clampedPiecewiseConstFun` when `u` is only constrained on `k < N`. -/
@[expose] noncomputable def piecewiseConstFun {U : Type*} (a b : ℝ) (N : ℕ) (u : ℕ → U)
    (t : ℝ) : U :=
  u ⌊(t - a) / timeGridStep a b N⌋₊

lemma piecewiseConstFun_def {U : Type*} (a b : ℝ) (N : ℕ) (u : ℕ → U) :
    piecewiseConstFun a b N u = fun t ↦ u ⌊(t - a) / timeGridStep a b N⌋₊ := rfl

@[simp, grind =] lemma piecewiseConstFun_apply {U : Type*} (a b : ℝ) (N : ℕ) (u : ℕ → U)
    (t : ℝ) : piecewiseConstFun a b N u t = u ⌊(t - a) / timeGridStep a b N⌋₊ := rfl

/-- **Clamped piecewise-constant function** on `[a, b]`:
`t ↦ u (min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1))`, keeping indices in `{0, ..., N - 1}`
for `0 < N`. -/
@[expose] noncomputable def clampedPiecewiseConstFun {U : Type*} (a b : ℝ) (N : ℕ)
    (u : ℕ → U) (t : ℝ) : U :=
  u (min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1))

lemma clampedPiecewiseConstFun_def {U : Type*} (a b : ℝ) (N : ℕ) (u : ℕ → U) :
    clampedPiecewiseConstFun a b N u =
      fun t ↦ u (min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1)) := rfl

@[simp, grind =] lemma clampedPiecewiseConstFun_apply {U : Type*} (a b : ℝ) (N : ℕ)
    (u : ℕ → U) (t : ℝ) :
    clampedPiecewiseConstFun a b N u t =
      u (min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1)) := rfl

private lemma floor_timeGrid_lt_and_mem_Ico {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (ht : t ∈ Ico a b) :
    let k := ⌊(t - a) / timeGridStep a b N⌋₊
    k < N ∧ t ∈ Ico (timeGridNode a b N k) (timeGridNode a b N (k + 1)) := by
  intro k
  have hh := timeGridStep_pos hab hN
  have hnn : 0 ≤ (t - a) / timeGridStep a b N := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.floor_lt hnn, div_lt_iff₀ hh, nat_mul_timeGridStep a b hN.ne']; linarith [ht.2]
  · rw [timeGridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hh]; exact Nat.floor_le hnn
  · rw [timeGridNode_apply, ← sub_lt_iff_lt_add', ← div_lt_iff₀ hh, Nat.cast_add,
      Nat.cast_one]
    exact Nat.lt_floor_add_one _

private lemma floor_timeGrid_eq_of_mem_Ico {a b t : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N)
    (ht : t ∈ Ico (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    ⌊(t - a) / timeGridStep a b N⌋₊ = k := by
  have hh := timeGridStep_pos hab hN
  have hlo : (k : ℝ) ≤ (t - a) / timeGridStep a b N := by
    rw [le_div_iff₀ hh]; linarith [ht.1, timeGridNode_apply a b N k]
  have hhi : (t - a) / timeGridStep a b N < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hh]; have ht2 := ht.2
    rw [timeGridNode_apply, Nat.cast_add, Nat.cast_one] at ht2; linarith
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)).mpr ⟨hlo, hhi⟩

private lemma floor_timeGrid_eq_of_mem_uIoo {a b t : ℝ} {N k : ℕ} (hab : a ≠ b) (hN : 0 < N)
    (ht : t ∈ uIoo (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    ⌊(t - a) / timeGridStep a b N⌋₊ = k := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [uIoo_of_le (monotone_timeGridNode hlt.le N (Nat.le_succ k))] at ht
    exact floor_timeGrid_eq_of_mem_Ico hlt hN (Ioo_subset_Ico_self ht)
  · have hh_neg : timeGridStep a b N < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hgt) (Nat.cast_pos.mpr hN)
    have hstep : timeGridNode a b N (k + 1) ≤ timeGridNode a b N k := by
      rw [timeGridNode_apply, timeGridNode_apply, Nat.cast_add, Nat.cast_one]; linarith
    rw [uIoo_of_ge hstep] at ht
    have hlo : (k : ℝ) < (t - a) / timeGridStep a b N := by
      rw [lt_div_iff_of_neg hh_neg]; have ht2 := ht.2; rw [timeGridNode_apply] at ht2; linarith
    have hhi : (t - a) / timeGridStep a b N < (k : ℝ) + 1 := by
      rw [div_lt_iff_of_neg hh_neg]; have ht1 := ht.1
      rw [timeGridNode_apply, Nat.cast_add, Nat.cast_one] at ht1; linarith
    exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo.le)).mpr ⟨hlo.le, hhi⟩

/-- On each half-open grid interval `[t_k, t_{k+1})`, `piecewiseConstFun a b N u` equals `u k`. -/
theorem piecewiseConstFun_apply_of_mem_Ico {U : Type*} {a b t : ℝ} {N k : ℕ}
    (hab : a < b) (hN : 0 < N) (u : ℕ → U)
    (ht : t ∈ Ico (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    piecewiseConstFun a b N u t = u k := by
  rw [piecewiseConstFun_apply, floor_timeGrid_eq_of_mem_Ico hab hN ht]

/-- On each unordered open grid interval `uIoo t_k t_{k+1}` (`a ≠ b`, `0 < N`),
`piecewiseConstFun a b N u` equals `u k`. -/
theorem piecewiseConstFun_apply_of_mem_uIoo {U : Type*} {a b t : ℝ} {N k : ℕ}
    (hab : a ≠ b) (hN : 0 < N) (u : ℕ → U)
    (ht : t ∈ uIoo (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    piecewiseConstFun a b N u t = u k := by
  rw [piecewiseConstFun_apply, floor_timeGrid_eq_of_mem_uIoo hab hN ht]

/-- At `t = b` (`a ≠ b`, `N ≠ 0`), the unclamped `piecewiseConstFun` evaluates to `u N`. -/
theorem piecewiseConstFun_apply_right {U : Type*} {a b : ℝ} {N : ℕ}
    (hab : a ≠ b) (hN : N ≠ 0) (u : ℕ → U) : piecewiseConstFun a b N u b = u N := by
  have hstep : timeGridStep a b N ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hN)
  have hdiv : (b - a) / timeGridStep a b N = (N : ℝ) := by
    rw [← nat_mul_timeGridStep a b hN, mul_div_cancel_right₀ _ hstep]
  rw [piecewiseConstFun_apply, hdiv, Nat.floor_natCast]

/-- On `[t_k, t_{k+1})` (`k < N`), `clampedPiecewiseConstFun` evaluates to `u k`. -/
theorem clampedPiecewiseConstFun_apply_of_mem_Ico {U : Type*} {a b t : ℝ} {N k : ℕ}
    (hab : a < b) (hN : 0 < N) (hk : k < N) (u : ℕ → U)
    (ht : t ∈ Ico (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    clampedPiecewiseConstFun a b N u t = u k := by
  rw [clampedPiecewiseConstFun_apply, floor_timeGrid_eq_of_mem_Ico hab hN ht,
    min_eq_left (Nat.le_sub_one_of_lt hk)]

/-- On `uIoo t_k t_{k+1}` (`k < N`, `a ≠ b`, `0 < N`), `clampedPiecewiseConstFun` evaluates to
`u k`. -/
theorem clampedPiecewiseConstFun_apply_of_mem_uIoo {U : Type*} {a b t : ℝ} {N k : ℕ}
    (hab : a ≠ b) (hN : 0 < N) (hk : k < N) (u : ℕ → U)
    (ht : t ∈ uIoo (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    clampedPiecewiseConstFun a b N u t = u k := by
  rw [clampedPiecewiseConstFun_apply, floor_timeGrid_eq_of_mem_uIoo hab hN ht,
    min_eq_left (Nat.le_sub_one_of_lt hk)]

/-- At `t = b` (`a ≠ b`, `0 < N`), `clampedPiecewiseConstFun` clamps cleanly to `u (N - 1)`. -/
theorem clampedPiecewiseConstFun_apply_right {U : Type*} {a b : ℝ} {N : ℕ}
    (hab : a ≠ b) (hN : 0 < N) (u : ℕ → U) :
    clampedPiecewiseConstFun a b N u b = u (N - 1) := by
  have hstep : timeGridStep a b N ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hN.ne')
  have hdiv : (b - a) / timeGridStep a b N = (N : ℝ) := by
    rw [← nat_mul_timeGridStep a b hN.ne', mul_div_cancel_right₀ _ hstep]
  rw [clampedPiecewiseConstFun_apply, hdiv, Nat.floor_natCast, min_eq_right (Nat.sub_le N 1)]

/-- On `[a, b)` (`a < b`, `0 < N`), `clampedPiecewiseConstFun` agrees pointwise with
`piecewiseConstFun`. -/
theorem clampedPiecewiseConstFun_eq_piecewiseConstFun_of_mem_Ico {U : Type*} {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (u : ℕ → U) (ht : t ∈ Ico a b) :
    clampedPiecewiseConstFun a b N u t = piecewiseConstFun a b N u t := by
  rw [clampedPiecewiseConstFun_apply, piecewiseConstFun_apply,
    min_eq_left (Nat.le_sub_one_of_lt (floor_timeGrid_lt_and_mem_Ico hab hN ht).1)]

/-- Every value taken by `clampedPiecewiseConstFun a b N u` (`0 < N`) is `u k` for some `k < N`. -/
theorem clampedPiecewiseConstFun_mem_image {U : Type*} {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (u : ℕ → U) (t : ℝ) : ∃ k < N, clampedPiecewiseConstFun a b N u t = u k :=
  ⟨min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one), rfl⟩

/-- If `u k ∈ Ω` for all `k < N` (`0 < N`), then `clampedPiecewiseConstFun a b N u t ∈ Ω` for
every `t : ℝ` (and in particular for all `t ∈ Icc a b`). -/
theorem clampedPiecewiseConstFun_mem_set {U : Type*} {Ω : Set U} {a b : ℝ} {N : ℕ}
    (hN : 0 < N) {u : ℕ → U} (hu : ∀ k < N, u k ∈ Ω) (t : ℝ) :
    clampedPiecewiseConstFun a b N u t ∈ Ω := by
  obtain ⟨k, hk, heq⟩ := clampedPiecewiseConstFun_mem_image hN u t; rw [heq]; exact hu k hk

end UniformTimeGrid

section ExactRiemannSums

/-- **Unconditional interval integrability of `g ∘ piecewiseConstFun`** for any map `g : U → F`
into a normed group, without any continuity or measurability assumption on `g`. -/
theorem intervalIntegrable_comp_piecewiseConstFun {U F : Type*} [NormedAddCommGroup F]
    (a b : ℝ) (N : ℕ) (u : ℕ → U) (g : U → F) :
    IntervalIntegrable (fun t ↦ g (piecewiseConstFun a b N u t)) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  · rcases eq_or_ne N 0 with rfl | hN
    · simp [piecewiseConstFun_apply]
    · have hint : IntervalIntegrable (fun t ↦ g (piecewiseConstFun a b N u t)) volume
          (timeGridNode a b N 0) (timeGridNode a b N N) :=
        IntervalIntegrable.trans_iterate fun k _ ↦
          intervalIntegrable_const.congr_uIoo fun t ht ↦ by
            rw [piecewiseConstFun_apply_of_mem_uIoo hab (Nat.pos_of_ne_zero hN) u ht]
      rwa [timeGridNode_zero, timeGridNode_eq_right a b hN] at hint

/-- **Unconditional interval integrability of `g ∘ clampedPiecewiseConstFun`** for any map
`g : U → F` into a normed group, without any continuity or measurability assumption on `g`. -/
theorem intervalIntegrable_comp_clampedPiecewiseConstFun {U F : Type*} [NormedAddCommGroup F]
    (a b : ℝ) (N : ℕ) (u : ℕ → U) (g : U → F) :
    IntervalIntegrable (fun t ↦ g (clampedPiecewiseConstFun a b N u t)) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  · rcases eq_or_ne N 0 with rfl | hN
    · simp [clampedPiecewiseConstFun_apply]
    · have hint : IntervalIntegrable (fun t ↦ g (clampedPiecewiseConstFun a b N u t)) volume
          (timeGridNode a b N 0) (timeGridNode a b N N) :=
        IntervalIntegrable.trans_iterate fun k hk ↦
          intervalIntegrable_const.congr_uIoo fun t ht ↦ by
            rw [clampedPiecewiseConstFun_apply_of_mem_uIoo hab (Nat.pos_of_ne_zero hN) hk u ht]
      rwa [timeGridNode_zero, timeGridNode_eq_right a b hN] at hint

private theorem integral_comp_gridStep_of_eqOn {U F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {N : ℕ} (hN : 0 < N) (u : ℕ → U) (g : U → F) (ψ : ℝ → U)
    (heq :
      ∀ k < N, ∀ t ∈ uIoo (timeGridNode a b N k) (timeGridNode a b N (k + 1)), ψ t = u k) :
    ∫ t in a..b, g (ψ t) = timeGridStep a b N • ∑ k ∈ Finset.range N, g (u k) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t ↦ g (ψ t)) (μ := volume) (a := timeGridNode a b N) (n := N) fun k hk ↦
      intervalIntegrable_const.congr_uIoo fun t ht ↦ by rw [heq k hk t ht]
  rw [timeGridNode_zero, timeGridNode_eq_right a b hN.ne'] at hsum
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcongr : ∫ t in timeGridNode a b N k..timeGridNode a b N (k + 1), g (ψ t) =
      ∫ _ in timeGridNode a b N k..timeGridNode a b N (k + 1), g (u k) :=
    intervalIntegral.integral_congr_uIoo fun t ht ↦ by rw [heq k (Finset.mem_range.mp hk) t ht]
  rw [hcongr, intervalIntegral.integral_const, timeGridNode_succ_sub]

/-- **Exact Riemann-sum interval integral for `piecewiseConstFun`.** For `0 < N` and any
`g : U → F` into a real Banach space,
`∫ t in a..b, g (piecewiseConstFun a b N u t) =`
`timeGridStep a b N • ∑ k ∈ range N, g (u k)`. -/
theorem integral_comp_piecewiseConstFun {U F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) {N : ℕ} (hN : 0 < N) (u : ℕ → U) (g : U → F) :
    ∫ t in a..b, g (piecewiseConstFun a b N u t) =
      timeGridStep a b N • ∑ k ∈ Finset.range N, g (u k) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · exact integral_comp_gridStep_of_eqOn hN u g (piecewiseConstFun a b N u)
      fun k _ t ht ↦ piecewiseConstFun_apply_of_mem_uIoo hab hN u ht

/-- **Exact Riemann-sum interval integral for `clampedPiecewiseConstFun`.** For `0 < N` and any
`g : U → F` into a real Banach space,
`∫ t in a..b, g (clampedPiecewiseConstFun a b N u t) =`
`timeGridStep a b N • ∑ k ∈ range N, g (u k)`. -/
theorem integral_comp_clampedPiecewiseConstFun {U F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) {N : ℕ} (hN : 0 < N) (u : ℕ → U) (g : U → F) :
    ∫ t in a..b, g (clampedPiecewiseConstFun a b N u t) =
      timeGridStep a b N • ∑ k ∈ Finset.range N, g (u k) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · exact integral_comp_gridStep_of_eqOn hN u g (clampedPiecewiseConstFun a b N u)
      fun k hk t ht ↦ clampedPiecewiseConstFun_apply_of_mem_uIoo hab hN hk u ht

end ExactRiemannSums

/-! ### Discrete Runge–Kutta rollouts and piecewise-linear Euler bridge -/

section DiscreteRungeKuttaRollout

/-- A sequence `(z, Y, u)` solves the **autonomous controlled `ButcherTableau` transcription**
for `T : ButcherTableau s` and `f : E → U → E` on `[a, b]` with `N` steps if at every step
`k < N`, `Y k` is a `T.IsStageSolution` for `fun x ↦ f x (u k)` at step `timeGridStep a b N` from
`z k`, and `z (k + 1) = T.stageOut (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k)`. -/
@[expose] def IsRKControlledSeq {E U : Type*} [AddCommMonoid E] [Module ℝ E] {s : ℕ}
    (T : ButcherTableau s) (f : E → U → E) (a b : ℝ) (N : ℕ)
    (z : ℕ → E) (Y : ℕ → Fin s → E) (u : ℕ → U) : Prop :=
  ∀ k < N,
    T.IsStageSolution (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k) ∧
      z (k + 1) = T.stageOut (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k)

lemma isRKControlledSeq_def {E U : Type*} [AddCommMonoid E] [Module ℝ E] {s : ℕ}
    (T : ButcherTableau s) (f : E → U → E) (a b : ℝ) (N : ℕ)
    (z : ℕ → E) (Y : ℕ → Fin s → E) (u : ℕ → U) :
    IsRKControlledSeq T f a b N z Y u = (∀ k < N,
      T.IsStageSolution (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k) ∧
        z (k + 1) = T.stageOut (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k)) := rfl

@[simp, grind =] lemma isRKControlledSeq_iff {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} {T : ButcherTableau s} {f : E → U → E} {a b : ℝ} {N : ℕ}
    {z : ℕ → E} {Y : ℕ → Fin s → E} {u : ℕ → U} :
    IsRKControlledSeq T f a b N z Y u ↔ ∀ k < N,
      T.IsStageSolution (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k) ∧
        z (k + 1) = T.stageOut (fun x ↦ f x (u k)) (timeGridStep a b N) (z k) (Y k) := Iff.rfl

/-- Specialization of `IsRKControlledSeq` to `forwardEulerTableau`: stage `0` equals `z k` and
`z (k + 1) = z k + timeGridStep a b N • f (z k) (u k)` for every `k < N`. -/
theorem isRKControlledSeq_forwardEulerTableau_iff {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → U → E} {a b : ℝ} {N : ℕ} {z : ℕ → E} {Y : ℕ → Fin 1 → E}
    {u : ℕ → U} :
    IsRKControlledSeq forwardEulerTableau f a b N z Y u ↔
      ∀ k < N, Y k 0 = z k ∧ z (k + 1) = z k + timeGridStep a b N • f (z k) (u k) := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨hstage, hout⟩ := h k hk
    have hY0 : Y k 0 = z k := by
      simpa [ButcherTableau.isStageSolution_iff_forall] using
        (ButcherTableau.isStageSolution_iff_forall.mp hstage 0).symm
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one] at hout
    simp only [Fin.isValue, forwardEulerTableau_weights_apply, one_smul, hY0] at hout
    exact ⟨hY0, hout⟩
  · obtain ⟨hY0, hstep⟩ := h k hk
    refine ⟨ButcherTableau.isStageSolution_iff_forall.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i; simp [hY0]
    · rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]; simpa [hY0] using hstep

/-- **Non-autonomous controlled Runge–Kutta transcription** for `T : ButcherTableau s` and
time-dependent dynamics `f : ℝ → E → U → E`, evaluating stage `j` at abscissa
`timeGridNode a b N k + T.nodes j * timeGridStep a b N`. -/
@[expose] def IsNonautonomousRKControlledSeq {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} (T : ButcherTableau s) (f : ℝ → E → U → E) (a b : ℝ) (N : ℕ)
    (z : ℕ → E) (Y : ℕ → Fin s → E) (u : ℕ → U) : Prop :=
  ∀ k < N, let h := timeGridStep a b N; let t_k := timeGridNode a b N k
    (∀ i : Fin s,
      z k + h • ∑ j, T.matrix i j • f (t_k + T.nodes j * h) (Y k j) (u k) = Y k i) ∧
      z (k + 1) = z k + h • ∑ i, T.weights i • f (t_k + T.nodes i * h) (Y k i) (u k)

lemma isNonautonomousRKControlledSeq_def {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} (T : ButcherTableau s) (f : ℝ → E → U → E) (a b : ℝ) (N : ℕ)
    (z : ℕ → E) (Y : ℕ → Fin s → E) (u : ℕ → U) :
    IsNonautonomousRKControlledSeq T f a b N z Y u =
      (∀ k < N, let h := timeGridStep a b N; let t_k := timeGridNode a b N k
        (∀ i : Fin s,
          z k + h • ∑ j, T.matrix i j • f (t_k + T.nodes j * h) (Y k j) (u k) = Y k i) ∧
        z (k + 1) = z k + h • ∑ i, T.weights i • f (t_k + T.nodes i * h) (Y k i) (u k)) := rfl

@[simp, grind =] lemma isNonautonomousRKControlledSeq_iff {E U : Type*}
    [AddCommMonoid E] [Module ℝ E] {s : ℕ} {T : ButcherTableau s} {f : ℝ → E → U → E}
    {a b : ℝ} {N : ℕ} {z : ℕ → E} {Y : ℕ → Fin s → E} {u : ℕ → U} :
    IsNonautonomousRKControlledSeq T f a b N z Y u ↔
      ∀ k < N, let h := timeGridStep a b N; let t_k := timeGridNode a b N k
        (∀ i : Fin s,
          z k + h • ∑ j, T.matrix i j • f (t_k + T.nodes j * h) (Y k j) (u k) = Y k i) ∧
        z (k + 1) = z k + h • ∑ i, T.weights i • f (t_k + T.nodes i * h) (Y k i) (u k) :=
  Iff.rfl

/-- For time-independent dynamics `fun _ x v ↦ f x v`, `IsNonautonomousRKControlledSeq`
reduces identically to `IsRKControlledSeq`. -/
theorem isNonautonomousRKControlledSeq_const_time_iff {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : ℕ} {T : ButcherTableau s} {f : E → U → E} {a b : ℝ} {N : ℕ}
    {z : ℕ → E} {Y : ℕ → Fin s → E} {u : ℕ → U} :
    IsNonautonomousRKControlledSeq T (fun _ ↦ f) a b N z Y u ↔
      IsRKControlledSeq T f a b N z Y u := by
  simp only [isNonautonomousRKControlledSeq_iff, isRKControlledSeq_iff,
    ButcherTableau.isStageSolution_iff_forall, ButcherTableau.stageOut_apply]

/-- Recursive **discrete controlled rollout** advancing `z 0 = x₀` via
`z (k + 1) = Φ h (u k) (z k)` for a controlled one-step update map `Φ : ℝ → U → E → E`. -/
@[expose] def discreteControlledRollout {E U : Type*} (Φ : ℝ → U → E → E) (h : ℝ)
    (x₀ : E) (u : ℕ → U) : ℕ → E
  | 0 => x₀
  | k + 1 => Φ h (u k) (discreteControlledRollout Φ h x₀ u k)

lemma discreteControlledRollout_def {E U : Type*} (Φ : ℝ → U → E → E) (h : ℝ) (x₀ : E)
    (u : ℕ → U) :
    discreteControlledRollout Φ h x₀ u =
      fun k ↦ Nat.rec x₀ (fun j acc ↦ Φ h (u j) acc) k := by
  ext k; induction k <;> simp [discreteControlledRollout, *]

@[simp, grind =] lemma discreteControlledRollout_zero {E U : Type*} (Φ : ℝ → U → E → E)
    (h : ℝ) (x₀ : E) (u : ℕ → U) : discreteControlledRollout Φ h x₀ u 0 = x₀ := rfl

@[simp, grind =] lemma discreteControlledRollout_succ {E U : Type*} (Φ : ℝ → U → E → E)
    (h : ℝ) (x₀ : E) (u : ℕ → U) (k : ℕ) :
    discreteControlledRollout Φ h x₀ u (k + 1) =
      Φ h (u k) (discreteControlledRollout Φ h x₀ u k) := rfl

/-- Every rollout generated by `T.stageOut` over stage solutions `Y_sol` satisfies
`IsRKControlledSeq T f a b N`. -/
theorem isRKControlledSeq_discreteControlledRollout_of_stageOut {E U : Type*}
    [AddCommMonoid E] [Module ℝ E] {s : ℕ} (T : ButcherTableau s) (f : E → U → E)
    (a b : ℝ) (N : ℕ) (x₀ : E) (u : ℕ → U) (Y_sol : ℝ → U → E → Fin s → E)
    (hsol : ∀ k < N, ∀ z : E, T.IsStageSolution (fun x ↦ f x (u k)) (timeGridStep a b N) z
      (Y_sol (timeGridStep a b N) (u k) z)) :
    let h := timeGridStep a b N
    let Φ : ℝ → U → E → E :=
      fun τ v y₀ ↦ T.stageOut (fun x ↦ f x v) τ y₀ (Y_sol τ v y₀)
    let z := discreteControlledRollout Φ h x₀ u
    IsRKControlledSeq T f a b N z (fun k ↦ Y_sol h (u k) (z k)) u :=
  fun k hk ↦ ⟨hsol k hk _, rfl⟩

/-- Explicit Forward Euler rollout satisfies `IsRKControlledSeq forwardEulerTableau`. -/
theorem isRKControlledSeq_discreteControlledRollout_forwardEuler {E U : Type*}
    [AddCommMonoid E] [Module ℝ E] (f : E → U → E) (a b : ℝ) (N : ℕ) (x₀ : E)
    (u : ℕ → U) :
    let z := discreteControlledRollout (fun h v y ↦ y + h • f y v) (timeGridStep a b N) x₀ u
    IsRKControlledSeq forwardEulerTableau f a b N z (fun k _ ↦ z k) u :=
  isRKControlledSeq_forwardEulerTableau_iff.mpr fun _ _ ↦ ⟨rfl, rfl⟩

/-- The **discrete Runge–Kutta running cost sum**
`timeGridStep a b N * ∑ k ∈ Finset.range N, ℓ (timeGridNode a b N k) (z k) (u k)`. -/
@[expose] noncomputable def discreteRKSum {E U : Type*} (ℓ : ℝ → E → U → ℝ) (a b : ℝ)
    (N : ℕ) (z : ℕ → E) (u : ℕ → U) : ℝ :=
  timeGridStep a b N * ∑ k ∈ Finset.range N, ℓ (timeGridNode a b N k) (z k) (u k)

lemma discreteRKSum_def {E U : Type*} (ℓ : ℝ → E → U → ℝ) (a b : ℝ) (N : ℕ)
    (z : ℕ → E) (u : ℕ → U) :
    discreteRKSum ℓ a b N z u =
      timeGridStep a b N * ∑ k ∈ Finset.range N, ℓ (timeGridNode a b N k) (z k) (u k) := rfl

@[simp, grind =] lemma discreteRKSum_apply {E U : Type*} (ℓ : ℝ → E → U → ℝ) (a b : ℝ)
    (N : ℕ) (z : ℕ → E) (u : ℕ → U) :
    discreteRKSum ℓ a b N z u =
      timeGridStep a b N * ∑ k ∈ Finset.range N, ℓ (timeGridNode a b N k) (z k) (u k) := rfl

/-- On `N = 0` steps, `discreteRKSum` vanishes. -/
theorem discreteRKSum_zero {E U : Type*} (ℓ : ℝ → E → U → ℝ) (a b : ℝ) (z : ℕ → E)
    (u : ℕ → U) : discreteRKSum ℓ a b 0 z u = 0 := by simp [discreteRKSum_apply]

/-- On a degenerate horizon `a..a`, `discreteRKSum` vanishes. -/
theorem discreteRKSum_same {E U : Type*} (ℓ : ℝ → E → U → ℝ) (a : ℝ) (N : ℕ)
    (z : ℕ → E) (u : ℕ → U) : discreteRKSum ℓ a a N z u = 0 := by
  simp [discreteRKSum_apply]

/-- Monotonicity of `discreteRKSum` when `a ≤ b` under pointwise inequality on `k < N`. -/
theorem discreteRKSum_mono {E U : Type*} {ℓ₁ ℓ₂ : ℝ → E → U → ℝ} {a b : ℝ}
    (hab : a ≤ b) (N : ℕ) {z₁ z₂ : ℕ → E} {u₁ u₂ : ℕ → U}
    (hle : ∀ k < N, ℓ₁ (timeGridNode a b N k) (z₁ k) (u₁ k) ≤
      ℓ₂ (timeGridNode a b N k) (z₂ k) (u₂ k)) :
    discreteRKSum ℓ₁ a b N z₁ u₁ ≤ discreteRKSum ℓ₂ a b N z₂ u₂ :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k hk ↦ hle k (Finset.mem_range.mp hk)) (timeGridStep_nonneg hab N)

/-- For autonomous `L : E → U → ℝ` and `0 < N`, `discreteRKSum (fun _ ↦ L)` equals the
interval integral of `L` along `clampedPiecewiseConstFun` trajectories and controls. -/
theorem discreteRKSum_const_time_eq_integral {E U : Type*} (L : E → U → ℝ) (a b : ℝ)
    {N : ℕ} (hN : 0 < N) (z : ℕ → E) (u : ℕ → U) :
    discreteRKSum (fun _ ↦ L) a b N z u =
      ∫ t in a..b,
        L (clampedPiecewiseConstFun a b N z t) (clampedPiecewiseConstFun a b N u t) := by
  simpa [discreteRKSum_apply, smul_eq_mul] using
    (integral_comp_clampedPiecewiseConstFun a b hN (fun k ↦ (z k, u k))
      (fun p ↦ L p.1 p.2)).symm

end DiscreteRungeKuttaRollout

section PiecewiseLinearEulerBridge

/-- **Piecewise-linear interpolated curve** connecting discrete nodes `z 0, z 1, ..., z N` on
`[a, b]`: on each subinterval `[t_k, t_{k+1}]` (`k < N`), affinely interpolates from `z k` to
`z (k + 1)`. -/
@[expose] noncomputable def piecewiseLinearCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (z : ℕ → E) (t : ℝ) : E :=
  let k := min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1)
  z k + ((t - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k)

lemma piecewiseLinearCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (z : ℕ → E) :
    piecewiseLinearCurve a b N z = fun t ↦
      let k := min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1)
      z k + ((t - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k) := rfl

@[simp, grind =] lemma piecewiseLinearCurve_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (z : ℕ → E) (t : ℝ) :
    piecewiseLinearCurve a b N z t =
      let k := min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1)
      z k + ((t - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k) := rfl

/-- On each closed grid subinterval `[t_k, t_{k+1}]` (`a < b`, `0 < N`, `k < N`),
`piecewiseLinearCurve a b N z` coincides with the affine interpolant between `z k` and `z (k + 1)`.
-/
theorem piecewiseLinearCurve_eqOn_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N) (hk : k < N) (z : ℕ → E) :
    EqOn (piecewiseLinearCurve a b N z)
      (fun t ↦ z k + ((t - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k))
      (Icc (timeGridNode a b N k) (timeGridNode a b N (k + 1))) := by
  intro t ht
  have hh : 0 < timeGridStep a b N := timeGridStep_pos hab hN
  rcases ht.2.eq_or_lt with h_right | h_lt
  · rw [h_right, piecewiseLinearCurve_apply]
    have hdiv_fl :
        (timeGridNode a b N (k + 1) - a) / timeGridStep a b N = ((k + 1 : ℕ) : ℝ) := by
      rw [timeGridNode_sub_left, mul_div_cancel_right₀ _ hh.ne', Nat.cast_add, Nat.cast_one]
    rcases Nat.lt_or_eq_of_le hk with hk1 | hk_eq
    · have hmin : min ⌊(timeGridNode a b N (k + 1) - a) / timeGridStep a b N⌋₊ (N - 1) =
          k + 1 := by rw [hdiv_fl, Nat.floor_natCast, min_eq_left (Nat.le_sub_one_of_lt hk1)]
      simp only [hmin, sub_self, zero_div, zero_smul, add_zero, timeGridNode_succ_sub,
        div_self hh.ne', one_smul, add_sub_cancel]
    · have hmin :
          min ⌊(timeGridNode a b N (k + 1) - a) / timeGridStep a b N⌋₊ (N - 1) = k := by
        rw [hdiv_fl, Nat.floor_natCast]; omega
      simp only [hmin]
  · rw [piecewiseLinearCurve_apply]
    have hmin : min ⌊(t - a) / timeGridStep a b N⌋₊ (N - 1) = k := by
      rw [floor_timeGrid_eq_of_mem_Ico hab hN ⟨ht.1, h_lt⟩,
        min_eq_left (Nat.le_sub_one_of_lt hk)]
    simp only [hmin]

/-- At every grid node `timeGridNode a b N k` (`k ≤ N`, `a < b`, `0 < N`), `piecewiseLinearCurve`
attains `z k`. -/
theorem piecewiseLinearCurve_node {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N) (hk : k ≤ N) (z : ℕ → E) :
    piecewiseLinearCurve a b N z (timeGridNode a b N k) = z k := by
  rcases Nat.lt_or_eq_of_le hk with hlt | hk_eq
  · have heq := piecewiseLinearCurve_eqOn_Icc hab hN hlt z
      ⟨le_rfl, monotone_timeGridNode hab.le N (Nat.le_succ k)⟩
    simpa [sub_self, zero_div] using heq
  · rw [hk_eq]
    have hpred : N - 1 < N := Nat.sub_lt hN zero_lt_one
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have heq := piecewiseLinearCurve_eqOn_Icc hab hN hpred z
      ⟨monotone_timeGridNode hab.le N (Nat.sub_le N 1), by rw [hN_eq]⟩
    dsimp only at heq
    have hh : timeGridStep a b N ≠ 0 := (timeGridStep_pos hab hN).ne'
    have hdiff : (timeGridNode a b N (N - 1 + 1) - timeGridNode a b N (N - 1)) /
        timeGridStep a b N = 1 := by rw [timeGridNode_succ_sub, div_self hh]
    rw [hN_eq] at heq hdiff; rw [heq, hdiff, one_smul, add_sub_cancel]

/-- At the left endpoint `t = a` (`a < b`, `0 < N`), `piecewiseLinearCurve a b N z a = z 0`. -/
theorem piecewiseLinearCurve_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (z : ℕ → E) :
    piecewiseLinearCurve a b N z a = z 0 := by
  have h := piecewiseLinearCurve_node hab hN (Nat.zero_le N) z; rwa [timeGridNode_zero] at h

/-- At the right endpoint `t = b` (`a < b`, `0 < N`), `piecewiseLinearCurve a b N z b = z N`. -/
theorem piecewiseLinearCurve_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (z : ℕ → E) :
    piecewiseLinearCurve a b N z b = z N := by
  have h := piecewiseLinearCurve_node hab hN le_rfl z; rwa [timeGridNode_eq_right a b hN.ne'] at h

/-- **Exact Bolza cost identity for the piecewise-linear Euler bridge:** the continuous
`Dynamics.bolzaCost` of `(piecewiseLinearCurve a b N z, clampedPiecewiseConstFun a b N u)` under
the zero-order-hold running cost `fun t _ v ↦ L (clampedPiecewiseConstFun a b N z t) v` and
terminal cost `Φ` equals `discreteRKSum (fun _ ↦ L) a b N z u + Φ (z N)`. -/
theorem bolzaCost_piecewiseLinearCurve_zoh {E U : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → U → ℝ) (Φ : E → ℝ) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (z : ℕ → E) (u : ℕ → U) :
    bolzaCost (fun t _ v ↦ L (clampedPiecewiseConstFun a b N z t) v) Φ a b
        (piecewiseLinearCurve a b N z) (clampedPiecewiseConstFun a b N u) =
      discreteRKSum (fun _ ↦ L) a b N z u + Φ (z N) := by
  rw [bolzaCost_apply, piecewiseLinearCurve_right hab hN z,
    discreteRKSum_const_time_eq_integral L a b hN z u]

/-- Every piecewise-linear grid curve `piecewiseLinearCurve a b N z` (`a < b`, `0 < N`) is
`TauCeti.IsPiecewiseC1On` on `[a, b]`. -/
theorem isPiecewiseC1On_piecewiseLinearCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (z : ℕ → E) :
    TauCeti.IsPiecewiseC1On (piecewiseLinearCurve a b N z) a b := by
  have hchain : ∀ k < N, TauCeti.IsPiecewiseC1On (piecewiseLinearCurve a b N z)
      (timeGridNode a b N k) (timeGridNode a b N (k + 1)) := fun k hk ↦ by
    let g : ℝ → E := fun t ↦
      z k + ((t - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k)
    have hg : ContDiff ℝ 1 g :=
      contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hg.contDiffOn).congr ?_
    rw [uIcc_of_le (monotone_timeGridNode hab.le N (Nat.le_succ k))]
    exact piecewiseLinearCurve_eqOn_Icc hab hN hk z
  simpa only [timeGridNode_zero, timeGridNode_eq_right a b hN.ne'] using
    TauCeti.IsPiecewiseC1On.trans_iterate hchain

/-- Continuity of `piecewiseLinearCurve a b N z` on `Icc a b` (`a < b`, `0 < N`). -/
theorem continuousOn_piecewiseLinearCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (z : ℕ → E) :
    ContinuousOn (piecewiseLinearCurve a b N z) (Icc a b) :=
  (uIcc_of_le hab.le) ▸ (isPiecewiseC1On_piecewiseLinearCurve hab hN z).continuousOn

/-- On each open grid cell `(t_k, t_{k+1})` (`a < b`, `0 < N`, `k < N`), `piecewiseLinearCurve`
has constant derivative `(timeGridStep a b N)⁻¹ • (z (k + 1) - z k)`. -/
theorem hasDerivAt_piecewiseLinearCurve_of_mem_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t : ℝ} {N k : ℕ}
    (hab : a < b) (hN : 0 < N) (hk : k < N) (z : ℕ → E)
    (ht : t ∈ Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :
    HasDerivAt (piecewiseLinearCurve a b N z)
      ((timeGridStep a b N)⁻¹ • (z (k + 1) - z k)) t := by
  let g : ℝ → E := fun s ↦
    z k + ((s - timeGridNode a b N k) / timeGridStep a b N) • (z (k + 1) - z k)
  have hs : HasDerivAt (fun s ↦ ((s - timeGridNode a b N k) / timeGridStep a b N) •
      (z (k + 1) - z k)) ((timeGridStep a b N)⁻¹ • (z (k + 1) - z k)) t := by
    have hraw := (((hasDerivAt_id t).sub_const (timeGridNode a b N k)).div_const
      (timeGridStep a b N)).smul_const (z (k + 1) - z k)
    rwa [one_div] at hraw
  refine ((hasDerivAt_const_add_iff (z k)).mpr hs).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_mem
  exact piecewiseLinearCurve_eqOn_Icc hab hN hk z (Ioo_subset_Icc_self hs_mem)

private lemma floor_mem_range_and_Ioo_of_notMem_gridNodes {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (ht : t ∈ Ioo a b \ (gridNodesFinset a b N : Set ℝ)) :
    let k := ⌊(t - a) / timeGridStep a b N⌋₊
    k < N ∧ t ∈ Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)) := by
  obtain ⟨hk_lt, ht_Ico⟩ := floor_timeGrid_lt_and_mem_Ico hab hN (Ioo_subset_Ico_self ht.1)
  have hne : timeGridNode a b N ⌊(t - a) / timeGridStep a b N⌋₊ ≠ t := fun h_eq ↦
    ht.2 (Finset.mem_coe.mpr (mem_gridNodesFinset_iff.mpr ⟨_, hk_lt.le, h_eq⟩))
  exact ⟨hk_lt, lt_of_le_of_ne ht_Ico.1 hne, ht_Ico.2⟩

/-- Off the finite breakpoint set `gridNodesFinset a b N`, `piecewiseLinearCurve` has
derivative `(timeGridStep a b N)⁻¹ • (z_{k+1} - z_k)` where
`k = ⌊(t - a) / timeGridStep a b N⌋₊`. -/
theorem hasDerivAt_piecewiseLinearCurve_off_gridNodesFinset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (z : ℕ → E)
    (ht : t ∈ Ioo a b \ (gridNodesFinset a b N : Set ℝ)) :
    HasDerivAt (piecewiseLinearCurve a b N z)
      ((timeGridStep a b N)⁻¹ • (clampedPiecewiseConstFun a b N (fun k ↦ z (k + 1)) t -
        clampedPiecewiseConstFun a b N z t)) t := by
  obtain ⟨hk_lt, ht_Ioo⟩ := floor_mem_range_and_Ioo_of_notMem_gridNodes hab hN ht
  rw [clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ (Ioo_subset_Ico_self ht_Ioo),
    clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ (Ioo_subset_Ico_self ht_Ioo)]
  exact hasDerivAt_piecewiseLinearCurve_of_mem_Ioo hab hN hk_lt z ht_Ioo

/-- On `[a, b]` (`a < b`, `0 < N`), the linear interpolation deviation
`‖piecewiseLinearCurve a b N z t - clampedPiecewiseConstFun a b N z t‖` is bounded by the
step jump
`‖clampedPiecewiseConstFun a b N (fun k ↦ z (k + 1)) t - clampedPiecewiseConstFun a b N z t‖`.
-/
theorem norm_piecewiseLinearCurve_sub_clampedPiecewiseConstFun_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (z : ℕ → E) (ht : t ∈ Icc a b) :
    ‖piecewiseLinearCurve a b N z t - clampedPiecewiseConstFun a b N z t‖ ≤
      ‖clampedPiecewiseConstFun a b N (fun k ↦ z (k + 1)) t -
        clampedPiecewiseConstFun a b N z t‖ := by
  have hh := timeGridStep_pos hab hN
  rcases ht.2.eq_or_lt with htb_eq | htb
  · rw [htb_eq, piecewiseLinearCurve_right hab hN z,
      clampedPiecewiseConstFun_apply_right hab.ne hN,
      clampedPiecewiseConstFun_apply_right hab.ne hN, show N - 1 + 1 = N by omega]
  · let k := ⌊(t - a) / timeGridStep a b N⌋₊
    obtain ⟨hk_lt, ht_Ico⟩ := floor_timeGrid_lt_and_mem_Ico hab hN ⟨ht.1, htb⟩
    rw [piecewiseLinearCurve_eqOn_Icc hab hN hk_lt z (Ico_subset_Icc_self ht_Ico),
      clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ ht_Ico,
      clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ ht_Ico,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hratio_nonneg : 0 ≤ (t - timeGridNode a b N k) / timeGridStep a b N :=
      div_nonneg (sub_nonneg.mpr ht_Ico.1) hh.le
    have hratio_le : (t - timeGridNode a b N k) / timeGridStep a b N ≤ 1 := by
      rw [div_le_one hh, ← timeGridNode_succ_sub a b N k]; linarith [ht_Ico.2]
    rw [abs_of_nonneg hratio_nonneg]; exact mul_le_of_le_one_left (norm_nonneg _) hratio_le

section HilbertBridge

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Along a Forward Euler rollout `z (k + 1) = z k + timeGridStep a b N • f (z k) (u k)`, the
piecewise-linear curve has exact derivative `f (clampedPiecewiseConstFun ... z t)
(clampedPiecewiseConstFun ... u t)` off `gridNodesFinset a b N`. -/
theorem hasDerivAt_piecewiseLinearCurve_of_euler {f : H → U → H} {a b t : ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) {z : ℕ → H} {u : ℕ → U}
    (heuler : ∀ k < N, z (k + 1) = z k + timeGridStep a b N • f (z k) (u k))
    (ht : t ∈ Ioo a b \ (gridNodesFinset a b N : Set ℝ)) :
    HasDerivAt (piecewiseLinearCurve a b N z)
      (f (clampedPiecewiseConstFun a b N z t) (clampedPiecewiseConstFun a b N u t)) t := by
  let k := ⌊(t - a) / timeGridStep a b N⌋₊
  obtain ⟨hk_lt, ht_Ioo⟩ := floor_mem_range_and_Ioo_of_notMem_gridNodes hab hN ht
  have ht_Ico := Ioo_subset_Ico_self ht_Ioo
  rw [clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ ht_Ico,
    clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hk_lt _ ht_Ico]
  have hh := (timeGridStep_pos hab hN).ne'
  have hslope : (timeGridStep a b N)⁻¹ • (z (k + 1) - z k) = f (z k) (u k) := by
    rw [heuler k hk_lt, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [← hslope]; exact hasDerivAt_piecewiseLinearCurve_of_mem_Ioo hab hN hk_lt z ht_Ioo

/-- **Continuous piecewise-linear Euler direct-transcription bridge (zero-order-hold ODE).**
Given `a < b`, `0 < N`, `z 0 = x₀`, `∀ k < N, u k ∈ Ω`, and Euler step updates
`z (k + 1) = z k + timeGridStep a b N • f (z k) (u k)`, the pair
`(piecewiseLinearCurve a b N z, clampedPiecewiseConstFun a b N u)` is a
`Dynamics.IsPiecewiseAdmissibleProcess` for the step-frozen dynamics and running cost with zero
extra integrability assumptions. -/
theorem isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U} {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) {x₀ : H} {z : ℕ → H} {u : ℕ → U} (hz₀ : z 0 = x₀)
    (hu_mem : ∀ k < N, u k ∈ Ω)
    (heuler : ∀ k < N, z (k + 1) = z k + timeGridStep a b N • f (z k) (u k)) :
    IsPiecewiseAdmissibleProcess (fun t _ v ↦ f (clampedPiecewiseConstFun a b N z t) v)
      (fun t _ v ↦ L (clampedPiecewiseConstFun a b N z t) v) Ω a b x₀
      (piecewiseLinearCurve a b N z) (clampedPiecewiseConstFun a b N u) := by
  refine isPiecewiseAdmissibleProcess_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, gridNodesFinset a b N, ?_⟩
  · rw [piecewiseLinearCurve_left hab hN z, hz₀]
  · exact continuousOn_piecewiseLinearCurve hab hN z
  · exact fun t _ ↦ clampedPiecewiseConstFun_mem_set hN hu_mem t
  · exact intervalIntegrable_comp_clampedPiecewiseConstFun a b N (fun k ↦ (z k, u k))
      (fun p ↦ f p.1 p.2)
  · exact intervalIntegrable_comp_clampedPiecewiseConstFun a b N (fun k ↦ (z k, u k))
      (fun p ↦ L p.1 p.2)
  · exact fun t ht ↦ hasDerivAt_piecewiseLinearCurve_of_euler hab hN heuler ht

/-- **Exact `IsPiecewiseAdmissibleProcess` and `bolzaCost` bridge for state-independent
dynamics `x' = f u`.** When `f : U → H` and `L : U → ℝ` do not depend on state, the Euler
piecewise-linear curve and clamped piecewise-constant control form an exact
`IsPiecewiseAdmissibleProcess` for `(fun _ _ v ↦ f v, fun _ _ v ↦ L v)`. -/
theorem isPiecewiseAdmissibleProcess_piecewiseLinearCurve_controlOnly
    {f : U → H} {L : U → ℝ} {Φ : H → ℝ} {Ω : Set U} {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) {x₀ : H} {z : ℕ → H} {u : ℕ → U} (hz₀ : z 0 = x₀)
    (hu_mem : ∀ k < N, u k ∈ Ω)
    (heuler : ∀ k < N, z (k + 1) = z k + timeGridStep a b N • f (u k)) :
    IsPiecewiseAdmissibleProcess (fun _ _ v ↦ f v) (fun _ _ v ↦ L v) Ω a b x₀
        (piecewiseLinearCurve a b N z) (clampedPiecewiseConstFun a b N u) ∧
      bolzaCost (fun _ _ v ↦ L v) Φ a b
          (piecewiseLinearCurve a b N z) (clampedPiecewiseConstFun a b N u) =
        discreteRKSum (fun _ _ v ↦ L v) a b N z u + Φ (z N) :=
  ⟨isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh (f := fun _ v ↦ f v)
      (L := fun _ v ↦ L v) hab hN hz₀ hu_mem heuler,
   bolzaCost_piecewiseLinearCurve_zoh (fun _ v ↦ L v) Φ hab hN z u⟩

/-- **Perturbed-ODE `IsPiecewiseAdmissibleProcess` bridge for general nonlinear Euler rollouts.**
With explicit trajectory discretization defect, the piecewise-linear Euler interpolant satisfies
`IsPiecewiseAdmissibleProcess` for the perturbed dynamics
`fun t y v ↦ f y v + (f (z_pc t) (u_pc t) - f (x t) v)`. -/
theorem isPiecewiseAdmissibleProcess_piecewiseLinearCurve_perturbed
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U} {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) {x₀ : H} {z : ℕ → H} {u : ℕ → U} (hz₀ : z 0 = x₀)
    (hu_mem : ∀ k < N, u k ∈ Ω)
    (heuler : ∀ k < N, z (k + 1) = z k + timeGridStep a b N • f (z k) (u k))
    (hL_int : IntervalIntegrable (fun t ↦
      L (piecewiseLinearCurve a b N z t) (clampedPiecewiseConstFun a b N u t)) volume a b) :
    IsPiecewiseAdmissibleProcess
      (fun t y v ↦ f y v +
        (f (clampedPiecewiseConstFun a b N z t) (clampedPiecewiseConstFun a b N u t) -
          f (piecewiseLinearCurve a b N z t) v))
      (fun _ y v ↦ L y v) Ω a b x₀
      (piecewiseLinearCurve a b N z) (clampedPiecewiseConstFun a b N u) := by
  refine isPiecewiseAdmissibleProcess_iff.mpr
    ⟨?_, ?_, ?_, ?_, hL_int, gridNodesFinset a b N, ?_⟩
  · rw [piecewiseLinearCurve_left hab hN z, hz₀]
  · exact continuousOn_piecewiseLinearCurve hab hN z
  · exact fun t _ ↦ clampedPiecewiseConstFun_mem_set hN hu_mem t
  · have hint := intervalIntegrable_comp_clampedPiecewiseConstFun a b N (fun k ↦ (z k, u k))
      (fun p ↦ f p.1 p.2)
    simpa only [add_sub_cancel, clampedPiecewiseConstFun_apply] using hint
  · intro t ht
    simpa only [add_sub_cancel] using hasDerivAt_piecewiseLinearCurve_of_euler hab hN heuler ht

end HilbertBridge

end PiecewiseLinearEulerBridge

end Dynamics

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Bang-bang switching control on `[0, 1]` with `N = 2` and out-of-bounds extension `u 2 = 2`:
`clampedPiecewiseConstFun` stays in `[-1, 1]` everywhere (clamping `t = 1` to `-1`), whereas
unclamped `piecewiseConstFun` escapes `[-1, 1]` at `t = 1`. -/
theorem Dynamics.witness_clamped_vs_unclamped_bangBang :
    let u : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 2
    (∀ t : ℝ, Dynamics.clampedPiecewiseConstFun 0 1 2 u t ∈ Icc (-1 : ℝ) 1) ∧
      Dynamics.piecewiseConstFun 0 1 2 u 1 ∉ Icc (-1 : ℝ) 1 ∧
      (∫ t in (0 : ℝ)..1, Dynamics.clampedPiecewiseConstFun 0 1 2 u t) = 0 := by
  intro u
  refine ⟨Dynamics.clampedPiecewiseConstFun_mem_set (by omega) (fun k hk ↦ ?_), ?_, ?_⟩
  · interval_cases k <;> simp [u]
  · rw [Dynamics.piecewiseConstFun_apply_right (by norm_num) (by norm_num)]; norm_num [u]
  · rw [Dynamics.integral_comp_clampedPiecewiseConstFun 0 1 (by norm_num) u (fun x ↦ x),
      Finset.sum_range_succ, Finset.sum_range_one]; simp [u]

/-- Concrete 2-step Euler rollout of the tent trajectory on `[0, 1]` (`f x v = v`, `x₀ = 0`,
`u = (1, -1)`): satisfies `IsRKControlledSeq forwardEulerTableau`, reproduces `min t (1 - t)` on
`[0, 1]`, and certifies `IsPiecewiseAdmissibleProcess`. -/
theorem Dynamics.witness_euler_tent_bridge :
    let u : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -1
    let z := Dynamics.discreteControlledRollout
      (fun (h : ℝ) (v y : ℝ) ↦ y + h • v) (Dynamics.timeGridStep 0 1 2) 0 u
    Dynamics.IsRKControlledSeq forwardEulerTableau (fun _ v ↦ v) 0 1 2 z (fun k _ ↦ z k) u ∧
      Dynamics.IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ v : ℝ) ↦ v) (fun _ _ _ ↦ 0)
        (Icc (-1 : ℝ) 1) 0 1 0 (Dynamics.piecewiseLinearCurve 0 1 2 z)
        (Dynamics.clampedPiecewiseConstFun 0 1 2 u) ∧
      Dynamics.piecewiseLinearCurve 0 1 2 z (1 / 2) = 1 / 2 ∧
      Dynamics.piecewiseLinearCurve 0 1 2 z 1 = 0 := by
  intro u z
  have hroll := Dynamics.isRKControlledSeq_discreteControlledRollout_forwardEuler
    (fun (_ v : ℝ) ↦ v) 0 1 2 0 u
  have hadm := (Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_controlOnly
    (f := fun v : ℝ ↦ v) (L := fun _ ↦ (0 : ℝ)) (Φ := fun _ ↦ (0 : ℝ))
    (Ω := Icc (-1 : ℝ) 1) (by norm_num) (by norm_num) (z := z) (u := u) rfl
    (fun k _ ↦ by dsimp [u]; split_ifs <;> norm_num) (fun k _ ↦ rfl)).1
  have hmid : Dynamics.piecewiseLinearCurve 0 1 2 z (1 / 2) = 1 / 2 := by
    have ht1 : (1 / 2 : ℝ) = Dynamics.timeGridNode 0 1 2 1 := by
      simp [Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply]
    rw [ht1, Dynamics.piecewiseLinearCurve_node (by norm_num) (by norm_num) (by omega)]
    simp [z, Dynamics.timeGridStep_apply, u]
  have hright : Dynamics.piecewiseLinearCurve 0 1 2 z 1 = 0 := by
    rw [Dynamics.piecewiseLinearCurve_right (by norm_num) (by norm_num)]
    simp [z, Dynamics.timeGridStep_apply, u]
  exact ⟨hroll, hadm, hmid, hright⟩

end Witnesses
