module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tychonoff Well-Posedness and Topological Variational Principles

Tychonoff well-posedness of optimization problems on general topological spaces and the
Kenderov–Revalski topological and strong topological variational principles, together with their
converse characterizations of completely regular ($T_{3\frac{1}{2}}$) and first-countable
$T_{3\frac{1}{2}}$ spaces:

- **Complete regularity and closure separation**: equivalence of $T_{3\frac{1}{2}}$ spaces with
  Hausdorff completely regular spaces (`t35Space_iff_t2Space_and_completelyRegularSpace`) and
  Cullen's closure-separation characterization (`completelyRegularSpace_iff_not_mem_closure_image`,
  `t35Space_iff_t2Space_and_not_mem_closure_image`).
- **Effective domain, properness, and real bounds**: `VariationalAnalysis.finiteDom`,
  `VariationalAnalysis.IsFiniteProper`, `VariationalAnalysis.IsRealBoundedBelow`, and
  `VariationalAnalysis.IsRealBoundedAbove` for extended-real functionals
  $f : X \to [-\infty, +\infty]$, with finiteness of $\inf_X f$ and $\sup_X f$ and negation
  duality.
- **Minimizing/maximizing sequences, strong extrema, and Tychonoff well-posedness**:
  `VariationalAnalysis.IsMinimizingSeq`, `VariationalAnalysis.IsMaximizingSeq`,
  `VariationalAnalysis.IsStrongMinAt`, `VariationalAnalysis.IsStrongMaxAt`,
  `VariationalAnalysis.IsTychonoffWellPosedMin`, and `VariationalAnalysis.IsTychonoffWellPosedMax`,
  including automatic uniqueness of global extrema in $T_1$ spaces
  (`VariationalAnalysis.isStrongMinAt_iff_of_t1Space`) and real benchmark witnesses ($x^2$, $0$,
  $e^x$).
- **Kenderov–Revalski topological variational principles**: exact-norm bounded continuous
  perturbations securing global minima on completely regular spaces
  (`VariationalAnalysis.exists_boundedContinuous_isMinOn_norm_lt_and_eq`,
  `VariationalAnalysis.exists_boundedContinuous_isMinOn_norm_eq`), strict continuous bumps at
  points with countably generated neighborhoods
  (`VariationalAnalysis.exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated`), and
  strong minima on $T_{3\frac{1}{2}}$ spaces
  (`VariationalAnalysis.exists_boundedContinuous_isStrongMinAt`,
  `VariationalAnalysis.exists_boundedContinuous_isStrongMinAt_of_lt_iInf_add`).
- **Converse topological characterizations**: closed-set $\{0, 1\}$-indicators
  (`VariationalAnalysis.closedZeroOneIndicator`) and two-way variational characterizations of
  $T_{3\frac{1}{2}}$ spaces (`VariationalAnalysis.t35Space_iff_variational_principle`) and
  first-countable $T_{3\frac{1}{2}}$ spaces
  (`VariationalAnalysis.t35Space_and_firstCountable_iff_strong_variational`).

## Main declarations

- `t35Space_iff_t2Space_and_completelyRegularSpace`,
  `completelyRegularSpace_iff_not_mem_closure_image`,
  `t35Space_iff_t2Space_and_not_mem_closure_image`.
- `VariationalAnalysis.finiteDom`, `VariationalAnalysis.IsFiniteProper`,
  `VariationalAnalysis.IsRealBoundedBelow`, `VariationalAnalysis.IsRealBoundedAbove`,
  `VariationalAnalysis.coe_toReal_iInf`, `VariationalAnalysis.coe_toReal_iSup`,
  `VariationalAnalysis.isRealBoundedBelow_iff_iInf_ne_bot`,
  `VariationalAnalysis.isRealBoundedAbove_iff_iSup_ne_top`.
- `VariationalAnalysis.IsMinimizingSeq`, `VariationalAnalysis.IsMaximizingSeq`,
  `VariationalAnalysis.IsStrongMinAt`, `VariationalAnalysis.IsStrongMaxAt`,
  `VariationalAnalysis.IsTychonoffWellPosedMin`, `VariationalAnalysis.IsTychonoffWellPosedMax`,
  `VariationalAnalysis.isStrongMinAt_iff_of_t1Space`,
  `VariationalAnalysis.isStrongMaxAt_iff_of_t1Space`.
- `VariationalAnalysis.isStrongMinAt_sq_zero`,
  `VariationalAnalysis.isTychonoffWellPosedMin_sq`,
  `VariationalAnalysis.not_isTychonoffWellPosedMin_const_zero`,
  `VariationalAnalysis.not_isTychonoffWellPosedMin_exp`.
- `VariationalAnalysis.exists_boundedContinuous_isMinOn_norm_lt_and_eq`,
  `VariationalAnalysis.exists_boundedContinuous_isMinOn_norm_eq`,
  `VariationalAnalysis.exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated`,
  `VariationalAnalysis.exists_boundedContinuous_isStrongMinAt`,
  `VariationalAnalysis.exists_boundedContinuous_isStrongMinAt_of_lt_iInf_add`.
- `VariationalAnalysis.closedZeroOneIndicator`,
  `VariationalAnalysis.t35Space_of_closedIndicator_variational`,
  `VariationalAnalysis.t35Space_of_variational_principle`,
  `VariationalAnalysis.t35Space_iff_variational_principle`,
  `VariationalAnalysis.t35Space_and_firstCountable_of_strong_variational`,
  `VariationalAnalysis.t35Space_and_firstCountable_iff_strong_variational`.

## References

* Detelina Kamburova, Rumen Marinov, Nadia Zlateva, *Saddle points in completely regular
  topological spaces*, arXiv:2306.14001 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

/-! ### Complete regularity and closure-separation characterizations -/

section Separation

variable {X : Type*} [TopologicalSpace X]

/-- A topological space is $T_{3\frac{1}{2}}$ (Tychonoff) if and only if it is both Hausdorff
($T_2$) and completely regular. -/
theorem t35Space_iff_t2Space_and_completelyRegularSpace :
    T35Space X ↔ T2Space X ∧ CompletelyRegularSpace X := by
  refine ⟨fun h ↦ ?_, fun ⟨h2, hcr⟩ ↦ ?_⟩
  · have : T35Space X := h
    exact ⟨inferInstance, inferInstance⟩
  · have : T2Space X := h2
    have : CompletelyRegularSpace X := hcr
    exact ⟨⟩

/-- Cullen's closure-separation characterization of complete regularity: `X` is completely regular
if and only if for every subset `A ⊆ X` and every point `x ∉ closure A`, there exists a continuous
function `f : X → ℝ` such that `f x ∉ closure (f '' A)`. -/
theorem completelyRegularSpace_iff_not_mem_closure_image :
    CompletelyRegularSpace X ↔
      ∀ (A : Set X) (x : X), x ∉ closure A →
        ∃ f : X → ℝ, Continuous f ∧ f x ∉ closure (f '' A) := by
  rw [completelyRegularSpace_iff]
  constructor
  · intro hcr A x hx
    obtain ⟨g, hg_cont, hgx, hgA⟩ := hcr x (closure A) isClosed_closure hx
    refine ⟨fun y ↦ (g y : ℝ), continuous_subtypeVal.comp hg_cont, ?_⟩
    have himg : (fun y ↦ (g y : ℝ)) '' A ⊆ {(1 : ℝ)} := by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_singleton_iff.mpr (congrArg Subtype.val (hgA (subset_closure hy)))
    have hcl : closure ((fun y ↦ (g y : ℝ)) '' A) ⊆ {(1 : ℝ)} :=
      closure_minimal himg isClosed_singleton
    intro hmem
    have h01 : (g x : ℝ) = 1 := mem_singleton_iff.mp (hcl hmem)
    simp [hgx] at h01
  · intro h x K hK hx
    have hxcl : x ∉ closure K := by rwa [hK.closure_eq]
    obtain ⟨f, hf_cont, hfx⟩ := h K x hxcl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (f x) hfx
    let φ : X → ℝ := fun y ↦ min (|f y - f x| / r) 1
    have hφ_mem : ∀ y : X, φ y ∈ unitInterval := fun y ↦
      ⟨le_min (div_nonneg (abs_nonneg _) hr.le) zero_le_one, min_le_right _ _⟩
    have hφ_cont : Continuous φ :=
      (((hf_cont.sub continuous_const).abs).div_const r).min continuous_const
    refine ⟨fun y ↦ ⟨φ y, hφ_mem y⟩, hφ_cont.subtype_mk hφ_mem, ?_, fun k hk ↦ ?_⟩
    · exact Subtype.ext (by simp [φ])
    · apply Subtype.ext
      have hfk_not_ball : f k ∉ Metric.ball (f x) r := fun hmem ↦
        hball hmem (subset_closure ⟨k, hk, rfl⟩)
      have hr_le : r ≤ |f k - f x| := by
        rw [Metric.mem_ball, Real.dist_eq, not_lt] at hfk_not_ball
        exact hfk_not_ball
      exact min_eq_right ((one_le_div hr).mpr hr_le)

/-- Characterization of $T_{3\frac{1}{2}}$ spaces via Hausdorff separation and continuous real
closure separation. -/
theorem t35Space_iff_t2Space_and_not_mem_closure_image :
    T35Space X ↔
      T2Space X ∧
        ∀ (A : Set X) (x : X), x ∉ closure A →
          ∃ f : X → ℝ, Continuous f ∧ f x ∉ closure (f '' A) := by
  rw [t35Space_iff_t2Space_and_completelyRegularSpace,
    completelyRegularSpace_iff_not_mem_closure_image]

end Separation

namespace VariationalAnalysis

private lemma ereal_add_coe_add_coe (a : EReal) (b c : ℝ) :
    a + ((b + c : ℝ) : EReal) = a + (b : EReal) + (c : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_iSup_neg {ι : Sort*} (g : ι → EReal) :
    (⨆ i, -g i) = -⨅ i, g i := by
  refine le_antisymm (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le g i)) ?_
  rw [EReal.neg_le]
  exact le_iInf fun i ↦ EReal.neg_le.mp (le_iSup (fun j ↦ -g j) i)

/-! ### Finite effective domain, properness, and real bounds -/

section DomainAndBounds

variable {X : Type*}

/-- The finite effective domain $\mathrm{dom}\,f = \{x \in X \mid f(x) \in \mathbb{R}\}$ of an
extended-real functional $f : X \to [-\infty, +\infty]$. -/
def finiteDom (f : X → EReal) : Set X := {x | f x ≠ ⊥ ∧ f x ≠ ⊤}

theorem finiteDom_def (f : X → EReal) : finiteDom f = {x | f x ≠ ⊥ ∧ f x ≠ ⊤} := rfl

@[simp, grind =] theorem mem_finiteDom {f : X → EReal} {x : X} :
    x ∈ finiteDom f ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem finiteDom_neg (f : X → EReal) : finiteDom (-f) = finiteDom f := by
  ext x
  simp [and_comm]

/-- For `x ∈ finiteDom f`, coercing `(f x).toReal` back to `EReal` recovers `f x`. -/
theorem coe_toReal_of_mem_finiteDom {f : X → EReal} {x : X} (hx : x ∈ finiteDom f) :
    ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal hx.2 hx.1

/-- An extended-real functional $f : X \to [-\infty, +\infty]$ is finitely proper if its finite
effective domain `finiteDom f` is nonempty. -/
def IsFiniteProper (f : X → EReal) : Prop := (finiteDom f).Nonempty

theorem isFiniteProper_def (f : X → EReal) : IsFiniteProper f = (finiteDom f).Nonempty := rfl

@[grind =] theorem isFiniteProper_iff {f : X → EReal} :
    IsFiniteProper f ↔ (finiteDom f).Nonempty := Iff.rfl

theorem IsFiniteProper.nonempty {f : X → EReal} (hf : IsFiniteProper f) :
    (finiteDom f).Nonempty := hf

@[simp, grind =] theorem isFiniteProper_neg {f : X → EReal} :
    IsFiniteProper (-f) ↔ IsFiniteProper f := by
  simp [isFiniteProper_def]

/-- An extended-real functional $f : X \to [-\infty, +\infty]$ is real-bounded below if there
exists $m \in \mathbb{R}$ such that $m \le f(x)$ for all $x \in X$. -/
def IsRealBoundedBelow (f : X → EReal) : Prop := ∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x

theorem isRealBoundedBelow_def (f : X → EReal) :
    IsRealBoundedBelow f = ∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x := rfl

@[grind =] theorem isRealBoundedBelow_iff {f : X → EReal} :
    IsRealBoundedBelow f ↔ ∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x := Iff.rfl

/-- An extended-real functional $f : X \to [-\infty, +\infty]$ is real-bounded above if there
exists $M \in \mathbb{R}$ such that $f(x) \le M$ for all $x \in X$. -/
def IsRealBoundedAbove (f : X → EReal) : Prop := ∃ M : ℝ, ∀ x : X, f x ≤ (M : EReal)

theorem isRealBoundedAbove_def (f : X → EReal) :
    IsRealBoundedAbove f = ∃ M : ℝ, ∀ x : X, f x ≤ (M : EReal) := rfl

@[grind =] theorem isRealBoundedAbove_iff {f : X → EReal} :
    IsRealBoundedAbove f ↔ ∃ M : ℝ, ∀ x : X, f x ≤ (M : EReal) := Iff.rfl

/-- A real-bounded-below functional never takes the value `⊥`. -/
theorem IsRealBoundedBelow.ne_bot {f : X → EReal} (hf : IsRealBoundedBelow f) (x : X) :
    f x ≠ ⊥ := by
  obtain ⟨m, hm⟩ := hf
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm x)

/-- A real-bounded-above functional never takes the value `⊤`. -/
theorem IsRealBoundedAbove.ne_top {f : X → EReal} (hf : IsRealBoundedAbove f) (x : X) :
    f x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hf
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM x)

@[simp, grind =] theorem isRealBoundedBelow_neg_iff {f : X → EReal} :
    IsRealBoundedBelow (-f) ↔ IsRealBoundedAbove f := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m, fun x ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨-M, fun x ↦ ?_⟩⟩
  · rw [EReal.coe_neg, EReal.le_neg]
    exact hm x
  · rw [EReal.coe_neg, Pi.neg_apply, EReal.neg_le_neg_iff]
    exact hM x

@[simp, grind =] theorem isRealBoundedAbove_neg_iff {f : X → EReal} :
    IsRealBoundedAbove (-f) ↔ IsRealBoundedBelow f := by
  rw [← isRealBoundedBelow_neg_iff, neg_neg]

/-- If `f` is real-bounded below, its global infimum is not `⊥`. -/
theorem IsRealBoundedBelow.iInf_ne_bot {f : X → EReal} (hf : IsRealBoundedBelow f) :
    (⨅ x, f x) ≠ ⊥ := by
  obtain ⟨m, hm⟩ := hf
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_iInf hm)

/-- If `f` is finitely proper, its global infimum is not `⊤`. -/
theorem IsFiniteProper.iInf_ne_top {f : X → EReal} (hf : IsFiniteProper f) :
    (⨅ x, f x) ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf
  exact ne_top_of_le_ne_top hx₀.2 (iInf_le f x₀)

/-- If `f` is finitely proper and real-bounded below, `⨅ x, f x` is finite and equals the coercion
of `(⨅ x, f x).toReal`. -/
theorem coe_toReal_iInf {f : X → EReal} (hf_prop : IsFiniteProper f)
    (hf_bdd : IsRealBoundedBelow f) :
    ((⨅ x, f x).toReal : EReal) = ⨅ x, f x :=
  EReal.coe_toReal hf_prop.iInf_ne_top hf_bdd.iInf_ne_bot

/-- If `f` is real-bounded above, its global supremum is not `⊤`. -/
theorem IsRealBoundedAbove.iSup_ne_top {f : X → EReal} (hf : IsRealBoundedAbove f) :
    (⨆ x, f x) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hf
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (iSup_le hM)

/-- If `f` is finitely proper, its global supremum is not `⊥`. -/
theorem IsFiniteProper.iSup_ne_bot {f : X → EReal} (hf : IsFiniteProper f) :
    (⨆ x, f x) ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hf
  exact ne_bot_of_le_ne_bot hx₀.1 (le_iSup f x₀)

/-- If `f` is finitely proper and real-bounded above, `⨆ x, f x` is finite and equals the coercion
of `(⨆ x, f x).toReal`. -/
theorem coe_toReal_iSup {f : X → EReal} (hf_prop : IsFiniteProper f)
    (hf_bdd : IsRealBoundedAbove f) :
    ((⨆ x, f x).toReal : EReal) = ⨆ x, f x :=
  EReal.coe_toReal hf_bdd.iSup_ne_top hf_prop.iSup_ne_bot

/-- A finitely proper functional `f` is real-bounded below if and only if `⨅ x, f x ≠ ⊥`. -/
theorem isRealBoundedBelow_iff_iInf_ne_bot {f : X → EReal} (hf_prop : IsFiniteProper f) :
    IsRealBoundedBelow f ↔ (⨅ x, f x) ≠ ⊥ := by
  refine ⟨fun h ↦ h.iInf_ne_bot, fun hbot ↦ ⟨(⨅ x, f x).toReal, fun x ↦ ?_⟩⟩
  rw [EReal.coe_toReal hf_prop.iInf_ne_top hbot]
  exact iInf_le f x

/-- A finitely proper functional `f` is real-bounded above if and only if `⨆ x, f x ≠ ⊤`. -/
theorem isRealBoundedAbove_iff_iSup_ne_top {f : X → EReal} (hf_prop : IsFiniteProper f) :
    IsRealBoundedAbove f ↔ (⨆ x, f x) ≠ ⊤ := by
  refine ⟨fun h ↦ h.iSup_ne_top, fun htop ↦ ⟨(⨆ x, f x).toReal, fun x ↦ ?_⟩⟩
  rw [EReal.coe_toReal htop hf_prop.iSup_ne_bot]
  exact le_iSup f x

end DomainAndBounds

/-! ### Minimizing/maximizing sequences, strong extrema, and Tychonoff well-posedness -/

section MinimizingSeq

variable {X : Type*}

/-- A sequence `u : ℕ → X` is a minimizing sequence for `f : X → EReal` if `f (u n)` converges to
`⨅ x, f x` as `n → ∞`. -/
def IsMinimizingSeq (f : X → EReal) (u : ℕ → X) : Prop :=
  Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x))

theorem isMinimizingSeq_def (f : X → EReal) (u : ℕ → X) :
    IsMinimizingSeq f u = Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) := rfl

@[grind =] theorem isMinimizingSeq_iff {f : X → EReal} {u : ℕ → X} :
    IsMinimizingSeq f u ↔ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) := Iff.rfl

/-- A sequence `u : ℕ → X` is a maximizing sequence for `f : X → EReal` if `f (u n)` converges to
`⨆ x, f x` as `n → ∞`. -/
def IsMaximizingSeq (f : X → EReal) (u : ℕ → X) : Prop :=
  Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨆ x, f x))

theorem isMaximizingSeq_def (f : X → EReal) (u : ℕ → X) :
    IsMaximizingSeq f u = Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨆ x, f x)) := rfl

@[grind =] theorem isMaximizingSeq_iff {f : X → EReal} {u : ℕ → X} :
    IsMaximizingSeq f u ↔ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨆ x, f x)) := Iff.rfl

@[simp, grind =] theorem isMaximizingSeq_neg_iff {f : X → EReal} {u : ℕ → X} :
    IsMaximizingSeq (-f) u ↔ IsMinimizingSeq f u := by
  rw [isMaximizingSeq_iff, isMinimizingSeq_iff]
  change Tendsto (fun n ↦ -f (u n)) atTop (𝓝 (⨆ x, -f x)) ↔ _
  rw [ereal_iSup_neg]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

@[simp, grind =] theorem isMinimizingSeq_neg_iff {f : X → EReal} {u : ℕ → X} :
    IsMinimizingSeq (-f) u ↔ IsMaximizingSeq f u := by
  rw [← isMaximizingSeq_neg_iff, neg_neg]

/-- The constant sequence at a global minimizer is a minimizing sequence. -/
theorem isMinimizingSeq_const_of_isMinOn {f : X → EReal} {x₀ : X} (hmin : IsMinOn f univ x₀) :
    IsMinimizingSeq f (fun _ ↦ x₀) := by
  have hiInf : (⨅ x, f x) = f x₀ :=
    le_antisymm (iInf_le f x₀) (le_iInf fun x ↦ hmin (mem_univ x))
  rw [isMinimizingSeq_iff, hiInf]
  exact tendsto_const_nhds

/-- The constant sequence at a global maximizer is a maximizing sequence. -/
theorem isMaximizingSeq_const_of_isMaxOn {f : X → EReal} {x₀ : X} (hmax : IsMaxOn f univ x₀) :
    IsMaximizingSeq f (fun _ ↦ x₀) := by
  have hiSup : (⨆ x, f x) = f x₀ :=
    le_antisymm (iSup_le fun x ↦ hmax (mem_univ x)) (le_iSup f x₀)
  rw [isMaximizingSeq_iff, hiSup]
  exact tendsto_const_nhds

end MinimizingSeq

section StrongExtrema

variable {X : Type*} [TopologicalSpace X]

/-- A functional `f : X → EReal` has a strong minimum at `x₀ : X` if `x₀` is the unique global
minimizer of `f` on `X` and every minimizing sequence for `f` converges to `x₀`. -/
def IsStrongMinAt (f : X → EReal) (x₀ : X) : Prop :=
  IsMinOn f univ x₀ ∧ (∀ x : X, IsMinOn f univ x → x = x₀) ∧
    ∀ u : ℕ → X, IsMinimizingSeq f u → Tendsto u atTop (𝓝 x₀)

theorem isStrongMinAt_def (f : X → EReal) (x₀ : X) :
    IsStrongMinAt f x₀ =
      (IsMinOn f univ x₀ ∧ (∀ x : X, IsMinOn f univ x → x = x₀) ∧
        ∀ u : ℕ → X, IsMinimizingSeq f u → Tendsto u atTop (𝓝 x₀)) := rfl

@[grind =] theorem isStrongMinAt_iff {f : X → EReal} {x₀ : X} :
    IsStrongMinAt f x₀ ↔
      IsMinOn f univ x₀ ∧ (∀ x : X, IsMinOn f univ x → x = x₀) ∧
        ∀ u : ℕ → X, IsMinimizingSeq f u → Tendsto u atTop (𝓝 x₀) := Iff.rfl

theorem IsStrongMinAt.isMinOn {f : X → EReal} {x₀ : X} (h : IsStrongMinAt f x₀) :
    IsMinOn f univ x₀ := h.1

theorem IsStrongMinAt.eq_of_isMinOn {f : X → EReal} {x₀ x : X} (h : IsStrongMinAt f x₀)
    (hx : IsMinOn f univ x) : x = x₀ := h.2.1 x hx

theorem IsStrongMinAt.tendsto_of_isMinimizingSeq {f : X → EReal} {x₀ : X}
    (h : IsStrongMinAt f x₀) {u : ℕ → X} (hu : IsMinimizingSeq f u) :
    Tendsto u atTop (𝓝 x₀) := h.2.2 u hu

theorem IsStrongMinAt.iInf_eq {f : X → EReal} {x₀ : X} (h : IsStrongMinAt f x₀) :
    (⨅ x, f x) = f x₀ :=
  le_antisymm (iInf_le f x₀) (le_iInf fun x ↦ h.isMinOn (mem_univ x))

theorem IsStrongMinAt.lt_of_ne {f : X → EReal} {x₀ x : X} (h : IsStrongMinAt f x₀)
    (hx : x ≠ x₀) : f x₀ < f x := by
  refine lt_of_le_of_ne (h.isMinOn (mem_univ x)) fun heq ↦ hx (h.eq_of_isMinOn ?_)
  exact isMinOn_iff.mpr fun y hy ↦ heq.symm.le.trans (h.isMinOn hy)

theorem IsStrongMinAt.unique {f : X → EReal} {x₀ x₁ : X} (h₀ : IsStrongMinAt f x₀)
    (h₁ : IsStrongMinAt f x₁) : x₀ = x₁ :=
  (h₀.eq_of_isMinOn h₁.isMinOn).symm

/-- The minimization problem for `f : X → EReal` is Tychonoff well-posed if `f` admits a strong
minimum on `X`. -/
def IsTychonoffWellPosedMin (f : X → EReal) : Prop := ∃ x₀ : X, IsStrongMinAt f x₀

theorem isTychonoffWellPosedMin_def (f : X → EReal) :
    IsTychonoffWellPosedMin f = ∃ x₀ : X, IsStrongMinAt f x₀ := rfl

@[grind =] theorem isTychonoffWellPosedMin_iff {f : X → EReal} :
    IsTychonoffWellPosedMin f ↔ ∃ x₀ : X, IsStrongMinAt f x₀ := Iff.rfl

/-- A functional `f : X → EReal` has a strong maximum at `x₀ : X` if `x₀` is the unique global
maximizer of `f` on `X` and every maximizing sequence for `f` converges to `x₀`. -/
def IsStrongMaxAt (f : X → EReal) (x₀ : X) : Prop :=
  IsMaxOn f univ x₀ ∧ (∀ x : X, IsMaxOn f univ x → x = x₀) ∧
    ∀ u : ℕ → X, IsMaximizingSeq f u → Tendsto u atTop (𝓝 x₀)

theorem isStrongMaxAt_def (f : X → EReal) (x₀ : X) :
    IsStrongMaxAt f x₀ =
      (IsMaxOn f univ x₀ ∧ (∀ x : X, IsMaxOn f univ x → x = x₀) ∧
        ∀ u : ℕ → X, IsMaximizingSeq f u → Tendsto u atTop (𝓝 x₀)) := rfl

@[grind =] theorem isStrongMaxAt_iff {f : X → EReal} {x₀ : X} :
    IsStrongMaxAt f x₀ ↔
      IsMaxOn f univ x₀ ∧ (∀ x : X, IsMaxOn f univ x → x = x₀) ∧
        ∀ u : ℕ → X, IsMaximizingSeq f u → Tendsto u atTop (𝓝 x₀) := Iff.rfl

theorem IsStrongMaxAt.isMaxOn {f : X → EReal} {x₀ : X} (h : IsStrongMaxAt f x₀) :
    IsMaxOn f univ x₀ := h.1

theorem IsStrongMaxAt.eq_of_isMaxOn {f : X → EReal} {x₀ x : X} (h : IsStrongMaxAt f x₀)
    (hx : IsMaxOn f univ x) : x = x₀ := h.2.1 x hx

theorem IsStrongMaxAt.tendsto_of_isMaximizingSeq {f : X → EReal} {x₀ : X}
    (h : IsStrongMaxAt f x₀) {u : ℕ → X} (hu : IsMaximizingSeq f u) :
    Tendsto u atTop (𝓝 x₀) := h.2.2 u hu

theorem IsStrongMaxAt.iSup_eq {f : X → EReal} {x₀ : X} (h : IsStrongMaxAt f x₀) :
    (⨆ x, f x) = f x₀ :=
  le_antisymm (iSup_le fun x ↦ h.isMaxOn (mem_univ x)) (le_iSup f x₀)

theorem IsStrongMaxAt.lt_of_ne {f : X → EReal} {x₀ x : X} (h : IsStrongMaxAt f x₀)
    (hx : x ≠ x₀) : f x < f x₀ := by
  refine lt_of_le_of_ne (h.isMaxOn (mem_univ x)) fun heq ↦ hx (h.eq_of_isMaxOn ?_)
  exact isMaxOn_iff.mpr fun y hy ↦ (show f y ≤ f x₀ from h.isMaxOn hy).trans heq.symm.le

theorem IsStrongMaxAt.unique {f : X → EReal} {x₀ x₁ : X} (h₀ : IsStrongMaxAt f x₀)
    (h₁ : IsStrongMaxAt f x₁) : x₀ = x₁ :=
  (h₀.eq_of_isMaxOn h₁.isMaxOn).symm

/-- The maximization problem for `f : X → EReal` is Tychonoff well-posed if `f` admits a strong
maximum on `X`. -/
def IsTychonoffWellPosedMax (f : X → EReal) : Prop := ∃ x₀ : X, IsStrongMaxAt f x₀

theorem isTychonoffWellPosedMax_def (f : X → EReal) :
    IsTychonoffWellPosedMax f = ∃ x₀ : X, IsStrongMaxAt f x₀ := rfl

@[grind =] theorem isTychonoffWellPosedMax_iff {f : X → EReal} :
    IsTychonoffWellPosedMax f ↔ ∃ x₀ : X, IsStrongMaxAt f x₀ := Iff.rfl

private lemma isMaxOn_neg_iff {Y : Type*} {f : Y → EReal} {s : Set Y} {x₀ : Y} :
    IsMaxOn (-f) s x₀ ↔ IsMinOn f s x₀ := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, eventually_principal, Pi.neg_apply,
    EReal.neg_le_neg_iff]

@[simp, grind =] theorem isStrongMaxAt_neg_iff {f : X → EReal} {x₀ : X} :
    IsStrongMaxAt (-f) x₀ ↔ IsStrongMinAt f x₀ := by
  simp only [isStrongMaxAt_iff, isStrongMinAt_iff, isMaxOn_neg_iff, isMaximizingSeq_neg_iff]

@[simp, grind =] theorem isStrongMinAt_neg_iff {f : X → EReal} {x₀ : X} :
    IsStrongMinAt (-f) x₀ ↔ IsStrongMaxAt f x₀ := by
  rw [← isStrongMaxAt_neg_iff, neg_neg]

@[simp, grind =] theorem isTychonoffWellPosedMax_neg_iff {f : X → EReal} :
    IsTychonoffWellPosedMax (-f) ↔ IsTychonoffWellPosedMin f := by
  simp [isTychonoffWellPosedMax_iff, isTychonoffWellPosedMin_iff]

@[simp, grind =] theorem isTychonoffWellPosedMin_neg_iff {f : X → EReal} :
    IsTychonoffWellPosedMin (-f) ↔ IsTychonoffWellPosedMax f := by
  rw [← isTychonoffWellPosedMax_neg_iff, neg_neg]

/-- In a $T_1$ space, uniqueness of the global minimizer in `IsStrongMinAt` follows automatically
from convergence of constant minimizing sequences. -/
theorem isStrongMinAt_iff_of_t1Space [T1Space X] {f : X → EReal} {x₀ : X} :
    IsStrongMinAt f x₀ ↔
      IsMinOn f univ x₀ ∧ ∀ u : ℕ → X, IsMinimizingSeq f u → Tendsto u atTop (𝓝 x₀) := by
  refine ⟨fun h ↦ ⟨h.isMinOn, fun _ hu ↦ h.tendsto_of_isMinimizingSeq hu⟩,
    fun ⟨hmin, hseq⟩ ↦ ⟨hmin, ?_, hseq⟩⟩
  intro x hx
  by_contra hne
  have htend : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x₀) :=
    hseq (fun _ ↦ x) (isMinimizingSeq_const_of_isMinOn hx)
  have hev : ∀ᶠ _ : ℕ in atTop, x ∈ ({x}ᶜ : Set X) :=
    htend (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
  obtain ⟨_, hmem⟩ := hev.exists
  exact hmem rfl

/-- In a $T_1$ space, uniqueness of the global maximizer in `IsStrongMaxAt` follows automatically
from convergence of constant maximizing sequences. -/
theorem isStrongMaxAt_iff_of_t1Space [T1Space X] {f : X → EReal} {x₀ : X} :
    IsStrongMaxAt f x₀ ↔
      IsMaxOn f univ x₀ ∧ ∀ u : ℕ → X, IsMaximizingSeq f u → Tendsto u atTop (𝓝 x₀) := by
  rw [← isStrongMinAt_neg_iff, isStrongMinAt_iff_of_t1Space]
  simp only [← isMaxOn_neg_iff, neg_neg, isMinimizingSeq_neg_iff]

end StrongExtrema

/-! ### Concrete Tychonoff well-posedness witnesses on `ℝ` -/

section RealWitnesses

/-- The quadratic functional `x ↦ (x ^ 2 : EReal)` on `ℝ` has a strong minimum at `0`. -/
theorem isStrongMinAt_sq_zero :
    IsStrongMinAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 := by
  rw [isStrongMinAt_iff_of_t1Space]
  have hmin : IsMinOn (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) univ 0 :=
    isMinOn_iff.mpr fun x _ ↦ by
      rw [zero_pow two_ne_zero]
      exact EReal.coe_nonneg.mpr (sq_nonneg x)
  refine ⟨hmin, fun u hu ↦ ?_⟩
  have hiInf : (⨅ x : ℝ, ((x ^ 2 : ℝ) : EReal)) = ((0 : ℝ) : EReal) :=
    le_antisymm ((iInf_le _ (0 : ℝ)).trans_eq (by simp))
      (le_iInf fun x ↦ EReal.coe_nonneg.mpr (sq_nonneg x))
  rw [isMinimizingSeq_iff, hiInf, EReal.tendsto_coe] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev : ∀ᶠ n : ℕ in atTop, u n ^ 2 < ε ^ 2 :=
    hu (Iio_mem_nhds (sq_pos_of_pos hε))
  refine hev.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hn hε.le)

/-- Minimization of `x ↦ (x ^ 2 : EReal)` on `ℝ` is Tychonoff well-posed. -/
theorem isTychonoffWellPosedMin_sq :
    IsTychonoffWellPosedMin (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
  ⟨0, isStrongMinAt_sq_zero⟩

/-- Constant zero on `ℝ` fails Tychonoff well-posedness due to non-uniqueness of minimizers. -/
theorem not_isTychonoffWellPosedMin_const_zero :
    ¬ IsTychonoffWellPosedMin (fun _ : ℝ ↦ (0 : EReal)) := by
  rintro ⟨x₀, h⟩
  have hmin1 : IsMinOn (fun _ : ℝ ↦ (0 : EReal)) univ (x₀ + 1) :=
    isMinOn_iff.mpr fun _ _ ↦ le_rfl
  have heq : x₀ + 1 = x₀ := h.eq_of_isMinOn hmin1
  linarith

/-- The extended-real infimum of `x ↦ (Real.exp x : EReal)` over `ℝ` equals `0`. -/
theorem iInf_coe_exp_eq_zero :
    (⨅ x : ℝ, (Real.exp x : EReal)) = 0 := by
  have htend : Tendsto (fun n : ℕ ↦ (Real.exp (-(n : ℝ)) : EReal)) atTop (𝓝 0) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)
  exact le_antisymm
    (ge_of_tendsto' htend fun n ↦ iInf_le (fun x : ℝ ↦ (Real.exp x : EReal)) (-(n : ℝ)))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (Real.exp_pos x).le)

/-- The sequence `n ↦ -(n : ℝ)` is a minimizing sequence for `x ↦ (Real.exp x : EReal)`. -/
theorem isMinimizingSeq_exp_neg_nat :
    IsMinimizingSeq (fun x : ℝ ↦ (Real.exp x : EReal)) (fun n : ℕ ↦ -(n : ℝ)) := by
  rw [isMinimizingSeq_iff, iInf_coe_exp_eq_zero, ← EReal.coe_zero, EReal.tendsto_coe]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)

/-- Minimization of `x ↦ (Real.exp x : EReal)` on `ℝ` fails to be Tychonoff well-posed. -/
theorem not_isTychonoffWellPosedMin_exp :
    ¬ IsTychonoffWellPosedMin (fun x : ℝ ↦ (Real.exp x : EReal)) := by
  rintro ⟨x₀, h⟩
  have hle : (Real.exp x₀ : EReal) ≤ (Real.exp (x₀ - 1) : EReal) :=
    h.isMinOn (mem_univ (x₀ - 1))
  rw [EReal.coe_le_coe_iff] at hle
  exact not_lt_of_ge hle (Real.exp_lt_exp.mpr (sub_one_lt x₀))

end RealWitnesses

/-! ### Kenderov–Revalski topological variational principles -/

section VariationalPrinciples

private lemma toReal_sub_iInf_eq {X : Type*} {f : X → EReal} (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) :
    (f x₀ - ⨅ x, f x).toReal = (f x₀).toReal - (⨅ x, f x).toReal := by
  let v₀ : ℝ := (f x₀).toReal
  let m : ℝ := (⨅ x, f x).toReal
  have hv₀ : (v₀ : EReal) = f x₀ := coe_toReal_of_mem_finiteDom hx₀
  have hm : (m : EReal) = ⨅ x, f x := coe_toReal_iInf ⟨x₀, hx₀⟩ hf_bdd
  change (f x₀ - ⨅ x, f x).toReal = v₀ - m
  rw [← hv₀, ← hm, ← EReal.coe_sub, EReal.toReal_coe]

private lemma toReal_sub_iInf_nonneg {X : Type*} {f : X → EReal} (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) :
    0 ≤ (f x₀ - ⨅ x, f x).toReal := by
  rw [toReal_sub_iInf_eq hf_bdd hx₀, sub_nonneg, ← EReal.coe_le_coe_iff,
    coe_toReal_iInf ⟨x₀, hx₀⟩ hf_bdd, coe_toReal_of_mem_finiteDom hx₀]
  exact iInf_le f x₀

private lemma toReal_sub_iInf_lt_iff {X : Type*} {f : X → EReal} (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) {ε : ℝ} :
    (f x₀ - ⨅ x, f x).toReal < ε ↔ f x₀ < (⨅ x, f x) + (ε : EReal) := by
  rw [toReal_sub_iInf_eq hf_bdd hx₀, sub_lt_iff_lt_add', ← EReal.coe_lt_coe_iff, EReal.coe_add,
    coe_toReal_of_mem_finiteDom hx₀, coe_toReal_iInf ⟨x₀, hx₀⟩ hf_bdd]

private lemma exists_dyadicBoundedSeries {X : Type*} [TopologicalSpace X] {a : ℝ} (ha : 0 ≤ a)
    (g : ℕ → X → unitInterval) (hg_cont : ∀ n : ℕ, Continuous (g n)) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ ‖h‖ ≤ a ∧
      (∀ x : X, (∀ n : ℕ, g n x = 0) → h x = 0) ∧
      (∀ (n : ℕ) (x : X), g n x = 1 → a / 2 ^ (n + 1) ≤ h x) ∧
      (∀ (k : ℕ) (x : X), (∀ j : ℕ, g (j + k) x = 1) → a / 2 ^ k ≤ h x) := by
  let w : ℕ → ℝ := fun n ↦ a / 2 ^ (n + 1)
  have hw_eq : w = fun n : ℕ ↦ (a / 2) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by
    dsimp [w]; rw [one_div_pow]; ring
  have hw_hasSum : HasSum w a := by
    rw [hw_eq]
    have hsum := hasSum_geometric_two.mul_left (a / 2)
    rwa [show a / 2 * 2 = a by ring] at hsum
  have hw_summable : Summable w := hw_hasSum.summable
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ div_nonneg ha (by positivity)
  let φ : X → ℝ := fun x ↦ ∑' n : ℕ, w n * (g n x : ℝ)
  have hterm_nonneg : ∀ (n : ℕ) (x : X), 0 ≤ w n * (g n x : ℝ) := fun n x ↦
    mul_nonneg (hw_nonneg n) (unitInterval.nonneg (g n x))
  have hterm_le : ∀ (n : ℕ) (x : X), w n * (g n x : ℝ) ≤ w n := fun n x ↦
    mul_le_of_le_one_right (hw_nonneg n) (unitInterval.le_one (g n x))
  have hterm_summable : ∀ x : X, Summable (fun n ↦ w n * (g n x : ℝ)) := fun x ↦
    Summable.of_nonneg_of_le (fun n ↦ hterm_nonneg n x) (fun n ↦ hterm_le n x) hw_summable
  have hφ_cont : Continuous φ :=
    continuous_tsum (fun n ↦ continuous_const.mul (continuous_subtypeVal.comp (hg_cont n)))
      hw_summable fun n x ↦ by
        rw [Real.norm_of_nonneg (hterm_nonneg n x)]
        exact hterm_le n x
  have hφ_nonneg : ∀ x : X, 0 ≤ φ x := fun x ↦ tsum_nonneg fun n ↦ hterm_nonneg n x
  have hφ_norm : ∀ x : X, ‖φ x‖ ≤ a := fun x ↦ by
    rw [Real.norm_of_nonneg (hφ_nonneg x)]
    exact ((hterm_summable x).tsum_le_tsum (fun n ↦ hterm_le n x) hw_summable).trans_eq
      hw_hasSum.tsum_eq
  let h : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont a hφ_norm
  have hh_apply : ∀ x : X, h x = φ x := fun _ ↦ rfl
  refine ⟨h, hφ_nonneg,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hφ_cont ha hφ_norm,
    fun x hx0 ↦ by simp [hh_apply, φ, hx0],
    fun n x hx1 ↦ ?_, fun k x hxk ↦ ?_⟩
  · have hg1 : (g n x : ℝ) = 1 := congrArg Subtype.val hx1
    calc
      a / 2 ^ (n + 1) = w n * (g n x : ℝ) := by dsimp [w]; rw [hg1, mul_one]
      _ ≤ ∑' i : ℕ, w i * (g i x : ℝ) :=
        (hterm_summable x).le_tsum n fun i _ ↦ hterm_nonneg i x
      _ = h x := rfl
  · have htail_eq : (fun j : ℕ ↦ w (j + k)) =
        fun j : ℕ ↦ (a / 2 ^ (k + 1)) * (1 / 2 : ℝ) ^ j := funext fun j ↦ by
      dsimp [w]; rw [one_div_pow, show j + k + 1 = (k + 1) + j by omega, pow_add]; ring
    have htail_hasSum : HasSum (fun j : ℕ ↦ w (j + k)) (a / 2 ^ k) := by
      rw [htail_eq]
      have hsum := hasSum_geometric_two.mul_left (a / 2 ^ (k + 1))
      rwa [show a / 2 ^ (k + 1) * 2 = a / 2 ^ k by ring] at hsum
    have hsplit := (hterm_summable x).sum_add_tsum_nat_add k
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, w i * (g i x : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i x
    have hg1 : ∀ j : ℕ, (g (j + k) x : ℝ) = 1 := fun j ↦ congrArg Subtype.val (hxk j)
    have htsum_eq : (∑' j : ℕ, w (j + k) * (g (j + k) x : ℝ)) = a / 2 ^ k := by
      simp_rw [hg1, mul_one]
      exact htail_hasSum.tsum_eq
    rw [hh_apply]
    dsimp [φ]
    linarith

/-- Any bounded continuous perturbation `h : X →ᵇ ℝ` making `x₀ ∈ finiteDom f` a global minimizer
of `f + h` up to `h x₀ = 0` must have supremum norm at least `(f x₀ - ⨅ x, f x).toReal`. -/
theorem toReal_sub_iInf_le_norm_of_forall_le_add {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf_bdd : IsRealBoundedBelow f) {x₀ : X} (hx₀ : x₀ ∈ finiteDom f)
    {h : X →ᵇ ℝ} (hmin : ∀ x : X, f x₀ ≤ f x + (h x : EReal)) :
    (f x₀ - ⨅ x, f x).toReal ≤ ‖h‖ := by
  rw [toReal_sub_iInf_eq hf_bdd hx₀]
  have hv₀ : ((f x₀).toReal : EReal) = f x₀ := coe_toReal_of_mem_finiteDom hx₀
  have hle_iInf : (((f x₀).toReal - ‖h‖ : ℝ) : EReal) ≤ ⨅ x, f x := by
    refine le_iInf fun x ↦ ?_
    rw [EReal.coe_sub]
    refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).mpr ?_
    calc
      ((f x₀).toReal : EReal) = f x₀ := hv₀
      _ ≤ f x + (h x : EReal) := hmin x
      _ ≤ f x + (‖h‖ : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (BoundedContinuousFunction.apply_le_norm h x))
  rw [← coe_toReal_iInf ⟨x₀, hx₀⟩ hf_bdd, EReal.coe_le_coe_iff] at hle_iInf
  linarith

/-- Kenderov–Revalski topological variational principle with suboptimality tolerance: on a
completely regular space `X`, if `f : X → EReal` is lower semicontinuous and real-bounded below,
`x₀ ∈ finiteDom f`, `0 < ε`, and `f x₀ < (⨅ x, f x) + ε`, there exists a nonnegative `h : X →ᵇ ℝ`
with `h x₀ = 0`, `‖h‖ < ε`, `‖h‖ = (f x₀ - ⨅ x, f x).toReal`, and a global minimum of `f + h` on
`X` at `x₀`. -/
theorem exists_boundedContinuous_isMinOn_norm_lt_and_eq
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) {ε : ℝ} (hε : 0 < ε)
    (hfε : f x₀ < (⨅ x, f x) + (ε : EReal)) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
      ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
      IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ := by
  let v₀ : ℝ := (f x₀).toReal
  let m : ℝ := (⨅ x, f x).toReal
  have hv₀ : (v₀ : EReal) = f x₀ := coe_toReal_of_mem_finiteDom hx₀
  have hm : (m : EReal) = ⨅ x, f x := coe_toReal_iInf ⟨x₀, hx₀⟩ hf_bdd
  let c : ℝ := (f x₀ - ⨅ x, f x).toReal
  have hc_eq : c = v₀ - m := toReal_sub_iInf_eq hf_bdd hx₀
  rcases eq_or_lt_of_le (toReal_sub_iInf_nonneg hf_bdd hx₀ : 0 ≤ c) with hc_zero | hc_pos
  · refine ⟨0, fun _ ↦ le_rfl, rfl, by simpa using hε, by simpa [c] using hc_zero,
      isMinOn_iff.mpr fun x _ ↦ ?_⟩
    have hfx₀ : f x₀ = ⨅ z, f z := by
      rw [← hv₀, ← hm]; congr 1; linarith
    simp only [FunLike.coe_zero, Pi.zero_apply, EReal.coe_zero, add_zero]
    rw [hfx₀]
    exact iInf_le f x
  · have hc_lt_ε : c < ε := (toReal_sub_iInf_lt_iff hf_bdd hx₀).mpr hfε
    let t : ℕ → ℝ := fun n ↦ v₀ - c / 2 ^ (n + 2)
    let K : ℕ → Set X := fun n ↦ {x : X | f x ≤ (t n : EReal)}
    have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦ hf_lsc.isClosed_preimage (t n : EReal)
    have hx₀_notMem : ∀ n : ℕ, x₀ ∉ K n := by
      intro n hmem
      have hpos : 0 < c / 2 ^ (n + 2) := div_pos hc_pos (by positivity)
      have hle : v₀ ≤ t n := by rw [← EReal.coe_le_coe_iff, hv₀]; exact hmem
      dsimp [t] at hle
      linarith
    choose g hg_cont hg_x₀ hg_K using fun n : ℕ ↦
      CompletelyRegularSpace.completely_regular x₀ (K n) (hK_closed n) (hx₀_notMem n)
    obtain ⟨h, hh_nonneg, hh_norm_le, hh_zero, _, hh_tail⟩ :=
      exists_dyadicBoundedSeries hc_pos.le g hg_cont
    have hh_x₀ : h x₀ = 0 := hh_zero x₀ hg_x₀
    have hh_min_forall : ∀ x : X, f x₀ ≤ f x + (h x : EReal) := by
      intro x
      by_cases htop : f x = ⊤
      · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · have hx_dom : x ∈ finiteDom f := ⟨hf_bdd.ne_bot x, htop⟩
        let vx : ℝ := (f x).toReal
        have hvx : (vx : EReal) = f x := coe_toReal_of_mem_finiteDom hx_dom
        rw [← hv₀, ← hvx, ← EReal.coe_add, EReal.coe_le_coe_iff]
        by_cases hv : v₀ ≤ vx
        · linarith [hh_nonneg x]
        · push Not at hv
          let u : ℝ := v₀ - vx
          have hu_pos : 0 < u := sub_pos.mpr hv
          have hm_le_vx : m ≤ vx := by rw [← EReal.coe_le_coe_iff, hm, hvx]; exact iInf_le f x
          have hu_le_c : u ≤ c := by linarith
          have hex : ∃ k : ℕ, c / 2 ^ (k + 1) < u := by
            obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hu_pos hc_pos)
              (by norm_num : (1 / 2 : ℝ) < 1)
            refine ⟨k, ?_⟩
            have hlt : c * (1 / 2 : ℝ) ^ k < u := (lt_div_iff₀' hc_pos).mp hk
            have hpos_pow : 0 < c / 2 ^ (k + 1) := div_pos hc_pos (by positivity)
            have heq_pow : c * (1 / 2 : ℝ) ^ k = 2 * (c / 2 ^ (k + 1)) := by
              rw [one_div_pow]; ring
            linarith
          classical
          let k : ℕ := Nat.find hex
          have hk_lt : c / 2 ^ (k + 1) < u := Nat.find_spec hex
          have hu_le_ck : u ≤ c / 2 ^ k := by
            rcases eq_zero_or_pos k with hk0 | hk_pos
            · rw [hk0]; simpa using hu_le_c
            · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
              have hjk : j < k := by omega
              rw [hj]
              exact not_lt.mp (Nat.find_min hex hjk)
          have hx_mem_K : ∀ j : ℕ, x ∈ K (j + k) := by
            intro j
            change f x ≤ (t (j + k) : EReal)
            rw [← hvx, EReal.coe_le_coe_iff]
            have hpow_le : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (j + k + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv_le : c / 2 ^ (j + k + 2) ≤ c / 2 ^ (k + 1) :=
              div_le_div_of_nonneg_left hc_pos.le (by positivity) hpow_le
            dsimp [t]
            linarith
          have htail_le : c / 2 ^ k ≤ h x := hh_tail k x fun j ↦ hg_K (j + k) (hx_mem_K j)
          linarith
    have hc_le_norm : c ≤ ‖h‖ := toReal_sub_iInf_le_norm_of_forall_le_add hf_bdd hx₀ hh_min_forall
    have hh_norm_eq : ‖h‖ = c := le_antisymm hh_norm_le hc_le_norm
    refine ⟨h, hh_nonneg, hh_x₀, hh_norm_eq.trans_lt hc_lt_ε, hh_norm_eq,
      isMinOn_iff.mpr fun x _ ↦ ?_⟩
    simpa [hh_x₀] using hh_min_forall x

/-- Kenderov–Revalski topological variational principle (exact-norm form): on a completely regular
space `X`, for any lower semicontinuous real-bounded-below functional `f : X → EReal` and any
`x₀ ∈ finiteDom f`, there exists a nonnegative bounded continuous function `h : X →ᵇ ℝ` with
`h x₀ = 0`, `‖h‖ = (f x₀ - ⨅ x, f x).toReal`, and a global minimum of `f + h` on `X` at `x₀`. -/
theorem exists_boundedContinuous_isMinOn_norm_eq
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
      ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
      IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ := by
  have hnonneg : 0 ≤ (f x₀ - ⨅ x, f x).toReal := toReal_sub_iInf_nonneg hf_bdd hx₀
  have hfε : f x₀ < (⨅ x, f x) + (((f x₀ - ⨅ x, f x).toReal + 1 : ℝ) : EReal) :=
    (toReal_sub_iInf_lt_iff hf_bdd hx₀).mp (lt_add_one _)
  obtain ⟨h, hh_nonneg, hh_x₀, _, hh_norm, hh_min⟩ :=
    exists_boundedContinuous_isMinOn_norm_lt_and_eq hf_lsc hf_bdd hx₀ (by linarith) hfε
  exact ⟨h, hh_nonneg, hh_x₀, hh_norm, hh_min⟩

/-- Strict continuous bump construction on a $T_{3\frac{1}{2}}$ space at a point `x₀` whose
neighborhood filter is countably generated: for every `δ > 0`, there exists `h : X →ᵇ ℝ` such that
`h ≥ 0`, `h x₀ = 0`, `‖h‖ < δ`, `h x > 0` for all `x ≠ x₀`, and `h (u n) → 0` implies `u n → x₀`. -/
theorem exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated
    {X : Type*} [TopologicalSpace X] [T35Space X]
    (x₀ : X) [(𝓝 x₀).IsCountablyGenerated] {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < δ ∧
      (∀ x : X, x ≠ x₀ → 0 < h x) ∧
      (∀ u : ℕ → X, Tendsto (fun n ↦ h (u n)) atTop (𝓝 0) → Tendsto u atTop (𝓝 x₀)) := by
  obtain ⟨B, hB⟩ := (𝓝 x₀).exists_antitone_basis
  let U : ℕ → Set X := fun n ↦ interior (B n)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun _ ↦ isOpen_interior
  have hx₀_U : ∀ n : ℕ, x₀ ∈ U n := fun n ↦ mem_interior_iff_mem_nhds.mpr (hB.mem n)
  choose φ hφ_cont hφ_x₀ hφ_compl using fun n : ℕ ↦
    CompletelyRegularSpace.completely_regular_isOpen x₀ (U n) (hU_open n) (hx₀_U n)
  obtain ⟨h, hh_nonneg, hh_norm_le, hh_zero, hh_single, _⟩ :=
    exists_dyadicBoundedSeries (half_pos hδ).le φ hφ_cont
  have hw_pos : ∀ n : ℕ, 0 < (δ / 2) / 2 ^ (n + 1) := fun n ↦ div_pos (half_pos hδ) (by positivity)
  refine ⟨h, hh_nonneg, hh_zero x₀ hφ_x₀, hh_norm_le.trans_lt (half_lt_self hδ),
    fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have hnhds : ({x}ᶜ : Set X) ∈ 𝓝 x₀ :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hx)
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hnhds
    have hxU : x ∉ U n := fun hxU ↦ hn (interior_subset hxU) rfl
    exact (hw_pos n).trans_le (hh_single n x (hφ_compl n hxU))
  · refine tendsto_nhds.mpr fun V hV hx₀V ↦ ?_
    obtain ⟨n, hn⟩ := hB.mem_iff.mp (hV.mem_nhds hx₀V)
    have hev : ∀ᶠ k : ℕ in atTop, h (u k) < (δ / 2) / 2 ^ (n + 1) := hu (Iio_mem_nhds (hw_pos n))
    refine hev.mono fun k hk ↦ ?_
    have huk_U : u k ∈ U n := by
      by_contra hnotU
      exact not_lt_of_ge (hh_single n (u k) (hφ_compl n hnotU)) hk
    exact hn (interior_subset huk_U)

/-- Consequence of the strict continuous bump construction: on a $T_{3\frac{1}{2}}$ space, every
point `x₀` with countably generated `𝓝 x₀` admits a nonnegative `h : X →ᵇ ℝ` with `h x₀ = 0`,
`‖h‖ < δ`, and `IsStrongMinAt (fun x ↦ (h x : EReal)) x₀`. -/
theorem exists_boundedContinuous_isStrongMinAt_zero_of_nhds_countablyGenerated
    {X : Type*} [TopologicalSpace X] [T35Space X]
    (x₀ : X) [(𝓝 x₀).IsCountablyGenerated] {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < δ ∧
      IsStrongMinAt (fun x ↦ (h x : EReal)) x₀ := by
  obtain ⟨h, hh_nonneg, hh_x₀, hh_norm, _, hh_tendsto⟩ :=
    exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated x₀ hδ
  refine ⟨h, hh_nonneg, hh_x₀, hh_norm, ?_⟩
  rw [isStrongMinAt_iff_of_t1Space]
  have hmin : IsMinOn (fun x ↦ (h x : EReal)) univ x₀ := isMinOn_iff.mpr fun x _ ↦ by
    rw [hh_x₀, EReal.coe_zero, EReal.coe_nonneg]
    exact hh_nonneg x
  refine ⟨hmin, fun u hu ↦ hh_tendsto u ?_⟩
  have hiInf : (⨅ x : X, (h x : EReal)) = ((0 : ℝ) : EReal) :=
    le_antisymm ((iInf_le _ x₀).trans_eq (by simp [hh_x₀]))
      (le_iInf fun x ↦ EReal.coe_nonneg.mpr (hh_nonneg x))
  rw [isMinimizingSeq_iff, hiInf, EReal.tendsto_coe] at hu
  exact hu

/-- Kenderov–Revalski strong topological variational principle: on a $T_{3\frac{1}{2}}$ space `X`,
if `f : X → EReal` is lower semicontinuous and real-bounded below, `x₀ ∈ finiteDom f` has a
countably generated neighborhood filter, and `0 < ε`, there exists a nonnegative bounded continuous
function `h : X →ᵇ ℝ` with `h x₀ = 0`, `‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε`, and a strong minimum
of `f + h` on `X` at `x₀`. -/
theorem exists_boundedContinuous_isStrongMinAt
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) [(𝓝 x₀).IsCountablyGenerated]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
      ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε ∧
      IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ := by
  obtain ⟨h₀, hh₀_nonneg, hh₀_x₀, hh₀_norm, hh₀_min⟩ :=
    exists_boundedContinuous_isMinOn_norm_eq hf_lsc hf_bdd hx₀
  obtain ⟨b, hb_nonneg, hb_x₀, hb_norm, _, hb_tendsto⟩ :=
    exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated x₀ hε
  let h : X →ᵇ ℝ := h₀ + b
  have hh_nonneg : ∀ x : X, 0 ≤ h x := fun x ↦ add_nonneg (hh₀_nonneg x) (hb_nonneg x)
  have hh_x₀ : h x₀ = 0 := by simp [h, hh₀_x₀, hb_x₀]
  have hh_norm : ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε :=
    (norm_add_le h₀ b).trans_lt (by linarith)
  refine ⟨h, hh_nonneg, hh_x₀, hh_norm, ?_⟩
  rw [isStrongMinAt_iff_of_t1Space]
  let v₀ : ℝ := (f x₀).toReal
  have hv₀ : (v₀ : EReal) = f x₀ := coe_toReal_of_mem_finiteDom hx₀
  have hle_add_b : ∀ x : X, ((v₀ + b x : ℝ) : EReal) ≤ f x + (h x : EReal) := by
    intro x
    have h0x : f x₀ ≤ f x + (h₀ x : EReal) := by
      simpa [hh₀_x₀] using hh₀_min (mem_univ x)
    calc
      ((v₀ + b x : ℝ) : EReal) = (v₀ : EReal) + (b x : EReal) := EReal.coe_add v₀ (b x)
      _ = f x₀ + (b x : EReal) := by rw [hv₀]
      _ ≤ (f x + (h₀ x : EReal)) + (b x : EReal) := add_le_add h0x le_rfl
      _ = f x + (h x : EReal) := (ereal_add_coe_add_coe (f x) (h₀ x) (b x)).symm
  have hmin : IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ := isMinOn_iff.mpr fun x _ ↦ by
    calc
      f x₀ + (h x₀ : EReal) = (v₀ : EReal) := by simp [hh_x₀, hv₀]
      _ ≤ ((v₀ + b x : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [hb_nonneg x])
      _ ≤ f x + (h x : EReal) := hle_add_b x
  refine ⟨hmin, fun u hu ↦ hb_tendsto u ?_⟩
  have hiInf : (⨅ x : X, (f x + (h x : EReal))) = (v₀ : EReal) :=
    le_antisymm ((iInf_le (fun x ↦ f x + (h x : EReal)) x₀).trans_eq (by simp [hh_x₀, hv₀]))
      (le_iInf fun x ↦ by simpa [hh_x₀, hv₀] using hmin (mem_univ x))
  rw [isMinimizingSeq_iff, hiInf] at hu
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  have hev : ∀ᶠ n : ℕ in atTop, f (u n) + (h (u n) : EReal) < ((v₀ + η : ℝ) : EReal) :=
    hu (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
  refine hev.mono fun n hn ↦ ?_
  have hlt_coe : ((v₀ + b (u n) : ℝ) : EReal) < ((v₀ + η : ℝ) : EReal) :=
    (hle_add_b (u n)).trans_lt hn
  rw [EReal.coe_lt_coe_iff] at hlt_coe
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nonneg (u n))]
  linarith

/-- Suboptimality-tolerance form of the Kenderov–Revalski strong topological variational principle:
if `f x₀ < (⨅ x, f x) + ε` at `x₀ ∈ finiteDom f` with countably generated `𝓝 x₀`, there exists a
nonnegative `h : X →ᵇ ℝ` with `h x₀ = 0`, `‖h‖ < ε`, and a strong minimum of `f + h` at `x₀`. -/
theorem exists_boundedContinuous_isStrongMinAt_of_lt_iInf_add
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) [(𝓝 x₀).IsCountablyGenerated]
    {ε : ℝ} (hfε : f x₀ < (⨅ x, f x) + (ε : EReal)) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
      IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ := by
  have hlt : (f x₀ - ⨅ x, f x).toReal < ε := (toReal_sub_iInf_lt_iff hf_bdd hx₀).mpr hfε
  obtain ⟨h, hh_nonneg, hh_x₀, hh_norm, hh_strong⟩ :=
    exists_boundedContinuous_isStrongMinAt hf_lsc hf_bdd hx₀ (sub_pos.mpr hlt)
  exact ⟨h, hh_nonneg, hh_x₀, by linarith, hh_strong⟩

end VariationalPrinciples

/-! ### Closed-set `{0, 1}`-indicators and converse topological characterizations -/

section ConverseCharacterizations

/-- The `{0, 1}`-valued extended-real indicator $\chi_A : X \to [-\infty, +\infty]$ of a subset
`A ⊆ X`, equal to `0` on `A` and `1` on `Aᶜ`. -/
noncomputable def closedZeroOneIndicator {X : Type*} (A : Set X) (x : X) : EReal :=
  Aᶜ.indicator (fun _ ↦ 1) x

theorem closedZeroOneIndicator_def {X : Type*} (A : Set X) (x : X) :
    closedZeroOneIndicator A x = Aᶜ.indicator (fun _ ↦ 1) x := rfl

@[simp, grind =] theorem closedZeroOneIndicator_of_mem {X : Type*} {A : Set X} {x : X}
    (hx : x ∈ A) : closedZeroOneIndicator A x = 0 :=
  indicator_of_notMem (notMem_compl_iff.mpr hx) _

@[simp, grind =] theorem closedZeroOneIndicator_of_notMem {X : Type*} {A : Set X} {x : X}
    (hx : x ∉ A) : closedZeroOneIndicator A x = 1 :=
  indicator_of_mem hx _

@[grind =] theorem closedZeroOneIndicator_empty {X : Type*} (x : X) :
    closedZeroOneIndicator (∅ : Set X) x = 1 :=
  closedZeroOneIndicator_of_notMem (notMem_empty x)

theorem closedZeroOneIndicator_eq_ite {X : Type*} (A : Set X) [DecidablePred (· ∈ A)] (x : X) :
    closedZeroOneIndicator A x = if x ∈ A then 0 else 1 := by
  split_ifs with hx
  · exact closedZeroOneIndicator_of_mem hx
  · exact closedZeroOneIndicator_of_notMem hx

theorem closedZeroOneIndicator_nonneg {X : Type*} (A : Set X) (x : X) :
    0 ≤ closedZeroOneIndicator A x := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem closedZeroOneIndicator_le_one {X : Type*} (A : Set X) (x : X) :
    closedZeroOneIndicator A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem mem_finiteDom_closedZeroOneIndicator {X : Type*} (A : Set X) (x : X) :
    x ∈ finiteDom (closedZeroOneIndicator A) := by
  by_cases hx : x ∈ A <;> simp [hx, ← EReal.coe_one]

theorem isFiniteProper_closedZeroOneIndicator {X : Type*} [Nonempty X] (A : Set X) :
    IsFiniteProper (closedZeroOneIndicator A) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨x, mem_finiteDom_closedZeroOneIndicator A x⟩

theorem isRealBoundedBelow_closedZeroOneIndicator {X : Type*} (A : Set X) :
    IsRealBoundedBelow (closedZeroOneIndicator A) :=
  ⟨0, fun x ↦ by simpa using closedZeroOneIndicator_nonneg A x⟩

theorem iInf_closedZeroOneIndicator_of_nonempty {X : Type*} {A : Set X} (hA : A.Nonempty) :
    (⨅ x, closedZeroOneIndicator A x) = 0 := by
  obtain ⟨a, ha⟩ := hA
  exact le_antisymm ((iInf_le _ a).trans_eq (closedZeroOneIndicator_of_mem ha))
    (le_iInf (closedZeroOneIndicator_nonneg A))

/-- For any closed subset `A ⊆ X`, `closedZeroOneIndicator A` is lower semicontinuous. -/
theorem lowerSemicontinuous_closedZeroOneIndicator {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) :
    LowerSemicontinuous (closedZeroOneIndicator A) :=
  hA.isOpen_compl.lowerSemicontinuous_indicator zero_le_one

/-- If every nonempty closed subset `A ⊆ X` and `x₀ ∉ A` admit a nonnegative bounded continuous
perturbation `h` vanishing at `x₀` such that `closedZeroOneIndicator A + h` is minimized at `x₀`,
then `X` is completely regular. -/
theorem completelyRegularSpace_of_closedIndicator_variational {X : Type*} [TopologicalSpace X]
    (hvp : ∀ (A : Set X) (x₀ : X), IsClosed A → A.Nonempty → x₀ ∉ A →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        IsMinOn (fun x ↦ closedZeroOneIndicator A x + (h x : EReal)) univ x₀) :
    CompletelyRegularSpace X := by
  rw [completelyRegularSpace_iff]
  intro x₀ A hA hx₀
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ ↦ 0, continuous_const, rfl, eqOn_empty _ _⟩
  · obtain ⟨h, hh_nonneg, hh_x₀, hh_min⟩ := hvp A x₀ hA hAne hx₀
    let g_real : X → ℝ := fun x ↦ min (h x) 1
    have hg_mem : ∀ x : X, g_real x ∈ unitInterval := fun x ↦
      ⟨le_min (hh_nonneg x) zero_le_one, min_le_right _ _⟩
    refine ⟨fun x ↦ ⟨g_real x, hg_mem x⟩, (h.continuous.min continuous_const).subtype_mk hg_mem,
      Subtype.ext (by simp [g_real, hh_x₀]), fun a ha ↦ Subtype.ext ?_⟩
    have hmin_a : closedZeroOneIndicator A x₀ + (h x₀ : EReal) ≤
        closedZeroOneIndicator A a + (h a : EReal) := hh_min (mem_univ a)
    rw [closedZeroOneIndicator_of_notMem hx₀, closedZeroOneIndicator_of_mem ha, hh_x₀,
      EReal.coe_zero, add_zero, zero_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at hmin_a
    exact min_eq_right hmin_a

/-- On a Hausdorff space `X`, the variational principle restricted to `{0, 1}`-indicators of
nonempty closed sets already implies `T35Space X`. -/
theorem t35Space_of_closedIndicator_variational {X : Type*} [TopologicalSpace X] [T2Space X]
    (hvp : ∀ (A : Set X) (x₀ : X), IsClosed A → A.Nonempty → x₀ ∉ A →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        IsMinOn (fun x ↦ closedZeroOneIndicator A x + (h x : EReal)) univ x₀) :
    T35Space X :=
  t35Space_iff_t2Space_and_completelyRegularSpace.mpr
    ⟨inferInstance, completelyRegularSpace_of_closedIndicator_variational hvp⟩

/-- Converse of the Kenderov–Revalski topological variational principle on Hausdorff spaces. -/
theorem t35Space_of_variational_principle {X : Type*} [TopologicalSpace X] [T2Space X]
    (hvp : ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
      LowerSemicontinuous f → IsRealBoundedBelow f → x₀ ∈ finiteDom f →
      0 < ε → f x₀ < (⨅ x, f x) + (ε : EReal) →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
        IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀) :
    T35Space X := by
  refine t35Space_of_closedIndicator_variational fun A x₀ hA hAne hx₀ ↦ ?_
  have hfε : closedZeroOneIndicator A x₀ <
      (⨅ x, closedZeroOneIndicator A x) + ((2 : ℝ) : EReal) := by
    rw [closedZeroOneIndicator_of_notMem hx₀, iInf_closedZeroOneIndicator_of_nonempty hAne,
      zero_add, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  obtain ⟨h, hh_nonneg, hh_x₀, _, hh_min⟩ :=
    hvp (closedZeroOneIndicator A) x₀ 2 (lowerSemicontinuous_closedZeroOneIndicator hA)
      (isRealBoundedBelow_closedZeroOneIndicator A)
      (mem_finiteDom_closedZeroOneIndicator A x₀) zero_lt_two hfε
  exact ⟨h, hh_nonneg, hh_x₀, hh_min⟩

/-- Variational characterization of Hausdorff completely regular ($T_{3\frac{1}{2}}$) spaces via
the Kenderov–Revalski topological variational principle. -/
theorem t35Space_iff_variational_principle {X : Type*} [TopologicalSpace X] [T2Space X] :
    T35Space X ↔
      ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
        LowerSemicontinuous f → IsRealBoundedBelow f → x₀ ∈ finiteDom f →
        0 < ε → f x₀ < (⨅ x, f x) + (ε : EReal) →
        ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
          IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ := by
  refine ⟨fun h ↦ ?_, t35Space_of_variational_principle⟩
  have : T35Space X := h
  intro f x₀ ε hf_lsc hf_bdd hx₀ hε hfε
  obtain ⟨g, hg_nonneg, hg_x₀, hg_lt, _, hg_min⟩ :=
    exists_boundedContinuous_isMinOn_norm_lt_and_eq hf_lsc hf_bdd hx₀ hε hfε
  exact ⟨g, hg_nonneg, hg_x₀, hg_lt, hg_min⟩

/-- If a point `x₀ : X` admits a nonnegative bounded continuous function `h : X →ᵇ ℝ` vanishing at
`x₀` with a strong minimum at `x₀`, then the neighborhood filter `𝓝 x₀` is countably generated. -/
theorem nhds_isCountablyGenerated_of_exists_isStrongMinAt {X : Type*} [TopologicalSpace X]
    {x₀ : X} {h : X →ᵇ ℝ} (hh_nonneg : ∀ x : X, 0 ≤ h x) (hh_x₀ : h x₀ = 0)
    (hh_strong : IsStrongMinAt (fun x ↦ (h x : EReal)) x₀) :
    (𝓝 x₀).IsCountablyGenerated := by
  let U : ℕ → Set X := fun n ↦ {x : X | h x < 1 / ((n : ℝ) + 1)}
  have hU_nhds : ∀ n : ℕ, U n ∈ 𝓝 x₀ := by
    intro n
    have hopen : IsOpen (U n) := isOpen_Iio.preimage h.continuous
    have hmem : x₀ ∈ U n := by
      change h x₀ < 1 / ((n : ℝ) + 1)
      rw [hh_x₀]
      positivity
    exact hopen.mem_nhds hmem
  have hU_anti : Antitone U := by
    intro m n hmn x hx
    change h x < 1 / ((m : ℝ) + 1)
    exact (show h x < 1 / ((n : ℝ) + 1) from hx).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  refine isCountablyGenerated_iff_exists_antitone_basis.mpr ⟨U, ⟨⟨fun V ↦ ?_⟩, hU_anti⟩⟩
  simp only [true_and]
  refine ⟨fun hV ↦ ?_, fun ⟨n, hn⟩ ↦ Filter.mem_of_superset (hU_nhds n) hn⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ u : X, u ∈ U n ∧ u ∉ V := fun n ↦ not_subset.mp (hnot n)
  choose u hu_U hu_notV using hex
  have htend_real : Tendsto (fun n : ℕ ↦ h (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ hh_nonneg (u n)) (fun n ↦ (hu_U n).le)
  have hiInf : (⨅ x : X, (h x : EReal)) = ((0 : ℝ) : EReal) := by
    rw [hh_strong.iInf_eq, hh_x₀]
  have hu_min : IsMinimizingSeq (fun x ↦ (h x : EReal)) u := by
    rw [isMinimizingSeq_iff, hiInf, EReal.tendsto_coe]
    exact htend_real
  have hu_tendsto : Tendsto u atTop (𝓝 x₀) := hh_strong.tendsto_of_isMinimizingSeq hu_min
  obtain ⟨N, hNV⟩ := (hu_tendsto.eventually hV).exists
  exact hu_notV N hNV

/-- Converse of the Kenderov–Revalski strong topological variational principle: on a Hausdorff
space `X`, if every lower semicontinuous real-bounded-below functional satisfies the strong
variational principle, then `X` is both $T_{3\frac{1}{2}}$ and first-countable. -/
theorem t35Space_and_firstCountable_of_strong_variational {X : Type*} [TopologicalSpace X]
    [T2Space X]
    (hstrong : ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
      LowerSemicontinuous f → IsRealBoundedBelow f → x₀ ∈ finiteDom f →
      0 < ε → f x₀ < (⨅ x, f x) + (ε : EReal) →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
        IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀) :
    T35Space X ∧ FirstCountableTopology X := by
  have ht35 : T35Space X := by
    refine t35Space_of_variational_principle fun f x₀ ε hf_lsc hf_bdd hx₀ hε hfε ↦ ?_
    obtain ⟨h, hh_nonneg, hh_x₀, hh_lt, hh_str⟩ := hstrong f x₀ ε hf_lsc hf_bdd hx₀ hε hfε
    exact ⟨h, hh_nonneg, hh_x₀, hh_lt, hh_str.isMinOn⟩
  refine ⟨ht35, ⟨fun x₀ ↦ ?_⟩⟩
  have : Nonempty X := ⟨x₀⟩
  have hf_lsc : LowerSemicontinuous (fun _ : X ↦ (0 : EReal)) := lowerSemicontinuous_const
  have hf_bdd : IsRealBoundedBelow (fun _ : X ↦ (0 : EReal)) := ⟨0, fun _ ↦ le_rfl⟩
  have hx₀ : x₀ ∈ finiteDom (fun _ : X ↦ (0 : EReal)) := ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  have hfε : (0 : EReal) < (⨅ _ : X, (0 : EReal)) + ((1 : ℝ) : EReal) := by
    simp [ciInf_const]
  obtain ⟨h, hh_nonneg, hh_x₀, _, hh_str⟩ :=
    hstrong (fun _ ↦ 0) x₀ 1 hf_lsc hf_bdd hx₀ zero_lt_one hfε
  have hh_str' : IsStrongMinAt (fun x ↦ (h x : EReal)) x₀ := by
    simpa only [zero_add] using hh_str
  exact nhds_isCountablyGenerated_of_exists_isStrongMinAt hh_nonneg hh_x₀ hh_str'

/-- Variational characterization of first-countable Hausdorff completely regular
($T_{3\frac{1}{2}}$) spaces via the Kenderov–Revalski strong topological variational principle. -/
theorem t35Space_and_firstCountable_iff_strong_variational {X : Type*} [TopologicalSpace X]
    [T2Space X] :
    (T35Space X ∧ FirstCountableTopology X) ↔
      ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
        LowerSemicontinuous f → IsRealBoundedBelow f → x₀ ∈ finiteDom f →
        0 < ε → f x₀ < (⨅ x, f x) + (ε : EReal) →
        ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
          IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ := by
  refine ⟨fun ⟨ht35, hfc⟩ ↦ ?_, t35Space_and_firstCountable_of_strong_variational⟩
  have : T35Space X := ht35
  have : FirstCountableTopology X := hfc
  intro f x₀ ε hf_lsc hf_bdd hx₀ _ hfε
  exact exists_boundedContinuous_isStrongMinAt_of_lt_iInf_add hf_lsc hf_bdd hx₀ hfε

end ConverseCharacterizations

end VariationalAnalysis
