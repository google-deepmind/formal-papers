module

public import PaperLib.Analysis.Variational.DirectMethod

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Level-Bounded Real Functions and Coercive Optimization

Reusable theory of level-bounded (radially unbounded / norm-coercive) real-valued functions
`f : E → ℝ` on seminormed and normed real spaces, bridging directly to `TauCeti.IsNormCoerciveOn`
and `TauCeti.IsNormCoercive`:

1. **Predicates and characterizations (`IsLevelBoundedOn`, `IsLevelBounded`)**: equivalence between
   boundedness of every sublevel set $\{x \in X \mid f(x) \le \alpha\}$, divergence
   $\lim_{\|x\| \to \infty} f(x) = +\infty$ along the cobounded filter `Bornology.cobounded E`,
   and the explicit $(\forall M, \exists r > 0, \|x\| > r \implies f(x) > M)$ quantifier form.
2. **Compactness and coercive attainment**: on proper spaces, lower semicontinuous level-bounded
   functions have compact sublevels, are bounded below, and attain global minima; minimizing a
   lower semicontinuous function over a nonempty sublevel of any level-bounded function yields a
   finite optimal value and attainment on the closure of the sublevel (and on the sublevel itself
   when the constraint function is lower semicontinuous).
3. **Unboundedness and intermediate-value surjectivity**: on nontrivial real normed spaces,
   level-bounded functions satisfy $\sup_{x} f(x) = +\infty$, and continuous level-bounded
   functions attain every level $s \ge \inf_{x} f(x)$.
4. **Concrete witnesses on `EuclideanSpace ℝ (Fin 1)`**: `x ↦ ‖x‖ ^ 2` is level-bounded while
   `x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)` is not.

## Main declarations

- `PaperLib.VariationalAnalysis.IsLevelBoundedOn`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_def`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_iff`.
- `PaperLib.VariationalAnalysis.IsLevelBounded`, `PaperLib.VariationalAnalysis.isLevelBounded_def`,
  `PaperLib.VariationalAnalysis.isLevelBounded_iff`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_univ`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.isLevelBoundedOn`,
  `PaperLib.VariationalAnalysis.IsLevelBoundedOn.mono`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.mono`,
  `PaperLib.VariationalAnalysis.isLevelBounded_norm`,
  `PaperLib.VariationalAnalysis.isLevelBounded_norm_sq`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_iff_forall_exists_pos`,
  `PaperLib.VariationalAnalysis.isLevelBounded_iff_forall_exists_pos`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_iff_tendsto_cobounded`,
  `PaperLib.VariationalAnalysis.isLevelBounded_iff_tendsto_cobounded`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_Ici_of_tendsto_atTop`.
- `PaperLib.VariationalAnalysis.IsLevelBounded.isCompact_sublevel`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.bddBelow_and_exists_isMin`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.bddBelow_and_exists_isMinOn_closure_sublevel`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.bddBelow_and_exists_isMinOn_sublevel`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.forall_lt_of_not_isBounded`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.iSup_eq_top_of_nontrivial`,
  `PaperLib.VariationalAnalysis.IsLevelBounded.exists_eq_of_continuous`.

## References

- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- Christopher M. Kellett, *A compendium of comparison function results*, Mathematics of Control,
  Signals, and Systems 26(3), 339–374, 2014, doi:10.1007/s00498-014-0128-8.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, Springer Series in Operations
  Research and Financial Engineering, Springer, 2006, doi:10.1007/978-0-387-40065-5.
* Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*,
  arXiv:2408.14440 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology

namespace PaperLib.VariationalAnalysis

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A function $f : E \to \mathbb{R}$ is *level-bounded on* $X \subseteq E$ if every sublevel set
$\{x \in X \mid f(x) \le \alpha\}$ is norm-bounded. -/
@[expose] def IsLevelBoundedOn (f : E → ℝ) (X : Set E) : Prop :=
  TauCeti.IsNormCoerciveOn (fun x ↦ (f x : EReal)) X

/-- Definitional characterization of `PaperLib.VariationalAnalysis.IsLevelBoundedOn`. -/
lemma isLevelBoundedOn_def (f : E → ℝ) (X : Set E) :
    IsLevelBoundedOn f X = TauCeti.IsNormCoerciveOn (fun x ↦ (f x : EReal)) X :=
  rfl

/-- Sublevel-set characterization of `PaperLib.VariationalAnalysis.IsLevelBoundedOn`. -/
@[grind =]
lemma isLevelBoundedOn_iff {f : E → ℝ} {X : Set E} :
    IsLevelBoundedOn f X ↔ ∀ α : ℝ, IsBounded {x ∈ X | f x ≤ α} := by
  simp only [isLevelBoundedOn_def, TauCeti.isNormCoerciveOn_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [EReal.coe_le_coe_iff]

/-- A function $f : E \to \mathbb{R}$ is *level-bounded* if every sublevel set
$\{x \in E \mid f(x) \le \alpha\}$ is norm-bounded. -/
@[expose] def IsLevelBounded (f : E → ℝ) : Prop :=
  TauCeti.IsNormCoercive (fun x ↦ (f x : EReal))

/-- Definitional characterization of `PaperLib.VariationalAnalysis.IsLevelBounded`. -/
lemma isLevelBounded_def (f : E → ℝ) :
    IsLevelBounded f = TauCeti.IsNormCoercive (fun x ↦ (f x : EReal)) :=
  rfl

/-- Sublevel-set characterization of `PaperLib.VariationalAnalysis.IsLevelBounded`. -/
@[grind =]
lemma isLevelBounded_iff {f : E → ℝ} :
    IsLevelBounded f ↔ ∀ α : ℝ, IsBounded {x : E | f x ≤ α} := by
  simp only [isLevelBounded_def, TauCeti.isNormCoercive_iff, EReal.coe_le_coe_iff]

/-- Level-boundedness on `Set.univ` coincides with global level-boundedness. -/
lemma isLevelBoundedOn_univ {f : E → ℝ} :
    IsLevelBoundedOn f Set.univ ↔ IsLevelBounded f := by
  simp only [isLevelBoundedOn_iff, isLevelBounded_iff, mem_univ, true_and]

/-- Global level-boundedness restricts to any subset $X \subseteq E$. -/
lemma IsLevelBounded.isLevelBoundedOn {f : E → ℝ} (hf : IsLevelBounded f) (X : Set E) :
    IsLevelBoundedOn f X :=
  isLevelBoundedOn_iff.mpr fun α ↦ (isLevelBounded_iff.mp hf α).subset fun _ hx ↦ hx.2

/-- Pointwise dominance preserves level-boundedness on $X$. -/
lemma IsLevelBoundedOn.mono {f g : E → ℝ} {X : Set E} (hf : IsLevelBoundedOn f X)
    (hle : ∀ x ∈ X, f x ≤ g x) : IsLevelBoundedOn g X :=
  isLevelBoundedOn_iff.mpr fun α ↦
    (isLevelBoundedOn_iff.mp hf α).subset fun x hx ↦ ⟨hx.1, (hle x hx.1).trans hx.2⟩

/-- Pointwise dominance preserves global level-boundedness. -/
lemma IsLevelBounded.mono {f g : E → ℝ} (hf : IsLevelBounded f) (hle : ∀ x, f x ≤ g x) :
    IsLevelBounded g :=
  isLevelBounded_iff.mpr fun α ↦ (isLevelBounded_iff.mp hf α).subset fun x hx ↦ (hle x).trans hx

/-- The norm function $x \mapsto \|x\|$ is level-bounded. -/
lemma isLevelBounded_norm : IsLevelBounded (fun x : E ↦ ‖x‖) := by
  rw [isLevelBounded_iff]
  intro α
  exact isBounded_iff_forall_norm_le.mpr ⟨max α 0, fun _ hx ↦ hx.trans (le_max_left α 0)⟩

/-- For any seminormed group $E$, the squared norm $x \mapsto \|x\|^2$ is level-bounded. -/
theorem isLevelBounded_norm_sq : IsLevelBounded (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [isLevelBounded_iff]
  intro α
  refine isBounded_iff_forall_norm_le.mpr ⟨max α 1, fun x hx ↦ ?_⟩
  by_contra! hgt
  have h1 : 1 < ‖x‖ := (le_max_right α 1).trans_lt hgt
  have hα : α < ‖x‖ := (le_max_left α 1).trans_lt hgt
  have hsq : α < ‖x‖ ^ 2 := by nlinarith
  exact (not_le_of_gt hsq) hx

/-- Quantifier characterization of level-boundedness on $X$: for every $M \in \mathbb{R}$, there
exists $r > 0$ such that $\|x\| > r \implies f(x) > M$ on $X$. -/
theorem isLevelBoundedOn_iff_forall_exists_pos {f : E → ℝ} {X : Set E} :
    IsLevelBoundedOn f X ↔ ∀ M : ℝ, ∃ r > (0 : ℝ), ∀ x ∈ X, r < ‖x‖ → M < f x := by
  rw [isLevelBoundedOn_iff]
  refine ⟨fun h M ↦ ?_, fun h α ↦ ?_⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (h M)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x hx hnorm ↦ ?_⟩
    by_contra! hle
    have h1 := hR x ⟨hx, hle⟩
    linarith [le_max_left R 1]
  · obtain ⟨r, _, hr⟩ := h α
    refine isBounded_iff_forall_norm_le.mpr ⟨r, fun x hx ↦ ?_⟩
    by_contra! hgt
    exact (not_le_of_gt (hr x hx.1 hgt)) hx.2

/-- Quantifier characterization of global level-boundedness:
for every $M \in \mathbb{R}$, there exists $r > 0$ such that $\|x\| > r \implies f(x) > M$. -/
theorem isLevelBounded_iff_forall_exists_pos {f : E → ℝ} :
    IsLevelBounded f ↔ ∀ M : ℝ, ∃ r > (0 : ℝ), ∀ x : E, r < ‖x‖ → M < f x := by
  rw [← isLevelBoundedOn_univ, isLevelBoundedOn_iff_forall_exists_pos]
  simp

/-- Cobounded-filter characterization of level-boundedness on $X$:
`f` tends to `atTop` along `cobounded E ⊓ 𝓟 X`. -/
theorem isLevelBoundedOn_iff_tendsto_cobounded {f : E → ℝ} {X : Set E} :
    IsLevelBoundedOn f X ↔ Tendsto f (cobounded E ⊓ 𝓟 X) atTop := by
  rw [isLevelBoundedOn_iff, Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h α ↦ ?_⟩
  · have hmem : {x : E | x ∈ X ∧ f x ≤ M}ᶜ ∈ cobounded E := isBounded_def.mp (h M)
    refine mem_inf_of_inter hmem (mem_principal_self X) fun x hx ↦ ?_
    have hlt : M < f x := by
      by_contra! hle
      exact hx.1 ⟨hx.2, hle⟩
    exact hlt.le
  · obtain ⟨S, hS, T, hT, hST⟩ := mem_inf_iff.mp (h (α + 1))
    have hbdd : IsBounded Sᶜ := isBounded_def.mpr (by simpa only [compl_compl] using hS)
    refine hbdd.subset fun x hx ↦ ?_
    intro hxS
    have hmem : x ∈ {y : E | α + 1 ≤ f y} := hST.symm.subset ⟨hxS, mem_principal.mp hT hx.1⟩
    have hle : α + 1 ≤ f x := hmem
    linarith [show f x ≤ α from hx.2]

/-- Cobounded-filter characterization of global level-boundedness:
$f(x) \to +\infty$ along `Bornology.cobounded E`. -/
theorem isLevelBounded_iff_tendsto_cobounded {f : E → ℝ} :
    IsLevelBounded f ↔ Tendsto f (cobounded E) atTop := by
  rw [← isLevelBoundedOn_univ, isLevelBoundedOn_iff_tendsto_cobounded, principal_univ, inf_top_eq]

end Definitions

/-- Any real function diverging to $+\infty$ at $+\infty$ is level-bounded on $[a, \infty)$. -/
theorem isLevelBoundedOn_Ici_of_tendsto_atTop {φ : ℝ → ℝ} (h : Tendsto φ atTop atTop) (a : ℝ) :
    IsLevelBoundedOn φ (Set.Ici a) := by
  rw [isLevelBoundedOn_iff]
  intro α
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp h (α + 1))
  refine (Metric.isBounded_Icc a (max R a)).subset fun s ⟨hs_ge, hs_le⟩ ↦ ⟨hs_ge, ?_⟩
  by_contra! hgt
  have hlt_R : R ≤ s := (le_max_left R a).trans hgt.le
  linarith [hR s hlt_R]

section Attainment

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]

/-- Every sublevel set $\{x \in E \mid g(x) \le \alpha\}$ of a lower semicontinuous, level-bounded
function on a proper space is compact. -/
theorem IsLevelBounded.isCompact_sublevel {g : E → ℝ} (hg_lb : IsLevelBounded g)
    (hg_lsc : LowerSemicontinuous g) (α : ℝ) : IsCompact {x : E | g x ≤ α} :=
  ((isLevelBounded_iff.mp hg_lb α).isCompact_closure).of_isClosed_subset
    (hg_lsc.isClosed_preimage α) subset_closure

/-- Every lower semicontinuous, level-bounded function on a nonempty proper space is bounded below
and attains its global minimum. -/
theorem IsLevelBounded.bddBelow_and_exists_isMin [Nonempty E] {f : E → ℝ}
    (hf_lb : IsLevelBounded f) (hf_lsc : LowerSemicontinuous f) :
    BddBelow (range f) ∧ ∃ x₀ : E, IsMinOn f Set.univ x₀ ∧ f x₀ = sInf (range f) := by
  let y₀ : E := Classical.arbitrary E
  have hcomp : IsCompact {x : E | f x ≤ f y₀} := hf_lb.isCompact_sublevel hf_lsc (f y₀)
  obtain ⟨x₀, -, hx₀⟩ :=
    (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn ⟨y₀, by simp⟩ hcomp
  have hmin : IsMinOn f Set.univ x₀ := fun y _ ↦ by
    by_cases hy : f y ≤ f y₀
    · exact hx₀ hy
    · exact (hx₀ (by simp)).trans (not_le.mp hy).le
  have hbdd : BddBelow (range f) := ⟨f x₀, forall_mem_range.mpr fun y ↦ hmin (mem_univ y)⟩
  refine ⟨hbdd, x₀, hmin, le_antisymm ?_ (csInf_le hbdd ⟨x₀, rfl⟩)⟩
  exact le_csInf (range_nonempty f) (forall_mem_range.mpr fun y ↦ hmin (mem_univ y))

/-- Minimizing a lower semicontinuous function $f$ over a nonempty sublevel set $S = [g \le \alpha]$
of any level-bounded function $g$ yields a finite optimal value (`BddBelow (f '' S)`) and a
minimizer on $\overline{S}$. -/
theorem IsLevelBounded.bddBelow_and_exists_isMinOn_closure_sublevel {f g : E → ℝ}
    (hg_lb : IsLevelBounded g) (hf_lsc : LowerSemicontinuous f) {α : ℝ}
    (hne : {x : E | g x ≤ α}.Nonempty) :
    IsCompact (closure {x : E | g x ≤ α}) ∧ BddBelow (f '' {x : E | g x ≤ α}) ∧
      ∃ x₀ ∈ closure {x : E | g x ≤ α}, IsMinOn f (closure {x : E | g x ≤ α}) x₀ := by
  have hcomp : IsCompact (closure {x : E | g x ≤ α}) :=
    (isLevelBounded_iff.mp hg_lb α).isCompact_closure
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn (hne.mono subset_closure) hcomp
  have hbdd : BddBelow (f '' {x : E | g x ≤ α}) :=
    ⟨f x₀, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ hmin (subset_closure hy)⟩
  exact ⟨hcomp, hbdd, x₀, hx₀, hmin⟩

/-- Minimizing a lower semicontinuous function $f$ over a nonempty sublevel set $S = [g \le \alpha]$
of a lower semicontinuous level-bounded function $g$ attains a minimum inside $S$. -/
theorem IsLevelBounded.bddBelow_and_exists_isMinOn_sublevel {f g : E → ℝ}
    (hg_lb : IsLevelBounded g) (hg_lsc : LowerSemicontinuous g) (hf_lsc : LowerSemicontinuous f)
    {α : ℝ} (hne : {x : E | g x ≤ α}.Nonempty) :
    BddBelow (f '' {x : E | g x ≤ α}) ∧
      ∃ x₀ ∈ {x : E | g x ≤ α}, IsMinOn f {x : E | g x ≤ α} x₀ := by
  have hcomp : IsCompact {x : E | g x ≤ α} := hg_lb.isCompact_sublevel hg_lsc α
  obtain ⟨x₀, hx₀, hmin⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn hne hcomp
  exact ⟨⟨f x₀, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ hmin hy⟩, x₀, hx₀, hmin⟩

end Attainment

section UnboundedAndSurjectivity

/-- On any space with unbounded universe, a level-bounded function is unbounded above: for every
$M \in \mathbb{R}$ there exists $x$ with $M < f(x)$. -/
theorem IsLevelBounded.forall_lt_of_not_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} (hf_lb : IsLevelBounded f) (hunbdd : ¬ IsBounded (Set.univ : Set E)) (M : ℝ) :
    ∃ x : E, M < f x := by
  obtain ⟨r, _, hr⟩ := isLevelBounded_iff_forall_exists_pos.mp hf_lb M
  by_contra! hnot
  refine hunbdd (isBounded_iff_forall_norm_le.mpr ⟨r, fun x _ ↦ ?_⟩)
  by_contra! hgt
  exact (not_le_of_gt (hr x hgt)) (hnot x)

/-- In any nontrivial real normed space, the universe is norm-unbounded. -/
theorem not_isBounded_univ_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsBounded (Set.univ : Set E) := by
  intro hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max R 0 + 1) / ‖v‖
  have hnorm : ‖c • v‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hvpos.le)]
    exact div_mul_cancel₀ _ hvpos.ne'
  have hle := hR (c • v) (mem_univ _)
  linarith [le_max_left R 0]

/-- On any nontrivial real normed space, a level-bounded function satisfies
$\sup_{x \in E} f(x) = +\infty$ in `EReal`. -/
theorem IsLevelBounded.iSup_eq_top_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {f : E → ℝ} (hf_lb : IsLevelBounded f) :
    (⨆ x : E, (f x : EReal)) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  induction c with
  | bot => exact bot_le
  | top => exact (lt_irrefl _ hc).elim
  | coe M =>
    obtain ⟨x, hx⟩ := hf_lb.forall_lt_of_not_isBounded not_isBounded_univ_of_nontrivial M
    exact (EReal.coe_lt_coe_iff.mpr hx).le.trans (le_iSup (fun y : E ↦ (f y : EReal)) x)

/-- On any nontrivial finite-dimensional (proper) real normed space, a continuous level-bounded
function attains every real value $s \ge \inf_{x \in E} f(x)$. -/
theorem IsLevelBounded.exists_eq_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_lb : IsLevelBounded f) {s : ℝ} (hs : sInf (range f) ≤ s) :
    ∃ x : E, f x = s := by
  obtain ⟨_, x₀, _, hx₀_eq⟩ := hf_lb.bddBelow_and_exists_isMin hf_cont.lowerSemicontinuous
  obtain ⟨x₁, hx₁⟩ := hf_lb.forall_lt_of_not_isBounded not_isBounded_univ_of_nontrivial s
  have hx₀_le : f x₀ ≤ s := hx₀_eq.symm ▸ hs
  have hmem : s ∈ f '' Set.univ :=
    isPreconnected_univ.intermediate_value (mem_univ x₀) (mem_univ x₁) hf_cont.continuousOn
      ⟨hx₀_le, hx₁.le⟩
  obtain ⟨x, -, hx⟩ := hmem
  exact ⟨x, hx⟩

end UnboundedAndSurjectivity

section Witnesses

private theorem isLevelBounded_norm_sq_euc :
    IsLevelBounded (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) :=
  isLevelBounded_norm_sq

private theorem not_isLevelBounded_rational_euc :
    ¬ IsLevelBounded (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)) := by
  rw [isLevelBounded_iff]
  push Not
  refine ⟨1, fun hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let x : EuclideanSpace ℝ (Fin 1) := (max R 0 + 1) • EuclideanSpace.single 0 1
  have hnorm : ‖x‖ = max R 0 + 1 := by
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    rw [show x = (max R 0 + 1) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl,
      norm_smul, PiLp.norm_single, Real.norm_of_nonneg hpos, norm_one, mul_one]
  have hle : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
  have hbound := hR x hle
  linarith [le_max_left R 0]

end Witnesses

end PaperLib.VariationalAnalysis
