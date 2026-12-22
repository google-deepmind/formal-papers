module

public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Berge
public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.LevelBounded

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parametric Value Functions and Positive Definiteness

Domain-agnostic parametric optimization theory for the generalized comparison value functions
$$f^{\vee g}(s) = \sup_{g(x) \le s} f(x) \qquad \text{and} \qquad
  f^{\wedge g}(s) = \inf_{s \le g(x)} f(x)$$
with values in $\bar{\mathbb{R}} = \mathrm{EReal}$, covering:

1. **Parametric value functions (`supFg`, `infFg`, `strictSupFg`)**: defined directly via
   `MeasureTheory.erealCorrespondenceSup` and `PaperLib.MeasureTheory.erealCorrespondenceInf`,
   with complete evaluation, boundary-regime ($\le \inf g$, $= \inf g$, $> \inf g$, $< \sup g$,
   $= \sup g$, $> \sup g$), monotonicity, and exact negation-duality APIs
   ($f^{\wedge g}(s) = -((-f)^{\vee(-g)}(-s))$).
2. **Positive definiteness (`IsPosDef`, `IsPosDefNonneg`)**: exact algebraic characterizations of
   $f^{\vee g}(0) = 0 \land \forall s > 0, f^{\vee g}(s) > 0$ and its dual for $f^{\wedge g}$,
   reduction when $f$ is positive definite, and semicontinuity plus compact-intersection
   sufficiency criteria (including lower semicontinuous positive-definite level-bounded $f$ and
   upper semicontinuous positive-definite $g$).
3. **Witnesses on `EuclideanSpace ℝ (Fin 1)`**: positive witness for `IsPosDefNonneg (infFg ...)`
   and negative witness showing necessity of level-boundedness when $g = \|\cdot\|$.

## Main declarations

- `PaperLib.VariationalAnalysis.supFg`, `PaperLib.VariationalAnalysis.infFg`,
  `PaperLib.VariationalAnalysis.strictSupFg`,
  `PaperLib.VariationalAnalysis.supFg_eq_erealCorrespondenceSup`,
  `PaperLib.VariationalAnalysis.infFg_eq_erealCorrespondenceInf`,
  `PaperLib.VariationalAnalysis.strictSupFg_eq_erealCorrespondenceSup`,
  `PaperLib.VariationalAnalysis.supFg_apply`, `PaperLib.VariationalAnalysis.infFg_apply`,
  `PaperLib.VariationalAnalysis.strictSupFg_apply`,
  `PaperLib.VariationalAnalysis.infFg_eq_neg_supFg`,
  `PaperLib.VariationalAnalysis.supFg_eq_neg_infFg`,
  `PaperLib.VariationalAnalysis.monotone_supFg`, `PaperLib.VariationalAnalysis.monotone_infFg`.
- `PaperLib.VariationalAnalysis.IsPosDef`, `PaperLib.VariationalAnalysis.IsPosDefNonneg`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_supFg_iff`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_supFg_iff_of_isPosDef`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_infFg_iff`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_infFg_of_compact_inter`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_infFg_of_isLevelBounded`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- C. M. Kellett, *A compendium of comparison function results*, Mathematics of Control, Signals,
  and Systems **26** (2014), no. 3, 339–374, doi:10.1007/s00498-014-0128-8.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd ed.,
  Springer, 2006, doi:10.1007/978-3-662-03961-8.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics **140**, American Mathematical Society, 2012, doi:10.1090/gsm/140.
* Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*,
  arXiv:2408.14440 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open _root_.MeasureTheory PaperLib.MeasureTheory

namespace PaperLib.VariationalAnalysis

section ValueDefinitions

variable {α : Type*}

/-- Parametric supremum value function $f^{\vee g}(s) = \sup_{g(x) \le s} f(x)$ in `EReal`. -/
@[expose] noncomputable def supFg (f g : α → ℝ) (s : ℝ) : EReal :=
  _root_.MeasureTheory.erealCorrespondenceSup (fun t ↦ {x : α | g x ≤ t})
    (fun _ x ↦ (f x : EReal)) s

/-- Parametric infimum value function $f^{\wedge g}(s) = \inf_{s \le g(x)} f(x)$ in `EReal`. -/
@[expose] noncomputable def infFg (f g : α → ℝ) (s : ℝ) : EReal :=
  PaperLib.MeasureTheory.erealCorrespondenceInf (fun t ↦ {x : α | t ≤ g x})
    (fun _ x ↦ (f x : EReal)) s

/-- Strict-sublevel parametric supremum value function $\sup_{g(x) < s} f(x)$ in `EReal`. -/
@[expose] noncomputable def strictSupFg (f g : α → ℝ) (s : ℝ) : EReal :=
  _root_.MeasureTheory.erealCorrespondenceSup (fun t ↦ {x : α | g x < t})
    (fun _ x ↦ (f x : EReal)) s

lemma supFg_eq_erealCorrespondenceSup (f g : α → ℝ) (s : ℝ) :
    supFg f g s = _root_.MeasureTheory.erealCorrespondenceSup
      (fun t ↦ {x : α | g x ≤ t}) (fun _ x ↦ (f x : EReal)) s :=
  rfl

lemma infFg_eq_erealCorrespondenceInf (f g : α → ℝ) (s : ℝ) :
    infFg f g s = PaperLib.MeasureTheory.erealCorrespondenceInf
      (fun t ↦ {x : α | t ≤ g x}) (fun _ x ↦ (f x : EReal)) s :=
  rfl

lemma strictSupFg_eq_erealCorrespondenceSup (f g : α → ℝ) (s : ℝ) :
    strictSupFg f g s = _root_.MeasureTheory.erealCorrespondenceSup
      (fun t ↦ {x : α | g x < t}) (fun _ x ↦ (f x : EReal)) s :=
  rfl

lemma supFg_def (f g : α → ℝ) :
    supFg f g = fun s ↦ sSup ((fun x ↦ (f x : EReal)) '' {x : α | g x ≤ s}) := by
  ext s
  exact _root_.MeasureTheory.erealCorrespondenceSup_eq_sSup_image _ _ s

@[grind =]
lemma supFg_apply (f g : α → ℝ) (s : ℝ) :
    supFg f g s = sSup ((fun x ↦ (f x : EReal)) '' {x : α | g x ≤ s}) :=
  _root_.MeasureTheory.erealCorrespondenceSup_eq_sSup_image _ _ s

lemma infFg_def (f g : α → ℝ) :
    infFg f g = fun s ↦ sInf ((fun x ↦ (f x : EReal)) '' {x : α | s ≤ g x}) := by
  ext s
  exact PaperLib.MeasureTheory.erealCorrespondenceInf_eq_sInf_image _ _ s

@[grind =]
lemma infFg_apply (f g : α → ℝ) (s : ℝ) :
    infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' {x : α | s ≤ g x}) :=
  PaperLib.MeasureTheory.erealCorrespondenceInf_eq_sInf_image _ _ s

lemma strictSupFg_def (f g : α → ℝ) :
    strictSupFg f g = fun s ↦ sSup ((fun x ↦ (f x : EReal)) '' {x : α | g x < s}) := by
  ext s
  exact _root_.MeasureTheory.erealCorrespondenceSup_eq_sSup_image _ _ s

@[grind =]
lemma strictSupFg_apply (f g : α → ℝ) (s : ℝ) :
    strictSupFg f g s = sSup ((fun x ↦ (f x : EReal)) '' {x : α | g x < s}) :=
  _root_.MeasureTheory.erealCorrespondenceSup_eq_sSup_image _ _ s

lemma le_supFg {f g : α → ℝ} {s : ℝ} {x : α} (hx : g x ≤ s) :
    (f x : EReal) ≤ supFg f g s :=
  _root_.MeasureTheory.le_erealCorrespondenceSup (Γ := fun t ↦ {y : α | g y ≤ t})
    (F := fun _ y ↦ (f y : EReal)) hx

lemma supFg_le_iff {f g : α → ℝ} {s : ℝ} {c : EReal} :
    supFg f g s ≤ c ↔ ∀ x : α, g x ≤ s → (f x : EReal) ≤ c :=
  _root_.MeasureTheory.erealCorrespondenceSup_le_iff

lemma supFg_empty {f g : α → ℝ} {s : ℝ} (hs : {x : α | g x ≤ s} = ∅) :
    supFg f g s = ⊥ :=
  _root_.MeasureTheory.erealCorrespondenceSup_empty hs

lemma infFg_le {f g : α → ℝ} {s : ℝ} {x : α} (hx : s ≤ g x) :
    infFg f g s ≤ (f x : EReal) :=
  PaperLib.MeasureTheory.erealCorrespondenceInf_le (Γ := fun t ↦ {y : α | t ≤ g y})
    (F := fun _ y ↦ (f y : EReal)) hx

lemma le_infFg_iff {f g : α → ℝ} {s : ℝ} {c : EReal} :
    c ≤ infFg f g s ↔ ∀ x : α, s ≤ g x → c ≤ (f x : EReal) :=
  PaperLib.MeasureTheory.le_erealCorrespondenceInf_iff

lemma infFg_empty {f g : α → ℝ} {s : ℝ} (hs : {x : α | s ≤ g x} = ∅) :
    infFg f g s = ⊤ :=
  PaperLib.MeasureTheory.erealCorrespondenceInf_empty hs

/-- Exact duality between `infFg` and `supFg`: $f^{\wedge g}(s) = -((-f)^{\vee (-g)}(-s))$. -/
theorem infFg_eq_neg_supFg (f g : α → ℝ) (s : ℝ) :
    infFg f g s = -supFg (-f) (-g) (-s) := by
  rw [infFg_eq_erealCorrespondenceInf,
    PaperLib.MeasureTheory.erealCorrespondenceInf_eq_neg_erealCorrespondenceSup]
  congr 1
  rw [supFg_eq_erealCorrespondenceSup]
  simp only [_root_.MeasureTheory.erealCorrespondenceSup_apply]
  congr 1; ext x
  simp only [Pi.neg_apply, neg_le_neg_iff, EReal.coe_neg]

/-- Exact duality between `supFg` and `infFg`: $f^{\vee g}(s) = -((-f)^{\wedge (-g)}(-s))$. -/
theorem supFg_eq_neg_infFg (f g : α → ℝ) (s : ℝ) :
    supFg f g s = -infFg (-f) (-g) (-s) := by
  have h := infFg_eq_neg_supFg (-f) (-g) (-s)
  simp only [neg_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Monotonicity of $s \mapsto f^{\vee g}(s)$. -/
theorem monotone_supFg (f g : α → ℝ) : Monotone (supFg f g) := fun _ _ hst ↦
  supFg_le_iff.mpr fun _ hx ↦ le_supFg (le_trans hx hst)

/-- Monotonicity of $s \mapsto f^{\wedge g}(s)$. -/
theorem monotone_infFg (f g : α → ℝ) : Monotone (infFg f g) := fun _ _ hst ↦
  le_infFg_iff.mpr fun _ hx ↦ infFg_le (le_trans hst hx)

end ValueDefinitions

section BoundaryRegimes

variable {α : Type*}

lemma supFg_eq_bot_iff {f g : α → ℝ} {s : ℝ} :
    supFg f g s = ⊥ ↔ {x : α | g x ≤ s} = ∅ := by
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h ↦ supFg_empty h⟩
  have hbot : (f x : EReal) ≤ ⊥ := h ▸ le_supFg hx
  exact EReal.coe_ne_bot (f x) (le_bot_iff.mp hbot)

lemma infFg_eq_top_iff {f g : α → ℝ} {s : ℝ} :
    infFg f g s = ⊤ ↔ {x : α | s ≤ g x} = ∅ := by
  rw [infFg_eq_neg_supFg, neg_eq_iff_eq_neg, EReal.neg_top, supFg_eq_bot_iff]
  congr! 1; ext x; simp

lemma supFg_eq_bot_of_lt_iInf {f g : α → ℝ} {s : ℝ} (hs : (s : EReal) < ⨅ x : α, (g x : EReal)) :
    supFg f g s = ⊥ := by
  refine supFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
  exact (not_le_of_gt hs)
    ((iInf_le (fun y ↦ (g y : EReal)) x).trans (EReal.coe_le_coe_iff.mpr hx))

lemma supFg_eq_sSup_argmin_of_eq_iInf {f g : α → ℝ} {s : ℝ}
    (hs : (s : EReal) = ⨅ x : α, (g x : EReal)) :
    supFg f g s = sSup ((fun x ↦ (f x : EReal)) '' {x : α | IsMinOn g Set.univ x}) := by
  rw [supFg_apply]
  congr 1; ext y
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, fun z _ ↦ ?_, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, ?_, hy⟩⟩
  · have h1 : (g x : EReal) ≤ (s : EReal) := EReal.coe_le_coe_iff.mpr hx
    have h2 : (s : EReal) ≤ (g z : EReal) := hs ▸ iInf_le (fun w ↦ (g w : EReal)) z
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  · have hle : (g x : EReal) ≤ (s : EReal) := hs ▸ le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr
      (hx (mem_univ z))
    exact EReal.coe_le_coe_iff.mp hle

lemma nonempty_sublevel_of_iInf_lt {g : α → ℝ} {s : ℝ} (hs : (⨅ x : α, (g x : EReal)) < s) :
    {x : α | g x ≤ s}.Nonempty := by
  by_contra! hemp
  have hle : (s : EReal) ≤ ⨅ x : α, (g x : EReal) := le_iInf fun x ↦ by
    have hgt : s < g x := not_le.mp (eq_empty_iff_forall_notMem.mp hemp x)
    exact EReal.coe_le_coe_iff.mpr hgt.le
  exact (not_le_of_gt hs) hle

lemma supFg_eq_iSup_of_iSup_le {f g : α → ℝ} {s : ℝ} (hs : (⨆ x : α, (g x : EReal)) ≤ s) :
    supFg f g s = ⨆ x : α, (f x : EReal) := by
  have huniv : {x : α | g x ≤ s} = Set.univ := Set.eq_univ_of_forall fun x ↦
    EReal.coe_le_coe_iff.mp ((le_iSup (fun y ↦ (g y : EReal)) x).trans hs)
  rw [supFg_apply, huniv, sSup_image, iSup_univ]

lemma infFg_eq_iInf_of_le_iInf {f g : α → ℝ} {s : ℝ} (hs : (s : EReal) ≤ ⨅ x : α, (g x : EReal)) :
    infFg f g s = ⨅ x : α, (f x : EReal) := by
  have huniv : {x : α | s ≤ g x} = Set.univ := Set.eq_univ_of_forall fun x ↦
    EReal.coe_le_coe_iff.mp (hs.trans (iInf_le (fun y ↦ (g y : EReal)) x))
  rw [infFg_apply, huniv, sInf_image, iInf_univ]

lemma nonempty_superlevel_of_lt_iSup {g : α → ℝ} {s : ℝ}
    (hs : (s : EReal) < ⨆ x : α, (g x : EReal)) :
    {x : α | s ≤ g x}.Nonempty := by
  by_contra! hemp
  have hle : (⨆ x : α, (g x : EReal)) ≤ s := iSup_le fun x ↦ by
    have hlt : g x < s := not_le.mp (eq_empty_iff_forall_notMem.mp hemp x)
    exact EReal.coe_le_coe_iff.mpr hlt.le
  exact (not_le_of_gt hs) hle

lemma infFg_eq_sInf_argmax_of_eq_iSup {f g : α → ℝ} {s : ℝ}
    (hs : (s : EReal) = ⨆ x : α, (g x : EReal)) :
    infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' {x : α | IsMaxOn g Set.univ x}) := by
  rw [infFg_apply]
  congr 1; ext y
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, fun z _ ↦ ?_, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, ?_, hy⟩⟩
  · have h1 : (g z : EReal) ≤ s := hs ▸ le_iSup (fun w ↦ (g w : EReal)) z
    have h2 : (s : EReal) ≤ g x := EReal.coe_le_coe_iff.mpr hx
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  · have hle : (s : EReal) ≤ g x := hs ▸ iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr (hx (mem_univ z))
    exact EReal.coe_le_coe_iff.mp hle

lemma infFg_eq_top_of_iSup_lt {f g : α → ℝ} {s : ℝ} (hs : (⨆ x : α, (g x : EReal)) < s) :
    infFg f g s = ⊤ := by
  refine infFg_empty (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
  exact (not_le_of_gt hs)
    ((EReal.coe_le_coe_iff.mpr hx).trans (le_iSup (fun y ↦ (g y : EReal)) x))

end BoundaryRegimes

section PositiveDefinite

/-- Positive definiteness on a pointed type: $f(x) \ge 0$ everywhere and $f(x) = 0 \iff x = 0$. -/
@[expose] def IsPosDef {α : Type*} [Zero α] (f : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ f x) ∧ ∀ x : α, f x = 0 ↔ x = 0

lemma isPosDef_def {α : Type*} [Zero α] (f : α → ℝ) :
    IsPosDef f = ((∀ x : α, 0 ≤ f x) ∧ ∀ x : α, f x = 0 ↔ x = 0) :=
  rfl

@[grind =]
lemma isPosDef_iff {α : Type*} [Zero α] {f : α → ℝ} :
    IsPosDef f ↔ (∀ x : α, 0 ≤ f x) ∧ ∀ x : α, f x = 0 ↔ x = 0 :=
  Iff.rfl

lemma IsPosDef.nonneg {α : Type*} [Zero α] {f : α → ℝ} (hf : IsPosDef f) (x : α) : 0 ≤ f x :=
  hf.1 x

lemma IsPosDef.map_zero {α : Type*} [Zero α] {f : α → ℝ} (hf : IsPosDef f) : f 0 = 0 :=
  (hf.2 0).mpr rfl

lemma IsPosDef.pos {α : Type*} [Zero α] {f : α → ℝ} (hf : IsPosDef f) {x : α} (hx : x ≠ 0) :
    0 < f x :=
  lt_of_le_of_ne (hf.nonneg x) fun h ↦ hx ((hf.2 x).mp h.symm)

lemma IsPosDef.eq_zero_iff {α : Type*} [Zero α] {f : α → ℝ} (hf : IsPosDef f) {x : α} :
    f x = 0 ↔ x = 0 :=
  hf.2 x

lemma isPosDef_norm {E : Type*} [NormedAddCommGroup E] : IsPosDef (fun x : E ↦ ‖x‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero⟩

/-- Positive definiteness on the nonnegative reals $[0, \infty)$ for extended-real functions
$\varphi : \mathbb{R} \to \mathrm{EReal}$: $\varphi(0) = 0$ and $\varphi(s) > 0$ for all $s > 0$. -/
@[expose] def IsPosDefNonneg (φ : ℝ → EReal) : Prop :=
  φ 0 = 0 ∧ ∀ s : ℝ, 0 < s → 0 < φ s

lemma isPosDefNonneg_def (φ : ℝ → EReal) :
    IsPosDefNonneg φ = (φ 0 = 0 ∧ ∀ s : ℝ, 0 < s → 0 < φ s) :=
  rfl

@[grind =]
lemma isPosDefNonneg_iff {φ : ℝ → EReal} :
    IsPosDefNonneg φ ↔ φ 0 = 0 ∧ ∀ s : ℝ, 0 < s → 0 < φ s :=
  Iff.rfl

lemma IsPosDefNonneg.map_zero {φ : ℝ → EReal} (h : IsPosDefNonneg φ) : φ 0 = 0 := h.1

lemma IsPosDefNonneg.pos {φ : ℝ → EReal} (h : IsPosDefNonneg φ) {s : ℝ} (hs : 0 < s) : 0 < φ s :=
  h.2 s hs

lemma IsPosDefNonneg.nonneg {φ : ℝ → EReal} (h : IsPosDefNonneg φ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ φ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact h.map_zero.ge
  · exact (h.pos hpos).le

/-- Any monotone function satisfying $\varphi(0) = 0$ is nonpositive on $(-\infty, 0)$, so it
cannot be strictly positive away from $0$ on all of $\mathbb{R}$. -/
theorem nonpos_of_lt_zero_of_monotone {φ : ℝ → EReal} (hmono : Monotone φ) (h0 : φ 0 = 0)
    {s : ℝ} (hs : s < 0) : φ s ≤ 0 :=
  (hmono hs.le).trans_eq h0

/-- Algebraic characterization of `IsPosDefNonneg (supFg f g)`. -/
theorem isPosDefNonneg_supFg_iff {α : Type*} (f g : α → ℝ) :
    IsPosDefNonneg (supFg f g) ↔
      (∀ s : ℝ, 0 < s → ({x : α | 0 < f x} ∩ {x : α | g x ≤ s}).Nonempty) ∧
      ({x : α | g x ≤ 0}.Nonempty ∧ {x : α | g x ≤ 0} ⊆ {x : α | f x ≤ 0}) ∧
      ∃ x : ℕ → α, (∀ n, g (x n) ≤ 0) ∧ Tendsto (f ∘ x) atTop (𝓝 0) := by
  constructor
  · intro ⟨h0, hpos⟩
    have h1 : ∀ s > 0, ({x : α | 0 < f x} ∩ {x : α | g x ≤ s}).Nonempty := fun s hs ↦ by
      have hlt : (0 : EReal) < supFg f g s := hpos s hs
      rw [supFg_apply] at hlt
      obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := lt_sSup_iff.mp hlt
      exact ⟨x, EReal.coe_lt_coe_iff.mp hfx, hx⟩
    have hne0 : {x : α | g x ≤ 0}.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have hbot := supFg_empty (f := f) hemp
      rw [h0] at hbot
      exact EReal.zero_ne_bot hbot
    have hsub0 : {x : α | g x ≤ 0} ⊆ {x : α | f x ≤ 0} := fun x hx ↦
      EReal.coe_le_coe_iff.mp ((le_supFg hx).trans_eq h0)
    have hseq : ∃ x : ℕ → α, (∀ n, g (x n) ≤ 0) ∧ Tendsto (f ∘ x) atTop (𝓝 0) := by
      have hex : ∀ n : ℕ, ∃ y : α, g y ≤ 0 ∧ -((1 : ℝ) / ((n : ℝ) + 1)) < f y := fun n ↦ by
        have hlt : ((-((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : EReal) < supFg f g 0 := by
          rw [h0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
          exact neg_lt_zero.mpr (div_pos one_pos (by positivity))
        rw [supFg_apply] at hlt
        obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := lt_sSup_iff.mp hlt
        exact ⟨y, hy, EReal.coe_lt_coe_iff.mp hfy⟩
      choose x hgx hfx using hex
      have htend : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact ⟨x, hgx, tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds
        (fun n ↦ (hfx n).le) (fun n ↦ hsub0 (hgx n))⟩
    exact ⟨h1, ⟨hne0, hsub0⟩, hseq⟩
  · rintro ⟨h1, ⟨_, hsub0⟩, x, hgx, hlim⟩
    refine ⟨le_antisymm ?_ ?_, fun s hs ↦ ?_⟩
    · exact supFg_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hsub0 hy)
    · have hlim_ereal : Tendsto (fun n ↦ (f (x n) : EReal)) atTop (𝓝 (0 : EReal)) :=
        (continuous_coe_real_ereal.tendsto 0).comp hlim
      exact le_of_tendsto hlim_ereal
        (Eventually.of_forall fun n ↦ le_supFg (f := f) (g := g) (hgx n))
    · obtain ⟨y, hfy, hgy⟩ := h1 s hs
      exact (EReal.coe_lt_coe_iff.mpr hfy).trans_le (le_supFg hgy)

/-- Characterization of `IsPosDefNonneg (supFg f g)` when $f$ itself is positive definite. -/
theorem isPosDefNonneg_supFg_iff_of_isPosDef {E : Type*} [Zero E] {f : E → ℝ} (hf : IsPosDef f)
    (g : E → ℝ) :
    IsPosDefNonneg (supFg f g) ↔ (∀ s : ℝ, 0 < s → {x : E | g x ≤ s} ≠ {0}) ∧
      {x : E | g x ≤ 0} = {0} := by
  rw [isPosDefNonneg_supFg_iff]
  have hsub_zero : {x : E | f x ≤ 0} = {0} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hx ↦ (hf.eq_zero_iff).mp (le_antisymm hx (hf.nonneg x)),
      fun hx ↦ hx ▸ (hf.map_zero).le⟩
  have hpos_ne : {x : E | 0 < f x} = ({0} : Set E)ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun hx h0 ↦ by rw [h0, hf.map_zero] at hx; exact (lt_irrefl 0) hx, fun hx ↦ hf.pos hx⟩
  constructor
  · rintro ⟨h1, ⟨hne0, hsub0⟩, _⟩
    have hg0 : {x : E | g x ≤ 0} = {0} :=
      eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne0, fun x hx ↦ by
        have hx0 : x ∈ {y : E | f y ≤ 0} := hsub0 hx
        rwa [hsub_zero, mem_singleton_iff] at hx0⟩
    refine ⟨fun s hs heq ↦ ?_, hg0⟩
    obtain ⟨x, hfx, hgx⟩ := h1 s hs
    have hx0 : x ∈ ({0} : Set E) := heq ▸ hgx
    rw [hpos_ne] at hfx
    exact hfx hx0
  · rintro ⟨h1, hg0⟩
    have h0mem : g 0 ≤ 0 := by
      have : (0 : E) ∈ {x : E | g x ≤ 0} := hg0 ▸ rfl
      exact this
    refine ⟨fun s hs ↦ ?_, ⟨⟨0, h0mem⟩, fun x hx ↦ ?_⟩,
      fun _ ↦ 0, fun _ ↦ h0mem, by simp [Function.comp_def, hf.map_zero]⟩
    · have hne : {x : E | g x ≤ s} ≠ {0} := h1 s hs
      have hsub : {0} ⊆ {x : E | g x ≤ s} := fun x hx ↦ by
        rw [mem_singleton_iff.mp hx]; exact h0mem.trans hs.le
      obtain ⟨x, hgx, hx0⟩ := exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
      exact ⟨x, hpos_ne ▸ hx0, hgx⟩
    · have hx0 : x ∈ ({0} : Set E) := hg0 ▸ hx
      simp only [mem_ofPred_eq, mem_singleton_iff.mp hx0, hf.map_zero, le_rfl]

/-- Algebraic characterization of `IsPosDefNonneg (infFg f g)`. -/
theorem isPosDefNonneg_infFg_iff {α : Type*} (f g : α → ℝ) :
    IsPosDefNonneg (infFg f g) ↔
      (∀ s : ℝ, 0 < s → ∃ b > (0 : ℝ), {x : α | s ≤ g x} ⊆ {x : α | b ≤ f x}) ∧
      ({x : α | 0 ≤ g x}.Nonempty ∧ {x : α | 0 ≤ g x} ⊆ {x : α | 0 ≤ f x}) ∧
      ∃ x : ℕ → α, (∀ n, 0 ≤ g (x n)) ∧ Tendsto (f ∘ x) atTop (𝓝 0) := by
  constructor
  · intro ⟨h0, hpos⟩
    have h1 : ∀ s > 0, ∃ b > (0 : ℝ), {x : α | s ≤ g x} ⊆ {x : α | b ≤ f x} := fun s hs ↦ by
      have hlt : (0 : EReal) < infFg f g s := hpos s hs
      cases hval : infFg f g s with
      | bot => rw [hval] at hlt; exact (not_lt_of_ge bot_le hlt).elim
      | top => exact ⟨1, one_pos, fun x hx ↦
          ((not_lt_of_ge le_top) ((hval ▸ infFg_le hx).trans_lt (EReal.coe_lt_top (f x)))).elim⟩
      | coe b =>
        rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        refine ⟨b, hlt, fun x hx ↦ EReal.coe_le_coe_iff.mp (hval ▸ infFg_le hx)⟩
    have hne0 : {x : α | 0 ≤ g x}.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have htop := infFg_empty (f := f) hemp
      rw [h0] at htop
      exact EReal.zero_ne_top htop
    have hsub0 : {x : α | 0 ≤ g x} ⊆ {x : α | 0 ≤ f x} := fun x hx ↦ by
      have hle := infFg_le (f := f) (g := g) hx
      rw [h0] at hle
      exact EReal.coe_le_coe_iff.mp (by simpa using hle)
    have hseq : ∃ x : ℕ → α, (∀ n, 0 ≤ g (x n)) ∧ Tendsto (f ∘ x) atTop (𝓝 0) := by
      have hex : ∀ n : ℕ, ∃ y : α, 0 ≤ g y ∧ f y < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
        have hlt : infFg f g 0 < ((1 : ℝ) / ((n : ℝ) + 1) : EReal) := by
          rw [h0]; exact EReal.coe_pos.mpr (div_pos one_pos (by positivity))
        rw [infFg_apply] at hlt
        obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := sInf_lt_iff.mp hlt
        exact ⟨y, hy, EReal.coe_lt_coe_iff.mp hfy⟩
      choose x hgx hfx using hex
      refine ⟨x, hgx, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ hsub0 (hgx n)) (fun n ↦ (hfx n).le)⟩
    exact ⟨h1, ⟨hne0, hsub0⟩, hseq⟩
  · rintro ⟨h1, ⟨_, hsub0⟩, x, hgx, hlim⟩
    refine ⟨le_antisymm ?_ ?_, fun s hs ↦ ?_⟩
    · have hlim_ereal : Tendsto (fun n ↦ (f (x n) : EReal)) atTop (𝓝 (0 : EReal)) :=
        (continuous_coe_real_ereal.tendsto 0).comp hlim
      exact ge_of_tendsto hlim_ereal
        (Eventually.of_forall fun n ↦ infFg_le (f := f) (g := g) (hgx n))
    · exact le_infFg_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hsub0 hy)
    · obtain ⟨b, hb, hsub⟩ := h1 s hs
      exact (EReal.coe_lt_coe_iff.mpr hb).trans_le (le_infFg_iff.mpr fun y hy ↦
        EReal.coe_le_coe_iff.mpr (hsub hy))

/-- Sufficient semicontinuity and compact-localization criterion for `IsPosDefNonneg (infFg f g)`.
Note that $\{x \mid f(x) = 0\} \ne \emptyset$ and
$\{x \mid f(x) = 0\} \subseteq \{x \mid g(x) = 0\}$ automatically imply $\inf_x g(x) \le 0$. -/
theorem isPosDefNonneg_infFg_of_compact_inter {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_nonneg : ∀ x : E, 0 ≤ f x)
    (hg_usc : UpperSemicontinuous g)
    (hC : ∀ s : ℝ, 0 ≤ s → ∃ C : Set E, C.Nonempty ∧ IsCompact C ∧
      infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x : E | s ≤ g x} ∩ C)))
    (hzero_ne : {x : E | f x = 0}.Nonempty) (hzero_sub : {x : E | f x = 0} ⊆ {x : E | g x = 0}) :
    IsPosDefNonneg (infFg f g) := by
  obtain ⟨z₀, hz₀⟩ := hzero_ne
  have hgz₀ : g z₀ = 0 := hzero_sub hz₀
  have hinf0_le : infFg f g 0 ≤ 0 := by
    have h0le := infFg_le (f := f) (g := g) (s := 0) (x := z₀) (le_of_eq hgz₀.symm)
    simpa only [show f z₀ = 0 from hz₀, EReal.coe_zero] using h0le
  have hattain : ∀ s : ℝ, 0 ≤ s →
      infFg f g s = ⊤ ∨ ∃ x_s : E, s ≤ g x_s ∧ infFg f g s = (f x_s : EReal) := by
    intro s hs
    obtain ⟨C, -, hC_comp, hC_eq⟩ := hC s hs
    by_cases hemp : ({x : E | s ≤ g x} ∩ C).Nonempty
    · right
      have hK : IsCompact ({x : E | s ≤ g x} ∩ C) := hC_comp.inter_left (hg_usc.isClosed_preimage s)
      obtain ⟨x_s, hx_mem, hxmin⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn hemp hK
      refine ⟨x_s, hx_mem.1, ?_⟩
      rw [hC_eq]
      refine le_antisymm (sInf_le ⟨x_s, hx_mem, rfl⟩) (le_sInf ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hxmin hy)
    · left
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hC_eq, hemp, image_empty, sInf_empty]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rcases hattain 0 le_rfl with htop | ⟨x₀, _, hx₀_eq⟩
    · exact absurd (htop ▸ hinf0_le) (not_le_of_gt (EReal.coe_lt_top 0))
    · rw [hx₀_eq]
      exact le_antisymm (hx₀_eq ▸ hinf0_le) (EReal.coe_nonneg.mpr (hf_nonneg x₀))
  · rcases hattain s hs.le with htop | ⟨x_s, hgx_s, hx_eq⟩
    · rw [htop]; exact EReal.coe_lt_top 0
    · rw [hx_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      refine lt_of_le_of_ne (hf_nonneg x_s) fun h0 ↦ ?_
      have hg0 : g x_s = 0 := hzero_sub h0.symm
      linarith

/-- If $f$ is lower semicontinuous, positive definite, and level-bounded and $g$ is upper
semicontinuous and positive definite, then `infFg f g` satisfies `IsPosDefNonneg`. -/
theorem isPosDefNonneg_infFg_of_isLevelBounded {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {f g : E → ℝ} (hf_lsc : LowerSemicontinuous f) (hf_pd : IsPosDef f)
    (hf_lb : IsLevelBounded f) (hg_usc : UpperSemicontinuous g) (hg_pd : IsPosDef g) :
    IsPosDefNonneg (infFg f g) := by
  have hzero_ne : {x : E | f x = 0}.Nonempty := ⟨0, hf_pd.map_zero⟩
  have hzero_sub : {x : E | f x = 0} ⊆ {x : E | g x = 0} := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hf_pd.eq_zero_iff.mp hx, hg_pd.map_zero]
  refine isPosDefNonneg_infFg_of_compact_inter hf_lsc hf_pd.nonneg hg_usc ?_ hzero_ne
    hzero_sub
  intro s _
  by_cases hemp : {x : E | s ≤ g x}.Nonempty
  · obtain ⟨y, hy⟩ := hemp
    refine ⟨{x : E | f x ≤ f y}, ⟨y, by simp⟩, hf_lb.isCompact_sublevel hf_lsc (f y), ?_⟩
    refine le_antisymm ?_ ?_
    · exact le_sInf fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ infFg_le hz.1
    · exact le_infFg_iff.mpr fun z hz ↦ by
        by_cases hfz : f z ≤ f y
        · exact sInf_le ⟨z, ⟨hz, hfz⟩, rfl⟩
        · have hy_inf : sInf ((fun x ↦ (f x : EReal)) '' ({x : E | s ≤ g x} ∩ {x : E | f x ≤ f y}))
              ≤ (f y : EReal) := sInf_le ⟨y, ⟨hy, by simp⟩, rfl⟩
          exact hy_inf.trans (EReal.coe_le_coe_iff.mpr (not_le.mp hfz).le)
  · rw [not_nonempty_iff_eq_empty] at hemp
    refine ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, ?_⟩
    rw [infFg_empty hemp, show {x : E | s ≤ g x} ∩ {0} = ∅ by simp [hemp], image_empty, sInf_empty]

end PositiveDefinite

section Witnesses

private theorem isPosDefNonneg_infFg_norm_sq_witness :
    IsPosDefNonneg (infFg (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) norm) :=
  isPosDefNonneg_infFg_of_isLevelBounded (continuous_norm.pow 2).lowerSemicontinuous
    ⟨fun _ ↦ sq_nonneg _, fun _ ↦ by simp⟩ isLevelBounded_norm_sq
    continuous_norm.upperSemicontinuous isPosDef_norm

private theorem not_isPosDefNonneg_infFg_rational_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
    Continuous f ∧ IsPosDef f ∧ ¬ IsPosDefNonneg (infFg f norm) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
  refine ⟨(continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 4))
      fun x ↦ by positivity,
    ⟨fun x ↦ by positivity, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩⟩, fun hpd ↦ ?_⟩
  · have hnum : ‖x‖ ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right (by positivity)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnum)
  · obtain ⟨b, hb, hsub⟩ := (isPosDefNonneg_infFg_iff f norm).mp hpd |>.1 1 one_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / b) 1)
    let x : EuclideanSpace ℝ (Fin 1) := (N : ℝ) • EuclideanSpace.single 0 1
    have hnorm : ‖x‖ = N := by
      rw [show x = (N : ℝ) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl,
        norm_smul, PiLp.norm_single, Real.norm_natCast, norm_one, mul_one]
    have hN1 : (1 : ℝ) ≤ ‖x‖ := by rw [hnorm]; exact le_trans (le_max_right _ _) hN.le
    have hbx : b ≤ f x := hsub hN1
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have hfx_lt : f x < b := by
      have h1 : f x < 1 / (N : ℝ) ^ 2 := by
        dsimp only [f]; rw [hnorm]
        exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hNpos (by nlinarith [show (1 : ℝ) ≤ N from hnorm ▸ hN1])
      have hlt : 1 / b < (N : ℝ) := (le_max_left (1 / b) 1).trans_lt hN
      have hmul : 1 < b * (N : ℝ) := by
        have := (div_lt_iff₀ hb).mp hlt
        linarith
      have h3 : 1 / (N : ℝ) < b := (div_lt_iff₀ hNpos).mpr hmul
      linarith
    linarith

end Witnesses

end PaperLib.VariationalAnalysis
