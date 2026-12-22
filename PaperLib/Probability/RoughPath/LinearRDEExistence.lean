module

public import PaperLib.Probability.RoughPath.ControlledGluing
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear Rough Differential Equations and Unconditional Global Existence

Solution predicate `RoughPath.IsLinearRDESolution` for Banach-space linear rough differential
equations $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$ ($\alpha > 1/3$), Chasles increment
identities, linearity and subinterval gluing of solutions, the zero-basepoint rough-integral
contraction bound, short-interval Banach contraction, and unconditional global existence on any
compact interval $[a, b]$.

## Main declarations

- `RoughPath.IsLinearRDESolution`: solution predicate $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$
  with initial value $y_0$.
- `RoughPath.isLinearRDESolution_iff_fixedPt`, `RoughPath.IsLinearRDESolution.add`,
  `RoughPath.IsLinearRDESolution.smul`, `RoughPath.IsLinearRDESolution.restrict`,
  `RoughPath.IsLinearRDESolution.glue`: fixed-point formulation, $\mathbb{R}$-linearity,
  subinterval restriction, and binary gluing.
- `RoughPath.shortRoughIntegralConst`,
  `RoughPath.norm_roughIntegralControlled_le_of_basepoint_zero`: zero-basepoint rough-integral
  contraction estimate.
- `RoughPath.roughTaylorControlledPath`, `RoughPath.picardFiber`, `RoughPath.linearRDEPicard`,
  `RoughPath.exists_isLinearRDESolution_of_short`, `RoughPath.exists_isLinearRDESolution`:
  short-interval Picard contraction and unconditional global existence.

## References

* Francesco Cellarosi, Zachary Selk, *Rough Paths above Weierstrass Functions*, arXiv:2304.11646
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped NNReal
namespace RoughPath
universe u v w x

/-! ### Linear rough differential equation solution predicate, algebra, and gluing -/

section LinearRDESolutionDefs
variable {V : Type u} {W : Type v} {E : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} {a b : ℝ}

/-- Solution predicate for $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$ with $Y(a) = y_0$. -/
def IsLinearRDESolution (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)) (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E)
    (Y : ControlledPath α a b hab X.val.1 E) : Prop :=
  Y.deriv = (fun t ↦ L (Y.path t)) ∧ ∀ t : Set.Icc a b,
    Y.path t = y₀ + roughIntegral hab X Λ (Y.mapCLM L) (controlledBasepoint hab, t)

/-- Definitional expansion of `RoughPath.IsLinearRDESolution`. -/
theorem isLinearRDESolution_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)) (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E)
    (Y : ControlledPath α a b hab X.val.1 E) :
    IsLinearRDESolution hab X Λ L y₀ Y = (Y.deriv = (fun t ↦ L (Y.path t)) ∧ ∀ t : Set.Icc a b,
      Y.path t = y₀ + roughIntegral hab X Λ (Y.mapCLM L) (controlledBasepoint hab, t)) := rfl
section BasicAPI
variable {hab : a ≤ b} {X : HolderRoughPath B α (Set.Icc a b)}
  {Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)} {L : E →L[ℝ] (V →L[ℝ] E)} {y₀ : E}
  {Y : ControlledPath α a b hab X.val.1 E}
/-- Equational characterization of `RoughPath.IsLinearRDESolution`. -/
@[simp, grind =] theorem isLinearRDESolution_iff :
    IsLinearRDESolution hab X Λ L y₀ Y ↔ Y.deriv = (fun t ↦ L (Y.path t)) ∧ ∀ t : Set.Icc a b,
      Y.path t = y₀ + roughIntegral hab X Λ (Y.mapCLM L) (controlledBasepoint hab, t) := Iff.rfl

/-- Pointwise Gubinelli-derivative identity $Y'(t) = L(Y(t))$ for a linear RDE solution. -/
theorem IsLinearRDESolution.deriv_apply (hY : IsLinearRDESolution hab X Λ L y₀ Y)
    (t : Set.Icc a b) : Y.deriv t = L (Y.path t) := congrFun hY.1 t

/-- Every solution of `RoughPath.IsLinearRDESolution` attains $Y(a) = y_0$ at the basepoint. -/
theorem IsLinearRDESolution.path_basepoint (hY : IsLinearRDESolution hab X Λ L y₀ Y) :
    Y.path (controlledBasepoint hab) = y₀ := by
  rw [hY.2 (controlledBasepoint hab), roughIntegral_self, add_zero]

/-- Initial Gubinelli derivative $Y'(a) = L(y_0)$ for a solution of `IsLinearRDESolution`. -/
theorem IsLinearRDESolution.deriv_basepoint (hY : IsLinearRDESolution hab X Λ L y₀ Y) :
    Y.deriv (controlledBasepoint hab) = L y₀ := by rw [hY.deriv_apply, hY.path_basepoint]
end BasicAPI
section BaseCases
variable (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
  (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
/-- Base case $L = 0$: the constant controlled path $(t \mapsto y_0, 0)$ solves the RDE. -/
theorem isLinearRDESolution_zero_clm (y₀ : E) :
    IsLinearRDESolution hab X Λ 0 y₀ (ControlledPath.const hab X.val.1 y₀) :=
  ⟨by ext; simp, fun _ ↦ by
    rw [ControlledPath.mapCLM_zero_right, roughIntegral_zero, Pi.zero_apply, add_zero]; rfl⟩

/-- Base case $y_0 = 0$: the zero controlled path solves the linear RDE. -/
theorem isLinearRDESolution_zero (L : E →L[ℝ] (V →L[ℝ] E)) : IsLinearRDESolution hab X Λ L 0 0 :=
  ⟨by ext; simp, fun _ ↦ by
    rw [ControlledPath.mapCLM_zero, roughIntegral_zero, Pi.zero_apply, add_zero]; rfl⟩

/-- Nontrivial negative witness: when $E$ is nontrivial, some controlled path fails the RDE. -/
theorem exists_not_isLinearRDESolution [Nontrivial E] (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E) :
    ∃ Y : ControlledPath α a b hab X.val.1 E, ¬ IsLinearRDESolution hab X Λ L y₀ Y :=
  let ⟨e, he⟩ := exists_ne y₀; ⟨ControlledPath.const hab X.val.1 e, fun h ↦ he h.path_basepoint⟩
end BaseCases

section CompleteAlgebra
variable [CompleteSpace E]
/-- Fixed-point form of `RoughPath.IsLinearRDESolution` via `roughIntegralControlled`. -/
theorem isLinearRDESolution_iff_fixedPt {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E) (Y : ControlledPath α a b hab X.val.1 E) :
    IsLinearRDESolution hab X Λ L y₀ Y ↔ ControlledPath.const hab X.val.1 y₀ +
        roughIntegralControlled hab X Λ hΛ hα (Y.mapCLM L) = Y := by
  rw [ControlledPath.ext_iff, isLinearRDESolution_iff, and_comm]; refine and_congr ?_ ?_
  · simp only [funext_iff, ControlledPath.path_add, ControlledPath.const_path,
      roughIntegralControlled_path, roughIntegralPath_apply, Pi.add_apply]
    exact forall_congr' fun _ ↦ eq_comm
  · simp only [funext_iff, ControlledPath.deriv_add, ControlledPath.const_deriv,
      roughIntegralControlled_deriv, ControlledPath.mapCLM_path, zero_add]
    exact forall_congr' fun _ ↦ eq_comm
section AlgOps
variable {hab : a ≤ b} {X : HolderRoughPath B α (Set.Icc a b)}
  {Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)} {L : E →L[ℝ] (V →L[ℝ] E)}
/-- Chasles increment identity $Y(t) - Y(s) = \int_s^t L(Y)\,\mathrm{d}\mathbf{X}$. -/
theorem IsLinearRDESolution.path_sub_eq_roughIntegral {y₀ : E}
    {Y : ControlledPath α a b hab X.val.1 E} (hY : IsLinearRDESolution hab X Λ L y₀ Y)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (s t : Set.Icc a b) : Y.path t - Y.path s = roughIntegral hab X Λ (Y.mapCLM L) (s, t) := by
  rw [hY.2 t, hY.2 s,
    roughIntegral_add_chasles X Λ hΛ hα (Y.mapCLM L) (controlledBasepoint hab) s t]; abel

/-- Additivity of `RoughPath.IsLinearRDESolution` in $(y_0, Y)$ when $1/3 < \alpha$. -/
theorem IsLinearRDESolution.add {y₁ y₂ : E} {Y₁ Y₂ : ControlledPath α a b hab X.val.1 E}
    (h₁ : IsLinearRDESolution hab X Λ L y₁ Y₁)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (h₂ : IsLinearRDESolution hab X Λ L y₂ Y₂) :
    IsLinearRDESolution hab X Λ L (y₁ + y₂) (Y₁ + Y₂) :=
  ⟨by ext t; simp [h₁.deriv_apply t, h₂.deriv_apply t], fun t ↦ by
    rw [ControlledPath.path_add, Pi.add_apply, h₁.2 t, h₂.2 t, ControlledPath.mapCLM_add,
      roughIntegral_add X Λ hΛ hα]; abel⟩

/-- Real scalar linearity of `RoughPath.IsLinearRDESolution` in $(y_0, Y)$ when $1/3 < \alpha$. -/
theorem IsLinearRDESolution.smul {y₀ : E} {Y : ControlledPath α a b hab X.val.1 E}
    (hY : IsLinearRDESolution hab X Λ L y₀ Y)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (c : ℝ) : IsLinearRDESolution hab X Λ L (c • y₀) (c • Y) :=
  ⟨by ext t; simp [hY.deriv_apply t], fun t ↦ by
    rw [ControlledPath.path_smul, Pi.smul_apply, hY.2 t, ControlledPath.mapCLM_smul,
      roughIntegral_smul X Λ hΛ hα, smul_add]⟩

/-- Negation linearity of `RoughPath.IsLinearRDESolution` in $(y_0, Y)$ when $1/3 < \alpha$. -/
theorem IsLinearRDESolution.neg {y₀ : E} {Y : ControlledPath α a b hab X.val.1 E}
    (hY : IsLinearRDESolution hab X Λ L y₀ Y)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ)) :
    IsLinearRDESolution hab X Λ L (-y₀) (-Y) := by simpa using hY.smul hΛ hα (-1 : ℝ)

/-- Subtraction linearity of `RoughPath.IsLinearRDESolution` in $(y_0, Y)$ when $1/3 < \alpha$. -/
theorem IsLinearRDESolution.sub {y₁ y₂ : E} {Y₁ Y₂ : ControlledPath α a b hab X.val.1 E}
    (h₁ : IsLinearRDESolution hab X Λ L y₁ Y₁)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (h₂ : IsLinearRDESolution hab X Λ L y₂ Y₂) :
    IsLinearRDESolution hab X Λ L (y₁ - y₂) (Y₁ - Y₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add hΛ hα (h₂.neg hΛ hα)

/-- Subinterval restriction of a solution of `RoughPath.IsLinearRDESolution` to $[u, v]$. -/
theorem IsLinearRDESolution.restrict {y₀ : E} {Y : ControlledPath α a b hab X.val.1 E}
    (hY : IsLinearRDESolution hab X Λ L y₀ Y) {u v : ℝ} (au : a ≤ u) (huv : u ≤ v) (vb : v ≤ b)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ)) :
    IsLinearRDESolution huv (X.restrict au vb) Λ L
      (Y.path ⟨u, au, huv.trans vb⟩) (Y.restrict au huv vb) := by
  refine ⟨by ext t; simp [hY.deriv_apply], fun t ↦ ?_⟩
  let u' : Set.Icc a b := ⟨u, au, huv.trans vb⟩
  have h1 := roughIntegral_restrict au huv vb X Λ (Y.mapCLM L) (controlledBasepoint huv) t
  exact (add_sub_cancel (Y.path u') (Y.path (iccIncl au vb t))).symm.trans
    ((congrArg (Y.path u' + ·) (hY.path_sub_eq_roughIntegral hΛ hα u' (iccIncl au vb t))).trans
      (congrArg (Y.path u' + ·) h1.symm))

/-- Binary gluing of linear RDE solutions across $[a, c]$ and $[c, b]$ when $Y_1(c) = y_c$. -/
theorem IsLinearRDESolution.glue {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    {y₀ yc : E} {Y₁ : ControlledPath α a c hac (X.restrict le_rfl hcb).val.1 E}
    {Y₂ : ControlledPath α c b hcb (X.restrict hac le_rfl).val.1 E}
    (h₁ : IsLinearRDESolution hac (X.restrict le_rfl hcb) Λ L y₀ Y₁)
    (h₂ : IsLinearRDESolution hcb (X.restrict hac le_rfl) Λ L yc Y₂)
    (hyc : Y₁.path ⟨c, hac, le_rfl⟩ = yc) :
    ∃ Y : ControlledPath α a b hab X.val.1 E,
      (∀ (t : Set.Icc a b) (ht : (t : ℝ) ≤ c), Y.path t = Y₁.path ⟨t.val, t.property.1, ht⟩) ∧
      (∀ (t : Set.Icc a b) (ht : c ≤ (t : ℝ)), Y.path t = Y₂.path ⟨t.val, ht, t.property.2⟩) ∧
      IsLinearRDESolution hab X Λ L y₀ Y := by
  have hpath : Y₁.path ⟨c, hac, le_rfl⟩ = Y₂.path ⟨c, le_rfl, hcb⟩ :=
    hyc.trans h₂.path_basepoint.symm
  have hderiv : Y₁.deriv ⟨c, hac, le_rfl⟩ = Y₂.deriv ⟨c, le_rfl, hcb⟩ := by
    rw [h₁.deriv_apply, h₂.deriv_apply, hpath]
  have hadd := X.property.fst_add
  let Y := ControlledPath.glue (hab := hab) hac hcb hadd Y₁ Y₂ hpath hderiv
  have hres1 : (Y.mapCLM L).restrict le_rfl hac hcb = Y₁.mapCLM L := by
    rw [← ControlledPath.mapCLM_restrict,
      ControlledPath.restrict_glue_left hac hcb hadd Y₁ Y₂ hpath hderiv]; rfl
  have hres2 : (Y.mapCLM L).restrict hac hcb le_rfl = Y₂.mapCLM L := by
    rw [← ControlledPath.mapCLM_restrict,
      ControlledPath.restrict_glue_right hac hcb hadd Y₁ Y₂ hpath hderiv]; rfl
  have hleft : ∀ s : Set.Icc a c,
      roughIntegral hab X Λ (Y.mapCLM L) (controlledBasepoint hab, iccIncl le_rfl hcb s) =
        roughIntegral hac (X.restrict le_rfl hcb) Λ (Y₁.mapCLM L) (controlledBasepoint hac, s) :=
    fun s ↦ by
      have hr := roughIntegral_restrict le_rfl hac hcb X Λ (Y.mapCLM L) (controlledBasepoint hac) s
      rw [hres1] at hr; exact hr.symm
  refine ⟨Y, ControlledPath.glue_path_of_le hac hcb hadd Y₁ Y₂ hpath hderiv,
    ControlledPath.glue_path_of_ge hac hcb hadd Y₁ Y₂ hpath hderiv,
    ⟨funext fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · rcases le_total (t : ℝ) c with ht | ht
    · rw [ControlledPath.glue_deriv_of_le hac hcb hadd Y₁ Y₂ hpath hderiv t ht,
        ControlledPath.glue_path_of_le hac hcb hadd Y₁ Y₂ hpath hderiv t ht]; exact h₁.deriv_apply _
    · rw [ControlledPath.glue_deriv_of_ge hac hcb hadd Y₁ Y₂ hpath hderiv t ht,
        ControlledPath.glue_path_of_ge hac hcb hadd Y₁ Y₂ hpath hderiv t ht]; exact h₂.deriv_apply _
  · rcases le_total (t : ℝ) c with ht | ht
    · exact (ControlledPath.glue_path_of_le hac hcb hadd Y₁ Y₂ hpath hderiv t ht).trans
        ((h₁.2 ⟨t.val, t.property.1, ht⟩).trans (congrArg (y₀ +
            ·) (hleft ⟨t.val, t.property.1, ht⟩).symm))
    · let c' : Set.Icc a b := ⟨c, hac, hcb⟩; let c₁ : Set.Icc a c := ⟨c, hac, le_rfl⟩
      let t₂ : Set.Icc c b := ⟨t.val, ht, t.property.2⟩
      have hr2 :=
        roughIntegral_restrict hac hcb le_rfl X Λ (Y.mapCLM L) (controlledBasepoint hcb) t₂
      rw [hres2] at hr2
      refine (ControlledPath.glue_path_of_ge hac hcb hadd Y₁ Y₂ hpath hderiv t ht).trans ?_
      change Y₂.path t₂ = _; rw [h₂.2 t₂, ← hyc, h₁.2 c₁, ← hleft c₁, hr2]
      exact (add_assoc _ _ _).trans (congrArg (y₀ + ·)
        (roughIntegral_add_chasles X Λ hΛ hα (Y.mapCLM L) (controlledBasepoint hab) c' t).symm)
end AlgOps
end CompleteAlgebra
end LinearRDESolutionDefs

/-! ### Short-interval Banach contraction and unconditional global existence -/

section GlobalExistence
variable {V : Type u} {W : Type v} {E : Type w} {F : Type x}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} {a b : ℝ}

/-- Short-interval rough integral norm constant (free of $+ 1$ as $b - a \to 0$). -/
noncomputable def shortRoughIntegralConst (α : ℝ≥0) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) : ℝ :=
  (1 + ‖X.val.1‖) +
    (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) + ‖Λ‖ * ‖X.val.2‖

/-- Definitional expansion of `RoughPath.shortRoughIntegralConst`. -/
theorem shortRoughIntegralConst_def (α : ℝ≥0) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :
    shortRoughIntegralConst α X Λ = (1 + ‖X.val.1‖) +
      (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) *
        (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) + ‖Λ‖ * ‖X.val.2‖ := rfl

/-- When $1/3 < \alpha$, `shortRoughIntegralConst α X Λ` is at least $1$. -/
theorem one_le_shortRoughIntegralConst (hα : (1 / 3 : ℝ) < (α : ℝ))
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :
    1 ≤ shortRoughIntegralConst α X Λ := by
  have : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have : 0 ≤ (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) +
      ‖Λ‖ * ‖X.val.2‖ := by positivity
  rw [shortRoughIntegralConst_def]; linarith [norm_nonneg X.val.1]

/-- Restriction does not increase `RoughPath.shortRoughIntegralConst` ($1/3 < \alpha$). -/
theorem shortRoughIntegralConst_restrict_le {u v : ℝ} (au : a ≤ u) (vb : v ≤ b)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :
    shortRoughIntegralConst α (X.restrict au vb) Λ ≤ shortRoughIntegralConst α X Λ := by
  have : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hc : 0 ≤ 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1 := by positivity
  have h1 := X.val.1.norm_restrictIcc_le au vb; have h2 := X.val.2.norm_restrictIcc_le au vb
  rw [shortRoughIntegralConst_def, shortRoughIntegralConst_def, HolderRoughPath.fst_restrict,
    HolderRoughPath.snd_restrict]; gcongr

private lemma norm_contraction_le {Φ : V →L[ℝ] V →L[ℝ] F} {w : W}
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :
    let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
    let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    ‖Λ Φ w‖ ≤ ‖Λ‖ * ‖Φ‖ * ‖w‖ := by
  let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (W →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (W →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  exact ((Λ Φ).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm Λ Φ) (norm_nonneg w))

private lemma rpow_three_le_diam_mul_two (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (s t : Set.Icc a b) :
    dist s t ^ (3 * (α : ℝ)) ≤ (b - a) ^ (α : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
  have hne : (α : ℝ) + ((2 * α : ℝ≥0) : ℝ) ≠ 0 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith
  rw [show 3 * (α : ℝ) = (α : ℝ) + ((2 * α : ℝ≥0) : ℝ) by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; ring, Real.rpow_add' dist_nonneg hne]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg ((Subtype.dist_eq s t).trans_le
    ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) s.property t.property).trans_eq
      (Real.diam_Icc hab))) α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)

/-- Zero-basepoint rough integral contraction bound: when $W(a) = 0$ and $W'(a) = 0$,
$\|\int_a^\bullet W\,\mathrm{d}\mathbf{X}\| \le C_{\mathrm{short}}\,(b - a)^\alpha\,\|W\|$. -/
theorem norm_roughIntegralControlled_le_of_basepoint_zero [CompleteSpace F] (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (hpath0 : Y.path (controlledBasepoint hab) = 0)
    (hderiv0 : Y.deriv (controlledBasepoint hab) = 0) :
    ‖roughIntegralControlled hab X Λ hΛ hα Y‖ ≤
      shortRoughIntegralConst α X Λ * (b - a) ^ (α : ℝ) * ‖Y‖ := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let t₀ := controlledBasepoint hab; have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let Csew : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1
  have hCsew : 0 ≤ Csew := by positivity
  let Z := roughIntegralControlled hab X Λ hΛ hα Y
  have hY_inc : ‖Y.derivIncrement‖ ≤ ‖Y‖ := by
    rw [ControlledPath.norm_def]
    linarith [norm_nonneg (Y.path t₀), norm_nonneg (Y.deriv t₀), norm_nonneg Y.remainder]
  have hY_rem : ‖Y.remainder‖ ≤ ‖Y‖ := by
    rw [ControlledPath.norm_def]
    linarith [norm_nonneg (Y.path t₀), norm_nonneg (Y.deriv t₀), norm_nonneg Y.derivIncrement]
  let Cinc : ℝ := (1 + ‖X.val.1‖) * (b - a) ^ (α : ℝ) * ‖Y‖
  have hZ_inc : ‖Z.derivIncrement‖ ≤ Cinc :=
    TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨Cinc, by positivity⟩) fun s t ↦ by
      have hd : |(t : ℝ) - s| = dist s t := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      have hb := Y.norm_path_sub_le s t; rw [hderiv0, norm_zero, zero_add, hd] at hb
      rw [ControlledPath.derivIncrement_apply, roughIntegralControlled_deriv]
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have h1 := mul_le_mul_of_nonneg_right
        (show ‖Y.derivIncrement‖ * ‖X.val.1‖ + ‖Y.remainder‖ ≤ (1 + ‖X.val.1‖) * ‖Y‖ by
          linarith [mul_le_mul_of_nonneg_right hY_inc (norm_nonneg X.val.1)])
        (Real.rpow_nonneg hba (α : ℝ))
      change _ ≤ Cinc; dsimp [Cinc]; linarith
  let Crem : ℝ := (Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) + ‖Λ‖ * ‖X.val.2‖) * (b - a) ^ (α : ℝ) * ‖Y‖
  have hK_le : roughCoboundaryConst X Λ Y ≤ (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * ‖Y‖ := by
    rw [roughCoboundaryConst_def]; linarith [mul_le_mul_of_nonneg_right hY_rem
        (norm_nonneg X.val.1),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_inc (norm_nonneg Λ))
        (norm_nonneg X.val.2)]
  have hZ_rem : ‖Z.remainder‖ ≤ Crem :=
    TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨Crem, by positivity⟩) fun s t ↦ by
      have hd : |(t : ℝ) - s| = dist s t := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      have hrem_eq : Z.remainder (s, t) =
          (roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t))
          - Λ (Y.deriv s) (X.val.2 (s, t))) + Λ (Y.deriv s) (X.val.2 (s, t)) := by
        rw [ControlledPath.remainder_apply, roughIntegralControlled_path,
          roughIntegralControlled_deriv, roughIntegralPath_apply, roughIntegralPath_apply,
          roughIntegral_add_chasles X Λ hΛ hα Y t₀ s t]; abel
      have h3 := norm_roughIntegral_sub_le X Λ hΛ hα Y s t; rw [hd] at h3
      have hb1 := (h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK_le hCsew)
        (rpow_three_le_diam_mul_two hab hα s t) (Real.rpow_nonneg dist_nonneg _)
        (by positivity))).trans_eq (show _ = Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) *
          (b - a) ^ (α : ℝ) * ‖Y‖ * dist s t ^ ((2 * α : ℝ≥0) : ℝ) by ring)
      have hYs : ‖Y.deriv s‖ ≤ ‖Y‖ * (b - a) ^ (α : ℝ) := by
        have h := Y.norm_deriv_apply_le s; rw [hderiv0, norm_zero, zero_add] at h
        exact h.trans (mul_le_mul_of_nonneg_right hY_inc (Real.rpow_nonneg hba _))
      have hb2 := ((norm_contraction_le Λ).trans (mul_le_mul (mul_le_mul_of_nonneg_left hYs
        (norm_nonneg Λ)) (X.val.2.norm_apply_le s t) (norm_nonneg _) (by positivity))).trans_eq
        (show _ = ‖Λ‖ * ‖X.val.2‖ * (b - a) ^ (α : ℝ) * ‖Y‖ *
          dist s t ^ ((2 * α : ℝ≥0) : ℝ) by ring)
      rw [hrem_eq]; exact ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq
        (show _ = Crem * dist s t ^ ((2 * α : ℝ≥0) : ℝ) by dsimp [Crem]; ring)
  rw [ControlledPath.norm_def, roughIntegralControlled_path, roughIntegralPath_apply,
    roughIntegral_self, norm_zero, roughIntegralControlled_deriv, hpath0, norm_zero, zero_add,
    zero_add]
  exact (add_le_add hZ_inc hZ_rem).trans_eq
    (by dsimp [shortRoughIntegralConst, Cinc, Crem, Csew]; ring)

section RoughTaylorFiber
variable (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b)) (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E)

/-- Rough Taylor controlled path $t \mapsto (y_0 + L(y_0)(X(a, t)), L(y_0))$. -/
def roughTaylorControlledPath : ControlledPath α a b hab X.val.1 E :=
  ControlledPath.ofIsControlledPath (fun t ↦ y₀ + L y₀ (X.val.1 (controlledBasepoint hab, t)))
    (fun _ ↦ L y₀) ⟨by simp only [sub_self]; exact memTwoParamHolder_zero α, by
      have h0 : controlledRemainder (X.val.1 : Set.Icc a b × Set.Icc a b → V)
          (fun t ↦ y₀ + L y₀ (X.val.1 (controlledBasepoint hab, t))) (fun _ ↦ L y₀) = 0 := by
        ext ⟨s, t⟩; rw [controlledRemainder_apply, Pi.zero_apply]
        have hfst := X.property.fst_add (controlledBasepoint hab) s t
        dsimp only at hfst ⊢; rw [hfst, map_add]; abel
      rw [h0]; exact memTwoParamHolder_zero (2 * α)⟩

/-- Definitional expansion of `RoughPath.roughTaylorControlledPath`. -/
theorem roughTaylorControlledPath_def :
    roughTaylorControlledPath hab X L y₀ = ControlledPath.ofIsControlledPath
      (fun t ↦ y₀ + L y₀ (X.val.1 (controlledBasepoint hab, t))) (fun _ ↦ L y₀)
      (roughTaylorControlledPath hab X L y₀).isControlledPath := rfl

/-- Underlying trajectory of `RoughPath.roughTaylorControlledPath`. -/
@[simp, grind =] theorem roughTaylorControlledPath_path :
    (roughTaylorControlledPath hab X L y₀).path =
      fun t ↦ y₀ + L y₀ (X.val.1 (controlledBasepoint hab, t)) := rfl

/-- Basepoint trajectory evaluation of `RoughPath.roughTaylorControlledPath`. -/
@[simp, grind =] theorem roughTaylorControlledPath_path_basepoint :
    (roughTaylorControlledPath hab X L y₀).path (controlledBasepoint hab) = y₀ := by
  have h0 : X.val.1 (controlledBasepoint hab, controlledBasepoint hab) = 0 :=
    congrArg Prod.fst (X.property.diag_eq_zero (controlledBasepoint hab))
  rw [roughTaylorControlledPath_path]; dsimp only; rw [h0, map_zero, add_zero]

/-- Constant Gubinelli derivative of `RoughPath.roughTaylorControlledPath`. -/
@[simp, grind =] theorem roughTaylorControlledPath_deriv :
    (roughTaylorControlledPath hab X L y₀).deriv = fun _ ↦ L y₀ := rfl

/-- Vanishing derivative increment of `RoughPath.roughTaylorControlledPath`. -/
@[simp, grind =] theorem derivIncrement_roughTaylorControlledPath :
    (roughTaylorControlledPath hab X L y₀).derivIncrement = 0 := by
  ext st v; simp [ControlledPath.derivIncrement_apply]

/-- Vanishing controlled Taylor remainder of `RoughPath.roughTaylorControlledPath`. -/
@[simp, grind =] theorem remainder_roughTaylorControlledPath :
    (roughTaylorControlledPath hab X L y₀).remainder = 0 := by
  ext ⟨s, t⟩; rw [ControlledPath.remainder_apply, TwoParamHolderSpace.zero_apply,
    roughTaylorControlledPath_path, roughTaylorControlledPath_deriv]
  have hfst := X.property.fst_add (controlledBasepoint hab) s t
  dsimp only at hfst ⊢; rw [hfst, map_add]; abel

/-- Norm bound $\|Y_{\mathrm{aff}}\| \le (1 + \|L\|)\|y_0\|$ for `roughTaylorControlledPath`. -/
theorem norm_roughTaylorControlledPath_le :
    ‖roughTaylorControlledPath hab X L y₀‖ ≤ (1 + ‖L‖) * ‖y₀‖ := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  rw [ControlledPath.norm_def, roughTaylorControlledPath_path_basepoint,
    roughTaylorControlledPath_deriv, derivIncrement_roughTaylorControlledPath,
    remainder_roughTaylorControlledPath]
  simp only [norm_zero, add_zero]; linarith [L.le_opNorm y₀]

/-- Closed affine fiber $\mathcal{S}(y_0) = \{Y \mid Y(a) = y_0 \land Y'(a) = L(y_0)\}$. -/
def picardFiber : Set (ControlledPath α a b hab X.val.1 E) :=
  {Y | Y.path (controlledBasepoint hab) = y₀ ∧ Y.deriv (controlledBasepoint hab) = L y₀}

/-- Definitional expansion of `RoughPath.picardFiber`. -/
theorem picardFiber_def :
    picardFiber hab X L y₀ =
      {Y | Y.path (controlledBasepoint hab) = y₀ ∧ Y.deriv (controlledBasepoint hab) = L y₀} :=
  rfl

/-- Closedness of `RoughPath.picardFiber` in `ControlledPath`. -/
theorem isClosed_picardFiber : IsClosed (picardFiber hab X L y₀) := by
  let t₀ := controlledBasepoint hab
  refine (isClosed_eq ((LipschitzWith.of_dist_le_mul (K := 1) fun Y₁ Y₂ ↦ ?_).continuous)
    continuous_const).inter (isClosed_eq
      ((LipschitzWith.of_dist_le_mul (K := 1) fun Y₁ Y₂ ↦ ?_).continuous) continuous_const)
  · rw [dist_eq_norm, dist_eq_norm, ControlledPath.norm_def, NNReal.coe_one, one_mul,
      ← Pi.sub_apply, ← ControlledPath.path_sub]
    linarith [norm_nonneg ((Y₁ - Y₂).deriv t₀), norm_nonneg (Y₁ - Y₂).derivIncrement,
      norm_nonneg (Y₁ - Y₂).remainder]
  · rw [dist_eq_norm, dist_eq_norm, ControlledPath.norm_def, NNReal.coe_one, one_mul,
      ← Pi.sub_apply, ← ControlledPath.deriv_sub]
    linarith [norm_nonneg ((Y₁ - Y₂).path t₀), norm_nonneg (Y₁ - Y₂).derivIncrement,
      norm_nonneg (Y₁ - Y₂).remainder]
end RoughTaylorFiber

/-- Membership characterization of `RoughPath.picardFiber`. -/
@[simp, grind =] theorem mem_picardFiber_iff {hab : a ≤ b} {X : HolderRoughPath B α (Set.Icc a b)}
    {L : E →L[ℝ] (V →L[ℝ] E)} {y₀ : E} {Y : ControlledPath α a b hab X.val.1 E} :
    Y ∈ picardFiber hab X L y₀ ↔
      Y.path (controlledBasepoint hab) = y₀ ∧ Y.deriv (controlledBasepoint hab) = L y₀ := Iff.rfl

private lemma exists_uniform_subdivision_step (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ)) (M : ℝ) :
    ∃ m : ℕ, ((b - a) / ((m + 1 : ℕ) : ℝ)) ≤ 1 ∧
      M * ((b - a) / ((m + 1 : ℕ) : ℝ)) ^ (α : ℝ) ≤ 1 / 2 := by
  have hα_pos : 0 < (α : ℝ) := by linarith
  let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := min 1 ((1 / (2 * M')) ^ ((α : ℝ)⁻¹))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hstep_le : (b - a) / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm1_pos]; have := (div_lt_iff₀ hδ_pos).mp hm
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hstep_nn : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) hm1_pos.le
  refine ⟨m, hstep_le.trans (min_le_left _ _), ?_⟩
  have hrpow : ((b - a) / ((m + 1 : ℕ) : ℝ)) ^ (α : ℝ) ≤ 1 / (2 * M') :=
    (Real.rpow_le_rpow hstep_nn (hstep_le.trans (min_le_right _ _)) hα_pos.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
  exact (mul_le_mul (show M ≤ M' from le_max_left M 1) hrpow (Real.rpow_nonneg hstep_nn _)
    hM'_pos.le).trans_eq (by field_simp [hM'_pos.ne'])

private noncomputable def uniformGrid (a b : ℝ) (m k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ))

private lemma le_uniformGrid {a b : ℝ} (hab : a ≤ b) (m k : ℕ) : a ≤ uniformGrid a b m k := by
  have : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  dsimp [uniformGrid]; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma uniformGrid_le {a b : ℝ} (hab : a ≤ b) {m k : ℕ} (hk : k ≤ m + 1) :
    uniformGrid a b m k ≤ b := by
  have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast hk)
    (div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))
  rw [mul_div_cancel₀ _ (by positivity)] at h1; dsimp [uniformGrid]; linarith

private lemma uniformGrid_succ_sub (a b : ℝ) (m k : ℕ) :
    uniformGrid a b m (k + 1) - uniformGrid a b m k = (b - a) / ((m + 1 : ℕ) : ℝ) := by
  dsimp [uniformGrid]; push_cast; ring

private lemma uniformGrid_mono {a b : ℝ} (hab : a ≤ b) (m k : ℕ) :
    uniformGrid a b m k ≤ uniformGrid a b m (k + 1) := by
  have : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  linarith [uniformGrid_succ_sub a b m k]

private lemma uniformGrid_last (a b : ℝ) (m : ℕ) : uniformGrid a b m (m + 1) = b := by
  dsimp [uniformGrid]; rw [mul_div_cancel₀ _ (by positivity)]; ring

private lemma sub_uniformGrid_last (a b : ℝ) (m : ℕ) :
    b - uniformGrid a b m m = (b - a) / ((m + 1 : ℕ) : ℝ) := by
  have h := uniformGrid_succ_sub a b m m
  rwa [uniformGrid_last] at h

section PicardAndGlobal
variable [CompleteSpace E] (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
  (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
  (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v)
  (hα : (1 / 3 : ℝ) < (α : ℝ)) (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E)
include hΛ hα

/-- Affine Picard operator $\mathcal{P}_{y_0}(Y) = (y_0, 0) + \int_a^\bullet L_* Y\,
\mathrm{d}\mathbf{X}$ on $\mathscr{D}_X^{2\alpha}([a, b], E)$ ($1/3 < \alpha$). -/
noncomputable def linearRDEPicard (Y : ControlledPath α a b hab X.val.1 E) :
    ControlledPath α a b hab X.val.1 E :=
  ControlledPath.const hab X.val.1 y₀ + roughIntegralControlled hab X Λ hΛ hα (Y.mapCLM L)

/-- Definitional expansion of `RoughPath.linearRDEPicard`. -/
theorem linearRDEPicard_def (Y : ControlledPath α a b hab X.val.1 E) :
    linearRDEPicard hab X Λ hΛ hα L y₀ Y =
      ControlledPath.const hab X.val.1 y₀ + roughIntegralControlled hab X Λ hΛ hα (Y.mapCLM L) :=
  rfl

/-- `RoughPath.linearRDEPicard` preserves `RoughPath.picardFiber`. -/
theorem mapsTo_linearRDEPicard_picardFiber :
    Set.MapsTo (linearRDEPicard hab X Λ hΛ hα L y₀)
      (picardFiber hab X L y₀) (picardFiber hab X L y₀) := fun Y hY ↦
  ⟨by rw [linearRDEPicard, ControlledPath.path_add, Pi.add_apply, ControlledPath.const_path,
        roughIntegralControlled_path, roughIntegralPath_apply, roughIntegral_self, add_zero],
    by simp [linearRDEPicard, hY.1]⟩

/-- Short-interval contraction: when $\|L\|\,C_{\mathrm{short}}\,(b - a)^\alpha \le 1/2$,
`linearRDEPicard` on `picardFiber` is a $1/2$-contraction. -/
theorem contractingWith_linearRDEPicard
    (hshort : ‖L‖ * shortRoughIntegralConst α X Λ * (b - a) ^ (α : ℝ) ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((mapsTo_linearRDEPicard_picardFiber hab X Λ hΛ hα L y₀).restrict
        (linearRDEPicard hab X Λ hΛ hα L y₀)
        (picardFiber hab X L y₀) (picardFiber hab X L y₀)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨Y₁, h₁⟩ ⟨Y₂, h₂⟩ ↦ ?_⟩
  change dist (linearRDEPicard hab X Λ hΛ hα L y₀ Y₁) (linearRDEPicard hab X Λ hΛ hα L y₀ Y₂) ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist Y₁ Y₂
  rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
    show linearRDEPicard hab X Λ hΛ hα L y₀ Y₁ - linearRDEPicard hab X Λ hΛ hα L y₀ Y₂ =
      roughIntegralControlled hab X Λ hΛ hα ((Y₁ - Y₂).mapCLM L) by
        rw [linearRDEPicard, linearRDEPicard, add_sub_add_left_eq_sub,
          ← roughIntegralLinearMap_apply, ← roughIntegralLinearMap_apply, ← map_sub,
          ControlledPath.mapCLM_sub, roughIntegralLinearMap_apply]]
  exact ((norm_roughIntegralControlled_le_of_basepoint_zero hab X Λ hΛ hα _ (by simp [h₁.1, h₂.1])
    (by simp [h₁.2, h₂.2])).trans (mul_le_mul_of_nonneg_left ((Y₁ - Y₂).norm_mapCLM_le L)
      (mul_nonneg (zero_le_one.trans (one_le_shortRoughIntegralConst hα X Λ))
        (Real.rpow_nonneg (sub_nonneg.mpr hab) _)))).trans
    ((mul_le_mul_of_nonneg_right hshort (norm_nonneg _)).trans_eq' (by ring))

/-- Short-interval existence of a solution of `RoughPath.IsLinearRDESolution`. -/
theorem exists_isLinearRDESolution_of_short
    (hshort : ‖L‖ * shortRoughIntegralConst α X Λ * (b - a) ^ (α : ℝ) ≤ 1 / 2) :
    ∃ Y : ControlledPath α a b hab X.val.1 E, IsLinearRDESolution hab X Λ L y₀ Y := by
  let _ : CompleteSpace (picardFiber hab X L y₀) :=
    (isClosed_picardFiber hab X L y₀).completeSpace_coe
  let _ : Nonempty (picardFiber hab X L y₀) :=
    ⟨⟨roughTaylorControlledPath hab X L y₀,
      roughTaylorControlledPath_path_basepoint hab X L y₀, rfl⟩⟩
  have hcon := contractingWith_linearRDEPicard hab X Λ hΛ hα L y₀ hshort
  exact ⟨(hcon.fixedPoint _).val, (isLinearRDESolution_iff_fixedPt X Λ hΛ hα L y₀ _).mpr
    (congrArg Subtype.val hcon.fixedPoint_isFixedPt)⟩

/-- Unconditional global existence: for any $a \le b$, $\alpha > 1/3$, Banach space $E$,
$\mathbf{X} \in \mathscr{C}^\alpha([a, b], B)$, contraction $\Lambda$, bounded linear vector field
$L$, and $y_0 \in E$, there exists a global controlled solution on $[a, b]$. -/
theorem exists_isLinearRDESolution :
    ∃ Y : ControlledPath α a b hab X.val.1 E, IsLinearRDESolution hab X Λ L y₀ Y := by
  obtain ⟨m, _, hstep⟩ :=
    exists_uniform_subdivision_step hab hα (‖L‖ * shortRoughIntegralConst α X Λ)
  let h : ℝ := (b - a) / ((m + 1 : ℕ) : ℝ); let u := uniformGrid a b m
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hshort_sub : ∀ {p q : ℝ} (ap : a ≤ p) (qb : q ≤ b), q - p = h →
      ‖L‖ * shortRoughIntegralConst α (X.restrict ap qb) Λ * (q - p) ^ (α : ℝ) ≤ 1 / 2 :=
    fun ap qb hlen ↦ hlen ▸ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (shortRoughIntegralConst_restrict_le ap qb hα X Λ) (norm_nonneg L))
      (Real.rpow_nonneg hh_nn _)).trans hstep
  have hind : ∀ k (hk : k ≤ m), ∃ Y : ControlledPath α a (u k) (le_uniformGrid hab m k)
      (X.restrict le_rfl (uniformGrid_le hab (by omega))).val.1 E,
      IsLinearRDESolution (le_uniformGrid hab m k)
        (X.restrict le_rfl (uniformGrid_le hab (by omega))) Λ L y₀ Y := by
    intro k; induction k with
    | zero =>
      intro _; refine exists_isLinearRDESolution_of_short _ _ Λ hΛ hα L y₀ ?_
      rw [show u 0 - a = 0 by simp [u, uniformGrid],
        Real.zero_rpow (by linarith : (α : ℝ) ≠ 0), mul_zero]; norm_num
    | succ k ih =>
      intro hk; obtain ⟨Yk, hYk⟩ := ih (by omega)
      have hub : u (k + 1) ≤ b := uniformGrid_le hab (by omega)
      obtain ⟨Wk, hWk⟩ := exists_isLinearRDESolution_of_short (uniformGrid_mono hab m k)
        (X.restrict (le_uniformGrid hab m k) hub) Λ hΛ hα L
        (Yk.path ⟨u k, le_uniformGrid hab m k, le_rfl⟩)
        (hshort_sub (le_uniformGrid hab m k) hub (uniformGrid_succ_sub a b m k))
      obtain ⟨Ynext, _, _, hsol⟩ := IsLinearRDESolution.glue (X := X.restrict le_rfl hub)
        (hab := le_uniformGrid hab m (k + 1)) (le_uniformGrid hab m k) (uniformGrid_mono hab m k)
        hΛ hα hYk hWk rfl
      exact ⟨Ynext, hsol⟩
  obtain ⟨Ym, hYm⟩ := hind m le_rfl; have hum_le_b : u m ≤ b := uniformGrid_le hab (Nat.le_succ m)
  obtain ⟨Wlast, hWlast⟩ := exists_isLinearRDESolution_of_short hum_le_b
    (X.restrict (le_uniformGrid hab m m) le_rfl) Λ hΛ hα L
    (Ym.path ⟨u m, le_uniformGrid hab m m, le_rfl⟩)
    (hshort_sub (le_uniformGrid hab m m) le_rfl (sub_uniformGrid_last a b m))
  obtain ⟨Yglob, _, _, hglob⟩ := IsLinearRDESolution.glue (hab := hab)
    (le_uniformGrid hab m m) hum_le_b hΛ hα hYm hWlast rfl
  exact ⟨Yglob, hglob⟩
end PicardAndGlobal
end GlobalExistence
end RoughPath
