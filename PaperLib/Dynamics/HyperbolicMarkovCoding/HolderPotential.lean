module

public import PaperLib.Dynamics.Flow.BowenPotential.Pinching
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Metric and Symbolic Hölder Spaces and One-Sided Topological Markov Shifts

Subset-restricted and global $\alpha$-Hölder spaces on pseudometric spaces, one-sided topological
Markov shifts companion to `PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift`, future
projections from two-sided Markov shifts, and one-sided / two-sided symbolic $\rho$-Hölder spaces.

## Main declarations
- Metric Hölder: `metricSupNormOn`, `metricHolderSeminormOn`, `metricHolderNormOn`,
  `IsMetricHolderOn`, `IsMetricHolder`, `IsMetricHolderOn.holderOnWith`, `.isRealHolderOn`.
- One-sided shifts: `OneSidedMarkovSpace`, `oneSidedMarkovShift`, `oneSidedMarkovCons`,
  `twoSidedToOneSided`, `FullRel`, `SwapRel`, `nonempty_oneSidedMarkovSpace_of_isPrimitive`,
  `not_isOneSidedMarkovAdmissible_const_zero_swapRel`.
- Symbolic Hölder: `OneSidedAgreesUpTo`, `oneSidedHolderNorm`, `IsOneSidedHolder`,
  `TwoSidedAgreesUpTo`, `twoSidedHolderNorm`, `IsTwoSidedHolder`.

## References

* Alejandro Rodriguez Sponheimer, *A Recurrence-type Strong Borel--Cantelli Lemma for Axiom A
  Diffeomorphisms*, arXiv:2307.12928 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Dynamics

section MetricHolderSup
variable {X : Type*} {Λ : Set X} {F : X → ℝ}

/-- Uniform supremum norm $\|F\|_{\infty, \Lambda} = \sup_{x \in \Lambda} |F(x)|$ on $\Lambda$. -/
noncomputable def metricSupNormOn (Λ : Set X) (F : X → ℝ) : ℝ := sSup ((fun x ↦ |F x|) '' Λ)

lemma metricSupNormOn_def (Λ : Set X) (F : X → ℝ) :
    metricSupNormOn Λ F = sSup ((fun x ↦ |F x|) '' Λ) := rfl

/-- Nonnegativity $0 \le \|F\|_{\infty, \Lambda}$. -/
theorem metricSupNormOn_nonneg (Λ : Set X) (F : X → ℝ) : 0 ≤ metricSupNormOn Λ F :=
  Real.sSup_nonneg fun _ ⟨x, _, hr⟩ ↦ hr ▸ abs_nonneg (F x)

@[simp] lemma metricSupNormOn_zero (Λ : Set X) : metricSupNormOn Λ 0 = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ by simp [← hr]) le_rfl) (metricSupNormOn_nonneg Λ 0)

lemma metricSupNormOn_const_le (Λ : Set X) (c : ℝ) : metricSupNormOn Λ (fun _ ↦ c) ≤ |c| :=
  Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ hr ▸ le_rfl) (abs_nonneg c)

/-- Pointwise bound $|F(x)| \le \|F\|_{\infty, \Lambda}$ for $x \in \Lambda$. -/
theorem abs_apply_le_metricSupNormOn (hbdd : BddAbove ((fun x ↦ |F x|) '' Λ)) {x : X}
    (hx : x ∈ Λ) : |F x| ≤ metricSupNormOn Λ F := le_csSup hbdd ⟨x, hx, rfl⟩
end MetricHolderSup

section MetricHolderSpaces
variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {Λ Λ₁ Λ₂ : Set X} {F G : X → ℝ}

/-- Set of $\alpha$-Hölder difference quotients $|F(x) - F(y)| / d(x, y)^\alpha$ on $\Lambda$. -/
def metricHolderQuotientSet (α : ℝ) (Λ : Set X) (F : X → ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ Λ, ∃ y ∈ Λ, dist x y ≠ 0 ∧ r = |F x - F y| / dist x y ^ α}

lemma metricHolderQuotientSet_def (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    metricHolderQuotientSet α Λ F =
      {r : ℝ | ∃ x ∈ Λ, ∃ y ∈ Λ, dist x y ≠ 0 ∧ r = |F x - F y| / dist x y ^ α} := rfl

@[simp, grind =] lemma mem_metricHolderQuotientSet_iff {r : ℝ} :
    r ∈ metricHolderQuotientSet α Λ F ↔
      ∃ x ∈ Λ, ∃ y ∈ Λ, dist x y ≠ 0 ∧ r = |F x - F y| / dist x y ^ α := Iff.rfl

/-- Subset-restricted $\alpha$-Hölder seminorm $|F|_{\alpha, \Lambda}$ on $\Lambda$. -/
noncomputable def metricHolderSeminormOn (α : ℝ) (Λ : Set X) (F : X → ℝ) : ℝ :=
  sSup (metricHolderQuotientSet α Λ F)

lemma metricHolderSeminormOn_def (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    metricHolderSeminormOn α Λ F = sSup (metricHolderQuotientSet α Λ F) := rfl

/-- Total $\alpha$-Hölder norm $\|F\|_{\infty,\Lambda} + |F|_{\alpha,\Lambda}$ on $\Lambda$. -/
noncomputable def metricHolderNormOn (α : ℝ) (Λ : Set X) (F : X → ℝ) : ℝ :=
  metricSupNormOn Λ F + metricHolderSeminormOn α Λ F

lemma metricHolderNormOn_def (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    metricHolderNormOn α Λ F = metricSupNormOn Λ F + metricHolderSeminormOn α Λ F := rfl

/-- Bounded $\alpha$-Hölder regularity predicate $F \in C^\alpha(\Lambda)$, $\alpha \in (0, 1]$. -/
def IsMetricHolderOn (α : ℝ) (Λ : Set X) (F : X → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ BddAbove ((fun x ↦ |F x|) '' Λ) ∧ BddAbove (metricHolderQuotientSet α Λ F)

lemma isMetricHolderOn_def (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    IsMetricHolderOn α Λ F = (0 < α ∧ α ≤ 1 ∧ BddAbove ((fun x ↦ |F x|) '' Λ) ∧
      BddAbove (metricHolderQuotientSet α Λ F)) := rfl

@[simp, grind =] lemma isMetricHolderOn_iff : IsMetricHolderOn α Λ F ↔
    0 < α ∧ α ≤ 1 ∧ BddAbove ((fun x ↦ |F x|) '' Λ) ∧
      BddAbove (metricHolderQuotientSet α Λ F) := Iff.rfl

/-- Global bounded $\alpha$-Hölder regularity predicate $F \in C^\alpha(X)$. -/
def IsMetricHolder (α : ℝ) (F : X → ℝ) : Prop := IsMetricHolderOn α Set.univ F

lemma isMetricHolder_def (α : ℝ) (F : X → ℝ) :
    IsMetricHolder α F = IsMetricHolderOn α Set.univ F := rfl

@[simp, grind =] lemma isMetricHolder_iff : IsMetricHolder α F ↔ IsMetricHolderOn α Set.univ F :=
  Iff.rfl

/-- Nonnegativity $0 \le |F|_{\alpha, \Lambda}$. -/
theorem metricHolderSeminormOn_nonneg (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    0 ≤ metricHolderSeminormOn α Λ F :=
  Real.sSup_nonneg fun _ ⟨x, _, y, _, _, hr⟩ ↦
    hr ▸ div_nonneg (abs_nonneg (F x - F y)) (Real.rpow_nonneg dist_nonneg α)

/-- Nonnegativity $0 \le \|F\|_{C^\alpha(\Lambda)}$. -/
theorem metricHolderNormOn_nonneg (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    0 ≤ metricHolderNormOn α Λ F :=
  add_nonneg (metricSupNormOn_nonneg Λ F) (metricHolderSeminormOn_nonneg α Λ F)

@[simp] lemma metricHolderSeminormOn_const (α : ℝ) (Λ : Set X) (c : ℝ) :
    metricHolderSeminormOn α Λ (fun _ ↦ c) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, _, _, hr⟩ ↦ by simp [hr]) le_rfl)
    (metricHolderSeminormOn_nonneg α Λ _)

@[simp] lemma metricHolderSeminormOn_zero (α : ℝ) (Λ : Set X) :
    metricHolderSeminormOn α Λ 0 = 0 := metricHolderSeminormOn_const α Λ 0

@[simp] lemma metricHolderNormOn_zero (α : ℝ) (Λ : Set X) :
    metricHolderNormOn α Λ 0 = 0 := by simp [metricHolderNormOn_def]

/-- Constant observables are $\alpha$-Hölder on any subset $\Lambda$ for $\alpha \in (0, 1]$. -/
theorem isMetricHolderOn_const (hα0 : 0 < α) (hα1 : α ≤ 1) (Λ : Set X) (c : ℝ) :
    IsMetricHolderOn α Λ (fun _ ↦ c) :=
  ⟨hα0, hα1, ⟨|c|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; simp⟩⟩

/-- The zero observable is $\alpha$-Hölder on any subset $\Lambda$ for $\alpha \in (0, 1]$. -/
theorem isMetricHolderOn_zero (hα0 : 0 < α) (hα1 : α ≤ 1) (Λ : Set X) :
    IsMetricHolderOn α Λ 0 := isMetricHolderOn_const hα0 hα1 Λ 0

lemma metricSupNormOn_le_metricHolderNormOn (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    metricSupNormOn Λ F ≤ metricHolderNormOn α Λ F :=
  le_add_of_nonneg_right (metricHolderSeminormOn_nonneg α Λ F)

lemma metricHolderSeminormOn_le_metricHolderNormOn (α : ℝ) (Λ : Set X) (F : X → ℝ) :
    metricHolderSeminormOn α Λ F ≤ metricHolderNormOn α Λ F :=
  le_add_of_nonneg_left (metricSupNormOn_nonneg Λ F)

/-- Scalar multiplication preserves `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.smul (hF : IsMetricHolderOn α Λ F) (c : ℝ) :
    IsMetricHolderOn α Λ (c • F) :=
  ⟨hF.1, hF.2.1, ⟨|c| * metricSupNormOn Λ F, fun _ ⟨x, hx, hr⟩ ↦ by
    subst hr; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_metricSupNormOn hF.2.2.1 hx) (abs_nonneg c)⟩,
    ⟨|c| * metricHolderSeminormOn α Λ F, fun _ ⟨x, hx, y, hy, hd, hr⟩ ↦ by
      rw [hr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_csSup hF.2.2.2 ⟨x, hx, y, hy, hd, rfl⟩) (abs_nonneg c)⟩⟩

private lemma metricHolder_add (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    IsMetricHolderOn α Λ (F + G) ∧
      metricHolderSeminormOn α Λ (F + G) ≤
        metricHolderSeminormOn α Λ F + metricHolderSeminormOn α Λ G ∧
      metricHolderNormOn α Λ (F + G) ≤ metricHolderNormOn α Λ F + metricHolderNormOn α Λ G := by
  have hub : ∀ r ∈ (fun x ↦ |(F + G) x|) '' Λ,
      r ≤ metricSupNormOn Λ F + metricSupNormOn Λ G :=
    fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (abs_add_le (F x) (G x)).trans (add_le_add
      (abs_apply_le_metricSupNormOn hF.2.2.1 hx) (abs_apply_le_metricSupNormOn hG.2.2.1 hx))
  have hq : ∀ r ∈ metricHolderQuotientSet α Λ (F + G),
      r ≤ metricHolderSeminormOn α Λ F + metricHolderSeminormOn α Λ G := by
    rintro _ ⟨x, hx, y, hy, hd, rfl⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact ((div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg hd.symm)
      α)).mpr (abs_add_le _ _)).trans ((add_div _ _ _).le.trans (add_le_add
        (le_csSup hF.2.2.2 ⟨x, hx, y, hy, hd, rfl⟩) (le_csSup hG.2.2.2 ⟨x, hx, y, hy, hd, rfl⟩)))
  have hsemi : metricHolderSeminormOn α Λ (F + G) ≤
      metricHolderSeminormOn α Λ F + metricHolderSeminormOn α Λ G :=
    Real.sSup_le hq (add_nonneg (metricHolderSeminormOn_nonneg α Λ F)
      (metricHolderSeminormOn_nonneg α Λ G))
  have hsup : metricSupNormOn Λ (F + G) ≤ metricSupNormOn Λ F + metricSupNormOn Λ G :=
    Real.sSup_le hub (add_nonneg (metricSupNormOn_nonneg Λ F) (metricSupNormOn_nonneg Λ G))
  exact ⟨⟨hF.1, hF.2.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, hsemi, by
    rw [metricHolderNormOn_def, metricHolderNormOn_def, metricHolderNormOn_def]; linarith⟩

/-- Addition preserves `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.add (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    IsMetricHolderOn α Λ (F + G) := (metricHolder_add hF hG).1

/-- Subadditivity of `Dynamics.metricHolderSeminormOn`. -/
theorem metricHolderSeminormOn_add_le (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    metricHolderSeminormOn α Λ (F + G) ≤
      metricHolderSeminormOn α Λ F + metricHolderSeminormOn α Λ G :=
  (metricHolder_add hF hG).2.1

/-- Subadditivity of `Dynamics.metricHolderNormOn`. -/
theorem metricHolderNormOn_add_le (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    metricHolderNormOn α Λ (F + G) ≤ metricHolderNormOn α Λ F + metricHolderNormOn α Λ G :=
  (metricHolder_add hF hG).2.2

private lemma metricHolder_mul (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    IsMetricHolderOn α Λ (F * G) ∧
      metricHolderNormOn α Λ (F * G) ≤ metricHolderNormOn α Λ F * metricHolderNormOn α Λ G := by
  have hub : ∀ r ∈ (fun x ↦ |(F * G) x|) '' Λ,
      r ≤ metricSupNormOn Λ F * metricSupNormOn Λ G := by
    rintro _ ⟨x, hx, rfl⟩; simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (abs_apply_le_metricSupNormOn hF.2.2.1 hx)
      (abs_apply_le_metricSupNormOn hG.2.2.1 hx) (abs_nonneg _) (metricSupNormOn_nonneg Λ F)
  have hq : ∀ r ∈ metricHolderQuotientSet α Λ (F * G),
      r ≤ metricHolderSeminormOn α Λ F * metricSupNormOn Λ G +
        metricSupNormOn Λ F * metricHolderSeminormOn α Λ G := by
    rintro _ ⟨x, hx, y, hy, hd, rfl⟩
    have hdpos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg hd.symm) α
    have hnum : |(F * G) x - (F * G) y| ≤
        |F x - F y| * metricSupNormOn Λ G + metricSupNormOn Λ F * |G x - G y| := by
      rw [Pi.mul_apply, Pi.mul_apply,
        show F x * G x - F y * G y = (F x - F y) * G x + F y * (G x - G y) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (abs_apply_le_metricSupNormOn hG.2.2.1 hx) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right
          (abs_apply_le_metricSupNormOn hF.2.2.1 hy) (abs_nonneg _)
    calc |(F * G) x - (F * G) y| / dist x y ^ α
        ≤ (|F x - F y| * metricSupNormOn Λ G + metricSupNormOn Λ F * |G x - G y|) /
            dist x y ^ α := (div_le_div_iff_of_pos_right hdpos).mpr hnum
      _ = (|F x - F y| / dist x y ^ α) * metricSupNormOn Λ G +
            metricSupNormOn Λ F * (|G x - G y| / dist x y ^ α) := by
          rw [add_div, mul_div_right_comm, mul_div_assoc]
      _ ≤ metricHolderSeminormOn α Λ F * metricSupNormOn Λ G +
            metricSupNormOn Λ F * metricHolderSeminormOn α Λ G :=
          add_le_add (mul_le_mul_of_nonneg_right (le_csSup hF.2.2.2 ⟨x, hx, y, hy, hd, rfl⟩)
              (metricSupNormOn_nonneg Λ G))
            (mul_le_mul_of_nonneg_left (le_csSup hG.2.2.2 ⟨x, hx, y, hy, hd, rfl⟩)
              (metricSupNormOn_nonneg Λ F))
  refine ⟨⟨hF.1, hF.2.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, ?_⟩
  have hsup : metricSupNormOn Λ (F * G) ≤ metricSupNormOn Λ F * metricSupNormOn Λ G :=
    Real.sSup_le hub (mul_nonneg (metricSupNormOn_nonneg Λ F) (metricSupNormOn_nonneg Λ G))
  have hsemi : metricHolderSeminormOn α Λ (F * G) ≤
      metricHolderSeminormOn α Λ F * metricSupNormOn Λ G +
        metricSupNormOn Λ F * metricHolderSeminormOn α Λ G :=
    Real.sSup_le hq (add_nonneg
      (mul_nonneg (metricHolderSeminormOn_nonneg α Λ F) (metricSupNormOn_nonneg Λ G))
      (mul_nonneg (metricSupNormOn_nonneg Λ F) (metricHolderSeminormOn_nonneg α Λ G)))
  rw [metricHolderNormOn_def, metricHolderNormOn_def, metricHolderNormOn_def]
  nlinarith [metricHolderSeminormOn_nonneg α Λ F, metricHolderSeminormOn_nonneg α Λ G]

/-- Pointwise multiplication preserves `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.mul (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    IsMetricHolderOn α Λ (F * G) := (metricHolder_mul hF hG).1

/-- Banach algebra submultiplicativity $\|F G\|_{C^\alpha(\Lambda)} \le
\|F\|_{C^\alpha(\Lambda)} \|G\|_{C^\alpha(\Lambda)}$. -/
theorem metricHolderNormOn_mul_le (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    metricHolderNormOn α Λ (F * G) ≤ metricHolderNormOn α Λ F * metricHolderNormOn α Λ G :=
  (metricHolder_mul hF hG).2

/-- Subtraction preserves `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.sub (hF : IsMetricHolderOn α Λ F) (hG : IsMetricHolderOn α Λ G) :
    IsMetricHolderOn α Λ (F - G) := by
  rw [show F - G = F + (-1 : ℝ) • G by ext x; simp [sub_eq_add_neg]]; exact hF.add (hG.smul (-1))

/-- Subtracting a constant preserves `Dynamics.metricHolderSeminormOn`. -/
@[simp] theorem metricHolderSeminormOn_sub_const (α : ℝ) (Λ : Set X) (F : X → ℝ) (c : ℝ) :
    metricHolderSeminormOn α Λ (fun x ↦ F x - c) = metricHolderSeminormOn α Λ F :=
  congrArg sSup (by ext r; simp [metricHolderQuotientSet_def])

/-- Subtracting a constant preserves `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.sub_const (hF : IsMetricHolderOn α Λ F) (c : ℝ) :
    IsMetricHolderOn α Λ (fun x ↦ F x - c) := hF.sub (isMetricHolderOn_const hF.1 hF.2.1 Λ c)

/-- Centering bound $\|F - c\|_{C^\alpha(\Lambda)} \le \|F\|_{C^\alpha(\Lambda)} + |c|$. -/
theorem metricHolderNormOn_sub_const_le (hF : IsMetricHolderOn α Λ F) (c : ℝ) :
    metricHolderNormOn α Λ (fun x ↦ F x - c) ≤ metricHolderNormOn α Λ F + |c| := by
  rw [metricHolderNormOn_def, metricHolderSeminormOn_sub_const, metricHolderNormOn_def,
    add_right_comm]
  exact add_le_add_left (Real.sSup_le (s := (fun x ↦ |F x - c|) '' Λ)
    (fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (abs_sub (F x) c).trans
      (add_le_add (abs_apply_le_metricSupNormOn hF.2.2.1 hx) le_rfl))
    (add_nonneg (metricSupNormOn_nonneg Λ F) (abs_nonneg c))) _

/-- Subset restriction monotonicity of `Dynamics.IsMetricHolderOn`. -/
theorem IsMetricHolderOn.mono (hF : IsMetricHolderOn α Λ₂ F) (hΛ : Λ₁ ⊆ Λ₂) :
    IsMetricHolderOn α Λ₁ F :=
  ⟨hF.1, hF.2.1, hF.2.2.1.mono (image_mono hΛ),
    hF.2.2.2.mono (show metricHolderQuotientSet α Λ₁ F ⊆ metricHolderQuotientSet α Λ₂ F from
      fun _ ⟨x, hx, y, hy, hd, hr⟩ ↦ ⟨x, hΛ hx, y, hΛ hy, hd, hr⟩)⟩

/-- Bounded Lipschitz observables on $\Lambda$ satisfy `IsMetricHolderOn 1 Λ`. -/
theorem isMetricHolderOn_of_lipschitzOnWith {L : ℝ≥0} (hlip : LipschitzOnWith L F Λ) {B : ℝ}
    (hB : ∀ x ∈ Λ, |F x| ≤ B) : IsMetricHolderOn 1 Λ F :=
  ⟨zero_lt_one, le_rfl, ⟨max B 0, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (hB x hx).trans (le_max_left B 0)⟩,
    ⟨(L : ℝ), fun _ ⟨x, hx, y, hy, hd, hr⟩ ↦ by
      rw [hr, Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hd.symm), ← Real.dist_eq]
      exact hlip.dist_le_mul x hx y hy⟩⟩
end MetricHolderSpaces

section MetricHolderBridgesAndWitnesses
variable {Y : Type*} [MetricSpace Y] {α : ℝ} {Λ : Set Y} {F : Y → ℝ}

/-- Pointwise oscillation bound $|F(x) - F(y)| \le |F|_{\alpha, \Lambda} d(x, y)^\alpha$. -/
theorem abs_sub_le_metricHolderSeminormOn_mul (hF : IsMetricHolderOn α Λ F) {x y : Y}
    (hx : x ∈ Λ) (hy : y ∈ Λ) : |F x - F y| ≤ metricHolderSeminormOn α Λ F * dist x y ^ α := by
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, abs_zero]
    exact mul_nonneg (metricHolderSeminormOn_nonneg α Λ F) (Real.rpow_nonneg dist_nonneg α)
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)).mp
      (le_csSup hF.2.2.2 ⟨x, hx, y, hy, (dist_pos.mpr hxy).ne', rfl⟩)

/-- Bridge to Mathlib `HolderOnWith`. -/
theorem IsMetricHolderOn.holderOnWith (hF : IsMetricHolderOn α Λ F) :
    HolderOnWith (Real.toNNReal (metricHolderSeminormOn α Λ F)) (Real.toNNReal α) F Λ :=
  fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal α hF.1.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hF.1.le,
      show ((Real.toNNReal (metricHolderSeminormOn α Λ F) : ℝ≥0) : ENNReal) =
        ENNReal.ofReal (metricHolderSeminormOn α Λ F) from rfl,
      ← ENNReal.ofReal_mul (metricHolderSeminormOn_nonneg α Λ F)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_metricHolderSeminormOn_mul hF hx hy)

/-- Every `IsMetricHolderOn` observable on a metric space is continuous on $\Lambda$. -/
theorem IsMetricHolderOn.continuousOn (hF : IsMetricHolderOn α Λ F) : ContinuousOn F Λ :=
  hF.holderOnWith.continuousOn (Real.toNNReal_pos.mpr hF.1)

/-- Bridge to `Dynamics.IsRealHolderOn` from `PaperLib.Dynamics.Flow.BowenPotential`. -/
theorem IsMetricHolderOn.isRealHolderOn (hF : IsMetricHolderOn α Λ F) :
    IsRealHolderOn Λ α (metricHolderSeminormOn α Λ F) F :=
  ⟨hF.1, metricHolderSeminormOn_nonneg α Λ F,
    fun _ hx _ hy ↦ abs_sub_le_metricHolderSeminormOn_mul hF hx hy⟩

/-- On $\mathbb{R}$ with $\Lambda = [0, 1]$, `id` is non-constant and `IsMetricHolderOn 1 Λ`. -/
theorem exists_nontrivial_isMetricHolderOn :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : Nontrivial Z) (Λ : Set Z) (F : Z → ℝ),
      (∃ x ∈ Λ, ∃ y ∈ Λ, F x ≠ F y) ∧ IsMetricHolderOn 1 Λ F :=
  ⟨ℝ, inferInstance, inferInstance, Icc 0 1, id,
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    isMetricHolderOn_of_lipschitzOnWith LipschitzWith.id.lipschitzOnWith (B := 1) fun x hx ↦
      abs_le.mpr ⟨by dsimp only [id]; linarith [hx.1], hx.2⟩⟩

/-- On $\mathbb{R}$, the indicator of $[0, \infty)$ fails `IsMetricHolderOn 1 Set.univ`. -/
theorem exists_nontrivial_not_isMetricHolderOn :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : Nontrivial Z) (Λ : Set Z) (F : Z → ℝ),
      ¬ IsMetricHolderOn 1 Λ F := by
  refine ⟨ℝ, inferInstance, inferInstance, univ, (Ici (0 : ℝ)).indicator (fun _ ↦ 1), fun h ↦ ?_⟩
  rcases h.2.2.2 with ⟨M, hM⟩; let δ : ℝ := 1 / (max M 1 + 1); have hδ : 0 < δ := by positivity
  have hle := hM ⟨0, mem_univ _, -δ, mem_univ _, dist_ne_zero.mpr (by linarith), rfl⟩
  rw [indicator_of_mem (le_refl (0 : ℝ)), indicator_of_notMem (show ¬ (0 : ℝ) ≤ -δ by linarith),
    sub_zero, abs_one, Real.dist_eq, sub_neg_eq_add, zero_add, abs_of_pos hδ, Real.rpow_one] at hle
  linarith [show M < 1 / δ by rw [one_div_one_div]; exact (le_max_left M 1).trans_lt (by linarith)]
end MetricHolderBridgesAndWitnesses

section OneSidedMarkovShifts
variable {A : Type*}

/-- One-sided $T$-admissibility $\forall n \in \mathbb{N},\, T(x_n, x_{n+1})$. -/
def IsOneSidedMarkovAdmissible (T : A → A → Prop) (x : ℕ → A) : Prop :=
  ∀ n : ℕ, T (x n) (x (n + 1))

lemma isOneSidedMarkovAdmissible_def (T : A → A → Prop) (x : ℕ → A) :
    IsOneSidedMarkovAdmissible T x = ∀ n : ℕ, T (x n) (x (n + 1)) := rfl

@[simp, grind =] lemma isOneSidedMarkovAdmissible_iff {T : A → A → Prop} {x : ℕ → A} :
    IsOneSidedMarkovAdmissible T x ↔ ∀ n : ℕ, T (x n) (x (n + 1)) := Iff.rfl

/-- The one-sided topological Markov locus $\Sigma_T^+ \subseteq \mathbb{N} \to A$. -/
def oneSidedMarkovSet (T : A → A → Prop) : Set (ℕ → A) := {x | IsOneSidedMarkovAdmissible T x}

lemma oneSidedMarkovSet_def (T : A → A → Prop) :
    oneSidedMarkovSet T = {x | IsOneSidedMarkovAdmissible T x} := rfl

@[simp, grind =] lemma mem_oneSidedMarkovSet_iff {T : A → A → Prop} {x : ℕ → A} :
    x ∈ oneSidedMarkovSet T ↔ IsOneSidedMarkovAdmissible T x := Iff.rfl

/-- The subtype carrier $\Sigma_T^+$ of one-sided $T$-admissible sequences. -/
abbrev OneSidedMarkovSpace (T : A → A → Prop) : Type _ := ↥(oneSidedMarkovSet T)

/-- The one-sided left shift $\sigma_T^+(x)_n = x_{n+1}$ on `Dynamics.OneSidedMarkovSpace T`. -/
def oneSidedMarkovShift (T : A → A → Prop) (x : OneSidedMarkovSpace T) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ x.val (n + 1), fun n ↦ x.property (n + 1)⟩

lemma oneSidedMarkovShift_def (T : A → A → Prop) (x : OneSidedMarkovSpace T) :
    oneSidedMarkovShift T x = ⟨fun n ↦ x.val (n + 1), fun n ↦ x.property (n + 1)⟩ := rfl

@[simp, grind =] lemma oneSidedMarkovShift_val_apply (T : A → A → Prop)
    (x : OneSidedMarkovSpace T) (n : ℕ) : (oneSidedMarkovShift T x).val n = x.val (n + 1) := rfl

@[simp, grind =] lemma oneSidedMarkovShift_iterate_val_apply (T : A → A → Prop) (m : ℕ)
    (x : OneSidedMarkovSpace T) (n : ℕ) : ((oneSidedMarkovShift T)^[m] x).val n =
        x.val (n + m) := by
  induction m generalizing x n with
  | zero => rfl | succ m ih => rw [Function.iterate_succ_apply, ih]; exact congrArg x.val (by omega)
section Cons
variable {T : A → A → Prop}
/-- Prepend a symbol $a \in A$ to $x \in \Sigma_T^+$ given $T(a, x_0)$. -/
def oneSidedMarkovCons (a : A) (x : OneSidedMarkovSpace T) (h : T a (x.val 0)) :
    OneSidedMarkovSpace T :=
  ⟨fun n ↦ Nat.casesOn n a fun k ↦ x.val k,
    fun n ↦ by cases n with | zero => exact h | succ k => exact x.property k⟩

lemma oneSidedMarkovCons_def (a : A) (x : OneSidedMarkovSpace T) (h : T a (x.val 0)) :
    oneSidedMarkovCons a x h = ⟨fun n ↦ Nat.casesOn n a fun k ↦ x.val k,
      fun n ↦ by cases n with | zero => exact h | succ k => exact x.property k⟩ := rfl

@[simp, grind =] lemma oneSidedMarkovCons_val_zero (a : A) (x : OneSidedMarkovSpace T)
    (h : T a (x.val 0)) : (oneSidedMarkovCons a x h).val 0 = a := rfl

@[simp, grind =] lemma oneSidedMarkovCons_val_succ (a : A) (x : OneSidedMarkovSpace T)
    (h : T a (x.val 0)) (n : ℕ) : (oneSidedMarkovCons a x h).val (n + 1) = x.val n := rfl

@[simp, grind =] lemma oneSidedMarkovShift_oneSidedMarkovCons (a : A) (x : OneSidedMarkovSpace T)
    (h : T a (x.val 0)) : oneSidedMarkovShift T (oneSidedMarkovCons a x h) = x :=
  Subtype.ext (funext fun _ ↦ rfl)

@[simp] lemma oneSidedMarkovCons_oneSidedMarkovShift (x : OneSidedMarkovSpace T) :
    oneSidedMarkovCons (x.val 0) (oneSidedMarkovShift T x) (x.property 0) = x :=
  Subtype.ext (funext fun n ↦ by cases n <;> rfl)
end Cons
/-- Canonical future projection $\pi_+ : \Sigma_T \to \Sigma_T^+$. -/
def twoSidedToOneSided (T : A → A → Prop) (ω : TwoSidedMarkovSpace T) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ ω.val (n : ℤ), fun n ↦ by simpa [Int.natCast_succ] using ω.property (n : ℤ)⟩

lemma twoSidedToOneSided_def (T : A → A → Prop) (ω : TwoSidedMarkovSpace T) :
    twoSidedToOneSided T ω =
      ⟨fun n ↦ ω.val (n : ℤ), fun n ↦ by simpa [Int.natCast_succ] using ω.property (n : ℤ)⟩ := rfl

@[simp, grind =] lemma twoSidedToOneSided_val_apply (T : A → A → Prop)
    (ω : TwoSidedMarkovSpace T) (n : ℕ) : (twoSidedToOneSided T ω).val n = ω.val (n : ℤ) := rfl

/-- Shift semiconjugacy $\pi_+(\sigma_T(\omega)) = \sigma_T^+(\pi_+(\omega))$. -/
@[simp] theorem twoSidedToOneSided_twoSidedMarkovShift [TopologicalSpace A] (T : A → A → Prop)
    (ω : TwoSidedMarkovSpace T) : twoSidedToOneSided T (twoSidedMarkovShift T ω) =
      oneSidedMarkovShift T (twoSidedToOneSided T ω) := Subtype.ext (funext fun _ ↦ by simp)

/-- Over discrete $A$, `Dynamics.oneSidedMarkovSet T` is closed in $\mathbb{N} \to A$. -/
theorem isClosed_oneSidedMarkovSet [TopologicalSpace A] [DiscreteTopology A] (T : A → A → Prop) :
    IsClosed (oneSidedMarkovSet T) := by
  rw [show oneSidedMarkovSet T = ⋂ n : ℕ, (fun x : ℕ → A ↦ (x n, x (n + 1))) ⁻¹'
    {p : A × A | T p.1 p.2} by ext x; simp [oneSidedMarkovSet_def]]
  exact isClosed_iInter fun n ↦
    (isClosed_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply (n + 1)))

/-- Over finite discrete $A$, `Dynamics.OneSidedMarkovSpace T` is compact. -/
instance instCompactSpaceOneSidedMarkovSpace [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (T : A → A → Prop) : CompactSpace (OneSidedMarkovSpace T) :=
  isCompact_iff_compactSpace.mp (isClosed_oneSidedMarkovSet T).isCompact

/-- Continuity of `Dynamics.oneSidedMarkovShift T`. -/
theorem continuous_oneSidedMarkovShift [TopologicalSpace A] (T : A → A → Prop) :
    Continuous (oneSidedMarkovShift T) :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    (continuous_apply (n + 1)).comp continuous_subtypeVal)

/-- Continuity of the future projection `Dynamics.twoSidedToOneSided T`. -/
theorem continuous_twoSidedToOneSided [TopologicalSpace A] (T : A → A → Prop) :
    Continuous (twoSidedToOneSided T) :=
  continuous_induced_rng.mpr (continuous_pi fun n : ℕ ↦
    (continuous_apply (n : ℤ)).comp continuous_subtypeVal)

/-- Measurability of the $n$-th coordinate map on `Dynamics.OneSidedMarkovSpace T`. -/
theorem measurable_val_apply_oneSided [MeasurableSpace A] (T : A → A → Prop) (n : ℕ) :
    Measurable fun x : OneSidedMarkovSpace T ↦ x.val n :=
  (measurable_pi_apply n).comp measurable_subtypeVal

/-- Measurability of `Dynamics.oneSidedMarkovShift T`. -/
theorem measurable_oneSidedMarkovShift [MeasurableSpace A] (T : A → A → Prop) :
    Measurable (oneSidedMarkovShift T) :=
  Measurable.subtype_mk (Measurable.of_eval fun n ↦ measurable_val_apply_oneSided T (n + 1))

/-- Measurability of the $k$-th coordinate map on `Dynamics.TwoSidedMarkovSpace T`. -/
theorem measurable_val_apply_twoSided [MeasurableSpace A] (T : A → A → Prop) (k : ℤ) :
    Measurable fun ω : TwoSidedMarkovSpace T ↦ ω.val k :=
  (measurable_pi_apply k).comp measurable_subtypeVal

/-- Measurability of `Dynamics.twoSidedMarkovShift T`. -/
theorem measurable_twoSidedMarkovShift [TopologicalSpace A] [MeasurableSpace A]
    (T : A → A → Prop) : Measurable ⇑(twoSidedMarkovShift T) :=
  Measurable.subtype_mk (Measurable.of_eval fun k ↦ measurable_val_apply_twoSided T (k + 1))

/-- Measurability of `(Dynamics.twoSidedMarkovShift T).symm`. -/
theorem measurable_twoSidedMarkovShift_symm [TopologicalSpace A] [MeasurableSpace A]
    (T : A → A → Prop) : Measurable ⇑(twoSidedMarkovShift T).symm :=
  Measurable.subtype_mk (Measurable.of_eval fun k ↦ measurable_val_apply_twoSided T (k - 1))

/-- Measurability of the future projection `Dynamics.twoSidedToOneSided T`. -/
theorem measurable_twoSidedToOneSided [MeasurableSpace A] (T : A → A → Prop) :
    Measurable (twoSidedToOneSided T) :=
  Measurable.subtype_mk (Measurable.of_eval fun n : ℕ ↦ measurable_val_apply_twoSided T (n : ℤ))

/-- Primitive transition matrices over nonempty finite alphabets yield nonempty two-sided shifts. -/
theorem nonempty_twoSidedMarkovSpace_of_isPrimitive [Fintype A] [DecidableEq A] [Nonempty A]
    {T : A → A → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    Nonempty (TwoSidedMarkovSpace T) :=
  let _ : TopologicalSpace A := ⊥; let ⟨a⟩ := ‹Nonempty A›
  let ⟨_, ω, _⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible
    hprim.isIrreducible 0 (isMarkovWord_zero T (fun _ : Fin 1 ↦ a)); ⟨ω⟩

/-- Primitive transition matrices over nonempty finite alphabets yield nonempty one-sided shifts. -/
theorem nonempty_oneSidedMarkovSpace_of_isPrimitive [Fintype A] [DecidableEq A] [Nonempty A]
    {T : A → A → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    Nonempty (OneSidedMarkovSpace T) :=
  (nonempty_twoSidedMarkovSpace_of_isPrimitive hprim).map (twoSidedToOneSided T)

/-- Full transition relation allowing all symbol transitions. -/
def FullRel (A : Type*) : A → A → Prop := fun _ _ ↦ True

lemma fullRel_def (A : Type*) : FullRel A = fun _ _ ↦ True := rfl

@[simp, grind =] lemma fullRel_iff (a b : A) : FullRel A a b ↔ True := Iff.rfl

/-- Periodic 2-cycle swap relation on `Fin 2` forbidding identical consecutive symbols. -/
def SwapRel : Fin 2 → Fin 2 → Prop := fun i j ↦ i ≠ j

lemma swapRel_def : SwapRel = fun i j : Fin 2 ↦ i ≠ j := rfl

@[simp, grind =] lemma swapRel_iff (i j : Fin 2) : SwapRel i j ↔ i ≠ j := Iff.rfl

/-- The transition matrix of `Dynamics.FullRel A` is primitive on any finite type $A$. -/
theorem isPrimitive_transitionMatrix_fullRel [Fintype A] [DecidableEq A] :
    (Matrix.transitionMatrix ℝ (FullRel A)).IsPrimitive := by
  rw [show Matrix.transitionMatrix ℝ (FullRel A) = Matrix.of fun _ _ : A ↦ (1 : ℝ) by
    classical ext i j; simp [Matrix.transitionMatrix_apply]]; exact Matrix.isPrimitive_ones

/-- The transition matrix of `Dynamics.SwapRel` on `Fin 2` is not primitive. -/
theorem not_isPrimitive_transitionMatrix_swapRel :
    ¬ (Matrix.transitionMatrix ℝ SwapRel).IsPrimitive := by
  have hM : Matrix.transitionMatrix ℝ SwapRel =
      Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0 := by
    classical ext i j; simp [Matrix.transitionMatrix_apply]
  have hsq : Matrix.transitionMatrix ℝ SwapRel ^ 2 = 1 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hM]
    fin_cases i <;> fin_cases j <;> norm_num
  intro hprim; obtain ⟨k, _, hk⟩ := hprim.exists_pos_pow
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h := hk 0 1; rw [pow_mul, hsq, one_pow] at h; simp at h
  · have h := hk 0 0; rw [pow_succ, pow_mul, hsq, one_pow, one_mul, hM] at h; simp at h

/-- Constant one-sided sequence $n \mapsto a$ in `Dynamics.OneSidedMarkovSpace (FullRel A)`. -/
def constOneSidedFull (a : A) : OneSidedMarkovSpace (FullRel A) := ⟨fun _ ↦ a, fun _ ↦ trivial⟩

lemma constOneSidedFull_def (a : A) : constOneSidedFull a = ⟨fun _ ↦ a, fun _ ↦ trivial⟩ := rfl

@[simp, grind =] lemma constOneSidedFull_val_apply (a : A) (n : ℕ) :
    (constOneSidedFull a).val n = a := rfl

/-- Constant two-sided sequence $k \mapsto a$ in `Dynamics.TwoSidedMarkovSpace (FullRel A)`. -/
def constTwoSidedFull (a : A) : TwoSidedMarkovSpace (FullRel A) := ⟨fun _ ↦ a, fun _ ↦ trivial⟩

lemma constTwoSidedFull_def (a : A) : constTwoSidedFull a = ⟨fun _ ↦ a, fun _ ↦ trivial⟩ := rfl

@[simp, grind =] lemma constTwoSidedFull_val_apply (a : A) (k : ℤ) :
    (constTwoSidedFull a).val k = a := rfl

/-- Over a nontrivial alphabet, the full one-sided shift is nontrivial. -/
instance instNontrivialOneSidedMarkovSpaceFull [Nontrivial A] :
    Nontrivial (OneSidedMarkovSpace (FullRel A)) := let ⟨a, b, hab⟩ := exists_pair_ne A
  ⟨constOneSidedFull a, constOneSidedFull b, fun h ↦ hab (congrArg (fun x ↦ x.val 0) h)⟩

/-- Over a nontrivial alphabet, the full two-sided shift is nontrivial. -/
instance instNontrivialTwoSidedMarkovSpaceFull [Nontrivial A] :
    Nontrivial (TwoSidedMarkovSpace (FullRel A)) := let ⟨a, b, hab⟩ := exists_pair_ne A
  ⟨constTwoSidedFull a, constTwoSidedFull b, fun h ↦ hab (congrArg (fun ω ↦ ω.val 0) h)⟩
end OneSidedMarkovShifts

section GenericSymbolicHelpers
variable {X : Type*} {R : ℕ → X → X → Prop} {ρ ρ₁ ρ₂ : ℝ} {f g : X → ℝ}

private noncomputable def symSupNorm (f : X → ℝ) : ℝ := sSup (range fun x ↦ |f x|)

private noncomputable def symVar (R : ℕ → X → X → Prop) (n : ℕ) (f : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, R n x y ∧ r = |f x - f y|}

private noncomputable def symSeminorm (R : ℕ → X → X → Prop) (ρ : ℝ) (f : X → ℝ) : ℝ :=
  sSup (range fun n : ℕ ↦ symVar R n f / ρ ^ n)

private noncomputable def symNorm (R : ℕ → X → X → Prop) (ρ : ℝ) (f : X → ℝ) : ℝ :=
  symSupNorm f + symSeminorm R ρ f

private def IsSymHolder (R : ℕ → X → X → Prop) (ρ : ℝ) (f : X → ℝ) : Prop :=
  0 < ρ ∧ BddAbove (range fun x ↦ |f x|) ∧ BddAbove (range fun n : ℕ ↦ symVar R n f / ρ ^ n)

private lemma symSupNorm_nonneg (f : X → ℝ) : 0 ≤ symSupNorm f :=
  Real.sSup_nonneg fun _ ⟨x, hr⟩ ↦ hr ▸ abs_nonneg (f x)

private lemma symVar_nonneg (R : ℕ → X → X → Prop) (n : ℕ) (f : X → ℝ) : 0 ≤ symVar R n f :=
  Real.sSup_nonneg fun _ ⟨x, y, _, hr⟩ ↦ hr ▸ abs_nonneg (f x - f y)

private lemma symSeminorm_nonneg (R : ℕ → X → X → Prop) (hρ : 0 < ρ) (f : X → ℝ) :
    0 ≤ symSeminorm R ρ f :=
  Real.sSup_nonneg fun _ ⟨n, hr⟩ ↦ hr ▸ div_nonneg (symVar_nonneg R n f) (pow_nonneg hρ.le n)

private lemma symSupNorm_zero : symSupNorm (0 : X → ℝ) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, hr⟩ ↦ by simp [← hr]) le_rfl) (symSupNorm_nonneg 0)

private lemma symVar_const (R : ℕ → X → X → Prop) (n : ℕ) (c : ℝ) :
    symVar R n (fun _ : X ↦ c) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl) (symVar_nonneg R n _)

private lemma symSeminorm_const (R : ℕ → X → X → Prop) (ρ c : ℝ) :
    symSeminorm R ρ (fun _ : X ↦ c) = 0 := by simp [symSeminorm, symVar_const]

private lemma isSymHolder_const (R : ℕ → X → X → Prop) (hρ : 0 < ρ) (c : ℝ) :
    IsSymHolder R ρ (fun _ : X ↦ c) :=
  ⟨hρ, ⟨|c|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, ⟨0, by rintro _ ⟨_, rfl⟩; simp [symVar_const]⟩⟩

private lemma symVar_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x y, R n x y → |f x - f y| ≤ B) :
    symVar R n f ≤ B := Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ h x y hxy) hB

private lemma symVar_mem_le (R : ℕ → X → X → Prop) (hbdd : BddAbove (range fun x ↦ |f x|))
    (n : ℕ) : ∀ r ∈ {r : ℝ | ∃ x y : X, R n x y ∧ r = |f x - f y|}, r ≤ 2 * symSupNorm f :=
  fun _ ⟨x, y, _, hr⟩ ↦ hr ▸ (abs_sub (f x) (f y)).trans
    (by rw [symSupNorm]; linarith [le_csSup hbdd ⟨x, rfl⟩, le_csSup hbdd ⟨y, rfl⟩])

private lemma bddAbove_symVar (R : ℕ → X → X → Prop) (hbdd : BddAbove (range fun x ↦ |f x|))
    (n : ℕ) : BddAbove {r : ℝ | ∃ x y : X, R n x y ∧ r = |f x - f y|} := ⟨_, symVar_mem_le R hbdd n⟩

private lemma symVar_le_two_mul_supNorm (R : ℕ → X → X → Prop)
    (hbdd : BddAbove (range fun x ↦ |f x|)) (n : ℕ) : symVar R n f ≤ 2 * symSupNorm f :=
  Real.sSup_le (symVar_mem_le R hbdd n) (mul_nonneg zero_le_two (symSupNorm_nonneg f))

private lemma sym_abs_sub_le (hf : IsSymHolder R ρ f) {n : ℕ} {x y : X} (hxy : R n x y) :
    |f x - f y| ≤ symSeminorm R ρ f * ρ ^ n :=
  (le_csSup (bddAbove_symVar R hf.2.1 n) ⟨x, y, hxy, rfl⟩).trans
    ((div_le_iff₀ (pow_pos hf.1 n)).mp (le_csSup hf.2.2 ⟨n, rfl⟩))

private lemma sym_smul (c : ℝ) (hf : IsSymHolder R ρ f) :
    IsSymHolder R ρ (c • f) ∧ symNorm R ρ (c • f) ≤ |c| * symNorm R ρ f := by
  have hub : ∀ r ∈ range fun x ↦ |(c • f) x|, r ≤ |c| * symSupNorm f := by
    rintro _ ⟨x, rfl⟩; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_csSup hf.2.1 ⟨x, rfl⟩) (abs_nonneg c)
  have hq : ∀ r ∈ range fun n : ℕ ↦ symVar R n (c • f) / ρ ^ n,
      r ≤ |c| * symSeminorm R ρ f := by
    rintro _ ⟨n, rfl⟩
    refine ((div_le_div_iff_of_pos_right (pow_pos hf.1 n)).mpr (symVar_le (mul_nonneg (abs_nonneg c)
      (symVar_nonneg R n f)) fun x y hxy ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_symVar R hf.2.1 n) ⟨x, y, hxy, rfl⟩)
          (abs_nonneg c))).trans ((mul_div_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (le_csSup hf.2.2 ⟨n, rfl⟩) (abs_nonneg c)))
  exact ⟨⟨hf.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, by
    rw [symNorm, symNorm, mul_add]
    exact add_le_add (Real.sSup_le hub (mul_nonneg (abs_nonneg c) (symSupNorm_nonneg f)))
      (Real.sSup_le hq (mul_nonneg (abs_nonneg c) (symSeminorm_nonneg R hf.1 f)))⟩

private lemma sym_add (hf : IsSymHolder R ρ f) (hg : IsSymHolder R ρ g) :
    IsSymHolder R ρ (f + g) ∧ symNorm R ρ (f + g) ≤ symNorm R ρ f + symNorm R ρ g := by
  have hub : ∀ r ∈ range fun x ↦ |(f + g) x|, r ≤ symSupNorm f + symSupNorm g :=
    fun _ ⟨x, hr⟩ ↦ hr ▸ (abs_add_le (f x) (g x)).trans
      (add_le_add (le_csSup hf.2.1 ⟨x, rfl⟩) (le_csSup hg.2.1 ⟨x, rfl⟩))
  have hq : ∀ r ∈ range fun n : ℕ ↦ symVar R n (f + g) / ρ ^ n,
      r ≤ symSeminorm R ρ f + symSeminorm R ρ g := by
    rintro _ ⟨n, rfl⟩
    refine ((div_le_div_iff_of_pos_right (pow_pos hf.1 n)).mpr (symVar_le (add_nonneg
      (symVar_nonneg R n f) (symVar_nonneg R n g)) fun x y hxy ↦ by
        simp only [Pi.add_apply, add_sub_add_comm]
        exact (abs_add_le _ _).trans (add_le_add (le_csSup (bddAbove_symVar R hf.2.1 n)
          ⟨x, y, hxy, rfl⟩) (le_csSup (bddAbove_symVar R hg.2.1 n) ⟨x, y, hxy, rfl⟩)))).trans
      ((add_div _ _ _).le.trans (add_le_add (le_csSup hf.2.2 ⟨n, rfl⟩) (le_csSup hg.2.2 ⟨n, rfl⟩)))
  exact ⟨⟨hf.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, by
    rw [symNorm, symNorm, symNorm, add_add_add_comm]
    exact add_le_add (Real.sSup_le hub (add_nonneg (symSupNorm_nonneg f) (symSupNorm_nonneg g)))
      (Real.sSup_le hq (add_nonneg (symSeminorm_nonneg R hf.1 f) (symSeminorm_nonneg R hg.1 g)))⟩

private lemma sym_sub (hf : IsSymHolder R ρ f) (hg : IsSymHolder R ρ g) :
    IsSymHolder R ρ (f - g) ∧ symNorm R ρ (f - g) ≤ symNorm R ρ f + symNorm R ρ g := by
  rw [show f - g = f + (-1 : ℝ) • g by ext x; simp [sub_eq_add_neg]]
  have hs := sym_smul (-1) hg; rw [abs_neg, abs_one, one_mul] at hs
  have ha := sym_add hf hs.1; exact ⟨ha.1, ha.2.trans (add_le_add_right hs.2 _)⟩

private lemma sym_mul (hf : IsSymHolder R ρ f) (hg : IsSymHolder R ρ g) :
    IsSymHolder R ρ (f * g) ∧ symNorm R ρ (f * g) ≤ symNorm R ρ f * symNorm R ρ g := by
  have hub : ∀ r ∈ range fun x ↦ |(f * g) x|, r ≤ symSupNorm f * symSupNorm g := by
    rintro _ ⟨x, rfl⟩; simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (le_csSup hf.2.1 ⟨x, rfl⟩) (le_csSup hg.2.1 ⟨x, rfl⟩)
      (abs_nonneg _) (symSupNorm_nonneg f)
  have hq : ∀ r ∈ range fun n : ℕ ↦ symVar R n (f * g) / ρ ^ n,
      r ≤ symSeminorm R ρ f * symSupNorm g + symSupNorm f * symSeminorm R ρ g := by
    rintro _ ⟨n, rfl⟩
    refine ((div_le_div_iff_of_pos_right (pow_pos hf.1 n)).mpr (symVar_le (R := R) (f := f * g)
      (add_nonneg (mul_nonneg (symVar_nonneg R n f) (symSupNorm_nonneg g))
        (mul_nonneg (symSupNorm_nonneg f) (symVar_nonneg R n g))) fun x y hxy ↦ by
      rw [Pi.mul_apply, Pi.mul_apply,
        show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (le_csSup (bddAbove_symVar R hf.2.1 n) ⟨x, y, hxy, rfl⟩)
          (le_csSup hg.2.1 ⟨x, rfl⟩) (abs_nonneg _) (symVar_nonneg R n f)
      · rw [abs_mul]; exact mul_le_mul (le_csSup hf.2.1 ⟨y, rfl⟩)
          (le_csSup (bddAbove_symVar R hg.2.1 n) ⟨x, y, hxy, rfl⟩)
          (abs_nonneg _) (symSupNorm_nonneg f))).trans ?_
    rw [add_div, mul_div_right_comm, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_csSup hf.2.2 ⟨n, rfl⟩) (symSupNorm_nonneg g))
      (mul_le_mul_of_nonneg_left (le_csSup hg.2.2 ⟨n, rfl⟩) (symSupNorm_nonneg f))
  refine ⟨⟨hf.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, ?_⟩
  have h1 : symSupNorm (f * g) ≤ symSupNorm f * symSupNorm g :=
    Real.sSup_le hub (mul_nonneg (symSupNorm_nonneg f) (symSupNorm_nonneg g))
  have h2 : symSeminorm R ρ (f * g) ≤
      symSeminorm R ρ f * symSupNorm g + symSupNorm f * symSeminorm R ρ g :=
    Real.sSup_le hq (add_nonneg (mul_nonneg (symSeminorm_nonneg R hf.1 f) (symSupNorm_nonneg g))
      (mul_nonneg (symSupNorm_nonneg f) (symSeminorm_nonneg R hg.1 g)))
  rw [symNorm, symNorm, symNorm]
  nlinarith [symSeminorm_nonneg R hf.1 f, symSeminorm_nonneg R hg.1 g]

private lemma sym_mono (hρ : ρ₁ ≤ ρ₂) (hf : IsSymHolder R ρ₁ f) :
    IsSymHolder R ρ₂ f ∧ symSeminorm R ρ₂ f ≤ symSeminorm R ρ₁ f :=
  have hq : ∀ r ∈ range fun n : ℕ ↦ symVar R n f / ρ₂ ^ n, r ≤ symSeminorm R ρ₁ f :=
    fun _ ⟨n, hr⟩ ↦ hr ▸ (div_le_div_of_nonneg_left (symVar_nonneg R n f) (pow_pos hf.1 n)
      (pow_le_pow_left₀ hf.1.le hρ n)).trans (le_csSup hf.2.2 ⟨n, rfl⟩)
  ⟨⟨hf.1.trans_le hρ, hf.2.1, ⟨_, hq⟩⟩, Real.sSup_le hq (symSeminorm_nonneg R hf.1 f)⟩

private lemma sym_tendsto_zero (hf : IsSymHolder R ρ f) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ ↦ symSeminorm R ρ f * ρ ^ n) atTop (𝓝 0) := by
  simpa [mul_zero] using
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hf.1.le hρ1)

private lemma sym_continuous [TopologicalSpace X] (hf : IsSymHolder R ρ f) (hρ1 : ρ < 1)
    (hnhds : ∀ (x₀ : X) (N : ℕ), {x : X | R N x x₀} ∈ 𝓝 x₀) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := ((sym_tendsto_zero hf hρ1).eventually (gt_mem_nhds hε)).exists
  exact Filter.mem_of_superset (hnhds x₀ N) fun x hx ↦ by
    rw [Set.mem_ofPred_eq, Real.dist_eq]; exact (sym_abs_sub_le hf hx).trans_lt hN

private lemma sym_measurable {A : Type*} [Finite A] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] (hf : IsSymHolder R ρ f) (hρ1 : ρ < 1) (ι : ℕ → Type)
    [∀ N, Finite (ι N)] (π : ∀ N, X → (ι N → A)) (hπ : ∀ N, Measurable (π N))
    (hR : ∀ N x y, π N x = π N y → R N x y) : Measurable f := by
  classical
  let g : ∀ N, (ι N → A) → ℝ := fun N w ↦ if h : ∃ y : X, π N y = w then f h.choose else 0
  refine measurable_of_tendsto_metrizable (f := fun N ↦ g N ∘ π N)
    (fun N ↦ (show Measurable (g N) from fun s _ ↦ by
      rw [← Set.biUnion_of_singleton (g N ⁻¹' s)]
      exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ by
        rw [show ({w} : Set (ι N → A)) = ⋂ k : ι N, (fun u : ι N → A ↦ u k) ⁻¹' {w k} by
          ext u; simp [funext_iff]]
        exact MeasurableSet.iInter fun k ↦
          (measurableSet_singleton (w k)).preimage (measurable_pi_apply k)).comp (hπ N))
    (tendsto_pi_nhds.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [(sym_tendsto_zero hf hρ1).eventually (gt_mem_nhds hε)] with N hN
      have hex : ∃ y : X, π N y = π N x := ⟨x, rfl⟩
      rw [show (g N ∘ π N) x = f hex.choose from dite_eq_left hex, Real.dist_eq]
      exact (sym_abs_sub_le hf (hR N hex.choose x hex.choose_spec)).trans_lt hN)

private lemma sym_not_holder_point [DecidableEq X] (x₀ : X)
    (hseq : ∀ N : ℕ, ∃ y : X, y ≠ x₀ ∧ R N x₀ y) :
    ¬ IsSymHolder R (1 / 2) (fun x ↦ if x = x₀ then (1 : ℝ) else 0) := by
  set f : X → ℝ := fun x ↦ if x = x₀ then 1 else 0
  intro hf; rcases hf.2.2 with ⟨M, hM⟩; obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨y, hy_ne, hagr⟩ := hseq N
  have hvar : (1 : ℝ) ≤ symVar R N f :=
    le_csSup (bddAbove_symVar R hf.2.1 N) ⟨x₀, y, hagr, by simp [f, hy_ne]⟩
  have hpow : (2 : ℝ) ^ N ≤ symVar R N f / (1 / 2 : ℝ) ^ N := by
    rw [one_div, inv_pow, div_inv_eq_mul]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  linarith [show symVar R N f / (1 / 2 : ℝ) ^ N ≤ M from hM ⟨N, rfl⟩,
    show (N : ℝ) < (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self (n := N)]
end GenericSymbolicHelpers

section OneSidedSymbolicHolder
variable {A : Type*} {T : A → A → Prop} {ρ ρ₁ ρ₂ : ℝ} {f g : OneSidedMarkovSpace T → ℝ}

/-- One-sided cylinder agreement $x_k = y_k$ for all $k < n$. -/
def OneSidedAgreesUpTo (n : ℕ) (x y : OneSidedMarkovSpace T) : Prop :=
  ∀ k : ℕ, k < n → x.val k = y.val k

lemma oneSidedAgreesUpTo_def (n : ℕ) (x y : OneSidedMarkovSpace T) :
    OneSidedAgreesUpTo n x y = ∀ k : ℕ, k < n → x.val k = y.val k := rfl

@[simp, grind =] lemma oneSidedAgreesUpTo_iff {n : ℕ} {x y : OneSidedMarkovSpace T} :
    OneSidedAgreesUpTo n x y ↔ ∀ k : ℕ, k < n → x.val k = y.val k := Iff.rfl

/-- Uniform supremum norm $\|f\|_\infty = \sup_x |f(x)|$ on `OneSidedMarkovSpace T`. -/
noncomputable def oneSidedSupNorm (f : OneSidedMarkovSpace T → ℝ) : ℝ := sSup (range fun x ↦ |f x|)

lemma oneSidedSupNorm_def (f : OneSidedMarkovSpace T → ℝ) :
    oneSidedSupNorm f = sSup (range fun x ↦ |f x|) := rfl

/-- $n$-th cylinder variation $\mathrm{var}_n(f)$ on `OneSidedMarkovSpace T`. -/
noncomputable def oneSidedVar (n : ℕ) (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y ∧ r = |f x - f y|}

lemma oneSidedVar_def (n : ℕ) (f : OneSidedMarkovSpace T → ℝ) :
    oneSidedVar n f = sSup {r : ℝ | ∃ x y : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n x y ∧ r = |f x - f y|} := rfl

/-- One-sided $\rho$-Hölder seminorm $|f|_\rho = \sup_n \mathrm{var}_n(f)/\rho^n$. -/
noncomputable def oneSidedHolderSeminorm (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sSup (range fun n : ℕ ↦ oneSidedVar n f / ρ ^ n)

lemma oneSidedHolderSeminorm_def (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) :
    oneSidedHolderSeminorm ρ f = sSup (range fun n : ℕ ↦ oneSidedVar n f / ρ ^ n) := rfl

/-- Total one-sided $\rho$-Hölder norm $\|f\|_\rho = \|f\|_\infty + |f|_\rho$. -/
noncomputable def oneSidedHolderNorm (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  oneSidedSupNorm f + oneSidedHolderSeminorm ρ f

lemma oneSidedHolderNorm_def (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) :
    oneSidedHolderNorm ρ f = oneSidedSupNorm f + oneSidedHolderSeminorm ρ f := rfl

/-- One-sided symbolic $\rho$-Hölder regularity predicate on `OneSidedMarkovSpace T`. -/
def IsOneSidedHolder (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) : Prop :=
  0 < ρ ∧ BddAbove (range fun x ↦ |f x|) ∧ BddAbove (range fun n : ℕ ↦ oneSidedVar n f / ρ ^ n)

lemma isOneSidedHolder_def (ρ : ℝ) (f : OneSidedMarkovSpace T → ℝ) :
    IsOneSidedHolder ρ f = (0 < ρ ∧ BddAbove (range fun x ↦ |f x|) ∧
      BddAbove (range fun n : ℕ ↦ oneSidedVar n f / ρ ^ n)) := rfl

@[simp, grind =] lemma isOneSidedHolder_iff : IsOneSidedHolder ρ f ↔
    0 < ρ ∧ BddAbove (range fun x ↦ |f x|) ∧ BddAbove (range fun n : ℕ ↦ oneSidedVar n f / ρ ^ n) :=
  Iff.rfl

lemma oneSidedSupNorm_nonneg (f : OneSidedMarkovSpace T → ℝ) : 0 ≤ oneSidedSupNorm f :=
  symSupNorm_nonneg f

lemma oneSidedVar_nonneg (n : ℕ) (f : OneSidedMarkovSpace T → ℝ) : 0 ≤ oneSidedVar n f :=
  symVar_nonneg OneSidedAgreesUpTo n f

lemma oneSidedHolderSeminorm_nonneg (hρ : 0 < ρ) (f : OneSidedMarkovSpace T → ℝ) :
    0 ≤ oneSidedHolderSeminorm ρ f := symSeminorm_nonneg OneSidedAgreesUpTo hρ f

lemma oneSidedHolderNorm_nonneg (hρ : 0 < ρ) (f : OneSidedMarkovSpace T → ℝ) :
    0 ≤ oneSidedHolderNorm ρ f :=
  add_nonneg (oneSidedSupNorm_nonneg f) (oneSidedHolderSeminorm_nonneg hρ f)

@[simp] lemma oneSidedSupNorm_zero : oneSidedSupNorm (0 : OneSidedMarkovSpace T → ℝ) = 0 :=
  symSupNorm_zero

@[simp] lemma oneSidedVar_const (n : ℕ) (c : ℝ) :
    oneSidedVar n (fun _ : OneSidedMarkovSpace T ↦ c) = 0 := symVar_const OneSidedAgreesUpTo n c

@[simp] lemma oneSidedVar_zero (n : ℕ) : oneSidedVar n (0 : OneSidedMarkovSpace T → ℝ) = 0 :=
  oneSidedVar_const n 0

@[simp] lemma oneSidedHolderSeminorm_const (ρ c : ℝ) :
    oneSidedHolderSeminorm ρ (fun _ : OneSidedMarkovSpace T ↦ c) = 0 :=
  symSeminorm_const OneSidedAgreesUpTo ρ c

@[simp] lemma oneSidedHolderSeminorm_zero (ρ : ℝ) :
    oneSidedHolderSeminorm ρ (0 : OneSidedMarkovSpace T → ℝ) = 0 := oneSidedHolderSeminorm_const ρ 0

@[simp] lemma oneSidedHolderNorm_zero (ρ : ℝ) :
    oneSidedHolderNorm ρ (0 : OneSidedMarkovSpace T → ℝ) = 0 := by simp [oneSidedHolderNorm_def]

lemma isOneSidedHolder_const (hρ : 0 < ρ) (c : ℝ) :
    IsOneSidedHolder ρ (fun _ : OneSidedMarkovSpace T ↦ c) :=
  isSymHolder_const OneSidedAgreesUpTo hρ c

lemma isOneSidedHolder_zero (hρ : 0 < ρ) :
    IsOneSidedHolder ρ (0 : OneSidedMarkovSpace T → ℝ) := isOneSidedHolder_const hρ 0

lemma abs_apply_le_oneSidedSupNorm (hf : IsOneSidedHolder ρ f) (x : OneSidedMarkovSpace T) :
    |f x| ≤ oneSidedSupNorm f := le_csSup hf.2.1 ⟨x, rfl⟩

lemma abs_sub_le_oneSidedHolderSeminorm_mul_pow (hf : IsOneSidedHolder ρ f) {n : ℕ}
    {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo n x y) :
    |f x - f y| ≤ oneSidedHolderSeminorm ρ f * ρ ^ n := sym_abs_sub_le hf hxy

lemma IsOneSidedHolder.smul (c : ℝ) (hf : IsOneSidedHolder ρ f) : IsOneSidedHolder ρ (c • f) :=
  (sym_smul c hf).1

lemma oneSidedHolderNorm_smul_le (c : ℝ) (hf : IsOneSidedHolder ρ f) :
    oneSidedHolderNorm ρ (c • f) ≤ |c| * oneSidedHolderNorm ρ f := (sym_smul c hf).2

lemma IsOneSidedHolder.add (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    IsOneSidedHolder ρ (f + g) := (sym_add hf hg).1

lemma oneSidedHolderNorm_add_le (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    oneSidedHolderNorm ρ (f + g) ≤ oneSidedHolderNorm ρ f + oneSidedHolderNorm ρ g :=
  (sym_add hf hg).2

lemma IsOneSidedHolder.sub (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    IsOneSidedHolder ρ (f - g) := (sym_sub hf hg).1

lemma oneSidedHolderNorm_sub_le (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    oneSidedHolderNorm ρ (f - g) ≤ oneSidedHolderNorm ρ f + oneSidedHolderNorm ρ g :=
  (sym_sub hf hg).2

/-- Multiplicative closure of `Dynamics.IsOneSidedHolder`. -/
theorem IsOneSidedHolder.mul (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    IsOneSidedHolder ρ (f * g) := (sym_mul hf hg).1

/-- Banach algebra submultiplicativity $\|f g\|_\rho \le \|f\|_\rho \|g\|_\rho$. -/
theorem oneSidedHolderNorm_mul_le (hf : IsOneSidedHolder ρ f) (hg : IsOneSidedHolder ρ g) :
    oneSidedHolderNorm ρ (f * g) ≤ oneSidedHolderNorm ρ f * oneSidedHolderNorm ρ g :=
  (sym_mul hf hg).2

lemma oneSidedHolderSeminorm_anti (hρ : ρ₁ ≤ ρ₂) (hf : IsOneSidedHolder ρ₁ f) :
    oneSidedHolderSeminorm ρ₂ f ≤ oneSidedHolderSeminorm ρ₁ f := (sym_mono hρ hf).2

lemma IsOneSidedHolder.mono (hρ : ρ₁ ≤ ρ₂) (hf : IsOneSidedHolder ρ₁ f) :
    IsOneSidedHolder ρ₂ f := (sym_mono hρ hf).1

lemma oneSidedHolderNorm_anti (hρ : ρ₁ ≤ ρ₂) (hf : IsOneSidedHolder ρ₁ f) :
    oneSidedHolderNorm ρ₂ f ≤ oneSidedHolderNorm ρ₁ f :=
  add_le_add_right (oneSidedHolderSeminorm_anti hρ hf) (oneSidedSupNorm f)

/-- Every one-sided $\rho$-Hölder function with $\rho < 1$ over discrete $A$ is continuous. -/
theorem IsOneSidedHolder.continuous [TopologicalSpace A] [DiscreteTopology A]
    (hf : IsOneSidedHolder ρ f) (hρ1 : ρ < 1) : Continuous f :=
  sym_continuous hf hρ1 fun x₀ N ↦ Filter.mem_of_superset
    ((isOpen_iInter_of_finite fun k : Fin N ↦ ((continuous_apply k.val).comp continuous_subtypeVal :
      Continuous fun x : OneSidedMarkovSpace T ↦ x.val k.val).isOpen_preimage {x₀.val k.val}
        (isOpen_discrete _)).mem_nhds (mem_iInter.mpr fun _ ↦ rfl))
    fun _ hx k hk ↦ mem_iInter.mp hx ⟨k, hk⟩

/-- Measurability of one-sided $\rho$-Hölder functions ($\rho < 1$) over finite $A$. -/
theorem IsOneSidedHolder.measurable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : IsOneSidedHolder ρ f) (hρ1 : ρ < 1) : Measurable f :=
  sym_measurable hf hρ1 Fin (fun _ x k ↦ x.val k.val)
    (fun _ ↦ Measurable.of_eval fun k ↦ measurable_val_apply_oneSided T k.val)
    (fun _ _ _ h k hk ↦ congrFun h ⟨k, hk⟩)

/-- Integrability of one-sided $\rho$-Hölder functions ($\rho < 1$) for finite measures. -/
theorem IsOneSidedHolder.integrable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : IsOneSidedHolder ρ f) (hρ1 : ρ < 1) (μ : Measure (OneSidedMarkovSpace T))
    [IsFiniteMeasure μ] : Integrable f μ :=
  .of_bound (hf.measurable hρ1).aestronglyMeasurable (oneSidedSupNorm f)
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_apply_le_oneSidedSupNorm hf x))

/-- Strictly positive $\rho$-Hölder functions ($\rho < 1$) on finite $A$ are bounded below. -/
theorem exists_pos_le_of_isOneSidedHolder [Finite A] {h : OneSidedMarkovSpace T → ℝ}
    (hh : IsOneSidedHolder ρ h) (hρ1 : ρ < 1) (hpos : ∀ x, 0 < h x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ h x := by
  let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  rcases isEmpty_or_nonempty (OneSidedMarkovSpace T) with hemp | _
  · exact ⟨1, zero_lt_one, hemp.elim⟩
  · obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hh.continuous hρ1).continuousOn
    exact ⟨h x₀, hpos x₀, fun x ↦ hmin (mem_univ x)⟩

/-- Every finite cylinder indicator on `OneSidedMarkovSpace T` is $\rho$-Hölder for $\rho > 0$. -/
theorem isOneSidedHolder_indicator_cylinder (hρ : 0 < ρ) {N : ℕ} (w : Fin N → A) :
    IsOneSidedHolder (T :=
        T) ρ (Set.indicator {x | ∀ k : Fin N, x.val k.val = w k} (fun _ ↦ 1)) := by
  set s : Set (OneSidedMarkovSpace T) := {x | ∀ k : Fin N, x.val k.val = w k}
  set f : OneSidedMarkovSpace T → ℝ := s.indicator (fun _ ↦ 1)
  have hsup : BddAbove (range fun x ↦ |f x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ s <;> simp [f, hx]⟩
  refine ⟨hρ, hsup, ⟨2 * oneSidedSupNorm f / min 1 (ρ ^ N), ?_⟩⟩
  rintro _ ⟨n, rfl⟩; dsimp only; by_cases hn : N ≤ n
  · have hvar0 : oneSidedVar n f = 0 := le_antisymm (symVar_le le_rfl fun x y hxy ↦ by
      have hiff : x ∈ s ↔ y ∈ s :=
          forall_congr' fun k ↦ by rw [hxy k.val (lt_of_lt_of_le k.isLt hn)]
      by_cases hx : x ∈ s <;> simp [f, hx, hiff.mp, mt hiff.mpr]) (oneSidedVar_nonneg n f)
    rw [hvar0, zero_div]
    exact div_nonneg (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg f))
      (le_min zero_le_one (pow_nonneg hρ.le N))
  · refine div_le_div₀ (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg f))
      (symVar_le_two_mul_supNorm OneSidedAgreesUpTo hsup n) (lt_min zero_lt_one (pow_pos hρ N)) ?_
    rcases le_or_gt 1 ρ with h1 | h1
    · exact (min_le_left _ _).trans (one_le_pow₀ h1)
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hρ.le h1.le (Nat.lt_of_not_ge hn).le)
end OneSidedSymbolicHolder

section TwoSidedSymbolicHolder
variable {A : Type*} {T : A → A → Prop} {ρ ρ₁ ρ₂ : ℝ} {f g : TwoSidedMarkovSpace T → ℝ}

/-- Symmetric cylinder agreement $\omega_1(k) = \omega_2(k)$ for all $|k| \le n$. -/
def TwoSidedAgreesUpTo (n : ℕ) (ω₁ ω₂ : TwoSidedMarkovSpace T) : Prop :=
  ∀ k : ℤ, |k| ≤ (n : ℤ) → ω₁.val k = ω₂.val k

lemma twoSidedAgreesUpTo_def (n : ℕ) (ω₁ ω₂ : TwoSidedMarkovSpace T) :
    TwoSidedAgreesUpTo n ω₁ ω₂ = ∀ k : ℤ, |k| ≤ (n : ℤ) → ω₁.val k = ω₂.val k := rfl

@[simp, grind =] lemma twoSidedAgreesUpTo_iff {n : ℕ} {ω₁ ω₂ : TwoSidedMarkovSpace T} :
    TwoSidedAgreesUpTo n ω₁ ω₂ ↔ ∀ k : ℤ, |k| ≤ (n : ℤ) → ω₁.val k = ω₂.val k := Iff.rfl

/-- Symmetric agreement up to $n$ implies one-sided agreement up to $n$ under $\pi_+$. -/
theorem agreesUpTo_twoSidedToOneSided {n : ℕ} {ω₁ ω₂ : TwoSidedMarkovSpace T}
    (h : TwoSidedAgreesUpTo n ω₁ ω₂) :
    OneSidedAgreesUpTo n (twoSidedToOneSided T ω₁) (twoSidedToOneSided T ω₂) :=
  fun k hk ↦ h (k : ℤ) ((abs_of_nonneg (Nat.cast_nonneg k)).trans_le (Nat.cast_le.mpr hk.le))

/-- Uniform supremum norm $\|f\|_\infty = \sup_\omega |f(\omega)|$ on `TwoSidedMarkovSpace T`. -/
noncomputable def twoSidedSupNorm (f : TwoSidedMarkovSpace T → ℝ) : ℝ := sSup (range fun ω ↦ |f ω|)

lemma twoSidedSupNorm_def (f : TwoSidedMarkovSpace T → ℝ) :
    twoSidedSupNorm f = sSup (range fun ω ↦ |f ω|) := rfl

/-- $n$-th symmetric variation $\mathrm{var}_n^\pm(f)$ on `TwoSidedMarkovSpace T`. -/
noncomputable def twoSidedVar (n : ℕ) (f : TwoSidedMarkovSpace T → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ω₁ ω₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n ω₁ ω₂ ∧ r = |f ω₁ - f ω₂|}

lemma twoSidedVar_def (n : ℕ) (f : TwoSidedMarkovSpace T → ℝ) :
    twoSidedVar n f = sSup {r : ℝ | ∃ ω₁ ω₂ : TwoSidedMarkovSpace T,
      TwoSidedAgreesUpTo n ω₁ ω₂ ∧ r = |f ω₁ - f ω₂|} := rfl

/-- Two-sided $\rho$-Hölder seminorm $|f|_\rho = \sup_n \mathrm{var}_n^\pm(f)/\rho^n$. -/
noncomputable def twoSidedHolderSeminorm (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) : ℝ :=
  sSup (range fun n : ℕ ↦ twoSidedVar n f / ρ ^ n)

lemma twoSidedHolderSeminorm_def (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) :
    twoSidedHolderSeminorm ρ f = sSup (range fun n : ℕ ↦ twoSidedVar n f / ρ ^ n) := rfl

/-- Total two-sided $\rho$-Hölder norm $\|f\|_\rho = \|f\|_\infty + |f|_\rho$. -/
noncomputable def twoSidedHolderNorm (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) : ℝ :=
  twoSidedSupNorm f + twoSidedHolderSeminorm ρ f

lemma twoSidedHolderNorm_def (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) :
    twoSidedHolderNorm ρ f = twoSidedSupNorm f + twoSidedHolderSeminorm ρ f := rfl

/-- Two-sided symbolic $\rho$-Hölder regularity predicate on `TwoSidedMarkovSpace T`. -/
def IsTwoSidedHolder (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) : Prop :=
  0 < ρ ∧ BddAbove (range fun ω ↦ |f ω|) ∧ BddAbove (range fun n : ℕ ↦ twoSidedVar n f / ρ ^ n)

lemma isTwoSidedHolder_def (ρ : ℝ) (f : TwoSidedMarkovSpace T → ℝ) :
    IsTwoSidedHolder ρ f = (0 < ρ ∧ BddAbove (range fun ω ↦ |f ω|) ∧
      BddAbove (range fun n : ℕ ↦ twoSidedVar n f / ρ ^ n)) := rfl

@[simp, grind =] lemma isTwoSidedHolder_iff : IsTwoSidedHolder ρ f ↔
    0 < ρ ∧ BddAbove (range fun ω ↦ |f ω|) ∧ BddAbove (range fun n : ℕ ↦ twoSidedVar n f / ρ ^ n) :=
  Iff.rfl

lemma twoSidedSupNorm_nonneg (f : TwoSidedMarkovSpace T → ℝ) : 0 ≤ twoSidedSupNorm f :=
  symSupNorm_nonneg f

lemma twoSidedVar_nonneg (n : ℕ) (f : TwoSidedMarkovSpace T → ℝ) : 0 ≤ twoSidedVar n f :=
  symVar_nonneg TwoSidedAgreesUpTo n f

lemma twoSidedHolderSeminorm_nonneg (hρ : 0 < ρ) (f : TwoSidedMarkovSpace T → ℝ) :
    0 ≤ twoSidedHolderSeminorm ρ f := symSeminorm_nonneg TwoSidedAgreesUpTo hρ f

lemma twoSidedHolderNorm_nonneg (hρ : 0 < ρ) (f : TwoSidedMarkovSpace T → ℝ) :
    0 ≤ twoSidedHolderNorm ρ f :=
  add_nonneg (twoSidedSupNorm_nonneg f) (twoSidedHolderSeminorm_nonneg hρ f)

@[simp] lemma twoSidedSupNorm_zero : twoSidedSupNorm (0 : TwoSidedMarkovSpace T → ℝ) = 0 :=
  symSupNorm_zero

@[simp] lemma twoSidedVar_const (n : ℕ) (c : ℝ) :
    twoSidedVar n (fun _ : TwoSidedMarkovSpace T ↦ c) = 0 := symVar_const TwoSidedAgreesUpTo n c

@[simp] lemma twoSidedVar_zero (n : ℕ) : twoSidedVar n (0 : TwoSidedMarkovSpace T → ℝ) = 0 :=
  twoSidedVar_const n 0

@[simp] lemma twoSidedHolderSeminorm_const (ρ c : ℝ) :
    twoSidedHolderSeminorm ρ (fun _ : TwoSidedMarkovSpace T ↦ c) = 0 :=
  symSeminorm_const TwoSidedAgreesUpTo ρ c

@[simp] lemma twoSidedHolderSeminorm_zero (ρ : ℝ) :
    twoSidedHolderSeminorm ρ (0 : TwoSidedMarkovSpace T → ℝ) = 0 := twoSidedHolderSeminorm_const ρ 0

@[simp] lemma twoSidedHolderNorm_zero (ρ : ℝ) :
    twoSidedHolderNorm ρ (0 : TwoSidedMarkovSpace T → ℝ) = 0 := by simp [twoSidedHolderNorm_def]

lemma isTwoSidedHolder_const (hρ : 0 < ρ) (c : ℝ) :
    IsTwoSidedHolder ρ (fun _ : TwoSidedMarkovSpace T ↦ c) :=
  isSymHolder_const TwoSidedAgreesUpTo hρ c

lemma isTwoSidedHolder_zero (hρ : 0 < ρ) :
    IsTwoSidedHolder ρ (0 : TwoSidedMarkovSpace T → ℝ) := isTwoSidedHolder_const hρ 0

lemma abs_apply_le_twoSidedSupNorm (hf : IsTwoSidedHolder ρ f) (ω : TwoSidedMarkovSpace T) :
    |f ω| ≤ twoSidedSupNorm f := le_csSup hf.2.1 ⟨ω, rfl⟩

lemma abs_sub_le_twoSidedHolderSeminorm_mul_pow (hf : IsTwoSidedHolder ρ f) {n : ℕ}
    {ω₁ ω₂ : TwoSidedMarkovSpace T} (hω : TwoSidedAgreesUpTo n ω₁ ω₂) :
    |f ω₁ - f ω₂| ≤ twoSidedHolderSeminorm ρ f * ρ ^ n := sym_abs_sub_le hf hω

lemma IsTwoSidedHolder.smul (c : ℝ) (hf : IsTwoSidedHolder ρ f) : IsTwoSidedHolder ρ (c • f) :=
  (sym_smul c hf).1

lemma twoSidedHolderNorm_smul_le (c : ℝ) (hf : IsTwoSidedHolder ρ f) :
    twoSidedHolderNorm ρ (c • f) ≤ |c| * twoSidedHolderNorm ρ f := (sym_smul c hf).2

lemma IsTwoSidedHolder.add (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    IsTwoSidedHolder ρ (f + g) := (sym_add hf hg).1

lemma twoSidedHolderNorm_add_le (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    twoSidedHolderNorm ρ (f + g) ≤ twoSidedHolderNorm ρ f + twoSidedHolderNorm ρ g :=
  (sym_add hf hg).2

lemma IsTwoSidedHolder.sub (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    IsTwoSidedHolder ρ (f - g) := (sym_sub hf hg).1

lemma twoSidedHolderNorm_sub_le (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    twoSidedHolderNorm ρ (f - g) ≤ twoSidedHolderNorm ρ f + twoSidedHolderNorm ρ g :=
  (sym_sub hf hg).2

/-- Multiplicative closure of `Dynamics.IsTwoSidedHolder`. -/
theorem IsTwoSidedHolder.mul (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    IsTwoSidedHolder ρ (f * g) := (sym_mul hf hg).1

/-- Banach algebra submultiplicativity $\|f g\|_\rho \le \|f\|_\rho \|g\|_\rho$ on two-sided
Markov shifts. -/
theorem twoSidedHolderNorm_mul_le (hf : IsTwoSidedHolder ρ f) (hg : IsTwoSidedHolder ρ g) :
    twoSidedHolderNorm ρ (f * g) ≤ twoSidedHolderNorm ρ f * twoSidedHolderNorm ρ g :=
  (sym_mul hf hg).2

lemma twoSidedHolderSeminorm_anti (hρ : ρ₁ ≤ ρ₂) (hf : IsTwoSidedHolder ρ₁ f) :
    twoSidedHolderSeminorm ρ₂ f ≤ twoSidedHolderSeminorm ρ₁ f := (sym_mono hρ hf).2

lemma IsTwoSidedHolder.mono (hρ : ρ₁ ≤ ρ₂) (hf : IsTwoSidedHolder ρ₁ f) :
    IsTwoSidedHolder ρ₂ f := (sym_mono hρ hf).1

lemma twoSidedHolderNorm_anti (hρ : ρ₁ ≤ ρ₂) (hf : IsTwoSidedHolder ρ₁ f) :
    twoSidedHolderNorm ρ₂ f ≤ twoSidedHolderNorm ρ₁ f :=
  add_le_add_right (twoSidedHolderSeminorm_anti hρ hf) (twoSidedSupNorm f)

private lemma twoSided_comp {h : OneSidedMarkovSpace T → ℝ} (hh : IsOneSidedHolder ρ h) :
    IsTwoSidedHolder ρ (fun ω ↦ h (twoSidedToOneSided T ω)) ∧
      twoSidedHolderNorm ρ (fun ω ↦ h (twoSidedToOneSided T ω)) ≤ oneSidedHolderNorm ρ h := by
  have hub : ∀ r ∈ range fun ω ↦ |h (twoSidedToOneSided T ω)|, r ≤ oneSidedSupNorm h :=
    fun _ ⟨_, hr⟩ ↦ hr ▸ abs_apply_le_oneSidedSupNorm hh _
  have hq : ∀ r ∈ range fun n : ℕ ↦ twoSidedVar n (fun ω ↦ h (twoSidedToOneSided T ω)) / ρ ^ n,
      r ≤ oneSidedHolderSeminorm ρ h := by
    rintro _ ⟨n, rfl⟩
    exact ((div_le_div_iff_of_pos_right (pow_pos hh.1 n)).mpr (symVar_le (oneSidedVar_nonneg n h)
      fun _ _ hω ↦ le_csSup (bddAbove_symVar OneSidedAgreesUpTo hh.2.1 n)
        ⟨_, _, agreesUpTo_twoSidedToOneSided hω, rfl⟩)).trans (le_csSup hh.2.2 ⟨n, rfl⟩)
  exact ⟨⟨hh.1, ⟨_, hub⟩, ⟨_, hq⟩⟩, add_le_add (Real.sSup_le hub (oneSidedSupNorm_nonneg h))
    (Real.sSup_le hq (oneSidedHolderSeminorm_nonneg hh.1 h))⟩

/-- Pullback along `twoSidedToOneSided` maps one-sided to two-sided $\rho$-Hölder functions. -/
theorem IsOneSidedHolder.twoSidedComp {h : OneSidedMarkovSpace T → ℝ} (hh : IsOneSidedHolder ρ h) :
    IsTwoSidedHolder ρ (fun ω ↦ h (twoSidedToOneSided T ω)) := (twoSided_comp hh).1

/-- Norm contraction $\|h \circ \pi_+\|_\rho \le \|h\|_\rho$ for one-sided $\rho$-Hölder $h$. -/
theorem twoSidedHolderNorm_comp_le {h : OneSidedMarkovSpace T → ℝ} (hh : IsOneSidedHolder ρ h) :
    twoSidedHolderNorm ρ (fun ω ↦ h (twoSidedToOneSided T ω)) ≤ oneSidedHolderNorm ρ h :=
  (twoSided_comp hh).2

/-- Every two-sided $\rho$-Hölder function with $\rho < 1$ over discrete $A$ is continuous. -/
theorem IsTwoSidedHolder.continuous [TopologicalSpace A] [DiscreteTopology A]
    (hf : IsTwoSidedHolder ρ f) (hρ1 : ρ < 1) : Continuous f :=
  sym_continuous hf hρ1 fun ω₀ N ↦ Filter.mem_of_superset
    ((isOpen_biInter_finset fun k (_ : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
      ((continuous_apply k).comp continuous_subtypeVal :
        Continuous fun ω : TwoSidedMarkovSpace T ↦ ω.val k).isOpen_preimage {ω₀.val k}
          (isOpen_discrete _)).mem_nhds (mem_iInter₂.mpr fun _ _ ↦ rfl))
    fun _ hω k hk ↦ mem_iInter₂.mp hω k (Finset.mem_Icc.mpr (abs_le.mp hk))

/-- Measurability of two-sided $\rho$-Hölder functions ($\rho < 1$) over finite $A$. -/
theorem IsTwoSidedHolder.measurable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : IsTwoSidedHolder ρ f) (hρ1 : ρ < 1) : Measurable f :=
  sym_measurable hf hρ1 (fun N ↦ Fin (2 * N + 1)) (fun N ω j ↦ ω.val (-(N : ℤ) + (j.val : ℤ)))
    (fun N ↦ Measurable.of_eval fun j ↦ measurable_val_apply_twoSided T (-(N : ℤ) + (j.val : ℤ)))
    (fun N _ _ h k hk ↦ by
      have := abs_le.mp hk; let j : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
      simpa only [show -(N : ℤ) + (j.val : ℤ) = k by dsimp [j]; omega] using congrFun h j)

/-- Integrability of two-sided $\rho$-Hölder functions ($\rho < 1$) for finite measures. -/
theorem IsTwoSidedHolder.integrable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : IsTwoSidedHolder ρ f) (hρ1 : ρ < 1) (μ : Measure (TwoSidedMarkovSpace T))
    [IsFiniteMeasure μ] : Integrable f μ :=
  .of_bound (hf.measurable hρ1).aestronglyMeasurable (twoSidedSupNorm f)
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_apply_le_twoSidedSupNorm hf ω))
end TwoSidedSymbolicHolder

section SymbolicHolderWitnesses
/-- Non-constant `IsOneSidedHolder (1 / 2)` witness on `OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem exists_nontrivial_isOneSidedHolder :
    ∃ f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ,
      (∃ x y, f x ≠ f y) ∧ IsOneSidedHolder (1 / 2) f :=
  ⟨Set.indicator {x | ∀ k : Fin 1, x.val k.val = 0} (fun _ ↦ 1),
    ⟨constOneSidedFull 0, constOneSidedFull 1, by
      rw [indicator_of_mem (fun _ ↦ rfl), indicator_of_notMem (by simp)]; exact one_ne_zero⟩,
    isOneSidedHolder_indicator_cylinder (by norm_num) (fun _ : Fin 1 ↦ (0 : Fin 2))⟩

/-- Point indicator at `constOneSidedFull 0` fails `IsOneSidedHolder (1 / 2)`. -/
theorem exists_nontrivial_not_isOneSidedHolder :
    ∃ f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ, ¬ IsOneSidedHolder (1 / 2) f := by
  classical
  exact ⟨fun x ↦ if x = constOneSidedFull 0 then 1 else 0,
    sym_not_holder_point (R := OneSidedAgreesUpTo) (constOneSidedFull 0) fun N ↦
      ⟨⟨fun k ↦ if k < N then 0 else 1, fun _ ↦ trivial⟩,
        fun h ↦ by simpa using congrFun (congrArg Subtype.val h) N, fun k hk ↦ by simp [hk]⟩⟩

/-- Non-constant `IsTwoSidedHolder (1 / 2)` witness on `TwoSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem exists_nontrivial_isTwoSidedHolder :
    ∃ f : TwoSidedMarkovSpace (FullRel (Fin 2)) → ℝ,
      (∃ ω₁ ω₂, f ω₁ ≠ f ω₂) ∧ IsTwoSidedHolder (1 / 2) f :=
  ⟨fun ω ↦ Set.indicator {x : OneSidedMarkovSpace (FullRel (Fin 2)) | ∀ k : Fin 1, x.val k.val = 0}
      (fun _ ↦ 1) (twoSidedToOneSided (FullRel (Fin 2)) ω),
    ⟨constTwoSidedFull 0, constTwoSidedFull 1, by
      dsimp only; rw [indicator_of_mem (fun _ ↦ rfl), indicator_of_notMem (by simp)]; norm_num⟩,
    (isOneSidedHolder_indicator_cylinder (by norm_num) (fun _ : Fin 1 ↦ (0 : Fin 2))).twoSidedComp⟩

/-- Point indicator at `constTwoSidedFull 0` fails `IsTwoSidedHolder (1 / 2)`. -/
theorem exists_nontrivial_not_isTwoSidedHolder :
    ∃ f : TwoSidedMarkovSpace (FullRel (Fin 2)) → ℝ, ¬ IsTwoSidedHolder (1 / 2) f := by
  classical
  exact ⟨fun ω ↦ if ω = constTwoSidedFull 0 then 1 else 0,
    sym_not_holder_point (R := TwoSidedAgreesUpTo) (constTwoSidedFull 0) fun N ↦
      ⟨⟨fun k ↦ if |k| ≤ (N : ℤ) then 0 else 1, fun _ ↦ trivial⟩, fun h ↦ by
        simpa [abs_of_pos (by omega : (0 : ℤ) < N + 1)] using
          congrFun (congrArg Subtype.val h) ((N : ℤ) + 1), fun k hk ↦ by simp [hk]⟩⟩

/-- Negative witness for `Dynamics.IsOneSidedMarkovAdmissible`: the constant `0` sequence is
inadmissible for `SwapRel` on `Fin 2`. -/
theorem not_isOneSidedMarkovAdmissible_const_zero_swapRel :
    ¬ IsOneSidedMarkovAdmissible SwapRel (fun _ : ℕ ↦ (0 : Fin 2)) :=
  fun h ↦ h 0 rfl
end SymbolicHolderWitnesses

end Dynamics
