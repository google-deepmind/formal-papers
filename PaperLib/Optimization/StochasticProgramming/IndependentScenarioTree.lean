module

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite Independent Scenario Trees and Block-Separable Recourse Matrices

Reusable, universe-polymorphic theory of finite independent scenario trees and block-separable
recourse matrix systems, extending `PaperLib.Optimization.StochasticProgramming.Basic` in
`namespace Optimization`.

1. **Finite independent scenario trees (`Optimization.ScenarioNode`, `Optimization.scenarioRoot`,
   `Optimization.scenarioParent`, `Optimization.scenarioLast`, `Optimization.scenarioAppend`,
   `Optimization.scenarioEquivSucc`, `Optimization.scenarioProb`)**: dependent-tuple nodes of
   depth `k ≤ H` over stage alphabets `Ξ : Fin H → Type u`, parent/child navigation, successor
   product equivalence, product node probabilities with nonnegativity, unit mass
   (`Optimization.sum_scenarioProb_eq_one`), and recursive summation over children
   (`Optimization.sum_scenarioNode_succ`).
2. **Block-separable matrix characterization (`Optimization.blockTriangular_mulVec_eq_iff`,
   `Optimization.blockSeparable_mulVec_eq_iff`, `Optimization.blockTriangular_mulVec_le_iff`,
   `Optimization.blockSeparable_mulVec_le_iff`)**: exact decoupling of block-lower-triangular and
   block-diagonal recourse systems `W *ᵥ (z, y) = b - T *ᵥ (zPrev, yPrev)` (and `≤`), showing that
   the previous detailed decision `yPrev` drops out completely.

## Main declarations

- **Scenario trees**: `ScenarioNode`, `scenarioRoot`, `scenarioRoot_eq_of_zero`,
  `scenarioParent`, `scenarioParent_def`, `scenarioParent_apply`, `scenarioLast`,
  `scenarioLast_def`, `scenarioLast_apply`, `scenarioAppend`, `scenarioAppend_def`,
  `scenarioAppend_castSucc`, `scenarioAppend_last`, `scenarioParent_append`,
  `scenarioLast_append`, `scenarioAppend_parent_last`, `scenarioEquivSucc`,
  `scenarioEquivSucc_apply`, `scenarioEquivSucc_symm_apply`, `scenarioProb`,
  `scenarioProb_def`, `scenarioProb_apply`, `scenarioProb_nonneg`, `scenarioProb_zero`,
  `scenarioProb_append`, `sum_scenarioNode_succ`, `sum_scenarioProb_eq_one`,
  `isProbWeights_scenarioProb`.
- **Block-separable matrices**: `blockTriangular_mulVec_eq_iff`,
  `blockSeparable_mulVec_eq_iff`, `blockTriangular_mulVec_le_iff`,
  `blockSeparable_mulVec_le_iff`.

## References

* Si Zhang, Paul Mingzheng Tang, Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem with
  Bounded Flexibility and Demand Uncertainty*, arXiv:2505.22124 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Optimization

universe u

/-! ### 1. Finite independent scenario tree -/

section ScenarioTree

variable {H : ℕ} {Ξ : Fin H → Type u}

/-- A depth-`k` node (`k ≤ H`) in the finite independent scenario tree with stage realization
alphabets `Ξ : Fin H → Type u`, represented as a dependent tuple of realizations for stages
`0, ..., k - 1`. -/
abbrev ScenarioNode (Ξ : Fin H → Type u) (k : ℕ) (hk : k ≤ H) : Type u :=
  ∀ i : Fin k, Ξ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- The unique root node at depth `0` of the scenario tree. -/
def scenarioRoot (Ξ : Fin H → Type u) : ScenarioNode Ξ 0 (Nat.zero_le H) :=
  fun i ↦ Fin.elim0 i

/-- Every depth-`0` scenario node equals `scenarioRoot Ξ`. -/
theorem scenarioRoot_eq_of_zero (ω : ScenarioNode Ξ 0 (Nat.zero_le H)) :
    ω = scenarioRoot Ξ := by
  funext i
  exact Fin.elim0 i

/-- Parent of a depth-`k + 1` scenario node obtained by dropping the last stage realization. -/
def scenarioParent {k : ℕ} {hk : k + 1 ≤ H} (ω : ScenarioNode Ξ (k + 1) hk) :
    ScenarioNode Ξ k (Nat.le_of_succ_le hk) :=
  fun i ↦ ω i.castSucc

lemma scenarioParent_def {k : ℕ} {hk : k + 1 ≤ H} (ω : ScenarioNode Ξ (k + 1) hk) :
    scenarioParent ω = fun (i : Fin k) ↦ ω i.castSucc := rfl

@[simp, grind =] lemma scenarioParent_apply {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ (k + 1) hk) (i : Fin k) :
    scenarioParent ω i = ω i.castSucc := rfl

/-- Last-stage realization of a depth-`k + 1` scenario node. -/
def scenarioLast {k : ℕ} {hk : k + 1 ≤ H} (ω : ScenarioNode Ξ (k + 1) hk) : Ξ ⟨k, hk⟩ :=
  ω (Fin.last k)

lemma scenarioLast_def {k : ℕ} {hk : k + 1 ≤ H} (ω : ScenarioNode Ξ (k + 1) hk) :
    scenarioLast ω = ω (Fin.last k) := rfl

@[simp, grind =] lemma scenarioLast_apply {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ (k + 1) hk) :
    scenarioLast ω = ω (Fin.last k) := rfl

/-- Appends a stage-`k` realization `ξ : Ξ ⟨k, hk⟩` to a depth-`k` scenario node `ω`, producing a
depth-`k + 1` child node. -/
def scenarioAppend {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    ScenarioNode Ξ (k + 1) hk :=
  Fin.snoc (α := fun i : Fin (k + 1) ↦ Ξ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ω ξ

lemma scenarioAppend_def {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    scenarioAppend (hk := hk) ω ξ =
      Fin.snoc (α := fun i : Fin (k + 1) ↦ Ξ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ω ξ := rfl

@[simp, grind =] lemma scenarioAppend_castSucc {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) (i : Fin k) :
    scenarioAppend (hk := hk) ω ξ i.castSucc = ω i := by
  rw [scenarioAppend_def, Fin.snoc_castSucc]

@[simp, grind =] lemma scenarioAppend_last {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    scenarioAppend (hk := hk) ω ξ (Fin.last k) = ξ := by
  rw [scenarioAppend_def, Fin.snoc_last]

@[simp, grind =] lemma scenarioParent_append {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    scenarioParent (scenarioAppend (hk := hk) ω ξ) = ω := by
  funext i
  exact scenarioAppend_castSucc ω ξ i

@[grind =] lemma scenarioLast_append {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    scenarioLast (scenarioAppend (hk := hk) ω ξ) = ξ :=
  scenarioAppend_last ω ξ

@[grind =] lemma scenarioAppend_parent_last {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ (k + 1) hk) :
    scenarioAppend (hk := hk) (scenarioParent ω) (scenarioLast ω) = ω := by
  rw [scenarioAppend_def]
  exact Fin.snoc_init_self ω

/-- Equivalence decomposing depth-`k + 1` scenario nodes into parent depth-`k` nodes paired with
their stage-`k` realization. -/
def scenarioEquivSucc (Ξ : Fin H → Type u) (k : ℕ) (hk : k + 1 ≤ H) :
    ScenarioNode Ξ (k + 1) hk ≃ ScenarioNode Ξ k (Nat.le_of_succ_le hk) × Ξ ⟨k, hk⟩ where
  toFun ω := (scenarioParent ω, scenarioLast ω)
  invFun p := scenarioAppend (hk := hk) p.1 p.2
  left_inv ω := scenarioAppend_parent_last ω
  right_inv p := Prod.ext (scenarioParent_append p.1 p.2) (scenarioLast_append p.1 p.2)

@[simp, grind =] lemma scenarioEquivSucc_apply (k : ℕ) (hk : k + 1 ≤ H)
    (ω : ScenarioNode Ξ (k + 1) hk) :
    scenarioEquivSucc Ξ k hk ω = (scenarioParent ω, scenarioLast ω) := rfl

@[simp, grind =] lemma scenarioEquivSucc_symm_apply (k : ℕ) (hk : k + 1 ≤ H)
    (p : ScenarioNode Ξ k (Nat.le_of_succ_le hk) × Ξ ⟨k, hk⟩) :
    (scenarioEquivSucc Ξ k hk).symm p = scenarioAppend (hk := hk) p.1 p.2 := rfl

/-- Independent product probability `∏ i, pBar _ (ω i)` of a depth-`k` scenario node `ω`. -/
def scenarioProb (pBar : (h : Fin H) → Ξ h → ℝ) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) : ℝ :=
  ∏ i : Fin k, pBar ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ (ω i)

lemma scenarioProb_def (pBar : (h : Fin H) → Ξ h → ℝ) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) :
    scenarioProb pBar ω = ∏ i : Fin k, pBar ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ (ω i) := rfl

@[simp, grind =] lemma scenarioProb_apply (pBar : (h : Fin H) → Ξ h → ℝ) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) :
    scenarioProb pBar ω = ∏ i : Fin k, pBar ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ (ω i) := rfl

/-- Nonnegativity of `scenarioProb` whenever all stage weights are nonnegative. -/
theorem scenarioProb_nonneg {pBar : (h : Fin H) → Ξ h → ℝ} (hp : ∀ h ξ, 0 ≤ pBar h ξ)
    {k : ℕ} {hk : k ≤ H} (ω : ScenarioNode Ξ k hk) :
    0 ≤ scenarioProb pBar ω := by
  rw [scenarioProb_apply]
  exact Finset.prod_nonneg fun i _ ↦ hp _ _

/-- At depth `0`, every scenario node has probability `1`. -/
@[grind =] theorem scenarioProb_zero (pBar : (h : Fin H) → Ξ h → ℝ)
    (ω : ScenarioNode Ξ 0 (Nat.zero_le H)) :
    scenarioProb pBar ω = 1 := by
  rw [scenarioProb_apply, Finset.univ_eq_empty, Finset.prod_empty]

/-- Multiplicative recursion for scenario probabilities along child extensions. -/
theorem scenarioProb_append (pBar : (h : Fin H) → Ξ h → ℝ) {k : ℕ} {hk : k + 1 ≤ H}
    (ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) (ξ : Ξ ⟨k, hk⟩) :
    scenarioProb pBar (scenarioAppend (hk := hk) ω ξ) = scenarioProb pBar ω * pBar ⟨k, hk⟩ ξ := by
  rw [scenarioProb_apply, Fin.prod_univ_castSucc, scenarioAppend_last, scenarioProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [scenarioAppend_castSucc]
  rfl

/-- Rewriting a sum over depth-`k + 1` scenario nodes as a nested sum over depth-`k` parent nodes
and stage-`k` realizations. -/
theorem sum_scenarioNode_succ [∀ h, Fintype (Ξ h)] {M : Type*} [AddCommMonoid M]
    {k : ℕ} {hk : k + 1 ≤ H} (f : ScenarioNode Ξ (k + 1) hk → M) :
    ∑ ω' : ScenarioNode Ξ (k + 1) hk, f ω' =
      ∑ ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk),
        ∑ ξ : Ξ ⟨k, hk⟩, f (scenarioAppend (hk := hk) ω ξ) := by
  rw [← (scenarioEquivSucc Ξ k hk).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Total probability mass of depth-`k` scenario nodes equals `1` when every stage carries
probability weights. -/
theorem sum_scenarioProb_eq_one [∀ h, Fintype (Ξ h)] {pBar : (h : Fin H) → Ξ h → ℝ}
    (hp : ∀ h : Fin H, IsProbWeights (pBar h)) (k : ℕ) (hk : k ≤ H) :
    ∑ ω : ScenarioNode Ξ k hk, scenarioProb pBar ω = 1 := by
  induction k with
  | zero =>
    have hUniq : Unique (ScenarioNode Ξ 0 hk) :=
      ⟨⟨scenarioRoot Ξ⟩, fun ω ↦ scenarioRoot_eq_of_zero ω⟩
    rw [Fintype.sum_unique]
    exact scenarioProb_zero pBar _
  | succ k ih =>
    rw [sum_scenarioNode_succ]
    have hStep :
        ∑ ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk),
          ∑ ξ : Ξ ⟨k, hk⟩, scenarioProb pBar (scenarioAppend (hk := hk) ω ξ) =
          ∑ ω : ScenarioNode Ξ k (Nat.le_of_succ_le hk), scenarioProb pBar ω := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp_rw [scenarioProb_append, ← Finset.mul_sum, (hp ⟨k, hk⟩).sum_eq_one, mul_one]
    rw [hStep]
    exact ih (Nat.le_of_succ_le hk)

/-- The depth-`k` scenario node probabilities form probability weights on `ScenarioNode Ξ k hk`. -/
theorem isProbWeights_scenarioProb [∀ h, Fintype (Ξ h)] {pBar : (h : Fin H) → Ξ h → ℝ}
    (hp : ∀ h : Fin H, IsProbWeights (pBar h)) (k : ℕ) (hk : k ≤ H) :
    IsProbWeights (scenarioProb pBar (k := k) (hk := hk)) :=
  ⟨fun ω ↦ scenarioProb_nonneg (fun h ↦ (hp h).nonneg) ω, sum_scenarioProb_eq_one hp k hk⟩

end ScenarioTree

/-! ### 2. Block-separable matrix characterization -/

section BlockMatrix

open scoped Matrix

variable {m₁ m₂ n₁ n₂ p₁ p₂ R : Type*}

private lemma sum_elim_sub [Sub R] (b : m₁ → R) (d : m₂ → R) (u : m₁ → R) (v : m₂ → R) :
    Sum.elim b d - Sum.elim u v = Sum.elim (b - u) (d - v) := by
  ext x
  cases x <;> rfl

private lemma sum_elim_eq_iff {α β γ : Type*} (u₁ u₂ : α → γ) (v₁ v₂ : β → γ) :
    Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · exact congr_fun h (Sum.inl i)
    · exact congr_fun h (Sum.inr j)
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma sum_elim_le_iff {α β γ : Type*} [LE γ] (u₁ u₂ : α → γ) (v₁ v₂ : β → γ) :
    Sum.elim u₁ v₁ ≤ Sum.elim u₂ v₂ ↔ u₁ ≤ u₂ ∧ v₁ ≤ v₂ := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩
  · rintro ⟨h₁, h₂⟩ x
    cases x with
    | inl i => exact h₁ i
    | inr j => exact h₂ j

/-- Block-lower-triangular equality characterization: under `W = fromBlocks A 0 C B` and
`T = fromBlocks R_mat 0 S_mat 0`, the linear equality system decouples so that the previous
detailed vector `yPrev` drops out completely. -/
theorem blockTriangular_mulVec_eq_iff [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂]
    [Ring R] (A : Matrix m₁ n₁ R) (C : Matrix m₂ n₁ R) (B : Matrix m₂ n₂ R)
    (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R)
    (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) C B) *ᵥ Sum.elim z y =
        Sum.elim b d -
          (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R) S_mat (0 : Matrix m₂ p₂ R)) *ᵥ
            Sum.elim zPrev yPrev ↔
      A *ᵥ z = b - R_mat *ᵥ zPrev ∧ C *ᵥ z + B *ᵥ y = d - S_mat *ᵥ zPrev := by
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  rw [sum_elim_sub, sum_elim_eq_iff]

/-- Block-diagonal (Louveaux block-separable) equality characterization: under
`W = fromBlocks A 0 0 B` and `T = fromBlocks R_mat 0 S_mat 0`, aggregate and detailed linear
constraints decouple completely and `yPrev` drops out. -/
theorem blockSeparable_mulVec_eq_iff [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂]
    [Ring R] (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R)
    (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R)
    (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) B) *ᵥ Sum.elim z y =
        Sum.elim b d -
          (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R) S_mat (0 : Matrix m₂ p₂ R)) *ᵥ
            Sum.elim zPrev yPrev ↔
      A *ᵥ z = b - R_mat *ᵥ zPrev ∧ B *ᵥ y = d - S_mat *ᵥ zPrev := by
  rw [blockTriangular_mulVec_eq_iff, Matrix.zero_mulVec, zero_add]

/-- Block-lower-triangular inequality characterization: under `W = fromBlocks A 0 C B` and
`T = fromBlocks R_mat 0 S_mat 0`, the inequality system decouples into an aggregate inequality
`A *ᵥ z ≤ b - R_mat *ᵥ zPrev` and a detailed inequality `C *ᵥ z + B *ᵥ y ≤ d - S_mat *ᵥ zPrev`,
both independent of `yPrev`. -/
theorem blockTriangular_mulVec_le_iff [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂]
    [Ring R] [PartialOrder R] (A : Matrix m₁ n₁ R) (C : Matrix m₂ n₁ R) (B : Matrix m₂ n₂ R)
    (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R)
    (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) C B) *ᵥ Sum.elim z y ≤
        Sum.elim b d -
          (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R) S_mat (0 : Matrix m₂ p₂ R)) *ᵥ
            Sum.elim zPrev yPrev ↔
      A *ᵥ z ≤ b - R_mat *ᵥ zPrev ∧ C *ᵥ z + B *ᵥ y ≤ d - S_mat *ᵥ zPrev := by
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  rw [sum_elim_sub, sum_elim_le_iff]

/-- Block-diagonal (Louveaux block-separable) inequality characterization: under
`W = fromBlocks A 0 0 B` and `T = fromBlocks R_mat 0 S_mat 0`, aggregate and detailed linear
inequality constraints decouple completely and `yPrev` drops out. -/
theorem blockSeparable_mulVec_le_iff [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂]
    [Ring R] [PartialOrder R] (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R)
    (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R)
    (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) B) *ᵥ Sum.elim z y ≤
        Sum.elim b d -
          (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R) S_mat (0 : Matrix m₂ p₂ R)) *ᵥ
            Sum.elim zPrev yPrev ↔
      A *ᵥ z ≤ b - R_mat *ᵥ zPrev ∧ B *ᵥ y ≤ d - S_mat *ᵥ zPrev := by
  rw [blockTriangular_mulVec_le_iff, Matrix.zero_mulVec, zero_add]

end BlockMatrix

end Optimization
