module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separable Simplex Resource Allocation and Harmonic-Weighted Simplex Minimization

Separable constrained optimization over a scaled probability simplex
$\Delta_{s, P} = \{\alpha : \iota \to \mathbb{R} \mid (\forall i \in s,\; 0 \le \alpha_i) \wedge
\sum_{i \in s} \alpha_i = P\}$ for a finite index set `s : Finset ι` and budget `P : ℝ`, proved
under standard Lean axioms:

1. **Scaled Simplex Feasible Sets and Separable KKT Optimality**:
   - `Optimization.simplexBudgetSet` and `Optimization.posSimplexBudgetSet`: closed and strictly
     positive scaled simplex feasible sets with `@[simp]` membership characterizations, uniform
     interior feasibility, and subset inclusion.
   - `Optimization.isMaxOn_simplexBudgetSet_of_kkt` and
     `Optimization.eqOn_of_isMaxOn_simplexBudgetSet`: first-order Karush–Kuhn–Tucker (KKT)
     sufficiency for maximizing `∑ i ∈ s, f i (α i)` over `simplexBudgetSet s P` when each
     derivative `f' i` is antitone on `[0, ∞)`, together with uniqueness on `s` under strict
     antitonicity.
   - `Optimization.isMinOn_simplexBudgetSet_of_kkt` and
     `Optimization.eqOn_of_isMinOn_simplexBudgetSet`: dual first-order KKT sufficiency and
     uniqueness on `s` for minimizing `∑ i ∈ s, f i (α i)` over `simplexBudgetSet s P` when each
     derivative `f' i` is monotone (respectively strictly monotone) on `[0, ∞)`.
2. **Harmonic-Weighted Simplex Minimization**:
   - `Optimization.harmonicSimplexMinimizer`, `Optimization.harmonicSimplexMinimizer_mem_pos`,
     `Optimization.harmonicSimplexMinimizer_mem_simplexBudgetSet`,
     `Optimization.sum_div_harmonicSimplexMinimizer`,
     `Optimization.isMinOn_harmonicSimplexMinimizer`, and
     `Optimization.eqOn_of_isMinOn_harmonicSimplex`: closed-form square-root proportional
     allocation minimizing `∑ i ∈ s, ξ i / α i` over `posSimplexBudgetSet s P` with optimal value
     `(∑ i ∈ s, √(ξ i)) ^ 2 / P`.
   - `Optimization.ennreal_sum_div_eq_top_of_exists_zero`,
     `Optimization.ennreal_sum_div_eq_top_of_not_mem_pos`,
     `Optimization.ennreal_sum_div_harmonicSimplexMinimizer`,
     `Optimization.isMinOn_ennreal_harmonicSimplexMinimizer`, and
     `Optimization.eqOn_of_isMinOn_ennreal_harmonicSimplex`: extended-real (`ℝ≥0∞`) extension to
     the full closed simplex `simplexBudgetSet s P`, proving boundary blow-up to `⊤` whenever any
     coordinate vanishes and global uniqueness on `s` over `simplexBudgetSet s P`.
3. **Concrete `Fin 2` Witnesses**:
   - `Optimization.exists_harmonicSimplex_witness_fin2` and
     `Optimization.exists_ennreal_harmonicSimplex_boundary_top_fin2`: explicit `Fin 2` harmonic
     allocation `(1/3, 2/3)` for weights `![1, 4]` attaining minimum `9`, strict suboptimality of
     uniform `(1/2, 1/2)` with value `10 > 9`, and extended-real boundary value `⊤` at `![0, 1]`.

## Main declarations

- `Optimization.simplexBudgetSet`, `Optimization.simplexBudgetSet_def`,
  `Optimization.mem_simplexBudgetSet_iff`, `Optimization.posSimplexBudgetSet`,
  `Optimization.posSimplexBudgetSet_def`, `Optimization.mem_posSimplexBudgetSet_iff`,
  `Optimization.posSimplexBudgetSet_subset`, `Optimization.nonempty_posSimplexBudgetSet`,
  `Optimization.nonempty_simplexBudgetSet`.
- `Optimization.isMaxOn_simplexBudgetSet_of_kkt`, `Optimization.eqOn_of_isMaxOn_simplexBudgetSet`,
  `Optimization.isMinOn_simplexBudgetSet_of_kkt`, `Optimization.eqOn_of_isMinOn_simplexBudgetSet`.
- `Optimization.harmonicSimplexMinimizer`, `Optimization.harmonicSimplexMinimizer_def`,
  `Optimization.harmonicSimplexMinimizer_apply`, `Optimization.harmonicSimplexMinimizer_mem_pos`,
  `Optimization.harmonicSimplexMinimizer_mem_simplexBudgetSet`,
  `Optimization.sum_div_harmonicSimplexMinimizer`,
  `Optimization.isMinOn_harmonicSimplexMinimizer`, `Optimization.eqOn_of_isMinOn_harmonicSimplex`.
- `Optimization.ennreal_sum_div_eq_top_of_exists_zero`,
  `Optimization.ennreal_sum_div_eq_top_of_not_mem_pos`,
  `Optimization.ennreal_sum_div_harmonicSimplexMinimizer`,
  `Optimization.isMinOn_ennreal_harmonicSimplexMinimizer`,
  `Optimization.eqOn_of_isMinOn_ennreal_harmonicSimplex`.
- `Optimization.exists_harmonicSimplex_witness_fin2`,
  `Optimization.exists_ennreal_harmonicSimplex_boundary_top_fin2`.

## References

* Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, et al., *Rydberg Atomic
  Receivers for Multi-Band Communications and Sensing*, arXiv:2505.24168 (2025) (source licensed
  under CC0 1.0).
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Optimization

/-! ### Scaled Simplex Feasible Sets and Separable KKT Optimality -/

section SimplexConcaveKKT

variable {ι : Type*}

/-- Scaled probability simplex `{α : ι → ℝ | (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = P}`. -/
def simplexBudgetSet (s : Finset ι) (P : ℝ) : Set (ι → ℝ) :=
  {α | (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = P}

/-- Definitional unfolding of `Optimization.simplexBudgetSet`. -/
theorem simplexBudgetSet_def (s : Finset ι) (P : ℝ) :
    simplexBudgetSet s P = {α | (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = P} := by rfl

/-- Membership characterization for `Optimization.simplexBudgetSet`. -/
@[simp, grind =]
theorem mem_simplexBudgetSet_iff {s : Finset ι} {P : ℝ} {α : ι → ℝ} :
    α ∈ simplexBudgetSet s P ↔ (∀ i ∈ s, 0 ≤ α i) ∧ ∑ i ∈ s, α i = P := by rfl

/-- Strictly positive interior `{α : ι → ℝ | (∀ i ∈ s, 0 < α i) ∧ ∑ i ∈ s, α i = P}` of the
scaled simplex. -/
def posSimplexBudgetSet (s : Finset ι) (P : ℝ) : Set (ι → ℝ) :=
  {α | (∀ i ∈ s, 0 < α i) ∧ ∑ i ∈ s, α i = P}

/-- Definitional unfolding of `Optimization.posSimplexBudgetSet`. -/
theorem posSimplexBudgetSet_def (s : Finset ι) (P : ℝ) :
    posSimplexBudgetSet s P = {α | (∀ i ∈ s, 0 < α i) ∧ ∑ i ∈ s, α i = P} := by rfl

/-- Membership characterization for `Optimization.posSimplexBudgetSet`. -/
@[simp, grind =]
theorem mem_posSimplexBudgetSet_iff {s : Finset ι} {P : ℝ} {α : ι → ℝ} :
    α ∈ posSimplexBudgetSet s P ↔ (∀ i ∈ s, 0 < α i) ∧ ∑ i ∈ s, α i = P := by rfl

/-- Every point of `posSimplexBudgetSet s P` lies in `simplexBudgetSet s P`. -/
theorem posSimplexBudgetSet_subset {s : Finset ι} {P : ℝ} :
    posSimplexBudgetSet s P ⊆ simplexBudgetSet s P := by
  exact fun _ hα ↦ ⟨fun i hi ↦ (hα.1 i hi).le, hα.2⟩

/-- For nonempty `s` and `P > 0`, the uniform allocation `fun _ ↦ P / s.card` witnesses that
`posSimplexBudgetSet s P` is nonempty. -/
theorem nonempty_posSimplexBudgetSet {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (hP : 0 < P) :
    (posSimplexBudgetSet s P).Nonempty := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  refine ⟨fun _ ↦ P / s.card, ⟨fun _ _ ↦ div_pos hP hcard, ?_⟩⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ P hcard.ne']

/-- For nonempty `s` and `P ≥ 0`, `simplexBudgetSet s P` is nonempty. -/
theorem nonempty_simplexBudgetSet {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (hP : 0 ≤ P) :
    (simplexBudgetSet s P).Nonempty := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  refine ⟨fun _ ↦ P / s.card, ⟨fun _ _ ↦ div_nonneg hP hcard.le, ?_⟩⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ P hcard.ne']

private lemma concave_tangent_le {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f y - f x ≤ f' x * (y - x) := by
  have hcont : ContinuousOn f (Ici 0) := fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Icc x y ⊆ Ici 0 := fun z hz ↦ hx.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f y - f x = f' c * (y - x) :=
      ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hslope).symm
    have hfc : f' c ≤ f' x := hanti hx (hx.trans hc.1.le) hc.1.le
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hfc (sub_nonneg.mpr hxy.le)
  · simp
  · have hsub : Icc y x ⊆ Ici 0 := fun z hz ↦ hy.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hyx (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f x - f y = f' c * (x - y) :=
      ((eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp hslope).symm
    have hfc : f' x ≤ f' c := hanti (hy.trans hc.1.le) hx hc.2.le
    have hle : f' x * (x - y) ≤ f x - f y := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right hfc (sub_nonneg.mpr hyx.le)
    linarith

private lemma strictConcave_tangent_lt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hstrict : StrictAntiOn f' (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    f y - f x < f' x * (y - x) := by
  have hcont : ContinuousOn f (Ici 0) := fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hsub : Icc x y ⊆ Ici 0 := fun z hz ↦ hx.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f y - f x = f' c * (y - x) :=
      ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hslope).symm
    have hfc : f' c < f' x := hstrict hx (hx.trans hc.1.le) hc.1
    rw [hdiff]
    exact mul_lt_mul_of_pos_right hfc (sub_pos.mpr hxy)
  · have hsub : Icc y x ⊆ Ici 0 := fun z hz ↦ hy.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hyx (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f x - f y = f' c * (x - y) :=
      ((eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp hslope).symm
    have hfc : f' x < f' c := hstrict (hy.trans hc.1.le) hx hc.2
    have hlt : f' x * (x - y) < f x - f y := by
      rw [hdiff]
      exact mul_lt_mul_of_pos_right hfc (sub_pos.mpr hyx)
    linarith

private lemma kkt_linear_bound {f'x mu x y : ℝ}
    (hle : f'x ≤ mu) (hcs : x * (f'x - mu) = 0) (hy : 0 ≤ y) :
    f'x * (y - x) ≤ mu * (y - x) := by
  have hrew : (f'x - mu) * (y - x) = (f'x - mu) * y := by linear_combination -hcs
  have hnp : (f'x - mu) * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hy
  linarith

/-- First-order KKT sufficiency for separable concave maximization over `simplexBudgetSet s P`. -/
theorem isMaxOn_simplexBudgetSet_of_kkt {s : Finset ι} {P mu : ℝ}
    {f f' : ι → ℝ → ℝ} {α : ι → ℝ}
    (hderiv : ∀ i ∈ s, ∀ x ≥ 0, HasDerivAt (f i) (f' i x) x)
    (hanti : ∀ i ∈ s, AntitoneOn (f' i) (Ici 0))
    (hkkt : ∀ i ∈ s, 0 ≤ α i ∧ f' i (α i) ≤ mu ∧ α i * (f' i (α i) - mu) = 0)
    (hsum : ∑ i ∈ s, α i = P) :
    α ∈ simplexBudgetSet s P ∧
      IsMaxOn (fun y : ι → ℝ ↦ ∑ i ∈ s, f i (y i)) (simplexBudgetSet s P) α := by
  have hfeas : α ∈ simplexBudgetSet s P := ⟨fun i hi ↦ (hkkt i hi).1, hsum⟩
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  change ∑ i ∈ s, f i (y i) ≤ ∑ i ∈ s, f i (α i)
  have hterm : ∀ i ∈ s, f i (y i) - f i (α i) ≤ mu * (y i - α i) := fun i hi ↦
    (concave_tangent_le (hderiv i hi) (hanti i hi) (hkkt i hi).1 (hy.1 i hi)).trans
      (kkt_linear_bound (hkkt i hi).2.1 (hkkt i hi).2.2 (hy.1 i hi))
  have hsum_le : ∑ i ∈ s, (f i (y i) - f i (α i)) ≤ ∑ i ∈ s, mu * (y i - α i) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, hsum, sub_self,
    mul_zero] at hsum_le
  linarith

/-- Uniqueness on `s` of a global maximizer over `simplexBudgetSet s P` when each marginal utility
`f' i` is strictly antitone on `[0, ∞)` and `α` satisfies the KKT complementarity conditions. -/
theorem eqOn_of_isMaxOn_simplexBudgetSet {s : Finset ι} {P mu : ℝ}
    {f f' : ι → ℝ → ℝ} {α y : ι → ℝ}
    (hderiv : ∀ i ∈ s, ∀ x ≥ 0, HasDerivAt (f i) (f' i x) x)
    (hstrict : ∀ i ∈ s, StrictAntiOn (f' i) (Ici 0))
    (hkkt : ∀ i ∈ s, 0 ≤ α i ∧ f' i (α i) ≤ mu ∧ α i * (f' i (α i) - mu) = 0)
    (hsum : ∑ i ∈ s, α i = P)
    (hy : y ∈ simplexBudgetSet s P)
    (hy_max : IsMaxOn (fun z : ι → ℝ ↦ ∑ i ∈ s, f i (z i)) (simplexBudgetSet s P) y) :
    Set.EqOn y α s := by
  intro i₀ hi₀
  by_contra hne
  have hle : ∀ i ∈ s, f i (y i) - f i (α i) ≤ mu * (y i - α i) := fun i hi ↦
    (concave_tangent_le (hderiv i hi) (fun a ha b hb hab ↦ (hstrict i hi).antitoneOn ha hb hab)
      (hkkt i hi).1 (hy.1 i hi)).trans
      (kkt_linear_bound (hkkt i hi).2.1 (hkkt i hi).2.2 (hy.1 i hi))
  have hlt : f i₀ (y i₀) - f i₀ (α i₀) < mu * (y i₀ - α i₀) :=
    lt_of_lt_of_le
      (strictConcave_tangent_lt (hderiv i₀ hi₀) (hstrict i₀ hi₀) (hkkt i₀ hi₀).1 (hy.1 i₀ hi₀)
        (Ne.symm hne))
      (kkt_linear_bound (hkkt i₀ hi₀).2.1 (hkkt i₀ hi₀).2.2 (hy.1 i₀ hi₀))
  have hsum_lt : ∑ i ∈ s, (f i (y i) - f i (α i)) < ∑ i ∈ s, mu * (y i - α i) :=
    Finset.sum_lt_sum hle ⟨i₀, hi₀, hlt⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, hsum, sub_self,
    mul_zero] at hsum_lt
  have hopt : ∑ i ∈ s, f i (α i) ≤ ∑ i ∈ s, f i (y i) :=
    hy_max ⟨fun i hi ↦ (hkkt i hi).1, hsum⟩
  linarith

/-- First-order KKT sufficiency for separable convex minimization over `simplexBudgetSet s P`. -/
theorem isMinOn_simplexBudgetSet_of_kkt {s : Finset ι} {P mu : ℝ}
    {f f' : ι → ℝ → ℝ} {α : ι → ℝ}
    (hderiv : ∀ i ∈ s, ∀ x ≥ 0, HasDerivAt (f i) (f' i x) x)
    (hmono : ∀ i ∈ s, MonotoneOn (f' i) (Ici 0))
    (hkkt : ∀ i ∈ s, 0 ≤ α i ∧ mu ≤ f' i (α i) ∧ α i * (f' i (α i) - mu) = 0)
    (hsum : ∑ i ∈ s, α i = P) :
    α ∈ simplexBudgetSet s P ∧
      IsMinOn (fun y : ι → ℝ ↦ ∑ i ∈ s, f i (y i)) (simplexBudgetSet s P) α := by
  have hneg := isMaxOn_simplexBudgetSet_of_kkt
    (f := fun i x ↦ -f i x) (f' := fun i x ↦ -f' i x) (mu := -mu)
    (fun i hi x hx ↦ (hderiv i hi x hx).neg)
    (fun i hi a ha b hb hab ↦ neg_le_neg (hmono i hi ha hb hab))
    (fun i hi ↦ ⟨(hkkt i hi).1, neg_le_neg (hkkt i hi).2.1, by linear_combination -(hkkt i hi).2.2⟩)
    hsum
  refine ⟨hneg.1, fun y hy ↦ ?_⟩
  have hle : ∑ i ∈ s, -f i (y i) ≤ ∑ i ∈ s, -f i (α i) := hneg.2 hy
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hle
  exact neg_le_neg_iff.mp hle

/-- Uniqueness on `s` of a global minimizer over `simplexBudgetSet s P` when each derivative
`f' i` is strictly monotone on `[0, ∞)` and `α` satisfies the convex KKT conditions. -/
theorem eqOn_of_isMinOn_simplexBudgetSet {s : Finset ι} {P mu : ℝ}
    {f f' : ι → ℝ → ℝ} {α y : ι → ℝ}
    (hderiv : ∀ i ∈ s, ∀ x ≥ 0, HasDerivAt (f i) (f' i x) x)
    (hstrict : ∀ i ∈ s, StrictMonoOn (f' i) (Ici 0))
    (hkkt : ∀ i ∈ s, 0 ≤ α i ∧ mu ≤ f' i (α i) ∧ α i * (f' i (α i) - mu) = 0)
    (hsum : ∑ i ∈ s, α i = P)
    (hy : y ∈ simplexBudgetSet s P)
    (hy_min : IsMinOn (fun z : ι → ℝ ↦ ∑ i ∈ s, f i (z i)) (simplexBudgetSet s P) y) :
    Set.EqOn y α s := by
  refine eqOn_of_isMaxOn_simplexBudgetSet
    (f := fun i x ↦ -f i x) (f' := fun i x ↦ -f' i x) (mu := -mu)
    (fun i hi x hx ↦ (hderiv i hi x hx).neg)
    (fun i hi a ha b hb hab ↦ neg_lt_neg (hstrict i hi ha hb hab))
    (fun i hi ↦ ⟨(hkkt i hi).1, neg_le_neg (hkkt i hi).2.1, by linear_combination -(hkkt i hi).2.2⟩)
    hsum hy fun z hz ↦ ?_
  change ∑ i ∈ s, -f i (z i) ≤ ∑ i ∈ s, -f i (y i)
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  exact neg_le_neg (hy_min hz)

end SimplexConcaveKKT

/-! ### Harmonic-Weighted Simplex Minimization -/

section HarmonicSimplexMin

variable {ι : Type*}

/-- Closed-form square-root proportional allocation `P * √(ξ i) / ∑ j ∈ s, √(ξ j)` minimizing
`∑ i ∈ s, ξ i / α i` over `posSimplexBudgetSet s P` and, in `ℝ≥0∞`, over `simplexBudgetSet s P`. -/
noncomputable def harmonicSimplexMinimizer (ξ : ι → ℝ) (s : Finset ι) (P : ℝ) (i : ι) : ℝ :=
  P * Real.sqrt (ξ i) / ∑ j ∈ s, Real.sqrt (ξ j)

/-- Function-level unfolding of `Optimization.harmonicSimplexMinimizer`. -/
theorem harmonicSimplexMinimizer_def (ξ : ι → ℝ) (s : Finset ι) (P : ℝ) :
    harmonicSimplexMinimizer ξ s P =
      fun i ↦ P * Real.sqrt (ξ i) / ∑ j ∈ s, Real.sqrt (ξ j) := by rfl

/-- Coordinatewise evaluation of `Optimization.harmonicSimplexMinimizer`. -/
@[simp, grind =]
theorem harmonicSimplexMinimizer_apply (ξ : ι → ℝ) (s : Finset ι) (P : ℝ) (i : ι) :
    harmonicSimplexMinimizer ξ s P i = P * Real.sqrt (ξ i) / ∑ j ∈ s, Real.sqrt (ξ j) := by rfl

private lemma sum_sqrt_pos {s : Finset ι} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hξ : ∀ i ∈ s, 0 < ξ i) :
    0 < ∑ i ∈ s, Real.sqrt (ξ i) := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hξ i₀ hi₀))
    (Finset.single_le_sum (fun i _ ↦ Real.sqrt_nonneg (ξ i)) hi₀)

/-- Feasibility and coordinatewise strict positivity of `harmonicSimplexMinimizer`. -/
theorem harmonicSimplexMinimizer_mem_pos {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    harmonicSimplexMinimizer ξ s P ∈ posSimplexBudgetSet s P := by
  have hS : 0 < ∑ j ∈ s, Real.sqrt (ξ j) := sum_sqrt_pos hs hξ
  refine ⟨fun i hi ↦ div_pos (mul_pos hP (Real.sqrt_pos.mpr (hξ i hi))) hS, ?_⟩
  simp only [harmonicSimplexMinimizer_apply, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ P hS.ne'

/-- Closed-simplex feasibility of `harmonicSimplexMinimizer` in `simplexBudgetSet s P`. -/
theorem harmonicSimplexMinimizer_mem_simplexBudgetSet {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    harmonicSimplexMinimizer ξ s P ∈ simplexBudgetSet s P :=
  posSimplexBudgetSet_subset (harmonicSimplexMinimizer_mem_pos hs hP hξ)

/-- Closed-form minimum value `(∑ i ∈ s, √(ξ i)) ^ 2 / P` attained at
`harmonicSimplexMinimizer`. -/
theorem sum_div_harmonicSimplexMinimizer {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    ∑ i ∈ s, ξ i / harmonicSimplexMinimizer ξ s P i = (∑ i ∈ s, Real.sqrt (ξ i)) ^ 2 / P := by
  have hS : 0 < ∑ j ∈ s, Real.sqrt (ξ j) := sum_sqrt_pos hs hξ
  have hterm : ∀ i ∈ s, ξ i / harmonicSimplexMinimizer ξ s P i =
      (∑ j ∈ s, Real.sqrt (ξ j)) * Real.sqrt (ξ i) / P := by
    intro i hi
    have hsqrt_ne : Real.sqrt (ξ i) ≠ 0 := (Real.sqrt_pos.mpr (hξ i hi)).ne'
    simp only [harmonicSimplexMinimizer_apply]
    rw [div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero hP.ne' hsqrt_ne) hP.ne']
    calc ξ i * (∑ j ∈ s, Real.sqrt (ξ j)) * P
        = (Real.sqrt (ξ i) * Real.sqrt (ξ i)) * (∑ j ∈ s, Real.sqrt (ξ j)) * P := by
          rw [Real.mul_self_sqrt (hξ i hi).le]
      _ = (∑ j ∈ s, Real.sqrt (ξ j)) * Real.sqrt (ξ i) * (P * Real.sqrt (ξ i)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, sq]

/-- Global optimality of `harmonicSimplexMinimizer` for minimizing `∑ i ∈ s, ξ i / α i` over
`posSimplexBudgetSet s P`. -/
theorem isMinOn_harmonicSimplexMinimizer {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    IsMinOn (fun α : ι → ℝ ↦ ∑ i ∈ s, ξ i / α i) (posSimplexBudgetSet s P)
      (harmonicSimplexMinimizer ξ s P) := by
  intro α hα
  change ∑ i ∈ s, ξ i / harmonicSimplexMinimizer ξ s P i ≤ ∑ i ∈ s, ξ i / α i
  rw [sum_div_harmonicSimplexMinimizer hs hP hξ, div_le_iff₀ hP]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (ξ i / α i)) (fun i ↦ Real.sqrt (α i))
  have hleft : ∑ i ∈ s, Real.sqrt (ξ i / α i) * Real.sqrt (α i) =
      ∑ i ∈ s, Real.sqrt (ξ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hαi := hα.1 i hi
    rw [← Real.sqrt_mul (div_nonneg (hξ i hi).le hαi.le), div_mul_cancel₀ _ hαi.ne']
  have hright1 : ∑ i ∈ s, Real.sqrt (ξ i / α i) ^ 2 = ∑ i ∈ s, ξ i / α i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (div_nonneg (hξ i hi).le (hα.1 i hi).le)
  have hright2 : ∑ i ∈ s, Real.sqrt (α i) ^ 2 = P := by
    rw [Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hα.1 i hi).le, hα.2]
  rwa [hleft, hright1, hright2] at hcs

/-- Uniqueness on `s` of the global minimizer `harmonicSimplexMinimizer` over
`posSimplexBudgetSet s P`. -/
theorem eqOn_of_isMinOn_harmonicSimplex {s : Finset ι} {P : ℝ} {ξ α : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i)
    (hα : α ∈ posSimplexBudgetSet s P)
    (hα_min : IsMinOn (fun y : ι → ℝ ↦ ∑ i ∈ s, ξ i / y i) (posSimplexBudgetSet s P) α) :
    Set.EqOn α (harmonicSimplexMinimizer ξ s P) s := by
  have hopt_mem := harmonicSimplexMinimizer_mem_pos hs hP hξ
  have hle1 : ∑ i ∈ s, ξ i / α i ≤ ∑ i ∈ s, ξ i / harmonicSimplexMinimizer ξ s P i :=
    hα_min hopt_mem
  have hle2 : ∑ i ∈ s, ξ i / harmonicSimplexMinimizer ξ s P i ≤ ∑ i ∈ s, ξ i / α i :=
    isMinOn_harmonicSimplexMinimizer hs hP hξ hα
  have heq : ∑ i ∈ s, ξ i / α i = (∑ i ∈ s, Real.sqrt (ξ i)) ^ 2 / P := by
    linarith [sum_div_harmonicSimplexMinimizer hs hP hξ]
  have hS : 0 < ∑ j ∈ s, Real.sqrt (ξ j) := sum_sqrt_pos hs hξ
  let c : ℝ := (∑ j ∈ s, Real.sqrt (ξ j)) / P
  have hc_pos : 0 < c := div_pos hS hP
  have hsq_sum : ∑ i ∈ s, (Real.sqrt (ξ i / α i) - c * Real.sqrt (α i)) ^ 2 = 0 := by
    have hexpand : ∀ i ∈ s, (Real.sqrt (ξ i / α i) - c * Real.sqrt (α i)) ^ 2 =
        ξ i / α i - 2 * c * Real.sqrt (ξ i) + c ^ 2 * α i := by
      intro i hi
      have hαi := hα.1 i hi
      have hcross : Real.sqrt (ξ i / α i) * Real.sqrt (α i) = Real.sqrt (ξ i) := by
        rw [← Real.sqrt_mul (div_nonneg (hξ i hi).le hαi.le), div_mul_cancel₀ _ hαi.ne']
      calc (Real.sqrt (ξ i / α i) - c * Real.sqrt (α i)) ^ 2
          = Real.sqrt (ξ i / α i) ^ 2 -
              2 * c * (Real.sqrt (ξ i / α i) * Real.sqrt (α i)) +
              c ^ 2 * Real.sqrt (α i) ^ 2 := by ring
        _ = ξ i / α i - 2 * c * Real.sqrt (ξ i) + c ^ 2 * α i := by
          rw [Real.sq_sqrt (div_nonneg (hξ i hi).le hαi.le), hcross, Real.sq_sqrt hαi.le]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, heq, hα.2]
    dsimp only [c]
    field_simp [hP.ne']
    ring
  intro i hi
  have hterm0 : (Real.sqrt (ξ i / α i) - c * Real.sqrt (α i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq_sum i hi
  have hdiff0 : Real.sqrt (ξ i / α i) = c * Real.sqrt (α i) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
  have hαi := hα.1 i hi
  have hsq : ξ i / α i = c ^ 2 * α i := by
    calc ξ i / α i = Real.sqrt (ξ i / α i) ^ 2 :=
          (Real.sq_sqrt (div_nonneg (hξ i hi).le hαi.le)).symm
      _ = (c * Real.sqrt (α i)) ^ 2 := by rw [hdiff0]
      _ = c ^ 2 * α i := by rw [mul_pow, Real.sq_sqrt hαi.le]
  have hα_sq : α i ^ 2 = ξ i / c ^ 2 := by
    field_simp [hαi.ne', hc_pos.ne'] at hsq ⊢
    linarith
  have hα_eq : α i = Real.sqrt (ξ i) / c := by
    rw [← Real.sqrt_sq hαi.le, hα_sq, Real.sqrt_div (hξ i hi).le, Real.sqrt_sq hc_pos.le]
  rw [hα_eq]
  simp only [harmonicSimplexMinimizer_apply, c]
  field_simp [hP.ne', hS.ne']

/-- Whenever at least one coordinate `i ∈ s` vanishes while `ξ i > 0`, the extended-real harmonic
objective `∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)` evaluates to `⊤`. -/
theorem ennreal_sum_div_eq_top_of_exists_zero {s : Finset ι} {ξ α : ι → ℝ}
    (hξ : ∀ i ∈ s, 0 < ξ i) (hz : ∃ i ∈ s, α i = 0) :
    (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)) = ⊤ := by
  obtain ⟨i₀, hi₀, hα0⟩ := hz
  rw [ENNReal.sum_eq_top]
  refine ⟨i₀, hi₀, ?_⟩
  rw [hα0, ENNReal.ofReal_zero]
  exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hξ i₀ hi₀)).ne'

/-- On the boundary `simplexBudgetSet s P \ posSimplexBudgetSet s P`, at least one coordinate in
`s` vanishes, forcing the extended-real harmonic objective to equal `⊤`. -/
theorem ennreal_sum_div_eq_top_of_not_mem_pos {s : Finset ι} {P : ℝ} {ξ α : ι → ℝ}
    (hξ : ∀ i ∈ s, 0 < ξ i) (hα : α ∈ simplexBudgetSet s P)
    (hnot : α ∉ posSimplexBudgetSet s P) :
    (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)) = ⊤ := by
  refine ennreal_sum_div_eq_top_of_exists_zero hξ ?_
  by_contra hno
  push Not at hno
  exact hnot ⟨fun i hi ↦ lt_of_le_of_ne (hα.1 i hi) (Ne.symm (hno i hi)), hα.2⟩

private lemma ennreal_sum_div_eq_ofReal_of_mem_pos {s : Finset ι} {P : ℝ} {ξ α : ι → ℝ}
    (hξ : ∀ i ∈ s, 0 < ξ i) (hα : α ∈ posSimplexBudgetSet s P) :
    (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)) =
      ENNReal.ofReal (∑ i ∈ s, ξ i / α i) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ div_nonneg (hξ i hi).le (hα.1 i hi).le]
  exact Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_div_of_pos (hα.1 i hi)).symm

/-- Extended-real value `ENNReal.ofReal ((∑ i ∈ s, √(ξ i)) ^ 2 / P)` attained at
`harmonicSimplexMinimizer`. -/
theorem ennreal_sum_div_harmonicSimplexMinimizer {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (harmonicSimplexMinimizer ξ s P i)) =
      ENNReal.ofReal ((∑ i ∈ s, Real.sqrt (ξ i)) ^ 2 / P) := by
  rw [ennreal_sum_div_eq_ofReal_of_mem_pos hξ (harmonicSimplexMinimizer_mem_pos hs hP hξ),
    sum_div_harmonicSimplexMinimizer hs hP hξ]

/-- Global optimality of `harmonicSimplexMinimizer` in `ℝ≥0∞` over the full closed simplex
`simplexBudgetSet s P`. -/
theorem isMinOn_ennreal_harmonicSimplexMinimizer {s : Finset ι} {P : ℝ} {ξ : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i) :
    IsMinOn (fun α : ι → ℝ ↦ ∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i))
      (simplexBudgetSet s P) (harmonicSimplexMinimizer ξ s P) := by
  intro α hα
  change (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (harmonicSimplexMinimizer ξ s P i)) ≤
    ∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)
  by_cases hpos : α ∈ posSimplexBudgetSet s P
  · rw [ennreal_sum_div_eq_ofReal_of_mem_pos hξ (harmonicSimplexMinimizer_mem_pos hs hP hξ),
      ennreal_sum_div_eq_ofReal_of_mem_pos hξ hpos]
    exact ENNReal.ofReal_le_ofReal (isMinOn_harmonicSimplexMinimizer hs hP hξ hpos)
  · rw [ennreal_sum_div_eq_top_of_not_mem_pos hξ hα hpos]
    exact le_top

/-- Uniqueness on `s` of the extended-real global minimizer `harmonicSimplexMinimizer` over the
full closed simplex `simplexBudgetSet s P`. -/
theorem eqOn_of_isMinOn_ennreal_harmonicSimplex {s : Finset ι} {P : ℝ} {ξ α : ι → ℝ}
    (hs : s.Nonempty) (hP : 0 < P) (hξ : ∀ i ∈ s, 0 < ξ i)
    (hα : α ∈ simplexBudgetSet s P)
    (hα_min : IsMinOn (fun y : ι → ℝ ↦ ∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (y i))
      (simplexBudgetSet s P) α) :
    Set.EqOn α (harmonicSimplexMinimizer ξ s P) s := by
  have hopt_mem : harmonicSimplexMinimizer ξ s P ∈ simplexBudgetSet s P :=
    harmonicSimplexMinimizer_mem_simplexBudgetSet hs hP hξ
  have hle_opt : (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)) ≤
      ENNReal.ofReal ((∑ i ∈ s, Real.sqrt (ξ i)) ^ 2 / P) := by
    calc (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i))
        ≤ ∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (harmonicSimplexMinimizer ξ s P i) :=
          hα_min hopt_mem
      _ = ENNReal.ofReal ((∑ i ∈ s, Real.sqrt (ξ i)) ^ 2 / P) :=
          ennreal_sum_div_harmonicSimplexMinimizer hs hP hξ
  have hpos : α ∈ posSimplexBudgetSet s P := by
    by_contra hnot
    rw [ennreal_sum_div_eq_top_of_not_mem_pos hξ hα hnot, top_le_iff] at hle_opt
    exact ENNReal.ofReal_ne_top hle_opt
  refine eqOn_of_isMinOn_harmonicSimplex hs hP hξ hpos fun y hy ↦ ?_
  change ∑ i ∈ s, ξ i / α i ≤ ∑ i ∈ s, ξ i / y i
  have hy_nn : 0 ≤ ∑ i ∈ s, ξ i / y i :=
    Finset.sum_nonneg fun i hi ↦ div_nonneg (hξ i hi).le (hy.1 i hi).le
  have hle_enn : (∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (α i)) ≤
      ∑ i ∈ s, ENNReal.ofReal (ξ i) / ENNReal.ofReal (y i) :=
    hα_min (posSimplexBudgetSet_subset hy)
  rw [ennreal_sum_div_eq_ofReal_of_mem_pos hξ hpos,
    ennreal_sum_div_eq_ofReal_of_mem_pos hξ hy] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff hy_nn).mp hle_enn

end HarmonicSimplexMin

/-! ### Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

/-- Concrete `Fin 2` witness for harmonic-weighted simplex minimization with `ξ = ![1, 4]` and
`P = 1`, giving optimal allocation `(1/3, 2/3)` with minimum objective `9`, strict suboptimality
`10 > 9` of the uniform allocation `(1/2, 1/2)`, and global extended-real optimality on
`simplexBudgetSet Finset.univ 1`. -/
theorem exists_harmonicSimplex_witness_fin2 :
    let ξ : Fin 2 → ℝ := ![1, 4]
    let α := harmonicSimplexMinimizer ξ Finset.univ 1
    let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
    α 0 = 1 / 3 ∧ α 1 = 2 / 3 ∧
      u ∈ posSimplexBudgetSet Finset.univ 1 ∧
      ∑ i : Fin 2, ξ i / α i = 9 ∧
      ∑ i : Fin 2, ξ i / u i = 10 ∧
      ∑ i : Fin 2, ξ i / α i < ∑ i : Fin 2, ξ i / u i ∧
      IsMinOn (fun y : Fin 2 → ℝ ↦ ∑ i, ξ i / y i) (posSimplexBudgetSet Finset.univ 1) α ∧
      IsMinOn (fun y : Fin 2 → ℝ ↦ ∑ i, ENNReal.ofReal (ξ i) / ENNReal.ofReal (y i))
        (simplexBudgetSet Finset.univ 1) α := by
  intro ξ α u
  have hξ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < ξ i := by
    intro i _
    fin_cases i <;> simp [ξ]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_sqrt : ∑ j : Fin 2, Real.sqrt (ξ j) = 3 := by
    rw [Fin.sum_univ_two]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one]
    rw [h4]
    norm_num
  have h0 : α 0 = 1 / 3 := by
    simp only [α, harmonicSimplexMinimizer_apply, hsum_sqrt, ξ, Matrix.cons_val_zero,
      Real.sqrt_one]
    norm_num
  have h1 : α 1 = 2 / 3 := by
    simp only [α, harmonicSimplexMinimizer_apply, hsum_sqrt, ξ, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [h4]
    norm_num
  have hu_mem : u ∈ posSimplexBudgetSet Finset.univ 1 := by
    refine ⟨fun _ _ ↦ by norm_num [u], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [u]
  have hval : ∑ i : Fin 2, ξ i / α i = 9 := by
    rw [sum_div_harmonicSimplexMinimizer Finset.univ_nonempty one_pos hξ, hsum_sqrt]
    norm_num
  have hu_val : ∑ i : Fin 2, ξ i / u i = 10 := by
    rw [Fin.sum_univ_two]
    simp only [ξ, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨h0, h1, hu_mem, hval, hu_val, by linarith,
    isMinOn_harmonicSimplexMinimizer Finset.univ_nonempty one_pos hξ,
    isMinOn_ennreal_harmonicSimplexMinimizer Finset.univ_nonempty one_pos hξ⟩

/-- Concrete `Fin 2` boundary witness for `ennreal_sum_div_eq_top_of_exists_zero`: on
`simplexBudgetSet Finset.univ 1` with `ξ = ![1, 4]`, the boundary allocation `![0, 1]` evaluates
to `⊤` in `ℝ≥0∞`, strictly exceeding the finite minimum `ENNReal.ofReal 9`. -/
theorem exists_ennreal_harmonicSimplex_boundary_top_fin2 :
    let ξ : Fin 2 → ℝ := ![1, 4]
    let b : Fin 2 → ℝ := ![0, 1]
    b ∈ simplexBudgetSet Finset.univ 1 ∧
      (∑ i : Fin 2, ENNReal.ofReal (ξ i) / ENNReal.ofReal (b i)) = ⊤ := by
  intro ξ b
  have hξ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < ξ i := by
    intro i _
    fin_cases i <;> simp [ξ]
  have hb : b ∈ simplexBudgetSet Finset.univ 1 := by
    refine ⟨fun i _ ↦ by fin_cases i <;> simp [b], ?_⟩
    rw [Fin.sum_univ_two]
    simp [b]
  refine ⟨hb, ennreal_sum_div_eq_top_of_exists_zero hξ ⟨0, Finset.mem_univ 0, rfl⟩⟩

end ConcreteWitnesses

end Optimization
