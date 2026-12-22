module

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Optimization.Benders.IntegerLShaped
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Recession Cones of Multipliers, Gauvin's Theorem, and KKT Polytope Extreme Points

Multiplier geometry, recession cones of singular multipliers, Gauvin's characterization of MFCQ,
and Krein–Milman polytope representation for smooth nonlinear programs
$\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **KKT multiplier sets and singular multipliers**: `kktMultiplierSet`, convexity and closedness,
   `IsSingularMultiplier`, `singularMultiplierSet`, gradient formulation, and bidirectional
   correspondence with abnormal Fritz-John points (`yObj = 0`).
2. **Recession cone and Gauvin's Theorem (1977)**: Bonnans–Shapiro recession cone formula
   (`recessionCone_kktMultiplierSet_eq`), boundedness and compactness criteria, singular-multiplier
   equivalence for MFCQ (`hasMFCQ_iff_singularMultiplierSet_eq_empty`), and Gauvin's Theorem
   (`hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet`,
   `hasMFCQ_iff_nonempty_and_isCompact_kktMultiplierSet`,
   `hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet_of_contDiffAt`).
3. **Krein–Milman polytope representation**: finiteness of extreme points
   (`finite_extremePoints_kktMultiplierSet`) and exact convex-hull representation under MFCQ
   (`convexHull_extremePoints_kktMultiplierSet_eq`).
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: multi-multiplier MFCQ extreme-point polytope
   witness (`Optimization.exists_hasMFCQ_extremePoints_kktMultiplierSet_fin2`) and non-MFCQ
   singular-recession witness (`Optimization.exists_not_hasMFCQ_singularMultiplier_recession_fin2`).

## Main declarations

- `kktMultiplierSet`, `kktMultiplierSet_def`, `mem_kktMultiplierSet_iff`,
  `convex_kktMultiplierSet`, `isClosed_kktMultiplierSet`.
- `IsSingularMultiplier`, `isSingularMultiplier_def`, `isSingularMultiplier_iff`,
  `IsSingularMultiplier.feasible`, `IsSingularMultiplier.ne_zero`,
  `IsSingularMultiplier.lam_nonneg`, `IsSingularMultiplier.compl_slackness`,
  `IsSingularMultiplier.sum_eq_zero`, `IsSingularMultiplier.lam_eq_zero_of_not_mem_activeSet`,
  `IsSingularMultiplier.smul`, `IsSingularMultiplier.sum_pos`,
  `IsSingularMultiplier.toFritzJohn`, `IsFritzJohnPoint.toSingularMultiplier`,
  `singularMultiplierSet`, `singularMultiplierSet_def`, `mem_singularMultiplierSet_iff`,
  `isSingularMultiplier_iff_gradient`.
- `recessionCone_kktMultiplierSet_eq`,
  `isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty`,
  `isCompact_kktMultiplierSet_iff_singularMultiplierSet_eq_empty`,
  `hasMFCQ_iff_singularMultiplierSet_eq_empty`,
  `hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet`,
  `hasMFCQ_iff_nonempty_and_isCompact_kktMultiplierSet`,
  `hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet_of_contDiffAt`.
- `finite_extremePoints_kktMultiplierSet`, `convexHull_extremePoints_kktMultiplierSet_eq`.
- `Optimization.exists_hasMFCQ_extremePoints_kktMultiplierSet_fin2`,
  `Optimization.exists_not_hasMFCQ_singularMultiplier_recession_fin2`.

## References

* Mengmeng Song, Yong Xia, *Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and
  applications*, arXiv:2108.08517 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization
namespace NonlinearProgram

/-! ### 1. KKT Multiplier Sets and Singular Multipliers -/

section MultiplierSets
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- The set of KKT multiplier pairs `(μ, lam)` of `P` at `x`. -/
def kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Set ((ιEq → ℝ) × (ιIneq → ℝ)) :=
  {p | P.IsKKTPoint x p.1 p.2}

/-- Definitional unfolding of `NonlinearProgram.kktMultiplierSet`. -/
theorem kktMultiplierSet_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.kktMultiplierSet x = {p | P.IsKKTPoint x p.1 p.2} := rfl

@[simp, grind =] theorem mem_kktMultiplierSet_iff (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {p : (ιEq → ℝ) × (ιIneq → ℝ)} : p ∈ P.kktMultiplierSet x ↔ P.IsKKTPoint x p.1 p.2 :=
  Iff.rfl

/-- The KKT multiplier set `P.kktMultiplierSet x` is convex. -/
theorem convex_kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Convex ℝ (P.kktMultiplierSet x) := by
  intro p hp q hq a b ha hb hab
  refine ⟨hp.1, fun j ↦ add_nonneg (mul_nonneg ha (hp.2.1 j)) (mul_nonneg hb (hq.2.1 j)),
    fun j ↦ ?_, ?_⟩
  · change (a * p.2 j + b * q.2 j) * P.ineqCon j x = 0
    rw [add_mul, mul_assoc, mul_assoc, hp.compl_slackness j, hq.compl_slackness j,
      mul_zero, mul_zero, add_zero]
  · have hsp := sub_eq_zero.1 hp.stationarity; have hsq := sub_eq_zero.1 hq.stationarity
    have hcomb : (∑ i, (a * p.1 i + b * q.1 i) • fderiv ℝ (P.eqCon i) x) +
        (∑ j, (a * p.2 j + b * q.2 j) • fderiv ℝ (P.ineqCon j) x) =
        a • ((∑ i, p.1 i • fderiv ℝ (P.eqCon i) x) +
          (∑ j, p.2 j • fderiv ℝ (P.ineqCon j) x)) +
        b • ((∑ i, q.1 i • fderiv ℝ (P.eqCon i) x) +
          (∑ j, q.2 j • fderiv ℝ (P.ineqCon j) x)) := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_add]; abel
    have hsp' : (∑ i, p.1 i • fderiv ℝ (P.eqCon i) x) +
        (∑ j, p.2 j • fderiv ℝ (P.ineqCon j) x) = fderiv ℝ P.obj x := by rw [← hsp]; abel
    have hsq' : (∑ i, q.1 i • fderiv ℝ (P.eqCon i) x) +
        (∑ j, q.2 j • fderiv ℝ (P.ineqCon j) x) = fderiv ℝ P.obj x := by rw [← hsq]; abel
    rw [sub_sub]
    change fderiv ℝ P.obj x - ((∑ i, (a * p.1 i + b * q.1 i) • fderiv ℝ (P.eqCon i) x) +
      (∑ j, (a * p.2 j + b * q.2 j) • fderiv ℝ (P.ineqCon j) x)) = 0
    rw [hcomb, hsp', hsq', ← add_smul, hab, one_smul, sub_self]

/-- The KKT multiplier set `P.kktMultiplierSet x` is closed in `(ιEq → ℝ) × (ιIneq → ℝ)`. -/
theorem isClosed_kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    IsClosed (P.kktMultiplierSet x) := by
  let ProdT := (ιEq → ℝ) × (ιIneq → ℝ)
  have heq : P.kktMultiplierSet x =
      {p : ProdT | P.IsFeasible x} ∩ (⋂ j : ιIneq, {p : ProdT | 0 ≤ p.2 j}) ∩
      (⋂ j : ιIneq, {p : ProdT | p.2 j * P.ineqCon j x = 0}) ∩
      {p : ProdT | fderiv ℝ P.obj x - (∑ i : ιEq, p.1 i • fderiv ℝ (P.eqCon i) x) -
        (∑ j : ιIneq, p.2 j • fderiv ℝ (P.ineqCon j) x) = 0} := by
    ext p
    simp only [ProdT, mem_kktMultiplierSet_iff, isKKTPoint_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred, and_assoc]
  rw [heq]
  have hfeas_cl : IsClosed {p : ProdT | P.IsFeasible x} := by
    by_cases hf : P.IsFeasible x
    · rw [show {p : ProdT | P.IsFeasible x} = Set.univ from Set.ext fun _ ↦ iff_of_true hf trivial]
      exact isClosed_univ
    · rw [show {p : ProdT | P.IsFeasible x} = ∅ from Set.ext fun _ ↦ iff_of_false hf id]
      exact isClosed_empty
  exact (((hfeas_cl.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const
    ((continuous_apply j).comp continuous_snd))).inter (isClosed_iInter fun j ↦ isClosed_eq
    (((continuous_apply j).comp continuous_snd).mul continuous_const) continuous_const)).inter
    (isClosed_eq ((continuous_const.sub (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).smul continuous_const)).sub
      (continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).smul continuous_const)) continuous_const))

/-- Singular (abnormal) multipliers `(μ, lam)` at `x`: primal feasibility, `(μ, lam) ≠ 0`,
nonnegativity `0 ≤ lam`, complementary slackness `lam j * ineqCon j x = 0`, and vanishing of the
constraint derivative combination. -/
def IsSingularMultiplier (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : Prop :=
  P.IsFeasible x ∧ (μ, lam) ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
    (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0

/-- Definitional unfolding of `NonlinearProgram.IsSingularMultiplier`. -/
theorem isSingularMultiplier_def (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.IsSingularMultiplier x μ lam = (P.IsFeasible x ∧ (μ, lam) ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0) := rfl

@[simp, grind =] theorem isSingularMultiplier_iff (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.IsSingularMultiplier x μ lam ↔ P.IsFeasible x ∧ (μ, lam) ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 := Iff.rfl

section SingularProjections
variable {P : NonlinearProgram E ιEq ιIneq} {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}

/-- Primal feasibility of a singular multiplier. -/
theorem IsSingularMultiplier.feasible (h : P.IsSingularMultiplier x μ lam) : P.IsFeasible x := h.1

/-- Non-triviality `(μ, lam) ≠ 0` of a singular multiplier. -/
theorem IsSingularMultiplier.ne_zero (h : P.IsSingularMultiplier x μ lam) : (μ, lam) ≠ 0 := h.2.1

/-- Nonnegativity of inequality multipliers for a singular multiplier. -/
theorem IsSingularMultiplier.lam_nonneg (h : P.IsSingularMultiplier x μ lam) (j : ιIneq) :
    0 ≤ lam j := h.2.2.1 j

/-- Complementary slackness for a singular multiplier. -/
theorem IsSingularMultiplier.compl_slackness (h : P.IsSingularMultiplier x μ lam) (j : ιIneq) :
    lam j * P.ineqCon j x = 0 := h.2.2.2.1 j

/-- Vanishing constraint-derivative combination for a singular multiplier. -/
theorem IsSingularMultiplier.sum_eq_zero (h : P.IsSingularMultiplier x μ lam) :
    (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 :=
  h.2.2.2.2

/-- Every inactive inequality multiplier vanishes for a singular multiplier. -/
theorem IsSingularMultiplier.lam_eq_zero_of_not_mem_activeSet
    (h : P.IsSingularMultiplier x μ lam) {j : ιIneq} (hj : j ∉ P.activeSet x) : lam j = 0 :=
  (mul_eq_zero.1 (h.compl_slackness j)).resolve_right hj

/-- Positive scaling preserves singular multipliers. -/
theorem IsSingularMultiplier.smul (h : P.IsSingularMultiplier x μ lam) {c : ℝ} (hc : 0 < c) :
    P.IsSingularMultiplier x (c • μ) (c • lam) := by
  refine ⟨h.feasible, fun h0 ↦ h.ne_zero (Prod.ext ?_ ?_),
    fun j ↦ mul_nonneg hc.le (h.lam_nonneg j),
    fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h.compl_slackness j, mul_zero], ?_⟩
  · ext i; exact (mul_eq_zero.1 (congr_fun (congr_arg Prod.fst h0) i)).resolve_left hc.ne'
  · ext j; exact (mul_eq_zero.1 (congr_fun (congr_arg Prod.snd h0) j)).resolve_left hc.ne'
  · simpa only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, ← smul_add,
      smul_zero] using congr_arg (c • ·) h.sum_eq_zero

/-- The $\ell_1$ norm `(∑ i, |μ i|) + (∑ j, lam j)` of any singular multiplier is strictly
positive. -/
theorem IsSingularMultiplier.sum_pos (h : P.IsSingularMultiplier x μ lam) :
    0 < (∑ i, |μ i|) + (∑ j, lam j) := by
  have hnn1 : 0 ≤ ∑ i : ιEq, |μ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∑ j : ιIneq, lam j := Finset.sum_nonneg fun j _ ↦ h.lam_nonneg j
  by_contra hle
  have hs0 : (∑ i, |μ i|) + (∑ j, lam j) = 0 := le_antisymm (not_lt.1 hle) (add_nonneg hnn1 hnn2)
  have h10 : ∑ i : ιEq, |μ i| = 0 := by linarith
  have h20 : ∑ j : ιIneq, lam j = 0 := by linarith
  exact h.ne_zero (Prod.ext
    (funext fun i ↦ abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h10 i (Finset.mem_univ i)))
    (funext fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h.lam_nonneg k).1 h20 j
      (Finset.mem_univ j)))

/-- Normalization of a singular multiplier `(μ, lam)` to an abnormal Fritz-John point with
`yObj = 0`. -/
theorem IsSingularMultiplier.toFritzJohn (h : P.IsSingularMultiplier x μ lam) :
    let s : ℝ := (∑ i, |μ i|) + (∑ j, lam j)
    P.IsFritzJohnPoint x 0 (fun i ↦ μ i / s) (fun j ↦ lam j / s) := by
  intro s
  have hs_pos : 0 < s := h.sum_pos
  refine ⟨h.feasible, le_rfl, fun j ↦ div_nonneg (h.lam_nonneg j) hs_pos.le, ?_,
    fun j ↦ by rw [div_mul_eq_mul_div, h.compl_slackness j, zero_div], ?_⟩
  · have habs : ∑ i : ιEq, |μ i / s| = (∑ i : ιEq, |μ i|) / s := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_div, abs_of_pos hs_pos]
    rw [zero_add, habs, ← Finset.sum_div, ← add_div, div_self hs_pos.ne']
  · have hs_sum := congr_arg (s⁻¹ • ·) h.sum_eq_zero
    simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at hs_sum
    rw [zero_smul, zero_sub, sub_eq_add_neg, ← neg_add, neg_eq_zero]
    simpa only [div_eq_inv_mul] using hs_sum

end SingularProjections

/-- Every abnormal Fritz-John point `(x, 0, yEq, yIneq)` is a singular multiplier. -/
theorem IsFritzJohnPoint.toSingularMultiplier {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {yEq : ιEq → ℝ} {yIneq : ιIneq → ℝ} (h : P.IsFritzJohnPoint x 0 yEq yIneq) :
    P.IsSingularMultiplier x yEq yIneq := by
  refine ⟨h.feasible, fun h0 ↦ ?_, h.yIneq_nonneg, h.compl_slackness, ?_⟩
  · have h1 := h.sum_eq_one
    have hyEq : yEq = 0 := congr_arg Prod.fst h0
    have hyIneq : yIneq = 0 := congr_arg Prod.snd h0
    simp [hyEq, hyIneq] at h1
  · have hs := h.stationarity
    rw [zero_smul, zero_sub, sub_eq_zero] at hs; rw [← hs, add_neg_cancel]

/-- The set of singular multiplier pairs `(μ, lam)` of `P` at `x`. -/
def singularMultiplierSet (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Set ((ιEq → ℝ) × (ιIneq → ℝ)) :=
  {p | P.IsSingularMultiplier x p.1 p.2}

/-- Definitional unfolding of `NonlinearProgram.singularMultiplierSet`. -/
theorem singularMultiplierSet_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    P.singularMultiplierSet x = {p | P.IsSingularMultiplier x p.1 p.2} := rfl

@[simp, grind =] theorem mem_singularMultiplierSet_iff (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {p : (ιEq → ℝ) × (ιIneq → ℝ)} :
    p ∈ P.singularMultiplierSet x ↔ P.IsSingularMultiplier x p.1 p.2 := Iff.rfl

end MultiplierSets

section SingularGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Equivalent gradient formulation of `IsSingularMultiplier` on a complete inner product space. -/
theorem isSingularMultiplier_iff_gradient (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.IsSingularMultiplier x μ lam ↔ P.IsFeasible x ∧ (μ, lam) ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧
      (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x) = 0 := by
  rw [isSingularMultiplier_iff]
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x)) =
      (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by
    simp [map_add, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

end SingularGradient

/-! ### 2. Recession Cone, Gauvin's Theorem (1977), and Polytope Extreme Points -/

section SeparationAndSurjectivityHelpers

private lemma exists_nonneg_dual_disjoint_range {E κ : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (K : Submodule ℝ E) (T : E →L[ℝ] (κ → ℝ)) (_hκ : Nonempty κ)
    (hdisj : Disjoint {u : κ → ℝ | ∀ k, 0 < u k} (Set.range fun z : K ↦ T z)) :
    ∃ α : κ → ℝ, (∀ k, 0 ≤ α k) ∧ α ≠ 0 ∧ ∀ z : K, ∑ k, α k * T z k = 0 := by
  classical
  let Ppos : Set (κ → ℝ) := {u | ∀ k, 0 < u k}
  let U : Set (κ → ℝ) := Set.range fun z : K ↦ T z
  have hP_conv : Convex ℝ Ppos := fun _ hu _ hv _ _ ha hb hab k ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hv k
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu k)) (mul_nonneg hb (hv k).le)
  have hP_open : IsOpen Ppos := by
    have heq : Ppos = ⋂ k : κ, (fun u : κ → ℝ ↦ u k) ⁻¹' Ioi 0 := by ext u; simp [Ppos]
    rw [heq]; exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (continuous_apply k)
  have hU_conv : Convex ℝ U := by
    intro _ ⟨z₁, hz₁⟩ _ ⟨z₂, hz₂⟩ a b _ _ _
    refine ⟨a • z₁ + b • z₂, ?_⟩
    rw [← hz₁, ← hz₂]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul,
      map_add, map_smul]
  obtain ⟨φ, c, hφ_pos, hφ_U⟩ := geometric_hahn_banach_open hP_conv hP_open hU_conv hdisj
  let ones : κ → ℝ := fun _ ↦ 1
  have hones_pos : ones ∈ Ppos := fun _ ↦ zero_lt_one
  let α : κ → ℝ := fun k ↦ - φ (Pi.single k (1 : ℝ))
  have hα_nn : ∀ k : κ, 0 ≤ α k := fun k ↦ by
    by_contra hneg; have hp : 0 < φ (Pi.single k (1 : ℝ)) := by dsimp only [α] at hneg; linarith
    let t : ℝ := max 1 ((|c - φ ones| + 1) / φ (Pi.single k (1 : ℝ)))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt_c := hφ_pos (ones + t • Pi.single k (1 : ℝ)) fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, ones]
        linarith [ht_pos]
      · simp [ones, hjk]
    rw [map_add, map_smul, smul_eq_mul] at hlt_c
    have hle := mul_le_mul_of_nonneg_right
      (le_max_right 1 ((|c - φ ones| + 1) / φ (Pi.single k (1 : ℝ)))) hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at hle; linarith [le_abs_self (c - φ ones)]
  have hφ_eval : ∀ w : κ → ℝ, φ w = -(∑ k, α k * w k) := fun w ↦ by
    have hw : w = ∑ k : κ, w k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, α, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hφ0 : φ = 0 := ContinuousLinearMap.ext fun w ↦ by simp [hφ_eval w, h0]
    have hlt := hφ_pos ones hones_pos; have hle := hφ_U (T (0 : K)) ⟨0, rfl⟩
    simp only [hφ0, zero_apply] at hlt hle; linarith
  have hker : ∀ z : K, ∑ k, α k * T z k = 0 := fun z ↦ by
    have hline : ∀ t : ℝ, c ≤ t * φ (T z) := fun t ↦ by
      have hle := hφ_U (T (t • z)) ⟨t • z, rfl⟩
      rwa [T.map_smul, map_smul, smul_eq_mul] at hle
    have hφTz : φ (T z) = 0 := by
      by_contra hne
      have hle := hline ((c - 1) / φ (T z)); rw [div_mul_cancel₀ _ hne] at hle; linarith
    linarith [hφ_eval (T z)]
  exact ⟨α, hα_nn, hα_ne, hker⟩

private lemma surjective_pi_fderiv_of_linearIndependent {E ιEq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ιEq]
    (eqCon : ιEq → E → ℝ) (x : E)
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (eqCon i) x)) :
    Function.Surjective (ContinuousLinearMap.pi fun i : ιEq ↦ fderiv ℝ (eqCon i) x) := by
  classical
  cases nonempty_fintype ιEq
  let P_eq : NonlinearProgram E ιEq Empty := ⟨fun _ ↦ 0, eqCon, isEmptyElim⟩
  have hlicq : P_eq.HasLICQ x := by
    rw [P_eq.hasLICQ_iff]
    let e : ιEq ⊕ {j : Empty // P_eq.ineqCon j x = 0} ≃ ιEq := Equiv.sumEmpty _ _
    have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ (P_eq.eqCon i) x)
        (fun j : {j : Empty // P_eq.ineqCon j x = 0} ↦ fderiv ℝ (P_eq.ineqCon j.val) x) =
        (fun i : ιEq ↦ fderiv ℝ (eqCon i) x) ∘ e := by
      ext (i | ⟨j, _⟩) <;> [rfl; exact j.elim]
    rw [hcomp]; exact hEqIndep.comp e e.injective
  have hr := (P_eq.hasLICQ_iff_range_eq_top x).1 hlicq
  rw [LinearMap.range_eq_top] at hr
  intro y
  obtain ⟨u, hu⟩ := hr (Sum.elim y isEmptyElim)
  exact ⟨u, funext fun i ↦ congr_fun hu (Sum.inl i)⟩

private lemma exists_lift_of_linearIndependent_eqDeriv {E ιEq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq]
    (eqCon : ιEq → E → ℝ) {x : E}
    (hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (eqCon i) x))
    (L : StrongDual ℝ E) (hL_ker : ∀ z : E, (∀ i, fderiv ℝ (eqCon i) x z = 0) → L z = 0) :
    ∃ μ : ιEq → ℝ, L = ∑ i, μ i • fderiv ℝ (eqCon i) x := by
  classical
  have hsurj := surjective_pi_fderiv_of_linearIndependent eqCon x hEqIndep
  have hv_ex : ∀ i : ιEq, ∃ v : E, ∀ k : ιEq,
      fderiv ℝ (eqCon k) x v = if k = i then 1 else 0 := fun i ↦ by
    obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : ℝ))
    exact ⟨v, fun k ↦ by simpa [Pi.single_apply, eq_comm] using congr_fun hv k⟩
  choose v hv using hv_ex
  refine ⟨fun i ↦ L (v i), ContinuousLinearMap.ext fun w ↦ ?_⟩
  let z : E := w - ∑ i : ιEq, fderiv ℝ (eqCon i) x w • v i
  have hLz := hL_ker z fun k ↦ by
    simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, hv, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hLz
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hLz]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_subtype_filter_eq {ι M : Type*} [AddCommMonoid M] [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (f : {j : ι // p j} → M) (g : ι → M)
    (hg : ∀ j (hj : p j), g j = f ⟨j, hj⟩) (h0 : ∀ j, ¬ p j → g j = 0) :
    ∑ j : ι, g j = ∑ j : {j : ι // p j}, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ p j), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_filter.1 hj).2
  rw [hinact, add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun j _ ↦ ⟨j.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
    (fun j hj ↦ hg j (Finset.mem_filter.1 hj).2)

end SeparationAndSurjectivityHelpers

section RecessionAndGauvin
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma singularMultiplier_of_ray {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {p₀ d : (ιEq → ℝ) × (ιIneq → ℝ)} (hp₀ : p₀ ∈ P.kktMultiplierSet x) (hd0 : d ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • d ∈ P.kktMultiplierSet x) :
    d ∈ P.singularMultiplierSet x := by
  have hp₁ : P.IsKKTPoint x (p₀.1 + d.1) (p₀.2 + d.2) := by
    have h1 := hray 1 zero_le_one; rwa [one_smul] at h1
  refine ⟨hp₀.1, hd0, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · by_contra hneg; have hlt : d.2 j < 0 := not_le.1 hneg
    let t : ℝ := (|p₀.2 j| + 1) / (-d.2 j)
    have hmem := (hray t (div_nonneg (by positivity) (by linarith))).2.1 j
    change 0 ≤ p₀.2 j + t * d.2 j at hmem
    have hmul : t * (-d.2 j) = |p₀.2 j| + 1 := div_mul_cancel₀ _ (by linarith)
    linarith [le_abs_self (p₀.2 j)]
  · have h1 := hp₁.compl_slackness j; have h0 := hp₀.compl_slackness j
    change (p₀.2 j + d.2 j) * P.ineqCon j x = 0 at h1; linarith
  · have hdiff := congr_arg₂ (· - ·) hp₀.stationarity hp₁.stationarity
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sub_self] at hdiff
    abel_nf at hdiff ⊢; exact hdiff

/-- **Bonnans–Shapiro recession cone formula**: whenever `P.kktMultiplierSet x` is nonempty, its
recession cone in `(ιEq → ℝ) × (ιIneq → ℝ)` is `insert 0 (P.singularMultiplierSet x)`. -/
theorem recessionCone_kktMultiplierSet_eq (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hne : (P.kktMultiplierSet x).Nonempty) :
    (Set.recessionCone ℝ (P.kktMultiplierSet x) : Set ((ιEq → ℝ) × (ιIneq → ℝ))) =
      insert 0 (P.singularMultiplierSet x) := by
  ext d
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_insert_iff]
  constructor
  · intro hd
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · obtain ⟨p₀, hp₀⟩ := hne
      exact Or.inr (singularMultiplier_of_ray hp₀ hd0 (hd p₀ hp₀))
  · rintro (rfl | hd) p hp t ht
    · simpa using hp
    · refine ⟨hp.1, fun j ↦ add_nonneg (hp.2.1 j) (mul_nonneg ht (hd.lam_nonneg j)),
        fun j ↦ ?_, ?_⟩
      · change (p.2 j + t * d.2 j) * P.ineqCon j x = 0
        rw [add_mul, hp.compl_slackness j, mul_assoc, hd.compl_slackness j, mul_zero, add_zero]
      · have hs := congr_arg₂ (fun A B ↦ A - t • B) hp.stationarity hd.sum_eq_zero
        rw [smul_zero, sub_zero] at hs; simp only [smul_add, Finset.smul_sum, smul_smul] at hs
        change fderiv ℝ P.obj x - (∑ i, (p.1 i + t * d.1 i) • fderiv ℝ (P.eqCon i) x) -
          (∑ j, (p.2 j + t * d.2 j) • fderiv ℝ (P.ineqCon j) x) = 0
        simp only [add_smul, Finset.sum_add_distrib]; abel_nf at hs ⊢; exact hs

/-- A nonempty KKT multiplier set is bounded iff there are no nonzero singular multipliers. -/
theorem isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hne : (P.kktMultiplierSet x).Nonempty) :
    Bornology.IsBounded (P.kktMultiplierSet x) ↔ P.singularMultiplierSet x = ∅ := by
  let ProdT := (ιEq → ℝ) × (ιIneq → ℝ)
  constructor
  · intro hbdd; rw [Set.eq_empty_iff_forall_notMem]; intro d hd
    have hrec : d ∈ Set.recessionCone ℝ (P.kktMultiplierSet x) := by
      rw [← SetLike.mem_coe, P.recessionCone_kktMultiplierSet_eq hne]; exact Or.inr hd
    obtain ⟨p₀, hp₀⟩ := hne; obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ProdT)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd.ne_zero
    let t : ℝ := (max C 0 + ‖p₀‖ + 1) / ‖d‖
    have ht : 0 ≤ t := div_nonneg (by positivity) hd_pos.le
    have hball : ‖p₀ + t • d‖ ≤ C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hC (Set.mem_recessionCone.1 hrec p₀ hp₀ t ht)
    have htri : t * ‖d‖ ≤ ‖p₀ + t • d‖ + ‖p₀‖ := calc
      t * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      _ = ‖(p₀ + t • d) - p₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖p₀ + t • d‖ + ‖p₀‖ := norm_sub_le _ _
    have hmul : t * ‖d‖ = max C 0 + ‖p₀‖ + 1 := div_mul_cancel₀ _ hd_pos.ne'
    linarith [le_max_left C 0]
  · intro hempty; by_contra hnotbdd; obtain ⟨p₀, hp₀⟩ := hne
    have hunb : ∀ n : ℕ, ∃ p ∈ P.kktMultiplierSet x, (n : ℝ) + 1 < ‖p - p₀‖ := fun n ↦ by
      by_contra hno; push Not at hno; apply hnotbdd
      refine isBounded_iff_forall_norm_le.2 ⟨(n : ℝ) + 1 + ‖p₀‖, fun p hp ↦ ?_⟩
      calc ‖p‖ = ‖(p - p₀) + p₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ (n : ℝ) + 1 + ‖p₀‖ := add_le_add (hno p hp) le_rfl
    choose p hp_mem hp_norm using hunb
    have hpos_norm : ∀ n : ℕ, 0 < ‖p n - p₀‖ :=
      fun n ↦ lt_trans (Nat.cast_add_one_pos n) (hp_norm n)
    let dSeq : ℕ → ProdT := fun n ↦ ‖p n - p₀‖⁻¹ • (p n - p₀)
    obtain ⟨d, hd_mem, φ, hφ_mono, hd_tend⟩ :=
      (isCompact_sphere (0 : ProdT) 1).tendsto_subseq (x := dSeq) fun n ↦ by
        simp [dSeq, norm_smul, inv_mul_cancel₀ (hpos_norm n).ne']
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hd_mem; norm_num at hd_mem
    have hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • d ∈ P.kktMultiplierSet x := fun t ht ↦ by
      have hnorm_tend : Tendsto (fun k ↦ ‖p (φ k) - p₀‖) atTop atTop :=
        tendsto_atTop.2 fun R ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt R
          refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
          have hle : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.2 (hk.trans (hφ_mono.id_le k))
          linarith [hp_norm (φ k)]
      have hseq_mem : ∀ᶠ k in atTop, p₀ + t • dSeq (φ k) ∈ P.kktMultiplierSet x := by
        filter_upwards [hnorm_tend.eventually_ge_atTop t] with k hk
        have hpk_pos : 0 < ‖p (φ k) - p₀‖ := hpos_norm (φ k)
        let θ : ℝ := t / ‖p (φ k) - p₀‖
        have hcombo : (1 - θ) • p₀ + θ • p (φ k) = p₀ + t • dSeq (φ k) := by
          dsimp only [θ, dSeq]; rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]
          abel_nf
        rw [← hcombo]
        exact (P.convex_kktMultiplierSet x) hp₀ (hp_mem (φ k))
          (sub_nonneg.2 ((div_le_one hpk_pos).2 hk)) (div_nonneg ht hpk_pos.le) (sub_add_cancel 1 θ)
      exact (P.isClosed_kktMultiplierSet x).mem_of_tendsto
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hd_tend)) hseq_mem
    have hd_sing := singularMultiplier_of_ray hp₀ hd_ne hray
    rw [hempty] at hd_sing; exact hd_sing

/-- A nonempty KKT multiplier set is compact iff there are no nonzero singular multipliers. -/
theorem isCompact_kktMultiplierSet_iff_singularMultiplierSet_eq_empty
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hne : (P.kktMultiplierSet x).Nonempty) :
    IsCompact (P.kktMultiplierSet x) ↔ P.singularMultiplierSet x = ∅ := by
  rw [← P.isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty hne]
  exact ⟨fun h ↦ h.isBounded, fun h ↦
    Metric.isCompact_of_isClosed_isBounded (P.isClosed_kktMultiplierSet x) h⟩

/-- **Singular-multiplier characterization of MFCQ**: at a feasible point `x`, `P.HasMFCQ x` holds
iff `P.singularMultiplierSet x = ∅`. -/
theorem hasMFCQ_iff_singularMultiplierSet_eq_empty (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) :
    P.HasMFCQ x ↔ P.singularMultiplierSet x = ∅ := by
  constructor
  · intro hmfcq; rw [Set.eq_empty_iff_forall_notMem]
    exact fun _ hp ↦ lt_irrefl (0 : ℝ) (hp.toFritzJohn.yObj_pos_of_hasMFCQ hmfcq)
  · intro hempty; classical
    have hEqIndep : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) := by
      rw [Fintype.linearIndependent_iff]; intro μ hsum; by_contra hne
      have hmem : (μ, 0) ∈ P.singularMultiplierSet x :=
        ⟨hx, fun h0 ↦ hne fun i ↦ congr_fun (congr_arg Prod.fst h0) i,
          fun _ ↦ le_rfl, fun _ ↦ zero_mul _, by simpa using hsum⟩
      rw [hempty] at hmem; exact hmem
    refine ⟨hEqIndep, ?_⟩
    let A := {j : ιIneq // j ∈ P.activeSet x}
    by_cases hA : Nonempty A
    · let K : Submodule ℝ E := (ContinuousLinearMap.pi fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x).ker
      let T : E →L[ℝ] (A → ℝ) := ContinuousLinearMap.pi fun j : A ↦ fderiv ℝ (P.ineqCon j.val) x
      by_cases hhit : ∃ z ∈ K, ∀ j : A, 0 < T z j
      · obtain ⟨d, hdK, hdA⟩ := hhit
        exact ⟨d, fun i ↦ congr_fun (LinearMap.mem_ker.1 hdK) i, fun j hj ↦ hdA ⟨j, hj⟩⟩
      · exfalso
        have hdisj : Disjoint {u : A → ℝ | ∀ j, 0 < u j} (Set.range fun z : K ↦ T z) := by
          rw [Set.disjoint_left]; rintro u hu ⟨z, rfl⟩
          exact hhit ⟨z.val, z.property, fun j ↦ hu j⟩
        obtain ⟨α, hα_nn, hα_ne, hα_ker⟩ := exists_nonneg_dual_disjoint_range K T hA hdisj
        let lam : ιIneq → ℝ := fun j ↦ if hj : j ∈ P.activeSet x then α ⟨j, hj⟩ else 0
        have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by
          dsimp only [lam]; split_ifs with hj <;> [exact hα_nn _; exact le_rfl]
        have hlam_comp : ∀ j, lam j * P.ineqCon j x = 0 := fun j ↦ by
          dsimp only [lam]; split_ifs with hj <;> [rw [(P.mem_activeSet_iff).1 hj, mul_zero];
            rw [zero_mul]]
        have hlam_ne : lam ≠ 0 := fun h0 ↦ hα_ne <| funext fun j ↦ by
          have hj := congr_fun h0 j.val; simp only [lam, j.property, ↓reduceDIte] at hj; exact hj
        let L : StrongDual ℝ E := ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x
        have hL_ker : ∀ z : E, (∀ i, fderiv ℝ (P.eqCon i) x z = 0) → L z = 0 := fun z hz ↦ by
          have hsum_lam : ∑ j : ιIneq, lam j * fderiv ℝ (P.ineqCon j) x z =
              ∑ j : A, α j * T z j :=
            sum_subtype_filter_eq (fun j ↦ j ∈ P.activeSet x) (fun j ↦ α j * T z j)
              (fun j ↦ lam j * fderiv ℝ (P.ineqCon j) x z)
              (fun j hj ↦ by simp only [lam, hj, ↓reduceDIte, T, ContinuousLinearMap.pi_apply])
              (fun j hj ↦ by simp only [lam, hj, ↓reduceDIte, zero_mul])
          simpa [L, hsum_lam] using hα_ker ⟨z, funext hz⟩
        obtain ⟨μ, hL_eq⟩ := exists_lift_of_linearIndependent_eqDeriv P.eqCon hEqIndep L hL_ker
        have hmem : (-μ, lam) ∈ P.singularMultiplierSet x := by
          refine ⟨hx, fun h0 ↦ hlam_ne (congr_arg Prod.snd h0), hlam_nn, hlam_comp, ?_⟩
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
          change -(∑ i, μ i • fderiv ℝ (P.eqCon i) x) + L = 0; rw [← hL_eq, neg_add_cancel]
        rw [hempty] at hmem; exact hmem
    · refine ⟨0, fun i ↦ map_zero _, fun j hj ↦ absurd ⟨j, hj⟩ hA⟩

end RecessionAndGauvin

section GauvinTheorem
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Gauvin's Theorem (1977)**: at a local minimizer `x` of `P.obj` on `P.feasibleSet` where
`P.obj` and `P.ineqCon` are Fréchet differentiable at `x` and `P.eqCon` are strictly differentiable
at `x`, `P.HasMFCQ x` holds if and only if `P.kktMultiplierSet x` is nonempty and bounded. -/
theorem hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.HasMFCQ x ↔ (P.kktMultiplierSet x).Nonempty ∧ Bornology.IsBounded (P.kktMultiplierSet x) := by
  constructor
  · intro hmfcq
    obtain ⟨μ, lam, hkkt⟩ :=
      P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hx hmin hObj hEq hIneq hmfcq
    have hne : (P.kktMultiplierSet x).Nonempty := ⟨(μ, lam), hkkt⟩
    exact ⟨hne, (P.isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty hne).2
      ((P.hasMFCQ_iff_singularMultiplierSet_eq_empty hx).1 hmfcq)⟩
  · rintro ⟨hne, hbdd⟩
    rw [P.hasMFCQ_iff_singularMultiplierSet_eq_empty hx]
    exact (P.isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty hne).1 hbdd

/-- Compactness form of **Gauvin's Theorem (1977)**: under the regularity assumptions of
`hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet`, `P.HasMFCQ x` holds iff
`P.kktMultiplierSet x` is nonempty and compact. -/
theorem hasMFCQ_iff_nonempty_and_isCompact_kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.HasMFCQ x ↔ (P.kktMultiplierSet x).Nonempty ∧ IsCompact (P.kktMultiplierSet x) := by
  rw [P.hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet hx hmin hObj hEq hIneq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ Metric.isCompact_of_isClosed_isBounded (P.isClosed_kktMultiplierSet x) h,
      fun h ↦ h.isBounded⟩

/-- $C^1$ specialization of **Gauvin's Theorem (1977)**. -/
theorem hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet_of_contDiffAt
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) :
    P.HasMFCQ x ↔
      (P.kktMultiplierSet x).Nonempty ∧ Bornology.IsBounded (P.kktMultiplierSet x) :=
  P.hasMFCQ_iff_nonempty_and_isBounded_kktMultiplierSet hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ (hIneq j).differentiableAt one_ne_zero)

end GauvinTheorem

/-! ### 3. Krein–Milman Polytope Representation of KKT Multipliers -/

section KreinMilmanPolytope
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma linearEquiv_extremePoints_image_subset {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (S : Set V) :
    (e '' S).extremePoints ℝ ⊆ e '' (S.extremePoints ℝ) := by
  intro y hy
  rw [mem_extremePoints_iff_left] at hy
  obtain ⟨⟨x, hxS, rfl⟩, hy_ext⟩ := hy
  refine ⟨x, mem_extremePoints_iff_left.2 ⟨hxS, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩,
    rfl⟩
  refine e.injective (hy_ext (e x₁) ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, ?_⟩)
  rw [← map_smul, ← map_smul, ← map_add, hmix]

/-- In finite dimensions with finitely many constraints, `P.kktMultiplierSet x` has finitely many
extreme points. -/
theorem finite_extremePoints_kktMultiplierSet (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    ((P.kktMultiplierSet x).extremePoints ℝ).Finite := by
  classical
  by_cases hfeas : P.IsFeasible x
  · let b := Module.finBasis ℝ E
    let Row := ιIneq ⊕ (Bool × ιIneq) ⊕ (Bool × Fin (Module.finrank ℝ E))
    let A : Matrix Row (ιEq ⊕ ιIneq) ℝ := Matrix.of fun r c ↦ match r, c with
      | Sum.inl j, Sum.inl _ => 0
      | Sum.inl j, Sum.inr j' => if j = j' then -1 else 0
      | Sum.inr (Sum.inl _), Sum.inl _ => 0
      | Sum.inr (Sum.inl (s, j)), Sum.inr j' =>
          if j = j' then (if s then P.ineqCon j x else -P.ineqCon j x) else 0
      | Sum.inr (Sum.inr (s, k)), Sum.inl i =>
          if s then fderiv ℝ (P.eqCon i) x (b k) else -fderiv ℝ (P.eqCon i) x (b k)
      | Sum.inr (Sum.inr (s, k)), Sum.inr j =>
          if s then fderiv ℝ (P.ineqCon j) x (b k) else -fderiv ℝ (P.ineqCon j) x (b k)
    let rhs : Row → ℝ := fun r ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (s, k)) =>
          if s then fderiv ℝ P.obj x (b k) else -fderiv ℝ P.obj x (b k)
    let e : (ιEq ⊕ ιIneq → ℝ) ≃ₗ[ℝ] (ιEq → ℝ) × (ιIneq → ℝ) :=
      { toFun := fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr), invFun := fun p ↦ Sum.elim p.1 p.2
        left_inv := fun f ↦ by ext ⟨⟩ <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have himg : e '' A.halfspacePolyhedron rhs = P.kktMultiplierSet x := by
      ext ⟨μ, lam⟩
      simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
        mem_kktMultiplierSet_iff, isKKTPoint_iff]
      constructor
      · rintro ⟨w, hw, hwe⟩
        obtain ⟨rfl, rfl⟩ : w ∘ Sum.inl = μ ∧ w ∘ Sum.inr = lam :=
          ⟨congr_arg Prod.fst hwe, congr_arg Prod.snd hwe⟩
        refine ⟨hfeas, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · simpa [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hw (Sum.inl j)
        · have h1 := hw (Sum.inr (Sum.inl (true, j)))
          have h2 := hw (Sum.inr (Sum.inl (false, j)))
          simp only [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add, ↓reduceIte, Bool.false_eq_true, mul_comm,
            mul_ite, Finset.sum_ite_eq, Finset.mem_univ, mul_neg] at h1 h2
          change w (Sum.inr j) * P.ineqCon j x = 0
          linarith
        · have hbasis : ∀ k : Fin (Module.finrank ℝ E),
              (fderiv ℝ P.obj x - (∑ i, (w ∘ Sum.inl) i • fderiv ℝ (P.eqCon i) x) -
                (∑ j, (w ∘ Sum.inr) j • fderiv ℝ (P.ineqCon j) x)) (b k) = 0 := fun k ↦ by
            have h1 := hw (Sum.inr (Sum.inr (true, k)))
            have h2 := hw (Sum.inr (Sum.inr (false, k)))
            simp only [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              ↓reduceIte, Bool.false_eq_true, neg_mul, Finset.sum_neg_distrib] at h1 h2
            simp only [Function.comp_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
              smul_apply, smul_eq_mul]
            simp_rw [mul_comm (w _) _]
            linarith
          refine ContinuousLinearMap.ext fun v ↦ ?_
          rw [zero_apply, ← b.sum_repr v, map_sum]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hbasis k, smul_zero]
      · rintro ⟨_, hnn, hcomp, hstat⟩
        refine ⟨Sum.elim μ lam, ?_, Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)⟩
        rintro (j | ⟨s, j⟩ | ⟨s, k⟩)
        · simp [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hnn j]
        · cases s <;> simp [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            mul_comm, hcomp j]
        · have hk := congr_arg (fun L : StrongDual ℝ E ↦ L (b k)) hstat
          simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, smul_eq_mul, zero_apply] at hk
          simp_rw [mul_comm (μ _) _, mul_comm (lam _) _] at hk
          cases s
          · simp only [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, neg_mul,
              Finset.sum_neg_distrib]
            linarith
          · simp only [A, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
              ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
            linarith
    rw [← himg]
    exact ((finite_extremePoints_halfspacePolyhedron A rhs).image e).subset
      (linearEquiv_extremePoints_image_subset e _)
  · have hempty : P.kktMultiplierSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ hp ↦ hfeas hp.1
    rw [hempty, extremePoints_empty]; exact Set.finite_empty

/-- **Krein–Milman polytope representation under MFCQ**: in finite dimensions with finitely many
constraints, whenever `P.HasMFCQ x` holds, `P.kktMultiplierSet x` equals the convex hull of its
finitely many extreme points. -/
theorem convexHull_extremePoints_kktMultiplierSet_eq (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hmfcq : P.HasMFCQ x) :
    convexHull ℝ ((P.kktMultiplierSet x).extremePoints ℝ) = P.kktMultiplierSet x := by
  have hcl : IsClosed (convexHull ℝ ((P.kktMultiplierSet x).extremePoints ℝ)) :=
    (P.finite_extremePoints_kktMultiplierSet x).isClosed_convexHull ℝ
  rw [← hcl.closure_eq]
  exact closure_convexHull_extremePoints (P.isCompact_kktMultipliers_of_hasMFCQ hmfcq)
    (P.convex_kktMultiplierSet x)

end KreinMilmanPolytope

end NonlinearProgram

/-! ### 4. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_proj2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

/-- **Multi-multiplier MFCQ extreme-point polytope witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ y_0 + y_1^2 \mid y_0 + 2 y_1^2 \ge 0,\ y_0 - 2 y_1^2 \ge 0 \}$ at $x = (0, 0)$,
`x` is feasible and a global minimizer on `P.feasibleSet`, MFCQ holds while LICQ fails,
`(Fin.elim0, ![1, 0])` and `(Fin.elim0, ![0, 1])` are distinct extreme points of
`P.kktMultiplierSet x`, and `convexHull ℝ ((P.kktMultiplierSet x).extremePoints ℝ) =
P.kktMultiplierSet x`. -/
theorem exists_hasMFCQ_extremePoints_kktMultiplierSet_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧ P.HasMFCQ x ∧ ¬ P.HasLICQ x ∧
      (Fin.elim0, ![1, 0]) ∈ (P.kktMultiplierSet x).extremePoints ℝ ∧
      (Fin.elim0, ![0, 1]) ∈ (P.kktMultiplierSet x).extremePoints ℝ ∧
      ((Fin.elim0, ![1, 0]) : (Fin 0 → ℝ) × (Fin 2 → ℝ)) ≠ (Fin.elim0, ![0, 1]) ∧
      convexHull ℝ ((P.kktMultiplierSet x).extremePoints ℝ) = P.kktMultiplierSet x := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0 + (y 1) ^ 2, Fin.elim0,
      fun j y ↦ if j = 0 then y 0 + 2 * (y 1) ^ 2 else y 0 - 2 * (y 1) ^ 2⟩
  let x : R2 := 0; let lam₀ : Fin 2 → ℝ := ![1, 0]; let lam₁ : Fin 2 → ℝ := ![0, 1]
  have hfeas : P.IsFeasible x := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P, x]⟩
  have hmin : IsMinOn P.obj P.feasibleSet x := fun y hy ↦ by
    have h1 : 0 ≤ y 0 - 2 * (y 1) ^ 2 := by simpa [P] using hy.2 1
    change x 0 + (x 1) ^ 2 ≤ y 0 + (y 1) ^ 2
    have hx0 : x 0 + (x 1) ^ 2 = 0 := by simp [x]
    rw [hx0]; linarith [sq_nonneg (y 1)]
  have hf0 : fderiv ℝ P.obj x = proj2 0 := by
    simpa [P, x] using ((proj2 0).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 x)).fderiv
  have hg0_0 : fderiv ℝ (P.ineqCon 0) x = proj2 0 := by
    simpa [P, x] using
      ((proj2 0).hasFDerivAt.fun_add ((hasFDerivAt_coord_sq 1 x).const_mul 2)).fderiv
  have hg0_1 : fderiv ℝ (P.ineqCon 1) x = proj2 0 := by
    simpa [P, x] using
      ((proj2 0).hasFDerivAt.fun_sub ((hasFDerivAt_coord_sq 1 x).const_mul 2)).fderiv
  have hmfcq : P.HasMFCQ x := ⟨linearIndependent_empty_type, e0, fun i ↦ Fin.elim0 i, fun j _ ↦ by
    fin_cases j <;> dsimp <;> [rw [hg0_0]; rw [hg0_1]] <;> norm_num [proj2_apply, e0]⟩
  have hnot_licq : ¬ P.HasLICQ x := fun hlicq ↦ by
    have hres := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq Fin.elim0 ![1, -1]
      (fun j hj ↦ by fin_cases j <;> simp [P, x] at hj)
      (by simp [Fin.sum_univ_two, hg0_0, hg0_1])
    have h0 : (1 : ℝ) = 0 := congr_fun hres.2 0; norm_num at h0
  have hkkt_iff : ∀ lam : Fin 2 → ℝ,
      P.IsKKTPoint x Fin.elim0 lam ↔ 0 ≤ lam 0 ∧ 0 ≤ lam 1 ∧ lam 0 + lam 1 = 1 := fun lam ↦ by
    rw [P.isKKTPoint_iff]
    refine ⟨fun ⟨_, hnn, _, hst⟩ ↦ ⟨hnn 0, hnn 1, ?_⟩,
      fun ⟨h0, h1, hsum⟩ ↦ ⟨hfeas, fun j ↦ by fin_cases j <;> assumption,
        fun j ↦ by fin_cases j <;> simp [P, x], ?_⟩⟩
    · have he := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hst
      have he' : 1 - (lam 0 * 1 + lam 1 * 1) = 0 := by
        simpa [Fin.sum_univ_two, hf0, hg0_0, hg0_1, proj2_apply, e0] using he
      linarith
    · rw [hf0, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_two, hg0_0, hg0_1]
      ext w
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Fin.isValue, zero_apply]
      calc proj2 0 w - (lam 0 * proj2 0 w + lam 1 * proj2 0 w)
          = (1 - (lam 0 + lam 1)) * proj2 0 w := by ring
        _ = 0 := by rw [hsum, sub_self, zero_mul]
  have hext0 : (Fin.elim0, lam₀) ∈ (P.kktMultiplierSet x).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨(hkkt_iff lam₀).2 (by simp [lam₀]), fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, _, hmix⟩ ↦ ?_⟩
    have hp1' := (hkkt_iff p₁.2).1 hp₁; have hp2' := (hkkt_iff p₂.2).1 hp₂
    have h1 := congr_fun (congr_arg Prod.snd hmix) 1
    change a * p₁.2 1 + b * p₂.2 1 = 0 at h1
    have hp1_1 : p₁.2 1 = 0 := by nlinarith [hp1'.1, hp1'.2.1, hp2'.1, hp2'.2.1]
    have hp1_0 : p₁.2 0 = 1 := by linarith [hp1'.2.2]
    exact Prod.ext (funext fun i ↦ Fin.elim0 i)
      (funext fun j ↦ by fin_cases j <;> simp [lam₀, hp1_0, hp1_1])
  have hext1 : (Fin.elim0, lam₁) ∈ (P.kktMultiplierSet x).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨(hkkt_iff lam₁).2 (by simp [lam₁]), fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, _, hmix⟩ ↦ ?_⟩
    have hp1' := (hkkt_iff p₁.2).1 hp₁; have hp2' := (hkkt_iff p₂.2).1 hp₂
    have h0 := congr_fun (congr_arg Prod.snd hmix) 0
    change a * p₁.2 0 + b * p₂.2 0 = 0 at h0
    have hp1_0 : p₁.2 0 = 0 := by nlinarith [hp1'.1, hp1'.2.1, hp2'.1, hp2'.2.1]
    have hp1_1 : p₁.2 1 = 1 := by linarith [hp1'.2.2]
    exact Prod.ext (funext fun i ↦ Fin.elim0 i)
      (funext fun j ↦ by fin_cases j <;> simp [lam₁, hp1_0, hp1_1])
  have hne : ((Fin.elim0, lam₀) : (Fin 0 → ℝ) × (Fin 2 → ℝ)) ≠ (Fin.elim0, lam₁) := fun h ↦ by
    have h0 := congr_fun (congr_arg Prod.snd h) 0; norm_num [lam₀, lam₁] at h0
  exact ⟨P, x, hfeas, hmin, hmfcq, hnot_licq, hext0, hext1, hne,
    P.convexHull_extremePoints_kktMultiplierSet_eq hmfcq⟩

/-- **Non-MFCQ singular-recession witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ y_0 \mid y_0 \ge 0,\ -y_0 \ge 0 \}$ at $x = (0, 0)$, `x` is feasible and a global
minimizer on `P.feasibleSet`, `P.kktMultiplierSet x` and `P.singularMultiplierSet x` are both
nonempty, `(Fin.elim0, ![1, 1])` is a singular multiplier lying in
`Set.recessionCone ℝ (P.kktMultiplierSet x)`, MFCQ fails at `x`, and `P.kktMultiplierSet x` is
unbounded. -/
theorem exists_not_hasMFCQ_singularMultiplier_recession_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)) (d : (Fin 0 → ℝ) × (Fin 2 → ℝ)),
      P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x ∧
      (P.kktMultiplierSet x).Nonempty ∧ (P.singularMultiplierSet x).Nonempty ∧
      d ∈ P.singularMultiplierSet x ∧
      d ∈ Set.recessionCone ℝ (P.kktMultiplierSet x) ∧
      ¬ P.HasMFCQ x ∧ ¬ Bornology.IsBounded (P.kktMultiplierSet x) := by
  let P : NonlinearProgram R2 (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0, Fin.elim0, fun j y ↦ if j = 0 then y 0 else -y 0⟩
  let x : R2 := 0; let d : (Fin 0 → ℝ) × (Fin 2 → ℝ) := (Fin.elim0, ![1, 1])
  have hfeas : P.IsFeasible x := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P, x]⟩
  have hmin : IsMinOn P.obj P.feasibleSet x := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := by simpa [P] using hy.2 0
    simpa [P, x] using hy0
  have hf0 : fderiv ℝ P.obj x = proj2 0 := fderiv_proj2 0 x
  have hg0_0 : fderiv ℝ (P.ineqCon 0) x = proj2 0 := fderiv_proj2 0 x
  have hg0_1 : fderiv ℝ (P.ineqCon 1) x = -proj2 0 := (proj2 0).hasFDerivAt.neg.fderiv
  have hkkt : (Fin.elim0, (![1, 0] : Fin 2 → ℝ)) ∈ P.kktMultiplierSet x :=
    ⟨hfeas, fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> simp [P, x],
      by simp [Fin.sum_univ_two, hf0, hg0_0, hg0_1]⟩
  have hne : (P.kktMultiplierSet x).Nonempty := ⟨_, hkkt⟩
  have hd_sing : d ∈ P.singularMultiplierSet x := by
    refine ⟨hfeas, fun h0 ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [d],
      fun j ↦ by fin_cases j <;> simp [P, x], ?_⟩
    · have h1 := congr_fun (congr_arg Prod.snd h0) 0; norm_num [d] at h1
    · simp [Fin.sum_univ_two, d, hg0_0, hg0_1]
  have hd_rec : d ∈ Set.recessionCone ℝ (P.kktMultiplierSet x) := by
    rw [← SetLike.mem_coe, P.recessionCone_kktMultiplierSet_eq hne]; exact Or.inr hd_sing
  have hnot_mfcq : ¬ P.HasMFCQ x := by
    rw [P.hasMFCQ_iff_singularMultiplierSet_eq_empty hfeas]
    intro hempty; rw [hempty] at hd_sing; exact hd_sing
  have hnot_bdd : ¬ Bornology.IsBounded (P.kktMultiplierSet x) := by
    rw [P.isBounded_kktMultiplierSet_iff_singularMultiplierSet_eq_empty hne]
    intro hempty; rw [hempty] at hd_sing; exact hd_sing
  exact ⟨P, x, d, hfeas, hmin, hne, ⟨d, hd_sing⟩, hd_sing, hd_rec, hnot_mfcq, hnot_bdd⟩

end Witnesses

end Optimization
